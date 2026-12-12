"""Unit tests for scripts/solver_utils.py.

Test identifiers follow the test plan: UT_SU_nn is test_ut_su_nn_*.
Seed, watchdog and the scripts/ import path come from tests/conftest.py and pytest.ini.
"""
from collections import Counter

import pytest
import z3

import solver_utils as su


def _spy(monkeypatch, name):
    """Count the calls of su.<name> while still running the real function."""
    calls = []
    original = getattr(su, name)

    def wrapper(*args, **kwargs):
        calls.append(1)
        return original(*args, **kwargs)

    monkeypatch.setattr(su, name, wrapper)
    return calls


def _assert_valid_mask(mask, lo, hi, target):
    assert mask
    for start, end in mask:
        assert lo <= start <= end <= hi
    for (_, previous_end), (next_start, _) in zip(mask, mask[1:]):
        assert next_start > previous_end
    coverage = sum(end - start for start, end in mask) / (hi - lo) * 100
    assert target - 2 <= coverage <= target + 2


# --- wrap and std_generator -------------------------------------------------

@pytest.mark.parametrize(
    "x, range_size, min_value, expected",
    [(11, 10, 0, 1), (-1, 10, 0, 9), (5, 10, 2, 5), (12, 10, 2, 2)],
)
def test_ut_su_01_wrap_is_modular_inside_the_domain(x, range_size, min_value, expected):
    assert su.wrap(x, range_size, min_value) == expected


def test_ut_su_02_std_generator_keeps_simple_intervals(monkeypatch):
    monkeypatch.setattr(su.random, "randint", lambda a, b: 2)
    assert su.std_generator(0, 9, 3, 2, 10) == [(2, 5), (2, 5)]


def test_ut_su_02b_std_generator_splits_wrapped_intervals(monkeypatch):
    monkeypatch.setattr(su.random, "randint", lambda a, b: 8)
    assert su.std_generator(0, 9, 3, 1, 10) == [(8, 9), (0, 1)]


# --- tokenizer and command filter ------------------------------------------

def test_ut_su_03_tokenizer_nested_parentheses_and_comments():
    content = "(set-logic QF_LIA) ; whole-line comment\n(assert (> (+ 1 2) ; inner (\n 0))"
    assert su._tokenize_smt2(content) == [
        "(set-logic QF_LIA)",
        "(assert (> (+ 1 2) ; inner (\n 0))",
    ]


def test_ut_su_04_tokenizer_quoted_symbols_and_string_literals():
    content = '(declare-fun |a b| () Int)\n(assert (= s "x\\"y)"))'
    assert su._tokenize_smt2(content) == [
        "(declare-fun |a b| () Int)",
        '(assert (= s "x\\"y)"))',
    ]


def test_ut_su_04b_tokenizer_top_level_quoted_symbols_and_string_literals():
    content = '|a b| "s\\"t" "plain" (check-sat)'
    assert su._tokenize_smt2(content) == ['|a b|', '"s\\"t"', '"plain"', "(check-sat)"]


def test_ut_su_05_tokenizer_returns_bare_atoms_between_commands():
    assert su._tokenize_smt2("sat\n(check-sat)\n42") == ["sat", "(check-sat)", "42"]


@pytest.mark.parametrize(
    "content",
    ["(assert (> x 1)", '(assert (= s "abc', '"open', "|open"],
)
def test_ut_su_05b_tokenizer_keeps_unterminated_input_as_the_last_token(content):
    assert su._tokenize_smt2(content) == [content]


def test_ut_su_06_command_name_is_lowercase_or_none():
    assert su._get_command_name("(ASSERT x)") == "assert"
    assert su._get_command_name("( declare-fun x)") == "declare-fun"
    assert su._get_command_name("foo") is None


def test_ut_su_07_strip_keeps_only_commands_z3_parses_and_all_assertions():
    content = (
        "(set-info :status sat)\n(set-logic QF_LIA)\n(declare-const x Int)\n(push 1)\n"
        "(assert (> x 1))\n(check-sat)\n(pop 1)\n(ASSERT (< x 9))\n(check-sat)\n(get-model)\n(exit)"
    )
    assert su._strip_smt2_commands_2(content) == (
        "(set-logic QF_LIA)\n(declare-const x Int)\n(assert (> x 1))\n(ASSERT (< x 9))"
    )


def test_ut_su_08_strip_returns_empty_text_without_allowed_commands():
    assert su._strip_smt2_commands_2("(check-sat)\n(get-model)") == ""


# --- run_z3_and_get_model --------------------------------------------------

def test_ut_su_09_run_z3_returns_sat_and_the_model(write_smt):
    path = write_smt(
        "(set-info :status sat)\n(declare-fun x () Int)\n(assert (> x 2))\n(assert (< x 4))\n(check-sat)\n(get-model)\n",
    )
    status, model = su.run_z3_and_get_model(str(path), timeout_ms=5000)
    assert status == "SAT"
    assert model["x"].as_long() == 3


def test_ut_su_10_run_z3_returns_unsat_without_model(write_smt):
    path = write_smt("(declare-fun x () Int)\n(assert (> x 2))\n(assert (< x 2))\n(check-sat)\n")
    assert su.run_z3_and_get_model(str(path)) == ("UNSAT", None)


@pytest.fixture
def fake_solver(monkeypatch):
    """Replace z3.Solver with a stub that answers unknown and records its options."""

    class FakeSolver:
        instances = []

        def __init__(self):
            self.options = {}
            FakeSolver.instances.append(self)

        def set(self, **kwargs):
            self.options.update(kwargs)

        def add(self, assertions):
            pass

        def check(self):
            return z3.unknown

    monkeypatch.setattr(su.z3, "Solver", FakeSolver)
    return FakeSolver


def test_ut_su_11_run_z3_returns_unknown_and_passes_the_timeout(write_smt, fake_solver):
    path = write_smt("(declare-fun x () Int)\n(assert (> x 2))\n")
    assert su.run_z3_and_get_model(str(path), timeout_ms=2500) == ("UNKNOWN", None)
    assert fake_solver.instances[0].options == {"timeout": 2500}


def test_ut_su_12_run_z3_sets_no_timeout_by_default(write_smt, fake_solver):
    path = write_smt("(declare-fun x () Int)\n(assert (> x 2))\n")
    su.run_z3_and_get_model(str(path))
    assert fake_solver.instances[0].options == {}


# --- multisets and uniformity test -----------------------------------------

def test_ut_su_13_multiset_normalizes_points_to_the_unit_interval():
    counter = su.multiset_from_intervals_2([(0, 10)], 0, 10)
    assert sum(counter.values()) == 1000
    assert min(counter) == 0.0 and max(counter) == 1.0


def test_ut_su_14_multiset_samples_at_least_five_points_per_interval():
    assert su.multiset_from_intervals_2([(0, 0)], 0, 10) == Counter({0.0: 5})


def test_ut_su_15_multiset_with_a_zero_width_domain_fails(capsys):
    # Current behaviour, to report in the incident report: the error handler
    # reads num_samples before it is assigned, so the ZeroDivisionError is
    # replaced by an UnboundLocalError.
    with pytest.raises(UnboundLocalError):
        su.multiset_from_intervals_2([(0, 5)], 3, 3)
    assert "ERROR IN INTERVAL" in capsys.readouterr().out


def test_ut_su_16_uniform_multiset_has_the_requested_size_in_the_unit_interval():
    counter = su.uniform_multiset(0, 10, 50)
    assert sum(counter.values()) == 50
    assert 0.0 <= min(counter) and max(counter) <= 1.0
    assert all(round(value, 6) == value for value in counter)


def test_ut_su_17_expand_multiset_repeats_each_value():
    assert list(su.expand_multiset({0.5: 2, 0.25: 1})) == [0.5, 0.5, 0.25]


@pytest.mark.parametrize("band_width", [5, 1])
def test_ut_su_18_uniformity_test_accepts_a_uniform_cover(band_width):
    assert su.kolmogorov_smirnov_test([(0, 1000)], 0, 1000, band_width)


@pytest.mark.parametrize("band_width", [5, 1])
def test_ut_su_19_uniformity_test_rejects_a_concentrated_cover(band_width):
    assert not su.kolmogorov_smirnov_test([(0, 20)] * 5, 0, 1000, band_width)


# --- create_mask_with_coverage ---------------------------------------------

def test_ut_su_20_mask_rejects_an_empty_domain():
    with pytest.raises(ValueError, match="min_value must be <= max_value"):
        su.create_mask_with_coverage(10, 5, target_coverage=50, delta=0.1)


def test_ut_su_21_mask_with_band_width_above_one_uses_the_ks_test(monkeypatch):
    ks_calls = _spy(monkeypatch, "ks_2samp")
    mw_calls = _spy(monkeypatch, "mannwhitneyu")
    mask = su.create_mask_with_coverage(0, 399, target_coverage=50, delta=0.0125)
    _assert_valid_mask(mask, 0, 399, 50)
    assert ks_calls and not mw_calls


def test_ut_su_22_mask_with_band_width_one_uses_the_mann_whitney_test(monkeypatch):
    ks_calls = _spy(monkeypatch, "ks_2samp")
    mw_calls = _spy(monkeypatch, "mannwhitneyu")
    mask = su.create_mask_with_coverage(0, 39, target_coverage=50, delta=0.025)
    _assert_valid_mask(mask, 0, 39, 50)
    assert mw_calls and not ks_calls
