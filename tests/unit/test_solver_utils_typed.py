"""Unit tests for scripts/solver_utils_typed.py.

Test identifiers follow the test plan: UT_ST_nn is test_ut_st_nn_*.
Seed, watchdog, results_root, write_smt and fake_z3 come from tests/conftest.py.
No test opens Z3: the sampler tests replace run_z3_and_get_model with fake_z3,
and most of them replace the mask generation with a fixed mask. threads stays
None or 1, so masks are built in the test process (test plan, section 4.1).
"""
import csv
from pathlib import Path

import pytest

import solver_utils_typed as st

INT_FORMULA = "(declare-fun x () Int)\n(assert (>= x 0))\n(assert (<= x 999))\n(check-sat)\n"
BOOL_FORMULA = "(declare-fun b () Bool)\n(assert b)\n(check-sat)\n"
EMPTY_FORMULA = "(assert true)\n(check-sat)\n"


@pytest.fixture
def fixed_mask(monkeypatch):
    """Replace the mask generation with one band at the start of the domain."""
    calls = []

    def fake_mask(lb, ub, target_coverage, delta):
        calls.append((lb, ub, target_coverage, delta))
        return [(lb, lb + 1)]

    monkeypatch.setattr(st, "create_mask_with_coverage", fake_mask)
    return calls


def _results_dir(results_root, formula):
    return results_root / f"{Path(formula).parent.name}_results_interval_guided_sampler_cov50"


def _read_rows(csv_path):
    with csv_path.open(newline="") as handle:
        return list(csv.DictReader(handle))


def _sample(formula, results_root, **kwargs):
    return st.intervalGuidedSampler(str(formula), results_root=str(results_root), **kwargs)


# --- argument validation and configuration ----------------------------------

def test_ut_st_01_validate_timeout():
    assert st._validate_timeout(None) is None
    assert st._validate_timeout(5) == 5.0
    assert st._validate_timeout(0) == 0.0
    # bool is a subclass of int, so True passes as 1 second.
    assert st._validate_timeout(True) == 1.0
    with pytest.raises(TypeError):
        st._validate_timeout("5")
    with pytest.raises(ValueError):
        st._validate_timeout(-1)


def test_ut_st_02_timeout_expired():
    assert st._timeout_expired(None) is False
    assert st._timeout_expired(0.0) is True
    assert st._timeout_expired(float("inf")) is False


def test_ut_st_03_string_domain_config():
    config = st._get_string_domain_config(8)
    assert config == {"max_len": 8, "domain_max": sum(26**k for k in range(1, 9)), "order": "shortlex"}
    assert st._get_string_domain_config(54, string_order="lex")["order"] == "lex"
    assert st._total_strings_up_to_length(2) == 26 + 26**2


@pytest.mark.parametrize(
    "max_len, order, error",
    [("8", "shortlex", TypeError), (7, "shortlex", ValueError), (55, "shortlex", ValueError), (8, "x", ValueError)],
)
def test_ut_st_04_string_domain_config_rejects_invalid_values(max_len, order, error):
    with pytest.raises(error):
        st._get_string_domain_config(max_len, string_order=order)


def test_ut_st_05_validate_string_order():
    assert st._validate_string_order("shortlex") == "shortlex"
    assert st._validate_string_order("lex") == "lex"
    with pytest.raises(ValueError, match="Unsupported string_order"):
        st._validate_string_order("reverse")


# --- free variables and bounds ----------------------------------------------

def test_ut_st_06_extract_free_vars_reads_both_declaration_forms(write_smt):
    path = write_smt(
        "(declare-fun x () Int)\n"
        "(declare-const s String)\n"
        "(declare-fun bv () (_ BitVec 8))\n"
        "(declare-fun f (Int) Int)\n"
        "  (declare-fun indented () Int)\n"
        "(check-sat)\n"
    )
    # Current behaviour: functions with arguments and indented declarations are not read.
    assert st.extract_free_vars_with_type_from_smt2_file(path) == [
        ("x", "Int"),
        ("s", "String"),
        ("bv", "(_ BitVec 8)"),
    ]


def test_ut_st_07_int_bounds_take_the_tightest_simple_comparisons(write_smt):
    path = write_smt("(assert (>= x 3))\n(assert (> x 4))\n(assert (<= x 30))\n(assert (< x 20))\n")
    assert st._extract_int_bounds(path, "x", U=1000) == (5, 19)


def test_ut_st_08_int_upper_bound_defaults_to_u(write_smt):
    path = write_smt("(assert (>= x 2))\n")
    assert st._extract_int_bounds(path, "x", U=1000) == (2, 1000)


def test_ut_st_09_negative_lower_bound_does_not_lower_the_minimum(write_smt):
    # Current behaviour, to report in the incident report: the minimum starts at 0.
    path = write_smt("(assert (>= x -5))\n(assert (<= x 3))\n")
    assert st._extract_int_bounds(path, "x", U=1000) == (0, 3)


def test_ut_st_10_constant_on_the_left_is_not_read(write_smt):
    # Current behaviour: only the form with the variable on the left is read.
    path = write_smt("(assert (>= 30 x))\n(assert (<= 2 x))\n")
    assert st._extract_int_bounds(path, "x", U=1000) == (0, 1000)


def test_ut_st_11_bitvec_bounds(write_smt):
    path = write_smt(
        "(assert (bvule (_ bv3 8) v))\n"
        "(assert (bvult (_ bv4 8) v))\n"
        "(assert (bvule v (_ bv200 8)))\n"
        "(assert (bvslt v (_ bv100 8)))\n"
    )
    assert st._extract_bitvec_bounds(path, "v", 8) == (5, 99)
    assert st._extract_bitvec_bounds(path, "w", 4) == (0, 15)


# --- partition into E and L -------------------------------------------------

def _partition(path, name, var_type, theta=10, U=2**256 - 1, string_domain=None):
    E, L = set(), set()
    st.partition_variable_typed(E, L, path, name, var_type, theta=theta, string_domain=string_domain, U=U)
    return E, L


def test_ut_st_12_bool_goes_to_e(write_smt):
    path = write_smt(BOOL_FORMULA)
    assert _partition(path, "b", "Bool") == ({("b", "Bool", (False, True))}, set())


def test_ut_st_13_string_goes_to_l_with_the_domain_limit(write_smt):
    path = write_smt("(declare-fun s () String)\n")
    domain = st._get_string_domain_config(8)
    assert _partition(path, "s", "String", string_domain=domain) == (
        set(),
        {("s", "String", 0, domain["domain_max"] - 1)},
    )
    assert _partition(path, "s", "String", U=100, string_domain=domain) == (set(), {("s", "String", 0, 100)})


def test_ut_st_14_string_without_domain_uses_length_54(write_smt):
    path = write_smt("(declare-fun s () String)\n")
    _, L = _partition(path, "s", "String")
    assert L == {("s", "String", 0, st._total_strings_up_to_length(54) - 1)}


def test_ut_st_15_int_goes_to_e_only_below_theta(write_smt):
    narrow = write_smt("(assert (>= x 0))\n(assert (<= x 9))\n", name="narrow.smt2")
    wide = write_smt("(assert (>= x 0))\n(assert (<= x 10))\n", name="wide.smt2")
    empty = write_smt("(assert (>= x 5))\n(assert (<= x 2))\n", name="empty.smt2")
    assert _partition(narrow, "x", "Int", theta=10) == ({("x", "Int", range(0, 10))}, set())
    assert _partition(wide, "x", "Int", theta=10) == (set(), {("x", "Int", 0, 10)})
    # Bounds with ub < lb are not rejected: the variable goes to L as it is.
    assert _partition(empty, "x", "Int", theta=10) == (set(), {("x", "Int", 5, 2)})


def test_ut_st_16_bitvec_goes_to_e_or_l_by_domain_size(write_smt):
    path = write_smt("(assert (bvule v (_ bv3 8)))\n")
    assert _partition(path, "v", "(_ BitVec 8)", theta=10) == ({("v", "(_ BitVec 8)", range(0, 4))}, set())
    assert _partition(path, "w", "(_ BitVec 8)", theta=10) == (set(), {("w", "(_ BitVec 8)", 0, 255)})


def test_ut_st_17_real_goes_neither_to_e_nor_to_l(write_smt):
    path = write_smt("(declare-fun r () Real)\n")
    assert _partition(path, "r", "Real") == (set(), set())


# --- assignments of E -------------------------------------------------------

def test_ut_st_18_assignments_enumerate_the_whole_product():
    E = [("b", "Bool", (False, True)), ("x", "Int", range(0, 2))]
    assignments = list(st.get_assignment_for_typed_E(E))
    assert len(assignments) == 4
    assert assignments[0] == {"b": {"type": "Bool", "value": False}, "x": {"type": "Int", "value": 0}}
    assert list(st.get_assignment_for_typed_E(E, limit=4)) == assignments


def test_ut_st_19_assignments_are_sampled_below_the_limit():
    E = [("x", "Int", range(0, 10)), ("y", "Int", range(0, 10))]
    assignments = list(st.get_assignment_for_typed_E(E, limit=5))
    assert len(assignments) == 5
    pairs = {(a["x"]["value"], a["y"]["value"]) for a in assignments}
    assert len(pairs) == 5
    assert all(0 <= x < 10 and 0 <= y < 10 for x, y in pairs)


def test_ut_st_20_sample_distinct_indices():
    assert list(st._sample_distinct_indices(10, 0)) == []
    assert list(st._sample_distinct_indices(3, 5)) == [0, 1, 2]
    sampled = st._sample_distinct_indices(100, 7)
    assert len(sampled) == 7 and all(0 <= i < 100 for i in sampled)


@pytest.mark.parametrize(
    "value, var_type, expected",
    [
        (True, "Bool", "true"),
        (False, "Bool", "false"),
        (5, "(_ BitVec 8)", "(_ bv5 8)"),
        ('a"b\\c', "String", '"a\\"b\\\\c"'),
        (-3, "Int", "-3"),
    ],
)
def test_ut_st_21_format_literal(value, var_type, expected):
    assert st._format_literal(value, var_type) == expected


def test_ut_st_22_assignment_goes_before_the_first_check_sat(write_smt):
    path = write_smt(BOOL_FORMULA + "(check-sat)\n")
    st.add_e_assignment_typed({"b": {"type": "Bool", "value": True}}, path)
    lines = path.read_text().splitlines()
    assert lines[2:5] == ["(assert (and", "    (= b true)", "))"]
    assert lines[5:] == ["(check-sat)", "(check-sat)"]


def test_ut_st_23_new_assignment_replaces_the_previous_one(write_smt):
    path = write_smt(BOOL_FORMULA)
    st.add_e_assignment_typed({"b": {"type": "Bool", "value": True}}, path)
    st.add_e_assignment_typed({"b": {"type": "Bool", "value": False}}, path)
    content = path.read_text()
    assert "(= b false)" in content and "(= b true)" not in content


def test_ut_st_24_assignment_is_appended_without_check_sat(write_smt):
    path = write_smt("(declare-fun x () Int)\n")
    st.add_e_assignment_typed({"x": {"type": "Int", "value": 4}}, path)
    assert path.read_text() == "(declare-fun x () Int)\n(assert (and\n    (= x 4)\n))\n"


def test_ut_st_25_reset_restores_the_original_formula(write_smt, tmp_path):
    original = write_smt(BOOL_FORMULA)
    copy = tmp_path / "copy.smt2"
    copy.write_text("garbage")
    st._reset_typed_tmp_formula(original, copy)
    assert copy.read_text() == BOOL_FORMULA
    st._reset_typed_tmp_formula(original, copy, {"b": {"type": "Bool", "value": False}})
    assert "(= b false)" in copy.read_text()


# --- masks written on the copy ----------------------------------------------

def test_ut_st_26_mask_support_by_type():
    assert st._is_mask_supported("Int")
    assert st._is_mask_supported("String")
    assert st._is_mask_supported("(_ BitVec 16)")
    assert not st._is_mask_supported("Bool")
    assert not st._is_mask_supported("Real")


def test_ut_st_27_masks_delegate_to_create_mask_with_coverage(fixed_mask):
    assert st._create_mask_for_type("Int", 0, 99, 50, 0.1) == [(0, 1)]
    assert st._create_mask_for_type("String", 10, 99, 40, 0.2) == [(10, 11)]
    assert fixed_mask == [(0, 99, 50, 0.1), (10, 99, 40, 0.2)]


def test_ut_st_28_numeric_bands_go_in_one_disjunction(write_smt):
    path = write_smt(INT_FORMULA)
    st.add_mask_typed([(0, 10), (20, 30)], "x", "Int", path)
    st._add_numeric_band(40, 50, "x", path)
    content = path.read_text()
    assert content.count("(assert (or") == 1
    for band in ("(and (>= x 0) (< x 10))", "(and (>= x 20) (< x 30))", "(and (>= x 40) (< x 50))"):
        assert band in content
    assert content.index("(assert (or") < content.index("(check-sat)")


def test_ut_st_29_numeric_band_is_appended_without_check_sat(write_smt):
    path = write_smt("(declare-fun x () Int)\n")
    st._add_numeric_band(1, 2, "x", path)
    assert path.read_text().endswith("(assert (or\n  (and (>= x 1) (< x 2))\n))\n")


def test_ut_st_30_string_mask_adds_helpers_once_and_one_block_per_call(write_smt):
    path = write_smt("(declare-fun s () String)\n(check-sat)\n")
    domain = st._get_string_domain_config(8)
    st.add_mask_typed([(0, 5)], "s", "String", path, use_recursive_string_helpers=False, string_domain=domain)
    st.add_mask_typed([(7, 9)], "s", "String", path, use_recursive_string_helpers=False, string_domain=domain)
    content = path.read_text()
    assert content.count(st.STRING_TO_INDEX_HELPERS_START) == 1
    assert content.count(";; STRING_INTERVAL_MASK_START s") == 2
    assert "(<= (str.len s) 8)" in content
    assert "(isLowerAlphaString s)" in content
    assert "(and (>= (stringToIndex s) 0) (< (stringToIndex s) 5))" in content
    assert content.rstrip().endswith("(check-sat)")


def test_ut_st_31_empty_string_mask_leaves_the_file_unchanged(write_smt):
    path = write_smt("(declare-fun s () String)\n(check-sat)\n")
    st._add_string_mask([], "s", path, string_domain=st._get_string_domain_config(8))
    assert path.read_text() == "(declare-fun s () String)\n(check-sat)\n"


@pytest.mark.parametrize(
    "recursive, order, marker",
    [
        (True, "shortlex", "define-fun-rec sumPrevLengths"),
        (False, "shortlex", "define-fun sumPrevLengths"),
        (True, "lex", "define-fun-rec lexSubtreeSize"),
        (False, "lex", "define-fun lexSubtreeSize"),
    ],
)
def test_ut_st_32_string_helpers_by_order_and_form(recursive, order, marker):
    domain = st._get_string_domain_config(8, string_order=order)
    helpers = st._get_string_to_index_helpers(recursive, string_domain=domain)
    assert marker in helpers
    assert helpers.startswith(st.STRING_TO_INDEX_HELPERS_START)
    assert helpers.rstrip().endswith(st.STRING_TO_INDEX_HELPERS_END)
    assert "define-fun stringToIndex" in helpers


def test_ut_st_33_default_helpers_are_non_recursive_shortlex_of_length_54():
    helpers = st._get_string_to_index_helpers()
    assert "define-fun-rec" not in helpers
    assert "sumPrevLengths" in helpers
    assert "(<= len 54)" in helpers


def test_ut_st_34_length_dispatch_expressions():
    assert st._build_length_dispatch([(1, 0), (2, 26)], 26) == "(if (= len 1) 0\n      (if (= len 2) 26\n      26))"
    assert st._build_sum_prev_lengths_expr(2) == st._build_length_dispatch([(1, 0), (2, 26)], 26)
    assert st._build_lex_subtree_size_expr(1) == st._build_length_dispatch(
        [(0, 1), (1, 27)], 27, var_name="remaining"
    )


def test_ut_st_35_ensure_helpers_is_idempotent():
    content = "(check-sat)\n"
    once = st._ensure_string_to_index_helpers(content, string_domain=st._get_string_domain_config(8))
    assert st.STRING_TO_INDEX_HELPERS_START in once
    assert st._ensure_string_to_index_helpers(once) == once


def test_ut_st_36_insert_before_first_check_sat():
    content = "a\n(check-sat)\n(check-sat)\n"
    assert st._insert_before_first_checksat(content, "X\n") == "a\nX\n(check-sat)\n(check-sat)\n"
    assert st._insert_before_first_checksat("a\n", "X\n") == "a\nX\n"


# --- blocking of found models -----------------------------------------------

def test_ut_st_37_blocking_clause_covers_only_variables_in_l(write_smt):
    path = write_smt("(check-sat)\n")
    L = {("x", "Int", 0, 99), ("s", "String", 0, 999)}
    st.prevent_same_model_typed({"x": 7, "s": '"ab"', "b": True}, L, path)
    clause = path.read_text().splitlines()[0]
    assert clause.startswith("(assert (not (and ")
    assert "(= x 7)" in clause and '(= s "ab")' in clause
    assert "(= b " not in clause


def test_ut_st_38_no_blocking_clause_without_variables_in_l(write_smt):
    path = write_smt("(check-sat)\n")
    st.prevent_same_model_typed({"b": True}, {("x", "Int", 0, 9)}, path)
    assert path.read_text() == "(check-sat)\n"


@pytest.mark.parametrize(
    "value, var_type, expected",
    [
        ('"abc"', "String", "abc"),
        ("abc", "String", "abc"),
        ("True", "Bool", True),
        ("false", "Bool", False),
        ("42", "Int", 42),
    ],
)
def test_ut_st_39_normalize_model_value(value, var_type, expected):
    assert st._normalize_model_value(value, var_type) == expected


# --- results and CSV --------------------------------------------------------

FREE_VARS = [("x", "Int"), ("b", "Bool")]


def test_ut_st_40_mask_bounds_from_pairs():
    L = {("x", "Int", 0, 99)}
    assert st._mask_bounds_from_pairs([], L) == []
    assert st._mask_bounds_from_pairs([("x", [(0, 5)]), ("y", [(1, 2)])], L) == [("x", "Int", 0, 99)]


def test_ut_st_41_unsat_row_holds_the_assignment_of_e():
    result = {}
    assignment = {"b": {"type": "Bool", "value": True}}
    L = {("x", "Int", 0, 99)}
    st.save_model_typed(result, None, FREE_VARS, "tmp", "UNSAT", assignment, [("x", [(0, 5)])], 0.5, L)
    st.save_model_typed(result, None, FREE_VARS, "tmp", "UNKNOWN", frozenset({("b", False)}), [], 0.7)
    st.save_model_typed(result, None, FREE_VARS, "tmp", "UNSAT", None, None, 0.9)
    assert result["status"] == ["UNSAT", "UNKNOWN", "UNSAT"]
    assert result["b"] == [True, False, None]
    assert result["x"] == [None, None, None]
    assert result["mask_var_pairs"] == [[("x", [(0, 5)])], [], None]
    assert result["mask_bounds"] == [[("x", "Int", 0, 99)], [], []]
    assert result["time"] == [0.5, 0.7, 0.9]


def test_ut_st_42_save_model_ignores_sat():
    result = {}
    st.save_model_typed(result, {"x": 1}, FREE_VARS, "tmp", "SAT", None, [], 0.1)
    assert result == {}


def test_ut_st_43_sat_row_keeps_only_free_variables():
    result = {}
    st.save_sat_model_typed(result, {"x": 3, "b": True, "aux": 9}, FREE_VARS, "tmp", "SAT", [("x", [(0, 5)])], 0.2)
    assert result["x"] == [3] and result["b"] == [True]
    assert "aux" not in result
    assert result["status"] == ["SAT"]


def test_ut_st_44_sat_row_without_model_holds_none():
    result = {"status": ["UNSAT"], "mask_var_pairs": [[]], "mask_bounds": [[]], "time": [0.1], "x": [None], "b": [True]}
    st.save_sat_model_typed(result, None, FREE_VARS, "tmp", "SAT", None, 0.3)
    assert result["status"] == ["UNSAT", "SAT"]
    assert result["x"] == [None, None] and result["b"] == [True, None]
    assert result["mask_var_pairs"] == [[], None]
    assert result["time"] == [0.1, 0.3]


def test_ut_st_45_csv_rows_are_appended_with_one_header(tmp_path):
    csv_path = tmp_path / "out.csv"
    result = {}
    st._append_solver_result_row_typed(result, csv_path)
    assert not csv_path.exists()
    for value in (1, 2):
        st.save_sat_model_typed(result, {"x": value}, [("x", "Int")], "tmp", "SAT", [], 0.1)
        st._append_solver_result_row_typed(result, csv_path)
    lines = csv_path.read_text().splitlines()
    assert lines[0].split(",") == ["status", "mask_var_pairs", "mask_bounds", "time", "x"]
    assert [row["x"] for row in _read_rows(csv_path)] == ["1", "2"]


def test_ut_st_46_count_existing_sat_rows(tmp_path):
    missing = tmp_path / "missing.csv"
    empty = tmp_path / "empty.csv"
    empty.write_text("")
    no_status = tmp_path / "no_status.csv"
    no_status.write_text("x\n1\n")
    rows = tmp_path / "rows.csv"
    rows.write_text("status,x\nSAT,1\nUNSAT,\n sat ,2\n")
    assert st._count_existing_sat_rows(missing) == 0
    assert st._count_existing_sat_rows(empty) == 0
    assert st._count_existing_sat_rows(no_status) == 0
    assert st._count_existing_sat_rows(rows) == 2


def test_ut_st_47_count_existing_sat_rows_on_a_directory(tmp_path):
    # Opening a directory raises OSError, which the function turns into 0.
    folder = tmp_path / "folder.csv"
    folder.mkdir()
    assert st._count_existing_sat_rows(folder) == 0


# --- mask generation for L --------------------------------------------------

def test_ut_st_48_no_mask_for_unsupported_types(write_smt):
    path = write_smt("(check-sat)\n")
    assert st._build_typed_mask_entry(("r", "Real", 0, 9, 50, 0.1, None)) is None
    assert st._generate_and_apply_typed_masks_parallel([("r", "Real", 0, 9)], path, 50, 0.1, False, None) == []


def test_ut_st_49_masks_are_built_and_written_in_process(write_smt, fixed_mask):
    path = write_smt(INT_FORMULA)
    pairs = st._generate_and_apply_typed_masks_parallel(
        [("x", "Int", 0, 999)], path, 50, 0.1, False, st._get_string_domain_config(8), max_workers=1
    )
    assert pairs == [("x", [(0, 1)])]
    assert "(and (>= x 0) (< x 1))" in path.read_text()


# --- intervalGuidedSampler ---------------------------------------------------

@pytest.mark.parametrize(
    "kwargs, error",
    [
        ({"num_samples": 1.5}, TypeError),
        ({"num_samples": 0}, ValueError),
        ({"timeout": "5"}, TypeError),
        ({"timeout": -1}, ValueError),
        ({"string_order": "x"}, ValueError),
    ],
)
def test_ut_st_50_sampler_rejects_invalid_arguments(write_smt, results_root, fake_z3, kwargs, error):
    calls = fake_z3([("SAT", {})])
    with pytest.raises(error):
        _sample(write_smt(INT_FORMULA), results_root, **kwargs)
    assert calls == []


def test_ut_st_51_int_in_l_stops_at_num_samples(write_smt, results_root, fake_z3, fixed_mask):
    formula = write_smt(INT_FORMULA)
    calls = fake_z3([("SAT", {"x": 0})])
    samples = _sample(formula, results_root, theta=10, num_samples=1)
    assert samples == {frozenset({("x", 0)})}
    assert len(calls) == 1
    assert fixed_mask == [(0, 999, 50, 0.005)]
    rows = _read_rows(_results_dir(results_root, formula) / "formula.csv")
    assert [row["status"] for row in rows] == ["SAT"]
    assert list(rows[0]) == ["status", "mask_var_pairs", "mask_bounds", "time", "x"]
    assert rows[0]["x"] == "0"


def test_ut_st_52_sampler_works_on_a_copy_of_the_formula(write_smt, results_root, fake_z3, fixed_mask):
    formula = write_smt(INT_FORMULA)
    calls = fake_z3([("SAT", {"x": 0})])
    _sample(formula, results_root, theta=10, num_samples=1)
    copy = Path(calls[0])
    assert copy.parent.name == "tmp" and copy.name.startswith("tmp_")
    assert formula.read_text() == INT_FORMULA


def test_ut_st_53_unsat_in_l_stops_with_the_bayesian_test(write_smt, results_root, fake_z3, fixed_mask):
    formula = write_smt(INT_FORMULA)
    calls = fake_z3([("UNSAT", None)])
    assert _sample(formula, results_root, theta=10) == set()
    # 20 failures: P(SAT rate <= 0.53) >= 0.95 after the minimum of 20 iterations.
    assert len(calls) == 20
    assert len(_read_rows(_results_dir(results_root, formula) / "formula.csv")) == 20


def test_ut_st_54_sat_in_l_stops_with_the_bayesian_test(write_smt, results_root, fake_z3, fixed_mask):
    formula = write_smt(INT_FORMULA)
    calls = fake_z3([("UNSAT", None)] * 19 + [("SAT", {"x": 0})])
    assert _sample(formula, results_root, theta=10) == {frozenset({("x", 0)})}
    assert len(calls) == 20
    rows = _read_rows(_results_dir(results_root, formula) / "formula.csv")
    assert [row["status"] for row in rows] == ["UNSAT"] * 19 + ["SAT"]


def test_ut_st_55_found_models_are_blocked_in_later_attempts(write_smt, results_root, fixed_mask, monkeypatch):
    formula = write_smt(INT_FORMULA)
    seen = []
    answers = iter([("SAT", {"x": 0}), ("SAT", {"x": 1})])

    def fake(path, timeout_ms=None):
        seen.append(Path(path).read_text())
        return next(answers)

    monkeypatch.setattr(st, "run_z3_and_get_model", fake)
    _sample(formula, results_root, theta=10, num_samples=2)
    assert "(assert (not (and (= x 0))))" not in seen[0]
    assert "(assert (not (and (= x 0))))" in seen[1]


def test_ut_st_56_bool_in_e_tries_every_assignment(write_smt, results_root, fake_z3):
    formula = write_smt(BOOL_FORMULA)
    calls = fake_z3([("UNSAT", None)])
    assert _sample(formula, results_root) == set()
    assert len(calls) == 2
    rows = _read_rows(_results_dir(results_root, formula) / "formula.csv")
    assert sorted(row["b"] for row in rows) == ["False", "True"]
    assert all(row["status"] == "UNSAT" for row in rows)


def test_ut_st_57_e_only_stops_at_num_samples(write_smt, results_root, fake_z3):
    formula = write_smt(BOOL_FORMULA)
    calls = fake_z3([("SAT", {"b": True})])
    assert _sample(formula, results_root, num_samples=1) == {frozenset({("b", True)})}
    assert len(calls) == 1


def test_ut_st_58_e_and_l_together(write_smt, results_root, fake_z3, fixed_mask):
    formula = write_smt("(declare-fun b () Bool)\n" + INT_FORMULA)
    calls = fake_z3([("SAT", {"b": True, "x": 0})])
    _sample(formula, results_root, theta=10, num_samples=1)
    assert "(= b " in Path(calls[0]).read_text()
    row = _read_rows(_results_dir(results_root, formula) / "formula.csv")[0]
    assert row["status"] == "SAT" and row["b"] == "True" and row["x"] == "0"


def test_ut_st_59_no_variables_gives_two_rows(write_smt, results_root, fake_z3):
    # Current behaviour, to report in the incident report: with E and L empty the
    # loop calls Z3 once and the final block calls it again.
    formula = write_smt(EMPTY_FORMULA)
    calls = fake_z3([("SAT", {})])
    _sample(formula, results_root)
    assert len(calls) == 2
    assert [row["status"] for row in _read_rows(_results_dir(results_root, formula) / "formula.csv")] == ["SAT", "SAT"]


def test_ut_st_60_no_variables_with_num_samples_one_gives_one_row(write_smt, results_root, fake_z3):
    formula = write_smt(EMPTY_FORMULA)
    calls = fake_z3([("SAT", {})])
    _sample(formula, results_root, num_samples=1)
    assert len(calls) == 1


def test_ut_st_61_real_variable_appears_only_with_the_value_from_z3(write_smt, results_root, fake_z3):
    formula = write_smt("(declare-fun r () Real)\n(check-sat)\n")
    calls = fake_z3([("SAT", {"r": "1/2"})])
    _sample(formula, results_root, num_samples=1)
    assert len(calls) == 1
    assert "(assert" not in Path(calls[0]).read_text()
    row = _read_rows(_results_dir(results_root, formula) / "formula.csv")[0]
    assert row["r"] == "1/2" and row["mask_var_pairs"] == "[]"


def test_ut_st_62_existing_sat_rows_count_for_num_samples(write_smt, results_root, fake_z3):
    formula = write_smt(BOOL_FORMULA)
    results_dir = _results_dir(results_root, formula)
    results_dir.mkdir()
    (results_dir / "formula.csv").write_text("status,b\nSAT,True\n")
    calls = fake_z3([("SAT", {"b": False})])
    assert _sample(formula, results_root, num_samples=1) == set()
    assert calls == []


def test_ut_st_63_existing_csv_gets_new_rows_without_a_second_header(write_smt, results_root, fake_z3):
    formula = write_smt(BOOL_FORMULA)
    fake_z3([("SAT", {"b": True})])
    _sample(formula, results_root, num_samples=1)
    _sample(formula, results_root, num_samples=2)
    lines = (_results_dir(results_root, formula) / "formula.csv").read_text().splitlines()
    assert sum(line.startswith("status,") for line in lines) == 1
    assert len(lines) == 3


@pytest.mark.parametrize(
    "name, expected",
    [("campioni", "campioni.csv"), ("out.CSV", "out.CSV"), ("run.txt", "run.csv")],
)
def test_ut_st_64_output_filename_gets_the_csv_suffix(write_smt, results_root, fake_z3, name, expected):
    formula = write_smt(BOOL_FORMULA)
    fake_z3([("SAT", {"b": True})])
    _sample(formula, results_root, num_samples=1, output_filename=name)
    assert (_results_dir(results_root, formula) / expected).exists()


def test_ut_st_65_results_go_next_to_the_benchmark_folder_without_results_root(write_smt, tmp_path, fake_z3):
    folder = tmp_path / "bench"
    folder.mkdir()
    formula = folder / "f.smt2"
    formula.write_text(BOOL_FORMULA)
    fake_z3([("SAT", {"b": True})])
    st.intervalGuidedSampler(str(formula), num_samples=1)
    assert (tmp_path / "bench_results_interval_guided_sampler_cov50" / "f.csv").exists()


def test_ut_st_66_explicit_free_vars_skip_the_extraction(write_smt, results_root, fake_z3):
    formula = write_smt(BOOL_FORMULA)
    calls = fake_z3([("SAT", {"b": True})])
    _sample(formula, results_root, free_vars=[])
    # The formula declares b, but the given empty list is used: no assignment
    # of b is written and the CSV has no b column.
    assert "(= b " not in Path(calls[0]).read_text()
    rows = _read_rows(_results_dir(results_root, formula) / "formula.csv")
    assert all("b" not in row for row in rows)


def test_ut_st_67_zero_timeout_stops_before_any_call(write_smt, results_root, fake_z3):
    formula = write_smt(BOOL_FORMULA)
    calls = fake_z3([("SAT", {"b": True})])
    assert _sample(formula, results_root, timeout=0) == set()
    assert calls == []


def _expire_after(monkeypatch, checks):
    """Make _timeout_expired answer False for the first `checks` calls, then True."""
    counter = {"n": 0}

    def expired(deadline):
        counter["n"] += 1
        return counter["n"] > checks

    monkeypatch.setattr(st, "_timeout_expired", expired)


def test_ut_st_68_timeout_between_assignments(write_smt, results_root, fake_z3, monkeypatch):
    formula = write_smt(BOOL_FORMULA)
    calls = fake_z3([("UNSAT", None)])
    # Checks for variable b and for the first assignment pass; the check
    # before the second assignment expires.
    _expire_after(monkeypatch, 2)
    _sample(formula, results_root, timeout=60)
    assert len(calls) == 1


def test_ut_st_69_timeout_inside_the_l_loop(write_smt, results_root, fake_z3, fixed_mask, monkeypatch):
    formula = write_smt(INT_FORMULA)
    calls = fake_z3([("UNSAT", None)])
    # Variable check, assignment check, then three iterations of the L loop.
    _expire_after(monkeypatch, 5)
    _sample(formula, results_root, theta=10, timeout=60)
    assert len(calls) == 3


def test_ut_st_70_timeout_before_the_final_call_without_variables(write_smt, results_root, fake_z3, monkeypatch):
    formula = write_smt(EMPTY_FORMULA)
    calls = fake_z3([("UNSAT", None)])
    # Assignment check passes; the check before the final call expires.
    _expire_after(monkeypatch, 1)
    _sample(formula, results_root, timeout=60)
    assert len(calls) == 1


def test_ut_st_71_keyboard_interrupt_keeps_saved_rows(write_smt, results_root, monkeypatch, fixed_mask):
    formula = write_smt(INT_FORMULA)
    answers = iter([("UNSAT", None)])

    def fake(path, timeout_ms=None):
        try:
            return next(answers)
        except StopIteration:
            raise KeyboardInterrupt from None

    monkeypatch.setattr(st, "run_z3_and_get_model", fake)
    with pytest.raises(KeyboardInterrupt):
        _sample(formula, results_root, theta=10)
    rows = _read_rows(_results_dir(results_root, formula) / "formula.csv")
    assert [row["status"] for row in rows] == ["UNSAT"]


def test_ut_st_72_string_in_l_gets_a_string_mask(write_smt, results_root, fake_z3, fixed_mask):
    formula = write_smt("(declare-fun s () String)\n(check-sat)\n")
    calls = fake_z3([("SAT", {"s": '"a"'})])
    _sample(formula, results_root, num_samples=1)
    content = Path(calls[0]).read_text()
    assert ";; STRING_INTERVAL_MASK_START s" in content
    assert "(<= (str.len s) 54)" in content
    assert fixed_mask[0][:2] == (0, st._total_strings_up_to_length(54) - 1)
