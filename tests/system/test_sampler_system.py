"""System tests of intervalGuidedSampler, cases TC_01-TC_20 of the test plan (section 5.5).

Test identifiers follow the test plan: TC_nn is test_tc_nn_*.
Every case runs the real sampler with Z3 on a minimal formula and checks the CSV:
the run ends, status is SAT, UNSAT or UNKNOWN, the columns are those of section 2.3
of the reverse engineering, and the stop condition of the case is met. The oracle
does not fix the values of the model.
Seed, watchdog, tmp/ cleanup, results_root and write_smt come from tests/conftest.py.
"""
import ast
import csv
import time
from pathlib import Path

import pytest
import z3

import solver_utils_typed as st

BASE_COLUMNS = ["status", "mask_var_pairs", "mask_bounds", "time"]

# Masks: create_mask_with_coverage has no iteration cap. Measured on this code,
# it ends only with band width 1 (delta * domain size < 2) and with at least
# about 30 values, so that one value moves the coverage by less than 2 points.
# The Int and BitVec cases in L use domains of 31 or 32 values and the default delta.
# TC_01: x Int between 0 and 30.
INT_FORMULA = "(declare-fun x () Int)\n(assert (>= x 0))\n(assert (<= x 30))\n(check-sat)\n"
STRING_FORMULA = "(declare-fun s () String)\n(check-sat)\n"
TC_01_PARAMS = {"theta": 10, "coverage": 50, "delta": 0.005, "timeout": 5, "num_samples": 1}


@pytest.fixture
def z3_calls(monkeypatch):
    """Count the calls to Z3 made by the sampler; the real solver still answers."""
    calls = []
    real = st.run_z3_and_get_model

    def spy(smt_filepath, timeout_ms=None):
        calls.append(smt_filepath)
        return real(smt_filepath, timeout_ms=timeout_ms)

    monkeypatch.setattr(st, "run_z3_and_get_model", spy)
    return calls


def _run(formula, results_root, **params):
    return st.intervalGuidedSampler(str(formula), results_root=str(results_root), **params)


def _csv_path(formula, results_root, name=None):
    folder = results_root / f"{Path(formula).parent.name}_results_interval_guided_sampler_cov50"
    return folder / (name or f"{Path(formula).stem}.csv")


def _read_csv(path):
    with path.open(newline="") as handle:
        reader = csv.DictReader(handle)
        return reader.fieldnames, list(reader)


def _csv_files(results_root):
    return list(results_root.rglob("*.csv"))


def _mask_variables(row):
    return [name for name, _ in ast.literal_eval(row["mask_var_pairs"])]


def _assert_rows(path, variables, statuses):
    """Check the columns and the status sequence of the CSV, then return its rows."""
    columns, rows = _read_csv(path)
    # One column per free variable, in no fixed order.
    assert columns[:4] == BASE_COLUMNS and sorted(columns[4:]) == sorted(variables)
    assert [row["status"] for row in rows] == statuses
    return rows


# --- valid frames -----------------------------------------------------------

def test_tc_01_int_in_l_one_sat_sample(write_smt, results_root):
    formula = write_smt(INT_FORMULA)
    samples = _run(formula, results_root, **TC_01_PARAMS)
    rows = _assert_rows(_csv_path(formula, results_root), ["x"], ["SAT"])
    assert len(samples) == 1
    assert _mask_variables(rows[0]) == ["x"]
    assert 0 <= int(rows[0]["x"]) <= 30


def test_tc_02_int_in_e(write_smt, results_root):
    formula = write_smt("(declare-fun x () Int)\n(assert (>= x 0))\n(assert (<= x 3))\n(check-sat)\n")
    _run(formula, results_root, theta=256, timeout=5, num_samples=1)
    rows = _assert_rows(_csv_path(formula, results_root), ["x"], ["SAT"])
    # A variable in E gets an assignment, not a mask.
    assert _mask_variables(rows[0]) == []
    assert 0 <= int(rows[0]["x"]) <= 3


def test_tc_03_bool_without_constraints(write_smt, results_root):
    formula = write_smt("(declare-fun b () Bool)\n(check-sat)\n")
    _run(formula, results_root, timeout=5, num_samples=1)
    rows = _assert_rows(_csv_path(formula, results_root), ["b"], ["SAT"])
    assert _mask_variables(rows[0]) == []
    assert rows[0]["b"] in {"True", "False"}


def _assert_string_case(formula, results_root, **params):
    # With the default non-recursive helpers one Z3 call on this formula takes
    # 50-160 s, beyond the timeout and the watchdog; the recursive ones answer
    # in milliseconds. To report in the incident report.
    timeout = 10
    start = time.perf_counter()
    _run(formula, results_root, U=50, timeout=timeout, num_samples=1, use_recursive_string_helpers=True, **params)
    # The timeout is checked between attempts, so one running Z3 call may exceed it.
    assert time.perf_counter() - start < timeout + 5
    columns, rows = _read_csv(_csv_path(formula, results_root))
    assert columns == BASE_COLUMNS + ["s"]
    statuses = [row["status"] for row in rows]
    assert statuses and set(statuses) <= {"SAT", "UNSAT"}
    if "SAT" in statuses:
        assert statuses.index("SAT") == len(statuses) - 1


def test_tc_04_string_in_l(write_smt, results_root):
    _assert_string_case(write_smt(STRING_FORMULA), results_root)


@pytest.mark.xfail(
    raises=z3.Z3Exception,
    strict=True,
    reason="Defect to report: the BitVec mask uses Int comparisons, Z3 rejects it with a sort mismatch",
)
def test_tc_05_bitvec_in_l(write_smt, results_root):
    # 5 bits, 32 values: with 4 bits the mask generation does not end.
    formula = write_smt("(declare-fun v () (_ BitVec 5))\n(check-sat)\n")
    _run(formula, results_root, theta=2, timeout=5, num_samples=1)
    rows = _assert_rows(_csv_path(formula, results_root), ["v"], ["SAT"])
    assert _mask_variables(rows[0]) == ["v"]


def test_tc_06_zero_timeout_returns_at_once(write_smt, results_root, z3_calls):
    formula = write_smt(INT_FORMULA)
    params = {**TC_01_PARAMS, "timeout": 0}
    assert _run(formula, results_root, **params) == set()
    assert z3_calls == []
    assert not _csv_path(formula, results_root).exists()


def test_tc_07_existing_csv_reaches_num_samples(write_smt, results_root, z3_calls):
    formula = write_smt(INT_FORMULA)
    csv_path = _csv_path(formula, results_root)
    csv_path.parent.mkdir()
    existing = "status,mask_var_pairs,mask_bounds,time,x\nSAT,[],[],0.1,7\n"
    csv_path.write_text(existing)
    assert _run(formula, results_root, **TC_01_PARAMS) == set()
    assert z3_calls == []
    assert csv_path.read_text() == existing


def test_tc_08_unsat_stops_with_the_bayesian_test(write_smt, results_root):
    # The contradiction is written in a form the bound parser does not read,
    # so x keeps the declared domain 0..30 and goes to L with theta 1.
    formula = write_smt(
        "(declare-fun x () Int)\n(assert (>= x 0))\n(assert (<= x 30))\n(assert (= (* 2 x) 3))\n(check-sat)\n"
    )
    samples = _run(formula, results_root, theta=1, coverage=50, delta=0.005, timeout=30)
    assert samples == set()
    _assert_rows(_csv_path(formula, results_root), ["x"], ["UNSAT"] * 20)


def test_tc_14_masks_in_a_process_pool(write_smt, results_root):
    formula = write_smt(INT_FORMULA)
    _run(formula, results_root, threads=2, **TC_01_PARAMS)
    # The seed of the test process does not reach the workers: values are not checked.
    _assert_rows(_csv_path(formula, results_root), ["x"], ["SAT"])


def test_tc_15_real_variable_without_masks(write_smt, results_root):
    formula = write_smt("(declare-fun x () Real)\n(assert (> x 1.5))\n(check-sat)\n")
    _run(formula, results_root, timeout=5, num_samples=1)
    rows = _assert_rows(_csv_path(formula, results_root), ["x"], ["SAT"])
    assert _mask_variables(rows[0]) == []
    assert rows[0]["x"] != ""


def test_tc_16_int_in_e_and_int_in_l(write_smt, results_root):
    formula = write_smt(
        "(declare-fun x () Int)\n(declare-fun y () Int)\n"
        "(assert (>= x 0))\n(assert (<= x 3))\n(assert (>= y 0))\n(assert (<= y 30))\n(check-sat)\n"
    )
    _run(formula, results_root, theta=10, coverage=50, delta=0.005, timeout=5, num_samples=1)
    rows = _assert_rows(_csv_path(formula, results_root), ["x", "y"], ["SAT"])
    assert 0 <= int(rows[0]["x"]) <= 3
    assert 0 <= int(rows[0]["y"]) <= 30
    assert _mask_variables(rows[0]) == ["y"]


def test_tc_17_no_free_variables_gives_two_rows(write_smt, results_root):
    # Current behaviour, to report in the incident report: one row from the loop
    # over the assignments and one from the final block.
    formula = write_smt("(assert (> 3 2))\n(check-sat)\n")
    _run(formula, results_root, timeout=5)
    _assert_rows(_csv_path(formula, results_root), [], ["SAT", "SAT"])


def test_tc_18_output_filename_gets_the_csv_suffix(write_smt, results_root):
    formula = write_smt(INT_FORMULA)
    _run(formula, results_root, output_filename="campioni", **TC_01_PARAMS)
    _assert_rows(_csv_path(formula, results_root, name="campioni.csv"), ["x"], ["SAT"])
    assert [path.name for path in _csv_files(results_root)] == ["campioni.csv"]


def test_tc_19_string_in_l_with_lex_order(write_smt, results_root):
    _assert_string_case(write_smt(STRING_FORMULA), results_root, string_order="lex")


# --- invalid frames: one invalid choice, the others from TC_01 --------------

def test_tc_09_missing_file(tmp_path, results_root):
    with pytest.raises(FileNotFoundError):
        _run(tmp_path / "missing.smt2", results_root, **TC_01_PARAMS)
    assert _csv_files(results_root) == []


def _assert_rejected(write_smt, results_root, error, **params):
    formula = write_smt(INT_FORMULA)
    with pytest.raises(error):
        _run(formula, results_root, **{**TC_01_PARAMS, **params})
    assert _csv_files(results_root) == []


def test_tc_10_num_samples_zero(write_smt, results_root):
    _assert_rejected(write_smt, results_root, ValueError, num_samples=0)


def test_tc_11_num_samples_not_integer(write_smt, results_root):
    _assert_rejected(write_smt, results_root, TypeError, num_samples=1.5)


def test_tc_12_negative_timeout(write_smt, results_root):
    _assert_rejected(write_smt, results_root, ValueError, timeout=-1)


def test_tc_13_timeout_not_numeric(write_smt, results_root):
    _assert_rejected(write_smt, results_root, TypeError, timeout="5")


def test_tc_20_unknown_string_order(write_smt, results_root):
    _assert_rejected(write_smt, results_root, ValueError, string_order="x")
