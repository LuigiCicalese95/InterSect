"""Checks of the test infrastructure itself (conftest fixtures and configuration)."""
import random
import sys
from pathlib import Path

import numpy as np
import pytest

import solver_utils
import solver_utils_typed

REPO_ROOT = Path(__file__).resolve().parents[2]


def test_scripts_directory_is_importable_by_bare_name():
    assert Path(solver_utils.__file__).parent == REPO_ROOT / "scripts"
    assert "scripts" in {Path(p).name for p in sys.path}


@pytest.mark.parametrize("repetition", [1, 2])
def test_generators_start_from_the_same_seed_in_every_test(repetition):
    assert random.random() == pytest.approx(0.13436424411240122)
    assert np.random.random() == pytest.approx(0.417022004702574)


def test_results_root_is_an_empty_temporary_directory(results_root):
    assert results_root.is_dir()
    assert list(results_root.iterdir()) == []
    assert REPO_ROOT not in results_root.parents


def test_write_smt_writes_the_formula_in_the_temporary_directory(write_smt, results_root):
    path = write_smt("(declare-fun x () Int)\n")
    assert path.read_text() == "(declare-fun x () Int)\n"
    assert path.parent == results_root.parent


def test_fake_z3_replaces_the_name_imported_by_solver_utils_typed(fake_z3):
    original = solver_utils.run_z3_and_get_model
    calls = fake_z3([("SAT", {"x": 1}), ("UNSAT", None)])
    assert solver_utils_typed.run_z3_and_get_model("a.smt2") == ("SAT", {"x": 1})
    assert solver_utils_typed.run_z3_and_get_model("b.smt2") == ("UNSAT", None)
    assert solver_utils_typed.run_z3_and_get_model("c.smt2") == ("UNSAT", None)
    assert calls == ["a.smt2", "b.smt2", "c.smt2"]
    assert solver_utils.run_z3_and_get_model is original

