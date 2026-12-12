"""Shared fixtures of the test suite.

The fixtures cover the points of the test plan (section 5.2):
a fixed seed, a temporary results_root, and the substitution of
run_z3_and_get_model on the name imported by solver_utils_typed.
"""
import faulthandler
import random
from pathlib import Path

import numpy as np
import pytest

SEED = 1
# Some sampler loops have no iteration cap. If a change makes a seeded case
# diverge, stop the run with a traceback instead of hanging.
WATCHDOG_SECONDS = 120
SAMPLER_TMP_DIR = Path(__file__).resolve().parents[1] / "tmp"


@pytest.fixture(autouse=True)
def seed_generators():
    """Seed the generators used in the test process before every test.

    Process pool workers do not get this seed per test. With the fork start
    method (Linux, so GitHub Actions) they inherit the state of the test
    process; with spawn (macOS, Windows) they start from an unseeded state.
    Tests must not depend on values generated inside the workers.
    """
    random.seed(SEED)
    np.random.seed(SEED)


@pytest.fixture(autouse=True)
def watchdog():
    faulthandler.dump_traceback_later(WATCHDOG_SECONDS, exit=True)
    yield
    faulthandler.cancel_dump_traceback_later()


@pytest.fixture(autouse=True)
def clean_sampler_tmp():
    """Remove the formula copies that the sampler leaves in the repository tmp/ folder."""
    before = set(SAMPLER_TMP_DIR.glob("tmp_*.smt2")) if SAMPLER_TMP_DIR.exists() else set()
    yield
    if SAMPLER_TMP_DIR.exists():
        for leftover in set(SAMPLER_TMP_DIR.glob("tmp_*.smt2")) - before:
            leftover.unlink(missing_ok=True)


@pytest.fixture
def results_root(tmp_path):
    """Empty directory to pass as results_root, so no test writes in benchmarks/."""
    root = tmp_path / "results"
    root.mkdir()
    return root


@pytest.fixture
def write_smt(tmp_path):
    """Return a function that writes an SMT-LIB formula and returns its path."""

    def _write(content, name="formula.smt2"):
        path = tmp_path / name
        path.write_text(content)
        return path

    return _write


@pytest.fixture
def fake_z3(monkeypatch):
    """Replace run_z3_and_get_model as seen by solver_utils_typed.

    The module uses `from solver_utils import run_z3_and_get_model`, so the
    replacement must be on solver_utils_typed, not on solver_utils.
    Usage: calls = fake_z3([("SAT", {...}), ("UNSAT", None)]). Each call of the
    sampler takes the next answer; the last one repeats. calls lists the
    paths received.
    """
    import solver_utils_typed

    def install(answers):
        if not answers:
            raise ValueError("fake_z3 needs at least one answer")
        remaining = list(answers)
        calls = []

        def fake(smt_filepath, timeout_ms=None):
            calls.append(smt_filepath)
            return remaining.pop(0) if len(remaining) > 1 else remaining[0]

        monkeypatch.setattr(solver_utils_typed, "run_z3_and_get_model", fake)
        return calls

    return install
