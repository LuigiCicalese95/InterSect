"""Run the system test cases and write their outcomes to output/system_testing_pre.

The cases are those of tests/system (TC_01-TC_20 of the test plan). The script
runs them with pytest, so the fixtures, the seed and the watchdog are the same
as in the suite, and writes one row per case to outcomes.csv.

Usage, from any folder: python _scripts/run_system_tests.py
"""
import csv
import re
import sys
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[1]
SYSTEM_TESTS = REPO_ROOT / "tests" / "system"
OUTPUT_DIR = REPO_ROOT / "output" / "system_testing_pre"
OUTPUT_FILE = OUTPUT_DIR / "outcomes.csv"
CASE_ID = re.compile(r"test_tc_(\d+)_")


class OutcomeRecorder:
    """pytest plugin that keeps the outcome of the call phase of every case."""

    def __init__(self):
        self.rows = []

    def pytest_runtest_logreport(self, report):
        failed_setup = report.when == "setup" and report.failed
        if report.when != "call" and not failed_setup:
            return
        if hasattr(report, "wasxfail"):
            outcome = "xpassed" if report.passed else "xfailed"
        else:
            outcome = report.outcome
        match = CASE_ID.search(report.nodeid)
        self.rows.append(
            {
                "case_id": f"TC_{match.group(1)}" if match else "",
                "test": report.nodeid.split("::")[-1],
                "outcome": outcome,
                "duration_s": f"{report.duration:.2f}",
            }
        )


def main():
    recorder = OutcomeRecorder()
    exit_code = pytest.main([str(SYSTEM_TESTS), "-q", "--no-cov"], plugins=[recorder])
    OUTPUT_DIR.mkdir(parents=True, exist_ok=True)
    rows = sorted(recorder.rows, key=lambda row: row["case_id"])
    with OUTPUT_FILE.open("w", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=["case_id", "test", "outcome", "duration_s"])
        writer.writeheader()
        writer.writerows(rows)
    print(f"{len(rows)} outcomes written to {OUTPUT_FILE.relative_to(REPO_ROOT)}")
    return int(exit_code)


if __name__ == "__main__":
    sys.exit(main())
