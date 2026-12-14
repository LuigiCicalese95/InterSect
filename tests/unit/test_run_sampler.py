"""Unit test for scripts/run_sampler.py (UT_RS_nn).

main is not run for real: with timeout 300 it would last up to five minutes.
The test replaces intervalGuidedSampler and checks the arguments.
"""
import run_sampler


def test_ut_rs_01_main_calls_the_sampler_with_the_example_parameters(monkeypatch):
    calls = []
    monkeypatch.setattr(run_sampler, "intervalGuidedSampler", lambda *args, **kwargs: calls.append((args, kwargs)))
    run_sampler.main()
    assert calls == [
        (
            ("benchmarks/slacks-80/10-12.slack.smt2",),
            {
                "theta": 256,
                "coverage": 50,
                "delta": 0.0050,
                "U": 2**256 - 1,
                "timeout": 300,
                "threads": 60,
            },
        )
    ]
