"""Finite phase-locked checks for P13 at p=2."""
import runpy
from math import log
from pathlib import Path

helper = Path(__file__).with_name('verify_plateau_derivative.py')
tests = runpy.run_path(str(helper))
dirichlet = tests['dirichlet']
tail_constants = tests['tail_constants']


def case(width, rank):
    gamma = 1 + log(tail_constants(width)[rank - 1], 2)
    vector = (1.0,) * width
    base = dirichlet(vector, 27)[0]
    samples = []
    for exponent in [6, 8, 10, 12, 14, 16]:
        t = 2.0 ** -exponent
        split = tuple(1.0 if r < rank - 1 else 1.0 + t for r in range(width))
        error = dirichlet(split, exponent + 11)[0] - base
        assert error > 0
        samples.append(error / t ** gamma)
    assert max(samples) / min(samples) < 1.3
    effective = gamma - log(samples[-1] / samples[-2], 2) / 2
    assert abs(effective - gamma) < 0.009
    return gamma, effective, samples[-1]


if __name__ == "__main__":
    for width, rank in [(2, 2), (3, 2), (3, 3), (4, 4)]:
        expected, measured, coefficient = case(width, rank)
        print(f"d={width}, rank={rank}: gamma={expected:.7f}, "
              f"last log-log slope={measured:.7f}, normalized={coefficient:.7f}")
