"""Check the exact block inequalities used by the P5 proofs."""
from fractions import Fraction
from math import ceil
from random import Random


def triangular(n):
    return n * (n + 1) // 2


def check_sequence(sequence):
    endpoints = [0, *(1 << ceil((1 << k) * s) for k, s in enumerate(sequence))]
    widths = [end - start for start, end in zip(endpoints, endpoints[1:])]
    ceiling = [1 << (ceil((1 << k) * max(sequence[k:])) + 1) for k in range(len(sequence))]
    candidates = [tuple(2 * value ** 2 for value in ceiling),
                  tuple(2 << (12 * (1 << k)) for k in range(len(sequence)))]
    if all(s >= next_s for s, next_s in zip(sequence, sequence[1:])):
        candidates.append(tuple(2 * n ** 2 for n in endpoints[1:]))
    rows = 0
    for coefficients in candidates:
        preceding = 0
        for k, width in enumerate(widths[:-1]):
            assert widths[k + 1] >= width
            preceding += coefficients[k] * triangular(width)
            offsets = {0, 1, width // 2, width - 1}
            for t in offsets:
                endpoint = endpoints[k + 1] + t
                assert endpoint > endpoints[k] + t
                assert endpoint < endpoints[k + 2]
                if t == width - 1:
                    assert endpoints[k + 2] > endpoint
                lhs = (coefficients[k] * (t + 1)) ** 2
                rhs = preceding + coefficients[k + 1] * triangular(t + 1)
                assert lhs >= rhs
                rows += 1
    return rows


def check_flat_blocks(sequence):
    exponents = [ceil((1 << k) * s) for k, s in enumerate(sequence)]
    checks = 0
    prior = 0
    for exponent, next_exponent in zip(exponents, exponents[1:]):
        own = 1 << (2 * exponent)
        prior += own
        visible = 1 << (2 * exponent - next_exponent)
        assert visible <= 1 << next_exponent
        assert visible * (1 << next_exponent) == own
        assert prior + own <= 3 * own
        checks += 1
    return checks


if __name__ == "__main__":
    rng = Random(20261127)
    rows, flat = 0, 0
    for _ in range(30):
        samples = [Fraction(rng.randrange(64), 64) + 4 for _ in range(9)]
        ordered = sorted(samples, reverse=True)
        rows += check_sequence(samples)
        rows += check_sequence(ordered)
        flat += check_flat_blocks(ordered)
    print(f"Strict interpolation: {rows} integer row checks across 60 inputs.")
    print(f"Constant blocks: {flat} balanced-prefix checks across 30 inputs.")
