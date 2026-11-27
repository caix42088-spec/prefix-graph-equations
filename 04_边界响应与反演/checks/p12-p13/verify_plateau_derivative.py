"""Finite Dirichlet checks of the closed-cone derivative, including wrapped plateaus."""
from math import exp, isclose, log, log1p

BETA = 0.5


def log_add(a, b):
    high, low = (a, b) if a >= b else (b, a)
    if high == float("-inf"):
        return high
    return high + log1p(exp(low - high))


def prefixes(values):
    result = []
    current = float("-inf")
    for value in values:
        current = log_add(current, value)
        result.append(current)
    return result


def height(vector, index):
    layer, residue = divmod(index, len(vector))
    return 2.0 ** layer * vector[residue]


def plateau_rank(vector, index):
    offset = 0
    value = height(vector, index)
    while height(vector, index - offset - 1) == value:
        offset += 1
        assert offset < len(vector)
    return offset


def tail_constants(width):
    c = [1.0]
    for _ in range(1, width):
        c.append((1 + (1 + 4 * sum(c)) ** 0.5) / 2)
    return c


def dirichlet(vector, layers):
    width = len(vector)
    cutoff = layers * width
    coefficients = tail_constants(width)
    tail = [height(vector, n) + log(coefficients[plateau_rank(vector, n)])
            for n in range(cutoff, cutoff + width)]
    values = [height(vector, n) for n in range(cutoff)] + tail
    for _ in range(145):
        prefix = prefixes(values)
        values = [BETA * prefix[n + width] for n in range(cutoff)] + tail
    return values


def derivative(vector, layers):
    width = len(vector)
    cutoff = layers * width
    values = dirichlet(vector, layers)
    prefix = prefixes(values)
    rows = [[BETA * exp(values[j] - prefix[n + width]) for j in range(n + width + 1)]
            for n in range(cutoff)]
    columns = []
    for residue in range(width):
        tail = [float(s == residue) for s in range(width)]
        values = [0.0] * cutoff + tail
        for _ in range(170):
            values = [sum(p * x for p, x in zip(row, values)) for row in rows] + tail
        columns.append([x * 2.0 ** layers for x in values[:width]])
    return columns


def check_rank():
    cases = [
        ((1.0, 1.0), {0}),
        ((1.0, 2.0), {1}),
        ((1.0, 1.0, 2.0), {2}),
        ((1.0, 1.0, 1.5), {0, 2}),
        ((1.0, 1.25, 1.5, 2.0), {1, 2, 3}),
        ((1.0, 1.25, 1.5, 1.75), {0, 1, 2, 3}),
    ]
    for vector, expected in cases:
        got = {n for n in range(len(vector)) if not plateau_rank(vector, n)}
        assert got == expected
        low, high = derivative(vector, 10), derivative(vector, 22)
        for r in range(len(vector)):
            if r in expected:
                assert min(high[r]) > 0
                assert max(abs(x - y) for x, y in zip(low[r], high[r])) < 0.04
            else:
                assert max(high[r]) < 0.004
                assert max(high[r]) < max(low[r]) * 0.12
        print(f"H={vector}, leaders={sorted(got)}, largest lost column:"
              f" {max((max(high[r]) for r in range(len(vector)) if r not in got), default=0):.7f}")


def check_continuity():
    h = (1.0, 1.0)
    base = derivative(h, 26)
    gaps = []
    for k in [4, 8, 12]:
        shifted = derivative((1.0, 1.0 + 2.0 ** -k), k + 13)
        error = max(abs(a - b) for u, v in zip(shifted, base) for a, b in zip(u, v))
        gaps.append(error)
    assert gaps[0] > gaps[1] > gaps[2] > 0
    assert gaps[-1] < gaps[0] / 10
    print("Splitting a plateau, max finite derivative column gaps:", [round(x, 8) for x in gaps])


if __name__ == "__main__":
    check_rank()
    check_continuity()
