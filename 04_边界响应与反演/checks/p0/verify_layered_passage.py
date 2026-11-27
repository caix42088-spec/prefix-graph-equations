"""Finite checks for the layered passage calculations."""
from itertools import product
from math import comb, log
from random import Random


def matrix(cuts, width):
    return [[int(j < cut) for j in range(width)] for cut in cuts]


def multiply(left, right):
    return [[sum(x * y for x, y in zip(row, column)) for column in zip(*right)]
            for row in left]


def count_word(word, width):
    row = [[1] * width]
    for layer in word:
        row = multiply(row, layer)
    return sum(row[0])


def check_counts():
    checked = 0
    for d in range(2, 6):
        triangle = matrix(range(1, d + 1), d)
        complete = matrix([d] * d, d)
        for flags in product((0, 1), repeat=9):
            runs, length = [], 0
            for completed in flags:
                if completed:
                    runs.append(length)
                    length = 0
                else:
                    length += 1
            runs.append(length)
            expected = 1
            for run in runs:
                expected *= comb(run + d, d - 1)
            word = [complete if completed else triangle for completed in flags]
            assert count_word(word, d) == expected
            checked += 1

    a = multiply(matrix((2, 3), 3), matrix((1, 1, 2), 2))
    b = multiply(matrix((1, 3), 3), matrix((1, 2, 2), 2))
    assert a == [[2, 0], [3, 1]]
    assert b == [[1, 0], [3, 2]]
    for m in range(1, 65):
        aa, bb = [[1, 0], [0, 1]], [[1, 0], [0, 1]]
        for _ in range(m):
            aa, bb = multiply(aa, a), multiply(bb, b)
        growth = 2 ** m
        assert multiply(aa, bb) == [[growth, 0], [6 * (growth - 1), growth]]
        assert count_word([aa, matrix([2, 2], 2), bb], 2) >= growth ** 2
    for d in range(3, 8):
        gate = matrix([0] * (d - 1) + [d], d)
        ordinary = matrix([d - 1] * (d - 1) + [d], d)
        for layers in range(1, 150):
            word = [gate if int(k ** 0.5) ** 2 == k else ordinary for k in range(1, layers + 1)]
            tail = layers - int(layers ** 0.5) ** 2
            assert count_word(word, d) == count_word([ordinary] * tail, d)
    return checked


def minimum_for_cut(p, phi, cap):
    values = [1.0] * (cap + 1)
    for _ in range(360):
        sums = [0.0]
        for value in values:
            sums.append(sums[-1] + value)
        following = [sums[min(phi[n], cap) + 1] ** (1 / p) for n in range(cap + 1)]
        if max(abs(a - b) / a for a, b in zip(values, following)) < 1e-14:
            return following, sums
        values = following
    return values, sums


def check_kernel():
    rng = Random(20261127)
    p, d, number_of_layers = 2.0, 4, 124
    cuts = [tuple(sorted(rng.randrange(d + 1) for _ in range(d - 1))) + (d,)
            for _ in range(number_of_layers)]
    phi = [d] + [(k + 1) * d + cut for k, row in enumerate(cuts) for cut in row]
    cap = 4 * (number_of_layers - 1)
    x, prefix = minimum_for_cut(p, phi, cap)
    checked = 0
    for k in [18, 38, 72, 112]:
        hi = d * k
        inverse_scale = 1 / ((p - 1) * (1 + hi))
        largest = 0.0
        for reach in range(hi + 1, hi + d + 1):
            horizon = [0.0] * (hi + d + 1)
            horizon[reach] = 1.0
            count = sum(phi[i] >= reach for i in range(hi - d + 1, hi + 1))
            for _ in range(260):
                sums = [0.0]
                for i, value in enumerate(horizon):
                    sums.append(sums[-1] + x[i] * value)
                next_horizon = [sums[phi[i] + 1] / (p * prefix[phi[i] + 1]) for i in range(hi + 1)]
                horizon = next_horizon + horizon[hi + 1:]
            for i in range(hi - d + 1, hi + 1):
                claimed = inverse_scale * (int(phi[i] >= reach) + inverse_scale * count)
                largest = max(largest, abs(horizon[i] / claimed - 1))
                checked += 1
        assert largest < 3 * log(k) / k
        print(f"layer {k}: max relative deviation {largest:.5f}")
    return checked


if __name__ == "__main__":
    print(f"Exact T/J identities: {check_counts()}; both sharp-width examples checked.")
    print(f"Finite hitting comparisons: {check_kernel()}.")
