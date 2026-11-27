"""Verify the d=3 observation counterexample using rigorous intervals."""
from fractions import Fraction
from math import isqrt


def ceil_sqrt(n):
    root = isqrt(n)
    return root + int(root * root < n)


def intervals_for_minimum(width, last, iterations, scale):
    lower = [scale] * (last + width * iterations + 1)
    upper = [scale * (n + width + 3) for n in range(len(lower))]
    for _ in range(iterations):
        pref_lower, pref_upper = [], []
        lower_sum = upper_sum = 0
        for lo, hi in zip(lower, upper):
            lower_sum += lo
            upper_sum += hi
            pref_lower.append(lower_sum)
            pref_upper.append(upper_sum)
        lower = [isqrt(scale * pref_lower[n + width]) for n in range(len(lower) - width)]
        upper = [ceil_sqrt(scale * pref_upper[n + width]) for n in range(len(upper) - width)]
    return [(Fraction(lo, scale), Fraction(hi, scale)) for lo, hi in zip(lower, upper)]


def prod_interval(first, second):
    corners = [a * b for a in first for b in second]
    return min(corners), max(corners)


def check_three_observations():
    x = intervals_for_minimum(3, 23, 18, 100000)
    z = [(Fraction(n), Fraction(n)) for n in (0, 0, 1, -1)]
    for n in range(1, 21):
        own = prod_interval(x[n], z[n])
        neighbor = prod_interval(x[n - 1], z[n - 1])
        z.append((2 * (own[0] - neighbor[1]), 2 * (own[1] - neighbor[0])))
    assert len(z) == 24
    assert z[23][1] < -1700000000
    return z[23]


def verify_backward_counts():
    for width in range(1, 8):
        for margin in range(1, 40):
            left = max(0, 40 - margin)
            bounds = [max(0, (40 - n + width - 1) // width) for n in range(left, left + width)]
            assert min(bounds) == margin // width


if __name__ == "__main__":
    lo, hi = check_three_observations()
    verify_backward_counts()
    print(f"d=3, p=2: certified derivative lies in [{float(lo):.5f}, {float(hi):.5f}]")
    print("Checked 273 distance / width cases in the sharp backward transfer bound.")
