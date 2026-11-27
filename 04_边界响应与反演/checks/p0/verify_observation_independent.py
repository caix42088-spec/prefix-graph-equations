"""Exact interval certificate for the observations (0, 1, 23), with p=2 and d=3.

Run directly with Python 3.9 or newer. No floating-point operations or
third-party packages are used. Bounds on x use units of 1 / SCALE.
"""

from fractions import Fraction
from itertools import accumulate
from math import ceil, floor, isqrt


SCALE = 100_000
Interval = tuple[Fraction, Fraction]


def ceil_sqrt(value: int) -> int:
    root = isqrt(value)
    return root if root * root == value else root + 1


def enclose_minimum() -> list[Interval]:
    # x=1 is a subsolution. The supersolution x_n=n+6 has row margin
    # (n+6)^2 - sum_{j=0}^{n+3}(j+6) = (n^2+5n+12)/2 > 0 for all n.
    lower = [SCALE] * 78
    upper = [(n + 6) * SCALE for n in range(78)]
    for _ in range(18):
        # Both complete prefix sums are from the previous iteration.
        lower_sums = list(accumulate(lower))[3:]
        upper_sums = list(accumulate(upper))[3:]
        lower = [isqrt(SCALE * total) for total in lower_sums]
        upper = [ceil_sqrt(SCALE * total) for total in upper_sums]
        assert all(0 < lo <= hi for lo, hi in zip(lower, upper))
    assert len(lower) == len(upper) == 24
    return [(Fraction(lo, SCALE), Fraction(hi, SCALE))
            for lo, hi in zip(lower, upper)]


def product(left: Interval, right: Interval) -> Interval:
    corners = [x * y for x in left for y in right]
    return min(corners), max(corners)


def enclose_derivative(values: list[Interval]) -> Interval:
    # z is the derivative in x_2 with x_0,x_1 fixed. The special zeroth
    # row, x_3=x_0^2-x_0-x_1-x_2, gives z_3=-1.
    z = [(Fraction(v), Fraction(v)) for v in (0, 0, 1, -1)]
    for n in range(1, 21):
        current = product(values[n], z[n])
        previous = product(values[n - 1], z[n - 1])
        z.append((2 * (current[0] - previous[1]),
                  2 * (current[1] - previous[0])))
    assert len(z) == 24
    return z[23]


def main() -> None:
    lower, upper = enclose_derivative(enclose_minimum())
    enclosure = floor(lower), ceil(upper)
    assert lower <= upper < -1_700_000_000
    assert enclosure == (-1_708_817_578, -1_708_419_658)
    print(f"Exact rational lower bound: {lower}")
    print(f"Exact rational upper bound: {upper}")
    print(f"Outward integer enclosure of z_23: {enclosure}")

    # For h(n)=A*2^(n/3) the analytic coefficient limit in the paper gives
    # s_(n+3)=2*s_n. This checks its finite propagation in log coordinates.
    limiting_derivatives = [0, 0, 1, 0]
    for n in range(1, 21):
        limiting_derivatives.append(2 * limiting_derivatives[n])
    assert limiting_derivatives[23] == 2**7
    print(f"Large-profile limiting derivative: {limiting_derivatives[23]}")


if __name__ == "__main__":
    main()
