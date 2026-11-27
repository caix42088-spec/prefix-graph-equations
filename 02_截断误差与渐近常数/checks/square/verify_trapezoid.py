"""Bound the square-recurrence constant using trapezoid sums and integer arithmetic.

A solves A(x)^2 = integral from 0 to min(2x, 1) of A, with A(x)/x -> 2.
Write C = A(1), D(x) = 2x - A(x), and mu = log(2) - 1/4. The constant
being enclosed is (1/2 + C^2/16 + integral of D(x)^2/(4x^5)) / (8 mu),
where the integral runs from 0 to 1.

A is increasing and concave. The composite trapezoid error on [0,y] is at
most h^2 (2-A'(y+))/8 <= (pi^2/6) h^2 y^2, using A'(0+) = 2. Since
the integral is at least y^2/pi, the trapezoid fixed point q satisfies
(1-r) A(i h) <= q_i <= A(i h), with r = pi^3/(6N^2) < 11/(2N^2).
"""

import argparse
import math
import time
from fractions import Fraction


def ceildiv(numerator, denominator):
    return -(-numerator // denominator)


def grid_iterates(n, scale, iterations, upper):
    # Store values multiplied by scale. The grid spacing is 1/n.
    unit = scale // n
    if upper:
        values = [2 * unit * i for i in range(n + 1)]
    else:
        values = [unit * i // 2 for i in range(n + 1)]
    for _ in range(iterations):
        previous_sum = 0
        radicands = [0]
        for value in values[1:]:
            radicands.append((2 * previous_sum + value) * (unit // 2))
            previous_sum += value
        if upper:
            values = [0] + [math.isqrt(radicands[min(2*i, n)] - 1) + 1
                            for i in range(1, n + 1)]
        else:
            values = [0] + [math.isqrt(radicands[min(2*i, n)])
                            for i in range(1, n + 1)]
    return values


def line_integral(n, i, left_deficit, right_deficit, scale):
    # Return numerator and denominator of scale * integral(line^2/(4x^5)).
    # The line connects the supplied deficits on [i/n,(i+1)/n].
    a = (i + 1) * left_deficit
    b = i * right_deficit
    numerator = n**4 * ((4*i + 3) * a*a + (4*i + 2) * a*b + (4*i + 1) * b*b)
    denominator = 48 * scale * (i * (i + 1))**4
    return numerator, denominator


def drift_bounds():
    # log(2) = 2 atanh(1/3). Bound the positive tail by a geometric sum.
    terms = 30
    lower = sum(Fraction(2, (2*k + 1) * 3**(2*k + 1)) for k in range(terms))
    lower -= Fraction(1, 4)
    omitted = Fraction(2, (2*terms + 1) * 3**(2*terms + 1))
    return lower, lower + omitted * Fraction(9, 8)


def coefficient_bounds(n, scale, iterations):
    # x/2 and 2x bound the trapezoid fixed point, so their iterates do too.
    low_a = grid_iterates(n, scale, iterations, upper=False)
    high_q = grid_iterates(n, scale, iterations, upper=True)
    unit = scale // n
    high_a = [min(2*i*unit, ceildiv(2*n*n*q, 2*n*n - 11))
              for i, q in enumerate(high_q)]
    low_d = [2*i*unit - a for i, a in enumerate(high_a)]
    high_d = [2*i*unit - a for i, a in enumerate(low_a)]

    lower = scale // 2 + low_a[-1]**2 // (16 * scale)
    upper = scale // 2 + ceildiv(high_a[-1]**2, 16 * scale)
    # 0 <= D <= (pi^2/3) x^3 < (10/3) x^3 on the first cell.
    upper += ceildiv(25 * scale, 18 * n*n)
    for i in range(1, n):
        # D is convex. Its chord through upper endpoints bounds it above.
        num, den = line_integral(n, i, high_d[i], high_d[i+1], scale)
        upper += ceildiv(num, den)
        # D is nondecreasing and convex. Extend the previous lower secant.
        rise = max(0, low_d[i] - high_d[i-1])
        num, den = line_integral(n, i, low_d[i], low_d[i] + rise, scale)
        lower += num // den
    mu_lower, mu_upper = drift_bounds()
    return Fraction(lower, 8 * scale) / mu_upper, Fraction(upper, 8 * scale) / mu_lower


def outward_decimal(value, places, upper):
    decimal_scale = 10**places
    numerator = value.numerator * decimal_scale
    units = ceildiv(numerator, value.denominator) if upper else numerator // value.denominator
    whole, fraction = divmod(units, decimal_scale)
    return f"{whole}.{fraction:0{places}d}"


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--grid-exp", type=int, default=17, help="N = 2^grid-exp")
    parser.add_argument("--iterations", type=int, default=44)
    parser.add_argument("--bits", type=int, default=88, help="fractional precision in bits")
    args = parser.parse_args()
    if args.grid_exp < 2 or args.bits <= args.grid_exp or args.iterations < 1:
        parser.error("require grid-exp >= 2, bits > grid-exp, and iterations >= 1")
    start = time.perf_counter()
    n = 1 << args.grid_exp
    lower, upper = coefficient_bounds(n, 1 << args.bits, args.iterations)
    print(f"grid={n} iterations={args.iterations} fractional_bits={args.bits}")
    print(f"kappa_lower={outward_decimal(lower, 16, upper=False)}")
    print(f"kappa_upper={outward_decimal(upper, 16, upper=True)}")
    print(f"seconds={time.perf_counter()-start:.3f}")


if __name__ == "__main__":
    main()
