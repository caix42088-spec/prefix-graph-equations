"""Independent finite checks for the effective-evaluation chapter.

The finite fixed-point computations use binary floating point. The coefficient,
block, and finite witness-enumeration checks use exact integer or rational
arithmetic. The computability classifications use the proofs in the paper.
"""

from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import ceil, exp, log


def iterate(values, endpoints, p):
    log_sums = []
    total = 0.0
    for value in values:
        total += exp(value)
        log_sums.append(log(total) / p)
    return [log_sums[index] for index in endpoints]


def finite_minimum(endpoints, p):
    values = [0.0] * len(endpoints)
    gap = log(len(endpoints)) / (p - 1)
    while gap > 2e-13:
        values = iterate(values, endpoints, p)
        gap /= p
    return values


def check_finite_propagation():
    instances = row_checks = clipping_checks = 0
    tolerance = 1e-11
    for size in range(1, 7):
        for endpoints in combinations_with_replacement(range(size), size):
            for p in (1.5, 2.0, 3.0):
                instances += 1
                minimum = finite_minimum(endpoints, p)
                values = [0.0] * size
                for _ in range(8):
                    error = [x - y for x, y in zip(minimum, values)]
                    assert all(x <= y + tolerance for x, y in zip(error, error[1:]))
                    values = iterate(values, endpoints, p)
                    for i, end in enumerate(endpoints):
                        next_error = minimum[i] - values[i]
                        bound = error[end] / p
                        assert bound / (end + 1) - tolerance <= next_error <= bound + tolerance
                        row_checks += 1

                previous = -1.0
                for last in range(size):
                    clipped = [min(end, last) for end in endpoints[:last + 1]]
                    current = finite_minimum(clipped, p)[0]
                    assert previous <= current + tolerance and current <= minimum[0] + tolerance
                    previous = current
                    clipping_checks += 1
                assert abs(previous - minimum[0]) < tolerance

    assert (instances, row_checks, clipping_checks) == (1911, 85896, 10737)
    print(f"Finite maps and exponents {instances}, E1 rows {row_checks}, clipped roots {clipping_checks}")


def check_critical_recurrence():
    steps = positive_backlog = 0
    for jump in (2, 35, 80, 110):
        a, backlog, partial_sum, input_sum = map(Fraction, (100, 0, 0, 0))
        denominator = 1
        for k in range(1, 151):
            increment = Fraction(7, 8) if k == jump else Fraction(0)
            input_sum += increment
            arrival = increment + Fraction(1, k * (k + 1))
            if k == 1:
                backlog = arrival
            else:
                old = a
                served = min(backlog + arrival, old / 4)
                backlog += arrival - served
                a = 3 * old / 4 + served
                assert 3 * old / 4 <= a <= old

            denominator *= 16 * k * (k + 1)
            assert denominator % a.denominator == denominator % backlog.denominator == 0
            partial_sum += a
            assert partial_sum / 4 + 3 * a / 4 == 101 + input_sum - Fraction(1, k + 1) - backlog
            assert a >= Fraction(1, k * (k + 1))
            assert 2**k * a >= 200 * Fraction(3, 2)**(k - 1)
            steps += 1
            positive_backlog += int(k > 1 and backlog > 0)

    assert (steps, positive_backlog) == (600, 228)
    print(f"Critical recurrence steps {steps}, positive-backlog steps after initialization {positive_backlog}")


# Enclose powers of two on a grid of spacing 2^-16 using exact integer roots.
FRACTION_BITS = 16
SCALE = 1 << FRACTION_BITS


@lru_cache(maxsize=None)
def scaled_power(exponent):
    scaled_exponent = Fraction(exponent) + FRACTION_BITS
    numerator, degree = scaled_exponent.as_integer_ratio()
    if degree == 1:
        value = 1 << numerator
        return value, value
    target = 1 << numerator
    lower = 1 << (numerator // degree)
    upper = lower << 1
    while upper - lower > 1:
        middle = (lower + upper) // 2
        if middle**degree <= target:
            lower = middle
        else:
            upper = middle
    assert lower**degree <= target < upper**degree
    return lower, upper


def check_all_offsets(widths, coefficients):
    """Certify the complete integer block by its minimum and forward differences."""
    preceding_upper = 0
    rows = 0
    for k, width in enumerate(widths[:-1]):
        current_lower, current_upper = coefficients[k]
        next_upper = coefficients[k + 1][1]
        preceding_upper += current_upper * width * (width + 1) // 2
        square_lower = current_lower**2
        # For q=t+1, the residual is a^2 q^2 - P - b q(q+1)/2.
        # Check q=1 and then its first difference at q=1 and its slope.
        assert square_lower >= SCALE * (preceding_upper + next_upper)
        assert 3 * square_lower >= 2 * SCALE * next_upper
        assert 2 * square_lower >= SCALE * next_upper
        rows += 1
    return rows


def check_explicit_blocks():
    grid = (Fraction(4), Fraction(4) + Fraction(1, 128), Fraction(9, 2),
            Fraction(5) - Fraction(1, 128), Fraction(5))
    families = transitions = row_certificates = plateau_checks = 0
    for samples in product(grid, repeat=5):
        exponents = [ceil(2**k * sample) for k, sample in enumerate(samples)]
        ends = [0, *(1 << e for e in exponents)]
        widths = [right - left for left, right in zip(ends, ends[1:])]
        maxima = [max(samples[k:]) for k in range(len(samples))]
        m = [2**k * maximum + 1 for k, maximum in enumerate(maxima)]
        assert all(e <= bound for e, bound in zip(exponents, m))
        assert all(x <= y <= 2 * x for x, y in zip(m, m[1:]))
        assert all(2 * width >= end for width, end in zip(widths, ends[1:]))
        for k in range(len(widths) - 1):
            old_last_image = ends[k + 1] + widths[k] - 1
            assert ends[k + 2] > old_last_image
            assert widths[k] <= widths[k + 1]
            transitions += 1

        # Row coefficients are 2 M_(k+1)^2 and 2 exp(2^k c_0).
        envelopes = [[scaled_power(1 + 2 * bound) for bound in m],
                     [scaled_power(1 + 12 * 2**k) for k in range(len(samples))]]
        if all(x >= y for x, y in zip(samples, samples[1:])):
            envelopes.append([scaled_power(1 + 2 * e) for e in exponents])
            preceding = 0
            for e, next_e in zip(exponents, exponents[1:]):
                assert e < next_e <= 2 * e
                own = 1 << (2 * e)
                visible = 1 << (2 * e - next_e)
                preceding += own
                assert visible * (1 << next_e) == own
                assert preceding + own <= 3 * own
                plateau_checks += 1
        for coefficients in envelopes:
            row_certificates += check_all_offsets(widths, coefficients)
        families += 1

    assert (families, transitions, row_certificates, plateau_checks) == (3125, 12500, 25504, 504)
    print(f"E4 inputs {families}, transitions {transitions}, all-offset row certificates {row_certificates}, "
          f"constant-block balances {plateau_checks}")


def check_finite_limsup_coding():
    bits = 5
    weights = [4**(bits - 1 - i) for i in range(bits)]
    strings = [s for length in range(bits + 1) for s in product((0, 1), repeat=length)]
    projections = tail_checks = 0
    # None represents unboundedly many witnesses; the other entries are finite caps.
    for caps in product((0, 2, 7, None), repeat=bits):
        encoded_truth = sum(w for w, cap in zip(weights, caps) if cap is None)
        for j in range(8, 12):
            valid = [sum(v * w for v, w in zip(s, weights)) for s in strings
                     if len(s) <= j and all(not v or cap is None or cap >= j
                                            for v, cap in zip(s, caps))]
            assert max(valid) == encoded_truth
            tail_checks += 1
        projections += 1

    assert (projections, tail_checks) == (1024, 4096)
    print(f"Limsup finite projections {projections}, post-cutoff prefix checks {tail_checks}")


if __name__ == "__main__":
    check_finite_propagation()
    check_critical_recurrence()
    check_explicit_blocks()
    check_finite_limsup_coding()
