"""Exact finite checks for the added proofs, and an inverse-slope experiment."""

from fractions import Fraction
from itertools import product
from math import fsum, isqrt, log, sqrt
from random import Random


def check_prefix_boxes():
    rng = Random(20261127)
    checked_prefixes = 0
    for _ in range(180):
        size = rng.randint(12, 72)
        values = sorted(Fraction(rng.randint(4, 2**rng.randint(3, 15)), 4) for _ in range(size))
        weights = [Fraction(rng.randint(4, 65), 4) for _ in range(size)]
        for mass in ([1] * size, weights):
            box_maxima = {}
            prefix_mass = Fraction(0)
            for end in range(size):
                prefix_mass += mass[end] * values[end]
                suffix_mass = 0
                maximum = Fraction(0)
                for start in range(end, -1, -1):
                    suffix_mass += mass[start]
                    maximum = max(maximum, suffix_mass * values[start])
                scale = 0
                while 2 ** (scale + 1) <= maximum:
                    scale += 1
                displacement = prefix_mass / maximum
                assert displacement >= 1
                box_maxima[scale] = max(box_maxima.get(scale, 0), displacement)
                checked_prefixes += 1
            total = Fraction(0)
            for scale in range(max(box_maxima) + 1):
                total += box_maxima.get(scale, 0)
                assert total <= 12 * (scale + 1)
    print(f"Dyadic bound, unweighted and rational column weights: {checked_prefixes} exact prefixes.")


def check_strict_construction():
    # p=2, delta=3/16, t_0=16 log 2, t_1=52 log 2.
    width_p0, width_q0 = 8, 16
    width_p1 = isqrt(isqrt(2**39)) + 1
    assert (width_p1 - 1)**4 < 2**39 < width_p1**4
    plateau = [Fraction(2**16)] * width_p0
    ramp = [Fraction(2**32, width_q0 - j + width_p0) for j in range(width_q0)]
    values = plateau + ramp + [Fraction(2**52)] * width_p1
    phi = [width_q0 + j for j in range(width_p0)]
    for j in range(width_q0):
        z = Fraction(2**12, (width_q0 - j + width_p0)**2)
        count = j + (z.numerator + z.denominator - 1) // z.denominator
        assert 1 <= count <= width_p1
        phi.append(width_p0 + width_q0 + count - 1)
    assert all(j < target for j, target in enumerate(phi))
    assert all(a < b for a, b in zip(phi, phi[1:]))
    assert all(a <= b for a, b in zip(values, values[1:]))
    ratio = max(
        (end + 1 - j) * values[j] / values[i]**2
        for i, end in enumerate(phi) for j in range(end + 1)
    )
    assert ratio <= 4
    print(f"Strictly increasing construction, first pair of blocks: {sum(m+1 for m in phi)} "
          f"exact edges, largest rank barrier ratio {ratio}.")


def check_sorted_ranks():
    rows = edges = 0
    for exponent in map(Fraction, ("5/4", "3/2", "2", "3", "5")):
        semiexponent = exponent - 1
        numerator, denominator = semiexponent.as_integer_ratio()
        lengths = []
        row_count = 80
        for index in range(65536):
            n = index + 1
            valuation = (n & -n).bit_length() - 1
            lengths.append(2*n * 2**(numerator * valuation // denominator))
        while row_count and max(lengths[:row_count]) > len(lengths):
            row_count -= 1
        for i, row_length in enumerate(lengths[:row_count]):
            # (R * N_j^(1/(p-1)))^(p-1) <= (2^c * N_i^(c+1))^(p-1).
            decreasing = sorted(
                range(row_length), key=lambda j: (lengths[j], j), reverse=True
            )
            for rank, j in enumerate(decreasing, 1):
                assert rank**numerator * lengths[j]**denominator <= (
                    2**denominator * row_length**(numerator + denominator)
                )
            assert all(lengths[j] > row_length for j in range(row_length//2, row_length))
            assert decreasing.index(i) + 1 >= row_length//2
            edges += row_length
            rows += 1
    print(f"Nonmonotone rank and strict self-loop bound: {rows} exact rows, {edges} edges.")


def check_weighted_telescoping():
    phi = (3, 1, 4, 2, 4)
    x = (2, 3, 4, 5, 7)
    weights = {}
    kernel = {}
    for i, end in enumerate(phi):
        q0 = Fraction(x[0], x[i]**2)
        for j in range(end + 1):
            kernel[i, j] = q0 if j == 0 else (1 - q0) / end
            weights[i, j] = kernel[i, j] * Fraction(x[i]**2, x[j])
        assert weights[i, 0] == 1
        assert sum(weights[i, j]*x[j] for j in range(end+1)) == x[i]**2
        assert sum(kernel[i, j] for j in range(end+1)) == 1
    checked = 0
    for walk in product(range(len(phi)), repeat=5):
        if any(v > phi[u] for u, v in zip(walk, walk[1:])):
            continue
        power = Fraction(1)
        for k, (u, v) in enumerate(zip(walk, walk[1:])):
            power *= (weights[u, v]/kernel[u, v])**(2**(3-k))
        assert power == Fraction(x[walk[0]]**16, x[walk[-1]])
        checked += 1
    print(f"Weighted minimax optimizer: {checked} exact four-edge telescoping identities.")


def determinant(matrix):
    # Fraction-free Gaussian elimination. No floating eigenvalue decisions.
    matrix = [row[:] for row in matrix]
    previous_pivot = 1
    sign = 1
    for k in range(len(matrix)-1):
        pivot_row = next((i for i in range(k, len(matrix)) if matrix[i][k]), None)
        if pivot_row is None:
            return 0
        if pivot_row != k:
            matrix[k], matrix[pivot_row] = matrix[pivot_row], matrix[k]
            sign = -sign
        pivot = matrix[k][k]
        for i in range(k+1, len(matrix)):
            for j in range(k+1, len(matrix)):
                numerator = pivot*matrix[i][j] - matrix[i][k]*matrix[k][j]
                value, remainder = divmod(numerator, previous_pivot)
                assert remainder == 0
                matrix[i][j] = value
            matrix[i][k] = 0
        previous_pivot = pivot
    return sign*matrix[-1][-1]


def check_cut_matrices():
    spine = [0, 1, 2, 3, 4, 5, 7, 10, 11, 14, 17, 18, 20, 24, 25, 27, 32, 33, 34, 35, 36]
    width, left, right = 3, 3, 32
    phi = [spine[max(k for k, n in enumerate(spine) if n <= i) + width] for i in range(right)]
    assert phi[left-1] == left+width-1
    assert phi[right-1] == right+width-1
    remaining = set(range(left, right))
    reached = set()
    for i in range(left, left+width):
        while i < right:
            remaining.remove(i)
            i = phi[i]
        reached.add(i)
    assert reached == set(range(right, right+width))
    assert all(i >= left+width for i in remaining)
    minor_rows = [i for i in range(left, right) if i not in remaining]
    minor_columns = [j for j in range(left+width, right+width) if j not in remaining]
    assert [phi[i] for i in minor_rows] == minor_columns
    assert determinant([[int(j <= phi[i]) for j in minor_columns] for i in minor_rows]) == 1
    for offset in (1, 5, 29):
        matrix = [
            [int(j <= phi[i]) - (offset+i)*int(j == i) for j in range(left+width, right+width)]
            for i in range(left, right)
        ]
        assert determinant(matrix) > 0
    print("Odd cuts with large jumps between them: exact positive determinants for three secant choices.")
    width, left, right = 2, 4, 33
    phi = [spine[max(k for k, n in enumerate(spine) if n <= i) + width] for i in range(right)]
    assert phi[left-1] == left+width-1
    assert phi[right-1] == right+width-1
    ignored_count = (right - left) - sum(left <= i < right for i in spine)
    start = 2**(right-left) + 1
    for increment in (0, 1, 23):
        matrix = [
            [int(j <= phi[i]) - (start+increment*i)*int(j == i)
             for j in range(left+width, right+width)]
            for i in range(left, right)
        ]
        assert (-1)**ignored_count * determinant(matrix) > 0
    print("Even cuts: top-degree sign confirmed with three large nondecreasing integer secant choices.")


def period_two_experiment():
    # Independent finite hard-cutoff fixed point at p=2, a=1, b=3.
    # This is a numerical check of the matrix coefficient, not its proof.
    a, b = 1, 3
    sizes = (a, b)
    windows = (1024, 4096, 16384, 65536)
    count = 4*max(windows)
    x = [8.0*(n+3) for n in range(count)]
    for _ in range(34):
        prefix = []
        total = 0.0
        for n, value in enumerate(x):
            total += sizes[n % 2] * value
            prefix.append(total)
        x = [sqrt(prefix[min(n+2, count-1)]) for n in range(count)]
    state = (1.0, 1.0, 1.0)
    step_logs = []
    kappa = (a+b)/a
    coefficient = (1 + (a*a+b*b)/(2*(a+b)**2))/2
    residuals = []
    for n in range(1, 2*max(windows)):
        amplitude = 2*x[n]**2/(sizes[(n+2) % 2] * x[n+2])
        state = (state[1], state[2], (amplitude-2)*state[0]+amplitude*state[1])
        scale = max(state)
        step_logs.append(log(scale))
        state = tuple(v/scale for v in state)
        if n % 2 and (n+1)//2 in windows:
            m = (n+1)//2
            logged_m = log(m)
            residual = fsum(step_logs) - m*(log(kappa*m)-1)
            residuals.append((logged_m, residual))
            measured = residual/logged_m**2
            print(f"Period-two matrix: m={m:6d}, log-squared coefficient={measured:.8f}, "
                  f"limit={coefficient:.8f}.")
    (left, left_residual), (right, right_residual) = residuals[-2:]
    # Taking this slope eliminates a correction proportional to log(m).
    slope = (right_residual/right - left_residual/left)/(right - left)
    print(f"Last two-window slope after dividing by log(m): {slope:.8f}.")
    assert abs(slope-coefficient) < 0.015


if __name__ == "__main__":
    check_prefix_boxes()
    check_strict_construction()
    check_sorted_ranks()
    check_weighted_telescoping()
    check_cut_matrices()
    period_two_experiment()
