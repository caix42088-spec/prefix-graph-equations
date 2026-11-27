"""Certify K for the square-recursion cutoff using only Python's standard library.

Let F(x)^2 = integral_0^min(2x,1) F(y) dy, h(x) = 1 - F(x)/(2x),
B=F(1), and mu = log(2)-1/4. The number bounded by this script satisfies

    4*mu*K = 1/4 + B^2/32 + integral_0^1 h(x)^2/(2*x^3) dx.

Binary floating point is used only to propose a positive interpolant. All
bounds, including the comparisons between mesh points, use exact integers.
"""

import argparse
import json
from math import ldexp, sqrt
from time import perf_counter


def ceil_div(numerator, denominator):
    return -(-numerator // denominator)


def fixed_decimal(value, digits):
    whole, fraction = divmod(value, 10**digits)
    return f"{whole}.{fraction:0{digits}d}"


def proposed_profile(levels, cells, iterations):
    # Each dyadic ring is split into 'cells' equal subintervals.
    # The initial bottom interval is [0, 2**(-levels)].
    scale = cells << levels
    coords = [0, cells]
    weights = [0.0, cells / (2 * scale)]
    for level in range(levels):
        coords.extend((cells + k) << level for k in range(1, cells + 1))
        weights.extend([(1 << level) / (2 * scale)] * cells)

    values = [2.0 * x / scale for x in coords]
    n = len(values)
    for _ in range(iterations):
        estimate = [0.0] * n
        estimate[1] = 2.0 * coords[1] / scale
        prefix = carry = 0.0
        for i in range(1, n):
            term = weights[i] * (values[i-1] + values[i]) - carry
            update = prefix + term
            carry = (update - prefix) - term
            prefix = update
            if i > cells + 1:
                estimate[i - cells] = sqrt(prefix)
        plateau = sqrt(prefix)
        estimate[n - cells - 1:] = [plateau] * (cells + 1)
        if values == estimate:
            break
        values = estimate

    ordinate_scale = 1 << 90
    ordinates = [round(ldexp(value, 90)) for value in values]
    return coords, scale, ordinates, ordinate_scale


def profile_envelope(coords, scale, ordinates, ordinate_scale, cells, q):
    # Twice the prefix area at a node is prefix/(scale*ordinate_scale).
    # In a cell, the three Bernstein coefficients of G^2 are
    # (G_0^2, G_0*G_1, G_1^2). Those of the integrated numerator are
    # (I_0, I_0 + (target_width)*G_target,0/2, I_1).
    # Bounding all three ratios certifies the inequalities everywhere.
    lower = upper = q

    def include(numerator, denominator):
        nonlocal lower, upper
        if numerator <= 0 or denominator <= 0:
            raise ArithmeticError("The proposed interpolant must be positive.")
        scaled = q * numerator
        lower = min(lower, scaled // denominator)
        upper = max(upper, ceil_div(scaled, denominator))

    prefix = [0]
    for i in range(1, len(coords)):
        width = coords[i] - coords[i-1]
        prefix.append(prefix[-1] + width * (ordinates[i-1] + ordinates[i]))

    # On the bottom interval G=2x. Its residual ratio is a weighted
    # average of G(y)/(2y) for 0 <= y <= 2x. Checking the nodal bounds
    # suffices here because numerator and denominator are each affine.
    if ordinates[0] or ordinates[1] * scale != 2 * coords[1] * ordinate_scale:
        raise ArithmeticError("Incorrect bottom interval.")
    for i in range(1, cells + 2):
        include(ordinates[i] * scale, 2 * ordinate_scale * coords[i])

    last = len(coords) - 1
    for i in range(1, last):
        j = min(i + cells, last)
        k = min(j + 1, last)
        include(prefix[j] * ordinate_scale, 2 * scale * ordinates[i]**2)
        midpoint_coefficient = prefix[j] + (coords[k] - coords[j]) * ordinates[j]
        include(midpoint_coefficient * ordinate_scale,
                2 * scale * ordinates[i] * ordinates[i+1])
    include(prefix[last] * ordinate_scale, 2 * scale * ordinates[last]**2)
    return lower, upper


def integral_bound(upper, multiplier, coords, scale, ordinates, ordinate_scale, q, w):
    # h_c(x)=1-c G(x)/(2x) is affine in u=1/x on each mesh interval.
    # The transformed integrand is u*h_c(u)^2/2, a cubic integrated exactly.
    # Each rational contribution is rounded outwards to the fixed scale w.
    common = 2 * q * ordinate_scale
    total = 0
    for i in range(1, len(coords) - 1):
        left, right = coords[i], coords[i+1]
        hl = common * left - multiplier * scale * ordinates[i]
        hr = common * right - multiplier * scale * ordinates[i+1]
        if hl < 0 or hr < 0:
            if upper:
                raise ArithmeticError("A proposed upper bound for h was negative.")
            # A lower bound that crosses zero supplies the valid integral bound 0.
            continue
        v = hr * left
        z = hl * right
        cubic = ((3 * left + right) * v*v + 2*(left+right)*v*z
                 + (left + 3 * right) * z*z)
        numerator = w * scale**2 * (right-left) * cubic
        denominator = 24 * common**2 * (left*right)**4
        total += ceil_div(numerator, denominator) if upper else numerator // denominator
    return total


def drift_bounds(w, terms=48):
    # log(2) = 2*atanh(1/3); the omitted terms are bounded by their first
    # term times the geometric sum 9/8.
    low = high = -w // 4
    for k in range(terms):
        denominator = (2*k + 1) * 3**(2*k + 1)
        low += 2*w // denominator
        high += ceil_div(2*w, denominator)
    high += ceil_div(18*w, 8*(2*terms + 1)*3**(2*terms + 1))
    return low, high


def certify(levels=19, cells=32768, iterations=65):
    if levels < 2 or cells < 1 or cells & (cells - 1) or iterations < 1:
        raise ValueError("Use levels >= 2, a positive power-of-two cell count, and iterations >= 1.")
    q = 1 << 66
    w = 10**23
    coords, scale, ordinates, ordinate_scale = proposed_profile(levels, cells, iterations)
    low, high = profile_envelope(coords, scale, ordinates, ordinate_scale, cells, q)
    # If low/q <= integral(G)/G^2 <= high/q, homogeneity and comparison
    # give (low/q) G <= F <= (high/q) G. For h the end points switch.
    upper_integral = integral_bound(True, low, coords, scale, ordinates, ordinate_scale, q, w)
    lower_integral = integral_bound(False, high, coords, scale, ordinates, ordinate_scale, q, w)
    # h <= (pi^2/6)*x^2 <= (5/3)*x^2, so the missing bottom contribution
    # is <= (25/36)*4^(-levels), including the prefactor 1/2.
    upper_integral += ceil_div(25*w, 36 * 4**levels)
    b_den = 32 * (q * ordinate_scale)**2
    lower_total = w // 4 + lower_integral + w*(low * ordinates[-1])**2 // b_den
    upper_total = w // 4 + upper_integral + ceil_div(w*(high * ordinates[-1])**2, b_den)
    mu_low, mu_high = drift_bounds(w)
    digits = 14
    lower_k = 10**digits * lower_total // (4 * mu_high)
    upper_k = ceil_div(10**digits * upper_total, 4 * mu_low)
    return {"levels": levels, "cells_per_ring": cells, "nodes": len(coords),
            "iterations_limit": iterations, "ordinate_denominator": str(ordinate_scale),
            "multiplier_denominator": str(q), "lower_multiplier_numerator": str(low),
            "upper_multiplier_numerator": str(high), "K_lower": fixed_decimal(lower_k, digits),
            "K_upper": fixed_decimal(upper_k, digits)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--levels", type=int, default=19)
    parser.add_argument("--cells", "--cells-per-ring", dest="cells", type=int, default=32768)
    parser.add_argument("--iterations", type=int, default=65)
    args = parser.parse_args()
    start = perf_counter()
    result = certify(args.levels, args.cells, args.iterations)
    result["elapsed_seconds"] = round(perf_counter() - start, 3)
    print(json.dumps(result, indent=2))
