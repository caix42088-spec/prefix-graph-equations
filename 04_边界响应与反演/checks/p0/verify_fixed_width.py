"""Numerically check the P7 passage formulas without subtracting near-equal roots."""
from math import exp, expm1, inf, isclose, log, log1p


def ln_add(x, y):
    if x == -inf and y == -inf:
        return -inf
    high, low = max(x, y), min(x, y)
    return high + log1p(exp(low - high))


def ln_expm1(x):
    if x < 1:
        return log(expm1(x))
    return x + log1p(-exp(-x))


def ln_transfer(log_input, beta):
    if log_input < -35:
        return log_input + log(beta)
    return ln_expm1(beta * ln_add(0, log_input))


def background(p, d, stop):
    x = [1.0] * (stop + 1)
    for _ in range(500):
        ps = [0.0]
        for value in x:
            ps.append(ps[-1] + value)
        update = [ps[min(n + d, stop) + 1] ** (1 / p) for n in range(stop + 1)]
        assert update[0] > 0
        if max(abs(a - b) / a for a, b in zip(x, update)) < 5e-16:
            break
        x = update
    return [log(value) for value in x], [log(total) for total in ps[1:]]


def power(a, n, d, p):
    return a[n % d] * p ** (n // d)


def plateau_constants(p, d):
    values = [1.0]
    for _ in range(1, d):
        target = sum(values)
        lo, hi = 1.0, max(2.0, target + 1)
        while hi ** p - hi < target:
            hi *= 2
        for _ in range(65):
            mid = (lo + hi) / 2
            if mid ** p - mid < target:
                lo = mid
            else:
                hi = mid
        values.append((lo + hi) / 2)
    return values


def high_values(beta, d, direction, level, start, logs, nonlinear):
    p = 1 / beta
    c = plateau_constants(p, d)
    values = []
    for n in range(start, start + d):
        h_n = power(direction, n, d, p)
        rank = 0
        while isclose(power(direction, n - rank - 1, d, p), h_n, rel_tol=1e-13):
            rank += 1
        exponent = direction[n % d] * p ** (n // d - level)
        main = log(c[rank]) + exponent - logs[n]
        values.append(ln_expm1(main) if nonlinear else main)
    return values


def solve_bounded(beta, d, m, boundary, logs, sums, nonlinear):
    old = [-inf] * m + boundary
    for _ in range(m + 950):
        end = len(old)
        prefix, updated = -inf, []
        for j in range(end):
            prefix = ln_add(prefix, logs[j] + old[j])
            if j >= d:
                log_mean = prefix - sums[j]
                change = ln_transfer(log_mean, beta) if nonlinear else log(beta) + log_mean
                updated.append(change)
        if max(abs(a - b) for a, b in zip(old[:m], updated)) < 5e-13:
            return updated
        old = updated + boundary
    return old[:m]


def transition_estimate(beta, d, m, high, data, logs, sums):
    values = [-inf] * high + data
    for n in range(high - 1, m - 1, -1):
        forward = -inf
        for j in range(n + 1, n + d + 1):
            forward = ln_add(forward, logs[j] + values[j])
        values[n] = ln_transfer(forward - sums[n + d], beta)
    return solve_bounded(beta, d, m, values[m:m + d], logs, sums, False)[0]


def check(p, d, level, directions):
    beta = 1 / p
    s = 1 / (p - 1)
    largest, phase_errors = 0.0, []
    end = d * (int(level) + 32)
    logs, sums = background(p, d, end + 24)
    for a in directions:
        J = next(n for n in range(end) if a[n % d] * p ** (n // d - level) >= s * log(level))
        high = J + 10 * d
        m = J - d
        boundary = high_values(beta, d, a, level, high, logs, True)
        direct = solve_bounded(beta, d, high, boundary, logs, sums, True)[0]
        data = high_values(beta, d, a, level, high, logs, False)
        analytic = transition_estimate(beta, d, m, high, data, logs, sums)
        largest = max(largest, abs(expm1(analytic - direct)))
        hit = solve_bounded(beta, d, J, [0.0] * d, logs, sums, False)[0]
        phase = max(a[j % d] * p ** (j // d - level) - (s + (j - J) / d) * log(J)
                    for j in range(J, J + d))
        phase_errors.append(direct - (hit + phase))
    assert largest < 0.16
    assert max(abs(value) for value in phase_errors) < 3.5
    return largest, min(phase_errors), max(phase_errors)


if __name__ == "__main__":
    for p, d in [(1.6, 2), (2.0, 3), (3.0, 4)]:
        directions = [[1.0] * d, [p ** (j / d) for j in range(d)], [1.0] + [p] * (d - 1)]
        for level in [45.12, 100.54, 200.85]:
            gap, low, high = check(p, d, level, directions)
            print(f"p={p:g} d={d} L={level:.2f} relative gap={gap:.6f} "
                  f"phase residual interval=[{low:.4f}, {high:.4f}]")
