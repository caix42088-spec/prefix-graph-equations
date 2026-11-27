"""Independent finite checks for Section 5. Python 3.10+, standard library only.

All computations are deterministic floating-point checks, not interval proofs.
The nonlinear solves use log(w) to retain very small positive responses.
"""

from itertools import accumulate
from math import exp, expm1, factorial, inf, isfinite, isqrt, lgamma, log, log1p, log2, sqrt


LOG_BETA = log(0.5)


def log_add(left, right):
    high, low = (left, right) if left >= right else (right, left)
    if low == -inf:
        return high
    return high + log1p(exp(low - high))


def log_transfer(log_argument):
    """log((1 + exp(log_argument))**0.5 - 1)."""
    if log_argument < -34.0:
        return LOG_BETA + log_argument
    value = 0.5 * log_add(0.0, log_argument)
    return value + log(-expm1(-value))


def nonlinear_root(log_mass, log_row_sum, log_boundary):
    """Solve the one-layer-forward Dirichlet problem with one fixed right edge."""
    end = len(log_row_sum)
    current = [-inf] * end + [log_boundary]
    for _ in range(3 * end + 300):
        total = log_mass[0] + current[0]
        updated = []
        for j in range(end):
            total = log_add(total, log_mass[j + 1] + current[j + 1])
            updated.append(log_transfer(total - log_row_sum[j]))
        if isfinite(current[0]) and max(abs(a - b) for a, b in zip(current, updated)) < 2e-11:
            return updated[0]
        current = updated + [log_boundary]
    raise RuntimeError("Dirichlet iteration failed to settle")


def small_root_and_matching():
    # For p=2, d=1, x_n <= n+3. The 74-step prefix depends on only 74 extra rows.
    top = 320_100
    x = [1.0] * (top + 1)
    for _ in range(74):
        prefix = list(accumulate(x))
        x = [sqrt(value) for value in prefix[1:]] + [sqrt(prefix[-1])]
    T = [sqrt(value) for value in accumulate(x)]
    c, r = 0.75, 0.5

    def estimate(n):
        return T[n] - r * n - c * log(n) - (c * c / r) * log(n) / n

    # Remove the leading 1/n term of the approximation to C using two remote indices.
    constant = 2 * estimate(320_000) - estimate(160_000)

    def bar(n):
        return r * n + c * log(n) + constant

    def z(n):
        a = 0.5 / bar(n)
        return 2 * a / (1 + sqrt(1 - 4 * a))

    residuals = []
    for j in (100, 400, 1600, 6400):
        relative_log = log(T[j] / bar(j)) + log1p(-z(j + 1)) - log1p(-z(j))
        scaled = j * j * relative_log
        residuals.append(scaled)
        print(f"root j={j}: j^2 log(residual ratio)={scaled:.5f}, "
              f"after subtracting 2.25 log(j)={scaled - 2.25 * log(j):.5f}")
    assert all(a < b for a, b in zip(residuals, residuals[1:]))
    assert abs(residuals[-1] - 2.25 * log(6400)) < 3.1

    lx = [log(v) for v in x[:670]]
    q = [x[k + 1] / x[k] ** 2 for k in range(660)]
    previous = 0.5
    log_hit = [0.0]
    for forward in q:
        previous = 0.5 * forward / (1 - (1 - forward) * previous)
        log_hit.append(log_hit[-1] + log(previous))
    for m in (20, 40, 80, 160, 320, 640):
        scaled_errors = []
        for phase in (0.05, 0.50, 0.95):
            low, high = m - 10.0, float(m)
            for _ in range(58):
                mid = (low + high) / 2
                if mid + log2(log(mid)) < m - phase:
                    low = mid
                else:
                    high = mid
            L = (low + high) / 2
            end = m + 5
            exponent = 2 ** (end - L) - lx[end]
            boundary = exponent + log1p(-exp(-exponent))
            solved = nonlinear_root(lx, [2 * u for u in lx[:end]], boundary)
            log_z = 2 ** (m - L) - lx[m]
            matched = log_hit[m - 1] + log_transfer(log(q[m - 1]) + log_transfer(2 * log_z))
            scaled_errors.append(m * expm1(solved - matched))
        print(f"matching m={m}: m * relative errors " + ", ".join(f"{v:.5f}" for v in scaled_errors))
        assert max(abs(v) for v in scaled_errors) < 1.5


def normalize(weights):
    total = sum(weights)
    return [v / total for v in weights], log(total)


def route_products():
    for d in (3, 4):
        pure = ordinary = fastest = [1 / d] * d
        pure_log = ordinary_log = fast_log = log(d)
        checkpoints = (1024, 4096, 16384, 65536)
        coefficient = d ** (1 - 1 / d) / (d - 1)
        pure_errors, square_errors = [], []
        for k in range(1, checkpoints[-1] + 1):
            a = 1 / (1 + d * k)
            # Multiply the normalized row by T + a 1 c^T.
            sums = list(reversed(list(accumulate(reversed(pure)))))
            pure, added = normalize([v + a * (d - j) for j, v in enumerate(sums)])
            pure_log += added

            if isqrt(k) ** 2 == k:
                direct = [ordinary[-1]] * d
                direct_fast = [fastest[-1]] * d
                columns = [1] * d
            else:
                direct = [sum(ordinary)] * (d - 1) + [ordinary[-1]]
                direct_fast = [sum(fastest)] * (d - 1) + [fastest[-1]]
                columns = [d] * (d - 1) + [1]
            ordinary, added = normalize([v + a * c for v, c in zip(direct, columns)])
            ordinary_log += added
            fastest, added = normalize(direct_fast)
            fast_log += added
            if k in checkpoints:
                M = k + 1
                observed = pure_log / M ** (1 - 1 / d)
                rate = ordinary_log / M
                print(f"routes d={d}, last factor={k}: pure-T coefficient={observed:.5f}, "
                      f"square-layer rates with/without extra steps={rate:.5f}/{fast_log / M:.8f}")
                pure_errors.append(abs(observed - coefficient))
                square_errors.append(abs(rate - log(d - 1)))
                # Stopping on a square forces all earlier endpoints. Only the d final choices remain.
                assert abs(fast_log - log(d)) < 1e-8
        print(f"limits d={d}: coefficient={coefficient:.5f}, square-layer rate={log(d - 1):.5f}")
        assert pure_errors[-1] < pure_errors[0] and pure_errors[-1] < 0.10
        assert square_errors[-1] < square_errors[0] and square_errors[-1] < 0.05


def local_entropy():
    # Row endpoints 3,4,5; x_j=j+1. After constraints the only free mass is pi_1,4.
    weights = (1, 2, 3, 4, 5, 6)
    sums = list(accumulate(weights))
    mu, nu = (0.20, 0.35, 0.45), (0.40, 0.35, 0.25)

    def term(mass, base_mass):
        return mass * log(mass / base_mass) if mass > 0 else 0.0

    scan = 0.0
    for j in (5, 4, 3):
        available = sum(mu[j - 3:]) - sum(nu[j - 2:])
        hazard = weights[j] / sums[j]
        sent = nu[j - 3]
        scan += term(sent, available * hazard) + term(available - sent, available * (1 - hazard))

    def direct(y):
        coupling = ((0.20, 0, 0), (0.35 - y, y, 0), (y - 0.15, 0.35 - y, 0.25))
        return sum(term(mass, mu[row] * weights[3 + col] / sums[3 + row])
                   for row, entries in enumerate(coupling) for col, mass in enumerate(entries))

    low, high = 0.15, 0.35
    for _ in range(90):
        left, right = (2 * low + high) / 3, (low + 2 * high) / 3
        if direct(left) <= direct(right):
            high = right
        else:
            low = left
    best = direct((low + high) / 2)
    print(f"entropy: scan={scan:.12f}, constrained minimum={best:.12f}")
    assert abs(scan - best) < 2e-13


def critical_width():
    # Work entirely with logarithms of W_k and x_k, even when W_k exceeds float range.
    last = 8300
    log_width = [0.5 * lgamma(k + 1) for k in range(last + 1)]
    for k in range(32):
        f = factorial(k)
        root = isqrt(f)
        log_width[k] = log(root + (root * root < f))
    # Above 31 the logarithmic error made by discarding the ceiling is below 1e-17.
    u = [0.0] * (last + 1)
    for _ in range(90):
        sums = list(accumulate((w + y for w, y in zip(log_width, u)), log_add))
        u = [0.5 * v for v in sums[1:]] + [0.5 * sums[-1]]
    log_mass = [w + y for w, y in zip(log_width, u)]
    sums = list(accumulate(log_mass, log_add))
    V = log_width.copy()
    for k in reversed(range(last)):
        V[k] = 0.5 * (V[k + 1] + log_width[k + 1])
    previous = 0.5
    log_product = [0.0]
    for before, after in zip(sums, sums[1:]):
        failure = exp(before - after)
        previous = 0.5 * (1 - failure) / (1 - failure * previous)
        log_product.append(log_product[-1] + log(previous / 0.5))
    for m in (64, 128, 256, 512, 1024, 2048, 4096, 8192):
        scaled = sqrt(m + 1) * exp(log_product[m])
        print(f"critical m={m}, sqrt(m+1) * product={scaled:.8f}", end="")
        if m <= 512:
            L, end = m + 0.3, m + 22
            z = 2 ** (end - L)
            ratios = []
            # Delta at the last row is between z-(u-V) and z. exp(-z) rounds to zero.
            for log_boundary in (z, z - (u[end] - V[end])):
                value = nonlinear_root(log_mass, sums[1:end + 1], log_boundary)
                ratios.append(exp(value + L * log(2) - log_product[m]))
            print(", nonlinear/product=" + ", ".join(f"{x:.9f}" for x in ratios), end="")
            assert abs(ratios[0] - ratios[1]) < 2e-7
            assert all(abs(value - 1) < 0.8 / m for value in ratios)
        print()
    assert 0.7070 < scaled < 0.7074


if __name__ == "__main__":
    small_root_and_matching()
    route_products()
    local_entropy()
    critical_width()

