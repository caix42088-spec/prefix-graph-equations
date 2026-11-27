"""Finite checks of the Bernoulli scan and the scalar first-hit recurrence."""
import math
from fractions import Fraction
from random import Random


def ln_add(a, b):
    if a == -math.inf:
        return b
    if b == -math.inf:
        return a
    hi, lo = max(a, b), min(a, b)
    return hi + math.log1p(math.exp(lo - hi))


def log_prefix(items):
    total = -math.inf
    result = []
    for item in items:
        total = ln_add(total, item)
        result.append(total)
    return result


def relative_term(z, old):
    return z * math.log(z / old) if z else 0.0


def check_entropy():
    rng = Random(20261127)
    for _ in range(80):
        weights = [rng.randrange(1, 15) for _ in range(8)]
        maxima = sorted([rng.randrange(4, 8) for _ in range(5)])
        prescribed = [[rng.randrange(1, 6) if 4 <= j <= end else 0
                       for j in range(8)] for end in maxima]
        mass = sum(sum(row) for row in prescribed)
        point = [[Fraction(x, mass) for x in row] for row in prescribed]
        mu = [sum(row) for row in point]
        nu = [sum(row[j] for row in point) for j in range(8)]
        chosen = [[Fraction(0) for _ in weights] for _ in maxima]
        pending = list(mu)
        cumulative = 0.0
        for j in range(7, 3, -1):
            available = [i for i, highest in enumerate(maxima) if highest >= j]
            upper = sum(mu[i] for i in available)
            previous = sum(nu[j + 1:])
            total = upper - previous
            assert sum(pending[i] for i in available) == total
            assert total >= nu[j]
            if not total:
                continue
            hazard = nu[j] / total
            q = weights[j] / sum(weights[:j + 1])
            cumulative += float(total) * (
                relative_term(float(hazard), q) + relative_term(float(1 - hazard), 1 - q)
            )
            for i in available:
                chosen[i][j] = pending[i] * hazard
                pending[i] -= chosen[i][j]
        assert all(x == 0 for x in pending)
        assert [sum(row[j] for row in chosen) for j in range(8)] == nu

        def cost(flow):
            return sum(relative_term(float(flow[i][j]),
                                     float(mu[i]) * weights[j] / sum(weights[:end + 1]))
                       for i, end in enumerate(maxima) for j in range(4, end + 1))

        assert abs(cost(chosen) - cumulative) < 2e-14
        assert cost(point) + 2e-14 >= cumulative


def layer_values(log_widths, beta):
    u = [0.0] * len(log_widths)
    for _ in range(80):
        pref = log_prefix([width + term for width, term in zip(log_widths, u)])
        update = [beta * pref[min(i + 1, len(u) - 1)] for i in range(len(u))]
        if max(abs(a - b) for a, b in zip(u, update)) <= 1e-12:
            break
        u = update
    return log_prefix([width + term for width, term in zip(log_widths, u)])


def check_hits():
    beta = 0.5
    pref = layer_values([math.log(1 + k % 9) for k in range(240)], beta)
    term = [pref[0]] + [pref[i] + math.log(-math.expm1(pref[i - 1] - pref[i]))
                        for i in range(1, len(pref))]
    hit = beta
    for k in range(15):
        old_mass = math.exp(pref[k] - pref[k + 1])
        hit = beta * (1 - old_mass) / (1 - old_mass * hit)
        current = [0.0] * (k + 1) + [1.0]
        for _ in range(80):
            current = [
                beta * sum(math.exp(term[j] - pref[i + 1]) * current[j] for j in range(i + 2))
                for i in range(k + 1)
            ] + [1.0]
        assert abs(hit - current[k]) <= 2e-14


def critical_factorial():
    beta = 0.5
    limit = 5200
    widths = [0.0]
    for k in range(1, limit + 1):
        raw = 0.5 * math.lgamma(k + 1)
        widths.append(math.log(math.ceil(math.exp(raw))) if raw < 33 else raw)
    pref = layer_values(widths, beta)
    last, accumulated = beta, 0.0
    for k in range(5000):
        failure = math.exp(pref[k] - pref[k + 1])
        log_factor = math.log1p(-failure) - math.log1p(-failure * last)
        accumulated += log_factor
        last = beta * math.exp(log_factor)
        if k + 1 in [50, 250, 1000, 5000]:
            print(f"critical level {k + 1}: sqrt(k) product={math.sqrt(k + 1) * math.exp(accumulated):.7f}")
    assert 0.69 < math.sqrt(5000) * math.exp(accumulated) < 0.73


if __name__ == "__main__":
    check_entropy()
    check_hits()
    print("Entropy scan: 80 rational marginal pairs. Exact recursion: 15 finite direct comparisons.")
    critical_factorial()
