from math import exp, fsum, isclose, log


def step(u, endpoints, beta):
    return [beta * log(fsum(exp(u[j]) for j in range(last + 1)))
            for last in endpoints]


def least_log(endpoints, beta):
    u = [0.0] * len(endpoints)
    for _ in range(3000):
        nxt = step(u, endpoints, beta)
        if max(abs(a - b) for a, b in zip(u, nxt)) < 2e-15:
            return nxt
        u = nxt
    raise AssertionError("finite contraction did not converge")


def probabilities(u, endpoints):
    rows = []
    for last in endpoints:
        weights = [exp(u[j]) for j in range(last + 1)]
        total = fsum(weights)
        rows.append([weight / total for weight in weights])
    return rows


def close(a, b):
    return isclose(a, b, abs_tol=1e-12, rel_tol=3e-12)


def verify_finite_differences(endpoints, beta):
    u = least_log(endpoints, beta)
    p = probabilities(u, endpoints)
    iteration = [0.0] * len(u)
    d = u.copy()

    for _ in range(8):
        iteration = step(iteration, endpoints, beta)
        d = [-beta * log(fsum(prob * exp(-old) for prob, old in zip(row, d)))
             for row in p]
        assert all(close(a - b, c) for a, b, c in zip(u, iteration, d))

    for cut in range(len(u) - 1):
        truncated = [min(cut, last) for last in endpoints[:cut + 1]]
        lower = least_log(truncated, beta)
        delta = [a - b for a, b in zip(u, lower)]
        truncated_rows = probabilities(lower, truncated)
        survival = [fsum(row[:cut + 1]) for row in p[:cut + 1]]
        exit_probability = [max(0.0, 1.0 - s) for s in survival]
        epsilon = max(exit_probability)
        for i, row in enumerate(truncated_rows):
            assert close(sum(row), 1)
            expected = fsum(w * value for w, value in zip(row, delta))
            relative_entropy = fsum(w * log(w / p[i][j]) for j, w in enumerate(row))
            assert close(delta[i], beta * (expected + relative_entropy))

        h = [0.0] * (cut + 1)
        for _ in range(300):
            h = [beta * (q + fsum(w * value for w, value in zip(row, h)))
                 for q, row in zip(exit_probability, p)]

        if epsilon > 0:
            ratio = -log(1 - epsilon) / epsilon * (1 + beta * epsilon / (1 - beta))
            for gap, hitting in zip(delta, h):
                assert -log(1 - hitting) - 1e-12 <= gap <= ratio * hitting + 1e-12
        else:
            assert max(abs(x) for x in delta) < 1e-12


if __name__ == "__main__":
    examples = [[1, 2, 3, 4, 4],
                [2, 2, 3, 4, 5, 5],
                [0, 1, 3, 5, 5, 5],
                [0, 2, 2, 3, 4]]
    for beta in (0.4, 0.5, 0.75):
        for endpoints in examples:
            verify_finite_differences(endpoints, beta)
    print("12 finite model/discount pairs passed the horizon recurrence,")
    print("stationary KL identity and relative hard-cutoff bounds.")
