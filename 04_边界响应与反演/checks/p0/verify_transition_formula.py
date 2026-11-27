"""Check the finite approximation of the two transition factors in P6."""
import math


def log_add(left, right):
    largest = max(left, right)
    if largest == -math.inf:
        return largest
    return largest + math.log1p(math.exp(min(left, right) - largest))


def log_expm1(value):
    if value <= 1:
        return math.log(math.expm1(value))
    return value + math.log1p(-math.exp(-value))


def log_transfer(log_input, beta):
    if log_input < -35:
        return log_input + math.log(beta)
    return log_expm1(beta * log_add(0.0, log_input))


def minimal_solution(p, last):
    values = [1.0] * (last + 1)
    for _ in range(600):
        sums = []
        total = 0.0
        for value in values:
            total += value
            sums.append(total)
        values = [sums[min(n + 1, last)] ** (1 / p) for n in range(last + 1)]
    return values, sums


def scale_parameter(p, level, phase):
    target = level - phase
    s = 1 / (p - 1)
    lo, hi = 2.0, float(level + 4)
    for _ in range(90):
        mid = (lo + hi) / 2
        if mid + math.log(s * math.log(mid), p) < target:
            lo = mid
        else:
            hi = mid
    return s * math.log((lo + hi) / 2) * p ** phase


def finite_response(p, level, log_seed, values, sums, steps):
    stopping = level + 6
    logs = [math.log(value) for value in values]
    boundary = log_expm1(log_seed * p ** (stopping - level) - logs[stopping])
    log_w = [-math.inf] * stopping + [boundary]
    log_rows = [math.log(value) for value in sums[1:stopping + 1]]
    for _ in range(steps):
        prefix = log_add(logs[0] + log_w[0], logs[1] + log_w[1])
        following = [log_transfer(prefix - log_rows[0], 1 / p)]
        for i in range(1, stopping):
            prefix = log_add(prefix, logs[i + 1] + log_w[i + 1])
            following.append(log_transfer(prefix - log_rows[i], 1 / p))
        log_w = following + [boundary]
    return log_w


def transition_logs(p, level, log_seed, values, sums):
    beta = 1 / p
    g_logs = []
    accumulated = 0.0
    previous = 0.0
    for i in range(level - 1):
        accumulated = values[i] + previous * accumulated
        edge = values[i + 1] / sums[i + 1]
        previous = beta * edge / (1 - beta * accumulated / sums[i + 1])
        g_logs.append(math.log(previous))
    transition = log_transfer(
        math.log(values[level] / sums[level])
        + log_transfer(p * (log_seed - math.log(values[level])), beta),
        beta,
    )
    return [sum(g_logs[n:]) + transition for n in [0, 3]]


if __name__ == "__main__":
    for p in [1.5, 2.0, 3.0]:
        for level in [48, 144, 420]:
            values, sums = minimal_solution(p, level + 20)
            worst = 0.0
            for phase in [0.0, 0.5, 0.99]:
                seed = scale_parameter(p, level, phase)
                first = finite_response(p, level, seed, values, sums, level + 600)
                settled = finite_response(p, level, seed, values, sums, level + 1000)
                approximation = transition_logs(p, level, seed, values, sums)
                for n, predicted in zip([0, 3], approximation):
                    assert abs(first[n] - settled[n]) < 1e-10
                    worst = max(worst, abs(math.expm1(settled[n] - predicted)))
            assert worst < 0.075
            print(f"p={p:g}, layer={level}, largest relative gap={worst:.6f}")
