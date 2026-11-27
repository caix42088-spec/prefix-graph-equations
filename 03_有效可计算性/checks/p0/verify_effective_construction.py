"""Exact finite checks for the P4 constructions."""
from bisect import bisect_left
from fractions import Fraction
from itertools import accumulate
from math import ceil, prod
from random import Random


def critical_layers(increments):
    """Return the smoothed coefficients, jump widths, and unserved mass."""
    theta = Fraction(3, 4)
    coefficients = [Fraction(100)]
    widths = [1, 1 << 200]
    backlog = Fraction(0)
    for k, increment in enumerate(increments, 1):
        arrival = increment + Fraction(1, k * (k + 1))
        backlog += arrival
        if k == 1:
            continue
        previous = coefficients[-1]
        service = min(backlog, (1 - theta) * previous)
        backlog -= service
        coefficient = theta * previous + service
        coefficients.append(coefficient)
        exponent = ceil((1 << k) * coefficient)
        widths.append(1 << exponent)
    return coefficients, widths, backlog


def probe_interpolation(widths):
    """Check endpoints, layer transitions, and reachable suffixes."""
    endpoints = [0, *accumulate(widths[1:])]

    def phi(n):
        k = bisect_left(endpoints, n)
        if k == 0:
            return endpoints[1]
        return endpoints[k + 1] - widths[k] + n - endpoints[k - 1]

    checks = 0
    for k in range(1, len(endpoints) - 1):
        leftmost = endpoints[k - 1] + 1
        rightmost = endpoints[k]
        predecessor = 0 if k == 1 else endpoints[k - 2] + 1
        rank = widths[k] - widths[k - 1] + 1
        assert phi(rightmost) == endpoints[k + 1]
        assert phi(predecessor) - leftmost + 1 == rank
        assert phi(leftmost) - phi(leftmost - 1) == widths[k + 1] - widths[k] + 1
        for n in {leftmost, (leftmost + rightmost) // 2, rightmost}:
            assert phi(n) > n
            if n > leftmost:
                assert phi(n) - phi(n - 1) == 1
            if k >= 2 and widths[k + 1] <= widths[k - 1] ** 4:
                assert phi(n) <= 2 * (n + 1) ** 4
            checks += 1
    return endpoints, checks


def check_critical():
    rng = Random(20261127)
    checked_probes = 0
    for _ in range(40):
        increments = [Fraction(rng.randrange(9), 128) for _ in range(10)]
        a, widths, backlog = critical_layers(increments)
        g, checks = probe_interpolation(widths)
        checked_probes += checks
        total_arrivals = sum(increments) + 1 - Fraction(1, len(a) + 1)
        total_served = sum(a[1:]) - Fraction(3, 4) * sum(a[:-1])
        assert total_arrivals - total_served == backlog
        assert Fraction(1, 4) * sum(a) + Fraction(3, 4) * a[-1] == a[0] + total_served
        suffix_loss = Fraction(0)
        for k, coefficient in enumerate(a, 1):
            assert coefficient >= Fraction(1, k * (k + 1))
            assert 1 + g[k] <= 2 * widths[k]
            rank = widths[k] - widths[k - 1] + 1
            assert rank * 2 >= widths[k]
            suffix_loss += 1 - Fraction(rank, 1 + g[k])
            if k >= 2:
                assert Fraction(3, 4) * a[k - 2] <= coefficient <= a[k - 2]
                assert 2 * widths[k - 1] <= widths[k] <= widths[k - 1] ** 2
        assert suffix_loss < Fraction(1, 2)
    return checked_probes


def check_subcritical():
    # Place the only jump separately at k=1, 2, 3, or 4.
    # Combining two such jumps would require storing a huge power of two.
    checked_probes = 0
    for jump in range(1, 5):
        widths, endpoints = [1], [0]
        for k in range(1, 8):
            if k == jump:
                weight = prod(1 + endpoint for endpoint in endpoints[1:])
                exponent = 8 * (1 << k) * weight
                widths.append(1 << exponent)
                assert Fraction(exponent, (1 << k) * weight) == 8
            else:
                widths.append(widths[-1])
            endpoints.append(endpoints[-1] + widths[-1])
        computed, checks = probe_interpolation(widths)
        assert endpoints == computed
        assert all(width == widths[jump] for width in widths[jump:])
        checked_probes += checks
    return checked_probes


if __name__ == "__main__":
    print(f"Critical: 40 rational inputs, {check_critical()} interpolation probes.")
    print(f"Subcritical: 4 jump positions, {check_subcritical()} interpolation probes.")
