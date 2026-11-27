from collections import deque
from fractions import Fraction
from itertools import accumulate, product
from math import comb
from random import Random


def envelope_at_integers(lines, queries):
    """Evaluate the maximum of sorted-slope affine functions."""
    hull = []
    for slope, intercept in lines:
        if hull and hull[-1][0] == slope:
            if hull[-1][1] >= intercept:
                continue
            hull.pop()

        left = None
        while hull:
            last_slope, last_intercept, last_left = hull[-1]
            crossing = (last_intercept - intercept) / (slope - last_slope)
            if last_left is None or crossing > last_left:
                left = crossing
                break
            hull.pop()

        hull.append((slope, intercept, left))

    position = 0
    values = []
    for x in queries:
        while position + 1 < len(hull) and x >= hull[position + 1][2]:
            position += 1
        slope, intercept, _ = hull[position]
        values.append(slope * x + intercept)
    return values


def plateau_starts(layer, phi):
    previous = None
    for i in layer:
        value = phi[i]
        if value != previous:
            yield i
        previous = value


def normalized_envelopes(phi, layers, p):
    """Return the exact stop-inclusive record in exp(p**k * score) scale."""
    weights = {layers[0][0]: Fraction(1)}
    record = Fraction(1)
    records = [record]
    for sources, targets in zip(layers, layers[1:]):
        start = targets[0]
        lines = []
        for i in plateau_starts(sources, phi):
            coefficient = weights[i] ** p
            lines.append((-coefficient, coefficient * (1 + phi[i] - start)))
        values = envelope_at_integers(lines, range(len(targets)))
        assert all(a > b > 0 for a, b in zip(values, values[1:]))
        assert values[-1] > 0

        factor = max(Fraction(1), values[0])
        weights = {j: value / factor for j, value in zip(targets, values)}
        record = record ** p * factor
        records.append(record)
    return records


def exhaustive_paths(phi, layers, p):
    records = [1]
    paths = [(layers[0][0], 1)]
    for targets in layers[1:]:
        paths = [
            (j, gain ** p * (1 + phi[i] - j))
            for i, gain in paths
            for j in targets
            if j <= phi[i]
        ]
        records.append(max(records[-1] ** p, max(gain for _, gain in paths)))
    return records


def mixed_formula(widths, marked, p):
    values = [1]
    for k in range(1, len(widths) + 1):
        candidates = []
        for last in range(1, k + 1):
            gain = widths[last - 1] ** (p ** (k - last))
            for step in range(1, last):
                if marked[step - 1]:
                    gain *= widths[step - 1] ** (p ** (k - step))
            candidates.append(gain)
        values.append(max(candidates))
    return values


def layers_from_widths(widths, anchor):
    ends = list(accumulate(widths, initial=anchor))
    return [[anchor], *[list(range(lo + 1, hi + 1)) for lo, hi in zip(ends, ends[1:])]]


def make_map(layers, internal_rule):
    phi = {layers[0][0]: layers[1][-1]}
    for k in range(1, len(layers) - 1):
        sources, targets = layers[k], layers[k + 1]
        endpoint = targets[-1]
        interiors = internal_rule(k, len(sources) - 1, targets[0] - 1, endpoint)
        for i, value in zip(sources[:-1], interiors):
            phi[i] = value
        phi[sources[-1]] = endpoint
    assert all(phi[i] <= phi[j] for i, j in zip(sorted(phi), sorted(phi)[1:]))
    return phi


def verify_mixed_models():
    cases = 0
    for depth in range(1, 6):
        for widths in product((1, 2, 3), repeat=depth):
            layers = layers_from_widths(widths, anchor=2)
            for marked in product((False, True), repeat=depth - 1):
                def rule(k, size, left, right):
                    return [right if marked[k - 1] else left] * size

                phi = make_map(layers, rule)
                for p in (2, 3):
                    exact = exhaustive_paths(phi, layers, p)
                    assert normalized_envelopes(phi, layers, p) == exact
                    assert mixed_formula(widths, marked, p) == exact
                    cases += 1
    return cases


def verify_general_layer_maps():
    rng = Random(12924)
    cases = 0
    for _ in range(300):
        depth = rng.randrange(2, 7)
        widths = [rng.randrange(1, 5) for _ in range(depth)]
        layers = layers_from_widths(widths, anchor=rng.randrange(4))

        def rule(_k, size, left, right):
            return sorted(rng.randrange(left, right + 1) for _ in range(size))

        phi = make_map(layers, rule)
        p = rng.choice((2, 3))
        assert normalized_envelopes(phi, layers, p) == exhaustive_paths(phi, layers, p)
        cases += 1
    return cases



def forward_reference(phi, anchor, last, seed, p, degree):
    values = {anchor: seed}
    for n in range(anchor + 1, last + 1):
        endpoints = {}
        for i in range(anchor, n):
            m = phi[i]
            if m >= n:
                prior = endpoints.get(m, Fraction(0))
                endpoints[m] = max(prior, values[i] ** p)
        values[n] = sum((m + 1 - n) ** degree * w for m, w in endpoints.items())
    return values


def forward_moments(phi, anchor, last, seed, p, degree):
    active = deque()
    sums = [Fraction(0) for _ in range(degree + 1)]
    values = {anchor: seed}

    def adjust(endpoint, difference):
        moment = difference
        for index in range(degree + 1):
            sums[index] += moment
            moment *= endpoint + 1

    for n in range(anchor + 1, last + 1):
        previous = n - 1
        endpoint = phi[previous]
        weight = values[previous] ** p
        if active and active[-1][0] == endpoint:
            prior = active[-1][1]
            if prior < weight:
                active[-1] = (endpoint, weight)
                adjust(endpoint, weight - prior)
        else:
            active.append((endpoint, weight))
            adjust(endpoint, weight)

        while active and active[0][0] < n:
            expired, prior = active.popleft()
            adjust(expired, -prior)

        value = Fraction(0)
        for power in range(degree, -1, -1):
            value = value * (-n) + comb(degree, power) * sums[degree - power]
        values[n] = value
        assert value >= values[previous] ** p
    return values


def verify_forward_moments():
    rng = Random(12927)
    cases = 0
    for _ in range(160):
        anchor, depth = rng.randrange(3), rng.randrange(2, 8)
        phi = {}
        prior = anchor + 1
        for i in range(anchor, anchor + depth):
            phi[i] = max(i + 1, prior, rng.randrange(i + 1, i + 5))
            prior = phi[i]
        p, degree = rng.choice((2, 3)), rng.randrange(1, 5)
        seed = Fraction(1, rng.randrange(2, 7))
        scans = forward_moments(phi, anchor, anchor + depth, seed, p, degree)
        assert scans == forward_reference(phi, anchor, anchor + depth, seed, p, degree)
        cases += 1
    return cases

if __name__ == "__main__":
    # Equal slopes keep the largest intercept. Queries cross two hull vertices.
    lines = [(Fraction(-3), Fraction(5)), (Fraction(-3), Fraction(2)),
             (Fraction(-2), Fraction(4)), (Fraction(-1), Fraction(0))]
    query = [-1, 0, 1, 2, 3, 4, 8, 9]
    assert envelope_at_integers(lines, query) == [
        max(a * x + b for a, b in lines) for x in query
    ]
    print(f"{verify_mixed_models()} marked-layer instances checked exactly.")
    print(f"{verify_general_layer_maps()} general monotone layer maps checked exactly.")

    print(f"{verify_forward_moments()} exact forward queue and moment scans checked.")
