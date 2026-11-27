"""Integer certificates for finite-horizon prefix-path scores.

Scores use log base 2. The implementation assumes a nondecreasing
phi: N_0 -> N_0 and an integer p >= 2.
"""

from argparse import ArgumentParser
from fractions import Fraction
from functools import cache
from itertools import combinations_with_replacement


def capped_score(phi, start, p, horizon):
    """Return B_H from Proposition 4 as an exact Fraction."""
    if start < 0 or p < 2 or horizon < 1:
        raise ValueError("Expected start >= 0, integer p >= 2, and horizon >= 1")

    cap = horizon * horizon
    gains = sorted({0, cap, *(1 << h for h in range(cap.bit_length()))})
    states = {0: start}
    frontier = start
    discount_denominator = 1
    best = 0
    for _ in range(horizon):
        next_frontier = phi(frontier)
        if next_frontier <= frontier:
            break
        discount_denominator *= p
        next_states = {}
        for credited, endpoint in states.items():
            end_of_row = phi(endpoint)
            width = end_of_row - frontier
            if width <= 0:
                continue
            maximum_exponent = width.bit_length() - 1
            for gain in gains:
                exponent = (discount_denominator * gain + horizon - 1) // horizon
                if exponent > maximum_exponent:
                    break
                target = end_of_row + 1 - (1 << exponent)
                total = min(cap, credited + gain)
                next_states[total] = max(target, next_states.get(total, -1))
        if not next_states:
            break
        best = max(best, max(next_states))
        if best == cap:
            break
        frontier = next_frontier
        states = next_states
    return Fraction(best, horizon)


def exact_path_product(phi, start, p, horizon):
    """Independent small-horizon check, enumerating every legal next vertex."""
    orbit = [start]
    for _ in range(horizon):
        orbit.append(phi(orbit[-1]))

    @cache
    def visit(vertex, depth):
        if depth == horizon:
            return 1
        last = phi(vertex)
        weight = p ** (horizon - depth - 1)
        result = 1
        for target in range(orbit[depth] + 1, last + 1):
            product = (last + 1 - target) ** weight * visit(target, depth + 1)
            result = max(result, product)
        return result

    return visit(start, 0)


def check_bounds(phi, start, p, horizon):
    score = capped_score(phi, start, p, horizon)
    product = exact_path_product(phi, start, p, horizon)
    scale = p**horizon
    assert score <= horizon
    left = score * scale
    assert product**left.denominator >= 1 << left.numerator
    right = 2 * score + 1 + Fraction(1, p - 1)
    if right < horizon:
        bound = right * scale
        assert product**bound.denominator <= 1 << bound.numerator


def verify_small_cases():
    count = 0
    for table in combinations_with_replacement(range(6), 6):
        for start in range(len(table)):
            for p in (2, 3, 5):
                for horizon in (1, 2, 3):
                    check_bounds(table.__getitem__, start, p, horizon)
                    count += 1
    for phi in (tame_prefix, marked_prefix, square_prefix):
        for p in (2, 3, 5):
            for horizon in (1, 2, 3):
                check_bounds(phi, 2, p, horizon)
                count += 1
    return count


def same_orbit_prefix(n, marked):
    if n < 2:
        return n + 1
    lower, upper = 2, 4
    while n >= upper:
        lower, upper = upper, upper * upper
    if n == lower or not marked:
        return upper + n - lower
    return upper * upper - (upper - n)


def tame_prefix(n):
    return same_orbit_prefix(n, marked=False)


def marked_prefix(n):
    return same_orbit_prefix(n, marked=True)


def square_prefix(n):
    return n * n


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--verify", action="store_true", help="Check bounds by exact path products.")
    parser.add_argument("--horizons", type=int, nargs="+", default=(2, 4, 6, 8, 10, 12))
    args = parser.parse_args()

    if args.verify:
        count = verify_small_cases()
        print(f"Verified both bounds against exact path products in {count} cases.")
    print("p=2, start=2. Same maximal orbit 2,4,16,256,...")
    print("H | B_H, no marked layers | B_H, all layers marked")
    for horizon in args.horizons:
        tame = capped_score(tame_prefix, 2, 2, horizon)
        marked = capped_score(marked_prefix, 2, 2, horizon)
        assert tame <= 2
        print(f"{horizon:2} | {str(tame):>21} | {marked}")
    print("The finite table checks the algorithm. The paper proves the two existence outcomes.")


if __name__ == "__main__":
    main()

