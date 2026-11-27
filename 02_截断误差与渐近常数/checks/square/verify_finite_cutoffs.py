"""Outward-rounded finite-cutoff checks for the one-based recurrence."""
from fractions import Fraction
from itertools import accumulate
from math import isqrt

UNITS = 1 << 96


def iterate_bound(size: int, rounds: int, upper: bool) -> list[int]:
    values = ([(2*n - 1) * UNITS for n in range(1, size + 1)]
              if upper else [UNITS] * size)
    ends = [min(2*n - 1, size) for n in range(1, size + 1)]
    for _ in range(rounds):
        prefix = list(accumulate(values, initial=0))
        plateau = prefix[-1] * UNITS
        old = values
        cutoff = (size + 1) // 2
        if upper:
            fixed_end = isqrt(plateau - 1) + 1
            values = [isqrt(prefix[k] * UNITS - 1) + 1 for k in ends[:cutoff]]
        else:
            fixed_end = isqrt(plateau)
            values = [isqrt(prefix[k] * UNITS) for k in ends[:cutoff]]
        values.extend([fixed_end] * (size - cutoff))
        if values == old:
            break
    return values


def print_decimal(value: Fraction, *, upper: bool, places: int = 12) -> str:
    scale = 10**places
    numerator = scale * value.numerator
    denominator = value.denominator
    units = -(-numerator // denominator) if upper else numerator // denominator
    whole, tail = divmod(units, scale)
    return f"{whole}.{tail:0{places}d}"


def main() -> None:
    for size in (127, 997, 8192, 32768):
        lower = iterate_bound(size, rounds=82, upper=False)
        upper = iterate_bound(size, rounds=82, upper=True)
        assert lower[0] == upper[0] == UNITS
        for n in (2, 3, 5):
            b = 2*n - 1
            scale = (b**3 - b) * UNITS
            low = Fraction(size**2 * (b * UNITS - upper[n-1]), scale)
            high = Fraction(size**2 * (b * UNITS - lower[n-1]), scale)
            assert 0 < low <= high and high - low < Fraction(1, 10**14)
            print(f"N={size:>5} n={n}  [{print_decimal(low, upper=False)}, "
                  f"{print_decimal(high, upper=True)}]")


if __name__ == "__main__":
    main()
