"""Outward-rounded certificate for the d=4, p=2 phase limits in Paper IV.

All interval endpoints are integers in units of 2^-256. See the phase subsection in Paper IV
for the exact scalar recurrence and the bounds on both infinite tails.
"""

from dataclasses import dataclass
from math import isqrt


SCALE = 1 << 256
TAYLOR_ORDER = 64
ROOT_STEPS = 7
SMALL_STEPS = 36


def ceil_div(numerator, denominator):
    return -(-numerator // denominator)


@dataclass(frozen=True)
class Interval:
    lo: int
    hi: int

    @staticmethod
    def point(integer):
        endpoint = integer * SCALE
        return Interval(endpoint, endpoint)

    def __add__(self, other):
        return Interval(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other):
        return Interval(self.lo - other.hi, self.hi - other.lo)

    def __mul__(self, other):
        assert self.lo >= 0 and other.lo >= 0
        return Interval(
            self.lo * other.lo // SCALE,
            ceil_div(self.hi * other.hi, SCALE),
        )

    def __truediv__(self, other):
        assert self.lo >= 0 and other.lo > 0
        return Interval(
            self.lo * SCALE // other.hi,
            ceil_div(self.hi * SCALE, other.lo),
        )

    def sqrt(self):
        assert self.lo >= 0
        lower = isqrt(self.lo * SCALE)
        upper_square = self.hi * SCALE
        upper = isqrt(upper_square)
        return Interval(lower, upper + (upper * upper < upper_square))


ONE, TWO, FOUR = (Interval.point(j) for j in (1, 2, 4))


def exp_on_unit_interval(x):
    assert 0 <= x.lo <= x.hi <= SCALE
    term = total = ONE
    for k in range(1, TAYLOR_ORDER + 1):
        term = term * x / Interval.point(k)
        total = total + term
    # At x <= 1 each subsequent ratio is at most 1/(TAYLOR_ORDER+1).
    return Interval(total.lo, total.hi + ceil_div(term.hi, TAYLOR_ORDER))


def plateau_constants():
    previous_sum = ONE
    for rank in range(2, 5):
        c_rank = (ONE + (ONE + FOUR * previous_sum).sqrt()) / TWO
        if rank == 4:
            return previous_sum, c_rank
        previous_sum = previous_sum + c_rank


def phase_limit(phase, denominator, total, c, rho):
    exp_far = exp_on_unit_interval(phase)
    for _ in range(ROOT_STEPS):
        exp_far = exp_far * exp_far
    # exp(z) <= X(z) <= exp(z) + total / exp(z).
    x = Interval(exp_far.lo, (exp_far + total / exp_far).hi)
    for _ in range(ROOT_STEPS):
        x = (total + x).sqrt()

    y = x - c
    rho_power = ONE
    for _ in range(SMALL_STEPS):
        y = y / ((c * c + y).sqrt() + c)
        rho_power = rho_power * rho

    # The first omitted factor uses y_(SMALL_STEPS+1) <= rho*y.
    tail = rho * rho * y / (ONE - rho)
    assert tail.hi < SCALE
    truncated = y / rho_power
    corrected = Interval((truncated * (ONE - tail)).lo, truncated.hi)
    return corrected / (c * denominator)


def decimal_enclosure(interval, places=14):
    power = 10 ** places
    low = interval.lo * power // SCALE
    high = ceil_div(interval.hi * power, SCALE)

    def format_endpoint(integer):
        whole, fraction = divmod(integer, power)
        return f"{whole}.{fraction:0{places}d}"

    return f"[{format_endpoint(low)}, {format_endpoint(high)}]"


def main():
    total, c = plateau_constants()
    rho = ONE / (TWO * c)
    phase_zero = phase_limit(ONE, ONE, total, c, rho)
    # (2^(-1/2))^gamma = sqrt(rho) exactly.
    phase_half = phase_limit((ONE / TWO).sqrt(), rho.sqrt(), total, c, rho)
    gap = phase_zero - phase_half
    assert gap.lo > 0, "The rigorous enclosures must be disjoint."
    print("c4           ", decimal_enclosure(c))
    print("rho          ", decimal_enclosure(rho))
    print("phase 0      ", decimal_enclosure(phase_zero))
    print("phase 1/2    ", decimal_enclosure(phase_half))
    print("phase 0 - 1/2", decimal_enclosure(gap))


if __name__ == "__main__":
    main()
