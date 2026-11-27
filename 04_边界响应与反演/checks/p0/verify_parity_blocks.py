"""Check exact finite instances of the lagged block energy in section 6.2.

This checks the main block with zero remainder. The small remainder and the
asymptotic product are treated by the proof in the paper.
"""

from fractions import Fraction
from random import Random


def upper_spectral_real_part(width: int) -> Fraction:
    if width % 2 == 0:
        return Fraction(1)
    if width == 3:
        return Fraction(1, 2)
    # pi > 3 and cos decreases on [0, pi]. The degree-four Taylor
    # polynomial is an upper bound at this rational argument.
    angle = Fraction(3, width)
    return 1 - angle**2 / 2 + angle**4 / 24


def energy_ratio_matrix(theta: tuple[Fraction, ...], step: Fraction) -> list[list[Fraction]]:
    width = len(theta)
    size = width + 1
    rows = [[Fraction(0) for _ in range(size)] for _ in range(size)]
    for j, coefficient in enumerate(theta):
        rows[j][j] = coefficient
        rows[j][(j - 1) % width] = -step * coefficient
    rows[0][-1] = -step * theta[0]
    rows[-1][width - 1] = 1 - theta[-1]
    rows[-1][width - 2] = step * theta[-1]

    weights = [Fraction(1)] * width + [Fraction(1, 8)]
    upper = 1 + 2 * upper_spectral_real_part(width) * step + 42 * step**2
    return [
        [
            (upper * weights[a] if a == b else 0)
            - sum(weight * row[a] * row[b] for weight, row in zip(weights, rows))
            for b in range(size)
        ]
        for a in range(size)
    ]


def check_positive(matrix: list[list[Fraction]]) -> None:
    """Check positive definiteness by rational symmetric elimination."""
    for i, row in enumerate(matrix):
        pivot = row[i]
        assert pivot > 0
        for j in range(i + 1, len(matrix)):
            multiplier = matrix[j][i] / pivot
            for k in range(i + 1, len(matrix)):
                matrix[j][k] -= multiplier * row[k]


def main() -> None:
    rng = Random(29117)
    samples = 0
    for width in range(2, 10):
        diagonals = [
            (Fraction(0),) * width,
            (Fraction(1),) * width,
            *(tuple(Fraction(j != i) for j in range(width)) for i in range(width)),
            *(tuple(Fraction(rng.randrange(9), 8) for _ in range(width)) for _ in range(15)),
        ]
        for step in map(Fraction, ("1/8", "1/32", "1/256", "1/8192")):
            for theta in diagonals:
                check_positive(energy_ratio_matrix(theta, step))
                samples += 1
    print(f"{samples} exact rational block-energy inequalities passed (widths 2 to 9).")


if __name__ == "__main__":
    main()
