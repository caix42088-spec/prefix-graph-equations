"""Exact checks for the column-scale and escape-rank examples in the revision."""

from fractions import Fraction
from itertools import product
from math import prod


def check_column_scale():
    # For p=2 and c=exp(-10), the constant positive solution is x=c.
    # Work directly in log coordinates, where every quantity is rational.
    log_c = Fraction(-10)
    log_x = log_c
    assert 2 * log_x == log_c + log_x
    positive_length_scores = [
        sum(log_c / 2**k for k in range(1, length + 1))
        for length in range(1, 9)
    ]
    assert max(positive_length_scores) == -5
    raw_v = max(Fraction(0), *positive_length_scores)
    assert raw_v == 0 and log_x - raw_v == -10
    assert log_x - log_c == 0
    print("Constant-column example: original log x=-10, V=0; normalized log x=V=0.")

    phi = (1, 3, 3, 4, 4)
    scale = Fraction(1, 1024)
    columns = (scale, 2 * scale, 3 * scale, Fraction(1, 3), Fraction(8))
    num_paths = 0
    for length in range(5):
        for path in product(range(len(phi)), repeat=length + 1):
            edges = list(zip(path, path[1:]))
            if any(j > phi[i] for i, j in edges):
                continue
            tails = [sum(columns[j:phi[i] + 1]) for i, j in edges]
            powers = [2 ** (length - k - 1) for k in range(length)]
            raw = prod(rank**exponent for rank, exponent in zip(tails, powers))
            scaled = prod((rank / scale)**exponent for rank, exponent in zip(tails, powers))
            # Raise the ratio of discounted path products to 2^length.
            assert Fraction(raw, scaled) == scale ** (2**length - 1)
            num_paths += 1
    print(f"Path normalization: {num_paths} exact rational identities, including empty paths.")


def check_escape_rank():
    def endpoint(i):
        block, residue = divmod(i, 3)
        return 3 * block + (4 if residue < 2 else 5)

    assert [endpoint(i) - i for i in range(3)] == [4, 3, 3]
    assert [endpoint(i) % 3 for i in range(3)] == [1, 1, 2]
    assert endpoint(0) == endpoint(1)
    assert endpoint(1) % 3 == 1 and endpoint(2) % 3 == 2
    # At m=3, n=6 the pending columns are 6, 7, 8. The two equal
    # first rows never contain a diagonal term.
    m, n, width = 3, 6, 3
    assert endpoint(m - 1) == m + width - 1
    assert endpoint(n - 1) == n + width - 1
    cut = range(m + width, n + width)
    rows = [[int(j <= endpoint(i)) - (i + 2)*int(i == j) for j in cut]
            for i in range(m, n)]
    assert rows == [[1, 1, 0], [1, 1, 0], [1, 1, 1]]
    print("Cut-width example: liminf(width)=3, escape classes=2; the 3×3 minor is singular.")


if __name__ == "__main__":
    check_column_scale()
    check_escape_rank()
