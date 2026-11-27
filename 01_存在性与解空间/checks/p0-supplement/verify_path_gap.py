"""Finite exact checks for the harmonic-block proof, p=2, 3, 4 and 3/2.

The theorem for every real p>1 and infinitely many blocks is proved in the
companion note. This script checks finite instances and a finite section of the
square-power equation. Python 3.10+ standard library, assertions enabled.
"""
from fractions import Fraction
from itertools import accumulate
from math import isqrt
import sys


def ceil_div(a,b):
    return -((-a)//b)


def block_data(widths, p):
    endpoints = []
    potentials = []  # Y^(p-1), rational for integral p
    starts = []
    b = 0
    for m in widths:
        starts.append(b)
        for j in range(m):
            r = m-j
            c = ceil_div(m**p, r**p)
            endpoints.append(b + m + c - 1)
            potentials.append(Fraction(m**p, r**(p-1)))
        b += m
    return starts,endpoints,potentials


def check_barrier(p,widths):
    # For integral p the next width is exactly m^p. All three edge classes
    # in the proof then admit D=3. Enumerate every edge, including returns.
    starts,phi,y = block_data(widths,p)
    assert all(x <= v for x,v in zip(phi,phi[1:]))
    assert all(i < end for i,end in enumerate(phi))
    for k in range(len(starts)-1):
        assert phi[starts[k]] == starts[k+1]
        assert phi[starts[k+1]-1] == starts[k+1]+widths[k+1]-1
    edges = 0
    for i in range(starts[-1]):
        bound = 3**(p-1) * y[i]**p
        for j in range(phi[i]+1):
            assert (1 + phi[i] - j)**(p-1) * y[j] <= bound
            edges += 1
    print(f'p={p}, widths={widths}: all {edges} finite edges satisfy the barrier.')


def check_three_halves():
    # For p=3/2, take ceil((m/r)^(3/2)) using integer inequalities only.
    def count(m,r):
        z=ceil_div(m**3,r**3)
        return 1+isqrt(z-1)

    widths=[4]
    for _ in range(4):
        widths.append(count(widths[-1],1))
    all_y=[]; phi=[]; starts=[]; b=0
    for m in widths:
        starts.append(b)
        for j in range(m):
            phi.append(b+m+count(m,m-j)-1)
            all_y.append(Fraction(m**3,m-j))
        b += m
    checked=0
    for k in range(len(starts)-1):
        assert phi[starts[k]]==starts[k+1]
        assert phi[starts[k+1]-1]==starts[k+1]+widths[k+1]-1
    for i in range(starts[-1]):
        bound=64*all_y[i]**3
        for j in range(phi[i]+1):
            assert ((1+phi[i]-j)*all_y[j])**2 <= bound
            checked+=1
    print(f'p=3/2, widths={widths}: all {checked} finite edges satisfy the squared barrier.')


def check_root_transfer():
    # Cap the last block. For all previous blocks every successor is retained.
    widths = [2,4,16,256,65536]
    starts=[]; phi=[]; b=0
    cap=sum(widths)-1
    for m in widths:
        starts.append(b)
        phi.extend(min(cap, b+m+ceil_div(m*m,(m-j)**2)-1) for j in range(m))
        b += m
    scale = 10**20
    lower = [scale]*(cap+1)
    upper = [(cap+1)*scale]*(cap+1)
    for _ in range(54):
        low_sums = list(accumulate(lower))
        high_sums = list(accumulate(upper))
        lower = [isqrt(scale*low_sums[e]) for e in phi]
        upper = [1+isqrt(scale*high_sums[e]-1) for e in phi]
    for k,m in enumerate(widths[:-1]):
        harmonic = sum((Fraction(1,r) for r in range(1,m+1)),start=Fraction(0))
        # X_k^2 >= m H_m X_(k+1)^(1/2), squared for exact comparison.
        xlow = Fraction(lower[starts[k]],scale)
        xhigh_next = Fraction(upper[starts[k+1]],scale)
        assert xlow**4 > (m*harmonic)**2 * xhigh_next
        print(f'p=2, finite prefix, width {m}: rigorous outward intervals satisfy '
              'X_k^4 >= (m H_m)^2 X_(k+1).')


if __name__ == '__main__':
    if sys.flags.optimize:
        raise RuntimeError('Run without -O.')
    check_barrier(2,[2,4,16,256])
    check_barrier(3,[2,8,512])
    check_barrier(4,[2,16,65536])
    check_three_halves()
    check_root_transfer()

