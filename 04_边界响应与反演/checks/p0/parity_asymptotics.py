"""Numerical check of (23) for the Jacobian at the least solution, p=2.

Python 3.10+ standard library. This measures the derivative of the exact forward
recurrence evaluated at a numerical background. It does not give the supremum
over pairs of infinite positive solutions in Theorem 6.2.
"""
from itertools import accumulate, islice
from math import cos, exp, fsum, log, log1p, pi, sqrt


def background(d, last, steps=64):
    # Exact dependency cone for 64 iterations. If arithmetic were exact, the
    # log enclosure has width <= 2^-64 log[2(last+64d+d+1)] since 2(n+d+1)
    # is a supersolution. All arithmetic in this script is binary64.
    x = [1.] * (last + 1 + steps*d)
    for _ in range(steps):
        x = [sqrt(s) for s in islice(accumulate(x), d, None)]
    return x


def log_g(n, d):
    return (n/d)*(log(n)-1.) if n else 0.


def computed_coefficients(d, checkpoints):
    end = max(checkpoints) + d - 1
    x = background(d, end)
    # Each row is the vector of derivatives with respect to u[0:d],
    # divided by G(n) and by a single periodically updated scaling factor.
    history = [[float(i == j)*exp(-log_g(i,d)) for j in range(d)] for i in range(d)]
    first_row = [-x[j]/x[d] for j in range(d)]
    first_row[0] += 2.*x[0]**2/x[d]
    history.append([v*exp(-log_g(d,d)) for v in first_row])
    scale = 0.
    windows = {n+j:n for n in checkpoints for j in range(d)}
    measured = {n:float('-inf') for n in checkpoints}
    for t in range(d+1, end+1):
        n = t-d
        a = 2.*x[n]**2/x[t]
        rn = exp(1.-log(n)-(n+d)*log1p(d/n)/d)  # G(n)/G(n+d)
        prev = (exp(1./d) if n==1 else
                exp((1.-log(n)+(n-1)*log1p(-1./n))/d))  # G(n-1)/G(n)
        current = history[n % (d+1)]
        previous = history[(n-1) % (d+1)]
        row = [rn*(a*v-(a-2)*prev*w) for v,w in zip(current, previous)]
        history[t % (d+1)] = row
        if t in windows:
            start = windows[t]
            value = scale + log(fsum(map(abs,row))) + log_g(t,d)-log_g(start,d)
            measured[start] = max(measured[start], value)
        if t % 128 == 0:
            peak = max(abs(v) for r in history for v in r)
            if peak > 1e20:
                history = [[v/peak for v in r] for r in history]
                scale += log(peak)
    return [(d-1)*measured[n]/n**(1.-1./d) for n in checkpoints]


if __name__ == '__main__':
    levels = [4096, 16384, 65536, 262144]
    print('Widths d, predicted rho, measured (d-1)[log||J_N||-log G(N)]/N^(1-1/d).')
    print('Windows N =', levels)
    for d in (2, 3, 4, 5):
        predicted = 1. if d%2 == 0 else cos(pi/d)
        ratios = computed_coefficients(d, levels)
        print(f'd={d}  rho={predicted:.9f}  measurements=' +
              ', '.join(f'{r:.7f}' for r in ratios), flush=True)

