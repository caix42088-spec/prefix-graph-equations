"""Independent finite checks of the periodic inverse formulas, all at p=2."""
from decimal import Decimal as D, getcontext
import math

import numpy as np


def periodic_background(masses, max_block):
    d = len(masses)
    indices = np.arange(d * max_block + 60 * d + 2 * d + 5)
    weights = np.resize(np.asarray(masses, dtype=float), indices.size)
    next_index = np.minimum(indices + d, len(indices) - 1)
    x = np.ones(len(indices))
    for _ in range(60):
        x = np.sqrt(np.cumsum(weights * x)[next_index])
    sums = np.cumsum(weights * x)
    terminal = 2 * sums[d:] / (weights[d:] * x[d:])
    return sums, terminal


def normalized_product_test(masses, signed):
    d = len(masses)
    max_block = 131072
    sums, terminal = periodic_background(masses, max_block)
    kappa = sum(masses) / min(masses)
    gamma = .5 * (sum(masses) + sum(m*m for m in masses) / (2*sum(masses)))
    log_square = .5 * (1 + sum(m*m for m in masses) / (2*sum(masses)**2))
    points = [4096, 8192, 16384, 32768, 65536, 131072]
    print("masses", masses, "signed",signed, "gamma",gamma, "log_square",log_square)
    def background_remainder(k):
        return np.sqrt(sums[d*k]) - .5 * (sum(masses)*k + masses[0])
    for k in [4096,32768,131072]:
        slope = (background_remainder(k)-background_remainder(k//2)) / math.log(2)
        print("  background slope", k, f"{slope:.8f}")

    if signed:
        # Start away from the finite initial rows with nonzero principal projection.
        start = 64
        state = np.zeros(d + 1)
        state[0] = 1.
    else:
        # P_1 1 is the state on the second block, with one scalar lag.
        start = 1
        z = [1.] * (d + 1)
        for n in range(1,d):
            z.append(terminal[n]*z[n] + (terminal[n]-2)*z[n-1])
        state = np.array(z[d:2*d] + [z[d-1]])
    sign = -1 if signed else 1
    accumulated = math.log(np.max(np.abs(state)))
    state /= np.max(np.abs(state))
    residuals = {}
    for k in range(start, max_block):
        lag = np.r_[state[-1], state[:d-1]]
        coeff = terminal[d*k:d*k+d]
        new = np.r_[coeff*state[:d] + sign*(coeff-2)*lag, state[d-1]]
        scale = np.max(np.abs(new))
        accumulated += math.log(scale)
        state = new / scale
        j = k+1
        if j in points:
            residuals[j] = accumulated-j*(math.log(kappa*j)-1)
    for k in points[:-2]:
        estimate = (residuals[4*k]-2*residuals[2*k]+residuals[k])/(2*math.log(2)**2)
        print("  log-square doubled second difference", k, f"{estimate:.8f}")


def high_precision_pairs():
    getcontext().prec = 90
    def weight(j): return 1 if j % 2 == 0 else 3
    def advance(x, last):
        for i in range(len(x),last+1):
            if i == 2:
                numerator = x[0]**2-x[0]-3*x[1]
            else:
                numerator = x[i-2]**2-x[i-3]**2
            if numerator <= 0:
                return False
            x.append(numerator / weight(i))
        return True
    for m in (10,15,20):
        end = 2*m+1
        threshold = D(m).ln()
        top = 16 * threshold
        base = [D(1)]*(2*m)+[top.exp(),(D(2).sqrt()*top).exp()]
        for _ in range(260):
            total = D(0)
            prefix = []
            for j,x in enumerate(base):
                total += weight(j)*x
                prefix.append(total)
            base = [s.sqrt() for s in prefix[2:]] + base[-2:]
        def trial(amplitude):
            x = [base[0]*amplitude.exp(),base[1]*(-amplitude).exp()]
            if not advance(x,end):
                return None
            w = [(v/y).ln() for v,y in zip(x,base)]
            return max(abs(delta) for delta in w),x,w
        lo,hi = D(0),D(1)
        for _ in range(210):
            mid = (lo+hi)/2
            res = trial(mid)
            if res and res[0] < threshold:
                lo = mid
            else:
                hi = mid
        target,x,w = trial(lo)
        smallest = min((x[i]/x[i-1]).ln() for i in range(end-2,end+1))
        alternating = all((-1)**i*v>0 for i,v in enumerate(w))
        baseline = list(base[:2])
        assert advance(baseline,end+12) and advance(x,end+12) and alternating
        scaled = max(abs((x[j]/baseline[j]).ln()) for j in (end+11,end+12)) / D(2)**6
        print("  pair",m,"lambda",format(lo,".5E"),"amplification",format(target/lo,".5E"),
              "min_gap",format(smallest,".5f"),"alternating",alternating,
              "six_block_scaled_difference",format(abs(scaled/threshold-1),".5E"))


if __name__ == "__main__":
    normalized_product_test((1,3), signed=False)
    normalized_product_test((1,2,3), signed=True)
    high_precision_pairs()

