"""Exact certificates for a fold of the observation (x0,x1,x23), p=2 and d=3.

Only Python standard-library integer arithmetic. A stored interval [lo,hi]
represents [lo/SCALE,hi/SCALE]. All multiplications round outward.
"""
from dataclasses import dataclass
from fractions import Fraction
from math import ceil, floor

SCALE = 10**60
A = Fraction("4.87034602")
B = Fraction("5.59754257")
CLO = Fraction("6.29137760")
CHI = Fraction("6.29137790")


@dataclass(frozen=True)
class Interval:
    lo: int
    hi: int

    @classmethod
    def rational(cls, q):
        return cls(floor(q*SCALE), ceil(q*SCALE))

    @classmethod
    def hull(cls, a, b):
        return cls(floor(a*SCALE), ceil(b*SCALE))

    def plus(self, other):
        return Interval(self.lo+other.lo, self.hi+other.hi)

    def minus(self, other):
        return Interval(self.lo-other.hi, self.hi-other.lo)

    def times(self, other):
        corners = (self.lo*other.lo, self.lo*other.hi, self.hi*other.lo, self.hi*other.hi)
        return Interval(min(corners)//SCALE, -((-max(corners))//SCALE))

    def double(self):
        return Interval(self.lo*2, self.hi*2)


def evaluate(c):
    a, b = Interval.rational(A), Interval.rational(B)
    zero, one = Interval.rational(0), Interval.rational(1)
    x = [a, b, c, a.times(a).minus(a).minus(b).minus(c)]
    z = [zero, zero, one, Interval.rational(-1)]
    w = [zero]*4
    for n in range(1, 21):
        prev = n-1
        x.append(x[n].times(x[n]).minus(x[prev].times(x[prev])))
        z.append(x[n].times(z[n]).minus(x[prev].times(z[prev])).double())
        current = z[n].times(z[n]).plus(x[n].times(w[n]))
        old = z[prev].times(z[prev]).plus(x[prev].times(w[prev]))
        w.append(current.minus(old).double())
    return x,z[-1],w[-1]


def rational_value(c):
    # Exact value at a single rational endpoint. Independent of interval rounding.
    x = [A, B, c, A*A-A-B-c]
    for n in range(1,21):
        x.append(x[n]**2-x[n-1]**2)
    return x[-1]


def value_from_original_rows(c):
    """Evaluate x23 directly by subtracting the known prefix from x_n^2."""
    x = [A, B, c]
    prefix = sum(x)
    for n in range(21):
        new = x[n]**2 - prefix
        x.append(new)
        prefix += new
    return x[-1]


def signed_integers(i):
    return i.lo//SCALE, -((-i.hi)//SCALE)


def verify_interval():
    # The three closed subintervals cover every real c in [CLO,CHI].
    h = (CHI-CLO)/3
    lower_curvature = upper_curvature = None
    for k in range(3):
        x, _, curvature = evaluate(Interval.hull(CLO+k*h, CLO+(k+1)*h))
        assert all(value.lo > 0 for value in x)
        for n in (21,22,23):
            assert x[n].lo > 4*x[n-1].hi
        lower_curvature = curvature.lo if lower_curvature is None else min(lower_curvature,curvature.lo)
        upper_curvature = curvature.hi if upper_curvature is None else max(upper_curvature,curvature.hi)
    assert upper_curvature < -(8*10**15)*SCALE
    print("All x[0:24] positive throughout I. Each tail ratio r21,r22,r23 > 4.")
    print("Uniform outward integer enclosure of f''(c):",
          signed_integers(Interval(lower_curvature,upper_curvature)))


def root_enclosure(a,b,target,places=19):
    a,b=Fraction(a),Fraction(b)
    def sign_at(q):
        value=rational_value(q)-target
        return (value>0)-(value<0)
    direction=sign_at(a)
    assert direction and sign_at(b)==-direction
    for _ in range(96):
        mid=(a+b)/2
        s=sign_at(mid)
        if s==0:
            a=b=mid
            break
        if s==direction:
            a=mid
        else:
            b=mid
        if (b-a)*10**(places+2)<1:
            break
    den=10**places
    l,r=floor(a*den),ceil(b*den)
    # Recheck the polynomial signs at the reported outward decimal endpoints.
    lhs = value_from_original_rows(Fraction(l,den))-target
    rhs = value_from_original_rows(Fraction(r,den))-target
    assert lhs*rhs <= 0 and lhs != rhs
    def number(n):
        i,j=divmod(n,den)
        return f'{i}.{j:0{places}d}'
    return number(l),number(r)


def main():
    import sys
    if sys.flags.optimize:
        raise RuntimeError("Use Python without -O.")
    verify_interval()
    mid=Fraction("6.29137774")
    assert rational_value(CLO)<145565
    assert rational_value(mid)>145651
    assert rational_value(CHI)<145565
    for c in (CLO, mid, CHI):
        q=rational_value(c)
        assert q == value_from_original_rows(c)
        print(f"At c={c}, outward thousandths of f(c): [{floor(1000*q)}, {ceil(1000*q)}] / 1000.")
    assert evaluate(Interval.rational(CLO))[1].lo>0
    assert evaluate(Interval.rational(CHI))[1].hi<0
    print("For f(c)=145650, certified c intervals:")
    print(root_enclosure("6.29137772","6.29137773",145650))
    print(root_enclosure("6.29137775","6.29137776",145650))


if __name__=="__main__":
    main()

