"""Certified lower bound for close-packed dimers on the simple cubic lattice."""
import json
from fractions import Fraction as Q
from math import isqrt

S = 10**18
N = 65536
DEN = 10**13
UPPER = '0.4576'  # The documented one-sided upper endpoint (Lundow).
def fl(x):
    return x.numerator // x.denominator

def lower_log(z):
    u = (z - 1) / (z + 1)
    assert 0 < u < 1
    return 2 * sum(u ** (2*j+1) / (2*j+1) for j in range(32))

def enclosure():
    accum = 0
    for j in range(N):
        l, h = Q(j,6*N), Q(j+1,6*N)
        z = 1 - 4*l + 8*l*l
        root = Q(isqrt(fl(z*S*S)), S)
        assert root*root <= z
        a = max(Q(0), (root - 1 + 2*l) / 2)
        assert a*(1-2*l+a) <= l*l
        x = 4*a*a / (h*(1-h))
        assert 0 <= x < 1
        accum += fl(S * sum(x**k / (2*k) for k in range(1,9)))
    entropy = lower_log(Q(3125,1296))/2 + Q(accum,S*N)
    return str(Q(fl(DEN*entropy), DEN)), UPPER

if __name__ == '__main__':
    print(json.dumps({'interval': list(enclosure())}))
