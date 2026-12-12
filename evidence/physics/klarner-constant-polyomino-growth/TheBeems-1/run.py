# SPDX-License-Identifier: Apache-2.0
"""Adapted from jaykobdetar, PR #267925 (772cdce6), with all-phase marker counting. Original transfer function follow retained."""
from functools import cache
from collections import defaultdict
from fractions import Fraction
import json

@cache
def follow(s, i, marker):
    # A shift removes the oldest cell. -1 stores an endpoint label.
    left = s[0]
    near = s[-1] if i else 0

    def canon(w):
        names = {0: 0, -1: -1}
        for t in w:
            if t not in names:
                names[t] = len(names) - 1
        return tuple(names[t] for t in w)

    vacant = canon(s[1:] + (0,))
    linked = {a for a in (left, near) if a}
    vertex = -1 if marker or -1 in linked else len(s) + 1
    taken = canon(tuple(vertex if x in linked else x for x in s[1:]) + (vertex,))
    return vacant, taken


def joint(w,h,root,p,v):
    # Mark four statuses in the last two columns. Scan from the partner.
    marks = {(w-1)*h+5:1,(w-2)*h+5:2,(w-1)*h+4:4,(w-1)*h+6:8}
    dist = {((0,)*h,0):1}
    for j in range(w*h):
        new = defaultdict(int)
        bit = marks.get(j,0)
        for (s,m), n in dist.items():
            u, t = follow(s,j%h,j==root)
            if j != root and (j<root or -1 in u):
                new[u,m] += (v-p)*n
            if j<root or -1 in t:
                new[t,m|bit] += p*n
        dist = new
    follow.cache_clear()
    bins = [[0]*16 for _ in range(32)]
    for (s,m), n in dist.items():
        key = sum(1<<j for j,y in enumerate((4,6,3,7,5)) if s[y]==-1)
        bins[key][m] += n
    return [[sum(row[m] for key,row in enumerate(bins) if key&(mask|16)) for m in range(16)] for mask in range(16)]


def check(b, message):
    if not b:
        raise ArithmeticError(message)


def bits(j):
    return [(j >> i) & 1 for i in range(4)]


def score(m,i):
    d,e,f,g = bits(m)
    a,r,l,h = bits(i)
    N = a*r + l*(a|d) + h*(a|e)
    return 491 + 474*(a+d) + 419*(a+e) + 543*(N+d*f) + 391*(N+e*g)


def allowed(m,i,j):
    # If the centre-right site is absent, any new diagonal must touch
    # a vertical neighbour of the anchor and no second-right site is added.
    return (i & ~j) == 0 and ((j & 1) or ((j ^ i) & ~((m&3)*4)) == 0)


def route(m, sources, targets):
    # Integer augmenting paths. 0..15 inputs, 16..31 outputs, 32 source, 33 sink.
    total = sum(sources)
    rem = [[0]*34 for _ in range(34)]
    for i in range(16):
        rem[32][i] = sources[i]
        rem[16+i][33] = targets[i]
        for j in range(16):
            if allowed(m,i,j):
                rem[i][16+j] = total
    while total:
        prev = [-1]*34
        prev[32] = 32
        queue = [32]
        for x in queue:
            for y,cap in enumerate(rem[x]):
                if cap > 0 and prev[y] < 0:
                    prev[y] = x
                    queue.append(y)
            if prev[33] >= 0:
                break
        check(prev[33] >= 0, "transport obstruction")
        y = 33
        add = total
        while y != 32:
            x = prev[y]
            add = min(add,rem[x][y])
            y = x
        y = 33
        while y != 32:
            x = prev[y]
            rem[x][y] -= add
            rem[y][x] += add
            y = x
        total -= add


def certify(data):
    L = Fraction("4.00253176")
    lower = "4.002531760000000193"
    bound = Fraction(lower)
    p0 = Fraction(19989878,10**8)
    z = 1/bound
    p = z/(1+z)
    q = 1-p
    K = Fraction(2051,1000)
    q0 = 1-p0
    check(0 < p0 <= p < 1 and 4 <= 5*q0 and 6*q0 < 5 and 5*q0**4 < K, "cluster cost")
    P = Fraction(sum(data[0]), 10**2288)
    check(P > 0, "empty bridge event")
    c = z*P/(1000*K)
    scale = 10**16
    def prob(i,t):
        k = i.bit_count()
        return t**k * (1-t)**(4-k)
    for m in range(16):
        targets = []
        for j in range(16):
            conditional = Fraction(data[m][j],10**2288) / prob(j,p0)
            check(0 <= conditional <= 1, "bad conditional probability")
            targets.append(int(scale*1000*prob(j,p)*conditional/P))
        for t in range(16):
            sources = []
            for i in range(16):
                f = 0 if i&t else scale*prob(i,p)*score(m,i)/q**t.bit_count()
                sources.append(-(-f//1))
            route(m,sources,targets)
    M = max(score(m,i) for m in range(16) for i in range(16))
    D = 241**2-1
    eps = Fraction(20857,10**24)
    check(0 < M*eps < 1 and c*(1-D*M*c)*(1-M*eps) >= eps, "packing")
    rate = 491 + 474 + 419 + 543 + 391
    check(L*(1+eps*rate) > bound, "growth")
    return [lower, "4.53"]


if __name__ == "__main__":
    print(json.dumps({"interval":certify(joint(26,11,4,19989878,100000000))}))
