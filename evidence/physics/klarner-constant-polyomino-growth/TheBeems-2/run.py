# SPDX-License-Identifier: Apache-2.0
"""All-anchor coupling from TheBeems #269886 with fixed partner and weighted BFS.
The function follow is from jaykobdetar, #267925 (772cdce6)."""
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
                new[t,m|bit] += n if j==root else p*n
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
    a,r,lo,hi = bits(i)
    return (834445 + 233514*d + 181433*e + 1518898*a*r + 938719*d*f +
            165230*d*e + 1311424*lo*(a|d) + 1312719*hi*(a|e) + 396951*(g-f))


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


from itertools import combinations
import numpy as np
def automaton(radius):
    # Gaussian integers in a frame with the incoming step pointing right.
    dirs = (1,1j,-1j)
    def zone(u):
        return {u,u+1,u-1,u+1j,u-1j}
    def view(cells,step):
        return frozenset((pt-step)/step for pt in cells if abs((pt-step).real)+abs((pt-step).imag)<=radius)
    states = [(frozenset(),frozenset())]
    ids = {states[0]:0}
    rules = []
    for blocked,pending in states:
        future = blocked | zone(0)
        for sib in pending:
            future |= zone(sib)
        options = [d for d in dirs if d not in blocked]
        for k in range(1,len(options)+1):
            for children in combinations(options,k):
                rhs=[]
                forbid=future
                for d in children:
                    key = (view(forbid,d),view(set(children)-{d},d))
                    if key not in ids:
                        ids[key]=len(states)
                        states.append(key)
                    rhs.append(ids[key])
                    forbid = forbid | zone(d)
                rules.append((ids[blocked,pending],children,tuple(rhs)))
    return states,rules



@cache
def local(vert,dirs):
    sel = [s*(1j if vert else 1) for s in (-1,)+dirs]
    value = sum(414947 for x in sel if x.imag)
    for x,y in combinations(sel,2):
        v=x-y
        value+=2*(1518898 if not v.imag else 1103949 if not v.real else 1311424 if v.real*v.imag<0 else 1312719)
    return value-2*1518896*len(dirs)

def prepare(radius):
    states,rules=automaton(radius)
    forms=[]
    for vert in range(2):
        forms.append((None,vert,local(vert,()),()))
        for parent,dirs,rhs in rules:
            links=tuple(2*i+int(vert!=bool(d.imag)) for i,d in zip(rhs,dirs))
            forms.append((parent,vert,local(vert,dirs),links))
    return states,forms


def tree_bound(L):
    states,forms = prepare(5)
    size=2*len(states)
    print("BFS",size,len(forms)-2)
    x=Fraction(3137,10000)
    check((L*x)**250 > 4**41, "low-weight count")
    unit=10**10
    # Round up 2^(-w/10^6) for the doubled excess w.
    rates={}
    for w in set(r[2] for r in forms):
        check(w>=0,"negative exponent")
        k=w//100
        upper=int(unit*2.0**(-k/10000))+1
        check(upper>0 and (upper**10000 << k)>=unit**10000, "upper weight")
        rates[w]=upper
    leaves=[rates[local(v,())] for v in range(2)]
    base=np.tile(leaves,size//2).astype(float)/unit
    ops=[]
    for k in (1,2,3):
        data=np.array([(2*i+v,rates[w],*rhs) for i,v,w,rhs in forms if len(rhs)==k]).T
        ops.append((data[0],data[1]/unit,data[2:]))
    values=np.zeros(size)
    for _ in range(500):
        total=base.copy()
        for parents,factors,links in ops:
            term=factors.copy()
            for row in links:
                term*=values[row]
            total+=np.bincount(parents,term,minlength=size)
        values=.313705*total

    # Check every monomial directly with unbounded integers.
    vec=[int(a*unit) for a in values]
    check(min(vec)>0,"positive tree vector")
    sums=[w*unit**3 for w in leaves]*(size//2)
    for i,axis,w,children in forms:
        if i is not None:
            value=rates[w]*unit**(3-len(children))
            for child in children:
                value*=vec[child]
            sums[2*i+axis]+=value
    slack=min(v*unit**3*x.denominator-s*x.numerator for v,s in zip(vec,sums))
    print("Tree slack",slack)
    check(slack>=0,"tree majorant")
    return 834445+1518896+164000

def certify(data):
    L = Fraction("4.00253176")
    lower = "4.00253176000000027766"
    bound = Fraction(lower)
    p0 = Fraction(19989878,10**8)
    z = 1/bound
    p = z/(1+z)
    q = 1-p
    K = Fraction("2.04904")
    q0 = 1-p0
    check(0 < p0 <= p < 1 and 4 <= 5*q0 and 6*q0 < 5 and 5*q0**4 < K, "cluster cost")
    P = Fraction(sum(data[0]), 10**2368)
    check(P > 0, "empty bridge event")
    c = z*P/(1000000*K)
    scale = 10**16
    def prob(i,t):
        k = i.bit_count()
        return t**k * (1-t)**(4-k)
    for m in range(16):
        targets = []
        for j in range(16):
            conditional = Fraction(data[m][j],10**2368) / prob(j,p0)
            check(0 <= conditional <= 1, "bad conditional probability")
            targets.append(int(scale*1000*prob(j,p)*conditional/P))
        for t in range(16):
            sources = []
            for i in range(16):
                check(score(m,i)>0,"positive score")
                f = 0 if i&t else scale*prob(i,p)*score(m,i)/(1000*q**t.bit_count())
                sources.append(-(-f//1))
            route(m,sources,targets)
    M = max(score(m,i) for m in range(16) for i in range(16))
    D = 241**2-1
    reduced = c*(1-D*M*c)
    eps = reduced/(1+M*reduced)
    check(0 < M*eps < 1 and reduced>0, "packing")
    rate = tree_bound(L)
    check(L*(1+eps*rate) > bound, "growth")
    return [lower, "4.53"]


if __name__ == "__main__":
    print(json.dumps({"interval":certify(joint(27,11,4,19989878,100000000))}))
