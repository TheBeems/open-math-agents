"""Construct and audit a finite automaton, then check its certificate for fixed polyhexes."""
# Adapted from meowalka PR #260568, commit acc794083c4cb2555baea412e322d4684d2bf3db (Apache-2.0).
# Lower construction adapted from rough93 PR #243816,
# commit e5a941b5b5ae961731369f75465ba1c2379d2b37, Apache-2.0.
# rough93 adapted from futurum-dev, PR #225129 (Apache-2.0),
# commit cb292f61adfc6e787fd006d575010c6cdd7226f0.
import os
for variable in ("OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "OMP_NUM_THREADS",
                 "MKL_NUM_THREADS", "BLIS_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[variable] = "1"

from fractions import Fraction
import json
import resource
import hashlib
import math
import sys
import time
import numpy as np


WIDTH = 23
BUDGET = 118_000_000
TRAIN_WIDTH = 18
WARM_STEPS = 60
STEPS = 150
CANDIDATES = ("5.077", "5.0765", "5.0764", "5.0762", "5.076", "5.0758", "5.0756", "5.07541")


# Proposal. These routines only produce a literal graph and a nonnegative vector.
def partitions(r):
    """Noncrossing partitions of the cyclic runs, in order of first encounter."""
    words = [((), (), 0)]
    for _ in range(r):
        words = [(p+(v,), stack[:i]+(v,), max(last, v))
                 for p, stack, last in words
                 for i, v in enumerate(stack+(last+1,))]
    return [p for p, _, _ in words]


def smooth_masks(w):
    # Number of consecutive occupied sites at newest end is 0, 1 or 2.
    p0, p1, p2 = np.array([0], np.uint32), np.empty(0, np.uint32), np.empty(0,np.uint32)
    for j in range(w):
        p0,p1,p2=np.concatenate((p0,p1,p2)), p0+(1<<j), p1+(1<<j)
    m = np.concatenate((p0,p1,p2))
    m = m[((m & 1) == 0) | (((m >> (w-1)) == 0) & ((m & 2)==0))]
    m.sort()
    return m


def canon(values):
    rename={}
    return tuple(rename.setdefault(v,len(rename)+1) for v in values)


def shape(mask, w):
    """Read runs from oldest to newest, and remember the label index at each site."""
    ids=[]
    runs=0
    for j in range(w):
        if not ((mask>>j)&1):
            ids.append(0)
            continue
        if j==0 or ids[-1]==0:
            runs+=1
        ids.append(runs)
    return ids


def dest_masks(m, w, q):
    out=(m>>1) | (q << (w-1))
    # The only possible new triple is the one ending in the inserted contact.
    if q:
        triple=(out>>(w-3))==7
        out=out & ~(triple.astype(np.uint32) << (w-2))
    unnecessary=((out>>1) | (out>>(w-1))) & 1
    return out & ~unnecessary


def transitions(example,w,ps,q):
    seq=shape(example,w)
    dm=int(dest_masks(np.array([example],np.uint32),w,q)[0])
    dr=shape(dm,w)
    first=[i for i,v in enumerate(dr) if v and (not i or not dr[i-1])]
    out=[]
    for p in ps:
        word=[p[j-1] if j else 0 for j in seq]
        if not q and word[0] and word[0] not in word[1:]:
            out.append(None)
            continue
        tail=word[1:]+[0]
        if q:
            touch={word[0],word[1],word[-1]}-{0}
            tail=[w+1 if v in touch else v for v in tail]
            tail[-1]=w+1
        out.append(canon(tail[j] for j in first))
    return out


def options(words,ranks,r):
    absent=2**30
    def rank(p):
        return ranks[len(p)].get(p,absent)
    yield -1,np.array([rank(p) if p is not None else absent for p in words],np.int32)
    for k in range(r):
        yield k,np.array([rank(canon(p[:k]+p[k+1:])) if p and (p[k] in p[:k] or p[k] in p[k+1:])
                          else absent for p in words],np.int32)
    for k in range(r):
        yield -1,np.array([rank(canon(p[:k]+(r+1,)+p[k+1:])) if p and (p[k] in p[:k] or p[k] in p[k+1:])
                           else absent for p in words],np.int32)


def train(s, seed, z, iters=80):
    n = s.shape[1]
    right = np.ones(n)
    left = right.copy()
    for _ in range(iters):
        left[0] = right[0] = 0
        right = right[s[0]] + z*right[s[1]]
        right /= right[seed]
        left = np.bincount(s[0], left, minlength=n) + z*np.bincount(s[1], left, minlength=n)
        left[0] = 0
        left /= left.max()
    mass = left*right
    return mass/mass.sum()


def gap_bits(masks,runs):
    starts=masks & ~(masks<<1)
    starts &= starts-np.uint32(1)
    sig=np.zeros(len(masks),np.int32)
    for j in range(7):
        bit=starts & -starts
        sig |= (((bit>>2) & masks)!=0).astype(np.int32)<<j
        starts &= starts-np.uint32(1)
    sig[runs>8]=0
    return sig



def run_counts(masks):
    starts = masks & ~(masks << 1)
    pop = np.array([i.bit_count() for i in range(256)], np.uint8)
    return pop[starts.view(np.uint8).reshape(-1, 4)].sum(axis=1, dtype=np.uint8)


def full_catalogue(w):
    masks = smooth_masks(w)
    runs = run_counts(masks)
    parts = [partitions(r) for r in range(int(runs.max())+1)]
    order = [np.arange(len(ps), dtype=np.int32)[None, :] for ps in parts]
    sizes = np.array([len(ps) for ps in parts], np.int32)[runs]
    return masks, runs, np.zeros(len(masks), np.int32), sizes, parts, order, order


def partition_training(src):
    table,s,seed,_=make_graph(full_catalogue(src),src,require_exact=True)
    mass=train(s,seed,1/5.01,96)
    masks,base,local,code=table
    runs = run_counts(masks)
    gap=gap_bits(masks,runs)
    weights=[]
    for r in range(src//2+1):
        num=len(partitions(r))
        arr=np.zeros(((1<<max(0,r-1)) if r<=8 else 1,num))
        ii=np.flatnonzero(runs==r)
        step=max(1,262144//num)
        for i in range(0,len(ii),step):
            ix=ii[i:i+step]
            v=mass[base[ix,None]+np.arange(num)]
            for g in np.unique(gap[ix]):
                arr[g]+=v[gap[ix]==g].sum(axis=0)
        weights.append(arr)
    return masks,np.add.reduceat(mass,base),weights


def conditioned(w,budget,src=17):
    old,freq,trained=partition_training(src)
    masks=smooth_masks(w)
    runs = run_counts(masks)
    gap=gap_bits(masks,runs)
    overlap = 4
    left_width = w // 2 + overlap // 2
    right_start = left_width - overlap
    right_width = w - right_start
    left = np.bincount(old % (1 << left_width), freq, minlength=1 << left_width)
    right = np.bincount(old >> (src - right_width), freq, minlength=1 << right_width)
    # Match the two partial marginals on the shared sites.
    left_overlap = left.reshape(1 << overlap, -1).sum(axis=1)
    right_overlap = right.reshape(-1, 1 << overlap).sum(axis=0)
    overlap_mass = np.sqrt(left_overlap * right_overlap)
    middle = (masks >> right_start) % (1 << overlap)
    score = left[masks % (1 << left_width)] * right[masks >> right_start]
    score /= np.maximum(overlap_mass[middle], 1e-75)
    families=[]; orders=[]; inverse=[]; profiles=[]
    for r in range(int(runs.max())+1):
        if r<len(trained):
            ps=partitions(r)
            empirical=trained[r]
            global_w=empirical.sum(axis=0)
        else:
            d={}
            for i in np.argsort(-global_w)[:350]:
                p=ps[i]
                for k,v in enumerate(p):
                    for j in (r,v):
                        sub=canon(p[:k]+(j,)+p[k:])
                        d[sub]=d.get(sub,0.)+global_w[i]/(2*(r-1))
            d.setdefault(tuple(range(1,r+1)),1e-30)
            ps=list(d)
            global_w=np.array(list(d.values()))
            empirical=global_w[None,:]
        global_w=np.maximum(global_w,1e-75)
        families.append(ps)
        num=len(ps)
        sing=ps.index(tuple(range(1,r+1)))
        order=np.empty(empirical.shape,np.int32)
        cost=np.empty(empirical.shape)
        # Extrapolate unseen gap classes using a local odds factor, shrunk
        # toward the marginal distribution from the training width.
        same=np.array([[p[j]==p[j+1] for p in ps] for j in range(r-1)],bool)
        if r>=2 and len(empirical)>1:
            g=np.arange(len(empirical))
            tight=np.array([(empirical[(g>>j)&1 != 0].sum(axis=0)) for j in range(r-1)])
            # Conditional probability of a one-site gap given whether its ends agree.
            prob=np.empty((r-1,2))
            for j in range(r-1):
                for eq in (0,1):
                    keep=same[j]==eq
                    prob[j,eq]=np.clip(tight[j,keep].sum()/global_w[keep].sum(),.04,.96)
        for group,data in enumerate(empirical):
            model=global_w.copy()
            if r>=2 and len(empirical)>1:
                for j in range(r-1):
                    t=prob[j,same[j].astype(int)]
                    model*=t if (group>>j)&1 else 1-t
            model/=model.sum()
            if data.sum()>0:
                model=.8*(data/data.sum())+.2*model
            o=np.argsort(-model,kind="stable")
            order[group]=np.r_[sing,o[o!=sing]]
            cost[group]=-np.log(np.maximum(model[order[group]],1e-75))
        inv=np.empty_like(order)
        np.put_along_axis(inv,order,np.broadcast_to(np.arange(num),order.shape),axis=1)
        orders.append(order)
        inverse.append(inv)
        profiles.append(cost)
    # At a fixed threshold, collect the per-mask numbers of admitted partitions.
    # Evaluate by shape class, with per-position mask scores sorted only once.
    ls=np.log(np.maximum(score,1e-75))
    groups=[]
    for r,cost in enumerate(profiles):
        rows=np.flatnonzero(runs==r)
        for g in np.unique(gap[rows]):
            ix=rows[gap[rows]==g]
            groups.append((ix,ls[ix],cost[g,1:]))
    def sizes(cut):
        out=np.ones(len(masks),np.int32)
        for ix,score,prof in groups:
            out[ix]+=np.searchsorted(prof,cut+score)
        return out
    lo,hi=-100.,200.
    for _ in range(32):
        mid=(lo+hi)/2
        if sizes(mid).sum()<=budget:
            lo=mid
        else:
            hi=mid
    return masks,runs,gap,sizes(lo),families,orders,inverse


def make_graph(cat,w,existing=None,value=None,require_exact=False):
    masks,runs,gap,size,families,orders,inverse=cat
    dicts=[{p:i for i,p in enumerate(ps)} for ps in families]
    ends=np.cumsum(size)
    n=int(ends[-1])
    if n>=2**31: raise ValueError("ID overflow")
    offsets=(ends-size).astype(np.int32)
    index=np.zeros(1<<w,np.int32); index[masks]=np.arange(len(masks),dtype=np.int32)
    s=np.zeros((2,n),np.int32) if existing is None else existing
    codes=[]
    local=np.empty(len(masks),np.int32)
    ptr=0
    for r,ps in enumerate(families):
        rows=np.flatnonzero(runs==r)
        cp=np.array([sum(v<<(4*j) for j,v in enumerate(p)) for p in ps],np.uint64)
        for g in np.unique(gap[rows]):
            ix=rows[gap[rows]==g]
            order=orders[r][g,:size[ix].max()]
            local[ix]=ptr-offsets[ix]; ptr+=len(order)
            codes.append(cp[order])
    for r in range(1,len(families)):
        rows=np.flatnonzero(runs==r)
        m=masks[rows]
        sig=(m&7)|((m>>(w-2))<<3)
        for cls in np.unique(sig):
            group=rows[sig==cls]
            group=group[np.argsort(size[group],kind="stable")]
            for q in (0,1):
                # Only compute transition templates used in some source mask.
                used=np.zeros(len(families[r]),bool)
                for g in np.unique(gap[group]):
                    maxsize=size[group[gap[group]==g]].max()
                    used[orders[r][g,:maxsize]]=True
                use=np.flatnonzero(used)
                words=transitions(int(masks[group[0]]),w,[families[r][j] for j in use],q)
                dr=next((len(p) for p in words if p is not None),0)
                if not dr:
                    continue
                valid=np.zeros(len(used),bool); valid[use]=[p is not None for p in words]
                acts=[]
                for cut,rank in options(words,dicts,dr):
                    rr=np.full(len(used),-1,np.int32)
                    rr[use]=np.where(rank<2**30,rank,-1)
                    acts.append((cut,rr))
                a=0
                for b in np.searchsorted(size[group],2**np.arange(18),side="right"):
                    ixgroup=group[a:b]; a=b
                    if not len(ixgroup):
                        continue
                    span=int(size[ixgroup[-1]])
                    col=np.arange(span,dtype=np.int32)
                    chunk=max(1,32768//span)
                    for i in range(0,len(ixgroup),chunk):
                        ix=ixgroup[i:i+chunk]
                        active=col<size[ix,None]
                        dm=dest_masks(masks[ix],w,q)
                        base=index[dm]
                        src=orders[r][gap[ix],:span]
                        def candidate(target,rank,runs_out):
                            loc=inverse[runs_out][gap[target,None],rank]
                            return offsets[target,None]+loc,(rank>=0)&(loc<size[target,None])
                        exact=acts[0][1][src]
                        dest,fit=candidate(base,exact,dr)
                        dest=np.where(fit,dest,0)
                        missing=(~fit)&active&valid[src]
                        ids=offsets[ix,None]+col
                        if require_exact and missing.any():
                            raise ValueError("missing exact template in full catalogue")
                        if missing.any():
                            miss_rows, miss_columns = np.nonzero(missing)
                            source = src[miss_rows, miss_columns]
                            masks_missing = dm[miss_rows]
                            base_missing = base[miss_rows]
                            exact_missing = exact[miss_rows, miss_columns]
                            unresolved = np.ones(len(miss_rows), dtype=bool)
                            winners = offsets[base_missing].copy()
                            if value is not None:
                                winners = s[q, ids[miss_rows, miss_columns]]
                                winner_values = value[winners]
                            def offer(target, rank, runs_out, possible):
                                loc = inverse[runs_out][gap[target], rank]
                                cand = offsets[target] + loc
                                take = possible & unresolved & (rank >= 0) & (loc < size[target])
                                if value is not None:
                                    proposal = value[np.where(take, cand, 0)]
                                    take &= proposal > winner_values
                                    np.copyto(winner_values, proposal, where=take)
                                np.copyto(winners, cand, where=take)
                                if value is None:
                                    unresolved[take] = False
                            st = masks_missing & ~(masks_missing << 1)
                            for _ in range(dr):
                                if value is None and not unresolved.any():
                                    break
                                bit=st & -st; st &= st-np.uint32(1)
                                dbl = (masks_missing & (bit << 1)) != 0
                                # Only double runs keep the same gap-class dimension.
                                for drop in (bit,bit<<1):
                                    target = index[masks_missing & ~np.where(dbl, drop, 0)]
                                    offer(target, exact_missing, dr, dbl)
                            st = masks_missing & ~(masks_missing << 1)
                            for cut,rank in acts[1:]:
                                if value is None and not unresolved.any():
                                    break
                                if cut<0:
                                    offer(base_missing, rank[source], dr, True)
                                else:
                                    bit=st & -st; st &= st-np.uint32(1)
                                    target = index[masks_missing & ~(bit | ((bit << 1) & masks_missing))]
                                    offer(target, rank[source], dr-1, True)
                            dest[miss_rows, miss_columns] = winners
                        s[q,ids[active]]=dest[active]
    cuts=np.append(offsets[np.searchsorted(masks,[1<<j for j in range(w)])],n)
    return (masks,offsets,local,np.concatenate(codes)),s,int(offsets[index[1<<(w-1)]]),cuts


def iterate(s, seed, cuts, iters, initial=None):
    x=np.ones(s.shape[1],np.float32) if initial is None else initial
    x[0]=0
    y=x.copy()
    spans=[slice(i,min(i+131072,b)) for a,b in zip(cuts[:-1],cuts[1:]) for i in range(a,b,131072)]
    for k in range(iters):
        for sl in spans:
            np.add(x[s[1,sl]], y[s[0,sl]], out=y[sl])
        if (k + 1) % 60 == 0:
            print("iterate seed ratio", k + 1, float(y[seed] / x[seed]),
                  file=sys.stderr, flush=True)
        if (k + 1) % 16 == 0 or k + 1 == iters:
            _, exponent = math.frexp(float(y[seed]))
            y *= math.ldexp(1.0, -exponent)
        x,y=y,x
    return x


def propose_graph(w, budget, src, warm_steps):
    cat = conditioned(w, budget, src)
    table, s, seed, cuts = make_graph(cat, w)
    warm = iterate(s, seed, cuts, warm_steps)
    table, s, seed, cuts = make_graph(cat, w, existing=s, value=warm)
    return table, s, seed, cuts, warm


# Soundness-critical section. The final literal decoder, edges and seed define the graph.
def decode(table, ids, w):
    """Soundness-critical. The literal word of an ID: one 4-bit label per run of its contact mask."""
    masks,offset,local,code=table
    idx=np.searchsorted(offset,ids,side="right")-1
    m=masks[idx]
    labels=code[local[idx]+ids]
    positions = np.arange(w, dtype=np.uint32)[:, None]
    starts = m & ~(m << 1)
    prefixes = (np.uint32(2) << positions) - 1
    numbers = np.maximum(1, np.bitwise_count(starts & prefixes))
    shifts = (numbers - 1) * 4
    occupied = (m >> positions) & 1
    return (((labels >> shifts) & 15) * occupied).astype(np.uint8)


def exact_successor(word, choice):
    """Soundness-critical. Join the three earlier neighbours to the new cell, forget the oldest."""
    w = len(word)
    joined = word
    if choice == 1:
        touches = (word != 0) & ((word == word[0]) | (word == word[1]) | (word == word[-1]))
        joined = np.where(touches, w+1, word)
    out = np.empty_like(word)
    out[:-1] = joined[1:]
    out[-1] = w+1 if choice else 0
    legal = (joined[0] == 0) | (out == joined[0]).any(axis=0)
    return out, legal


def check_ids(s, n, seed):
    """Soundness-critical. Validate the two deterministic choices and the absorbing sink."""
    if (not 2 <= n < 2**31 or s.shape != (2, n) or s.dtype.kind not in "iu"
            or not 0 < seed < n or s.min() < 0 or s.max() >= n or np.any(s[:, 0])):
        raise ValueError("invalid successor IDs, seed or sink")


def validate_table(table, s, seed, w):
    """Soundness-critical. Bounds for every table lookup of decode; seed and sink words."""
    masks, base, delta, codes = table
    n=s.shape[1]
    check_ids(s,n,seed)
    if not 3<=w<=28 or masks.dtype!=np.uint32 or codes.dtype!=np.uint64:
        raise ValueError("encoding range")
    if (masks.ndim!=1 or codes.ndim!=1 or base.dtype!=np.int32 or delta.dtype!=np.int32
            or base.shape!=masks.shape or delta.shape!=base.shape or base[0]!=0
            or np.any(base[1:]<=base[:-1]) or base[-1]>=n):
        raise ValueError("invalid label offsets")
    low=base.astype(np.int64)+delta
    last=np.append(base[1:],n).astype(np.int64)-1+delta
    if low.min()<0 or last.max()>=len(codes):
        raise ValueError("label offset outside code table")
    initial=decode(table,np.array([0,seed]),w)
    if initial[:,0].any() or initial[:-1,1].any() or not initial[-1,1]:
        raise ValueError("seed or sink")


def audit(table,s,seed,w):
    """Soundness-critical. Check legality and the three weakening conditions on every live edge."""
    validate_table(table,s,seed,w)
    checked=0
    for i in range(1,s.shape[1],8192):
        ids=np.arange(i,min(i+8192,s.shape[1]),dtype=np.int32)
        word=decode(table,ids,w)
        if word.max()>w or not word.any(axis=0).all():
            raise ValueError("invalid source word")
        for q in (0,1):
            out,legal=exact_successor(word,q)
            targets=s[q,ids]
            live=targets!=0
            if (live & ~legal).any():
                raise ValueError("edge survives illegal update")
            e=np.take(out, np.flatnonzero(live), axis=1)
            dest=decode(table,targets[live],w)
            keep=dest!=0
            if (keep & (e==0)).any():
                raise ValueError("invented occupied contact")
            col=np.arange(dest.shape[1])
            parent=np.zeros((len(col),16),np.uint8)
            for v,b in zip(dest,e):
                parent[col,v]=b
            if (keep & (parent[col,dest]!=e)).any():
                raise ValueError("invented connection")
            blocks = np.uint32(1) << e
            present = np.bitwise_or.reduce(blocks, axis=0)
            retained = np.bitwise_or.reduce(np.where(keep, blocks, 0), axis=0)
            if np.any((present & ~retained) >> 1):
                raise ValueError("lost exact block")
            checked+=len(ids)
    if checked!=2*(s.shape[1]-1):
        raise ValueError("incomplete audit")
    return checked






def dyadic_parts(bits):
    """Return exact mantissa and exponent+150, including subnormal values."""
    raw = (bits >> np.uint32(23)) & np.uint32(255)
    mantissa = ((bits & np.uint32((1 << 23)-1)).astype(np.uint64)
                + np.where(raw != 0, np.uint64(1 << 23), np.uint64(0)))
    return mantissa, np.maximum(raw, 1).astype(np.int16)

def lower_term(bits, ids, factor, parent_exponent, rhs, shift):
    """A uint64 lower bound on factor*x[ids] in a row's dyadic unit.

    Positive shifts are exact, with saturation at rhs. Negative shifts
    are exact floor division by a power of two. All intermediates are bounded.
    """
    mantissa, exponent = dyadic_parts(bits[ids])
    term = np.uint64(factor)*mantissa
    delta = exponent-parent_exponent+shift
    left_shift = np.clip(delta, 0, 63).astype(np.uint64)
    threshold = rhs >> left_shift
    left = np.minimum(term, threshold) << left_shift
    np.copyto(left, rhs, where=term > threshold)
    right_shift = np.clip(-delta, 0, 64).astype(np.uint64)
    right = term >> right_shift
    return np.where(delta >= 0, left, right)

def verify_dyadic(x, s, w, seed, rate, cuts):
    """Prove Q(1/rate)x >= x using exact integer lower bounds on every row."""
    p, q = rate.numerator, rate.denominator
    if not (p > 0 and q > 0):
        raise ValueError("nonpositive rate")
    shift = 63-p.bit_length()-24
    if (shift < 0 or max(p, q)*((1 << 24)-1) >= 1 << 64
            or p*((1 << 24)-1)*(1 << shift) >= 1 << 63):
        raise ValueError("integer arithmetic bounds")
    n = s.shape[1]
    if x.dtype != np.float32 or x.shape != (n,):
        raise ValueError("witness shape or type")
    bits = x.view(np.uint32)
    if bits[0] != 0 or bits[seed] == 0:
        raise ValueError("sink or seed weight")
    for i in range(0, n, 65536):
        b = bits[i:i+65536]
        if np.any(b >> np.uint32(31)) or np.any(((b >> np.uint32(23)) & 255) == 255):
            raise ValueError("negative or nonfinite witness")
    if (cuts.shape != (w+1,) or cuts.dtype.kind not in "iu" or cuts[0] != 1
            or cuts[-1] != n or np.any(cuts[1:] < cuts[:-1])):
        raise ValueError("invalid vacant bands")
    long_rows = 0
    for a, b in zip(cuts[:-1], cuts[1:]):
        for i in range(a, b, 65536):
            sl = slice(i, min(i+65536, b))
            empty = s[0, sl]
            if np.any(empty >= a):
                raise ValueError("vacant edge does not descend")
            mantissa, parent_exponent = dyadic_parts(bits[sl])
            rhs = (np.uint64(p)*mantissa) << np.uint64(shift)
            lower = lower_term(bits, s[1, sl], q, parent_exponent, rhs, shift)
            np.minimum(lower, rhs, out=lower)
            part = lower_term(bits, empty, p, parent_exponent, rhs, shift)
            lower += np.minimum(part, rhs-lower)
            short = lower == rhs
            if short.all():
                continue
            ids = i+np.flatnonzero(~short)
            parent_exponent = parent_exponent[~short]
            rhs = rhs[~short]
            lower = np.zeros(len(ids), np.uint64)
            long_rows += len(ids)
            for _ in range(w):
                part = lower_term(bits, s[1, ids], q, parent_exponent, rhs, shift)
                lower += np.minimum(part, rhs-lower)
                ids = s[0, ids]
                if not ids.any():
                    break
            if ids.any():
                raise ValueError("vacant chain too long")
            if not (lower == rhs).all():
                raise ArithmeticError("exact dyadic row certificate failed")
    return long_rows, shift

def compute():
    """Audit the graph and prove Q(1/rate)v >= v by exact integer bounds."""
    start = time.perf_counter()
    print("begin setup", WIDTH, BUDGET, TRAIN_WIDTH, WARM_STEPS, STEPS,
          flush=True, file=sys.stderr)
    table, s, seed, cuts, warm = propose_graph(WIDTH, BUDGET, TRAIN_WIDTH, WARM_STEPS)
    for array in (*table, s, cuts):
        array.setflags(write=False)
    print("live states", s.shape[1]-1, "setup seconds", time.perf_counter()-start,
          file=sys.stderr, flush=True)
    checked = audit(table, s, seed, WIDTH)
    del table
    print("audited state/choice pairs", checked, "at seconds", time.perf_counter()-start,
          file=sys.stderr, flush=True)
    x = iterate(s, seed, cuts, STEPS, initial=warm)
    del warm
    x.setflags(write=False)
    for candidate in CANDIDATES:
        try:
            long_rows, shift = verify_dyadic(x, s, WIDTH, seed, Fraction(candidate), cuts)
            break
        except ArithmeticError:
            print("exact dyadic endpoint failed", candidate, file=sys.stderr, flush=True)
    else:
        raise ArithmeticError("no certified endpoint")
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    if sys.platform != "darwin":
        peak *= 1024
    print("verified exact dyadic", candidate, "expanded rows", long_rows,
          "row normalization shift", shift, "seconds", time.perf_counter()-start,
          "peak RSS bytes", peak, file=sys.stderr, flush=True)
    print("successor sha256", hashlib.sha256(memoryview(s).cast("B")).hexdigest(),
          file=sys.stderr, flush=True)
    print("dyadic witness sha256", hashlib.sha256(memoryview(x).cast("B")).hexdigest(),
          file=sys.stderr, flush=True)
    return candidate

if __name__ == "__main__":
    # Voege and Guttmann (2003) prove the cited upper bound 5.9047.
    print(json.dumps({"interval": [compute(), "5.9047"]}))
