#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Cubic dimer lower bound using a layer-exchanging helical quotient.

Modified by @TheBeems from @MoistGavin, PR #267460 at 57ca8e560d19.
The new lower certificate uses the norm of the reflected transfer
image, supported seam Gram blocks and a projected subspace iteration.
The statements below describe the source of the original routines.

Adapted from green87945's #262658 at 3f960ed3403b (Apache-2.0),
itself adapting MarcinSiennicki's #258274 at 17890765ef77. Retains
the open transfer and seam contractions. Changes include the signed
second cut, new helical gate and order, single-step certification
and updated rational rounding and endpoint computation.
"""

import itertools
import json
import math
import os
from fractions import Fraction

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
import numpy as np



class Transfer:
    def __init__(self,sites,dtype,exterior_bits=20):
        self.n = len(sites)
        self.sites = sites
        self.dtype = dtype
        self.scratch = np.empty(1 << exterior_bits,dtype=dtype)
        self.term = np.empty_like(self.scratch)
        self.plans = []
        for i,(m,b,edges) in reversed(tuple(enumerate(sites))):
            flip = self.n-1-i
            neighbors = [(self.n-1-j,dtype(w/128)) for j,w in edges]
            excluded = {flip,*(j for j,_ in neighbors)}
            external = [j for j in range(self.n) if j not in excluded]
            pinned = external[:max(0,len(external)-exterior_bits)]
            cases = sorted(itertools.product((0,1),repeat=len(neighbors)),key=sum)
            self.plans.append((flip,dtype(m/128),dtype(b/128),neighbors,pinned,cases))

    def apply(self,values):
        axes = values.reshape((2,)*self.n)
        for head,mono,bond,neighbors,pinned,cases in self.plans:
            for case in cases:
                index = [slice(None)]*self.n
                for bit,(neighbor,_) in zip(case,neighbors):
                    index[neighbor] = bit
                for tile in itertools.product((0,1),repeat=len(pinned)):
                    for bit,axis in zip(tile,pinned):
                        index[axis] = bit
                    index[head] = 0
                    vacant = axes[tuple(index)]
                    index[head] = 1
                    occupied = axes[tuple(index)]
                    buf = self.scratch[:vacant.size].reshape(vacant.shape)
                    term = self.term[:vacant.size].reshape(vacant.shape)
                    np.multiply(occupied,bond,out=buf)
                    if mono:
                        np.multiply(vacant,mono,out=term)
                        np.add(buf,term,out=buf)
                    index[head] = 0
                    for bit,(j,weight) in zip(case,neighbors):
                        if bit:
                            continue
                        index[j] = 1
                        neighbor = axes[tuple(index)]
                        if weight==1:
                            np.add(buf,neighbor,out=buf)
                        else:
                            np.multiply(neighbor,weight,out=term)
                            np.add(buf,term,out=buf)
                        index[j] = 0
                    occupied[:] = vacant
                    vacant[:] = buf


def exp_upper(x):
    term = total = Fraction(1)
    for i in range(1,101):
        term *= x/i
        total += term
    return total + term*x/101/(1-x/102)


def products(sites):
    weights = np.array([long/128 for _,long,_ in sites])
    groups = np.ones(1 << len(sites),dtype=np.float64)
    for i,w in enumerate(weights):
        groups.reshape(-1,2,1 << i)[:,1,:] *= w
    return groups


def squared_interval_sum(center,absolute,lower):
    total = Fraction()
    for x,r in zip(center.flat,absolute.flat,strict=True):
        if not (math.isfinite(x) and math.isfinite(r) and r>=0):
            raise ArithmeticError("invalid Rayleigh contraction")
        magnitude = abs(Fraction(float(x)))
        delta = Fraction(float(r)) / (1 << 41)
        if lower:
            base = max(Fraction(),magnitude-delta)
        else:
            base = magnitude+delta
        total += base*base
    return total


def section(width, faces, weights):
    """Site order is 4*y+z. Numbers passed to Transfer are in units of 1/128."""
    a, bx, by, c, d, ex, ix, chord, v, middle = weights
    result = []
    for y in range(width):
        side = y in faces
        for z in range(4):
            i = 4*y + z
            outer = z in (0, 3)
            edges = []
            if z < 3:
                edges.append((i+1, 128 + side*(middle if z == 1 else v)))
            if y+1 < width:
                edges.append((i+4, 128+by*outer))
            if z in (0,1) and side:
                edges.append((i+2, 1/32))
            if z == 0 and side:
                edges.append((i+3, chord))
            result.append((a*outer+(c if outer else d)*side,
                           128+bx*outer+(ex if outer else ix)*side, edges))
    return result


def check_witness(q):
    if not (2.0**-80 <= q.min() and q.max() <= 2):
        raise ArithmeticError("bad trial range")


def upper_ratio(q, y, depth):
    """Compare componentwise with an inward-rounded multiple of q."""
    if not (y.min() > 2.0**-600 and y.max() < 2.0**600):
        raise ArithmeticError("bad image range")
    chunk = 1 << 17
    tiles = range(0, q.size, chunk)
    maximum = max((y[i:i+chunk] / q[i:i+chunk]).max() for i in tiles)
    proposal = Fraction(float(maximum)) * (1 + Fraction(1, 1 << 43))
    bound = Fraction(math.ceil(proposal*10**12), 10**12)
    threshold = bound * (1-Fraction(1, 2**53))**depth
    gain = np.nextafter(float(threshold), 0.)
    if not 0 < Fraction(float(gain)) <= threshold:
        raise ArithmeticError("incorrect comparison threshold")
    for i in tiles:
        rhs = np.nextafter(gain*q[i:i+chunk], 0.)
        if np.any(y[i:i+chunk] > rhs):
            raise ArithmeticError("comparison failed")
    return bound


def open_upper(weights):
    op = Transfer(section(6, {0, 5}, weights), np.float64)
    q = np.ones(1 << 24)
    for _ in range(32):
        op.apply(q)
        q /= q.max()
    check_witness(q)
    image = q.copy()
    op.apply(image)
    return upper_ratio(q, image, 6*24)


def seams(weights):
    # All four seam sites are the top four bits of the half mask.
    rows = np.arange(1 << 16)
    for s in range(16):
        bits = s << 12
        w = (1 + Fraction(weights[2])/128)**((s & 9).bit_count())
        yield rows[(rows & bits) == 0], bits, w


def apply_columns(op, f):
    h = f.copy(order="F")
    for col in h.T:
        op.apply(col)
    return h


def truncated_images(image, seam_data, coefficients, rank):
    """Find the leading left singular vectors using the supported Gram blocks."""
    columns = image.shape[1]
    blocks = 16
    gram = np.zeros((blocks, columns, blocks, columns))
    for s, (_, offset_s, _) in enumerate(seam_data):
        for t, (_, offset_t, _) in enumerate(seam_data[:s+1]):
            rows, _, _ = seam_data[s | t]
            first = image[rows | offset_s]
            second = image[rows | offset_t]
            gram[s, :, t, :] = (coefficients[s] * coefficients[t]) * (first.T @ second)
    eigenvalues, vectors = np.linalg.eigh(gram.reshape(blocks * columns, -1), UPLO="L")
    keep = min(rank, np.count_nonzero(eigenvalues > eigenvalues[-1] * 1.e-14))
    vectors = vectors[:, -keep:].reshape(blocks, columns, keep)
    basis = np.zeros((image.shape[0], keep))
    for s, (rows, offset, _) in enumerate(seam_data):
        basis[rows] += image[rows | offset] @ (coefficients[s] * vectors[s])
    return basis / math.sqrt(eigenvalues[-1])


def projected_trial(half, weights, basis, root):
    """Optimize the matrix on the retained subspace before dyadic rounding."""
    frame, coordinates = np.linalg.qr(basis.astype(np.float64), mode="reduced")
    f = frame / root[:, None]
    y = apply_columns(Transfer(half, np.float64), f)
    blocks = []
    for rows, offset, w in seams(weights):
        matrix = frame[rows].T @ (root[rows, None] * y[rows | offset])
        blocks.append(math.sqrt(float(w)) * (matrix + matrix.T) / 2.)
    matrix = coordinates @ coordinates.T
    for _ in range(32):
        image = sum(block @ matrix @ block for block in blocks)
        matrix = image / np.linalg.norm(image)
    values, vectors = np.linalg.eigh(matrix)
    return (f @ vectors) * np.sqrt(np.maximum(values, 0.))


def trial_basis(half, weights, rank=96, steps=16):
    # All operations in this function only choose a witness. In particular,
    # truncation error and floating-point eigensolver error are irrelevant to
    # the subsequent certificate for the selected dyadic trial.
    op = Transfer(half, np.float64)
    root = np.sqrt(products(half))
    start = np.ones(root.shape)
    for _ in range(20):
        op.apply(start)
        start /= start.max()
    basis = (root * start).reshape(-1, 1)
    basis /= np.linalg.norm(basis)
    seam_data = tuple(seams(weights))
    coefficients = tuple(math.sqrt(float(w)) / root[offset] for _, offset, w in seam_data)
    for _ in range(steps):
        y = apply_columns(op, basis / root[:, None])
        image = np.ascontiguousarray(root[:, None] * y)
        basis = truncated_images(image, seam_data, coefficients, rank)
    f = projected_trial(half, weights, basis, root)
    f = np.rint(f * 2**27) / 2**27
    if not (np.abs(f).max() <= 2**10):
        raise ArithmeticError("bad dyadic trial")
    return np.asfortranarray(f)


def moment_contraction(left, diagonal, right):
    # The explicit reductions use blocks of at most 1024 terms.
    size, rank = left.shape
    block = min(1024, size)
    if size % block or size > 65536:
        raise ArithmeticError("unexpected summation shape")
    a = np.asfortranarray(left).reshape(-1, block, rank)
    b = np.asfortranarray(diagonal * right).reshape(-1, block, rank)
    terms = np.einsum("bni,bnj->bij", a, b, optimize=False)
    return np.sum(terms, axis=0, dtype=np.float64)


def wide_lower(weights):
    """Use ||R X|| / ||X|| for the symmetric reflected transfer R."""
    half = section(4, {0}, weights)
    op = Transfer(half, np.float64)
    f = trial_basis(half, weights)
    positive = np.abs(f)
    d = products(half)[:, None]
    gram = moment_contraction(f, d, f)
    control = moment_contraction(positive, d, positive)
    denominator = squared_interval_sum(gram, control, False)
    if not denominator:
        raise ArithmeticError("zero trial")
    y = apply_columns(op, f)
    yabs = apply_columns(op, positive)
    seam_data = tuple(seams(weights))
    numerator = Fraction()
    for s, (_, offset_s, w_s) in enumerate(seam_data):
        for t, (_, offset_t, w_t) in enumerate(seam_data[:s+1]):
            rows, _, _ = seam_data[s | t]
            first = rows | offset_s
            second = rows | offset_t
            diagonal = d[rows]
            block = moment_contraction(y[first], diagonal, y[second])
            control = moment_contraction(yabs[first], diagonal, yabs[second])
            multiplicity = 1 if s == t else 2
            numerator += multiplicity * w_s * w_t * squared_interval_sum(block, control, True)
    # Floor the square root to five decimal places with exact arithmetic.
    scaled = numerator * 10**10 / denominator
    return Fraction(math.isqrt(scaled.numerator // scaled.denominator), 10**5)


def gate(a, b, c):
    """Incoming endpoints j (offset 12), i (head) to new p, j'."""
    mat = np.zeros((4, 4, 4, 4))
    for j, i, p, q in itertools.product(range(4), repeat=4):
        swap = ((q & 1) << 1) | (q >> 1)
        if (i & p) or ((i | p) & q) or (swap & j):
            continue
        rest = 3 ^ i ^ p ^ q
        mono = (1., a, a*a)[rest.bit_count()]
        x = (1., b, b*b)[p.bit_count()]
        y = (1., c, c*c)[q.bit_count()]
        mat[j, i, p, j | swap] = x*y*(mono + (rest == 3))
    return mat.reshape(16, 16)


def turn(mat, source, out, *, certify=False):
    """Slots farthest first. Spectator assignments are independent columns."""
    n = len(source) // 16
    src = source.reshape(16, n)
    dst = out.reshape(4, n, 4)
    batch = 1 << 15
    for start in range(0, n, batch):
        tile = src[:, start:start+batch]
        if certify:
            block = np.zeros_like(tile)
            for row, values in enumerate(mat):
                for col, value in enumerate(values):
                    if value:
                        block[row] += value * tile[col]
        else:
            block = mat @ tile
        dst[:, start:start+batch, :] = block.reshape(4, 4, -1).transpose(0, 2, 1)


def helical_upper(weights):
    a, bx, by = weights[:3]
    mat = gate(a/128, 1+bx/128, 1+by/128)
    q = np.ones(4**13, dtype=np.float32)
    image = np.empty_like(q)
    for i in range(390):
        if i == 220:
            del image
            q = q.astype(np.float64)
            image = np.empty_like(q)
        turn(mat.astype(q.dtype), q, image)
        image /= image[0]
        q, image = image, q
    # The proof uses just the final binary64 witness and this one exact
    # dyadic gate, with rounding bounds for the products and additions.
    check_witness(q)
    turn(mat, q, image, certify=True)
    return upper_ratio(q, image, 10)


def endpoint(p, q, c):
    # exp(4*b) <= p / (q c^2)
    limit = p / (q * c**2)
    scale = 10**13
    lo, hi = 4400000000000, 4576000000000
    if exp_upper(Fraction(4*lo, scale)) > limit:
        raise ArithmeticError("initial endpoint")
    while hi-lo > 1:
        mid = (hi+lo)//2
        if exp_upper(Fraction(4*mid, scale)) <= limit:
            lo = mid
        else:
            hi = mid
    return f"0.{lo:013d}"


def main():
    np.seterr(divide="raise", over="raise", invalid="raise")
    if np.finfo(float).nmant != 52:
        raise ArithmeticError("expected binary64")
    one = np.float64(1)
    half = np.float64(2.0**-53)
    if one+half != one or one+3*half != np.nextafter(np.nextafter(one, 2.), 2.):
        raise ArithmeticError("round to nearest required")

    # Convert units of 1/512 to the section routine's units of 1/128.
    # Last two are signed increments to existing z edges at exposed y.
    weights = tuple(x/4 for x in (95, 83, 82, 112, 97.125, 124, 199, 210.875, -17, -54))
    p = wide_lower(weights)
    p = Fraction((10**5*p)//1, 10**5)
    print("P >=", p, flush=True)
    q = open_upper(weights)
    print("Q <=", q, flush=True)
    c = helical_upper(weights)
    print("C <=", c, flush=True)
    print(json.dumps({"interval": [endpoint(p, q, c), "0.4576"]}))


if __name__ == "__main__":
    main()
