# Adapted by TheBeems from MoistGavin PR 267451, Apache-2.0,
# commit 4989252f1913c4c886c03d7cd024c396993b42f5.
# New four-digit alphabet, new admission tables, tiled exact transforms,
# arbitrary-precision policy sums and a common compressed data stream.
# Adapted under Apache-2.0 from nikcron, PR 263675,
# bc341aada6ad9eca96fdda22751cc07cc4565fd0 (including its first ten links).
# Changes by MoistGavin: an invariant geometric split of each category,
# a second family of entry policies, and further comparisons at lower p.
from fractions import Fraction as F
import base64
import lzma
import json
import numpy as np


# Upper certificate. Bit 9*x + 3*y + z is the site (x,y,z).
MASS = 1 << 52
RATE = 1 << 18
ADMIT = 1 << 22
FRONT = 1 << 30
BASE = 3**5


def face_geometry():
    labels = np.arange(9).reshape(3, 3)
    perms = np.reshape([np.rot90(u, k) for k in range(4)
                        for u in (labels, labels.T)], (8, 9))
    masks = np.arange(512)
    orbit = (((masks[:, None, None] >> perms) & 1) @ (1 << np.arange(9))).T
    reps, classes = np.unique(orbit.min(0), return_inverse=True)
    assert len(reps) == 102
    a = np.arange(27).reshape((3, 3, 3))
    faces = np.array([a[2], a[:, 0], a[:, 2], a[:, :, 0], a[:, :, 2]]).reshape(5, 9)
    sides = [int(sum(1 << x[:3])) for x in faces[1:]]
    action = np.array([[0]+[1+sides.index(g[v]) for v in sides] for g in orbit])
    assert np.all(np.sort(action, axis=1) == np.arange(5))
    return orbit, reps, classes, faces, action


def transform(action, base):
    powers = base**np.arange(5)
    digits = (np.arange(base**5)[:, None]//powers) % base
    return np.int32([digits @ powers[a] for a in action])


def plane_neighbours():
    a = np.arange(512, dtype=np.int32)
    return (((a & 0b011011011) << 1) | ((a & 0b110110110) >> 1)
            | (a << 3) | (a >> 3)) & 511


def back_neighbours(x, adj):
    return adj[x & 511] | (adj[x >> 9] << 9) | (x >> 9) | ((x & 511) << 9)


def components(m, adj):
    answer = []
    for i in range(9):
        old = m & (1 << i)
        while True:
            new = old | (m & back_neighbours(old, adj))
            if np.array_equal(old, new):
                break
            old = new
        answer.append(old)
    return np.array(answer)


def partition(r, flags, parts, adj):
    # Components on r, with a connection whenever two sites in r
    # touch the same open component in the back two layers.
    cur = np.full(parts.shape[1], r, dtype=np.int32)
    code = np.zeros(len(cur), np.int64)
    for i in range(5):
        if not np.any(cur):
            break
        a = cur & -cur
        while True:
            b = adj[a]
            for f in flags:
                b |= np.where((a >> f) & 1, parts[f], 0)
            b = (a | b) & cur
            if np.array_equal(a, b):
                break
            a = b
        cur ^= a
        code |= a.astype(np.int64) << (9*i)
    assert not np.any(cur)
    return code


def mask_on_face(region, face):
    return sum(((region >> int(s)) & 1) << j for j, s in enumerate(face))


def region_groups(orbit, reps, classes, faces):
    adj = plane_neighbours()
    m = np.arange(1 << 18, dtype=np.int32)
    parts = components(m, adj)
    for r in map(int, reps[1:]):
        flags = np.flatnonzero((r >> np.arange(9)) & 1)
        # Keep each possible reached region exactly once.
        valid = np.bitwise_or.reduce(parts[flags], axis=0) == m
        t = m[valid]
        bdry = (back_neighbours(t, adj) | r) & ~t
        d = (adj[r] | t) & (511 ^ r)
        op = np.bitwise_count(t) + r.bit_count()
        cl = np.bitwise_count(bdry) + np.bitwise_count(d)
        assert np.all(op + cl <= 27)
        region = (t << 9) | r
        exits = np.column_stack([classes[mask_on_face(region, f)]
                                 for f in faces]).astype(np.uint8)
        code = (partition(r, flags, parts[:, valid], adj) << 9) | d
        order = code.argsort()
        keys = code[order]
        cut = np.r_[0, np.flatnonzero(keys[1:] != keys[:-1])+1, len(keys)]
        stab = int(np.count_nonzero(orbit[:, r] == r))
        for lo, hi in zip(cut[:-1], cut[1:]):
            ix = order[lo:hi]
            key = int(keys[lo])
            cells = np.array([(key >> (9*i)) & 511 for i in range(1, 6)])
            cells = cells[cells != 0]
            outside = 511 ^ (r | (key & 511))
            entry = orbit[:, reps]
            hits = np.all((entry[:, :, None] & cells) != 0, axis=2)
            extra = np.bitwise_count(entry & outside)
            yield hits, extra, stab, exits[ix], op[ix], cl[ix]


def census():
    orbit, reps, classes, faces, action = face_geometry()
    rot = transform(action, 3)[:, :, None]*32 + transform(action, 2)[:, None, :]
    tag, mask, extra, stab, x, count = [], [], [], [], [], []
    for g, (h, e, s, y, a, b) in enumerate(region_groups(orbit, reps, classes, faces)):
        mask.append(h)
        extra.append(e)
        stab.append(s)
        x.append(y)
        count.append(a.astype(np.int32)*28 + b)
        bins = np.minimum(np.bitwise_count(reps[y]), 2)
        tag.append(g*BASE + bins.astype(np.int32) @ (3**np.arange(5, dtype=np.int32)))
    assert len(x) == 632 and sum(map(len, x)) == 11845806
    return (np.concatenate(x), np.concatenate(count), np.concatenate(tag),
            np.array(mask), np.array(extra), np.array(stab), rot)


def split_grid(grid, reference):
    """Refine the 243 classes by one permutation-invariant bit."""
    X, count, tag, mask, extra, stabilizer, rot = grid
    reps = face_geometry()[1]
    sizes = np.minimum(np.bitwise_count(reps), 2)
    centers = np.array([0, 300, 479], dtype=np.int64)
    score = 1000*reference - RATE*centers[sizes]
    assert np.max(np.abs(score)) <= 1000*RATE
    new = np.empty_like(tag)
    for j in range(0, len(tag), 65536):
        sl = slice(j, j+65536)
        high = score[X[sl]].sum(axis=1) > 0
        new[sl] = tag[sl] + BASE*((tag[sl]//BASE) + high)
    perm = np.concatenate((rot, rot + BASE*32), axis=1)
    return X, count, new, mask, extra, stabilizer, perm


def down(x):
    return x.numerator // x.denominator


def up(x):
    return -down(-x)


def totals(p, rates, grid):
    X, count, tag, mask, extra, stabilizer, rot = grid
    BINS = rot.shape[1]
    assert BINS in (243, 486, 2048)
    q = 1-p
    prob = [MASS*p**a*q**b for a in range(28) for b in range(28)]
    mass_hi = np.array([up(x) for x in prob], np.int64)
    mass_lo = np.array([down(x) for x in prob], np.int64)

    def histogram(k, w, start, n):
        # Nonnegative integer addition. A reached 2^53 could never decrease.
        a = np.bincount(k, weights=w, minlength=n)
        assert np.all(a < 1 << 53)
        raw[start:start+n, col] += a.astype(np.int64)

    raw = np.zeros((len(stabilizer)*BINS, 32), np.int64)
    block = 1 << 16
    for t in range(0, len(tag), block):
        sl = slice(t, t+block)
        code = count[sl]
        first = int(tag[t]//BINS)*BINS
        keys = tag[sl]-first
        n = int(keys.max())+1
        col = 0
        histogram(keys, mass_lo[code], first, n)
        val = np.empty((32, len(keys)), dtype=np.int64)
        val[0] = mass_hi[code]
        for j in range(5):
            factor = RATE - rates[X[sl, j]]
            a = val[:1 << j]
            target = val[1 << j:2 << j]
            # ceil(a*factor/RATE) without forming the full product
            target[:] = (a >> 18)*factor
            target += (((a & (RATE-1))*factor + RATE-1) >> 18)
        for col in range(1, 32):
            histogram(keys, val[col], first, n)
    assert np.all((raw >= 0) & (raw < MASS))
    raw = raw.reshape(len(stabilizer), -1)

    # Front multiplier rounded down for admitted mass, up for miss masses.
    w = np.zeros(mask.shape, dtype=np.int64)
    for s in (1, 2, 4, 8):
        rows = stabilizer == s
        assert np.all(np.isin(stabilizer, [1, 2, 4, 8]))
        base = np.array([up(FRONT*q**j/s) for j in range(10)], dtype=np.int64)
        w[rows] = mask[rows]*base[extra[rows]]
    # For exact multiples use the same value. Subtracting a unit on every
    # positive cell for the lower bound is conservative and keeps one big
    # matrix product per digit.
    h = w.transpose(1, 2, 0).reshape(-1, len(stabilizer)).astype(np.float64)
    assert len(stabilizer) < 1024 and w.max() <= FRONT
    # Compute only a strip of bins at a time. Invert the bin/subset
    # permutations so that each strip can be placed in its final location.
    width = BINS * 32
    inverse = np.argsort(rot.reshape(8, width), axis=1)
    for g in range(8):
        assert np.array_equal(rot[g].ravel()[inverse[g]], np.arange(width))
    result = np.zeros((102, width), dtype=np.int64)
    nonzero = (h > 0).astype(np.float64)
    for start in range(0, width, 4096):
        stop = min(start + 4096, width)
        z = raw[:, start:stop]
        carry = np.zeros((8*102, stop-start), np.int64)
        for digit in (0, 13, 26, 39):
            part = ((z >> digit) & 8191).astype(np.float64)
            a = (h @ part).astype(np.int64)
            if digit == 0:
                a += FRONT-1
                a[:, ::32] -= FRONT-1
            if digit in (0, 13):
                carry = (carry+a) >> 13
            if digit == 26:
                carry = (carry+a) >> 4
            if digit == 39:
                carry += a << 9
        lower = carry[:, ::32]
        u = z[:, ::32]
        hi = (nonzero @ (u >> 26).astype(np.float64)).astype(np.int64)
        lo = (nonzero @ (u & ((1 << 26)-1)).astype(np.float64)).astype(np.int64)
        lower -= ((hi << 26)+lo+FRONT-1) >> 30
        assert np.all((carry >= 0) & (carry <= MASS*2))
        for g in range(8):
            result[:, inverse[g, start:stop]] += carry[g*102:(g+1)*102]
    return result.reshape(102, BINS, 32)



def verify_link(p, q, rates, policy, grid):
    assert rates[0] == 0 and np.all((rates[1:] > 0) & (rates[1:] <= RATE))
    assert np.all((0 <= policy) & (policy <= ADMIT)) and not policy[:, 0].any()
    moments = totals(p, rates, grid)
    cuts = [(1-q)**s.bit_count() for s in range(32)]
    smallest, slack = F(1), F(1)
    for i in range(1, 102):
        assert np.max(moments[i]) <= MASS*2
        a = policy[i]
        m = moments[i]
        full = m[a == ADMIT].sum(axis=0, dtype=object).tolist()
        partial = np.flatnonzero((a > 0) & (a < ADMIT)).tolist()
        bounds = [total*ADMIT + sum(int(a[j])*int(m[j, h]) for j in partial)
                  for h, total in enumerate(full)]
        assert bounds[0]*RATE >= int(rates[i])*MASS*ADMIT
        smallest = min(smallest, F(bounds[0], ADMIT*MASS)-F(int(rates[i]), RATE))
        for s in range(1, 32):
            assert bounds[s] <= bounds[0]*cuts[s]
            slack = min(slack, (bounds[0]*cuts[s]-bounds[s])/(ADMIT*MASS))
    return smallest, slack


def lower_bound():
    # Georgakopoulos and Panagiotis, arXiv:2107.06272, eq. (16).
    a, b = 12613, 50000
    assert b**b * 2000**a > (b-a)**(b-a) * a**a * 18767**a
    return F(a, b)


def four_classes(grid, reference):
    X, count, tag, mask, extra, stabilizer, _ = grid
    _, reps, _, _, action = face_geometry()
    size = np.minimum(np.bitwise_count(reps), 3)
    score = 1000*reference - RATE*np.array([0, 300, 430, 525], np.int64)[size]
    assert np.abs(score).max() <= 1000*RATE
    new = np.empty_like(tag)
    powers = 4**np.arange(5, dtype=np.int32)
    for j in range(0, len(tag), 65536):
        sl = slice(j, j+65536)
        exits = X[sl]
        bit = score[exits].sum(axis=1) > 0
        new[sl] = (tag[sl]//BASE)*2048 + size[exits] @ powers + 1024*bit
    rot = transform(action, 4)[:, :, None]*32 + transform(action, 2)[:, None, :]
    return X, count, new, mask, extra, stabilizer, np.concatenate((rot, rot+32768), axis=1)


PARAMETERS = [('463/1000', 243), ('221/500', 243), ('431/1000', 243), ('213/500', 243), ('847/2000', 243), ('169/400', 243), ('8441/20000', 243), ('4219/10000', 243), ('21091/50000', 243), ('2109/5000', 243), ('5271/12500', 486), ('84323/200000', 486), ('42159/100000', 486), ('210791/500000', 486), ('21079/50000', 486), ('8431/20000', 2048), ('16861/40000', 2048), ('84303/200000', 2048), ('421511/1000000', 2048)]
PACKED = (
    b'{Wp48S^xk9=GL@E0stWa761SMbT8$j|NkMt5nTWPXoz6A2>Nh>@!E;-o`_%&MM}7|eTxHLi|e635|StH1S*NqrqkLXfo*mv@b;h9WA{=j4}YMAWl'
    b'OV#0LT%<Saon49P!?DlPr<LGv1+Od}M*y07RY9rUloqmb2`8zWI}#&RJP>N8umz1)YT<J)--%0kY(R5Kqr(Fe`8oW0n!p!xc4x{C>f^U{PYG|H4F'
    b'&rg4<jKjm^L(ucah{Q7|G1&gA~Q_A`-ga%d&hTBsKh><huAUm9Xa?we+A%k^63qOJENZgP84)}sen@Vrv(^@*?7br>S^(b{Y9+bKAVp5A~%Q=Y&I'
    b'^~TevOLTJ7IMI<{;$o@y5R66jX!HH1pcLqmgLB#q&y|fLcWMkR9}N<-g@GDR-#fc9S+NVbMz`$YrMZ0CVOaW)-^;(4s7&@{9FkTsK*704^1_A&K$'
    b'!=A8K)&Q_OPmfMxknn|@@A$Yp=9@y_!r!O1<6uc(aO0Ov}`zQ+IZ4XuOvEuM-mD)ccjMQ-@Y)l1*E(ENFzzX#7$7c#fW8}MyoE-PA2oV#L5`5`8<'
    b'm=Dz}Fj?pn5_}fJznE9&mgN4-7o5X?SrP-HDXwW>A$V%WOL2j+|J3N%OJj?FSA1Gq!K<ddJJ`a_E*^@De>^o%D>o2PH`zgQ%kkEMg4vrGmSp2B^Z'
    b'X8t_BC{_%u6hBCQTuLFmM!@*I>KY9{2Iyu9SNX7oP<rPv6M7-vv>2^n;G=k;|t7&?GA`|4yNz$ebxsC5OX3U47x#uf8<8LS<sEtN9oAyaI=RN((Y'
    b'5N;3l<WQdP@Q`4fe1N`;(=NT8h1>kG+j8l!{z@yDsVUU#{HoU<(^yCLJ%vibtD{uyo3+aqJl9rq1Zi+ur&T+al(U8-+>}#^b<b-aXvEcJmr|=U+<'
    b'9N9vnw^p@qJ?b3=j)sy=@{(5Xx3D|d7gSL;^~hDax`6a7LB@Hr%rcyf#tISztd>CrkyCImF6x@dgUR|voi?hV3g@wPP`Sjq$tE(q>=NMI@6O$n-b'
    b'%v`FEkZ3nQT&QWVjN|JG&*?6~snKl~W;+%C_m+ELO}1~NS);|6ZFM)H+yh0+E3NEQhx2k4M3CSlNtnOG!lzta_YOOUs<mf7-wGA5LDFB9ZHMVX?_'
    b'^x&A6jXGo`hG1puGgR}eP$eHKWFeBe4&e|Tx*j3L0b)*#oR>u<COQ1$Y_yg&L=Shsl*2Y1Ov3StfGUnv0a8x!KHptmX(e|^|Gp+?DI~_`bxV(QbP'
    b'uhexGcmIa<!@Q2)`u^RRt>=f@iK90i}rIES}$hb62tldYOfppA}Mr@Alym(DP1ca|5i6gj*1>FOYxz`vW{dpI4%<--)l~n}_Kklo7hMU+L5bf6K#'
    b'kpscyWoMp06#NFPdQJdZTHfxk&O%EyMNZ)bYd+r0QP4&9g0Gevy{`nmnFmz`JJ$!s5J{s}e(DP20FyqouL9*3Cs9$A@hVIr9J!E_LH%VX^dPp^S3'
    b'PP$qa=nJ_Rk}Ti0?sb7hUoQA;_GFX%V(95hLsx8BOij7LO}>4==%}GISZQ1bWV8W<_w%<W<fTqNf+w|&a{)tXjl{iZH3)V%!5+7DFgS;?sO#NU1@'
    b'E_(KA6maC(geI=YY<3eu&GZOiCrSE5$gWCFi2>tqjLY4Mj-JJTHA1b-{3q&`4_KDTjeobX&z((L&9PQfr=&}O@G+=A*rJ%fM?$@$+h0*|*{&BgV('
    b'!6+vO6T3&OZHOcoiZb27&xv(%iZ}7ahv(!Fu2lmyLDSZ<3p$vnJUY`YE@^A91{=s0g~{3P(fu-wc{r(}M-bh77<rD{+QzxW&-WK!iffKQy6eK_TU'
    b'|g%?qLi5F)a2#)6uT^V~F@fHFN&Qh3d3$fFRmp_KoC!?vm607xmCKr{Mjkra??*=BLdT2x}c^cOrOm=&^Hkq7&%k$g(wZp8TER^p+~{$pyY_Z)Vw'
    b'wYyRn%Fm^TWi#be$2`fS>t=GKZK?~$%w40G<AFH#8Y=}Ii1T{v4usFM4j4e`$W#gDIL{WVtZ3x8G(*&;+c7Syb2485TI3Fz}uQKukkS@ViU(fGU;'
    b')IKucZQRHVp^&VKRY0nt+%tQZawPnHZ=Sr(;bbORzL5;uhY&mt_$b4x76JdCPCXHBOvX!-83$l<$|VVx|k_zD~8MR_Qwp7hi2{=gu+=5$a2yBXmD'
    b'LINPKiC0@_owVi?D`q)kMzZy|VB7-c433VBlobz7k?V&S&j&)Cs`f7<ROK|t5T3IDmnHw<9!>TO4|BcB*s9-!YpS32HUV{Q9=*{B|ynCjV6s(A8K'
    b'OF#@cHg;#<<0H5X2g~+Tjh*cN`}-teR?NHMJsX#5Jlg0fCO13PQh*HiC_)f8b19_mQ<!|CoO2i$Ssj7M!-?shX;u;4jBsg}%6Wbl;(Yr*>usF-Uf'
    b'riw%k)y*G1CGYYs+*{g>iKXE!J#j9k)-L?2P*dJdELwlOq+o*RaV>=tt(i704T_6uGz#$PXY0jJ<FAJW9FHgi^FM7I$?FnzFz;O4b}>TOxR(9ON2'
    b'O11z?+NeP!as!|l%`%+J4PP%@z;rMK;&V*VJ-2;X2MyQeFwAW#Cjp$lSV5U?2lJV~rUI98vAPn;3OD^xIHDVD6ELGf8&vkRdOfxKxOj<3JgZ(sS5'
    b'&;jwgcCqmF7OZ|4ZZ3{5x(8gc>uLN%%6_;YU;}6Iat>=jOV>Jb+V2Twv)PO5DW_Od)mO<YVqCuXXs8!{ld%8i;9m4<|is1ls<qIJ(|l-w1!u^8UE'
    b'D{ec(qL)zwhBojm_I%Mrn?`9T|v*SLfG8~TLY;H}X(H~c}0*D9*f#$UmUmVa?1U?P4Vii+G9BFoLl4M+LlfXJM&QcJ;9$~6FSChZ<}*<&n=G`xqg'
    b')d@K+Ou*&(Y^LKPCv?9|Kz$>=*LRA4BSl?wehHzrzeXhdYJ5dB!lRd*hDVmrX+$f+`w~N8D3_cy#iPdQwEbOlk^Y)jCBIjdT6kL&70g4{A*+ixCQ'
    b'v~kv}6<MEfZbgipyb3MNVmhwVatv?ScS;F*Dq<J(<WjwYb*(%T~sGZJQb{<=ojahJ#9X#Dn)6<mkinWhNEK+YN>z0~|g_^M1HMSsfgsSTgP@w-d!'
    b'AW2Q~%a55Ps7qVDcsxKEDgZXs;qLYyrvss!%)&VqxC91ryF&)j0Qnr~+jFJrWA-wQ?g`M>lc0=v3=x|{K{S?Q=D3=Alr=|XqGbCc680ut8(>ip9a'
    b'bqvX4JCc>lyB1`6f4KeVO)S78^H*VFzzv`C~uTkr>F+6`~bNIt?@BA3>>OeI<iF<|H-&Alcx^4b*)IcYcs77*gu0ne&WD55Ergmvd~c(;cRB<uX>'
    b'|ryk^mNTmtbe*iLq~7>S^FBV+Ekwo*<jsx}D^SKN(x9S}!P$;a%}*31Z}=!q|ntvIWK(<fqe2!)%!R_KJXG@luOzp6eq=tTux0L(t2zUqsQlbPld'
    b'np!pQ%#3UA<7Ci^k;{F}=aVz&ggmN6E)?p`9g;Mh=#+s%HJqbX7aH>}8+Md(zN}H^#^1<zz(Kh!9qHHGat@U7<rZd0u}P)=fDp-3Ynv+k6%J}<w~'
    b'912Y!$DoVP8jgBAkwSm?=TFo(JkB^T_3Mmj+$eqW7Na14*$Yc;XnS?hETI^pslQ&0o5ne)+ox%OE~V>TL?BSPE{zB7JP_lwsZJfW-N!m}u{M?r86'
    b'O<$&QH%^HaXRX)D!SZjt(4T;A9e@hv_Apf7W-oQL+;ta9(Q&yd|o@fQI=!S~}%`j~6bI4d2oUp;d?drsa{YCTV_H&%}-JTYrt@)188N@3Z-u!TSe'
    b'$Wqj!gf~^kSoH$`XZ0NlLfY61(Mv$f|T2KL+??WW8jPYcoDlq%2DrY^02z9!aG^jHce1;zJQ}I8a(Zk0GL={--%+>cHVr&R{tt<*(gHASnTA}6An'
    b'ze6&=5LW*k2D1+_e5J4up4u{8{Oj~4S+00O)0iQPhAl8}6SV>O}-F`swl4R?}8aT*@(!`odszSFHEF|9XG<*aoRAt`N9!P5RfjN;O$5LuS2E0&_&'
    b'+94-(v>h)LbQuE>^8A|BuMd_SIDHBEy}2Tw{jev{;AntN=Zv9~K`{K)x9vxLu50}DO$UL+fi|5m&@L%X${FCE06$8vA4-i8&8uCXQ0v!h>KPc1Tm'
    b'S@#ZI2~aTPClmX9Ow_-GQbVc29d0qXN+$eUX=4&FgM7EE^bRdQO@0P7nsU^aqS5#c`g(1x2p{1G+1^?U4h}1xyk3^@|1LHqMg}7+<fP0>UEOYC{6'
    b'yorP|%tfwemGy2tnj^RLOfZLe;f-1qvoeJRO<3j$pX$(i^Rz%t#^~?T_f>qJRtfNhHbV#0FdXPl$g!(|-{|PlXaB{c@HrM5MO{KHzI1r3K#v0d!E'
    b'=91Z<Bv1tV1Rwru69?hJR{ba_h}hKCL;|1NW_R#E|k`poh=TWSE4iR8j_WazQxYti{in8(^&f~ICsADdB{xdPgD>d4=DDuOc)5UQ(EV%mL{^sM=!'
    b'XjIu24QVbIP+Q0UPH*KJ+VgGmz>ojel`x`zfwV04%%MlXhTRDGIOb!vL=aDnTovyfb(&I&6~&Ame`bw8Ym<mhZGPWC(XVBEN3`h8qFfz{6}pqFcA'
    b'57AYMOLCQpD~+}pPwv8nTwW#+ST-ndu@=vct;Pz3swUI{R=s7$)>TUbFIjk~pw$N^?DwiY=oAaDrjjIWWVHVELPjaZEt!|Lq$xu}8Wy2D;-lN69F'
    b'@z7m%p!P;KJ`-1=^)x-cH>quD(1&H@oL+fhl@BPy6#Uk8%6hX*EC9q2t!U2a#BtYe4i`sfO<ONW;V_%~y`9UMm!P!|9LhuPEeh;`d|{4qV;IpFrM'
    b'znYn-fQ$e4Out3!kdny&Hct~v4Y-R@{isO=*YUV)h>yS#;(eTn~m(gnX3U?9-h*sbWXfiFy69OvZ+FWv0LRmNvBVX5<o9D{qs2OLRv|gNKAZZlhp'
    b'6;|oq)Vfhq@H&Yc0x&bUijAKuXhv<V&4$+`>XNrdrUZ<z}D%DpZ(SO_T<k~CLOH@ZZY0L?{aJ6dnqCnobm^z<kgE9T7p8pH&YL^=Io`Hoi$uxo@c'
    b'c=+tqji?Tfcm?3TxAAg%`F(-;)v=*^0O1j;k7#khb=fQS=0+p4r}Vt7KmGWyS)!Nx>AM?aa#sXB`dA~eb?wFPgUZlE49n*8{`x~JOrIChQ^UKoE;'
    b'`N#KVyDfYn5Mx^K6?qzc0DdG^oh#`WIA92q{9Nz$77(wP_}&YTL=CrPWgS#Y^+{cNG=_0o<jCe|zH+P=QhDv;Mi|Cc>9ll9nsHX*+Kz(-*Sz$i9Q'
    b'(ch=~8SWYfafWU{gFDm%Og#39=Oh6!HKHy`6_55FQzMgV0`yH5=Rm{-l`?6NzuiZ3(ot>W{>tY3_O8WcbzOH%eT_=Rpa~zjm`aP`u13y<8E9aX6h'
    b'o%$@xp%%;Br+lK@f&vo5hb<mia-Y^oOoj*##0-<vcM49bloqI#Hdmi|5Veo3)pG$ztf{ge63C)jzoYW5S*FLY|FKzWYjnV?TbZ~Q!48<abV;e}eJ'
    b'~(pUtbI4vgAq>Kt2ddLa`c^E*;9YI@=jCB>xpZqW_&|lhO0>rbPqh6fkq8bLq=40db{lSl6McNoeeLqtzMOaTTmZnwI32q+~Cj2$CFv`)q4a>>Y_'
    b'8;V*G)vQA=@eTrrf5t6`;v-r04}OdPkAIUMR?FMo_)S)?{){0bZ1KOkUJTF(?+<VL}nN{EPY<4w#@9kmLtH*`s&6JX{vYDPxTHjDVfrf_0NW;~+V'
    b'prq~Jw>OWTGy+a^eawDfHawe1ji%a1N~YQXRj!`RB5<>0Lv{!e6N>v<FYJ<9;t1~#|01Qn09lL_iGYndI6f~nC?5d4KK2yE*o0l@I#AJa0at;w7_'
    b'|(ITF9`P%yl(=WB<L8^(Q48CO;DVw)r))mp`f5z0$nXx1*p#Vnn^OWb<fWj|n&@^u4cMhr<;PX+-;Pwb(Iwwuc(#aSRu}@L9S)x-EQP4S~qX^QIX'
    b'@cl=ZjDNaBZCu|oCFUDz*w+$too$tnQa8va0{V#VGIb2vy^c4`k;n$6XB|7ve_T7$5<h$-DfG8CARFACw>v3PC#Cir!QhKdM-lC1ui}PkMbe3j#='
    b'6{e42n3+oIdGPm11Xo;p38MXU>-=WIFE&pATL1m=w{Nmn-`Vmy>-PIE<10H&+wFpA)S5t(<e~ZclyhDIS_=G1=TQ2l(Z<Q2KZ=ZhmY-BEWt4sF4@'
    b'j!8O@ADm`8aoG{*MnMtrfmho(3in+P1wAi&VB>S+5-t8<Szd&@#Ru3&EB1jYVq&HOMaYNr*IIm`rB)$iwcD#Id@hX=SC()-)t7^!P2vYrEtnP=<g'
    b'%W{$|{g!4+4!zmlF_x%o-UeRs7NM4&wIMk;rVc{l(Z1&^2__HQLoiD}@^UVf5Zixo>ekF1c|msCq_<G!8T3YJ625FJhgtIT#7{9^6^1xi_t(V^Dz'
    b'OA6GZpkhpRz$%<NxKHUG6H2`7pN4><?ns44z4DI=j4TYxSpGrax@r&7BHid@qMMf8V~Td&gJV+TS<}mTQLD-p+<ZP3yMT@fKOYYOE9n!wrvd=R#2'
    b'UE<$eXJNM|r&!;bP^9wiI?%Q2rgm<ya8?-X$w4u@+2~omidfuqA(0NlD5RWzX_7nY$@SgV3cLH@4=lK=gau_WcRqPl=3-My-%3<Es79JxNfrqJP`'
    b'H;xyd5_dZ5wL$6<h?Q^2W-(;bF*q$H#{a|944(I+_pI!3Kx4|1xF}LP}6OS@l}Z-a<{)=hS_e2HHNwl%?b@~uafz9G>TAJ&a7di25nvh7Pc$1V_g'
    b'hl@vHmPeGh;q_ttvbLFIAkT|R3cLqVDR3M*kHVL&^KmNZ*f$ZFDMFrlfU@T3x5xPEYFdI1b5{Ks1QhNkW|*I^xr(209>D)6oZ0elOJV-#95zfj1c'
    b'84U2*=i!9wuywN(jiE$43VmFR4Pg2vtV?z9fv%-UUB&j16_hwl2>Rl=5#Nao_GZ>}q0iZXrA!Pb8r5;^ZSTXWzMEsoB_drz+ff3B*w3*=7tdXRm@'
    b'DxcEQ5wRR99|I>#TlNC3|SJ2c}dZ*PWZyCV2;%wkYs#&{_siTku4)$DY}^JEt|3E6NI(qmgI#ly~uBHkD-%r=zkxN?R<|<L6Q{O{X~@5{AsLy;^f'
    b'PNJ#e6l|@`jMjFXuauHpNzhF|Y!77R|qu>#}X#lY`fS2i|COU1&b2@TENH7pdZ;HXK9x}cgqF&FI7ty4J{CVLAW^zd7s1;+l&DZ7gH21p_lVJ1fe'
    b'=Z{<l9ROF^vP9$Uarr!GPt<A&8eR16|l2a&LATei-X_{b|_8zpIF9{ZnThK=I8AHZnP?MZZRsyxgI#KA(;jL!O*U+!Ug0+Njmnr`eY-zN>Z=!-eG'
    b'l_N3e!|^#YrUm3!Q<D&N3R#H|4A^6;P5boBi-_!8|knh);}stv?3q#Vqden>Tujzm!DTP^eSHrm9sKm6s=xN_7im%T}vbw_c?K|rTj!G&bQGazz5'
    b'sa|WC;qwHOFw@w;bRu(fX10gBVwL8wNV54h+|t}1MM9eQHaoYxn;g(@#YO84Db6v*%h{<wX*@hS#*2yQ=J`qy$c=hOkzng_&#2V+j7w|G@4Xclm)'
    b'^hCavWXE%KJC4mOBB28`JA}C71T45-|Wz6DfJq3Xt08oF@YFX>~b-CD^pfII<nL_)Ng`8g`ubTD3mMyFpl|pdRdO-5XpFrFFXF=)(%?QK8Zeuhpl'
    b'_cG_?#D##5ejr6*dT93B?kM0)hvA}9wUlHe<(y>MEa6Z@<=v6KTW#vFg>}I+wd?7cq(FOBuG?fJUS7lQxD%u%egL)`}tx+de)C&NxE<PHVb$8F1g'
    b'K|JLp}UGu>wt9V?$~0ZY5qF@u{s?+zfs9CzLP=fH$FLWKjlUjd*03FCtV{L)kOJ26DtY2?})RgkAko@ut;VuR@2DEyp?4hzPk~xA3?L69s2Ovm3I'
    b')i1pNvEYZT78F*mJGS-eEAXc6g{GP~55$(0zkLo4SAQ<gL|;Y|!5iL#G7mgv@bMSnDkIoLBnOo8lf{6?aCJxrD!Ew#K>_+;%og?L{92PkA76nZq`'
    b'Xf1b(>F)#q77kUmcA;D?*lw`N0ctXh-AEy(X)WDTo3c)StM_%2z#_~|Nt=XNSq?ZtIhG!3keD5yx|V8&_!M#Gd+efT^MRtmOE39x3?XYvS{pPRjT'
    b'{z?0?Lt;&hNS6#h3BnY_Vl<r@h>aK!!RNf*lx{LS+0IIAy@K`TY>bWr`|bYV)yY^sPh7JBKNL0Jlkc(c@Y{Wwx2IfM5k#Sv`1IQ%j)=6IrsVdoD>'
    b'r6=c5R8uGSh7{u6o-6nGo&6A;}K`2KV?C`Qw1@=K<+eI)uG#=L^*qlem2Aqzy2b`RVDSLU_A=dG(ZZo4_<kmKV-k68d9OmhApN`82{yZ=!Eif+x^'
    b'M?!Jk|C!jJA4<z8qll20MG<STbixGRWPR%mAcVX5tX#~w%0(Fjx^Fr%UBu1I;OHj97{|=ZFWe_Ocu3ZoW_5)$p5`EvRT{3MwG>fWFJwJV&hW?9ex'
    b'Ma7@23P)%c>W`H+BUcE2@cO3%KB<2<Y8R%!&$nLh3~@LKlnZj>6cLv#XHrj^`1H7e0{T)2_^RSf@Er-3%iTvAqB@`lp}gCMje2Z@%*RalI%1oUPa'
    b'<CQ3Lj01;Zzijca$ET0%!C!uhBaO#3zbeln%2WLl8s5i5FH1$gj)`h45)Zr#hD3^{&!B=PO@4NtP40*O{L+LI36f&b(hd~E%Gw48YWSnff_yF7NO'
    b'rg6>d>8TRsfPG4S*u{0R_eBU05R?qT0TXF+=sV5ek+`yG`l+;-aGyM0-Qnho<DtJcd%5!XkuY4RiAQOi`Q**J={RU`<n;H5wa;ruW#Z=8lb9oN<h'
    b'in+U8)Zi`%4+>~&KGd;n|kJkrghbagy0}rXo9D_W`2^RL=3`bDnF6qel`~L1{AzUkk11Um)r}=ank{WJ0f_WG^>hN!&UU{&R>B<NKQcJ;2W&l(Et'
    b'7&{gL%ffK;PD$ANm}2Y6$1qb@14372o)Q~r~dkcm)8_9*RP30qDRQT_+K`2Wp`qnVa$JpzL#r^>1kr!qp@|A^h^79p<)aUH>zTFQ$mmlirX~aItX'
    b'O9jf+x!@_%l8;FHj;En>5DNA&AfQxZID8p(hv;Rw%c(=Vt1NbbG07a+@o64)6ldR(v^&5?{LyRcWxKYc~!-=(g4g|hQ(*<L#c1QQhG_oOs0p<`!#'
    b'`z+~Ns>!aAw7TcZxb1hAI*IW(JrNvJ-)w$$j(qoJn3?awfjKIOPpD0^{27%bgK%REwc;Ld-0)X|QL%c9(=e-)AH8yu)2>6XN=oY*J(Mizi&1BZan'
    b'g8vG1O&?M0mq2ZD;Q?y+c{_pw<3RE_kRN70a}^Pfn`1t%uV0QqDhz1-b`=i*Eqx?l;y3-+jzsuTTe0gVFa<H2)mab<O!ysQb)Lek6kK(ui*f^t6z'
    b'1v8T|sfUXkOz<K)}&J=lDF`x~Q^PvVc{Qu9Im0otzQ5=8ROQ~|4>3o-MGE@WxhhZ3DT{6JRwQgBn*N)G`Pp+B}&`8eVGOR(wK+WC&j*o@pV#Mh$Y'
    b'Y}<zdc~8hKp@wn7ekMd{p+9880T(2>oc)cnR<CKh58Cap)Pi1D`7__C5Xkuzod{8C%E)2?L@G5%`MIFL#wrYHiibi1n32vIkpC$ExS5grvua%IDA'
    b'r=(CQoj6e2;?>*g*R+-h9E6)*fW3GjjiqW$H!hcC0p;ZbGRY2{ub^iBs+v=UqskXGjAE^9c3$tXm0uAR{A$)sX+96dj!oA^tpZhSl3>1Giup`5ZX'
    b'(4!OGYvcr5RgqH?w?+lgMsrZd1Xo@DPKkD~BOH81tIaBD{=RYYU#5<+ZJV5TSWry%lJ*IpD32u|Pf?SJOKvPEg0DrJql@qy$OMv(0K-WOSiq21HY'
    b'5%X$#<T}gTh!|r2cHJzus3JqS^zEY$_+)jZpbT;<*3bOX05XRoB-s4nZZ}3HkWYPee-_i`*9IKwqffQ=uHcv=c^)R0R5rV7IrI)Tx3lcGP7p-^5a'
    b'8q%f4EFE=H-3Z_KJUT3qjskB_{MDwAGi#GHgPx)l~+o}C8rDyF3(6uG2;0H|NA|E&VdmIx8ikZmS!ehm(iZaW`0k{}lnrrf3(k8Lh|4qXM^`G-e%'
    b'1K3Jf-e0ZIm?*Wu^i3<FH0|IIEhn6tgtVE^NLWf&>pyPhV?=kV|v<g)9aVZ79-qW!2D)@EBE;eP;=ko-mO{1Uc(E|j~2Pghup5qjgzp)6&*WMRh)'
    b'z_!I=q{&Lqs&Fz-t<jWg>GDje6M310)LJ^pq47HO?oxi(E|19S13=sx8d>N^uQo=X+8a<Ce(yFz>mdXb-1f(|84&jP10JHN7OZJcpVr#<M&W&37$'
    b'&lX63LR^KZ9QzW1*kGAWIr<1{gk7~x*UR#7lsRWD;CMC`2*79i&wTh@4n#+CO%*3sY(+D{<sz-sdsH4io9n-@u(u5dl?9fnN%$LB7<+>s!5i1ZNW'
    b'%mMrU*iY1r;KK3d+E_>cgEaz>W&y_H&gICK<g5Iw$xn#0G~~*(|+)Il<@;fvSn6*;vHZ|E(Jpmg`O(reZ}px(7C8BAqi8P}W&jb3hgp$N@E_OY>N'
    b'W|NMTJ?J3*%Pa91AtB}x_<vw~<Y^D$h*tC}p?$*~kc9?W5MrZqvirxi-zs(plcnuhfIl?IX0r50H#B1TF<JbP+0w0x{+RhpwTMPXDy6;i)#3^8Jc'
    b'I^Zc%tBeV@w&T9(=eFCH8lm@@v3M8B6c7umu7UhJY^FGv&W+Rf(&5jZJ%!}ql@HoMMx~ml#A3RkW@*Zn1AaZ3i}lz24iYIV+^Gxo^h4^Bpf!c*+I'
    b'P=lE|ME;3Kusq}a&_gblOU$0u-q(VR{Rw(hxU-ON0KGZnK1r0@VR<i&7TOO5Y|iJ4d^{N!}9!1$oPS`D#@Y~ZB_-=5L~xDwn>X37me{#$_SZbv><'
    b'931Yf;o?)DB*adTbx)71ynDBLbA3F4y()ksPhK)7A?lEEEj~JfGUY*pFO=@Yckbv;)M$T}u<vfctyqAF&DRS4phelt=zcg2k9;x%JM+q)X#}l!Xp'
    b'd{354EzKq8sSZq0F}mZuwbon*g~yCAb%~Bp<3AP3)IoQ^PW>l-mBL5oJOsHhY&{^+JA(bD5*4QCA~W55pPsv=&=w+H!)Vw4P0JeXB`8L&*G?=v}<'
    b'JQgZw&Z^13a1<Z$@trADq5`M;09dBf+#*ol}36HiehS7PeF+Aq2Z|T+2Rb;yM13pk*QvV|`u$Ai4(XZ?DT<LvpK=7wWmX4P44C4#E5b>cRk|;_53'
    b'(XEga-wO}r&fxyS}ISmC<9^lsukP4BgBjo^fo2aqm&F>B<`^jvQq0@^0N`j%T6v$oCQ@|Ax+$@8~n1!zOHq?yd!($49-Hi=MF#S<JVPV=m_<v-HW'
    b'?MUypaCnb_`57Uu8SjU&r&vg;6h8bJZ#Bhv(dI^z;Aj=Sn;=XdqO&|BQ@6dk;_a?;f<z<*>b#g6~iDnh>3VC(7frR<hN;2vve9*5?L$~NCJ>1k(y'
    b'yEry^L*dz|`Q|1s!cYDQdhOHx5Om5X6n`?@3(O2KcQ|~6o3^H5Ot7>O9IOM6@q<>?E<A06GsfE4*+FYDPz|w&OGgP{bTe>&;jn0xD`QYSE|)j4!Y'
    b'<~_$~_i+>ZOB&v#N7?Yv39;nx>4-^jhdFmQWP*V-MkW-~Txo!^D}84bE!dkySH?c`PU`h<-T}(hDg()QGqZgB;|rNSn|Y%u|dE5o9UEIfT{BLvW7'
    b'Ae8q1@)HIS<rS^&iI<_9H+RJ)@Q^5?GEjD5wRIRQ-?F+c;yVheU=d?Q=ItxZ!hH%yrWh$}55n^Sy5t2lZvCwX+un4|}$^)y>29)K>PFuOGMR_Rca'
    b'48r=?_dTx9CxKRR-a`5ZoT|>1rkEV)y&RSrDL*e3_=dFi*2flJ6xR(w;lJ1kPQUH`y(44b-X?%|I$r%)z{8mw{_9%4h;m*8PuJ#21Tc&U=oyG3Fm'
    b'k*9`XF8?M4l&G)oZsa0<dXYhtO4l)o(h0I)4^0{3-!Aou9i%;t-u1mboU9SUsy-kQYnbna8W8!<k-687RgGG~Dc`>M9!@39HvT}<6HiZHq%g5S9D'
    b'M3Z1-Y^|{dkzxhpnuT^1JmkY7F+9U!V1Jaw%{xN*3?Hg_dX2y$Bopro1!!9bu)S?yiY%YG6##^@b#3A1P$LIr9#B}nK@x$|SNVNEDk`0Z+fJBb!@'
    b'f$M&Ml4&=NR>`aF$mb({T2fF-g4OIONU34hFzp>XQ2Kqv>rnA%}lyeRW`NI3B=m{7oU;5*wZsH|I09gnONBe=Kb7ldT+v)*Zw>wHXFpsq7=-d0*F'
    b'TH2oxD6vjt2MhO6;8pqgHKc1<5GwHVbhK~VuOo1Y9vGt#OpV(PU<ju>j@GXp`)z4+Or9|w6`z4djAsQsPU{}qo1AsH+8CrR6?SERcO}@nyy7a*}>'
    b'!}yR-L!gtPj2S+w2eLHsIHcqWpF*bM#s9V%R*Fss|HxLR)f1$aQ>v&mg@j%dExpFJfL|+NDHN2bMwRK*|BEn*Z`(MA#0i>S`EjG+<Xo=_~<q7Y^S'
    b'^Cb6@zV-C{-!I;2RnGNJ7+N+{1n{4#>Sqo~r6BZxHLay{SI%{#{4!%C=AJ~<J*i2Ig?<*DY19l}{(4r(_n>ei@tFn?mn<LJ<(jT4lG2#1@uVh3LZ'
    b'qR)QU*PQBct;_ob5j<Su5GJ-Jab@fIo}&<vi9ab>usQL|G3a2ap?d*=n;u6J9cM?OxFKCg(#>&wcwO?<A?(MRYZ3M?p_}TO)EU^6Ic+}EQ)o<wnx'
    b'nQ?wuns%X>&V_{1hI`5Zz2F!}Yw_*S_&YBf+|70erLgoUtY1N<-l~QCsFK<Lsn1B{Zutt!5b8u<jkgf=Z4KAeKR`uk-<j`>Ob)xQVx7^k}q08PC_'
    b'73BBlf;Jr&mh`nXV2)H2GvjI=IwO^?Ye#+H^*<6$$m@)C~Uge}jRXk)61;cc)m}_V$uTlKnodr|81+DtTWbL;1CQric3?!2fi7G$ysx6;3h=--2y'
    b'X&JB`hZHdx|T%;TbpK9LCs2sSgYK}xj7}xPrU&s2O~VPK~WZ_Uvz}c4HaMp&1ma~tNC5iYyy}aCwetrzzES8>l*;cmr0+f4*r4|=`Idea#>AYn<2'
    b'ms`t#T|h$}h<5{p;6%ztCG6go&vsEZAfdjQz`6UlrW_ll1Hd6k-Pa0DC;m4nSzw5<#7w+LOzIgDpVaT`lEC|JcQr(=omMvAS2NeWIgU4RQb|2MhH'
    b'63>BAuvRJDENi_Q71{q_wFw2t66#1g75l-k77m$QVR6ck1f5o0{Kd+~IOQghoM0oT%XbN0Ea1P%BimyD)tl_U)e^<~8ZSXMD|zzuD%Ia~X&ca061'
    b'J<*BQvQ`?I@4`!7-ZP3Gd7Ou7<Kgoi`kO?|X!qm&6nnI(UnW(w&wihLNxp6ifP2K?bCgF(e8%b^hs^ymzTk#LZL+&OpCl$zch7d?PJh%d_Yo!lH+'
    b';SvNOlnFVrIeL_TlOs&g~+|jPJZL8u$Z$+0UQi0Yu_?h@U2~gx`@E$pUjtyY6+)}2)+06W&hR|(cb3w4O(BQ?t0QB99J$CcWTrqP2sA|z{yK2qa>'
    b'p2jC=kKRv$4g$o@IM*5ut6+E3i7ypFpgS#=$u#sb;};n^{Z}yRv|UJC(DDIV5U9z%_<cQEb8g-2w>MZ%y?<x0|N;8vZyIMM&%|VOcCRji9<{@E;Q'
    b'5^l09)e2Bw_Db&mFiSiYW~Fi{DS^v%yv(vSH3&JCm|<!%R_4R7$@4G6fHZwMzmC}8AGb4C%vp|%nmcl09GWKj|(i#@=!;8BZG3GT&WRZ$Z3so982'
    b'zv2kXa~D+nFZ#>Wz<QQt|7L1v%|TJ6xGgZkrV75>sd!vUnOTj|s9bWZaT&w>bokfjP`${dE3NXDV~+LyF9k?2KYb7kdkqki0eM9=LzL(y_uj>C<n'
    b'7plmIKWO^WMW6f<;(q^)s<*4_w4i3r8M@_`N|M{R2piTm&T~E5~%|5!GS|gmxAUfF8|=2Py0xPuUzLJJ*d!^00*Jgnu?Kj2Z}qLD!7QuMnFIB0Ix'
    b'o@r5ME`;5?9$p|Zc7fVmE7P*ly>%P4w4tyr^e#6>3mBJov(Uj%gyY5lZ0+5Uy3-`uPN=W(Y!4X#Jz%raa;CZ_53n>r>{u+krp+ZcnjTS?I582(ym'
    b'CJ+a0Qyd#;nydbvybTAVKjl2x^2230LAG$Zf??2qr_H%j8gVjF|!K6SK@D>A>p-$j0v7cRZA4#i1X>sgzx;grTZQt=imHuJjl7!N17w=tVP`z_gs'
    b'#UWFJHwvE9ktvXoV0GrlCJN>xUCSEYTvigu#lFB9QETwWmn&Jc2(^FTnvv$Uc~cos9ja1y}z<{jX3qNuneF99oE(fG^1fmMbC%%{LMU}jGatmayJ'
    b'`3V;Ry1%jX{-ZsTGW!}!;`U8>SHe%_MPY%LkyOk+SmDvSXHbrWtK>(7i(e8G=FP?C5I8`!b3+u)#2Hh7?CHHO`3_NELjgxT)zrPy!QT(umNfh-k4'
    b')*SYCs&&o&bqU=ju=yBm7MEzpb^2-k08WqA3TZ>IZrPVl<p=+St4=U|EndCOdb4EK}i(;lp{0XACLs0NDKfmSWuccYPJ{TdE`1JznQcbt{FxY*3-'
    b'%tRhbz55Y4nDDKd`x?e+mAm=QuR0=bGT2F;p*DvU}<`CUa7%f(tc46D!03nTUi>XVgV6>KS3peh~(g$Q@@axM;8O*MhgFGf~j;oqyP?=+2N$wa<J'
    b')>N4bGfFU;&ZtO@1wmxj*9(aA`ZRK2W5KM9=i>i5{zt&$w@-@64pedBJ2IiYltVN&?QyP&%}r$7+ifjp$>cmo&OGE?RDN8ptp2q#12?+R}p4x4jZ'
    b'WkRZ>MjlWcd(1?Dy~n*gg)W2bNd5OC?fI>{$jJ%ZfZK`tOis|FoiEtR7D%n?Thh(mcih)FT&@l8g+3)6Rae(J%}{BlynfbVH6Y?`tmes^;b(&Igk'
    b'(W>seP;mA8ZNG>tpAU&VJFN2IUQUPtwB8`g?TQ@9HeLM|tk@iovSXJqCl8`&1EoLOJe;4EzMpWlSmJ75Vbpa@YM(nJrCjvGGnu~0Da8b^NJC4G+c'
    b'm@71j`;NfamG_`2O466nO7h*J}UVklXX;66(zx^gYlGxl2o}s_wArej|0<^!H*XWJC_3_I%yV3*Q`c8I^isIjl5ySxtH9IB73yJxt@AIL!k>w<}n'
    b'WbJ64zepvw##AF<DUeWrlmf|6D{sBuSWxR%mDy0EOQ7;T7<Uf3@Rzf)1GIWt3`mL(9V@-LxiO+ptub|%<Gx<X^d+tk~eUt@>*#0#*U!1wk`3(;rO'
    b'xK7P>kB>O9qq$Dne#7LXl4&O;%lW4i#>R1`7_qIF7TeMJ}JTBiot%@%hC4|4M5ce#e^dtlz{VM>Q#-FKgPDkue9wwu*hS4r{d$WTk_Ls270OrN+j'
    b'S3iR45TIf6@?l^~}iRJ0c>g;JV>sCS!+uDFjVIQJCd2Vu7NEC-_4mS-ZSty`Qt#a*FAeaIBxO#ct6S{-IfzhY_7m>n-Yx5NX*^IL;{;?y8<pihKB'
    b'souEDZUv#p*GxGH{L=jMXqi2K<BaCt-h(BrH}z8OtJ#@v<+zEU%~b|QHqfAW1?PM~J*InqyUM$YdgsDRMG;M?0omSAEVDeyUPMf9t0Q+*+u(j>O~'
    b'?hb>)-@#&w0kQEn`)GNgENtV|-W2Q2~VYPrwXrAtuLS@pL>t$<SazYGBxVLsq$}d5GV2UhWm3{NNLH{n}jrSdgX&Y>hC#zuN9k>*Y$Tk)#|;Y!Mb'
    b'Muo4*hlFKOLQ5gZ2b6hjmkDjKU*k8Oox!HYX0nHZ7Rp8Mb2kou;!A`3CgnsvN7+HFC_U!s-`}y)Zm9y?t`ZH6+Wn&&1;CF=UMx}1m0^zF2THBsdH'
    b'$3&Cgt?P@zH{--kL1$YDyID;p}w^0o>^#j%2e$ysfrTynhlyCSJy%2_3(pR-1N+YFxypol4%0}=WaMSjf!~$8{wb$B9g8!=%iN-Ru!n&hY-$nR(2'
    b'nj|HTK$PBQWdyT}VeG`yyfbV`DyeoW~g#%1J;@CCZDrHV{(60z~kJAn{}LcuRYCM^Zoo#@kJYa$Yb0M(u6v6XgP7VZZymK>T7!st0&ZvKDUxrEJV'
    b'CLwehcs`mQq}-5L?z-dn&RfF=Qs1*54k=*5%n63jVB7oqu~u?og)_!$#GcqX+a-+#nNo9QLjF1Zg4<9I#1&?o{9Cy)n^uw$yio?#i)Xl%l?URYwJ'
    b'13i^oiwZE=9RPvTe64H~u)NwIs<0`W8rttEPvK@(xTsf=SnUU`BHeypFliVvh<z-^6RvxKRR!>CfUhJO7X~Nc)S3pepdxe#B+!pXDOP)J(?kv=-C'
    b'sD2@Ffk<7;T4xe3OyCb~lSV<uBS1MY!IYXBZIQqps9E#s7kwXg*%d`f0BpYv%m<IE)HK`UeYe<`cS{q$=>39f#lVNjYL#d0j;JLoB96vc<($fivi'
    b'#mh!C)f%$@wDySP}f8}_dpn8E0fEP1;AT-^Ef{2-SvnttGZl6<=wa@=)%Ry4xSpHyRFqZ*Q+*-7csEX`B((f+o$3R+TTo&>Pp|uujaucPjekJ-wO'
    b';YB|RWWxvgq7{S*Ks)OH}MYOJ6^)6Vvnj~NbyEA9(F_oTY~nJ`<Q!6Ak~4AmnuxpQz93S)^Ky3|l=yG05B!haZpO;C`j3cQr`->+QG&bBEb;j-QV'
    b'T}+mWE%Hu38ruqcS@!6^^4e5f-VZ`$uIrBZTEwWeYi6RFZjn#gv8exB%i>O=e_0&M;rSDbb_=%mn2%vHcMQ~{kLb8Zb10^4=4VpXzqXN|SXil_iA'
    b';bP9flX9HA=EI_$bK_ZCuWO68xIBrog#X(kWUKquRc6cH%&v2@2dG_nerE?0EWR34CY94l!c!>b)3il++$f)z}^{pmJ=Y7dRRnqd80O++NH7A<dl'
    b'09Bz+gpWRE3Z~yf0P&Lh4;F?t+)B{UV<(<789U=pVh6xOHZlOS!=imDjHT1+dq!+?1{r_^Hf3bZv5=DO>OtE2_2Y?A<MfRZI#Li<IJI#op4mg$8G'
    b'vCm6u6P7&!)7dv{$i&QkOVU1o!^^g!!l3^{~{|40vXC7+-zL6qkh?EXf8`E<BIjh8gE+DPCSv3<WhCcbj@?CS5s+faJYN7p~y*9ytLFmpQN^ca1+'
    b'^&&x55@Y3vEF1)!#$1%1Ob$kI7?A9+x&K(!!7kQhvQ(?ysNu)qX+-Ee_vUm9SJ$b97-ZJduOG<23KYAKW8Zt19kaebq13-=-Q6K+dkRF@`}q07)4'
    b'k5HFDy-;8OKVUDCyxWa<RA^=D*m_!FeIUXVe$TW`YTs;v{6hjgnFH+_ft5Ye<gCdyuixM(yKn9f-L3P6tlr&iR!7}zSzeJ++<Ey~L-NFfS&nq>^K'
    b'fVuz}Z(!r~wbvDQT2ypPZGo0ts4rzu0SGjtrelrS?(Lgr(jP04VblW-M`<kWIxFe04Ar0Z=}#cF&M_P76|ZL)r+04EWIj!%!Pa^e=w-@ldD%E+dn'
    b'cnk)6rgTE21_GbwU`z<S28py=;ZN{pu%1ir}M53{mK32_``){j1blG0TW2P@Tc8+xp>kE(5ED^1zZutAJ^iq?R)_bB1!Vtc=A6PMiW%|qmy*%blq'
    b'(}w;%UxsrMj5s5=q$*kcS|ENV!0_-^n0VKoJYjMaK5un@kh_FQ+Try+C1Pi=X0A2?|0=JoPZ1O`MAtVAp$T6n-FbTIDI}K<8%rlTpa*PefRpXRdt'
    b'RL(o8C-q5Hno27(dhJ-5auTa^u61YWxZr+@X@A~JS^7hCAsPellAtDNOh2+XFrPzC;#mvh61qOA8Osjjh~rEL7fCXgtxPnJf<w$5Pw<8i5UWNa~*'
    b'M0|2G{-Z#}<ReK8zVAZ5ft;&8kkb8I*n8nvGG2KKA&1HF<1JPC#xn{$?#v<tMG!6=f55H~4#o~=Pkl%(Q7Aa^fjzq)lmr2&tAg-4h}$vCp|c-?<;'
    b'H)N`FH&D26sOaB&u8%h^P%5YnFk-_q}Lg_f<G&P^#Nk{w@|9QyDbcR;izdLsPFOS?@H=8Yg7sx=CvNerC)?p-Ti0T5Ve<<RA!L1Xc=!4t(F$ivVN'
    b'sd$sk@zV&&(tLb?o4(v_W-Q;WLFu4sY`b<0sA3qR6V-PFo;Bte@{cgji{O0?HrOUleX1Od_uD-L4t+_ho{gGZ7WHqWFkJL0bf2h)ZU;iO$t5;6v&'
    b'@~C;r)FCmBwZr;3Y7X?TFv~pf@!5YS6zxqj{sxI)01!5a*UJUT?@+8H3r>|n~WTI-LNID1Hbqp=G~2qR1$MYp49xJh9S!TdIAJo$29=ozpvaHjXv'
    b'Fix@!_%<_#0qM2zWI(QE@eM38!ft*&+;T9tHpA${1_>5mh@Hm@wWA-Uv2?;yKLcgM`Sj(fG=X%HlW49@MDOGDEei_N4pk~*P!&bcYy8i3N-ox_uq'
    b'Xv>mIk$Nt~d1Y?347&ETj1n7uI4><7r;r5ImHd~m1dDiOHa%8GRqhp%Aj`VPy{QWlZ#0*Wh0uxK4QXh^+8Y;sBykc$Y?E&c(R~i508#N{b!6%Q<D'
    b'V~16pl~${(Mu!L63a6@F%bhhP*c4Z_l?*Kjogo2~PU)BAA!8K{-ol%M;csE(a;5Io-hLODXtYJuTV0ymEWioZv*H*Lp%kXo(0OS^Fs)$l7`83b}e'
    b'S-u%#X);1T<2pB)>f<o62(MI8GnO_1|{9>~xGl6(p@PaEbzFv@ETsCXfp(`r=by?JCzaG1(mpHbatJz!~Ny(h(#HF~Yi=~1@fgchp)Tq<(vcF~zE'
    b'@`<GwCIVp=IFz{Yp>70sVIW{GRM-b>vJ|_9cu=bHM5Qs9jbP+eX3}UwEzcct|>TtqDY{>$az6olp<`2ckLZ*WR;X;*lt8zKKa4<_i=#UtG!!&D1q'
    b'GkVfDro?C3`G(gr2}Cp=FS!K@R^<w{QjSwSjI#%PnA)+40441P&Uf16H)S6ZHhZa0)LZkm(MBe7|sCHepCQ}wiiVpZOhe=wCAe_9g+K$NO&cXwW$'
    b'?%Mg3`2{E0T|zaU9mK)F<B3V)V9(CtvChl~TYId!%^X5jTC1-%P2u9O;H<qrPU9XFc~wheM*PIZv=<y5&&@jq-|svG=`AonkVu@VCoOOXKMz|pUi'
    b'SdRy>PqGUg_7q$G7u8L6n$7t04qPL*vs=%#!OG@DfTB`LpnHCM~&d_5H8uvd#_km+aFI0zFkeOYbtbx;m?u1|UO^^0cKdod`3tpggUO4^A|ej0^7'
    b'l<3}y)aI#)~6j!z@l`8Z&)>fo^FQc80;zzoyVo>%>YK11V6DXKKb=oEI>*2X~g!%sMx}2cxr1rM_i_jNkBtlb;-W7WjXDGC&_T165Z@fRbAdAbUB'
    b'oTE@1-uz%PRyAQA^a$$sDi-sP$9^6vr*jD&W(xt(?OT>PZj^O*tOl%-6DNMQH!Ih>m`#KBa}&N@8Ur#vA^}E*veG~4D?sgx^*K<JB*9xJ|*ybm&m'
    b'D5{2CGf;#OJ3K48m(+uf*W{sbRTe@0mt=Di?S7t8oR*^D$<0a6T3NHLGFkE_&5^eYI-VodSh>=6>{X)w)bR8lhT$He<<-t@Sr`&Z=jK-6nqgtX+g'
    b'?>zM=A6$NHkf^~MajG~ML4|;YO=;M2d}6kb7v}3*ZL9%3;z>|m<UNb&_NMBWNWj%EtN2q)J_Gz%aaPMfYs0h?<wJ;P=Ng-7&o3dAXdTd(F4frGtL'
    b'+A~KLW->dK+8L2JdLQd%wkVf1By%no#Xip^aA|icLy~z(|n{jw_|OZC>gV646fC!2oAx<Y`81&!QnYX9=X_ojiJtmb`v)iUNJ|^0msm(VDTVqk%h'
    b'#Deyt6o?bMiKJ!wqA41GZB;Z3Dg|O36Q)xr5*Re|d3cL_kT+$@AAU`fFCN;n;eGXt323_f)Hh}(DimO2)5F8`$xqg`k>LE4r($+k$zm#}TSSLpG5'
    b'$VX*L0e*cg3yDm+BcW3knDuieD>kbqmD-c)y(1`eWWP*Cn-Mg;brp*HEuTIgufbKK_kUNyuP?~4JJeAL`@1cfNt^GnalNr;Z{(5O!iY}Ly4U9@7d'
    b'G<uI`2(@5c>8948&OOK`KL`ML!-ZwdcKJoi7UiF$s^xA**NQyjrIB*0uw;Kz7=k}fW{=}QW(qo;w;JRLs*MRa2$&9zJ=Xv+09?VHNKic`1U=^jk_'
    b'<*fll?Kg+GpHR*99LAcl!}yZk)rY-9qvxG=5eq@5jM$CeX?(+_+uCRSE7aQ_N(w<kRhE}=Qy5=`t(0uo7R>c>@*mOe#3k0#V^;>n?=AvUF(_(0ON'
    b'|5M6r_661h2-avBNqCn8*M?a0&uKja=kyLf~fnnGl0@c)a2s?!m>@2UN5*XMKa(A<lLGCbF|eZhteINrI-+0v%jI7Sg)^qub>4O7kSbTRx&gv2Kl'
    b'{N1EDCQHv+L*6MJ-9ZHy|O!g?0v$dKCdlL<TE6t<B#N#-Zs6ch%tOPgzoyCfxUH%oK0X4;+Ts63T+przcaB{rthGE;SVZ-AItU}CUW+809=~G6iE'
    b'Sc<~9L`EbqwPaB>99)@dsJFxisfNu+2vr;u22MI$3RgY+M7T5D~3;%@#87ai%v!ci&eZwZYmO8LbeR^bm`jOWMG=3stLt`7$~J0!}ef|0UYHP2!E'
    b'kEm(B|)azfD0w4qNco^4<^&Rv7pS*7)h>yp4=0#%|_v-oCkh9muT%?QgIc1_LPesR_0MNU60^VfoDM%*a4T)=|QzOl`N`g`je=WaD{*1*-85b$Am'
    b'pJUxBJ*$3DreMky=HXb1VP2j`6A*D)V_~E(;f0=ohPSEAjYDSZGwyd7OhE~?ZDVdH<N_**)K!OJFip-i$R&I3=oo1NMb;)%kJ=!w&ptn<A+n<|*1'
    b'f32kPK~*kc{Epr`?U>`%)-E=}t*<93uq_;V>Z-K;L_pgzr!|DOtD>PTdELs5!?j>PU5gb?9#Mz|q(dVx5aH8>`I*J=biBg~>9AyuV=c(%(O0fI*L'
    b'FNTR_&&gN-FDE4=2p79%mxSVl-JhkjQgsvK?y=MqZ#c+PsE9!w&vHiXI_Lhm5XivMU?z4~?=w+5x-Rd&v(>J4-2W_Ie55SleC2dP*O&nlKyn_o2H'
    b'ENba>>`I*Y{~Q5vmInwBFX)}yhlz@=7z2v5TZhM!ja7V>!ynSv||(4)n)RiAT%$;5yV}#&O%%W7yxiNLrYWx+`d4en<9{S-QHCN-giAA>jhTUhIO'
    b'CQ<XqsW;?2Dox<`#drcqTf4TKPS8Cm?KoXt8`MO|bjkD`nv&wvf0<`3H>MR*xx95(^qxaklU+fx@j;NVsbohz_g*|kj}3@0YmyzGBxkoP(EK(-0#'
    b'bKQm)#Ietf3`Mn0GO|_~7O!T71wP2r$JK3H1*!fVh!)#`oG5F55n3{&0v>=Sp`T>T)PMP8BmUhw+~T*vUolu)ua3R8J7enwoN@}nw&j)qO`*!&Yb'
    b'GII1U9L*ja-dk*o;i2^}LwNriY)#IfTw&bCP${MWbN=U>*!9Awuoip7v<rRKKZ&I%JmTC&9v41)<xhkLfiewC@jMTb=s6DcY5m-2w&3dWAUh5yV-'
    b'*Efp}&!3#ukc@iLiJgk;d>L+xPOHCxiB5L^kst=_4+93N)O?fgbV{sbpHR>;}cj`28G0ww@G;Z#E1B&Zq*mU?KTLm}e<Ek2g{1kL@%T!*^zZ(R5-'
    b'KHy+C>Z43hmJU1*@>Dy+Ip}1m_%XA({0<G>hPXb`y6+<19BpCnC!x&W{P*os0FWiK=m5nkY$WILHuSH9__$bc>NvaDB6XxY}8WxucvLPtCIQskkY'
    b'qR1B2Cb2k4C-1ZeCy19oPN-Pm7RmVM*nD=F+yny|%2F}iEV7{kN<4Y#pIoys)yOk(q>Kti9(64bk>m#C?E`L7BC{}Xe`Z=qsY9_FuB{9o*x$exKt'
    b'+x2wR7@0VKdFws;u~7~Z{No!Tf&{(`?ZM3K9KC{YD%|D_@pKWr?VCNe7q-W3O5TZ}FCzQF6l;?3e~7K|iPt`m%uKWschlCma?Y6)$qBKsS&C}>NH'
    b'Z%Yw~K1Im+vEu>HKGf0BuMgf4k??;Lx?O=u+5k?j%gFsc$GE-N(Nt6@nqrLzEt*4#4r~uvW!j;XG}i4yhhYcCHPLur0CmszO$|M;-7Gzhz4lK1RM'
    b'RV;mj2b%*wPUzV44i-Q-fkLmLvyvdypMM`+=Z|sS$7>xZGN;Ok~hit$6<dYd?4GX45erpTiW%ec?q%5pIKC4oA0`dpG=iRM7^BnWbqOhUKOpJ^Vi'
    b';yMi3l9doEiW(0p>A2dN=b?^m)m()|8~JCg^wA{;G3ihk5tJ`#cwPnV4<k<<__nvRXN5|rw?bANh3^B(M5KK0h*@H)GrQ@?R8Q1JWDG!3#`f>97P'
    b'SbxTbrBTm9~?jrJ9?%9qGplUx2|yR4D<q7fmer{?}T6fPr!D8h^z&{gSf_in(oX-aIgeR^?kNly8zo_4I%&zONn%%3Op;cg4RId|{L+J<Es=%Gy+'
    b'v2E;lNT$oe5vhTTGMd%#a@|<0O|cI7{Q3u=w+DkI(?n-1&mQ)}W*w&3Mm)_`G%T3)@4xzdDq46jIuL4QVEkuaS6~;x?m$xm|HFd*UkBJV%D*X{m)'
    b'r4nx))a$TvV{)Q`%|!M>ep6fntG!*tI{2)(mPpP}rxiL}n^X6J3P{ew>Rp+w$(R<3~C>Ukw;eJl^fMz1I2+A?3&CjnovrM3U1cYm!u8X}6nHA_)0'
    b'^k(>N`kA!ACwSf-dZj=Fnbp^lB*yF@i;GxrUHHlcWA0#UbnbjnW*<GkQ#uaSI;nyW$J+sHrJ#1=5vEw&N776?nj-LsTITQMF)iu~=t>QSlS*&U9i'
    b'W>Re`(L^A=YUhvF)vJ1-dqT<Mw%k?kpyimeOAU+q+XEGfTLRBe~ehkXMQcCco`g%I}9(5jxgGC1qu-jLi`RO4fXPi$d^F+S6b!2W)MeD2?+zl#;d'
    b'L+d&Y0oJ5KU-IY>9Y9h46^8tqZg(e2O;5hCv$h(~P8y-hPj|Kq@peG&DkQXWR<KFyq;>70n*q<D}E#y%O;ft@&u^;d}_Q`q?V_z7>YJD{u)4&328'
    b'FmeLD6;?>3vTfSe5aMN^`TEriva*m-MTWlrkRo$iFQgf#SJzjzY(-vJ9y0|v)gH=d7=J@j`ln#<Zs;4{a}ie8NTN;br()UP4Z`<Qf)nFtkFZ&~g@'
    b'nMVs*|l7<fQaf-0)D5@;QoIFpW_dBK1+Gne*q`HAk@#tHIVw1<O5$e((An{e~SUX|}O@tBZC#2DObrNgkKu8EknCm@83obQjIp?TBnQ0Mu!uC%B^'
    b'tnr#$19gJ9@Eqj<AZ8Ea<PlJR1_C=Ng298cVfK_;tQsIlPuzI24|J&yX8tVhst4sF-m@_NP{CzpOHZ{*-%dtuJZPkOCtcO5(N7;cJsd(t^zMD_i+'
    b'g4PGXIacz4j%>*;6U)AI3G;>5Th+iPqyTAte@1b{>_#La=X|7e_h&Ts}!3JO@R)ei+TMdxXvGNqQ^+(wvY}Mo4Qo<MjW92yr@A-GkTH&rl&}vcOA'
    b'wxGQhw7q1BtcR;qs+i4}!+2PxCikLZdMY_&tw9jj0m=!!&Rm4p?zC`LCz#Cj6MJO>{UI-vs?9JX4GxW$I?PGHp?-|hF2?wL=Uus&0SyA?sAp9Q&_'
    b'0o0u6v@Lmx%_-?lqqz5@Ynl%W2vToNTMxt{P)s#CeX??Wx84Rf$m%}&GmLO}U2Vtv%s1T6s^l*O1^OPm1V;3v3hsqq>7<_9kc5h<$;%cwGwtLn$V'
    b'+Q&eWZ2Q-szroTt%5Z%ujnxKa!<i#jKsvufTxFQW#xsfq76obe~>uXChn<5F+>y<!~!fEn%+3D(JLYCXz#s{cvPQaC*FU!SwVaphb8QJ3}+1Ae}I'
    b'0;;SX`%7N&Xu>B@(tXRU+i7V2Z9KPPxheM~dX$xtyM*G!1S6cwlj$}$>d54nn*?OVG5X!s0^Jc)6c5RQin8B3^@An%~L&?k_w@?47H~N|fRXtJ<k'
    b'uiu?K0r<dAL);Y_U=6~f+q1J8Wj&>Df3;x_ZO-K9A(_|s8gZoK(SYPF%-6Nop#mA6!hjzStfhRideJKK>&!e@E68FoaFp+au_gwP7S%h<*-vY%K}'
    b'IM6{n4=&r1S3B#9egIUFXDbm<b*D?iy-870~S=p!NR!WQq#S4xIgDLc?*OQQ}~=LQIr;DZukyvGlhY`)V+aV{!)B}2*M-`Cu51PE0F2gqav0nNY#'
    b'2&T10)4W+aQe;49{-*YMfWpiJBly~YV(5v39pPT=)arnyEVFzBAs%J)b)(ssj*s0IW&O<g;JJ-NBE!M7;pFGhaUu#;fF$Z|PU&Hi<*Y-8seKkOoY'
    b'0KBj4H9y@3+dKsBvo_8~E~)ZYGF31W`3B8YFZlOmie4Qa`hk{yK!=H%t?D@Sva*EG6x)Q1ZS-N(^ypU=hF+dK$xMU2%A0i5nNZdaYz2jl`AyTN-1'
    b'WPsB-;Nl(zIWiItkW0nQ9Y<Y-pY&$w^&B@Azg)A%-OcOu1X^nH)&hhAhh!F*))0FrW!}eegoOpi{h?D7;bQp5#R7P&6{I0q{R1Rby?Zq59q$c4uw'
    b';GiOvH_i95Mc&WaQ=9jvW)Ilj7dg`tF0W}Y_M>@ZhebQlA68c#V9W`%hhJ|+Lby6>xM|{G<i&B1FP5n0QInr8Ws=;RWj%=z8`2C3NPqGDvkh@q=i'
    b'Gnb~ep#8XJnxXD%ZuO;@9_gDOTl)W>(m2htIg2TSVetX~py!Mb|XbHH=`h(a1l|3j=z@0LG?#4`57U$6bWO@1C&6zb)Ln;bJxHi{Gd)<uRq57?}i'
    b'7o{csVBXADGH<OuM4^Ia+oUB+{*!+dvZHY2V0gaBH`4MIwqBHjYbN8(wBx0@dig{7OwtMrB*W&I(jocVTF(XNCT*SN{Y@)EF(~|KDW+Q%Bnk7D0%'
    b'lCKjM?$8AQ2G)cz%CxFch*Bb?9Vr4~?KW(j)z!0lY`NUJ4ARShC8t-loNh0)~^W`Y+oP_ww_HXHNr{mqMBly|)|uz*J9CpBUl2%?^U>_b!w-!S<O'
    b'S7qsYinr=JsYjC(vka#zEUL{MvV2?w~M{rRG4tb&W>?e=~DT1HsEzlGCmA}`wtajzjilw$GW|av1p*wqZ>@kQ)y!_1?!&}TTL^2;X1X&*eEX@`^2'
    b'ZZHp)E{{WS}U!<?gg$6;#=Xr6FUncyO+lYISsNRJ|o>2xL~<v3-87yZghC41*$5ex|Ih=eG7xXmV2ENt!O}adV<LS0*_FUfW}J6UA6XfM|uTSUE?'
    b'x}hF)+DAt`caYgQCqogKc75AdLA;ar##HJ-J-cS|E^QS!kFu!~8zkKZ;E*N&F9$E)0*M}1_uQ)i0u*HhC5oMW7=Yq>&Ee{atmRQ=DAK(;>}T(>x!'
    b'&1cQWx><BY+E@#^KKqcg^H0CYXfOaeeD}-3@Z&+A8?`w8l0=t+EpC8u)pcz{`cqKU=XJEA_gTfx$b_D`9S8_W#mP@qsyN=TP3TZ47}SjN?%wQ_NV'
    b'OD7Y|1ZRTG~_B>Q%4`ZtNSb$?_I0hP3gLmq#h7+xDdVU`wMq?2P+vV=ZzpLlYI3{&Lo~(luVx#;7Fy?p_6n1H{QTv(f~fyKqRa+jCXz{V55cR;||'
    b'y<eH{+fCz?YzR26*T^3&m86)q#@!Fobm~xn;x0YI+$pTlc`SYxJp{hDnG9|<XHf<N6o6DuXdbUB{KT|93p!`H(^LfC`LfWiy@ZqK1M=F=5)z`g7W'
    b'8bari`ZZ_|EhD;*Yf|Oh31IVq+8?R)y{#~A#KSZRiQ=r26RLDW<=Y}%ayuXJIdG*dtGd-j99RdJi7n!&n0;Q1oHzRE5+Ubi%n?$$xR2f_Rs_-H_+'
    b'Sw+-~whZdNhdzKn^x!kj<Dj*Z*_KMSB_i}szRiG0A}w4B3noi(Q^ZP};%l-?grKCJ&ZQ>QV#6qP4gTRom;nq(7km0udD@zv&;#xRWS+d`Be2YpaG'
    b'9%im1gJeoZ%$UIjg_u=MtU{LA0r}S5uK|X>JMg$S!+aL}9LUGp{zx0X$9L~Se?((_dW5@K841E4%gMXY*-CfO8&S-&2-s}oUte{+K*}EU(=AVhUE'
    b'zq{KHOUQkrx3m?7}MX8R8|Z2^^FAJJztZFG_F5!=8hmC&qxu<T%k0o3KTyw$pUd)Eqk`X#LsS;=ZFD-K(%6oykDU6(H};b|>;VwNA_1Jl@u+aygH'
    b'vh43*6#{vSKWkzP-X(HvdcREQ_>VG9P8h;$^->^*(?U&@5fz)}(n@F5g4U&>HF?u9@APq*_z&-6@hWG4w)4+e}6q;1)>+3v|)g9}&@!#;<&u>|+o'
    b';!E9d&Rq~f?9tr_OMRz<O1NrZfC)kt%0`DoQY2j@;<#%Hb9*@VBKQ}Fc_z|tNy%3DX_5}$m+ra=<~YTNnyU|0g3disq2uKS3AgD(zLBG4S#>e+tZ'
    b'IDeFC>h!$b!#`@pJACDjw^`V?)nMOi%b`K^f}mb+i=X8v&G$GbxF8G!$8aTfwF<jrDip3VN3t_XGl)=^|0?vF(zM_iU<Fur?GWKhZ6JC;Lkc+;tB'
    b'W{}=ztsIf?JS)BFts9m+Dc|`)D4ztAFQF%CzlLzF$V%8kW8emPG`TM68Qq%`G5(ZQP~e{paQudpHHY>)fT7Om0CrFYK5HNcTY162v{pIHawq6|%F'
    b'WhiX2ME^>*K@yekC?j11sS4!9e!VNhKAnzx}=&Q|_vss96(y6lnNmfClAz0xu$}tQSDby^Y3V0{Nw}<Yc~xQ$cX@>c6rThQ5ZQZz)klYm-n=iK1b'
    b'3=I$(0C||G83#R+Lh>&@&&vPW|#zA#|yD?(Y;SBCw3mT+}DV4zjhWk|rcSmER=C}da@mr#F5r_IW#|D@^zPW3nICS7Nacjs?Ez;;G@Grg;%m_?m-'
    b'<pTN^ezEH>{ohdFdGV6w!w0w{Cd$6N09!e1_HhJGsU(3C%aO<l^~IE#*(^&XQCmUET_2&4hxHVhcS>a)+2U3I_jXmr)&icFVdS@^&ftKfAit9FKC'
    b')-T-r4G?w#pu;qxb}PP<-Yw0sk+_5(V=lqfFJMx?6<XSXUN^2!5%V#&9o=QAmpmj4c%EbGaE>rL%M@9(oBMwHf&V4qHaYbr}kT2|bH30*mGn<+KD'
    b'<k^DZp$YY-`5PD)BS(_-ITrj8SCEEGKpyrA?}yvI+6&#d=A#|}SA^oSw_aC11BlM|SOOZuvdJzlfm8yiV)ttXcQ|MQDk!IgQQMm;;y8AUh3bsKtc'
    b'y9EFoRYvv3&%hLsmPX+65q}Zu2L98ay&~4R5{FAnEOQzcfwOPod;8p1oa>4aZl7V;`uktY66smw@QdY};A;I($-?y8lCv>$8XF7(XKt|2v8}3SSO'
    b'9-}`=YlYgW`Ng&#N)IKz7#)6U^WvtvpaRo>fzu2*Ty>cx@7%X&70^4CR)(HJb6j6aGI`K?#m+9S{t!C$3NrR73g0cVOenxesSJIes{hHuYWjt-`g'
    b'$3(Mq%6{snYi*+0ol2<V4SAblUO*rmxN#L*oRkmL1sZ<S`P1yOrEbhcV!#}CUhFN;tvGP^#S<NTHC0)vEYD&+T;|H;CC4}qI~KBX-7>_9N%aoGiC'
    b'?1bGyDH3^H@2vc@(;!@(!PgA{GlB#D7wuw}GA_|kOVDtL9N_#y)K&##$CeDL^(7SFh;LYMB=1Y=J_p|vZFx6{XuuX(%=xxwWI-}Br^P=4g+ZVVPj'
    b'HR^V8k!v3;n^A|dvf#X;5erz7w>gm#mb2@<cdPK$_1QO_gflfeA=ol)#lW2F&Y|<jThysj<pTFmGc{~sLe6@<`Hx%pE)#BCjP62T``4VQR<NZ<Ro'
    b'W6>+92PD4NKl*-is_?e;hQQwN`|jy}8hn+A>Ot=|+QF_IblG7;jG-vmsAydm*&ZrXu_+A(>FN4+Ot7SQc5M!!N{Kt)qR8wN+W#mMHYtd&mih-C{I'
    b'Ahf9p7)u~z&0UOR*p;cl9{qr7B&`xo)-)ljAbXEuiU?YuO!w9r)vdegVAy(2Rqx%Eeff6R2Bs6~Mz=&Zx>#&4DfDx{E#^yHiFhRJmP<<YW4k$BH-'
    b'+{exATfyfmLjz1O>S3oSpdGR>Bl`wXz2#SrfKdPTizdG)Heac?dpK_WW@QgH7-%tY_v{wHv95ket+%7-=w3rw27_OY0vCMm3Qs^8U)6K`*^hRJF{'
    b'M(6&xmbUSNVpbK;=!+$(mM*K6Alx1EM6Ytji8m#bvhYqoHJoE6nt|6o`PT81-YZt;8Mmd8z5rA1scf67_)Onp$UX8;tWk~}hkbLTzJYhc#jh!Ql8'
    b'w8^4zHAWARL7JUPo-Y?|(VhHUN$aQgZ*A_bPoW)yV3O9f2HsPQ24oqg(K@ODs3}%02OpHE3zA(Nu=K}s)+HdX@V`IrzwKeW%UFt2HcKcCq|xb}uB'
    b'O-(n^{5x@V6uoC`Rj^3?nso*Pb#(y1Wg9xa~mnas82UpZU@8jr(zD+)S&P#U+PmjUf+JFbF?m{;)!qYrbH~vd*JLJNuc3v~ruu%Gq2}vg`t4!L)6'
    b'FvS}#Es$(TXBcR+xuWRp%?4eJjJO`E3&e~nKw-TCm3~qwiYIX)UR#N&wMNZ1$iCiv;WXy2>mEkqz_JFINg;yktRLbuFu?6KTPC-4$DySt<&zpn@z'
    b';fFzMqszt;0{f<pcwnAJOe3o(rdhgj2Piw0=gql=Mxm>3GuxPJD&IA%PcP;g3C@|;rOFNBeVKH>fz97stc~|zNhd>nfty8V6-{Ln{Xf1Oq|F#H~9'
    b'wqIf)!*-syp}UFo+um<o~t{yBEg>4WS|<F)_*@hmy{y@aRB?)H%i6l%Qroo`He5VP%hlDHpwTAh7}*lL2Ie~wf3c9#=3JTIN2nYT3h0|9#sBiJR7'
    b'+4!m)i9f-;^Pu7RT(T?hR^+t`W7(Tet030MR#sO@-L!c`3JTWG<rig}7A}0TZK<s?Zb=qmwB!qdzGe-*Q~<Bil5-8%S(x3Ky&uU8^y_i%)@KWayj'
    b'~0-c9c%3`$HIi8{IZ9jNa62uU;AMSk<a6+%+hC>ii;d5E`{(fM|<j$c0K4F{W(9j62FDx5D8Ygd5efU?`+vH9O8iMiM?LuLH7$^vKARgk4NEM2pC'
    b'5;*qV5WS~oEXlWxqZz&CmLw~zmKKQg=XW22#qnh^KMt17bsJ5MSrw~tlV;zC&WW)8{#qtkzN==u$J>Fm6IFPIs-M6`W(|dPqw8z{G0WJaoG2WOg4'
    b'Sx@hTu?y6y0rqnNEr%03dOPq2v*2&8p)-j_u$5)5-}G74R#Af&LY)?X#oMA9b}cFLzbN+*%-<4@Cr!{vr9dwXhO-)H9VCi)hI5gIbIhtz?;$bpjj'
    b'bXi}ET6M@<f18AV!{FyRnb_xr&uSwlqX8e8*JBVYg=GjvlD*i@(X2;1W6bh#n9oA8(V++vJvH0HV?BWP89wP}zA=t}Hq)}w5=BITw(+|o(sU`Uft'
    b'ECyM5UyoY7_2q`(1y0;BRnvNsP4gUDxnso?O1ap4p^2+MXQ0T^LCf61HlAM-!3OvfYd_o}E)Jrf)Mov`X2JCX<K>i_JWw`eNoy57hEqVxf4gMN{%'
    b'M03`NjOO^v8(;jk0TN6!U@MtK6YA!j0KoTMAij{^v<h^^3cz&fjy+Cal-63$INqyY!v(#-^?}w)ge7UDfsEgp67$=@?XcZb@@~j<67oN=5#)5}RD'
    b'L8}T}3Dgy?1ap&b|0oX#X(D~|xqNstB|MgA7%KLd@gEfk6x1y>baE#m6ln*YMZ1%T<VR}+U>Nh!wa^HfLM4rKswnmQKQ^Q+cLy?u+(5~5VGrzXz3'
    b'T9L7_G=iL!$(I@R2L_mgVAsrmMDo#2t|NN)gkXQC_D`30qqc>J-QW^4;_4}&<{P97kdp&LKgt~m{9YArGA47B4ma&aJXe(P|451;{j|&7=dtj=Cr'
    b'46cM6HE&D`7Dg~e}^TNi;)Tb~Vn&XoiW&!$LJsKD`XgyVwb+PE3?vIBin433&MiisxVzyp<Kv3%2+sK@8E&Ov^K&dpKjbcj#k7Ib|6h?;0QIbD}o'
    b'(tq1XS&OLYv;cZl*@w`G0y3s!y$9s!x(>n+5<^2jNZo7l1%mBFq)uWV2$f5|QS{1=B80P!$O;bhO5cLWDd7W`o}YmA^2?PTV!Z6--(&cWjW)VpJ4'
    b'`qP<E8Wl8^Li6T$U9ch=KXORh=91)$jluXb2*Dz%jeNTV{!#ngce(Kvx#Q#bU6acq~Zh;PsdK!i?cAa2AYo@4IZ`nHnax-;ei=gKj#Vd#E+i{D?P'
    b'Ifw20y<9s|4p)om7%OOUSB_*#=mq2?GZ=a~-nyM@c`zq(D%)wt&x{AW^__WaLzAr}@4~LEa$Nv%%)k0lsYrvqD3~?E)itIf$;F-S%lTTghkH$2NO'
    b'}jqwRQL6MJVhFY+&!6mZ!tlw2rVYy>;g@<dH3kANYJQ=CZ+kC7V@8#y4;i@V@WfNWzPTv-R0kkMkPCqEYiv$ZpVjUqrzM$Wid{e6}C>s-KkeW;_v'
    b'nl3)n6*pg_Hcsftg9sr>o<_E9?4pG^1sWOvBFw3jb^U;eA<RXQn?K9!-chkNo=qmImiMt5WnKNUror@A-cQ2#zRr)*ujExIi&%P?vj$N|wtZ$If_'
    b'NZn(8Fzj<DG_n!_rKrGxy#_jipl~!_+uOwND{Xn);O`>I$v|hm26;n>S{$7$rrl9R(8}x6G*k-d^1Bf?Ff2*XF;M;WM{=&q0*dfDwo51Zzuox@q)'
    b'&cO^I+No{tdZM8#;$wx+oKsX*pKEi&JPzOj642Sqyeq`5pY>xel%%kKpKikszYt`SlUN#ach#-Z{Dx24DpDp!pF7+m27Ckf0#r>`glc7V4>n=2yK'
    b'bE$;*|LtdF1(Y-vDOniPnFW3|eMs!3$el{w-x`;1*t#3}=TJYHD!%P86j$UAfRCkgrQ)y+`@Dma_@V;gU@sDF}SvJ4ZoVisJ76?@LZ*594mY$ESG'
    b'KsH1s&;c{zk6tYQ}DrCpPD{N@>`j_0`d1DR5SNY>7O&}s<cUkn$9O~M1Bm(AOO_wPIwW9#S%hA?2<P0dR9%>jRL*gvOm0_);&e@OdQ%s6N>CH7GB'
    b'j2hYL2<?h<Sh6~d1)fe@fuR-(r#;AY-0bg<qIBa$i!)-w)#1J(Us`E4u(_~X-mbnTYWzDis!!=%w_D1f=6xIk19^EraOn+US}UH+Y`V_c0(db!35'
    b'4<-z`ZV4IXIIgzR+z$u_kpvGtiSJv_XO=1{TKe`c6Ah=*=!H^kt2TVBdhH-henj33dfH)9^!oDz^S|@c)N7;V^?l*jK&t5(^xICY;loBMBxYJ{Xd'
    b'+%5FAz%Qgg>NU-A~c`>Rx+%MaAZeyV8Sf{(c9~L}Q09B+m)@gQqR2d-#x}{s4(%`dG3lRI*XM)mO*9dp(0(GuGc50!>gyTVl0OldD_kdvP{*Z{P&'
    b'tXs4YgXE*AM3YfyALMC}h$(*I<M*pBtJ*XOr+Y^3uKJ|RsMOZq2I#rd`HJ%fdz}qxrZXM`cCUK^`<1mQPQ8$uaXeU^{R}C2@&0f#lAJh9tP7^=IG'
    b'Bzg*Z@SBo9z`2i%ZZ#P)~vFvSn}*@eZ;*13p0Rw($xlLxSQQc;fzklS2%9VYunEYt)q$fFqgR9jUgysAFmbn=B48AMv5`tl(S{rh+3qWLkUGjI-S'
    b'S~7M>>wu>OJ_ZfmQmNyaZ*ses3j`L3D?AQA`&M2?u-?^x`42<L$NeGlx_O5=Zl=*~Ge66%BQ3|J@)f;;>x*qy=kgYVb1>3c)oE1QPdI|<1%YJAm$'
    b'jTDcoM6$3uU12lfJ?LUka9}@aQhPFx;PGa)M%?vP?Wu0e{bUCZ`0Wq9jDNAdl(6%IY1AaugGofAby!{{kqueslq&JQV7v-jEnSrS*yVS;IJAUb>+'
    b'4dA@_^9MO?*r4MpSkE_rbZ|bJEEy$S?s)ERGN|A@H)UN^I~DsNuJ9Pm?;Fe@w}K{KMmyZ%LfSB2q@cBR}HLIQRV6wSpq>c5?7*bleBZ|K(O=wM2#'
    b'4n^h-uT?b(|-i7iq-Bmx>o+B9-A@{m}#f*34!}VIoP%XY7JBLYAOht^?%mUDH##MXty8r)*;z(O96QdbB2B1^NG^Qn`IFrtWAT1@b3uHjelwxj1B'
    b'P=APTpS<qQI$ZG@aYY6pvEM*6)|7LtP;3BNvW%YH6sSkKkMciGzR(8f4aIB5{5hkF6`opE*ikiH>UyCsvjYpnFO6M*WVi2Z*~(YJun?qodj;_><J'
    b'?HFa&h#=aG2SCZ0CkWt4*sMFs}UJKB(yoA60%8T|x>Q^!Ax3@P%Sd+z14#6Ap^?9#D|!Kx*yvg5tj9*REK%XJNm4ryGnA!?sc1|&1LU%dpRz!pjD'
    b'1WW0p4>;;~7GbH!3>FdJ6susNEOtGF=!vjK?A@nk^?+$T*!;BYFV{Pg@8m9s2!%z86(r>S-5hpjPg+NWg;uqE`KSqzEy<MDV2x%1PqQ0!a(QKHQq'
    b'WJ)nsm4rZ`<_ZFk?q%X<4DtkLm9?h436Z_4X-r)}M)yr->yZqtuE+@M_XAwH6$+F+Z&$Yv>IIbz9D0BnRp@rpNz1zF@c5fPom*k`O;T-&qJw)wVu'
    b'Q?^SO;KhRr@I#wF>u%cg=SWU)-6MeL{PnJ{PNy$F>@aha6h&46--uj9Wh&xJE<7Ffj?(7>J;f>v*PdYY0s$Q+@_7P31^ACF&@dG{oXS^0~5_H(cZ'
    b'slt!Z#rGoaaO05l0O>>oZAIy>D0T4v?Gm7HMa6o995m-VfRr8r(9b-yk>s{QLNW0B5AWte-UanzxT?R1967!;S`+RQc@JAsnvZ{w{1Joyi1#DNI?'
    b'6Y=gWv!13sDHvl{Z7R$JILkmHu)Pc>9YylAM1(Q9hASv@V~kpsm~1Fu2=eh0dpb`ij8(2mYCwT<s1M%Z|nOU((5TfJL_$L<Nd>az~wn$-SDO!59E'
    b'n{~bdn;vtA%1l2>cPMyp)8W*k2u7X=B?SvJ5*1`7rDk`)B4uh{XMzD=nbpu_sDmKStu##m{AlJ}8Q4c<Q-DeGZT3O+a7SB!^{Wd!swOAbbnLTV{T'
    b';7J8uroM8Y5zW>Q#89$`vP^rIIeOKMxr4=8D$Yi?DZ-)%cac#<M@w_3VFE%0P$`Qp*|f$L}<%Yp(5Sa?N3U5}J6T$MI`+MuV0G&%VYUhn8=?L^>K'
    b'xQ^&W9O$PXPqwlw2jwV~K{T8pXh&kL(>|Jnlq!(6S<Joa8>TK4qxf_3bJS$(anA-f8T>xUFv|S7r_tzt8<IC>&)^;rC?dQ|-id+PisF1DtTmJqsJ'
    b'Ohe8014pSB$=>7r*=(Am!@%+cRLjDtrQpV^ZEwu*bhZwUWHBcE_Mg>#mCj9NZ=@qZkDu>KpQy6b>|xqu(M)hwz@yJ8jSpWt#|2d8$5bc4Fs-^%Gl'
    b'cBQaX2_P9{C~pisJHx~7XTOYq71ZN=w^V)CZ^(9zzbB7obJ3oXwi3>Q&by`zmK3fVB1%AGhx<-@n;tg@^YtP$J26?NWVl;29+KTqV3dkpZd9}3UJ'
    b'j7sFRlQiA+nYYk0h1K&zB;nHo$yXjn!LAE_v6c2Fqaou!cqu8*c9%+uQQw17<YDS#bAD$5(U$RdI3$O96Y}QMgY6*`R??46UW-}TqIB^AL5Ja#pq'
    b'C8GICi066}rqQ2b?Cf9xy9l%18e8;dSiAdA(3H*j-wV5AO<v3QhVC%#}TLFKK&e=_IbKu<P5rKl|&M;}t{nQS=xp&>Sn;UL(E<1|DQFJC?8Hncw{'
    b'50ZXW86*m@b+-J*h?$lqUj@$2g|IlDOnP4@ZFY|am5IZ8_W{j6FzIFWg%W}u82&QYLTz2oByoo6Lm-?Lk60E+PAGa!XJw|ETmWRc*y&YvbK+78f('
    b'&J{-vT&F?L|Sz%s^kxu>F<|91arg)jzk|=X22P+;^Q)L?M&=s1lGty5=ZWp`2Am1aEr5L9T40#*98xUb~eLS$;Vpp+3mGJTC6i)gc=O%t|*qzr;{'
    b'^p@e?|V^W2Qvif!jM4faQ{U~r2AVfy)>lJrVgrUROk{|EkVN>uLOy<~BLL{R731(v|DdRVGc>v7EMAvuPdb2d^P6G>{2Z_21m)CPdpmz!2C7%H^m'
    b'dg|*g@~-yefK|4a+(sDhzsuO;W6uB-KV?#87wy$Ax5WKq0ydOrIBfx2>b!~WF(HAWqL>7d2fNpU-+(~Q%}S>^fH>Pe{4Ki^7%rfm43Jj0M=zDCs%'
    b'?xMOH_ZlI!sukdcx2n&jM54(8h1qjlM>0m;%e~4``fpX|YYhpJG)fql0a94Ekok45HO?m`!FWhOX$n07A{@%MqpqtGps9&#l>g9)}ZQB%517;Q%r'
    b'b`XFM%W4{%IgkuSF*S^zDXL<W(@#y|mQ5ghXR&;VeSCcmF_1@*Uj!}$8r<q(;Z+Z0k#0DfuBOxcTN9%m8JJG01>BbE=+QS%$K-d>ZmohwAXuttck'
    b'2m~fo}lM9$PW3gQTO`KtuF8Z7w|r%K&7IbN-dh+5W{sh)1-{L5_cizzg)j-IrdMJ8wB8P_r*ntLBET^uN>ynmK**6xVM5fyHRSPrT91lcCgRFH%<'
    b'*iEXpUu3IZNH4Z2as+yuO)kl)sPj%`e4+tb1h?j{(vQ8C+cVY>I*rg4kBkfvvMbCZr5LEN(4c-^C+pT7K)M(3530^~lVe<$MHz=l|WU1~z3;d5@G'
    b'zBL^&%IQah9qb3yu6v_jSKp*|u6)T{Luwa#`TN1l=h9wtpM3g;7Y=v^psl1#)eGU29&E>}5Ze~MKc%&^`wz#Jghb=7SczkqZCRwejT)gBVp+*{Vx'
    b'K02fmvFmXFuqHZ{IV*J0=ngq&I^2w&SPRLZOyOD3|y~2m@`vouHbdLQuOVK58M@(3R{RVWo~D$>t`haIY3?G0u}5nJ~9Cqj247Rl~fVw9}v){Y)E'
    b'nG-sotpow^5>|tQe?C$`)3C;^kGE^ugn)3DnJx2v!k<40_HKc$uI>@pDW!Blxj|R!&h^W`-FU~vrJ)63zC+riZqt`WZD@)v4v}5yaaXFmC>x)81K'
    b'_-7ewyFw*eTf|BO8FsxJY_y`1*CO8BkT)~kybBBF|Uqg0>wso#+RI};~#jhN#}qbl^~1B_nvWE1*c(j<g(O^uEcR6PVqH3iW!@S42Lf(mr{#l!c~'
    b'V%yDbw|I9*7a(M=U1kNE<Gj8*rwYrztW08uF02k^^+1qXyNBJ?S$y?%o;WZ@opD2CZ6YjDRmA3?2((+#BFw^DZUxS2XZ?#|_%$;^VM5IU>IH>s{o'
    b'+hO^Ol5TS0(Top77~c-tI&?@V)NE#1GAPlsE4J>lgpl`!2u6un7*8A$G~*Xxo{W;u*;67x$6PjQkHJ9c0gSkH<T|;}CsJ5KJx{vS-Q9+}XDZ+%TQ'
    b'#5VCdQZp=@$fy|1O-_-~GZm?SF~2T$lq!tuYtOw;1`N1&gg(KLsZb6=FsBlYnte)Gdw``y%u*n*a6<bccWiZvssiwF=pRc?_i=r#<<Ym0rrmfw)w'
    b'*bHUp0h(3n(o0xu+e5kN<`e>mB%X#m5>%WBV4D?GTw8AgO2%!Mz<)!187G?4S#A{+TwSpXN@kIsaCB(S%tTv=TK5Gh5fDfhN#>h8%qLLFcR#%zM)'
    b'5{AIR&JP8dKw#ibD~2)B84Mr|F6T2u#Z4KJ#Y_Wx>C#q5BXbZP|z^t(Up?{8G2~7WHS5CC|7svT6_*QIA8U-3WG+*Xm0-KpArPpj_rorFF`}>tvj'
    b'btufC%AVf(qxMrvbYu6=sZQLWG7_u5S1i>K&6>}NtqN<wJ;g$rznRL+g)&=Wd>K_I8NSyH<aI`~I%HNux;m_8{Lxt;ecm=;Stu5nPoLdTv)c6N5%'
    b'zOCs=Cb2dsvFmEek#I-Xo3Ba3O!f*gjJ@r;jJqJ@8#29e|Lg)pCL<BX>@kC+tckg4Ge=k>>iz|Fb42K^KciZ>o7l$J+-W8LRM)QdkTcC<57*Jcu$'
    b'yHh<92HtETu&3tdv(2wXr8Ethb>9-ZdLqw|#&#Cs;y3o;Oh9e6AixmUD_CcNrQSr4qC1$}3J05(^3$T8hgp-j({@A=S44RzyX>A-LFDDhO&YxJu='
    b'g&<B71LWTQurBztR+f4lYJuCTOV`Q|NHRd#@PJFON?+kyUF<84|%Kj8<kr7(AS7t|>@?ytCA^cr9P>`}}UfF1^{+TYp;G?s}5RVfB;14zI-q(Ifr'
    b'3n7i*PR(^Hq%JB1aHy^0_)#jCz?%I2rb#J+NJUMZE)CDyhI^chCP?ara9jnY=>Wg#%j1@j^cjc$0^ySk}4pQ^h6TJPMWVqStdjx<TljgQv*<jjui'
    b'MTZ4waq@BFQ;Q=emnH`ThS>zxa+DcH6OYc@TbZHpy1X8Qjuwe1QsucKUCj<v=G#}9J{BC*vd8WQg-Q9dxIGL~jJ{I#<lp<|hf6#t)NW;s@q(co#G'
    b'f1BJKkKDygeBM*sx!D&*21lyy>y53xgFr~Ku(M2EhARXgit(+^8n5$nyAV6)c`s?&O0Ej8&)a%j&VR+^EF^!#_EyVkm3@OuV_Ic~M&m$2*BXav5b'
    b'{>0V8T@;B{#@*kf(cX;MO#U7ZTrm`uzdlXSamEP)A2ZBZ#3J)*fn29=Mg~;|00&c1NKrceOAH6_R^T7bT3UCTu7X@iac#XS>Tq>%W#6@aA#I&~(O'
    b'*dv9BmI7QnZlDP?9;|S!YFa5h>vtPA*X<f8qq!8(x3LTi*9IcS)EnzDUai}vKnxIhleX8JhfoC83pSB$E58m?Mbrh>pWSqD`$<LWVhFw@J&+)(qf'
    b'?Hphi4wHsvL;-u1o?jm=t`KJ4!~Dv@HN~zmevYfVI^MUws+DfNa411vdeKLtUD^1SkM7XGV<8Nt9NPC2T>l&FGEJ!HnfRryY^mBydkQGDX{8wl3V'
    b'a+Mow?iFCp@f2TrJuotPZk10%gAQ@=@h>E>5zG(ny(o&FjuJ*EhNSO?xg+wtunzAXDBNo`iqR>t<Yuj2jZobsJ%m=Q?t+Vmv#mky}#_{s3xJM=NX'
    b'r%*Z+`Kkuhg$;Z+Px{!VI}m^T6@0!i?l+1mpFr@D5&)P7Nj8ne=v3<Y`M~h)Xh9D$i@3mq#X~?xt?&!TedA3>nyJB~?szssxy0c(_oynw+)rtpkE'
    b'?Z5o<hGi{SmrNs9!j3HUnCwfI`b++eFuN2T+z+)msK`Ni6q)?^P1rU>N?B>t!(;_y@!Mj@IeU5c4e+IYfY^ayp}b@pg&VRc*j_YGCsZN}&J)GQ$R'
    b'fbN#{Fxy$aX21bpVwZUTukJEmG|8$VZ+=)T#ZcaaT!@|(gCs<s=DV|BuTl)%}^dB2gYioW-0`E1MY_lVzQ%Z4t$^PId8s-&6NYzL!5K*0qS`w0fm'
    b'l0!A#H~PhC-&<2S;~~HEp_$~S2n6ZkWJMWVDCFE-&0+mvgNNsHy{}DS+M}H*UeLoI#fM2elfagGJ!oE!=}6})^3{LHKeu|rdm$NX?o6UeGE)=7Y;'
    b'sN{zHjK1$o6IVR)4c_SjDFD!icb<Si=gp=nR8L`vG9wYt2dtDk&>4+4DInnCTeUX>i5hX+@tu%qteKQe!A{OAC}%}USQ3T0a1(En<^AO$Dc#O#09'
    b'3h+3vFPmz+e_6JljPwkVJVJJ!lI8|R&u})siW5P0ugo;%7)1ArQnLrI0!dZLlq_KU&00sZ?mOd^TR<y;rT;u4M<KOhJ#uL*+UHy{6Gz#1fH7b+`O'
    b'YTn)He9~DHu4{A%>I`W~NpUWJ&*kNa%`S*??7cg)5ct6Nk0t_qj|$q(iWMCOoGQe>bC>U|;<8Ir<KiS@84kYT-)hQeuQfX{b;3i0?D{D*uZM(O`Z'
    b'W8%HxtJU!A6q!{V|1Z8QJlcMWFx>BHt?_r6+IPjbu7-X$3yeXR4GuQ|QY|5ey_$r_70%mOtFg6AvKDQF-?Hz#9!0v%IQJ*7O0lZCh-Ekji^vVQwh'
    b'?_ty{RQ<DY)dEOlLxEfN!BUv#^+8fKJ-kH^TPS??1R+Aru6mZ)GjRwq^7=m{#6W}Y%c5rn{ht3{pgoV<tJ>zWz)|B2o;vMBr|VuBX!R-cSS;Bn+!'
    b'P`yfoHcGMk8u+<`)&Wo<>X9ePd^+Wtnte(RNTo0<ckDe&aszhFi865h+wWX^?AJ%mt#RxZE~W?Jvq!=u+7W;NmcL$P>f|AfGhrFYvNGecl=_r{G@'
    b'B*Ks%ulCO%IF|f_&38yZBx0%$VlRAP06x$3FZ{kOEs-Nz)9=QQ5}UT<xbEO*G57e>zMEv~=+h2*9XmO;|4QW7%83))6pJU|U#=(M=RW`P-vCpzVl'
    b'F2(Y7ED(>2<+tpNxh822OK4jOui?mct-W)*3&qgE(fFogRXCaU6|=Sb%{6+~O|kZJ6SNsNxWPC=1B<!XjZP3&-p*HBjWugIY}EIEp;U8onkcDY+-'
    b'OhFBrdcg+D2=NXNbbk!a_kU#sUDYdl|6}f2)>mIX!K3cX*0HGwJa<SGa&Pi)yq!$rbxDLD@r-McJW@0;VN#tb+%uaOG-QGKzn1a9f$42v_NeVPS*'
    b'P4M7>9E15e}%d+FNjA=mDlE~?5Mg2)#}T3qz!GYyHsq?wsamjp<wOG_!gD$5Gl+wgr@sGA}e0C-dkczt`f*caITr8i^byINSnlCmsFcAU?<SLC;m'
    b'_Kn_iEt8Uf>FovNeGwHqIP`%uoKq*i!j{LIO?+nSB!h4WkFH}2uu{w-e}&B-ZHo!6@FOt!?tsv~bLzZr8JG9=D=J`XO9N@&o_J(b__9#e%K3kQj%'
    b'W;0~X>_k;dz9JJr3k|M#tepfRjchpn)JRwr=lhWS^1iauWajOz(ganbbO1g<u$#b}l1)+HvSV#t?g{+feRtv-tmQfTpS~*Ng2LjmwzpvUlet%Cxe'
    b'oDJS~zL{$er`2R^?*#O^j4QWJ3P$v*<=6qSG2PN>4cBc5$j1YYI(4O7lc*@Qc?~qpi)#0!COY_J)pDpMaN=@#Pd0$+}5ki6zb3<nu{mWIX%g2_1G'
    b'jdj~<AB0KC970Q_>af#S6yw;9%a!r7vg~}Lr0~9K=<pE!4o+YnZkq!4)$LEP0Z-j*Rp6BN?e({pBhPV34l%*#7>>1kOi`qq&XzJ6$LuR5IRw=A~v'
    b'%0Du@L?IO{q$Yg&mP>4eL4*9%=O!F;JMmv6{qLb9CUGwj8guLO8?AZ@$jL@PaxfF?goEn>`V0+AQ_(a?Ir39+_C_#7Q&8YcC0}4eMmjp-Zi>G(rD'
    b'-b(5882!IWt{$fH!e{4CWP=@at~{%o;7%_GbqysO1njSP>5*UC+X&`5?sdXeS?<0$K{#Gtaj^YDIWDAf_c;I~XDKaYqY?Nw+UdLLRsgz@3VJPwa_'
    b'9Y6d_G1pKjZ7p1j>S;|87bSkJ88W4FKi5)C`j(Gv1FMH07A|URd8x}68|9e5NI@2a^-4*lRXDRp1nEfacKuPToLmUGSFb4aSP^Q_(1Bd*io@6`&p'
    b'Sl%7bPeqFv{}m|By_l@k!i|>mk1ns52Gj7G`XnpjG_vjH#39p=Z+-*dhO~E2$>b@2yl41|bm635@b#+4#n_IT{@Y|3?umFt4JbIkbpkzA@x#l_?C'
    b'3nix_{kVk@C?qi(yCK8b`HB**EuDrn<N(_cH=-!`l5M<Xe6KRZhW==n&Vp6|`MQ1d*y_V3Ps^89GF`g`|f)0PqSP0;admE$Au3OlIE>$C-VC)%90'
    b'~q&+{ry+d#gDe4m0xXxWXbf5#qF{Y*hNKlha_hZ{2MDuZ15*iRcC%H#<UzYF!)oX6)CN}DRZ1Fb!qc)Z7bqoT>0KM3wn!uko#nxbKVBA_}bGJ|1C'
    b'Tgqhb%yu8;+teq|ZjL`~mAA4tV!=KcJuJ3+e~tKofBL-1p7Ae}4jooR_ri!Y6HLSZc7qv?#-CSR$JbMsqzV4+6;8+zc@jUv<Z)+}8VJdXYU{=I^!'
    b'n>j0LOMC^TG*E4)eS%?64g{Zr+>BYY4ueFE)OqXq5Sh<d^4$%-)_^;D7ysB_0L91yVYLS6^Ed=2cwhlKcm^Lh_J!80;dy6*&I8KI7+IE(4Lmy^sF'
    b'=u`p80A0@&4x;{w7E*QuyrZg4#uO5e#i?!HEyq(e}bQ*@IjiUjtWp+)!LAG6(EOsLUJFU}81!O2=)MTl3r%*$ENL<52u65Ayql<GSg3GdjI)G|6?'
    b'P5)QI&s<uu?Ps5|j5F=q&>;yRVK5+Ju`AAb5*eegFt&bf74fEKTHug6~nYZ|HW~VBx^W%8AkWjw!O5wKSg8~)#sxt*`>179HF;kLduTpLUgsz1yc'
    b'vh+@vSO|B!Lu$fK;uao&V2>T1XSHyR<vZWiJPpTqnsE@n`RrbYHU~a+CLoRR~G0DjCvtn-``Be9B2kFm63va0NM_l<}%kx*!p?38nfHyZufV2C%!'
    b'1qf>H5;ImkN2jpJi5Y7)^tYhJFvtMDX?rqWf0`s#YGWgsGmOZ%p2o8|3Jf#l7@lPTSU_j?LXf7X1+HA|Q+m&eilpd-FWp$#qrkD9F=+}qC;BpDOV'
    b'lf-WF_&dGVMc6JW9V@PRZ0?al%=S5n8>d#%W&eDnXeD8YE<k1zvr;m!MGpiZ<F4@W$mHcu_;*~@gkTAb-X@O?^RI$el!Q?G8<Hyswf_^41m<8PzI'
    b')94RFBC&IZ8t?J^b&1hZQqQ=+lbrPJGR2E8Pjd1pH2c8A83MKO|-4hrpcOk;sd!?_55WkR6I5J$GuFvRS23k(#=+H!=osw<H*i@*HIWd6h||H1jf'
    b'#jpwKs#*A^*;v4(HcV|W9y%FTcG8FYYx)BMh;t;xV6(oj7AY)2cE=%?R=^%$x<Nyvc43MNtPNC&kOH4A*gx$H7aUx$<38as{$5)my4|oPmvN3x%s'
    b'rikZ0LlNJh3--XEQBmPjs$5mZ2#wzPOqfB;5tCxOstjrlTs#SDT=I*X$3AHId@Oqi)rH?itzO2`zLIi@K}0G210wF>OtH>Tv(U5zae6pCy&=`P2s'
    b'TSKcdb5-c?Pn(mqCrwRq0mUV5tY_Cty}_C4^Y{wsXN*J>-^@d@5iF7NaRQ`{bLm;LR~>qkRrcjr8}kSR)iN-11p#}*!(kz0Kk7yQ}^ONYMrPN$ps'
    b'ZC&B?1JcX5c@OMhz;4{vwk@4thXnn?dV$<w{j~ig6;BrJ3%`moJiV^0|6k=XVsuwncfs$nc^unl6HR0>Rkd10O$Z(fwbk)rf&sPw>QUo^7WtU>ze'
    b'HQ&7CX;n6dcP%@e1Boh3AUgpv;sQ^z3HS;3(Ob>D@mQ=PC6-?*)OB6nDPbskSHR@@-^aC4Zp4+K_2L)wvy1G-8~P;MB%A;sM9vqVD<G#{$NDXNq3'
    b'~ZEg~3Eq|ba91Lp)^7>@3;o9GYh8X_-x?Mr|vd#LT9$G%HZ&rIOoj4xvjQX?(^F8i97_I+vh*Rj3ii?U#-{o$P^Eo;8<Rm?RH-N{ekJ;UWU&UA4&'
    b'vs9y#h^Rq_sivb2m0B|uUV5xRuZx9E~D@q!Ci*><n`J>d#GAr1|F`hE~ox)ZPdJ3RUL@4yF#j)u!W}~<bfiG^<B~A?=WYa9!nx=3tmzze+4_*lh$'
    b'k{zcu3Lr8VXna#Yr<$<q03heTDIdVZz#e=|DW^C=%>zxxQ>XntitBr5tM#89Dh8}uH+yl$;N>?Ev3r0`saS&dX;Z~@DvwA)VG#J~wO{23p$h@ekS'
    b'5ge~vsmlqbv+19w+T1<(fwW#CiIjr|<i~5AU=?)qQjJed+)A1q_nd6HJ<C=8r2pX}cD)B{7T-YmRL^TiAtFOHHB+C81y?HEoj6S%koSS=>q>4-{l'
    b'I#VxIQ%)<D4k5j*ph7ZPwo%3Lw(iH6-WsAX@!!aEWWpo@!71+wWXoWh!SAde?i-{i^;^bXQUE$ceGC1WJe(wE(+HdecXQ2{QpA#_2EZ%X6eyzaa5'
    b'M3hBO#=bwc#;m%lSHCcM*-v_?C<unVXX{ifaD>RCIYp1yl03pxaQG&zJ6p7$(`R}NPczEIu)#*197;5Vj`!{m+gR0#@!v_AZ-K@+kvQ(Ht{@;sir'
    b'c}qEDE4Sy6QR-mcy}%PS>oQ*lnXye6svQ_7%~3TMu1mbF=TcLc!<tS78>oVQ}NU*3gV0o+FkjT_*?w9QgtLr`!H0zEibbtbzbg>1nBy*n)2W3fBq'
    b'LKC>IYG7rL^e09<}P8R5vY9Sf25aLNj7oqmasI7%PsrV!YU+eD_j2)Vs7)UWh-xBBolXHsItONs|Z??rFxYwe^0uUX1>-4jZfDfzy)M(cPMYyc`{'
    b'q?q*){;kVm3K7L@_$@4VxBn+8`T)as%y<g%YL-lu8iKuRf}jaBGXvYlQd}=1=XZFkk|si8&=kYDe?Nucpnx%%!C(Kl59&DsT7nJ_cQP(sY}ET(hr'
    b'I0|qrd|p1@#F|a+80|893(Qr16d%E0Y(b$oBiar?`Tg4O1UnPXdp6Z8t6hSkL9E!1WNB{!&M5)C;r}Tf4`uvvWUMU3Eney(OaKQ6B|GoubS|eoRW'
    b'xBsQBm3)%jya^h)`HT59*Q`O{aexEg-(}BYi?vDJZsby`N)Fx!dQkdze2EXShr;3BtmfwKzomYm>RdSL@6qKVgvk8kU!sp_T@Mu@`Z5PbxPxUiH<'
    b'+vCkEqg+bjmQmaMOEc85w%3K3$N3{>p-u$NpC4^$5EH}q=$l@d*KOF+~g&jo$|`B+a7DL2xekfirx$H?F@>d5eUxH+oLU{2wKV!&MsV02mLN<>g_'
    b'0|@u0NTMh5}i9*=lk7AJjvtqp~TSO=*cA7rbhvB(r*hxIA*WI$V<BbQWydK^&qPiyiyG^%q--|P*3CaLYIJ##13^WMy*2vN*7z$nFjW#yLu_<T^A'
    b'Gr8>>Y|>N%B^nHrBs`%l#e0C9zqm3F*9vHBs{z$k$o$mD(|Go-x7x;Bgos5TAR!4GhA!4z{X9aeoouWLn1u$OW4>Ha&4y1FHnr7{DVA;{0j<dGgn'
    b'f>Kw|JUtk~iVeA%7Y2`0-XLyD5tx$jF*VO)D#(V6>q49-^YA4y|%Me*4F=I6a;qVPsv8vvMEBjl0M5c8l+%9sq`LA+}+%TY(|0gvSNGU+{Ld<B5S'
    b'|h)OOlQQuSWn0|!@*bhm>;YDv&I=0P&D`@*l)%q2>3@m8Gvo6C4j(4SQ9h|G^h*vL&-=@fcUo4~#{AgC#iem$i4lKRY%pN1%#<@7KSniPzE|?O%*'
    b'uGl}&*zp=H&YE~*NL!a0r}7HtE`8Y3-!yuadrr!DhS9DOD9XPMpnX3X2|>DXC2u4Z`?IoOiqmVpL0^-%j16e;A`6X8K9ki6x2gv1V_;*Zts)i!)1'
    b'RBRzW1Be7xHAMdhB`DB#J&PcLmNUKIlO-cr6Y?)m3w4A=NL#Cv?>SOc2fg|JS@9$8r)jrL0>#kol1O9qdRLzH|I?v)V)HCdqqoGg5t2#h@_(zEFM'
    b'hc3Z5L_pkA=Tlak*l`DyIp^6`q*3+NrAVT7BvKKV4mL~?bcuLjO4!J-N4+;12TQd5bp}^<d>x$Wp;}SNn2?TvaSjo4y@&&)=*IYR(x2V<(@f8I4m'
    b's=>V)Vd5Ks;Qb3F$eLIeI~;bJ1}<k~2{0wiXI3t@M%C+-p1mBhK7%i2s{$=>QwQK7tNY`NG7{vRlt42i+owCat~{(K?43Wp^VSo#f_w0hJN_&Qn4'
    b'TR<XyBB4@<m`!oSnNG2)hBZqTSdOi)Ts4OSp<2grks{Hv-NwA>QII2kPttl=xdz0AYedJ{!%;|2}WoSM+^z1{!^T>X+lPbk$CTaLbrv{Yp*!6uqK'
    b'~G(T1or>*3!`(`Q*`&(?6r)mB2`7hEbQ-1tK^?b{-s@mExp9oiwId4#d0X#2;ED05iy`QX;bZu1AB0o=G|}JG|1t|>!gE8%g<Tm@A=cLY}O^b1+L'
    b'H5!Ikfs6Zz<$Ai}wpEr?Xa^XBphdB%<8QH;Y~-Z*6P>3NZNb_f@^Zq)B5UrLuDqbfiW++;o(MA>Z{947=o5WjBbb{mcT-sEKN`;E$E6>W-{X${DH'
    b'^73d=J4*;`K&U}yKHCxXO&{TGCUqyq%{4CWu}KbH_~wMP9HYQAO9es_cCYkI6;yScZ`+Wxs$6<Ht}!tvw>L(|pnEmpLn0v;?8LJ$^_iT_#e8rN9#'
    b'idek1kj}P%qu6Pu9*;bL1{>S@XlT9l60WbTM{_Sx0GK<WB6#Ol6J8^6vMTi>1>HGZD6T00P*VtWi>RhK@O-=w-T<LHx>aR0rIO5ZN#7o*lXbMFUh'
    b'd8gt!iat5SJeP*h`D7ZB9X+L3j6BigUmhh=;6ZWvrTw(KyY+YHmT+gwW|H63*JqJLbV`2W}<A~KMUiOT_d>;fmF4;(Tn3TKoK=(I0dm5-^)TKR=X'
    b'>5+MHgEMbZ3th^H1V@qp^vsD?}e`6T}_DK0=OD-<jO3QYJc)#p?`7&<JrC98yop5v>}{Nil?g8DK;O_mIX>5!favltoY`aWBz53e~BI|LYF#w4%D'
    b'imwe9z?Bj$1!AZ%Bv+PaOV%V*x)oSD4+?j_X^)n;1zoRGq?usCqyze&mFUz>}!zF>CpVaxw-(tx{Yx39;a#aY#p1kw$_I35^t2aXd>k0zb+!-BNU'
    b'9rOQib-}-UxEdW!sqMMG%?pEZ|MYJaErgr`2nQQ$SE~g36`^xdc8~(H=ST&{2M&X^Umg&^Y?m+WJq|ap;w&3G1t^HEAD$j*+}bN**boq%{{bo19-'
    b'ffyKphM){;=nBzfVV^kT6wo!1OCP9&Yczt&E}T*qP24Mt0@gDY_05uch5D`^XLILl(+!8WqmLsH=R33R|hC?Tv&t#nFz$X6^BVT;npcB-+(!B|Jv'
    b'|*f@XdYvRH-rHxgweO@d*K!?5VXPxT!4C2ySHsta5yR;7`lu|U@rruwhtA}eOuBk66d^hW^^3i>W?+`f`oW_r?;im&bMVn+|hs-}DY5uBYEP+t+5'
    b'N>@h04yrYwg9J4Fw1Ub<Os@ivF9C=<FY#90tZKAP=&sGkbZ_U0|z#0@z*+V1PgG3i2Ars(3$~a(5UY1?5Qgqfte#Y^Zw@?A+%8cAk%jtn_6q)Va!'
    b'5@B{{@^u;>7WhN@A0TV@#N9Er?Da+HM9yo5eCGxJt}*=F!w&s(eE8oSumUh8b*`}4f(;bO!3G(SzO$U>E550B{w?e(p9SvOJV_+dv}6Heo{(@@<+'
    b'oQE-7f8m>f7M01z`ZoIeBGiA+y2Q^JZVB|&NU+jsJ(w)+HBeW}?^mGy!Uhw#6J9O|G+DK_9zIZBu}|w#jfr2qb<)3Bn*_1IF_}GI%a>u~ia^4LRW'
    b'ipu|MN#0v2qK}vHOo!<`!nFRxr@@_2y^<cP5!17cSjpdPWxFGQa_IE@gR3Lkg4$RQGbLOe6T((5a~dP>u^<vW^ubp)S`5X_?y59D(RE<~QotegrC'
    b'>v#vx8=oPo*Cg-pvOlSPesvQ^3ct>K-iMxv=munyc{ka2J;(Vv0yXWhyc|7xvYy}?zN$2k@C8^gKQPrpeIJ;j1-u}m#V8-~lknp|SOT9U=wjMwxu'
    b'4>iSD7?ErpF0N&Hl8q=#iVUE#9niDYt1$*c~`*c(tAlH22e%JIEwjsE%}qf5L>Ra@-6rLurqakLu|QZ%P`6p&vu;6b{3#{koGrfV<|2c;9m0#A>P'
    b't&uvw0Qr+t<PbH>OM4QXDzzd#E$<UCC_&9+2th5%KCfsy9hGPEU{kjJxN!^pVp{8f-S_%FuaE0R(m=MF_MNn5XjA-Y^aJsE)jg%SHvGbyKt?7RTl'
    b'p|_*YR7DY#I?JwgrVoGrP)fB<kVJzupZI7m(6wiD3pItX*#*03l7}}P{<Mefwo;gYR91PK3rX;oF7s6+19w32<wzB-V^q1$1yKylPsj4!hI$zr#?'
    b'uv`JwREB4XzwM&G6k=yn&?!0~;XC7$(c`Mb2s~WH`=x>ML6i?o^T>OG>WsoB^&!XP8n{I<p7$reAWT-43bgo)vs_F>xRAc}lK<@B3LS5daVCnEq2'
    b'm@jQJ9Qa$)A;=Yu_Px;$p4e5VOC$A2Jp;qSdBfe2wgXXrJfsW=C;rp4~JthOF%xjw~@=BtDH;OWyDs@@ldu9#`lXf<4h&<~<S)~iD3#E?QF~<^p>'
    b'J(Vr+j#(9<h$jYky3ua5lQrh^4XT6KqD;hzE(ha%Dn<@QDsA_ablL@u{S$)VNo(?EdMf-QK(902`*m?+wEd%%_M!Cwy@Gu6L8vOohI?b!dAd!QV4'
    b'<v*yO)G1?k)8uAC76g<*VhkJfO4Kq@h;xW!P5b{HmV?8L)tq&_}hS4gMTYoRpf{}<ESjadBz#mE4HJ~nvj;mM4cqeds_B^=(Dw$d@wNOefPGglgM'
    b'8rv_d)k1>}ioao!w50W?Iafd|ts_*`@4(N3EKF|hA0<6BwNpQeN4^!syxDWUW{-iPg)Y@0#LANbJx$%+=rT~E8c*~EL0xkUDoj?1`X0jxe5N;WZC'
    b'{}2oh}*9A>$9{lEq%e-zikjG+&Ie?6?<1yiLACyWU|I@EG7-&Y%apW?gQYp8P@!qMR^sw=LWxQXvXMwkE(>f$QI`CRE;bXiRwn+K*}iif(;`pPd@'
    b'O7WlnSO#9{A$zdL_I(QK{@5`%U0E&!$PP>gR)yoN7%M`aMc7r-^Yz>PkL#~2u{DP_s_nk{9OHLI+_xyJrY@xS=rEAZWw{)>`a=gG*X}P8Y#*?WvG'
    b'pu=`-tn%l+2lLwz2igv2*OAL)vCB0s8n5;&kgfO3P+ELnvKXq`KX!<=&BbI`5&cgvLs!V-e;GlofbqySO_8P#{KJJ9!IjeE&(6B`+d($ErSF2uBB'
    b'+}Qt+iiBZB-ME{U2t1W_3tksj%H^#iJLbOLK&oWi;s0m{wB?bR3)GJ=(568L-mJudQkjD;1vmgn3M)IMaa?E)Ti<;uj4j+M$b8TqE#<uBrFR^DI1'
    b'NP>m5xr6pxbqD!fPH%vHp5+?u4^_Rx-7xAwMG#G-{XyGd($d7r6^ud70o^ZTI8m;tis35nuA;TpE(B^1YG(RNx00i2@E)kTA{g%xZg~mU(!T$rDu'
    b'kbs?hakd4?RL;v+Zg9DuuAT^2;fS$DF^0GPUi<0q<DB*mhZ9`d>@`>k9=nlARNwRFzFp2O$s0FdB+9%HyP=+~FsiH2*If^bhVXtnT!0b(=*`)m}o'
    b'G0jt8MmgWrXH8@iii`)-G)slTTSs{T)w$aq~Xthl9Z>^Pn;k{KSqId3?0U=Mv-rO?)|G86w2MP`Z;vM03L5<}un;g5|@JmeGywF6^1fqc>t3}AEc'
    b'eTp1PQigwGnwVu=--ZEkcZWs8Vh#VWWi!$7|^40<<K_?SS89Q&EMUw{;x&9f~~K+`WEC_-eoP)Ia%=U)y~r06`wcHAk0)>588B!yBuFdUwgxpRVZ'
    b'>FFMM|rtU2^W_fyOJLGiw}%{O)drBiTFIlj<dD0!mb&kBq;BWKaktS*Ej{xj01U;5dE{#@Te_||}G#Ks;QLAS~B9Z+!DDR_X&$HM;(T2x9)XXoW$'
    b'-e}SufXRM5Z1*vL4I&YWeLE!elGt7R$mXFX^JkO}@VN~fJOO*oR~|n@p*Nd1VhF}DN>^5V=P6)b7>!CJr2<_wY|aKV@?Bwcdxr+C%Cr}Au3c;GE='
    b'_2Imjc4m1_fw^pO|7}1q_sXb*KDm*Gb7V93O)>1AAy1Ln`}9cI0U^z44!DSaM&Sn+&HgP&8<J?tMaku?s20!9H@{#){|oc}Y?tU{GKf5-CF5mKH`'
    b'fwfe5fWCu^RXyav`mN%$CxD`@x>AVx`g+MA=nC_UAk6u#O;`mRT!+5;AG*RLU)(84h*M7)jJtS6Oe)(!tQ;uybEpn_P3mBxkn#oO<ry8N^F`2@_@'
    b'62C{rA*_^yz6ml{)_wT1D@|89iL%P^9gouF+SOVDRm<~q@Dl~^gBc1GZE<<mVA057~<K56!-NcL!|cXZ>A{br$3D3cf~?R`_ql13Tl=z-`mPJ&FX'
    b'Vagk}Be(rL9MXk!RkEa?#dwQ9V6AegOLn`yPhr3W=D6iO}$?4RfNW}0%yXIfvq03YAJzte#|@I@kI`VA{vCEEs#@H__gqNKNFi^9Kq$H}KoH!+Cv'
    b'NlDhwHO&#OusWauhhY+nVV+eQ`1u<j?Fp7iT@HAKgF=OcT)P-m1q9}}9U;b;>N-~eiCXo~5y}==GV^yH`@3&JQ9#lcCYjh!&7Ot2C)L*2!EK1`os'
    b'DdeohZm~xGbLEiohX~%r4B0IZ}`u$<&s{@1XIM(%17%<C{~hC%NoNg`Q?vux}~fXAH)izfDU`(NtQ@E8LCQu`1a8&jiuLvya`dV_SwE%|B7p|0?-'
    b'xQ%AT8;NBEkcy*@^a78EgT>igp+ctVBS}Of_L_OnjlLw`K`<b!HwT=F2uads}gW<WRv%NyVZ2kd=$QT<#QbLUV%Y5Zq(E$PZ1d1H`71jXwx~!)Lj'
    b'q~M4KU;Wx3gB*6zr~a^T>f@YZ37V0OBQG$Aa{Kv20ceg9dG{hwT&CwRx;=(qnrXNlEJqif+Qvd;jEFPL4`(&!P<MHNchGFWvVawb%}QJ%`6E;_UN'
    b'LYbB+kv=p-&`Vu!m#YPt+cd<cj<e?VSt4{g`mX-gY$riAhvWzo$wZ>HCWr~be0XDeXO@nE(va2#2jYhvHi!HjC#cYMWtE`m0g8WPOcyS0S$AW(m}'
    b'4pq(BgUPlsyk5-Pmx(TGe`dliyYE*qTc(8;{7*2mk36X@9V?;0+C90t7zo&WIXP3IHL>53hwBwKab_J~@ydf0L}h^`-pF$azz1DF)bfga8__pfs%'
    b'vxMT1C;Lb^@>pbTcQ*y&T)0IGy(FSlh8Jaky1hpHGMWsN?RN%WiQ=R`jDy;&Cxt4Z{3t18|}7N7_9*okPb`(Rkjtln$i%69C(NW4GLL_8(YhBuzH'
    b'XzQklf!I6|r)ZqyEP0Lrwq@IpP<Kh3?mLpVGg^lk{rOM@3rt9YMQ}v{gg4PO+(<Kj6gHQtvNs-Wl`2cfOjc)~PADB&Ak7ddKTi@qf)_h8AeS#+Bo'
    b'jDb6DkSo;Z)V(ESgeAp)grngaEh;+Tae3peXK2kWFvdmH~`e{QnZoq_y)Ozr7!F9Y!&~{?!{FW%tAfAlt3%Y{yH^BqZ4kk;LTfr<G`3+BzGp>?Q<'
    b'55c&6X#^E7<|71hqpM(uYG`ySd@yOk7Lf_0`ChGXjL)uUX(WD0Z@!RSYJ>}p^DABnLJ5uY`F)T&*}`@O=dwEt=S%oe;C)FR>z(HkjfjGRT0s+m&e'
    b'A47H8DZKjhb@lwJ!R+zEe<oNOjf>?XtpOy5RMs`m%^B_G|D~H#M7uIiJ&L@LX=w>|yf1jeP9kbFQavfZT}BsgE9X_|iPlBElK8}!bSln<<U!B^i5'
    b'GF#&UOxJy*41FtJfF>OM@}f@L>}vp}xCddJLk``fOql@fUfVQ(Sm_tget;E_d8TAUZuA?52yE9dZ5f@rY3N@td~c9<Mg7CHe-(yLB%K%hFN$kgY$'
    b'VA5s~u_#_;n$$U}yjm?2X>Pm9Tn@C+DY%rLA@}St5LY9;T@Sl)*NU{7MrgBgB9IB7;tsDa_KV{9{wzz(6Bu_@vBUUmZj)b*kQ5Xzkxbuf*?=}SbL'
    b'!Bw#>=~IUxlbcKKgGGS8T!UEvoEi?TpvYMu`xSVBSiL3&JOc>J{B9g;Be~eS|3UfKJkAclr>cr+8$6!)$vDn_GqLHPj%zzJ2_i7nN;<xActnwy%+'
    b'qAX+^JvSDshQhPII&K!t}$r#K#D-RM^LO&)n<26ss^PT4GRFYvG}ezU{rV6NPb&kwMjtFU&r8Z(x_Mm<LxN6Q4pVUkT%WR;V{v2L}y<s>s>tU=0R'
    b'eYz}t?+)iMCk_hMp}Z+}+>9x<W|z~X>IcYAM2imKdx7hrn?#dZRR{~*V4@P_<1B@MDD7~w5PC|B)LNu8<@v*G9?;gm#gX%~iI&>~6s-W?RID1R7a'
    b'<;c>1%}WZx2|`bC{vel-!oXXL`TZsP?Ty)uE7#dkQq1r8GzDDxys~fgNC0WFAA$0XXz!u{Z5_IarXwk(!}s=+V|9YG=OzxH;~+d|8qr0V?GE{sNi'
    b'ie-D-p;{5FYH4NmYe(;a#QzD!X`(vQFf6)uAP9!s~Hf~3(+iy9X%|v#m**W-fyx$(<p!P4@1Y(N#Tux<5lzeRG9Cro0{G{9pXTquB(Zx7x2?WA2A'
    b'$Py*dc`l8;*0bl*TF4I4!1FEV)`F@QwIqxN$AvR4i1^GC2jC&VYE??NSeF3cD94pRe}fmZ^RA)cymyAIW|_eiyTf<NUebn)P8ZCK}69B!EGm;z`j'
    b'2}G2Ow8;fIGk5YJ}p0|%Q9#<=lW^Ik3`<n9ZloQYSJVP`5|4h9&T&nooh-YmN24)-75-$a<7eu=<H?M_+j3DkYjvQ0iP+)IfGt#D-lY8YCJU!W1X'
    b'%+BL1#&SqB^#4IyX{HVg{7Zq3M1#`BaiFB%o$(9tHk0*H{7^Caln!55ip@GQb$MPc1Q=riUx#o5Jw^BDWT8_ctX|tyN^673-j9t>4?~n}7-uHQXH'
    b'0zx2bK;jJg?*%_GlT{?j(o%u43+bjLdCDEr{JN^hNRq&93Q1U=}{Zb-35{Kw9T3Wy+b8t$PV}apR37(9yp*W+LBzAzl6Sb#k!@E8u%;jNUEVMcfT'
    b'9wtOcix_H{FrZGLQS7MLTV^+UUDZ7TJi-v3P-GIpPlaEloT9h^IM-3#6Y~gSgCCXYx&}x~!CNQSnqRDnBb9kZHgf~(9Em>k?9L6<(?XN=aM^G9$Y'
    b'yNCdhs5*dMxqEie~sRytq!05pNpB`Tk1v)b>AXn2|{Vi?D@1k^>Z?3n7)K=n&yj4b5L*9CG8D85cX69U+I7HXyYX#y$P2FIx0n)5BOirQWRIEPw?'
    b'0#Bn^GF%WF5f7w-51?&LH(JZa){yZG&v-Yk=3Cx*H5sj66os}`kD0hGhi)q}UcgHV}xSpG*m3UMv^ICn66=fG&KFr)sy$vL*wBR2;0Wid0DLTSWP'
    b'4`u;c8XGyXtg-HT=^Y}n&}nZ!i_vFo*O2WQ&rKo7W5*N~9J$A9)yni>WsnN=8maPL^v@S@z4U^^c@?a_@@bt*a<oJyYRrRBS+~L;c1@{u8h;c|FG'
    b'y|VY?NyL$gafcZ#LL*S3?tyodp||?U{Hni3(3JYYuo*PldNW(jZZ8i)ba)&YAlOV;HcqcHEUZC`tp1lBpWpJR~XisnRbKJkZLh12n6l5{E?u984|'
    b'iuYB)S*9b|C^WW6GK@(o^#aZ6tv_b4Cz+EWV{Qi{wmJ0$42w~gtEjUN1q1j{mvONWGpaAlYiO`D`as-;%_j<^lJ1POJl;5+p@xxsKmO$%sX-GF+C'
    b'k%_E`hcDAcNMxSf~OttGQ75=!v>h)>61kR?^>Ok*P2<JW8B812`LR{@s@~2O@%f?$80;ErmN}uUiTd*IfGdQ`<V3@NBgO&W+!UzI`0}-p7<}hR-M'
    b'rKKSRQ9KAa^_!YEg3IJuF-7pxl+<S6)``((MfBwI<#Vdtt?0Ue8k8PIMVRa2bxwP}r|M`ko!`_Q7m+Cvff8VEYZs0XmE$yq;ABE%GP%(TFuhl}Pj'
    b'w4nhLWjT%_xE+GLKSla(Y!l2%@|e5q+zWQxqClaRoScm$*!mr2lC3}PnD#n8`wD)nGbA})W=;x)pQ&KX&j#u83A4a+=<WJ2MZ%_ovNGtrU=bBJLU'
    b'<j!JEL>W%0TqE!8WM>k86W5jvnyK(~X2nQF7SGF=8KJx#7~khm(tQl2!hd)9vEMU-scTt?`o|_PFtB&qW3M>l8OTI2lcrU7;|=CX6@M`pRCHXx1g'
    b'45zv!d@|y;Rn{d;*9ptruB5&@U>po&))DPeF*7BueH@8qHgd9otCRo4M?vx6M1>-_VcUivX#<k>?<YKdj4Yvtj{F*#>0!8UJ;v;Rex;TvJS8mL=a'
    b'&C_JElvKaTTjx&5q}A(d}X(7_R_2kDS>HalCA&?z#N%K@&X1b>83uz;<SVe+O&VhU=_C4A52!=SNuETu<yjhzF(0nY6B9{rGdoWzl)19W*ElM=Jl'
    b'=KwDMeNrWD+w0h1CtsJVr=8^W-3z_=In0u&g`8UedNace8ebHwATB(|Ak#(nyzVtL@Mn)G_h1<VAV-)(pfLoPcr`NMy#f7^h>ldoy)h>>U#)hp7E'
    b'C)>(R=2l}QZ#ci;oV)?cZAV$i^)Kzn-i9SWD_SDOCKJPLFJRe2y2+`QKPqgc{r&8EEez$|03UpehHHPA$Kf-Cs>?&bBlS^_u0XiZ<MrE7=e2*;-R'
    b'G3g;iu;jD5GhMo$Fd+QI&?M-I|^((|^kb(GPzcJ5lAU$#Q@|Y@Ed+x`tYiCfwIhLX`mAFc@3T8RdTsQsfG{r5zjGS^W@1h5Blv+WK|f1mp`Mp~bt'
    b'X-bO!hm^7)vAPwDJ`9vR@Q!>0jeC(6xjJ64jmtLa-bkF6`Y*`GtPpVF;oXIu~A*GX{S!iOvpw4w60*B4UB}mjKMcI*0t9$|C@U|aYvIF?;IO*%mR'
    b'X@XP4`Y6LSdL}OBXhGi1B5`RcD=_?BKpS=UA9+w9GtvE3EHC-Hm`64MCm)=qH<KAc~aeSD1Y#r{uUBO>*7S#&7?0}oOi}n9F53JRZ?QrrEt&8b*2'
    b'^&G29Lo;#+D>{Yhf}Xf8lwoma#crgR1TQDwk+R|GIwh*YI+%OMQl!(Pzmw2_$cKTQsjWt1YABN`zGPP;)F9DwUw*`$VjD9>Ct2-n)I+8hA{GFG+Y'
    b'FxP0mY;<&E)L&U7uNf_%UiZD$m8D$dX5n!5FRskL{j!`+Q3aqBpxmuhk(XizxGx@6EAI{1-jR+-;causgA$cQ4x--r*c~gZ-Uob8cvC=)FqI%gLW'
    b'}yrm+8iCAk5OJFte*v8j+XEw)4H}4sepX#n-Af{j>#L{XO`pC!K2}i{Jo8z6;nr1RJ4lHD&zbRwYsVQjuLQ<o;LM)Fa-MSg`zQJ3Q{mPgB<%za@o'
    b'?6x|8^g2h<0Iju2LIlvjXK3L+aAY{7;^?QF?B^b{IiQC9`Fv{w5eX_I&$H~OK740N1d-ND(HC?7l2`0;hf>=iH;S_CO$bS5`=Vf(64tm1Og(=(hn'
    b'P;6xRs$@F<lj%VST(NW5v)DTSAOo%-G<H-!#yIcC6JLn;1Xb^A%ItF(bq)Kg6T1Bq)j;Xk_wcR84-)0V8eXViEba`moRL?27m8O`{zI9ZN%I+B93'
    b'd6^mtkFGUqf;ZI6j!T#T(tNtysJ+;O%#p-+H4U}cU5m>>g?^_vqb%bGW+uK9?fmX)*{hSj9FcPg$17YIB_o#QFR^`9~lW7%Ku9X?7dDYXAi_ed%3'
    b'ly8BbY8auY&<Z}p^X@)TRR2N|508h*N`YouINtiXFp?%rv08APW&>+u)%l+8o1l<EVKPR2M&Ob#ExUE?MTa(n^u<4UnqwDiSYPGsbUfH!qUK8?%e'
    b'GjSTW}32(aSiV2`?D4S59>R>f0UczJjjx8_Z%{{ZV&s3+*D?{SVj%744!_Z*2bfER>MKLul42Wo|OP*HNhGjI^ydB6IHtEheP1_;2n>gI*W@1gUQ'
    b'`!JA73B&~TkSB_TMQ{2kQc6Cs0jrXbxk+kg=S0e6A)EJ3Sbsu&1=ixdGozMF#-IyivrqGd+G!YrO9h-V|DRT;x1-+W`2bf^UnJ9Ot%22THwdRW8r'
    b'E?Hu;Ad|G^K88*^|+~e{no{Ghl7V9-kCD>3&3Nb!c3!qFtfowU$syaT_E)FxnxY5{erk@Q@uRpwP_1vs*aZ9L`;5Qseb=3`VwZv+KT-cH=EGH?C='
    b'@*d#t2`2gE{NFf?OCJ2JU#G1N3pF(CbLy)nkI4Iu~Fv$0dWeqpX>kdYpi<AV{;o40Q^#YnbzAdc8yhSot}h>VxpwjZmB472H7kc%dQzolU5JVjJ^'
    b'-E79n8zg*~y*p4?!%1<X_HD)#)_n>Z`W!gqH3O~w0!$nM$L>B)>)5td>~uO%YId2te8J8$Rw+uRv;nhDY?Uc`kd0JNE`c`kMzHgHJK*94G-_OJG-'
    b'XZuunCZ?Z?d?XrSIj~9zq@XZT5<Jo+AWfuZ|!>dG9$hueq+GFBh5Xf}w%Uj+mk-065$IY>PeCgm8h3RtjofLeymI8*O^sYQOF9v{IwL)^7N4GzR}'
    b'Sb=*vQ!8IjwfV<!?hn{J2S9Z;7Uvt9))|gx2xV0Gt#{4*>f51jQl-XAgfd5{`amdc4YE^+(eAv#(h&*?PWZHbFF+Zy`AW~r>sxPqyOzdMN?_<*Sm'
    b'yEDD;28d<@~A~y7EFu2`2)ghF6$D17S|+sIMDVg*8U+#H#c69_Vf{x7KnT6g;z_*`p}CIyO-r^Y+GmM{W@Ioua1!q{O+tBV0S!e{6yty%$lcJNtA'
    b'G@>=d_HIMbp4TY%f#!!tre3b7L%CQq`GRY+eB=X-E@T+tVuDTlv+1v-GW=as?xS|De@Gj=J;S7fy*C^QWxunCEE0kGKS4U_U>U1HLUy3KCrw|#Ic'
    b'L=1d*`D?s9Xc)8zGL%FPWp@a_jo0gKh`U(il@j%ubZ}=bn!#+uv;gTj`hVSGKq3SbUc97mCTs}2>fgTS$%|a0_+$7t=#t0pKJB}~{gj!BOCYZ0i7'
    b'@vU4&D7~wBd%TeliM^^z~wBitMSaYjv?t9wEP|)Hztbg<7%Fs8W<wq9A5ghMh*cTI61ewwWy$j|&T^l54s|0;CE)WTDywZ=f3lH<X9{M2~K{^=$8'
    b'8hu!vd9(&c-s8Qr>p+FwOp{QYv)nDXiZlUk-Oo2MrqS%e+W%9FRoYk!tHhXWQG`g9-VM@tyAx4jDqL@TcZ+>p42{3_tg&Uo$bLB9Go=fV{+R@l*h'
    b'wQ8eL?~JOPWI<#iU*b4Gx<K2pVN@&uWLnG)<v;Io;^Z;szn*RQ#(i|P@g4@6CpS02VPyED*&*`a1~WQWEPDsw<h?Wi6OzIxz5dWcG`g|!C83E?+e'
    b'GX{;T5J)xxQ=bP_-MHvANGh!DW5^i3qc$s;>>-C6ZO7!$T1K%2qZJ;lrGtx7q+gypvU#Aiqf^%Sd#x9UJ~6k8)|^hcCzsi5?L%P@+D9;WlswA>x8'
    b';`6L%pc-uy%}0e_G6o~|Phz0EWUmz4R!&!5$<j-4j`jux(FVu6Zy;v-h-wlq)Xz_ATDJNI>Ig}}n{~kS<qTYHcWRaLBr<}IQ;Y8{oqH7et-P`HUL'
    b'8F<b&XeQr|mC-WpUNf9ag?-BPsI~dTPW|_$QqmqF~hgl)DQpeqx)Ker$1?61;K}B{Of}KlRXLt^h8nP)XwD%IhcaqY4ag@LdHu<~eA@4{J~;yfwR'
    b'Md6Ba+sG!&l-6yH$96dR)y5-Pp@=>Oh?kS9hkclTva_a`3gOpgEya==}5raAMC`Njkgfhnp{hko4ltIMhXnJv*75vO>UnBiER{bNJUR~{V!ervO+'
    b';tXyuhw~$=5e1}OF9PoaIlB(B}3eLW@dxCD^|*1J04P-C3U8PS42I9nH5A}QFK1(!5vmaboN)caW8Se_yZcGxTZgR9d#XM<nO{T;u02t44MC-9Wb'
    b'z%On8XGQI7n_M8j?C;h9Nyig+qmS{(ebBBQPz?{a&uo6LHk$Vx<bvR(z;NQ(l@v}#fr(*`B18=kzgB9Gsf;B>Dg&81}EJM(C5{*(UPLCO`lP$I;d'
    b'e7|xSL^Zp)PfMO);Hq=YcUbD9I7Dq9AAyN9v!Gs6YGJQSGyU?qAs`cwqU_2eke(x{79wPTf5Hs5Vp5pXzb715%g3ZU{9z*SosU;qb5-~uX{$>!u`'
    b'9pI;B5b&P)lo7wrpMmDDGVQp*1q(KG$$VyaOTD^>|eI@fb#eRBv`s#Rx=*kg;gvQ_#Jk*b_hr!6>tUDJedzoZbVW_n$y5M8=T=^{YN0XMA_BP<TR'
    b'E@^)?~muyWA$R?7VaM7_b^<rV+k7o0~P?U>)AkM@WJ#`H;bU3yG2WH#7(rVBI^HckGttO0EG9>{6_=Wc2X7Lw{4L7$S)?eg#u2n`Cw&@v_5dnWB_'
    b'zuuzSGO}%eN%8%CrTA7mMtu0sTd@3>cROyjtY`Y#LBpTZPIBEDPDgx#q07J;EuqkTCO86|Kn%?Qc>7<4jqAGMuZ_ZVxU-Z5g~<d4oU$F#0YKSpKP'
    b'Fdr$~p%@r?M5o$VmAwLizHONFz@w!Bc_5fG#57H3JE%yA?yzne#6ewod|?=URA$>T?eML*>{>ABjCsOze8qir9v=0f;5j>kZ^$#7hA`pcRCY1i*f'
    b'pOydYjNIliepgEA(&{%8dkJ35fi&*z?77cCH}<1SpItx*9XmB&3M)k$msliNS9t}O?uO0?uo#(qNsO&68fw4GVST4BY9$+vC0}f<jUs3{8oFD~t5'
    b's|tw9!W7(&>Eh3%1moaGw5Dh?=zlP&^?vPDiHEak7O=N=dPb-RZT>J85{(Akd<68jo}9n-vL#_~J|lhf+Nt4;_Mpm_*=E9vms-$T_ng1RpZl>p30'
    b'LLASKHi;&6SRdZX?%V>?!@#(zujM^=qbtZ@8s`9pwjEHm@DJ23+BGQHA1CHB|!Y#2p;6$A@5cw>A^E<nv?KX({TGAd}F0w>{SV;U@Q-}XsRkUaPA'
    b'sr|8<j7zpw|p|URZUj9{)bh(+9@6td7O-#KC;Zr+LP{CRZ2D5N%5O>toJHTLZ5hdL6Sejt<=O-Ip5f^t!HU1iE8>_O4&qjjEZ*Fy+Xwj<*?S-z76'
    b'~q4<OiZ6B>E9RR_-SLtn_#$V?O4kQ~1#Fq9iwAc5>9X4<|0o7yvgsHVaDsstJI8w>p`iBT*}?<r)1lhL2BV^h}H>PMKzXIY@eBLv5z^VR&lV4|V9'
    b'(aVTNLhe6_2}A=}8hF!y6g;-i2R7#|!3x+<HD}{>KHK7=R+Kxoq;?7vnPp`Eey-nkNyZO?uaTLk7{X@!V1wXR&a^Ip<QFGTRfnY&)k6y+x5u=g`0'
    b'_zd05JX=Jd;V{WKj%nu%3|J{J#p|_b6yfK>&&qdJxbeM_0Gx^SNTeXwu>PGE{6zp%xqDVbrrufK2ivxNzJYm6QGl3oNkGQ`A#OUaHAhJ<0c#a}a&'
    b'&5)C-)Gdmp`DWd-dBZ*;2H@cYxB((_J4!x$1xSh@Xg(OgfGAi-P!%H)a9CBgxq2k<~8*)&^Sn?{sn~go*Jxg~>;>1E9-QC!kJshkC?+ly#E|5?BX'
    b'LmqFq@?Ou;y*r_bLlQO{cxm|<&~XP54-TipD{A=D=~hLEPf0AeQZmJBuf?0moIO5y-HW|oSf8a;G#ymAta3N_YF__U_5tna?51m;2W#+N&ysmgG5'
    b'0d1F<H9gp)3+uT|5`nff_$Yvsqb*Q}g|9D!qSfvEMO27_<t(#zql{Ei9}6c&ZcO29TJE0U|?P+-@ih||h~$-uAysvr%raQVUZPgE%NIFBWoVSVkd'
    b'&wUDtSTFF;1^<lx>X8!2t)YoRV+;%AjeO&k(+0O3_?%{{-r{3da{?^{VoXnO9!=`~T)FWr34)BOpH1IUe3t+czL*!lNq<eCLaTLk)2GJ8nA1GW)j'
    b'c;ftt3aQyz|BvvhY_#NP%yczPC(vB5=2Fsa4+RvZcI+a2FyV`F~kL1~=?$Ghy~l>%J?L@G3|u{?HTuSnVlSzdhG!67++#7lHs#UZD_27&paNYHDN'
    b'anqovS&Bp%wk4;t>_O2yDc>9Eb);>Fp2aY+Eu*Gt%J$<k;T*y0jI2+l~cR@vjS_;m~$UInUS3#IGXL<maNdx_Z#~bvtfvpd#>=u18+7dEVwk7v<V'
    b'LF$_1*tyX#M@T39!?g_IRW`8mdd+50E_~DM#iS#mIVU-qa_2PAj<(pHJG$p5x$AO>Eon|aGNcT^-^x5YmT+qCJ5TmXkjDur#(zL2()4S<Tv;9qrD'
    b'}sHm|ood5&A|19vZ5(|SI5zlQZILOb}$`{=&n<lHO3Uan)Y{$bl^DX^on(8Z#=KkK()UBLVO!m<v4rK8OIkSUKuibcE_pBNC{94grd9z6Evm}GQF'
    b'12sokd133VkE))2YS#_v&6Tn~1{ZB?sW*KJ#?08>HgFR7{sAE7)h|&-ORUNq8rC?lkQ-vuY3xYA8R7!*UB<Mg4l5~?L~X4@Xh*<YRQ=o_K@}sQdi'
    b'$E|_tpj#pgDD@XnjaM)zJ-z01pT6%W&v9m*(mvp~+7MRbbF<f7=})W%M@~iN3|_hO@2oBuMfF{@@3Q#<4}^jZ;QRJv;$=hNZq8l%H+NEAE`y*4jm'
    b'tf7|aN3UW7?H<uWg8ZCShRPchPcwP=cvOD(t$3PS=p8XX<pxWqmc8nu^MC&tSV-TtuI00U~6T4L3U3@0J28=W;unxxVH!$g#44g)%Q@`UI=Ee}R|'
    b'EDxCYpOK%7Tx4DPHYW;Ml6;`d{lkca_uru)tXYpI~h=`a4n&!4qM>nMBv<h`Pauv&^G)<%`tS)1QA<u4uJKStUjk@Bz1bSpEn*3P>Qyt9)+XhRK*'
    b'~hx^Ncg%)B(#WPEmij6I5Qq}3UA@p%8edJ840q|JZP@WI(izzOOgaP?zZ_vjWWoV>B=dg#-DVI*PUT*8T#ZP}<Et7K;Mu_{+ET+z@?;KGRbCmC2-'
    b'DC6er-q8CULN?-vm7vH51g=#r5&eEDRDPJVWWY?E*ODU8W!R{%ufG1^*ll!GamNEDF3LDL#`)Z3$?t(AAJyJX(ysolBL&FabPy6%Di^+?8`fH|{1'
    b'SU>26)}M@4aH2==%k~bk_bXN$E_!Mp-gX8r<0Uz-|@}F}sBYSc5SOgNK;q%w2!_Cz;q6Sok~B!54%&A@l@Lt|uJ1qdFdF+M?zjE9fgceEHHfD;Z`'
    b'($k3Z`S+mqhIwIZqqX;+FotV=PGoKFX?0=+2w@A@mp!8o0eEDDDtwg?~de-zoFT=NczIddR#0xr_lAC4KtjFJq)AeaB)3jH}G852TNXegKNffkM{'
    b'Xkd_@sT;Zc<fN$ZJ=}^GIlK2?}MPQ-h^QLji9Og|3K}TogVBR(CNR?+PcRLB<)|f9&dOL&#j;6O;E}z6k8`c*{>pnJl=v|5emD!Sr)Ogy$wwpF7o'
    b'_y8CW;f&sVH3op0p?Jnv>s(S8Bij5bm`!_zF?jM|IhVFAYj*&(hGHVB9^SFdtHWR{r@j#)IW7Y5Y<=ZUrD^NFcHZxHbqx`blF1Lklaq##IvS1bXJ'
    b'=iEB2WZudObv8mJki;pwfd>$MQ?4g}+1RC$fq^7MSnpBGGQga8pZ#S9S8mD$lHucoH6<kmdrxL-L5NOCSjb>Wq}kEH@R~`vyg~inwDpqc9@a4Pfo'
    b'aLK7Yc9khHAlQI5~v2qlVPd*D?&HH6Q4w4RhNcAbLZb=660a8)!XPz+TF6=ZI#MdmPbtLp@jO@db+UsSxuuo7!CZ{`^lj5`wvC&xEPw`rJ7*IWfL'
    b'}!^-a4k2e0*pQ|OjMtt3}#)gVBuL7jmpg~r@yTDZ{UNWSYpU{1}8#fnIVO*v04z+I@Y`ALGHVnqG4F3`jYaKDi8M<8ot6FCW3xZSohs1rfp)lZjD'
    b'mGHQZ6!_%|M7%%kmEp5L=Q&8N)zv}$$l^-$98?rrdzg6{6HYdEN1|zC=dJH$|tZe%U@TNIqy+PZcwG^1iW|TqWUS0_gIlCkA`sBz&1XODk8@Y+5B'
    b'qRijtn}(G#yBPiB9xpW?)XST$3G7D;Ga?--aa=}SHnT_$^%zrR#D9XG(pna-<BvS3FsPa`FVVP}YmIOPe8eZFapGewUZ88E!qnH??}BHsxVHBkE('
    b'SR33xrHM|8)CPKmY9V(D)$bHa+w3HF6|FUawBe6taDv1J(-5=Nq?iSObV9Ahqgr&`b@a$123gaicH(E_BivGu|LLQZZV6%3r5X|<`t>Ke%*FVk{n'
    b')JBZf3UoLGYJIB&Tc-OXm$d8Y>!8@5uOjgxYi6Hb3+PYC>s9sme`ySGb;QJ5p2U{<ZFsz%L|{G(z=SZF}cxyF*opNJE!XUAMZYo`4UF_jEJ=n~g;'
    b'hflq8g=2lY9s!tmJ)&<L+lSK+NU(XRRLOrzl^W`zDt7GLuZo@wk#78z`t@LYlNlRe*y<Os^Q3J>zXsJ^<0QxS!gZG4_fYMN6Y8F9}>|8CUX%3i96'
    b'YnwpK)&AV@;B=JST&WA<CjehnUnrUhhRB5=%WGqS#jY}ck2ub;09a~y<PqakC_QEQpn`%ch`87H$oJ?LhGj9YYM;TPXVAotD@Dy_7Z@JJ2K{wb_S'
    b'{AE3LTHMuVE8SzMOWs8|L_&z+@Nq+?D4DJyjyr4tG?c~O-XBXp0z;B81@*i7UG(-PHS2C<zvhGRo!=W0Hu&%%;gH8nrDy9YhV^SiFAk%{xnRk>pc'
    b'1y6+Hb^LpokqEKNOb9#XyFHlhM6UFL7lC*8a__thw4G6CIRZ<vyb9l_!w=aLB=Gaz=9Ze!0k;si4e#kXTT&#HQHXs>e+q10r+68L<878~D%5UT&N'
    b'QIoY2DUs^{2XzLSgS~r;tJoap%*#2X8N1`sX%7_ilmIv-($#K$lWd<86QUGK1zG6p|p$4x5)gHYJcu!~#`JcmvqUsUVdRq@-0+)9f(v12s(zg-$V'
    b'!Z%~{e(V5)GnX*~0;%Y~7U#ql^XYDy$eA|+i$zw8N;*OotpRH}rYfS8N<=lPT3FnKAR1TrNC?@zCKb=h+ZI;yo<05uUyC+PUs-5rYT^;bvR&8zn0'
    b'pxEdDf;TlYG?H98roOsBw-->X#(K83%6**(*F#TD-L~m{weMzL<PBCsR+t@yT0cW6=v<PAODJBqhqK(y;hR<K`;b3OZzu1{8KPfp8K(Jl4ok9LY='
    b'6{+CuVNG@<hxrU)a44QXJ4Qj3yA!^1D-`Bmp`&S{4-2S;X*DE~TIUC)qd2I7n=xUWuVIh_-Z>gP3#0eo*Tm_QHqxjvX9kJDq^`E;U(_9xxP;U|@p'
    b'bf8;<2e>;uy`rZ*>Sx3<RI;Qpch(SX0i_$pKkX(ZA)+nw`_~F`(xbp4N<76a&9H3Ra9boq+?8pWs*Y8nn4~Y`W%xi~zYu{+ibwRwegC*&h`DC$v#'
    b'5G4gK!E^Bsz)CC3pQ0L;K%CV?>jCrk-L=Q-k=hN1L^=pIkS*_pF@i;Ls|nOvW~z{=FW|>*cm0?YX}XQA9F|zv1B35Z+!k?(r-^>=L@ik03-167|^'
    b'nCtDc92?}<fryxwon_p{$w$bSnpWR0tL&xILRghlN1xCq=(=Sw>Q#+$yF6jUXfisx&lz)+0k?WQ1IKiCZIvi<zNGlws&%G!7B%1v7(JfgD8jvCf!'
    b'dxYZj)Xytk;q(ylyv%=tib;XfY96@Z+we+{P@9mh~A^snF2T#rtaBuv2CnO`*Mt0|D8l|g%dxa6lRv$UnOIt?a&1?^gdxlh9B->^{$nv=OD7pl39'
    b'R%Kg_ti`b5W_(lYopxNWF=RO1}aX8BE&z$+{^xu!wht5&(Ay}@iiuNd&!O8stZU5|)xpAhhp!nSE;aR2y}udVa#+5(QTm);BkRjuF;^pQmfSN_pZ'
    b'gNUq#O0w%M39JFg2a#v^SDrR@s?RpKs=lgLpta_=EH#+7_CgI6B}q&x*Y@Jl75WwdK8G?{>Nn)5n`@<a(I9u6S~A@4{7san8|2<zW+Xdlu(0cW_8'
    b'Go~WElk|+i=?6PdCHum4w?6S=ol<jdg!8S_!;(wSi9#e!!Dt6FR4O^W3;kHmD-QNy0SxU8aKbhpGIv3q!@W+i_Z$_lpMIYDj8l!k@HfBi*lJ)q;&'
    b'HF!F=H-yz>VmG7^PU_JT?@k$wsVy{=Jl?jXeIlNLi|HM*m>@+3V-o(MB?dg^34`h2WkegIWEe_`6y*rG?=6KB|MX$D<aYaMH6-=ACrchAkx}p^B!'
    b'cR&)G59qU__l)8l0LYc)_Yh=G_*>7k(H8lk)1A_!?`^inshGq7>JSjZnymv8-^v@xeTxkaXGnr0DAzW|HWN1CpTK%wMWAWPOYvX!e?pT5CtjoEqO'
    b'usg?`d~>M^kyBAImoZ!_FwwJRmfwvzRkBFX31ABn`QDy4G!wrB$q%_+YTyXoX-C~LMINHkeCvr_$Lw-s}dPu{gR6Vx~wo})dYW4`{Dn9<&;wbFDc'
    b'=b!4pf8nu;?ovL>DY>uy<#D^nK0bOdD$f9rhZz-avay?a`7Y<uTF@9u9{~X%zH2L|{pe0>fJuYj%CTe!cO4oj0g!MR&n#+WkCOlxf?aJjw@wg+hk'
    b'xp8&vOcB9sFv4PdwD(d$Nur&8fI;DXkRr{Q`XwIM7T@a2^XPV<U{G{RQd?!ROP?io~NrUIzq)Dm~;H)w6oD(Aus&yaTSX>fzKC{(29GjiS6wD+8G'
    b'`{d?sYnG>IwP}*1s&A7%~1E<=H3_TG}@G@ebN<hcCH^c?IdCF4pTzf2#B~6q|xlu!cn*%~QAdZ~b8aJJM=GV6r^%MN9gZ?vuS2@6Q(3qXS;(+Hr$'
    b'B|c>-oE0IrHNJ*bpr`9ykMza<w-rCzGW0=!4QW5kgU=&2oCpg`vMBIw-yxaP!8xFH|&S@)ks)FMA4#cZYaN^Ifeya7ExU?W%Qf+22QWXTQ5$cpK4'
    b'8weXAwHz$I4GP>k1ipf|7o`-1ZUn(uvZuyn|a?jnAt>gl#AiuM4w;xmpPj*-r5PiyCr_9p3%vxg7#V%g^w0Uh|pDM6Ul!x{Omj{KJ)Wa|f4OjJ9w'
    b'^$bM+--y%_O>MmRlRdlOR~o8{vt@Sn*Pme>N)niikD{FET(r5w{g9V^uu&C+KZ9b&*aFge;suI>Rs((Oha!d;E0sEwX(K+IUUV0Hrqh~9MJOs5<I'
    b'AnX61={i<S!sGgf$wk|Ee?T#yG4SOCbQ*3bxqi{851ukcmI2?YZa=!lk6?^qy^Z`t<`=Pt4!rS|v#_3HV;VfuZ8{o|60#T`)&Y6n1A>$PZkV=eiV'
    b'oSQSv%y$7%SGb6zZUgoUZ$49Vq2v7QT*#oV9Ho^84#WIk1a3gUvVe2qlV_M63BQ#HzolBiFzoM3$qpqP^?J-&O;fFXYpYGrHh|(8R?5r^RLFi(;e'
    b'TzqcHX|NFhF&fj>;V5(QcNNoQN@(1GpBmIDGUkKOXJoT&ls!NA&bAP<5#a*Oz%x4M1tiN!e-nb-+|0R8VGf0y<^}=$2jtybTobg6Hj#olhmV~9%>'
    b'{#0JXI9kcBgKKFH!SbZU~MY$|9a@qbF1X?$>pLW)5eABJe_Vt&3aNgoT`+7^fCTz=Av(o#u=R=`Vlj$W#Jr3<yr%rHH*{7f)Ww8HvM_pW?O{EZ`$'
    b'CalctMzm`EqH2xMEK+-H?zN0`C?MRb&Pb%1TG4-^FI_udO4Xra=dyOtZH=b=g19oCl3$Ec>J0NccK))oGgK}yKeZ;;1Uo92(D2CmGKVuv12b2|Zx'
    b'u9IGLx^a4PK9wNu`IdvKSW1sTqN{vv5HsW}wpnvMX`4-f1p^h8gE=V&8kkABI{|Z=QRTWHD?>LDg@b$S`hlraOQ)ouy`51yFj(VZd3peMEpQ=l$d'
    b';e=U&{2#%Su@wM*3SleXnl7!%V66~+1xt&nhHMhei4mk2)_O&7lOWriKf3eY4-4S)j&`S{>d1anu12XrIMGc`a9mXXF0jog{?41}D0aoC{;EP+ye'
    b'FMW18T<%nb;SC)idw~_|E&N+^C)n^pX?0@l&<J006wPKG-LHu;DBCI^3kA>%&SO$RSfoc@ilssqyp)%n_uX`sa0Q$X<oa3N;#KZrW3h!PwDV>#Ez'
    b'j(Dj?kR_J(nRpZ@nLhyW~m(xAV6r#7b}X4Tm2)KQcz*~|v;hI4?{(2qGFEmK%E$yP|mAe^A^3;x$8));AlEko;&Gsff5mD^7@+3HU#8npw{%e&g)'
    b'9*ZuoI@B=PTS#7$KFR<D;QDZnL~w<4r8q=e%3paNL1j4*A+qh8rIFe#a_<iL)6r|fe5)z2bG2>F?3FMP`I@0kN7`*deEYCL6WDEpUa!om%kRDm>4'
    b'F3|+hQHNe-ikhU}(wN;uLlT0_-{1wx%_Kz;lOxY~Tkb8M{aRn@|+2PIU(<s#MqRxp6Jr6r*w?aO_zs?1~jIBGZ_n!9e^J?uWM-QYF5V=2&JMt#As'
    b'PZ_e}i-Cw}6Hg8(ND^S-0aZqP)#&AUO?~aCf!LskeMO~HJYwyR~A{4?fkt5gAF806Jp+c}VLZy6U$dtGeCeJa@PYefM4P-$Lo>5S#U#|(cb6Orit'
    b'E0|a?C;Mt+qRVc64SN&M=m8g+&Sr<ia<z{8>!aQ*%r!k0eP^;tQhyqu60|{B5xPX%MLXpyl7<AcX-5W`dz9Zm|veZOL%U#pzGgZ%QuM&?Sh+M#)A'
    b'6Kt|!~xLWpJ4Q>p!BD<ZHG*dmlNE$atML+}uc)EY(bY6e${%#W7UC4AD<T9`JWI;77(HkFH=z7_XEb^X#VK4LFEa^f+fM;^m4sLc8}Lvez=$92>v'
    b'%&y!;N=vM&5u|MGTubusl7TJF9yuz)yLh3ankM|IzjxU?avL2PAn`M#nhTU0J95%z4F;o4-neTHS9+?Wl$>%5_BQfuba1U$d3``_WgRD4YHWF(Jj'
    b'C{RbpUY?DQ1?x9&ru9NNsx`LUbqvQEpN4NF|J@D^zISFe_&tDj7s`!hKzaYeodGQf9YXdTmpf{yN_YoCO6~$~>+T3QCH@K9NxqSB9Yi0jjbIo4cI'
    b'qT8LEZR4;*|*imkdMc2WXJyb7T;ssVy-oaHdqmi8Kx53@e9|s9V9z3(`cJ6D)>*QbCzQ~xAdCQ}My`v$<m0VkvQO4wi{PlEXTOayJCN26L+-v9f2'
    b'`pUMP;G(OHx`Wv1Wt@AW<Ux7uyAJ@qvG8bM60?iL1<+SR&+!;B2$a0k$?@tL53K#<=w)xq%?Ka2^UG5O-jk%?2i_80}u|b50F2MMEgEf5=h+jJwP'
    b'AMYSDkWx385~I$_Jc?f<LKV?nYzMQC2xA-tw@>X&RAn{$>nq%ge^Jna&`9oO`9iqL;8hEbu_E4=#|dG7sd-AV_8jo-*iUBq_BRw6Z2L>^Z8{Dvb@'
    b'OPxDqMjV2a1|;{2+6KCV+2aN;9$j#@V*-OLJa-zW?nAU<JtFLQ>`Wx8yFJ14vYT^4U6#V!g>9hTh&p+ClXJIvGj82df*AUfd-23|cc_!7L@2B^7b'
    b'nW?guG6@<3lez-rTp1eQAmk!_h+jMlPmw%2fUY_D7?h{k&(|<C^m;6Iw09rnzyRb3lrWy7<M?HYR`Tl(SvfA{+M{2ai-QNl6)tvYh24-NO?}(pzD'
    b'R-6nSbEts0F{Y*G`=O@CSDg(G({h#$GlVw78vyLwaV1FGin!-u&Y$r*PgoikiD50m=So==rPo>0@ub3I%r`Aa}G>2|TRpkV86whdA2^|5@VZ`SY;'
    b'kKNdQ*S<{iijT;zT31p;<?6JU?^1r5=O#fCp!`G4AKjtwrnHGY2I+sY(Nfg<p)pop?l#SQVO9})bv6lfqhiA-7TWcbsZfUWi+N~`C3Q)#+BI)ir$'
    b'USh$_{*`KbHvz5LoMo;Q8-HSYD0;{CTL)*cw?2ay6g=B|~jXo;Ok-+%enRF3r-0*|rkvu@Kh_mr5^^_Q)^HJ<5m5j?MPg*!Y{)R`_g!{F$HctUS('
    b'gW*K?i?|%@<U1*n+QZd4ps}5Q9e7+)8ZidX;mi9hqB^hb^{C<~SJvLhW1F*=HDI)aNrr~;Nj2Ld+Fh!o3dZq2lVyiFWiYXkCqdJG(MCaEt1)P8$x'
    b'-aYeA|f*!?4K5!sH6A&b(;qU@y#EGjK}~_<9^B3|y`T>>S1Xre<=BHalPJ8qqPr(0sBk)G`C-eVOI3A;~ygHOS{d1Dtkeh_<K1OW|GoY?}mLd!%p'
    b'UU6~=1XDn`x6)%RK*%Pt@{O-omHkJlyAygyPD0V5Hcgz*4noI)<!p_V!2NbpqU=v3ABNzLN12a{B6SO4<P+-z3-<eif4y({|zyokqr~k4xLlni4t'
    b'xufW7)ND!4pjP_SZa$hGy5!HSPGI5PGRsmEB;DI)t9gBA+d8alSz0ElIv_eL`!7v!bnT$2z6rZ`=K(T9UE-oty^`W2`gW-?8)n%hOUPn5m17Q;nQ'
    b'oTNDqCe6LUR9!{ALedxjZxaQ1Q`waiuzJ%B*P+~%vyJ}SMsqUYCo)W!}?wpJ=ECXBa=1ynmdMFuog2NJkL@7!U^YL>)+Qn0TIico4xEP_F*XasDx'
    b'N5rYy%j^C$vW;5mke<IFK_Y`q#Y^}fdzBmm@hRCa=H7sa2cz|p&ewJR0zd!#phRR*`);~aS<BZb{Mh&S%|t}326#I5@jOa1#;Pg$_Et6p@BGPP96'
    b't?-VA0|wPzGspLMT{cLTZl2zpfpScr4>0#(l<;Zr%^gyO4bDWbw$W<>e~*OSO7YuVJGe1Fr3$lY)w*xJY4*8S1D_5{lg7{nd$0=^g%thXlosG6a4'
    b'3yZ}7a$CEQe51`4IyNKTilgs3i!_0OkTmf+Sb<jq~iY1~n;<!&D1@c*3SjrO|G~h^cFC~Kc^u32%E<0}@cS}yWqfvz<IFYM2BQP=#Q_M1jI(X_P9'
    b'(MNp4Ak(U4A*0E3TB49<!K5n1go!eKmudZTUIg$p`MTeA8P?n3!f*xbLe$KR0EamB@PTEX{DO#8Vytnglb$-aVY~PtB&s|woDfwFe${;8~LUV{-o'
    b'p3XfxWj+ktLx=dC;UM;v+$clOQOc(<|*6ARJ-T!)c(Fp1O4z&R$vQzCMBYvyTfg1~^*S3`{=Fd_{QHS|ft{t6zn`W>^J)Ge*7Y^iU8M;SQ@g_WRF'
    b'aRox)=4y4|V~^&tk=&(SX|=5hA)GmE-<)a0Sd9#CJB^S5DFXu98{zm&dCZ8XaE-`j2fkf$ck+xV*Y=@28%5KU`X%H6hTj;YD^XHNJ@jv?4!uD2ZJ'
    b'dLz!C&hVCo^xSFdN>rt2os-&`YCe=!um+5=~^<FVp9U>6o?H(9EGA?zFi#JHezf|E*2mFzcZNLOU)wviN7C7WU+43BQzv0zc8ln%*=t9`a=nq%w3'
    b'1A@X{Q7Hi{@VMfjsI1$e?EelL9_c1TO{>KnJ09)|%1_ipCzVK{0r5TGj&9}$`jHW(rPP_Sy#W83K5c=U_q!8h(yQ0l8E=N<?zPc}r$sL-Nkb9$2l'
    b'U+&V0Dzl87FS>-KqHOBcxSTfy$_Sx2Iz+VN<>9XrQnlrsVk8VGp8R3o&JX0ix7iei!rGeYaSM@#ckN(>5P3|QsttZ50`&euI@dtitsXiC;>&m_>='
    b'F*RAE&Yq^3WmD-MyTtw$)63s2m3ky5j}SJQc*SA5B7n7zmhQ5h&jtfZj+KIBRK*KwsY33?}%XZCb{E?*k2f)bg34LE=EWo*#$kB-y(ts8a?bOE3H'
    b'@7HXJB<lfUFlN*`0f35E?dhd_6)hV6x+PfVUFNia=!J1sW%CVr_MZG4WxH)yhg_89@ln(;u9*g1XJPXxEszp@OmE3X&nR<o&N%NRtZKU!p62v=&Q'
    b'Cb!<lX;zeZRbVFrs?TY$~}k$R-J&0}wo(0eKx`A;Z<qXarfzB59>4zr>G^>E|k8A+I_?69;=_qTmCOjBf$`A!7TbYhkW;G>?B%<b7d+)E(oF@~4u'
    b'KDOFZa>XzpXz2Z5WEp&6c)~id>Vjmt*MPY~$9v=sb4DF<CzXYl=`bVIQQBA^RwFLDr>nX3j(AnPLQ>2{+)9@YinDO!?hzV=4->pxz6FZh93SJ692'
    b'UM+Ga#*>q)i=neZUd$xR>xY9D}uv2Tj!il{|0~Ca($nUg%7etYZ}*HdUuJ%ZX4aY+W;#-A;nO}*?;1?xvm`Yq#r;enLB+o?4Jp>Z$aQT>O`GK%_H'
    b'w84w0Z2;%D8lw2e42D)GhbYwp7N>zI&@QXRHyR7V^@x6xvF^IA*4@bfD48uoLmIvNValQv{Mbw9o~`8<lp_j$*^+#@+cfy}oA%fE4L<51p9S=e1s'
    b'qWHvxx>SN~CNwG`SVjoId+t(Jvt}*x&pvFmk})(~d3SToQOUL2V`w1~hyS9Ul5opxV?$<;+PraVdL2N$!~J=S5Vb=nASd9k&?ip@o46}Egulymys'
    b'&P$w202vHRvSWw_0wCA_QN+Ihc2y@5~tB9Qq>MKN0UZ@C$53k`MgOgBH4@S-VT&fjBX5jsh3iJxbTJjrV&LW$kn;+S9B3&ThMgT?jDh(Gi<TV8a!'
    b')-u8F`QqBq=Ym5Lpvr+gOo6{)*3w^YRumomAY{;F~ju=#)xAVc7ize-h@br^cVyEO_1{7Xq&<3-8Hjpv*UY(0>c_RvQpqED`)L3XZxgjR8Rg(onG'
    b'^T6nP12DTy>#o{yXX<1mW9e^KZ(+ZvV<lhOYn<6VFy@b6zkX)nQ{$N@$81)MiZ&#RPpnXs#%=<UsAiNfSdz((+MXHM*-t>;D=x(Ip0@o^Z^QVmfH'
    b'MpTBgmvbTvRUUa)@2Mn`3?XN3{sRlta|6Js8p5^`1w<&hNg4+sAf?W6u6T7T`GoSvNi*wM+?J0>(yJyAZT(8g-11rNMx_Cuz}s-F!3OB2!jC(&(E'
    b')tBT7q62<9<|&+@<+LF^Bz2%H7mw@4VuQ$=oAHN5g4}o&jUz-dG^5HEyt%_~W!id|Uc>}&_=;$wD@;p09^bZY{$J%Q9~D}3`=v|uTg<KVo*(7VNi'
    b'apJfVAIgO2)mwKwMApfxLuFC~#ag(JrfQ>WgUkX>rn;@9zV~V1U@*eX=%ZLOI%6#v3K}ME(4u^aZA<-uAlO7-XC4<j<K+KL~y+-_y_!P69n+Bxoc'
    b'rtTGB$Bb!{kzj_{g+@qrvYJ0)b0-){+EKpTmAodRstY<Zh#--)Tx)hmkErIsOu3KIj<%$sUZ~il+LRmr?Eld)q9+}t8ZO~9^sT6;#;lFisz%=ByL'
    b'%pZ|+n1w+VmThE=D2dDF@HEK3X=ita51xit1m<jJVujXF)38ySRc;ou$XqNRhN0l2>&47?vmSt{lNV#Dr~qGeVVq%KEV{E9<KQyG!x*58!6>Tag9'
    b'v}qFuMMUgH#Mg)OVg<~8W_#v1sDC5x2HU}EX6z<zM_0j9Q4#T9wLXbd9yD0wEUlKHH7J8IepNYP|)degn`I-Oed-bR=mz-$f!tpbuAX-liel;iUf'
    b'_W-SR1bbvlayOQrW=KKVIh$amnrOq&J9Cm`%aq)0(g1B(&FB!H8y01|gLb3SKnUe1nP7Vy3w7~%+S0Q-jX9r{AFkJ#lmJfh1s6-Z#ZTGL5L#x+;V'
    b')$dZWXh%jig57w_i}v>N0OvDe%IM1*H-P=C1+32jT^0`cyV@OH5-gHArVPKCkmw*2WVeRyz`n+Wg}2*JNN+e@J<rK4pU6YH?%D3%Z$==%^&mI3!j'
    b'!k`at3J-m}X`eKzm{-VCR{p$Im0&5ueQhaOC%*4&M$D3wkK5xh3_dQ@U6vRaf%2dgh2gQ2^Xl`5aC<@2KWATi>uo!S$#g%qXr@}|FQc|6u!jR{P2'
    b'BwgNUz^%IU?MjOSI+YY4F1#@MTQnfyfr>hUj5v-qUz;>WlQ*)z*Xgtzpe1OPkAJ)K<Rl2#-IFb&Pi)?D4>DzuytZ$xkC0(7(J5`P@4yTd@LOZ&b<'
    b'(P>PE{zO(`lk#vTY&mMgf`sm{NI63z&VjtP{_PKKrA?HTrhqSsgFfA2?<wSVNvhfieYHUCz5?V<ATmqgY21Fyx^lz+o#?drTt-c!q;AQjQRavt_c'
    b'*>>TRi7`Pv?I9eHR*sqbpka@vaGK-4u><jR=5DAPWp-Mp76fj2XL2DL^cObrDw>a*S#gprEs&0Gyw=78ub%vpua@>mkG8d~BIMHeJ(w{rfgRB<+a'
    b'T@3{bY3|+&ad1^xRY5MFCSKu~&YBJbnb60z%434a55}r#4q32p=2<?3fAQ)6mCbchiiWFDp!44c0-m=4Az^<-#6)Q1Ezz@sGlYDnDW@+ZRF+_7Wy'
    b'V;P+Jo)=kvRfpn*|!K5s(94SSo4vDuL7JI(Wbb1S$baOJc*+ERJt&UjsIkrkfzJ$lzMGZ2Lc`_a>j88#jKd?)h-z1elE4ARa*J`L%E|WTlf=7a1z'
    b'?rP5k7Hz>sxXAQUU1<Wcr-*p@IzdmaABd97mBJ!>0*8KB0(G&9a%g!2|jwwRXS`FeO{_zllgsTF@?*wLqL9S3#w4DKRZZ*(^w?{K2ZKh0(~0v;0P'
    b'q^D!Xnt^!a+1_$1nCh#UKf6y64tM5ifNi|?l5E*OYXmp5*qg020{<8FB_3lpc3;mxWHc3-&_qrP82)K1Df3p|-a+N7}T0qWUS^SxZr6fqb2f(jnV'
    b'R@vCh#iiFAfGm9qJ7;`m?LqS6l^1B{(&Iz}C0`}b=ik)C*4VpMe|f<XhQj144xd|s+1*efL{-crj^JG3lYzi3iZQY3CQ^|&GPwhQ=7l~Q1J0N|2$'
    b'Rk_ZA3A(OZi-(N6fa(JXad6pZ{|oA!6{q;iZ29I+plQIBZ@j<vJK_8M6rdJ5GOs5$F7ziQq|ZYNruM7n}o-!8h{8PUVRJ)WA)dugTquRiqi1wP6>'
    b'BXPA*5KurY$gR<-c*a+>R4Q<+5oA-BzzwJ`zWa%@b=SQj1&E9cPZX1hN8T3I@H}J&1zt)<9^*fxp5FS=WCRxAD_mF1)0!2vppwuOV0pUlN4?Y*#X'
    b'izO02V+AdhY9#_hP7}17dBYqN)sN~4JawZXrPpfu~mXQAXk;X%q&OFV`I1&A=tWiSKrPtNSa$-VM?x@CsdLWbY(~E^J)nG(Cu5amfYccmt*d1>LG'
    b';is*M3C;N}POsY_^0x;%E4$cc?QMeWH5bC~y<+|@!QH~L+ip&QUkdu5HB=@^|^=mO*Z6Gcw#v+Kkl_pT=8sPa!+A+xq+^Y)kXf*DLN)dlYHk*Gt6'
    b'qL>w16Cuh7Nh~z)6oORaP&ffUz>%P1*-mGtv#w^m>ZKyWVbAwlwZIQc0YoTU+|+0>KnZD=ymInVyT-cHXR0EpSMSe;XKzUbk_7nj#>9>;l4aC}by'
    b'oSZ=2rx=V4)@Ne@czs1G*PP8#5O@YjYKK1?`GolS)LT@9V!9e7X{o8UkwL^GB!+9~3A?bcjb&$Ws55V}4xq^9`*ZMWOLZ@K-zNLs)Hi^Q#7f^usD'
    b'-gQ&?uC#B97j+EXtZ&HS7NDiL2mb%^__X9FQSWo$5^%8y_VmBfOZmsYQ?wIL)gJee%LwJ0awiV1JY`~^??190z-;~>+U^0avJ(pz&iYq!jqV1scO'
    b'c?vzp_PDw%J4D&cwl6noS`Z(@ad`VOyw=T9kQIH<c0}FVZ%!Ox&CPIgEgu>%I14YyS^l2>&2$r4u0!+es&H4Ofn`@<y`@bJfUkM!96T5E=FwM$gy'
    b'5w)xcx$bS0s<*L`C2IPvTOS5<lAAIC(8!i!Rcn#aM`q+TVN+YD^JBIw9&+i|u%=mJ*<1;n(JKg*^$Pf}T4*+d;~SBwe@`Za`&s*48uPq4MT$MSYy'
    b'>rVmWfN4#}JQ}n5r)~K|A<fS`*pDxM0vfeGdOJ#;3sagY!fNA2BR<ci(H3NhO@wchLI+iioT!Dn@0vdWN3hf=9{%(MR8S3C-N*ZDUNJ?%rk`1qlG'
    b'P*I`+X}KoAW^WDaf%|8d>&do{-x2W4oHCphY3+aGz0ltwC(SW(vm0`efeGx5JWOptPeuTV+nEbnOU5TGz_8JgHx2g%UM8to9tQO3-wsCG@V6_!7T'
    b'llpkoo_&PB|y(d~Y4|J*}hXIz_T8{M}`>=$e^+pr(SS+H|=~!z|g8aFK3YBmbxIY7<d0u=`LQKQFf@%-jaDd#dxHC5lhFEx#X{D#I0oZcrnw2R`b'
    b'W3XB%+?;FE?U23HOtU^USuQPZ7^0CS*=3AB2ErML5#GPQ7*b2o<>M9QAB&I`LAUOSS`e%3@kXqmHVOzi+G)bQO#kflQ{pIvORhrESd=0N%w~QlZz'
    b'oNIJ>N6AsG~BXEEe4|1doQPORF<LK2PP)X@N>Zree6c|FqvBGMn#tAqx`ou;kQ!1oXY`gWQYot*A!EZgg6iPHA+bK*Jqa-j@#dnTAJpu+&hy<125'
    b'$`RjUw)}lwH|0%Tm#?hFravd@%U&~Nk07Ze*HYq%5deR?_XVBiZ*(3rCe^-evXoV*U*aTxqArz8B`=jwy%~KjWcn-({Cck?jp7k9n%Zwjg%E&c8V'
    b'>^v;q6-#s_gHhyYL5dy~t9ZB(~_KB@B#iBr7$)pMYqeLOH8ysSsAoaV0Il+C`v~jim{B$7a6#cAqx9xdFY|AWLH%Fd~Na(fLa1OB4HV{7y&J??G%'
    b'<<>BNj;GBQzjN&W0S#F?u@~ualrg9>uPdzL36P|L^0qANv@9F$}c21E{(hLWr$1B1jLw&k>k@fQ&hdrSvhldGz^UI1a1Iq0;;FlJq=dVZHuG0BiY'
    b'5&jLRlJ0g>))4Kx6N)Ra(cu03wfa~cS*2zU7)IlKst)OvNEF555t`<bDoS?I5+;nt~H~~7{BAF0r+=ZzV`>Jf3ku`w#`wW9#rJo4s7M*ZokvW?$v'
    b'i2dkw5wyV_+_<8v@noH`6U@M+*K#d3(C!>>8A#;!Iatqy}2ip-;FpoVd{hQC<y5^}l1$o%%T<|=6@ojJ{l+3GJQU?)!2$9Xx!LsJGQ5AZpyvM}mo'
    b'2`%3yKBD@_=mf=%rVuWau5imWsXW<g03x8II^{GSNn}7evq8Ih)lui{qM6}_CC(K}<#*fY-MaSLkoo4aPIoBewqlt4LVI(PNeiepb}L@vD=~S~R5'
    b'c}y1STa=u#)<8C&B|{SpRU5*+`7qoDzVe+04S3e51}u_i!I_Zwlcp`y$iikk}3hsOWOwWU`}?-}3;skzB}<>xq%8oJh3SV*HO5GtO|=e(9leqh$P'
    b'bISN9KE0Ye~MPA_>dzdu4TfmW%c!a$d_QlMrqb=d}xdq-fBuB^CVQVp6dNTjg<aOo7DuHZU%o9L%^+M1O@EziRlu2TgWO(>rCiy-6|I*zD=@F2j('
    b'G!f2QN8imDV4oeyks-oBU9L;oD5)pmiO%7066~r$rmq(J=I-@&yzxU=FoN{@&iN=D=}`{fhzFR_7)`ee!R~x;yP`RsNzv^Wj+4tSOzFlO{Nq>n+C'
    b'%;>0Ta*&tn&S^<^uCz=~ugq}-&_YT|9eVdc`6+;Mz%3sWtT`9BN-x-5?jY#U0H0ysabUKU;LOLKmuM@<Jm8q4W12^i{q*GHN!SR15eo26FsChEo?'
    b'=>q#dJ%L%xIgfm5x;V78ZG&#Pmn|UP>Qxq@NTc_7n=&{~iEMm{Op-I|WI~WCTdfE#WS7r#`azkl#}x28%`#+RPC>1n)8I-X&HN=l1^D$Xq{53JA('
    b'SbZ3WB+wXRZO@di^JA_RdZ}+)HLLrI>@WZNWm{-D&bJvFsO%<{~>?Z)DiGEgbs-Vfb)pGsY0|3jl{i@+w>#_B<k4|Fx$#Ttd=yxBFiyy@NqcD*tO'
    b'%IP%!<(HGrs|9K1aJhGG=9mX3T`*cCK@2|%^J4?dc1g_9s{h!m-7UF930S(-)uk2G|8kh0^Mx<9{Vyv2?S?IVLV0Hw6zMeS1OFjNF&tsuN1fufRt'
    b'yKDhef7iPnceuTL&76(*|HUwg`k!MXE@sHjfD?t_UUi6LAadVL)6r4@-}`#Y~<P={~boJ7%ip&otjHRJznyCYJ~**i+WDIj!_?euxNp5ne~Hlis>'
    b'5zXk3KU40=xlTcah>A#R+9<K~P+8Tgg9&7M6}Pq5+)AqOqv?9Ln|u5pjWx^_VgX(xrw?V4CM53f4V#}CE`NPhV#sexRNF<{Jzo*F?Vo#_Uz7XPu*'
    b'4hr&5V_MzpaI<Olcr`dAnG>I!i9*rYTg$^%<t83KQ>8$gBOdk;dz0=!7N?sMS_VGh$SPmt|0iP#=p&Gdg4D&}dXt-}HD^%*2^$|jLN%Rfao(sSz5'
    b'aYCq4idhZax6X?iyCDYT6~D=Yd!qQwXK=Y8?t-ovXluZ(<sb%~n57&f`S>=KHYU1veSzgd33AoM=9IXO*C2xw61PaoDW!amc@zUKCFg`mWOg6aOS'
    b'VxAu9#_JGPJ9|5lyHW=f*;Y>FA=4%SKNq5Fzc+d;&JB45Yq9FS+qiaZkYW8KI+I7aK2yR9RZo9Ylb1S-~n0(P0tH_gjLLqDX(s8Fec&&Mz!;+t#K'
    b'9PqDzi{+xc@RYq(rM<03<D;KL_N1x;8bxli#mG^NhTSA9*UXs)HxCY+Q1R(!Nqqr_2fvAE78a+s2d~*`)u7kj9QVx^m=&-0P{8J?zwj4fKIvBi=A'
    b'XWAJ=#?v(wE6Z<Hmc!i}#|ThqkLgdEnRv|ENy(0qCs^aK04YK`aVFSKzptVE>p4Z<9hLn!gUqA!3$f%-$#eVB0`&A50=vByjY#{ccWN$O-9fTXGT'
    b'Oy-Zi^QGPI7aRJS)hpFdg6c?Hv{Rn+n}h)>SIWO$k#|{&g{unM$Pp0=Cf0co+-L4!OvIxPkpVo42)ze3&4%Q=zp5K8{3cHpP_iIV-Ty&lKbx&INm'
    b'?0G_Lt1sbquVXFuNLmJ;35o92T$v<paji(>x?iPFQu??JS+zZu;IiM;m8Nr@F-FM=V7GQfa!6%*`f_52^wq3R^mds}yr&wgy(!dhG2Dpp2%u<up;'
    b')eaH7(90k1<Y!PjWA|&y`N|6DJ?#-r0PgtvVe@l9PPxDa4P}bD+V`4pcKB-(2PBv;lR#cSpbdZcvWz}pJFpJV!BeNlSV1sB7S&n%1YnE4n-cJ!xU'
    b'&5m6h*SGz&#b=+vMrmJ2jU)S|1(4j=novq!Ax4bnxOe)v^5^%(}f5^;cvJi6QRoUorc97>90U{wwH7L2t)AWqU%!DfEx6|3y+|%`1gb1`h%X%oXq'
    b'1~l(;TizOvXf_^60M20NZxv`vf9MxI>$w~+qE3W<%c9DL(*Fa3)E{{@5eqnLLIX;sewD1vDrMPAfxS+NB(@Vdz#&eiTeqPG<L3l8?>MFpD|;7&Og'
    b'C@@nPaJS@f;_0=ON0^_~b1*_1KSa3dt81~hWOl3lK-lLxTZdskT6X=TpiQstkk=BtJ3shUu6)p=L!x{r`3*`~m8CL+0PKq{a!rb`IkXa|dvWbPQE'
    b'O6-w$pEWpU3Oqx!%Qye?GiP__#)ajbG$}ZE8_4)}P8j#Q?C7S+hwl4PvF0&(uD(_Mk<``-iX(I<qA~zr;)QtY2&&`)6ER5nF>8B;5K~Es6pQk!1F'
    b'9ka!W1yTRzg^cmQ^&RjlkU5V(=))r>?cL&^Aq(Dj&VlEqRp{8GrAVsD-+vU<2xS_P#vF4r-Jw7{#avAdJp#OhL+OO3=h@JeS0RpH&LeaL*f)qreu'
    b'omXBQDwkcB5-n>IEJ+2VJmi?&8SmY*g+7huG=HFAvZ#P6i%$>s>Xw8oS^vF;@eF$JPKOmpaG>R&jq#SOk0at5B|rCl%YZ9`g_bs#tt9^3Un*sv{^'
    b'(3R%^hhJWTuoqjs+&mQ#uol<Dz7`=iSiYu0DnujxE^r3>lNF0WJ|B-S(iv1{Vy24|*761^Oz_qLD4p}W37j6Zg$wNwP^z0Uu5R*?K6r^TzcxZeR3'
    b'Lq{Al#g18f=$&K53>8a9!SM|XrrTYWw6rnLP;7*CoFsZ|(ZI5j;^&!VKJeRvk(^odm`@zIRs*Xnoo|4>yUBzd`sDI&J|O-2IOv5aHU}&jN5Xkrpk'
    b'U#WM5$PP)r#P6ilTci#Qu#VK>LZ^yr)7bo7R3aW#lb#Y$bnP&n{qqIIbVi@I?X`dv<XnpMwACByV9nxTs4)wC!jVygH5`n*JcFs#$pDCoBreES)~'
    b'mE;l~9d5G|2i%Kce5Md<(Xx&ievKM9-;E+IFsU(4f#6rMPhE_hu2q$jkg>zB_QtAEiGzK<0J=Aj!lflBgR(01490v@$Rp$=;=UVQhu!Q#3<MKof8'
    b')DN>%6yTyI34+CYR?R{!+Cf(DD!1OQ4?qbJ?38h68u+y5)2bSvO$aJue4gUO<x;k9|~9YnK@M)-)e-CYv(iM&>?FNH&`B?UsYd@_nSeWyzLndVcH'
    b'^S!__0#{ANQh<5ZY}qm7URkk}Fd@eqSvt8iUrd!9*y`)Lo0yt&HVms?RND7WxSr52=>xGaY<w(!EAN?Xhk$9EZAf|A~=%)BAp964pq7INcO>ps};'
    b'l+1zfN$CKFz8R;RXo@5P5RAy?O7%-SL}m!y^J02!DplaEEL=ffvj!O?gr%!8=SOR9`Flj`I-2J6*u1Wc>0F_jkz6>xgFp`Y79=W+z8B2ZfqgPdFs'
    b'+b11q^|3P5$(*_<lML5(mTBQXSV<0y&^;#!7G4Q$Uy;_f6RMd5|$>vYK=@db4?h(O*O?TrtuhRW&K$bI%w=H@)rOCS0M-pp)vZQb_|<MFH4NuPI4'
    b'wQsMTH%PLE@x^=ATjlL}9d&~{qntTgT)}sJI4z;t~2(hmI5SzpL$;+W5!FW>=U5e~{CIecBMK?Oq1HL+#jp&@0u#9XV7MI8gd#r!0O+i>w7g+&jn'
    b'kX^spY!3)8QfhJ<wJ-9l;L<o&5TEHsr^DVr+|Z5dYEq~IobjVhpOgf&vQRdYJ?-AHYev(uR<1>G>@OTb~?(SGEf(hpB))}1QWlF1CbSREb!W)sE&'
    b'v^DG<SRbJw=0k_+ft8azf54VcEL>;QXsW!<W$i!?g&3HwwnK4+?hFh;BaY;x+ZYGe_3&3Iqm`3@j8@g0eD;M@2GsJ_q!cc_Hf*Rod<cI)dM*~5uY'
    b'ff+WTC-ZIw673)%!`)F>@7(fG5{7_HTwG01@@PuCT}@ClfRR(uwZK2w-gU76vmnmceq##)u4$BdZrZq=o8(SNwI`aBSTRH6R1Mn1ixT0&WU4t?L@'
    b'X|e+!ma4gAh6U*~|A*0b_fO2UMLDr^+EB3p4dAnel(iEZ-EA@@*W{C+f3;LLa@hO<;Ho{F|}RWbhFAU=EGd?=>DDkXPFNh@6p{_+ta+bhiuxE0EP'
    b'hHZ~<fj+t?JZYeFS+MO|y{yV%vBvioVdX6PHUvA<tKxMd6j1YfLiZ!)o%(;busE2%ma7kzc1Vx%#_5zsf7u^X@(2fU^h17X`L~S@yAltG*JkoTb-'
    b'!F}WTj}4lgXRSM4wJ0E)w{AaFa(fAlW(RCx5a1B%pZO}0@Y}8-yxs#SOo;A*tiKjeTf0^3<sqMgs$Vl=sa1ele)JWQNzerD9a6vSa1{UVGZvvg_D'
    b'm+J=nlI?tzvn_%H$5Y2oEd$wEfXp|W2NSr%Wq8Flx@6#f>u0O}ia%~yhv@9)oUxdNSUkp|#bLj1?k8PMz8$v<RDS_~3q!1;enTBWsuM>+hM(qy?N'
    b'`bc=pv3c)wO}lh-A}1>b=&M{*SqUtGF!41DZHekw3>w)AsRy^j*Ylb25V{g#nRAlsoR(*K^@KyOJ9Ej{7(-LC7Mm#1nnN)IoqqBFbWNmY0%%Ix#u'
    b'j|=U8qN%4iapuu%&(5X2vc1uvu2nLw6HXxe2`${7{Isc?aUMP7iEV?9IwkUQKNsbdngt-vGUmDGmwqlF<W|L$TZtjH4`|a;BIX6`mVufmL{6>=|@'
    b'dsYl&DItDq&gE1J5XX1xss(EaRTT8bfHi4Q!^tI3JwN-Dd$~C9hwaK8{`hoOzjDeyFzZgkwd?wzB`{GvvwN;5^%RQ7#tt*jX%?PFd7$S-z^kSP(t'
    b'(4D8P@JF7R*C>9^Q&&}9X^d|uIz~5{baBNHw%WIa~&Jyh0s7%zMc(nWFRb=x2^S2Zl9&90O%<~TvU`r0J&ErH}5^Q7vI&}0c~A>?bC>SMRf3k6?7'
    b'L8(Eof)OS#$mA0fjw2DbvR#NV@bA8Iu~r|3mB_@Aa#^o494$9mah79%3$^@a7m{wWN7AI<sr*Oea#!5^Z$z{;=tOSpo*Wv6NV-zX%~ltO1&1dpZ7'
    b'Hb+n7o!c>yJU7&GF~8~nW#6n}Pa@|wMg}&96Fw@%`U<6;$U4@1Em)A7ki&q)kN`2T!+2KD_uFV3k%REt1-LeC%T2WgF`>_!b{C`5)pZVXq%*3-*B'
    b'4v}_3A>1`*4=NmnLXVR3Cq!jws89ieZX$kynrrb)*mplaq|{BQdTH`T`Oico`71zyyBmiY;7)u*wD6XwBr!buGnB_HApGmLiZzmCIWr!W=t%gSOA'
    b'}f^`e<>rF7t*!kk7+-kuW;@gw7;J;rX7TFgT2Tt6-)6IDzS~yL@bwYa?!|V?@h=mJ#@TrK1J{|h9I+kQ8(~x2+x40Rxs`v^O+b@H^cuXV0K3K19s'
    b'-y*6sJQ;kNVV!k>N)Ftfh^Gx7rhmesYSnu#S-YSfcAjP39gfsaoPc<halQ6A)mU#MI;eh3O^99heTo{z=<V+fm0*ttulv#!AHp-idX=47W*i5fqg'
    b'KhwXRDtUDw#>^ng|t3#$9D9Twy8>8`(uU9Jgy`tlyGz%kd*wTuk9r&+Yg{;FD#fT1`G=IswcKqj6mi^G0fM4anLEKI^=l4CmMUmD<qCHuS)l5g&@'
    b'7%m+kD7HIo;Lt{0c6BLXW@|EJxU5(tjtC;cKF`ae@iG?T`w_)=eqkwbc|zDzsQ7e|8B3}YFpS^=YMwl^wz~%x>tg86quLG{Ry?|&?0jfU1FXXH#A'
    b'6RjfLK~WLzN3F69yl6=hou>ReQf|cW8Fe4I%|$p^j{)g8M(JIimn(^9VcfpSu>B^D6R2J7?Qo#)`(^rEbc)P_SGkVhtsolgoz-Dky*e8D2fTNjf3'
    b';q_$6l&W?a7Ghoyt-cY3q12!~X0?vwauD~~Zk2~i263%Zd+8s_yP`m+m9ld#5Qm&>cH=(t)p{6;<p=(vJ46g$|`WP<y=(fx#2$1c@c@H^Kxbb!hp'
    b'^s!e$rvI}GG*L;#Htt}Nq~p2@Z0sm`Gw#Z*{HI7ga~ZB`@Nq5wF0R6l|t-TKL=&uTW#cLDU`y&2Uz-n>c3)Mt*hCQtTs((@Y4&~c#EP%5u15<NU?'
    b'|z#-(F2Wn<xF(aCwDCn~`0Or&8Y=Or^<1`?Sv#Ql1RuQTJrW(%dJkaSLx-$+AVU4#R7_v}Z^D@Hc7tSm=W4wE0+uj^cAR|qF26-SnnVv;V560)Qj'
    b'b7zsPkD`yspI>OpUyl&xf}~7^ESzc)OH&iNU8Ez`aQGd$y`JzRyA4~Td>FuvDi~mtf0#o-;tTS);5J|$;EAsmD6DeEsMIiq=)EDq-|tsz6OS@(Gz'
    b'MNvn(JaiImk;5ap~tf3KkbLkEQ;sv_`zpJ*X!qHvfk-uM?=^>HSa!3RWoTfYOtJZtnSjtkdzM+c$9$E%lwx@6oR}?vTBjDjl>0D}_Wj5oMpYp1~+'
    b'Ym^jog@KP$u;#BIpb9w%fC!bGn8WH1aqjCOX3@4}GT5Zl!lBHYqv-(H>5lq!nu&h8|%ZJ7X-VP3(h@ZykHozOGV|(N#TDg;XUd9wUE6mZ%^w&3O2'
    b';72XqRtOwtM$~d2~Y4xhCLFa@;7C>f+K0kPZ!Q`^!wNXC748#TH93GB)c${i4~W~N>_~+N!e2Uv1(DG)^e5mbFoA@Zc~c`yYKV137)!4*Dm=?ktH'
    b'l~Kz5!6LH9$lYQ(JWVQNA0?f@1CK?Ea|w=Uv}z`8gN@azw+3BkA1GcN)mWdIZz=3MGW#dAkeC-rI-&OLl9uNq~<<NH>U|C%vLMT(NPqf!4=y<9J#'
    b'HL5Bsm|pId-)-03Uh7^R6en%7rdt{iGa`p^KLQ?^f|PXJvbOi3b5Oqx3Xt`jhZDyL`|0SC=z>srl|w+V=zHiw%$h};Cu2_{YC597T-X~`+XVMz72'
    b'(f4WL!k&)IO$`qM-e7SD|~n2)Lt3sTuzI{uoe?e7p1czG8erD*Gyf)DIjRW9$QVP)yu9OHP$MqnNXpSeUZ(Suib-f&_K~Y-H90@px%T0IA%?TF&2'
    b'if}lo-W|mxhF=kIeQKg5ZQV6$)m)l4p*J31o)`T~i8T4mKtLx&rbO1qNt;`tVHP?d#iwUeykyuB9#U|evovHg}e~NcU@$*=<n?6;-hGI##wJ;SPW'
    b'YUj3z_f{VxRcTRHX1_uDg7Rv!x~yU-JsY%QLH8r`0za2Fo7BSU5r_Jw39Xtz3DO`5549gqt-)~)GtDoCbAS>8%O?1Df1h8%hSquo;8gBHBaJ!Qk('
    b'$WSt4#EEJG2aJ^iUUiwLBJe5ShG*LHN=!P17~N7;+~%w<M)CB@QOJTmBXmkcC}8FzIhjGBpL461IGec1Gam7G)<dh!@S7^t~~PO=fnWVIx?JJ}2a'
    b'z@YvHg#Ju7pF~~o&WnppOXYo(^!`;kY^jqZq0$kbCJ&X!UvqM#)Ah8m1+U^h{o-aqEwuhGeUgITw*#aX`|K9FIX}Vx3mtxZ%8`k+I%2KYMzRav-o'
    b'&KS&!^+};0HW5qnH5PwtXotkaEHa2EuhnK5A)Wh*jFeMC6SJcW2_v9&eS7&{*;|dsEF=6UiP6DjEp47}*U|NR-kc6{Dm^^ob&m&08s5t$P{&CMHr'
    b'QAI%txI!KW9r8!bwoXt^znPP3Vpyg}SzNhcsl?}fOfdM06dJT)1#4)GitOoX@p!vBXEfxR(me0KXSH_o~00HOZ1L(iS0ssI2Q$8Qo6c;-%0{{R30'
    b'0dcD'
)


def check():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    # Only integer rate and admission proposals are stored.
    buf = memoryview(lzma.decompress(base64.b85decode(PACKED)))
    grid = census()
    q = F(1, 2)
    for j, (number, width) in enumerate(PARAMETERS):
        length = 4*102*(width+1)
        data = np.frombuffer(buf[:length], dtype='<u4').astype(np.int64)
        buf = buf[length:]
        rates, policy = data[:102], data[102:].reshape(102, width)
        p = F(number)
        assert 0 < p < q
        if j == 0:
            work = grid
        if j == 10:
            assert q == F(2109, 5000)
            work = split_grid(grid, reference)
        if j == 15:
            assert q == F(21079, 50000)
            work = four_classes(grid, reference)
        assert work[-1].shape == (8, width, 32)
        assert not policy[:, 0].any()
        if width == 2048:
            assert not policy[:, 1024].any()
        mass, slack = verify_link(p, q, rates, policy, work)
        assert mass > F(1, 10**8) and slack > F(1, 10**8)
        if j == 9:
            reference = rates
        q = p
    assert len(buf) == 0
    print(json.dumps({"interval": [str(lower_bound()), str(q)]}))


if __name__ == "__main__":
    check()
