#!/usr/bin/env python3
r"""
Standalone, catalogue-free, pure-stdlib verifier for:
  "Stanley's Pure O-Sequence Conjecture for All Finite Rank-Five Matroids"

Audits every finite computational certificate and tests every structural lemma
of both halves of the rank-5 dichotomy (zero external data files, zero Mayhew-Royle
catalogue dependency, zero AST Assert nodes):

  PART I — Case 1 (Avoiding-Basis Fixed-Basis Characterization):
    [CHECK 1] Complete rank-5 triple census (all 1,2,4,9,23,68 simple rank-3
              geometries on 3..8 points -> 15,314 marked dual frames -> 1,772
              ordered positive-rank records; unique obstruction R_8 with 28 frames).
    [CHECK 2] Catalogue-free rank-5 short-support quadruple census via rank-4
              dual hyperplane decomposition (all 70 size-7 and 25 size-6 loopless
              rank-3 hyperplanes -> modular cuts -> 141,459 ordered records,
              50 inherited R_8 failures, 0 new failures).

  PART II — Case 2 (Saturated Core Class S_5 via Nested Colex Ideals):
    [CHECK 3] Exact cogirth >= 6 certificate for S_5: 0 all-high-incidence
              5-vertex graphs, 0 partition-array solutions for |W|=4 (20 nodes)
              and |W|=5 (18,158 nodes), plus positive controls on PG(4,2)\L
              (|W|=16 and |W|=14) validating the array constraints.
    [CHECK 4] Macaulay arithmetic (superadditivity and capped inequality),
              Phi_v^{(j)} subadditivity checks, and direct verification of the
              simple rank-4/5 line-defect identity on concrete matroids.
    [CHECK 5] Universal cogirth sign bound, sharpness controls, and Rank-4 Lemma
              checks (direct sums of parallel classes, U_{2,3}+U_{2,B+2} parallel
              extensions, and coloop-in-simplification splits).
    [CHECK 6] Exhaustive audit of ALL 1,278 labelled simple rank-preserving
              1-point extensions R_8+e (modular cuts of R_8): binary projection
              table on all 28 pairs, rank comparison r_K >= r_{K_bin},
              uncollapsed-pair triple bound L' <= L + (u - u'),
              base sign bounds g_3(K) >= 1 and g_3(K\q) >= 0, >= 5 simple classes,
              and initial coloop-case cogirth >= 3 on M_6. (Persistence in larger
              spanning extensions is proved analytically in the paper.)
    [CHECK 7] Triangle splitting, explicit closure-preserving injective circuit
              matching D |-> C, and Quintic O-Sequence Theorem stress suite on
              non-binary GF(4) extensions of R_8 (with U_{2,4} and S_8 minors),
              a provably non-representable 10-element extension R8_NonRep_10
              (modular cut + principal line extension), a Vamós V_8 rank-4/lift
              control, and 40 triangle-containing 9-point extensions R_8+e.
    [CHECK 8] Nested colex lift (Lemma 8.1) checks on PG(4,q) (q=2,3,4,5,8),
              the full 370-flat lattice of PG(4,2)\L, and an explicit monomial
              pure order ideal check on an asymmetric parallel extension of U_{5,11}.
    [CHECK 9] End-to-end explicit monomial-ideal audit of Theorem 2.2,
              Proposition 2.3, and the single-pass Case 1 descending-lexicographic
              rule (zero backtracking): all 229 corank-2 isomorphism classes
              (n <= 9), R_8 and R_8+free-point basis controls, and 70 rank-signature-
              distinct rank-5 matroids (building full P*(F) and D_S explicitly).

All checks raise RuntimeError on failure; deterministic under -I -B and -O.
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb
import random


def check(cond, msg):
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILURE: {msg}")


def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x -= b


def pop(x):
    return x.bit_count()


def h_from_f(f):
    r = len(f) - 1
    return tuple(
        sum(((-1) ** (j - i)) * comb(r - i, j - i) * f[i] for i in range(j + 1))
        for j in range(r + 1)
    )


def uvec(f, ell=1):
    r = len(f) - 1
    return [
        sum(((-1) ** (j - i)) * comb(r + ell - i, j - i) * f[i] for i in range(j + 1))
        for j in range(r + 1)
    ]


def mac(a, d):
    check(isinstance(a, int) and not isinstance(a, bool) and a >= 0 and d >= 1, f"invalid mac({a},{d})")
    if a == 0:
        return 0
    ans = 0
    rem = a
    for i in range(d, 0, -1):
        if rem == 0:
            break
        lo, hi = i, i + 1
        while comb(hi, i) <= rem:
            hi *= 2
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if comb(mid, i) <= rem:
                lo = mid
            else:
                hi = mid
        rem -= comb(lo, i)
        ans += comb(lo + 1, i + 1)
    check(rem == 0, f"macaulay remainder nonzero for mac({a},{d})")
    return ans


def is_o_seq(seq):
    if not seq or seq[0] != 1:
        return False
    for x in seq:
        if x < 0:
            return False
    for j in range(1, len(seq) - 1):
        if seq[j + 1] > mac(seq[j], j):
            return False
    return True


def clip_top(seq):
    return list(seq[:-1]) + [max(0, seq[-1])]


def poly_mul(a, b):
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            res[i + j] += x * y
    return res


def rk_gf2(vecs):
    basis = []
    for v in vecs:
        x = v
        for b in basis:
            if (x ^ b) < x:
                x ^= b
        if x:
            basis.append(x)
            basis.sort(reverse=True)
    return len(basis)


# =============================================================================
# PART I: Case 1 — Fixed-Basis Characterization (Triples & Catalogue-Free Quads)
# =============================================================================

@lru_cache(None)
def powers(n, d):
    if n == 1:
        return ((d,),)
    return tuple((i,) + m for i in range(d + 1) for m in powers(n - 1, d - i))


@lru_cache(maxsize=20000)
def divisors(m):
    return frozenset(product(*(range(x + 1) for x in m)))


def layers(ideal, d):
    c = Counter(map(sum, ideal))
    return tuple(c[j] for j in range(d + 1))


def close_tops(tops):
    return frozenset().union(*(divisors(m) for m in tops))


def families(h, candidates):
    d = len(h) - 1
    for top in combinations(candidates, h[-1]):
        ideal = close_tops(top)
        if layers(ideal, d) == h:
            yield ideal


def incidences(paths):
    used = shared = 0
    for p in paths:
        shared |= used & p
        used |= p
    base = tuple(1 + pop(p & (used ^ shared)) for p in paths)
    return base, shared


def restrictions(S, base, deg, nodes):
    tests = []
    for k in range(1, len(S)):
        for pos in combinations(range(len(S)), k):
            T = tuple(S[i] for i in pos)
            lo, h = nodes[T]
            delta = tuple(v - base[i] for v, i in zip(lo, pos))
            if sum(delta) <= deg:
                tests.append((T, pos, delta, h))
    return tests


def compatible(m, tests, ideals, only_live=False):
    for T, pos, gap, h in tests:
        off = tuple(m[i] - v for i, v in zip(pos, gap))
        if min(off) >= 0:
            if h is None or (not only_live and off not in ideals[T]):
                return False
    return True


def point_signatures(n, lines):
    return tuple(tuple(sorted(pop(b) for b in lines if b & (1 << v))) for v in range(n))


def collinear_triples(lines):
    return frozenset(
        sum(1 << i for i in t) for b in lines for t in combinations(bits(b), 3)
    )


def isomorphic_points(sig, triples, other_sig, other_triples):
    if Counter(sig) != Counter(other_sig):
        return False
    choices = [tuple(j for j, s in enumerate(other_sig) if s == a) for a in sig]
    order = sorted(range(len(sig)), key=lambda i: len(choices[i]))
    assigned = []

    def visit(k, used):
        if k == len(sig):
            return True
        i = order[k]
        for j in choices[i]:
            if used & (1 << j):
                continue
            if all(
                (((1 << i) | (1 << a) | (1 << b)) in triples)
                == (((1 << j) | (1 << c) | (1 << d)) in other_triples)
                for (a, c), (b, d) in combinations(assigned, 2)
            ):
                assigned.append((i, j))
                if visit(k + 1, used | (1 << j)):
                    return True
                assigned.pop()
        return False

    return visit(0, 0)


def simple_planes():
    levels = {3: [()]}
    for n in range(3, 8):
        buckets = {}
        for lines in levels[n]:
            all_lines = list(lines)
            all_lines += [
                p
                for u, v in combinations(range(n), 2)
                for p in [(1 << u) | (1 << v)]
                if not any((a & p) == p for a in lines)
            ]

            def extensions(start, used, picked):
                yield (
                    tuple(a for a in lines if a not in picked)
                    + tuple(a | (1 << n) for a in picked)
                )
                for i in range(start, len(all_lines)):
                    a = all_lines[i]
                    if not a & used:
                        yield from extensions(i + 1, used | a, picked + (a,))

            for new in extensions(0, 0, ()):
                sig = point_signatures(n + 1, new)
                triples = collinear_triples(new)
                bucket = buckets.setdefault(tuple(sorted(sig)), [])
                if not any(
                    isomorphic_points(sig, triples, osig, ot) for _, osig, ot in bucket
                ):
                    bucket.append((tuple(sorted(new)), sig, triples))
        levels[n + 1] = [a for bucket in buckets.values() for a, _, _ in bucket]
    return levels


def compositions(total, n):
    if n == 1:
        yield (total,)
    else:
        for i in range(1, total - n + 2):
            for a in compositions(total - i, n - 1):
                yield (i,) + a


def dual_plane_rank(mask, lines):
    n = pop(mask)
    if n <= 2:
        return n
    return 2 if any((mask & b) == mask for b in lines) else 3


STRATA3 = tuple(s for k in (1, 2, 3) for s in combinations(range(3), k))
STRATA4 = tuple(s for k in range(1, 5) for s in combinations(range(4), k))
BAD3 = (
    ((5,), None),
    ((5,), None),
    ((5,), None),
    ((2, 2), None),
    ((2, 2), None),
    ((2, 2), None),
    ((1, 1, 1), (1, 3, 2)),
)


def permutation_plan(sets, p):
    index = {t: i for i, t in enumerate(sets)}
    plan = []
    for s in sets:
        ids = tuple(p[i] for i in s)
        t = tuple(sorted(ids))
        plan.append((index[t], tuple(t.index(a) for a in ids)))
    return tuple(plan)


@lru_cache(10000)
def permute_base(entry, indices):
    b, h = entry
    return tuple(b[i] for i in indices), h


def transport_record(rec, plan):
    return tuple(permute_base(rec[j], perm) for j, perm in plan)


@lru_cache(4000)
def sorted_plans(weights):
    k = len(weights)
    sets = STRATA3 if k == 3 else STRATA4
    return tuple(
        permutation_plan(sets, p)
        for p in permutations(range(k))
        if tuple(weights[i] for i in p) == tuple(sorted(weights))
    )


def projected_record(nodes, T):
    return tuple(
        nodes[tuple(T[i] for i in u)]
        for k in range(1, len(T) + 1)
        for u in combinations(range(len(T)), k)
    )


@lru_cache(15000)
def small_face(rec, k):
    return greedy_face(rec, k)


def greedy_face(rec, k):
    sets = {2: STRATA3[:2] + ((0, 1),), 3: STRATA3, 4: STRATA4}[k]
    nodes = dict(zip(sets, rec))
    S = sets[-1]
    b, h = nodes[S]
    if h is None:
        return frozenset()
    if len(h) == 1:
        return frozenset({(0,) * k})
    ideals = {}
    for T in sets[:-1]:
        if nodes[T][1] is None:
            continue
        value = small_face(projected_record(nodes, T), len(T))
        if value is None:
            return None
        ideals[T] = value
    d = len(h) - 1
    tests = restrictions(S, b, d, nodes)
    opts = [m for m in reversed(powers(k, d)) if compatible(m, tests, ideals)]
    return next(families(h, opts), None)


def triple_nodes(lines, pts, dual_basis):
    B = dual_basis
    bmask = sum(1 << x for x in B)
    paths = tuple(
        sum(
            1 << j
            for j, x in enumerate(pts)
            if x >= 0 and dual_plane_rank((bmask ^ (1 << b)) | (1 << x), lines) == 3
        )
        for b in B
    )
    nodes = {}
    for k in (1, 2, 3):
        for S in combinations(range(3), k):
            base, sh = incidences(tuple(paths[i] for i in S))
            common = bmask ^ sum(1 << B[i] for i in S)
            shared = tuple(1 << pts[j] for j in bits(sh))
            span = common
            for p in shared:
                span |= p
            h = None
            if dual_plane_rank(span, lines) == 3:
                d = len(shared) - k
                f = [0] * (d + 1)
                for z in range(d + 1):
                    for comp in combinations(shared, len(shared) - z):
                        sp = common
                        for p in comp:
                            sp |= p
                        if dual_plane_rank(sp, lines) == 3:
                            f[z] += 1
                h = h_from_f(f)
            nodes[S] = base, h
    return nodes, paths


@lru_cache(None)
def local_triple(record):
    nodes = dict(zip(STRATA3, record))
    S = (0, 1, 2)
    base, h = nodes[S]
    if h is None:
        return "live"
    pairs = [T for T in STRATA3 if len(T) == 2 and nodes[T][1] is not None]
    choices = []
    for T in pairs:
        b, ht = nodes[T]
        d = len(ht) - 1
        tests = restrictions(T, b, d, nodes)
        ys = [m for m in powers(2, d) if compatible(m, tests, {})]
        choices.append(tuple(families(ht, ys)))
    check(all(choices), "dead pair has no admissible fibre")
    tests = restrictions(S, base, len(h) - 1, nodes)
    for chosen in product(*choices):
        ideals = dict(zip(pairs, chosen))
        ys = [m for m in powers(3, len(h) - 1) if compatible(m, tests, ideals)]
        if next(families(h, ys), None) is not None:
            return "good"
    return "impossible"


def verify_case1_triples(levels):
    sizes = tuple(len(levels[n]) for n in range(3, 9))
    check(sizes == (1, 2, 4, 9, 23, 68), f"simple rank-3 geometry counts mismatch: {sizes}")
    counts = Counter()
    bad = {}
    active = set()
    for n in range(3, 9):
        for lines in levels[n]:
            for B in combinations(range(n), 3):
                if dual_plane_rank(sum(1 << x for x in B), lines) < 3:
                    continue
                for length in range(n, 9):
                    for weights in compositions(length, n):
                        pts = tuple(
                            v
                            for v, w in enumerate(weights)
                            for _ in range(w - int(v in B))
                        ) + (-1,) * (8 - length)
                        nodes, paths = triple_nodes(lines, pts, B)
                        rec = tuple(nodes[S] for S in STRATA3)
                        status = local_triple(rec)
                        h = nodes[(0, 1, 2)][1]
                        counts[status, None if h is None else len(h) - 1] += 1
                        if h is not None and len(h) > 1:
                            active.add(rec)
                        if status == "impossible":
                            sig = tuple(
                                (s, w, int(i in B))
                                for i, (s, w) in enumerate(
                                    zip(point_signatures(n, lines), weights)
                                )
                            )
                            key = (8 - length, tuple(sorted(sig)))
                            group = bad.setdefault(key, [])
                            triples = collinear_triples(lines)
                            if not any(
                                isomorphic_points(sig, triples, osig, ot)
                                for osig, ot, *_ in group
                            ):
                                group.append((sig, triples, lines, B, weights, paths, nodes))
    failures = [x for group in bad.values() for x in group]
    check(len(failures) == 1, f"expected 1 bad marked triple class, got {len(failures)}")
    check(
        counts
        == {
            ("live", None): 3410,
            ("good", 0): 1220,
            ("good", 1): 4072,
            ("good", 2): 6584,
            ("impossible", 2): 28,
        },
        f"marked triple frame counts mismatch: {counts}",
    )
    _, _, _, _, _, paths, nodes = failures[0]
    check(tuple(nodes[T] for T in STRATA3) == BAD3 and paths == (15, 23, 27), "bad triple mismatch")

    ordered = set()
    for rec in active:
        weights = tuple(x[0][0] for x in rec[:3])
        for plan in sorted_plans(weights):
            ordered.add(transport_record(rec, plan))
    bad_rules = {rec for rec in ordered if small_face(rec, 3) is None}
    check(len(ordered) == 1772 and bad_rules == {BAD3}, "simultaneous ordered triple rule failed")
    print(
        f"[CHECK 1 PASS] Case 1 rank-5 triple census (catalogue-free): "
        f"planes={sizes}, marked_frames={sum(counts.values())}, "
        f"ordered_pos_records={len(ordered)}, obstructed_classes=1 (28 frames, 1 record=R_8)"
    )


def verify_case1_quadruples_catalogue_free(levels):
    r"""
    Self-contained generation of ALL 9-element rank-5 short-support quadruples
    without the Mayhew-Royle catalogue.

    In a short-support dead quadruple (B, S) of rank 5 on 9 elements (|B|=5, |S|=4,
    every b in B shared by >=2 fundamental circuits of S, and some b* in B having
    circuit D_{b*} U {b*} with D_{b*} subset S of size 1 or 2), M is loopless and
    coloopless, so the dual M* is a loopless coloopless rank-4 matroid on 9 elements
    with basis S and hyperplane H* = E \ (D_{b*} U {b*}) of size 7 (Case 1) or 6 (Case 2).
    """
    def gen_r3_loopless(m):
        out = []
        for n in range(3, m + 1):
            for lines in levels[n]:
                triples = collinear_triples(lines)
                base_sig = point_signatures(n, lines)
                buckets = {}
                for w in compositions(m, n):
                    sig = tuple((s, wt) for s, wt in zip(base_sig, w))
                    key = tuple(sorted(sig))
                    bkt = buckets.setdefault(key, [])
                    if not any(isomorphic_points(sig, triples, osig, triples) for osig in bkt):
                        bkt.append(sig)
                        out.append((n, lines, w))
        return out

    def build_r3_rk(n, lines, weights):
        pt_of = [pt for pt, w in enumerate(weights) for _ in range(w)]
        m = len(pt_of)
        rk = [0] * (1 << m)
        for mask in range(1, 1 << m):
            pmask = 0
            tmp = mask
            while tmp:
                b = tmp & -tmp
                pmask |= 1 << pt_of[b.bit_length() - 1]
                tmp ^= b
            rk[mask] = dual_plane_rank(pmask, lines)
        return rk

    def aut_group_r3_6(rk6):
        pairs = [(i, j, (1 << i) | (1 << j)) for i, j in combinations(range(6), 2)]
        tris = [(i, j, k, (1 << i) | (1 << j) | (1 << k)) for i, j, k in combinations(range(6), 3)]
        auts = []
        for p in permutations(range(6)):
            ok = True
            for i, j, m in pairs:
                if rk6[(1 << p[i]) | (1 << p[j])] != rk6[m]:
                    ok = False
                    break
            if not ok:
                continue
            for i, j, k, m in tris:
                if rk6[(1 << p[i]) | (1 << p[j]) | (1 << p[k])] != rk6[m]:
                    ok = False
                    break
            if ok:
                tbl = [0] * 64
                for mask in range(64):
                    nm = 0
                    for i in range(6):
                        if (mask >> i) & 1:
                            nm |= 1 << p[i]
                    tbl[mask] = nm
                auts.append(tbl)
        return auts

    def enum_modcuts_not_H(m_elems, rk, H_mask, forbid_sing=None):
        full = (1 << m_elems) - 1
        cl = [0] * (1 << m_elems)
        for mask in range(1 << m_elems):
            r = rk[mask]
            c = mask
            for i in range(m_elems):
                if not ((mask >> i) & 1) and rk[mask | (1 << i)] == r:
                    c |= 1 << i
            cl[mask] = c
        flats = sorted(set(cl))
        valid_flats = [
            f for f in flats if (f & ~H_mask) != 0 and (forbid_sing is None or f != forbid_sing)
        ]
        fidx = {f: i for i, f in enumerate(valid_flats)}
        nf = len(valid_flats)
        frk = [rk[f] for f in valid_flats]
        full_idx = fidx[full]
        full_bit = 1 << full_idx
        up = [0] * nf
        for i, fi in enumerate(valid_flats):
            u = 0
            for j, fj in enumerate(valid_flats):
                if (fi & fj) == fi:
                    u |= 1 << j
            up[i] = u
        forb = [0] * nf
        mpart = [[] for _ in range(nf)]
        for i in range(nf):
            if i == full_idx:
                continue
            fi, ri = valid_flats[i], frk[i]
            for j in range(i + 1, nf):
                if j == full_idx:
                    continue
                fj, rj = valid_flats[j], frk[j]
                inter = fi & fj
                if inter == fi or inter == fj:
                    continue
                if ri + rj == rk[fi | fj] + rk[inter]:
                    if inter not in fidx:
                        forb[i] |= 1 << j
                        forb[j] |= 1 << i
                    else:
                        k = fidx[inter]
                        mpart[i].append((j, k))
                        mpart[j].append((i, k))
        cands = sorted([i for i in range(nf) if i != full_idx], key=lambda i: (-frk[i], i))
        nc = len(cands)
        pref_bits = [0] * (nc + 1)
        for pos in range(nc):
            pref_bits[pos + 1] = pref_bits[pos] | (1 << cands[pos])
        res = []

        def close_inc(cur, add_mask):
            q = add_mask & ~cur
            while q:
                b = q & -q
                add_mask |= up[b.bit_length() - 1]
                q ^= b
            new_bits = add_mask & ~cur
            nxt = cur | new_bits
            while new_bits:
                tmp = new_bits
                added = 0
                while tmp:
                    b = tmp & -tmp
                    i = b.bit_length() - 1
                    tmp ^= b
                    if nxt & forb[i]:
                        return -1
                    for j, k in mpart[i]:
                        if ((nxt >> j) & 1) and not ((nxt >> k) & 1):
                            added |= up[k]
                new_bits = added & ~nxt
                nxt |= new_bits
            return nxt

        def dfs(cur, start_pos):
            res.append(cur)
            for pos in range(start_pos, nc):
                idx = cands[pos]
                bit = 1 << idx
                if (cur & bit) or (cur & forb[idx]):
                    continue
                nxt = close_inc(cur, bit)
                if nxt == -1 or ((nxt ^ cur) & pref_bits[pos]):
                    continue
                dfs(nxt, pos + 1)

        dfs(full_bit, 0)
        cl_bit = [(1 << fidx[cl[m]]) if cl[m] in fidx else 0 for m in range(1 << m_elems)]
        return res, cl_bit

    size = [pop(m) for m in range(512)]
    subs = [tuple(t for t in range(s + 1) if (s & t) == t) for s in range(512)]
    positions = [tuple(i for i in range(9) if (m >> i) & 1) for m in range(512)]

    def process_rk8(rk8, cl_bit8, cuts8, sm_list, raw_records):
        pre = []
        for sm in sm_list:
            bm = 511 ^ sm
            if rk8[sm] != 4 or rk8[bm & 255] != 3:
                continue
            S_pos = positions[sm]
            B_pos_no8 = [b for b in positions[bm] if b != 8]
            base_ps = []
            w_bits = []
            for i in S_pos:
                sm_mi = sm ^ (1 << i)
                p_mask = sum((1 << b) for b in B_pos_no8 if rk8[sm_mi | (1 << b)] == 4)
                base_ps.append(p_mask)
                w_bits.append(cl_bit8[sm_mi])
            used = shared = 0
            for p in base_ps:
                shared |= used & p
                used |= p
            if shared != (bm & 255):
                continue
            pre.append((sm, bm, S_pos, tuple(base_ps), tuple(w_bits)))
        if not pre:
            return
        for mc in cuts8:
            for sm, bm, S_pos, base_ps, w_bits in pre:
                p0 = base_ps[0] | (0 if (mc & w_bits[0]) else 256)
                p1 = base_ps[1] | (0 if (mc & w_bits[1]) else 256)
                p2 = base_ps[2] | (0 if (mc & w_bits[2]) else 256)
                p3 = base_ps[3] | (0 if (mc & w_bits[3]) else 256)
                if ((p0 >> 8) + (p1 >> 8) + (p2 >> 8) + (p3 >> 8)) < 2:
                    continue
                ps = (p0, p1, p2, p3)
                out = []
                for face in STRATA4:
                    fps = tuple(ps[i] for i in face)
                    b_vec, sh = incidences(fps)
                    used = 0
                    for p in fps:
                        used |= p
                    unique = (used ^ sh) | sum(1 << S_pos[i] for i in face)
                    comp_u = 511 ^ unique
                    if comp_u & 256:
                        y = comp_u & 255
                        r_y = rk8[y]
                        dead = (r_y == 4) or (r_y == 3 and (mc & cl_bit8[y]) == 0)
                    else:
                        dead = rk8[comp_u] == 4
                    if dead:
                        d = size[sh] - len(face)
                        f = [0] * (d + 1)
                        for a in subs[sh]:
                            cu = comp_u ^ a
                            if cu & 256:
                                y = cu & 255
                                r_y = rk8[y]
                                if r_y == 4 or (r_y == 3 and (mc & cl_bit8[y]) == 0):
                                    f[size[a]] += 1
                            else:
                                if rk8[cu] == 4:
                                    f[size[a]] += 1
                        h = h_from_f(f)
                    else:
                        h = None
                    out.append((b_vec, h))
                raw_records.add(tuple(out))

    raw_records = set()
    r3_7 = gen_r3_loopless(7)
    r3_6 = gen_r3_loopless(6)
    check(len(r3_7) == 70 and len(r3_6) == 25, f"unexpected loopless r3 counts: {len(r3_7)}, {len(r3_6)}")

    # Case 1: |H*| = 7 (D_{b*} size 1)
    masks_7_3 = [sum(1 << i for i in t) | (1 << 7) for t in combinations(range(7), 3)]
    c1_ext = 0
    for n, lines, wt in r3_7:
        rk7 = build_r3_rk(n, lines, wt)
        rk8 = [rk7[m & 127] + ((m >> 7) & 1) for m in range(256)]
        cuts8, cl_bit8 = enum_modcuts_not_H(8, rk8, 127)
        c1_ext += len(cuts8)
        process_rk8(rk8, cl_bit8, cuts8, masks_7_3, raw_records)

    # Case 2: |H*| = 6 (D_{b*} size 2), deduplicating N_8 by exact Aut(H*)
    masks_6_2 = [sum(1 << i for i in t) | (1 << 6) | (1 << 7) for t in combinations(range(6), 2)]
    c2_n8_unique = 0
    c2_ext = 0
    for n, lines, wt in r3_6:
        rk6 = build_r3_rk(n, lines, wt)
        auts6 = aut_group_r3_6(rk6)
        rk7 = [rk6[m & 63] + ((m >> 6) & 1) for m in range(128)]
        cuts7, cl_bit7 = enum_modcuts_not_H(7, rk7, 63, forbid_sing=(1 << 6))
        seen_rk8 = set()
        for mc1 in cuts7:
            rk8 = [0] * 256
            for m in range(128):
                rk8[m] = rk7[m]
                rk8[m | 128] = rk7[m] if (mc1 & cl_bit7[m]) else rk7[m] + 1
            key = min(tuple(rk8[tbl[m & 63] | (m & 64) | 128] for m in range(128)) for tbl in auts6)
            if key in seen_rk8:
                continue
            seen_rk8.add(key)
            c2_n8_unique += 1
            has_any = False
            for sm in masks_6_2:
                bm = 511 ^ sm
                if rk8[sm] != 4 or rk8[bm & 255] != 3:
                    continue
                S_pos = positions[sm]
                B_pos_no8 = [b for b in positions[bm] if b != 8]
                used = shared = 0
                for i in S_pos:
                    sm_mi = sm ^ (1 << i)
                    p = sum((1 << b) for b in B_pos_no8 if rk8[sm_mi | (1 << b)] == 4)
                    shared |= used & p
                    used |= p
                if shared == (bm & 255):
                    has_any = True
                    break
            if not has_any:
                continue
            cuts8, cl_bit8 = enum_modcuts_not_H(8, rk8, 63)
            c2_ext += len(cuts8)
            process_rk8(rk8, cl_bit8, cuts8, masks_6_2, raw_records)

    ordered = set()
    for rec in raw_records:
        for plan in sorted_plans(tuple(x[0][0] for x in rec[:4])):
            ordered.add(transport_record(rec, plan))

    failed = 0
    for rec in ordered:
        if greedy_face(rec, 4) is None:
            nodes = dict(zip(STRATA4, rec))
            check(
                any(projected_record(nodes, T) == BAD3 for T in combinations(range(4), 3)),
                "quadruple without an obstructing R_8 triple failed",
            )
            failed += 1

    check(
        (len(ordered), failed) == (141459, 50),
        f"quadruple census count mismatch: ordered={len(ordered)}, failed={failed}",
    )
    print(
        f"[CHECK 2 PASS] Case 1 short-support quadruple census (100% catalogue-free): "
        f"H*(7)=70 ({c1_ext} exts), H*(6)=25 ({c2_n8_unique} unique N8, {c2_ext} exts), "
        f"ordered_records={len(ordered)}, inherited_R8_failures={failed}, new_failures=0"
    )


# =============================================================================
# PART II: Case 2 — Saturated Class S_5 (Cogirth >= 6, Signs, Rank-4, R_8, Lift)
# =============================================================================

def verify_cogirth_ge_6():
    parts = []

    def gen_parts(idx, blocks):
        if idx == 5:
            if len(blocks) >= 2:
                parts.append(tuple(frozenset(b) for b in blocks))
            return
        for k in range(len(blocks)):
            blocks[k].append(idx)
            gen_parts(idx + 1, blocks)
            blocks[k].pop()
        blocks.append([idx])
        gen_parts(idx + 1, blocks)
        blocks.pop()

    gen_parts(0, [])
    check(len(parts) == 51, f"expected 51 nontrivial partitions of 5, got {len(parts)}")

    j_pairs = list(combinations(range(5), 2))
    j_pair_idx = {pair: idx for idx, pair in enumerate(j_pairs)}

    part_block = []
    part_mask = []
    part_sz2_other = [[-1] * 5 for _ in range(len(parts))]
    part_sz3_comp = [[None] * 5 for _ in range(len(parts))]
    for pid, blocks in enumerate(parts):
        bo = [None] * 5
        mask = 0
        for b in blocks:
            for x in b:
                bo[x] = b
            bl = sorted(b)
            for u, v in combinations(bl, 2):
                mask |= 1 << j_pair_idx[(u, v)]
        part_block.append(bo)
        part_mask.append(mask)
        for i in range(5):
            b = bo[i]
            if len(b) == 2:
                part_sz2_other[pid][i] = next(x for x in b if x != i)
            elif len(b) == 3:
                part_sz3_comp[pid][i] = tuple(sorted(set(range(5)) - b))
    sz2_list = [[i for i in range(5) if part_sz2_other[pid][i] != -1] for pid in range(len(parts))]

    # Positive controls on PG(4,2) \ L (validating the array constraints on genuine S_5 members)
    pg42_minus_L = [v for v in range(1, 32) if v not in (1, 2, 3)]
    ctrl_summary = []
    for label, normal in (("H_contains_L", 16), ("H_meets_L_in_1", 1)):
        H = [v for v in pg42_minus_L if pop(v & normal) % 2 == 0]
        W = [v for v in pg42_minus_L if pop(v & normal) % 2 == 1]
        J = None
        for sub in combinations(H, 4):
            if rk_gf2(sub) == 4:
                x = sub[0] ^ sub[1] ^ sub[2] ^ sub[3]
                if x in H and x not in sub:
                    J = list(sub) + [x]
                    break
        check(J is not None and len(J) == 5, f"no 5-circuit in {label}")
        w = len(W)
        pi = {}
        for ia in range(w):
            for ib in range(ia + 1, w):
                a, b = W[ia], W[ib]
                adj = {i: {i} for i in range(5)}
                for i, l in combinations(range(5), 2):
                    sub_v = [J[t] for t in range(5) if t != i and t != l] + [a, b]
                    if rk_gf2(sub_v) < 5:
                        adj[i].add(l)
                        adj[l].add(i)
                blocks = {frozenset(adj[i]) for i in range(5)}
                check(len(blocks) >= 2, f"trivial partition in {label}")
                for blk in blocks:
                    for x in blk:
                        check(adj[x] == blk, f"non-equivalence block in {label}")
                pi[(ia, ib)] = adj
                pi[(ib, ia)] = adj
        for i, l in combinations(range(5), 2):
            for a, b, c in combinations(range(w), 3):
                ab, bc, ac = (l in pi[(a, b)][i]), (l in pi[(b, c)][i]), (l in pi[(a, c)][i])
                check(not (ab and bc and not ac), f"transitivity fail 1 in {label}")
                check(not (ab and ac and not bc), f"transitivity fail 2 in {label}")
                check(not (bc and ac and not ab), f"transitivity fail 3 in {label}")
        for i in range(5):
            for a in range(w):
                nbrs = [
                    (b, next(x for x in pi[(a, b)][i] if x != i))
                    for b in range(w)
                    if b != a and len(pi[(a, b)][i]) == 2
                ]
                ok = False
                for idx1 in range(len(nbrs)):
                    b, u = nbrs[idx1]
                    for idx2 in range(idx1 + 1, len(nbrs)):
                        c, v = nbrs[idx2]
                        if u != v and pi[(b, c)][i] == set(range(5)) - {u, v}:
                            ok = True
                            break
                    if ok:
                        break
                check(ok, f"positive control witness fail in {label} i={i} a={a}")
        ctrl_summary.append((label, len(H), w))

    # Exhaustive check: 0 five-vertex graphs allow every vertex to have 3 pairwise nonadjacent neighbors
    edges5 = list(combinations(range(5), 2))
    hi_graphs_5 = 0
    for gmask in range(1 << len(edges5)):
        adj = [0] * 5
        for eidx, (u, v) in enumerate(edges5):
            if (gmask >> eidx) & 1:
                adj[u] |= 1 << v
                adj[v] |= 1 << u
        all_hi = True
        for a in range(5):
            nbrs = [b for b in range(5) if (adj[a] >> b) & 1]
            if not any(
                not ((adj[x] >> y) & 1) and not ((adj[x] >> z) & 1) and not ((adj[y] >> z) & 1)
                for x, y, z in combinations(nbrs, 3)
            ):
                all_hi = False
                break
        if all_hi:
            hi_graphs_5 += 1
    check(hi_graphs_5 == 0, f"found {hi_graphs_5} all-high-incidence 5-vertex graphs")

    def run_solver(w):
        ordered_pairs = [(j, k) for k in range(1, w) for j in range(k)]
        pair_to_idx = {p: idx for idx, p in enumerate(ordered_pairs)}
        num_pairs = len(ordered_pairs)
        edge_idx_mat = [[-1] * w for _ in range(w)]
        for idx, (j, k) in enumerate(ordered_pairs):
            edge_idx_mat[j][k] = idx
            edge_idx_mat[k][j] = idx
        step_tris = [
            [(pair_to_idx[(a, j)], pair_to_idx[(a, k)]) for a in range(j)]
            for j, k in ordered_pairs
        ]
        cands_01 = [pid for pid in range(len(parts)) if part_block[pid][0] == frozenset({0, 1})]
        cands_02 = [pid for pid in range(len(parts)) if part_block[pid][0] == frozenset({0, 2})]
        cands_12 = [pid for pid in range(len(parts)) if part_block[pid][0] == frozenset({0, 3, 4})]
        valid_cache = {}

        def get_valid(req_ones, req_zeros):
            key = (req_ones, req_zeros)
            res = valid_cache.get(key)
            if res is None:
                res = [
                    pid
                    for pid in range(len(parts))
                    if (part_mask[pid] & req_ones) == req_ones
                    and (part_mask[pid] & req_zeros) == 0
                ]
                valid_cache[key] = res
            return res

        rem_deg_after = [
            [sum(1 for eidx in range(idx + 1, num_pairs) if a in ordered_pairs[eidx]) for a in range(w)]
            for idx in range(num_pairs)
        ]
        assign = [-1] * num_pairs
        masks = [0] * num_pairs
        deg2 = [[0] * 5 for _ in range(w)]
        sols = 0
        nodes = 0

        def check_vertex_feasible(a, up_to_idx):
            for i in range(5):
                nbrs = []
                for b in range(w):
                    if b == a:
                        continue
                    u = part_sz2_other[assign[edge_idx_mat[a][b]]][i]
                    if u != -1:
                        nbrs.append((b, u))
                if len(nbrs) < 2:
                    return False
                ok = False
                for idx1 in range(len(nbrs)):
                    b, u = nbrs[idx1]
                    for idx2 in range(idx1 + 1, len(nbrs)):
                        c, v = nbrs[idx2]
                        if u == v:
                            continue
                        bc_idx = edge_idx_mat[b][c]
                        if bc_idx > up_to_idx:
                            ok = True
                            break
                        uv = (u, v) if u < v else (v, u)
                        if part_sz3_comp[assign[bc_idx]][i] == uv:
                            ok = True
                            break
                    if ok:
                        break
                if not ok:
                    return False
            return True

        def dfs(idx):
            nonlocal sols, nodes
            nodes += 1
            if idx == num_pairs:
                for a in range(w):
                    if not check_vertex_feasible(a, idx - 1):
                        return
                sols += 1
                return
            j, k = ordered_pairs[idx]
            req_ones = req_zeros = 0
            for e1, e2 in step_tris[idx]:
                m1, m2 = masks[e1], masks[e2]
                req_ones |= m1 & m2
                req_zeros |= m1 ^ m2
            if req_ones & req_zeros:
                return
            if idx == 0:
                cands = cands_01
            elif idx == 1:
                cands = cands_02
            elif idx == 2:
                cands = [
                    p
                    for p in cands_12
                    if (part_mask[p] & req_ones) == req_ones and (part_mask[p] & req_zeros) == 0
                ]
            else:
                cands = get_valid(req_ones, req_zeros)
            rem_j = rem_deg_after[idx][j]
            rem_k = rem_deg_after[idx][k]
            for pid in cands:
                if rem_j <= 1:
                    if any(
                        deg2[j][i] + (1 if part_sz2_other[pid][i] != -1 else 0) + rem_j < 2
                        for i in range(5)
                    ):
                        continue
                if rem_k <= 1:
                    if any(
                        deg2[k][i] + (1 if part_sz2_other[pid][i] != -1 else 0) + rem_k < 2
                        for i in range(5)
                    ):
                        continue
                assign[idx] = pid
                masks[idx] = part_mask[pid]
                s2 = sz2_list[pid]
                for i in s2:
                    deg2[j][i] += 1
                    deg2[k][i] += 1
                ok = True
                if rem_j == 0:
                    ok = check_vertex_feasible(j, idx)
                if ok and rem_k == 0:
                    ok = check_vertex_feasible(k, idx)
                if ok:
                    dfs(idx + 1)
                for i in s2:
                    deg2[j][i] -= 1
                    deg2[k][i] -= 1

        dfs(0)
        return sols, nodes

    sols4, nodes4 = run_solver(4)
    sols5, nodes5 = run_solver(5)
    check(sols4 == 0 and sols5 == 0, f"unexpected cogirth solutions: w4={sols4}, w5={sols5}")
    print(
        f"[CHECK 3 PASS] Cogirth >= 6 certificate for S_5: "
        f"all-HI 5-graphs={hi_graphs_5}, w=4 sols={sols4} (nodes={nodes4}), "
        f"w=5 sols={sols5} (nodes={nodes5}); array-rule controls={ctrl_summary}"
    )


def verify_macaulay_and_eq11():
    checked_eq10 = 0
    for d in (1, 2, 3, 4):
        lim = 60 if d <= 2 else (45 if d == 3 else 35)
        fvals = [mac(x, d) for x in range(2 * lim + 1)]
        for a in range(lim + 1):
            for b in range(a + 1):
                check(fvals[a] + fvals[b] <= fvals[a + b], f"superadd fail d={d} a={a} b={b}")
                checked_eq10 += 1
        s = d
        while comb(s, d) <= lim:
            m = comb(s, d)
            fm = fvals[m]
            for a in range(m + 1):
                for b in range(m - a, a + 1):
                    check(
                        fvals[a] + fvals[b] <= fm + fvals[a + b - m],
                        f"capped fail d={d} m={m} a={a} b={b}",
                    )
                    checked_eq10 += 1
            s += 1

    rng = random.Random(20261211)
    for d in (1, 2, 3, 4, 5):
        for _ in range(300):
            s = rng.randint(d + 2, d + 40)
            m = comb(s, d)
            a = rng.randint(0, m)
            b = rng.randint(0, m)
            check(mac(a, d) + mac(b, d) <= mac(a + b, d), f"rand superadd d={d}")
            if a + b >= m:
                check(mac(a, d) + mac(b, d) <= mac(m, d) + mac(a + b - m, d), f"rand capped d={d}")
            checked_eq10 += 1

    checked_phi = 0
    for j, max_v in ((3, 12), (4, 8)):
        for v in range(1, max_v + 1):
            A = comb(v + j - 1, j)
            B = comb(v + j, j + 1)
            phi = [B - mac(A - d, j) for d in range(A + 1)]
            for d1 in range(1, A + 1):
                for d2 in range(d1, A - d1 + 1):
                    check(phi[d1 + d2] <= phi[d1] + phi[d2], f"Phi subadd fail j={j} v={v}")
                    checked_phi += 1

    # Direct check of simple rank-4/5 line-defect identity (computed from actual lines and 4-circuits)
    # on concrete simple coloopless rank-4 and rank-5 binary geometries (PG(3,2) and PG(4,2) restrictions).
    eq11_checked = 0
    for r in (4, 5):
        all_pts = list(range(1, 1 << r))
        for trial in range(12):
            n = rng.randint(r + 3, min(13, len(all_pts)))
            pts = sorted(rng.sample(all_pts, n))
            if rk_gf2(pts) != r:
                continue
            if any(rk_gf2([pts[j] for j in range(n) if j != i]) < r for i in range(n)):
                continue
            # Compute exact f-vector
            f = [1] + [
                sum(1 for sub in combinations(pts, k) if rk_gf2(sub) == k)
                for k in range(1, r + 1)
            ]
            g = uvec(f, 1)
            v = n - r - 1
            # Enumerate lines of size >= 3 and 4-circuits (no 3 collinear)
            lines = set()
            for a, b in combinations(pts, 2):
                line = frozenset(p for p in pts if p in (a, b, a ^ b))
                if len(line) >= 3:
                    lines.add(line)
            q4 = sum(
                1
                for sub in combinations(pts, 4)
                if rk_gf2(sub) == 3 and all(rk_gf2(tri) == 3 for tri in combinations(sub, 3))
            )
            D3 = sum(comb(len(L), 3) for L in lines)
            D4 = sum((v + 3 - len(L)) * comb(len(L), 3) + comb(len(L), 4) for L in lines) + q4
            check(comb(v + 2, 3) - g[3] == D3, "line-defect D3 mismatch")
            check(comb(v + 3, 4) - g[4] == D4, "line-defect D4 mismatch")
            if g[3] >= 0:
                check(g[4] <= mac(g[3], 3), "line-defect quartic bound fail")
            eq11_checked += 1
    check(eq11_checked >= 10, "too few direct line-defect matroid checks")
    print(
        f"[CHECK 4 PASS] Macaulay inequalities, Phi subadditivity & direct line-defect audit: "
        f"macaulay_checks={checked_eq10}, phi_checks={checked_phi}, direct_line_defect_matroids={eq11_checked}"
    )


def verify_sign_and_rank4():
    vals = [2, 3, 4, 5, 6, 8, 20, 100, 1000]
    class_checked = 0
    for r in range(1, 6):
        for sizes in combinations_with_replacement(vals, r):
            f = [1]
            for s in sizes:
                f = poly_mul(f, [1, s])
            h = h_from_f(f)
            g = uvec(f, 1)
            check(g == [1] + [y - x for x, y in zip(h, h[1:])], "g vs h mismatch")
            cstar = min(sizes)
            check(h[r - 1] * (cstar - 1) <= r * h[r], f"Harris bound failed for {sizes}")
            for j in range(1, r + 1):
                if cstar >= j + 1:
                    check(g[j] >= 0, f"sign bound failed for {sizes} j={j}")
            if r >= 2 and all(s == r for s in sizes):
                check(g[r] < 0, f"expected sharp g_r < 0 for {sizes}")
            if all(s == r + 1 for s in sizes):
                check(g[r] == 0, f"expected sharp g_r == 0 for {sizes}")
            if cstar >= r + 1:
                for idx in range(r):
                    fsub = [1]
                    for k, s in enumerate(sizes):
                        if k != idx:
                            fsub = poly_mul(fsub, [1, s])
                    gsub = uvec(fsub, 1)
                    for j in range(r):
                        check(gsub[j] <= g[j], f"nesting fail for {sizes}")
            class_checked += 1

    # Rank-4 Lemma checks on U_{2,3} + U_{2,B+2} parallel extensions (separating g_3 < 0 vs g_3 >= 0)
    u2_neg = u2_nonneg = 0
    for B in (1, 2, 3, 5, 10):
        for extra1 in ((0, 0, 0), (1, 0, 0), (1, 1, 0), (2, 1, 1), (3, 2, 2)):
            for extra2_sum in (0, 1, 2, 5):
                m1 = [1 + x for x in extra1]
                m2 = [1] * (B + 2)
                m2[0] += extra2_sum

                def line_f(ms):
                    s1 = sum(ms)
                    return [1, s1, (s1 * s1 - sum(x * x for x in ms)) // 2]

                f = poly_mul(line_f(m1), line_f(m2))
                g = uvec(f, 1)
                if extra1 == (0, 0, 0) and extra2_sum == 0:
                    check(g[3] == -1 and g[4] == -B, f"base U2,3+U2,{B+2} mismatch")
                if g[3] < 0:
                    u2_neg += 1
                    check(g[4] < 0, "expected g_4 < 0 while g_3 < 0")
                else:
                    u2_nonneg += 1
                    check(is_o_seq(clip_top(g)), f"Rank-4 Lemma fail on U2+U2 extension: {g}")

    # Coloop-in-simplification splits V + U_{1, A+1}
    coloop_tests = 0
    for sizes_V in ((2, 2, 2), (2, 2, 5), (3, 3, 3), (4, 5, 6), (2, 10, 50)):
        fV = [1]
        for s in sizes_V:
            fV = poly_mul(fV, [1, s])
        gV = uvec(fV, 1)
        hV = h_from_f(fV)
        for A in (1, 2, 3, 5, 20):
            fR = poly_mul(fV, [1, A + 1])
            gR = uvec(fR, 1)
            check(gR[4] == A * gV[3] - hV[3], "coloop split formula mismatch")
            if gV[3] < 0:
                check(gR[4] <= 0, "expected g_4 <= 0 when g_3(V) < 0")
            coloop_tests += 1
    for m_vec in ((1, 1, 1, 1), (2, 1, 1, 1), (3, 2, 2, 1), (5, 3, 2, 2)):
        p = [1]
        for x in m_vec:
            p = poly_mul(p, [1, x])[:4]
        fV = p + [0] * (4 - len(p))
        for A in (1, 2, 5, 15):
            fR = poly_mul(fV, [1, A + 1])
            gR = uvec(fR, 1)
            if gR[3] >= 0:
                check(is_o_seq(clip_top(gR)), f"Rank-4 coloop-in-si fail: {gR}")
            coloop_tests += 1

    print(
        f"[CHECK 5 PASS] Universal sign bounds & Rank-4 Lemma controls: "
        f"direct_sum_tuples={class_checked}, U2+U2_checks(g3<0:{u2_neg}, g3>=0:{u2_nonneg}), "
        f"coloop_split_checks={coloop_tests}"
    )


N8_VECS = (0b10000, 0b01000, 0b00100, 0b00010, 0b00001, 0b11110, 0b11101, 0b11011)


def verify_all_n8_extensions():
    rk_n8 = [rk_gf2([N8_VECS[i] for i in range(8) if (m >> i) & 1]) for m in range(256)]
    f_n8 = [0] * 6
    for m in range(256):
        sz = pop(m)
        if sz <= 5 and rk_n8[m] == sz:
            f_n8[sz] += 1
    check(h_from_f(f_n8) == (1, 3, 6, 10, 12, 8), "N_8 h-vector mismatch")
    check(uvec(f_n8, 1) == [1, 2, 3, 4, 2, -4], "N_8 g-vector mismatch")

    # Binary projection table across all 28 unordered pairs {p, q}
    low_pairs = ({2, 7}, {3, 6}, {4, 5})
    expected_tbl = {"hh": (0, 4, 0), "hl": (0, 2, 2), "same_low": (2, 0, 0), "diff_low": (1, 1, 1)}
    for p, q in combinations(range(8), 2):
        b = N8_VECS[p] ^ N8_VECS[q]
        pts = [i for i in range(8) if i != q]

        def rk_kbin(sub):
            return rk_gf2([N8_VECS[i] for i in sub] + [b]) - 1

        classes, cls_map = [], {}
        for i in pts:
            placed = False
            for cid, cl in enumerate(classes):
                if rk_kbin([cl[0], i]) == 1:
                    cl.append(i)
                    cls_map[i] = cid
                    placed = True
                    break
            if not placed:
                cls_map[i] = len(classes)
                classes.append([i])
        u = sum(1 for cl in classes if len(cl) == 2)
        L = sum(
            1
            for a, c, d in combinations(pts, 3)
            if len({cls_map[a], cls_map[c], cls_map[d]}) == 3 and rk_kbin([a, c, d]) < 3
        )
        cat = (
            "hh" if {p, q} == {0, 1}
            else ("hl" if ((p in (0, 1)) ^ (q in (0, 1)))
                  else ("same_low" if {p, q} in low_pairs else "diff_low"))
        )
        check((u, L, 4 - 2 * u - L) == expected_tbl[cat], f"table mismatch ({p},{q})")

    # Enumerate ALL 1,278 labelled simple rank-preserving modular cuts of N_8
    cl_n8 = [0] * 256
    for m in range(256):
        r = rk_n8[m]
        cl = m
        for i in range(8):
            if not ((m >> i) & 1) and rk_n8[m | (1 << i)] == r:
                cl |= 1 << i
        cl_n8[m] = cl
    flats = sorted(set(cl_n8))
    flat_idx = {f: idx for idx, f in enumerate(flats)}
    f_rk = [rk_n8[f] for f in flats]
    nf = len(flats)
    check(nf == 107, f"expected 107 flats of N_8, got {nf}")

    up_mask = [sum((1 << j) for j, fj in enumerate(flats) if (fi & fj) == fi) for fi in flats]
    bad_mask = sum((1 << i) for i in range(nf) if f_rk[i] <= 1)
    full_bit = 1 << flat_idx[255]
    mod_partners = [[] for _ in range(nf)]
    for i in range(nf):
        if f_rk[i] <= 1 or f_rk[i] == 5:
            continue
        fi = flats[i]
        for j in range(i + 1, nf):
            if f_rk[j] <= 1 or f_rk[j] == 5:
                continue
            fj = flats[j]
            inter = fi & fj
            if inter == fi or inter == fj:
                continue
            if f_rk[i] + f_rk[j] == rk_n8[fi | fj] + rk_n8[inter]:
                k = flat_idx[inter]
                mod_partners[i].append((j, k))
                mod_partners[j].append((i, k))

    def close_cut(mask):
        cur = mask | full_bit
        tmp = cur
        while tmp:
            b = tmp & -tmp
            cur |= up_mask[b.bit_length() - 1]
            tmp ^= b
        if cur & bad_mask:
            return None
        while True:
            added = 0
            tmp = cur
            while tmp:
                b = tmp & -tmp
                i = b.bit_length() - 1
                tmp ^= b
                for j, k in mod_partners[i]:
                    if ((cur >> j) & 1) and not ((cur >> k) & 1):
                        added |= up_mask[k]
            if added & bad_mask:
                return None
            if (added & ~cur) == 0:
                return cur
            cur |= added

    cands = sorted([i for i in range(nf) if 2 <= f_rk[i] <= 4], key=lambda i: (-f_rk[i], i))
    bit_of_pos = [1 << cands[p] for p in range(len(cands))]
    cur = close_cut(full_bit)
    cuts = [cur]
    while True:
        found = None
        for pos in range(len(cands) - 1, -1, -1):
            if cur & bit_of_pos[pos]:
                continue
            pref = full_bit
            for p in range(pos):
                if cur & bit_of_pos[p]:
                    pref |= bit_of_pos[p]
            cand = close_cut(pref | bit_of_pos[pos])
            if cand is None:
                continue
            if all(bool(cand & bit_of_pos[p]) == bool(pref & bit_of_pos[p]) for p in range(pos)):
                found = cand
                break
        if found is None:
            break
        cuts.append(found)
        cur = found

    check(len(cuts) == 1278, f"expected 1278 labelled simple cuts of N_8, got {len(cuts)}")

    min_g3_K = 999
    min_g3_Kmq = 999
    unordered_pairs = 0
    uncollapsed_unordered = 0
    coloop_unordered = 0

    for mc in cuts:
        rk_K = [rk_n8[m] - (1 if ((mc >> flat_idx[cl_n8[m]]) & 1) else 0) for m in range(256)]
        check(rk_K[255] == 4, "K rank not 4")
        for i in range(8):
            check(rk_K[255 ^ (1 << i)] == 4, "K has coloop")
        for m in range(256):
            if rk_K[m] == 2:
                check(pop(m) <= 4, "K has rank-2 flat > 4")
        fK = [0] * 5
        for m in range(256):
            sz = pop(m)
            if sz <= 4 and rk_K[m] == sz:
                fK[sz] += 1
        gK = uvec(fK, 1)
        min_g3_K = min(min_g3_K, gK[3])
        check(gK[3] >= 0, f"K failed g3>=0: {gK}")

        cls, cls_of = [], [0] * 8
        for i in range(8):
            placed = False
            for cid, cl in enumerate(cls):
                if rk_K[(1 << cl[0]) | (1 << i)] == 1:
                    cl.append(i)
                    cls_of[i] = cid
                    placed = True
                    break
            if not placed:
                cls_of[i] = len(cls)
                cls.append([i])
        check(all(len(cl) <= 2 for cl in cls) and len(cls) >= 5, "K parallel class bound fail")

        for cl in cls:
            if len(cl) != 2:
                continue
            unordered_pairs += 1
            seen_uncol = False
            seen_col = False
            for pp, qq in ((cl[0], cl[1]), (cl[1], cl[0])):
                mask7 = 255 ^ (1 << qq)
                pts7 = [i for i in range(8) if i != qq]
                f7 = [0] * 5
                for m in range(256):
                    if m & (1 << qq):
                        continue
                    sz = pop(m)
                    if sz <= 4 and rk_K[m] == sz:
                        f7[sz] += 1
                g7 = uvec(f7, 1)
                min_g3_Kmq = min(min_g3_Kmq, g7[3])
                check(g7[3] >= 0, f"K\\q failed g3>=0: {g7}")

                b = N8_VECS[pp] ^ N8_VECS[qq]

                def rk_kbin(sub):
                    return rk_gf2([N8_VECS[i] for i in sub] + [b]) - 1

                # Verify rank comparison r_K(X) >= r_{K_bin}(X) on all 256 subsets
                for m in range(256):
                    sub = [i for i in range(8) if (m >> i) & 1]
                    check(rk_K[m] >= rk_kbin(sub), "rank comparison r_K >= r_{K_bin} failed")

                bcls, bcls_of = [], {}
                for i in pts7:
                    placed = False
                    for cid, bc in enumerate(bcls):
                        if rk_kbin([bc[0], i]) == 1:
                            bc.append(i)
                            bcls_of[i] = cid
                            placed = True
                            break
                    if not placed:
                        bcls_of[i] = len(bcls)
                        bcls.append([i])
                u = sum(1 for bc in bcls if len(bc) == 2)
                L = sum(
                    1
                    for a, c, d in combinations(pts7, 3)
                    if len({bcls_of[a], bcls_of[c], bcls_of[d]}) == 3 and rk_kbin([a, c, d]) < 3
                )
                u_prime = sum(1 for cl2 in cls if len(cl2) == 2 and qq not in cl2)
                if u_prime < u:
                    seen_uncol = True
                L_prime = sum(
                    1
                    for a, c, d in combinations(pts7, 3)
                    if len({cls_of[a], cls_of[c], cls_of[d]}) == 3
                    and rk_K[(1 << a) | (1 << c) | (1 << d)] < 3
                )
                check(L_prime <= L + (u - u_prime), "uncollapsed-pair triple bound L' <= L + (u - u') failed")
                check(g7[3] == 4 - 2 * u_prime - L_prime, "cubic formula failed")

                for x in pts7:
                    if rk_K[mask7 ^ (1 << x)] < 4:
                        check(x == pp and {pp, qq} == {0, 1}, "unexpected coloop in K\\q")
                        seen_col = True
                        mask6 = mask7 ^ (1 << pp)
                        for s in range(256):
                            if (s & ~mask6) == 0 and rk_K[s] == 2:
                                check(pop(s) <= 3, "cogirth < 3 in M_6")
            if seen_uncol:
                uncollapsed_unordered += 1
            if seen_col:
                coloop_unordered += 1

    print(
        f"[CHECK 6 PASS] Exhaustive base-certificate audit of ALL {len(cuts)} labelled simple R_8+e cuts: "
        f"min_g3(K)={min_g3_K}, min_g3(K\\q)={min_g3_Kmq}, "
        f"parallel_pairs={unordered_pairs} unordered ({2*unordered_pairs} oriented), "
        f"uncollapsed={uncollapsed_unordered} unordered, coloop={{h,h'}}={coloop_unordered} unordered"
    )
    return cuts, rk_n8, cl_n8, flat_idx


class Matroid:
    """Small exact abstract matroid validated via integer rank axioms."""

    def __init__(self, n, rank_table, name="M"):
        self.n = n
        self.rk = rank_table
        self.name = name
        check(len(rank_table) == (1 << n), f"{name}: bad rank table size")
        self.r = rank_table[(1 << n) - 1]
        self._validate_axioms()

    def _validate_axioms(self):
        rk = self.rk
        n = self.n
        for val in rk:
            check(isinstance(val, int) and not isinstance(val, bool), f"{self.name}: non-integer rank")
        check(rk[0] == 0, f"{self.name}: rk(empty) != 0")
        full = (1 << n) - 1
        for X in range(full + 1):
            rX = rk[X]
            for i in range(n):
                if (X >> i) & 1:
                    continue
                Xi = X | (1 << i)
                rXi = rk[Xi]
                check(rX <= rXi <= rX + 1, f"{self.name}: rank step fail")
                for j in range(i + 1, n):
                    if (X >> j) & 1:
                        continue
                    Xj = X | (1 << j)
                    Xij = Xi | (1 << j)
                    check(rk[Xij] + rX <= rXi + rk[Xj], f"{self.name}: submodularity fail")

    def closure(self, mask):
        r = self.rk[mask]
        cl = mask
        for i in range(self.n):
            if not ((mask >> i) & 1) and self.rk[mask | (1 << i)] == r:
                cl |= 1 << i
        return cl

    def f_vector(self):
        f = [0] * (self.r + 1)
        for m in range(1 << self.n):
            sz = pop(m)
            if sz <= self.r and self.rk[m] == sz:
                f[sz] += 1
        return f

    def circuits(self):
        deps = []
        for m in range(1, 1 << self.n):
            if self.rk[m] < pop(m):
                minimal = True
                tmp = m
                while tmp:
                    b = tmp & -tmp
                    if self.rk[m ^ b] < pop(m ^ b):
                        minimal = False
                        break
                    tmp ^= b
                if minimal:
                    deps.append(m)
        return deps

    def delete(self, e):
        keep = [i for i in range(self.n) if i != e]
        m_n = self.n - 1
        rk_new = [0] * (1 << m_n)
        for mask in range(1 << m_n):
            orig = 0
            for pos, orig_i in enumerate(keep):
                if (mask >> pos) & 1:
                    orig |= 1 << orig_i
            rk_new[mask] = self.rk[orig]
        return Matroid(m_n, rk_new, name=f"{self.name}\\e{e}")

    def contract_mask(self, c_mask):
        rC = self.rk[c_mask]
        keep = [
            i for i in range(self.n) if not ((c_mask >> i) & 1) and self.rk[c_mask | (1 << i)] > rC
        ]
        m_n = len(keep)
        rk_new = [0] * (1 << m_n)
        for mask in range(1 << m_n):
            orig = c_mask
            for pos, orig_i in enumerate(keep):
                if (mask >> pos) & 1:
                    orig |= 1 << orig_i
            rk_new[mask] = self.rk[orig] - rC
        return Matroid(m_n, rk_new, name=f"{self.name}/{c_mask}"), keep

    def contract_keep_all(self, e):
        keep = [i for i in range(self.n) if i != e]
        m_n = self.n - 1
        r_e = self.rk[1 << e]
        rk_new = [0] * (1 << m_n)
        for mask in range(1 << m_n):
            orig = 1 << e
            for pos, orig_i in enumerate(keep):
                if (mask >> pos) & 1:
                    orig |= 1 << orig_i
            rk_new[mask] = self.rk[orig] - r_e
        return Matroid(m_n, rk_new, name=f"{self.name}/e{e}"), keep


def gf4_mul(a, b):
    res = 0
    for bit in (0, 1):
        if (b >> bit) & 1:
            res ^= a << bit
    if res & 4:
        res ^= 7
    return res


def gf4_inv(a):
    check(a in (1, 2, 3), f"gf4_inv({a})")
    return (0, 1, 3, 2)[a]


def rk_gf4(vecs):
    basis = []
    for v in vecs:
        row = list(v)
        for piv, b in basis:
            if row[piv]:
                f = row[piv]
                for i in range(len(row)):
                    row[i] ^= gf4_mul(f, b[i])
        for i, x in enumerate(row):
            if x:
                inv = gf4_inv(x)
                row = [gf4_mul(c, inv) for c in row]
                basis.append((i, row))
                break
    return len(basis)


def matroid_from_gf4(cols, name):
    n = len(cols)
    rk = [0] * (1 << n)
    for m in range(1, 1 << n):
        rk[m] = rk_gf4([cols[i] for i in range(n) if (m >> i) & 1])
    return Matroid(n, rk, name=name)


def audit_triangle_split(M, tri):
    e, p, q = tri
    check(M.r == 5 and M.rk[(1 << e) | (1 << p) | (1 << q)] == 2, f"{M.name}: not rank-5 triangle")
    for a, b in combinations(range(M.n), 2):
        check(M.rk[(1 << a) | (1 << b)] == 2, f"{M.name}: not simple")
    full = (1 << M.n) - 1
    for i in range(M.n):
        check(M.rk[full ^ (1 << i)] == 5, f"{M.name}: has coloop")

    A = M.delete(e)
    Te, keep_e = M.contract_keep_all(e)
    p_in_Te = keep_e.index(p)
    q_in_Te = keep_e.index(q)
    check(Te.rk[(1 << p_in_Te) | (1 << q_in_Te)] == 1, "p, q not parallel in T/e")
    B = Te.delete(q_in_Te)
    V, _ = M.contract_mask((1 << e) | (1 << q))

    hT = h_from_f(M.f_vector())
    hA = h_from_f(A.f_vector())
    hB = h_from_f(B.f_vector())
    hV = h_from_f(V.f_vector())
    for j in range(6):
        rhs = hA[j] + (hB[j - 1] if j >= 1 else 0) + (hV[j - 2] if j >= 2 else 0)
        check(hT[j] == rhs, f"triangle-splitting identity fail on {M.name} j={j}")

    gT = uvec(M.f_vector(), 1)
    gA = uvec(A.f_vector(), 1)
    gB = uvec(B.f_vector(), 1)
    gV = uvec(V.f_vector(), 1)
    for i in range(5):
        check(gA[i] >= gB[i], f"Eq (15) gA>=gB fail on {M.name} i={i}")
    for i in range(4):
        check(gB[i] >= gV[i], f"Eq (15) gB>=gV fail on {M.name} i={i}")

    circs_T = set(M.circuits())
    matched_C = set()
    for D_te in Te.circuits():
        if not ((D_te >> q_in_Te) & 1):
            continue
        D_orig = 0
        for pos, orig_i in enumerate(keep_e):
            if (D_te >> pos) & 1:
                D_orig |= 1 << orig_i
        if M.rk[D_orig] == pop(D_orig):
            C_orig = D_orig | (1 << e)
            check((C_orig >> q) & 1, "Case 1 image missing q")
        else:
            check(D_orig in circs_T, "Case 2 D not circuit in T")
            check(not ((M.closure(D_orig) >> e) & 1), "Case 2 e in cl(D)")
            check(not ((D_orig >> p) & 1), "Case 2 p in D")
            C_orig = (D_orig ^ (1 << q)) | (1 << e) | (1 << p)
            check(not ((C_orig >> q) & 1), "Case 2 image contains q")
        check(C_orig in circs_T and ((C_orig >> e) & 1), "invalid matched circuit C")
        check(pop(C_orig) - 1 == pop(D_orig), "matched shift mismatch")
        check(M.closure(C_orig) == M.closure(D_orig | (1 << e)), "matched closure mismatch")
        check(C_orig not in matched_C, "circuit matching not injective")
        matched_C.add(C_orig)

    diff_h = [hA[j] - (hB[j] if j < 5 else 0) for j in range(6)]
    sum_h = [0] * 6
    for C in circs_T:
        if not ((C >> e) & 1) or C in matched_C:
            continue
        TC, _ = M.contract_mask(C)
        hTC = h_from_f(TC.f_vector())
        shift = pop(C) - 1
        for k, val in enumerate(hTC):
            if shift + k < 6:
                sum_h[shift + k] += val
    check(diff_h == sum_h, f"unmatched circuit sum mismatch on {M.name}")
    check(is_o_seq(clip_top(gT)), f"Quintic O-seq fail on {M.name}: {gT}")


def verify_triangle_splitting_and_nonrep_suite(cuts, rk_n8, cl_n8, flat_idx):
    n8_gf4 = [
        (1, 0, 0, 0, 0),
        (0, 1, 0, 0, 0),
        (0, 0, 1, 0, 0),
        (0, 0, 0, 1, 0),
        (0, 0, 0, 0, 1),
        (1, 1, 1, 1, 0),
        (1, 1, 1, 0, 1),
        (1, 1, 0, 1, 1),
    ]
    # 1. GF(4) extension containing both F_7^* and U_{2,4} minors
    M_u24 = matroid_from_gf4(
        n8_gf4 + [(1, 2, 0, 0, 0), (1, 3, 0, 0, 0), (1, 1, 2, 0, 0)], "R8_GF4_U24"
    )
    check(M_u24.rk[(1 << 0) | (1 << 1) | (1 << 8) | (1 << 9)] == 2, "U_{2,4} line check fail")
    audit_triangle_split(M_u24, (8, 0, 1))
    audit_triangle_split(M_u24, (9, 0, 8))

    # 2. Non-binary GF(4) extension containing an S_8 minor (M/e0|{1..8} = S_8, S_8/e1 = F_7)
    M_s8 = matroid_from_gf4(
        n8_gf4 + [(0, 1, 1, 1, 1), (1, 1, 0, 0, 0), (1, 2, 1, 0, 0)], "R8_S8_GF4"
    )
    tris_f7 = sum(
        1
        for a, b, c in combinations(range(2, 9), 3)
        if M_s8.rk[(1 << 0) | (1 << 1) | (1 << a) | (1 << b) | (1 << c)] == 4
    )
    check(tris_f7 == 7, f"expected 7 Fano triangles in S_8/e1, got {tris_f7}")
    audit_triangle_split(M_s8, (9, 0, 1))

    # 3. Provably non-representable 10-element rank-5 matroid containing N_8 + triangle:
    # Over any field F, the F_7^* minor forces char(F)=2. Normalizing the 5 basis columns to I_5
    # and scaling each nonbasis column to have first coordinate 1, the three 4-circuits
    # {x,y,e3,e4}, {x,z,e2,e4}, {y,z,e2,e3} force pairs of nonbasis columns to agree on their
    # common support; row scalings (with basis column rescalings) then normalize all nonzero
    # entries of N_8 to 1. Thus every hyperplane H of N_8 has a unique char-2 normal w_H in {0,1}^5,
    # and a 1-point extension N_8+e fails to be representable over EVERY field whenever some
    # omitted hyperplane normal lies in span_{GF(2)}{w_H : H in cut}.
    hyp_normals = {}
    for m in range(256):
        if rk_n8[m] == 4 and cl_n8[m] == m:
            normals = [
                w
                for w in range(1, 32)
                if all(pop(N8_VECS[i] & w) % 2 == 0 for i in range(8) if (m >> i) & 1)
            ]
            check(len(normals) == 1, "unique hyperplane normal check fail")
            hyp_normals[flat_idx[m]] = normals[0]

    nonrep_9_cuts = []
    for mc in cuts:
        in_w = [hyp_normals[h] for h in hyp_normals if (mc >> h) & 1]
        span = {0}
        for w in in_w:
            span |= {s ^ w for s in span}
        if any((not ((mc >> h) & 1)) and (hyp_normals[h] in span) for h in hyp_normals):
            nonrep_9_cuts.append(mc)
    check(len(nonrep_9_cuts) == 965, f"expected 965 provably non-rep N_8+e, got {len(nonrep_9_cuts)}")

    mc_nr = nonrep_9_cuts[0]
    rk9_nr = [0] * 512
    for m in range(256):
        rk9_nr[m] = rk_n8[m]
        rk9_nr[m | 256] = rk_n8[m] if ((mc_nr >> flat_idx[cl_n8[m]]) & 1) else rk_n8[m] + 1
    M9_nonrep = Matroid(9, rk9_nr, name="R8_NonRep_9")
    line_01 = (1 << 0) | (1 << 1)
    rk10_nr = [0] * 1024
    for m in range(512):
        rk10_nr[m] = rk9_nr[m]
        in_cl = (M9_nonrep.closure(m) & line_01) == line_01
        rk10_nr[m | 512] = rk9_nr[m] if in_cl else rk9_nr[m] + 1
    M10_nonrep = Matroid(10, rk10_nr, name="R8_NonRep_10")
    check(M10_nonrep.rk[(1 << 0) | (1 << 1) | (1 << 9)] == 2, "missing triangle {0,1,9}")
    audit_triangle_split(M10_nonrep, (9, 0, 1))

    # 4. Separate non-representable control: Vamós V_8 (Rank-4 Lemma) and nonsimple V_8 + U_{1,6}
    v8_ch = {0b00001111, 0b00110011, 0b11000011, 0b00111100, 0b11001100}
    rk_v8 = [
        pop(m) if pop(m) <= 3 else (3 if (pop(m) == 4 and m in v8_ch) else 4)
        for m in range(256)
    ]
    check(
        rk_v8[0b0011] + rk_v8[0b1100] + rk_v8[0b00111111] + rk_v8[0b11001111] + rk_v8[0b11110000]
        > rk_v8[0b00001111] + rk_v8[0b00110011] + rk_v8[0b11000011] + rk_v8[0b00111100] + rk_v8[0b11001100],
        "V_8 Ingleton check fail",
    )
    f_v8 = [0] * 5
    for m in range(256):
        sz = pop(m)
        if sz <= 4 and rk_v8[m] == sz:
            f_v8[sz] += 1
    g_v8 = uvec(f_v8, 1)
    check(g_v8[3] >= 0 and is_o_seq(clip_top(g_v8)), "V_8 Rank-4 Lemma fail")
    check(is_o_seq(uvec(poly_mul(f_v8, [1, 6]), 1)), "V_8 + U_{1,6} control fail")

    # 5. Audit all 1,278 N_8+e against Quintic O-seq theorem + explicit circuit matching on 40 with triangles
    tri_audited = 0
    for mc in cuts:
        rk9 = [0] * 512
        has_tri = None
        for m in range(256):
            rk9[m] = rk_n8[m]
            cl_idx = flat_idx[cl_n8[m]]
            rk9[m | 256] = rk_n8[m] if ((mc >> cl_idx) & 1) else rk_n8[m] + 1
            if pop(m) == 2 and ((mc >> cl_idx) & 1) and has_tri is None:
                pts = [i for i in range(8) if (m >> i) & 1]
                has_tri = (8, pts[0], pts[1])
        f9 = [0] * 6
        for m in range(512):
            sz = pop(m)
            if sz <= 5 and rk9[m] == sz:
                f9[sz] += 1
        g9 = uvec(f9, 1)
        check(g9[4] >= 2 and is_o_seq(clip_top(g9)), f"Quintic theorem fail on N_8+e: {g9}")
        if has_tri is not None and tri_audited < 40:
            audit_triangle_split(Matroid(9, rk9, name=f"N8_ext_{tri_audited}"), has_tri)
            tri_audited += 1

    print(
        f"[CHECK 7 PASS] Triangle splitting & explicit circuit-matching suite: "
        f"R8_GF4_U24, R8_S8_GF4, R8_NonRep_10 (from {len(nonrep_9_cuts)} provably non-rep R_8+e), "
        f"V_8 control (g={g_v8}), all 1,278 R_8+e quintic checks ({tri_audited} explicit matchings)"
    )


def colex_layer(k, count):
    if k == 0:
        return [()] if count >= 1 else []
    res = []

    def gen(deg, max_var, suffix):
        if len(res) >= count:
            return
        if deg == 0:
            res.append(suffix)
            return
        for v in range(max_var + 1):
            gen(deg - 1, v, (v,) + suffix)
            if len(res) >= count:
                return

    v = 0
    while len(res) < count:
        gen(k - 1, v, (v,))
        v += 1
    return res[:count]


def verify_lemma1_and_parallel_ideal():
    # 8a. All contractions of PG(4, q) for q = 2, 3, 4, 5, 8 (testing numerical nested colex lift hypotheses)
    pg_checked = []
    for q in (2, 3, 4, 5, 8):
        g_by_d = {}
        for d in range(1, 6):
            mult = q ** (5 - d)
            f_sim = [1]
            num = den = 1
            for i in range(1, d + 1):
                num *= q ** d - q ** (i - 1)
                den *= (q - 1) * i
                check(num % den == 0, "PG divisibility fail")
                f_sim.append(num // den)
            f_con = [f_sim[i] * (mult ** i) for i in range(d + 1)]
            h_con = h_from_f(f_con)
            g_con = uvec(f_con, 1)
            check(h_con[d] > 0 and is_o_seq(g_con), f"PG(4,{q}) d={d} fail")
            g_by_d[d] = g_con
        for d in range(2, 6):
            for j in range(d):
                check(g_by_d[d - 1][j] <= g_by_d[d][j], f"PG(4,{q}) nesting fail")
        pg_checked.append((q, (q ** 5 - 1) // (q - 1), q ** 4))

    # 8b. Full 370-flat lattice check on PG(4,2) \ L
    P28 = [v for v in range(1, 32) if v not in (1, 2, 3)]
    P28_set = set(P28)
    subspaces_by_rk = [{frozenset({0})}]
    covers = {}
    for rk in range(5):
        nxt = set()
        for U in subspaces_by_rk[rk]:
            covs = set()
            for p in P28:
                if p in U:
                    continue
                U2 = frozenset(U | {u ^ p for u in U})
                covs.add(U2)
                nxt.add(U2)
            covers[U] = sorted(covs, key=lambda s: sorted(s))
        subspaces_by_rk.append(nxt)
    full_U = frozenset(range(32))
    check(subspaces_by_rk[5] == {full_U}, "PG(4,2)\\L span fail")
    pcnt = {U: sum(1 for v in U if v in P28_set) for rk in range(6) for U in subspaces_by_rk[rk]}
    cstar28 = min(28 - pcnt[H] for H in subspaces_by_rk[4])
    check(cstar28 == 14, f"expected c*=14, got {cstar28}")

    fmap = {full_U: [1]}
    gmap = {full_U: [1]}
    for rk in range(4, -1, -1):
        d = 5 - rk
        for U in subspaces_by_rk[rk]:
            arr = [1] + [0] * d
            pu = pcnt[U]
            for G in covers[U]:
                diff = pcnt[G] - pu
                fg = fmap[G]
                for i in range(1, d + 1):
                    arr[i] += diff * fg[i - 1]
            for i in range(1, d + 1):
                check(arr[i] % i == 0, "flat recurrence divisibility fail")
                arr[i] //= i
            fmap[U] = arr
            hU = h_from_f(arr)
            gU = uvec(arr, 1)
            check(hU[d] > 0 and is_o_seq(gU), f"PG(4,2)\\L contraction fail rk={rk}")
            gmap[U] = gU
            for G in covers[U]:
                for j in range(d):
                    check(gmap[G][j] <= gU[j], "PG(4,2)\\L nesting fail")

    # 8c. Explicit monomial pure order ideal construction for asymmetric parallel extension of U_{5,11}
    n_u = 11
    weights = [1, 1, 1, 1, 1, 1, 1, 2, 2, 3, 2]
    a_extra = [w - 1 for w in weights]
    p_poly = [1]
    for w in weights:
        p_poly = poly_mul(p_poly, [1, w])[:6]
    h_target = list(h_from_f(p_poly))

    D_by_k = {}
    for k in range(6):
        d = 5 - k
        g_k = uvec([comb(n_u - k, j) for j in range(d + 1)], 1)
        check(is_o_seq(g_k), f"U_{{5,11}} k={k} fail")
        X_k = {tuple(("x", v) for v in mon) for j in range(d + 1) for mon in colex_layer(j, g_k[j])}
        for mon in X_k:
            for idx in range(len(mon)):
                check(mon[:idx] + mon[idx + 1 :] in X_k, f"X_{k} not order ideal")
        D_by_k[k] = {
            mon + (("z", 0),) * a_z for mon in X_k for a_z in range(d - len(mon) + 1)
        }
    for k in range(5):
        check(D_by_k[k + 1].issubset(D_by_k[k]), f"D_{k+1} nesting fail")

    active_e = [e for e in range(n_u) if a_extra[e] > 0]
    ideal = set()
    for k in range(len(active_e) + 1):
        for I in combinations(active_e, k):
            choices = [()]
            for e in I:
                choices = [c + (("y", e, ke),) for c in choices for ke in range(1, a_extra[e] + 1)]
            for y_part in choices:
                for m in D_by_k[k]:
                    ideal.add(y_part + m)

    deg_counts = [0] * 6
    for mon in ideal:
        deg = len(mon)
        check(deg <= 5, "monomial degree > 5")
        deg_counts[deg] += 1
        for idx in range(deg):
            check(mon[:idx] + mon[idx + 1 :] in ideal, "ideal not divisor-closed")
        if deg < 5:
            check(mon + (("z", 0),) in ideal, "ideal not pure at degree 5")
    check(deg_counts == h_target, f"pure ideal h-vector mismatch: {deg_counts} vs {h_target}")

    print(
        f"[CHECK 8 PASS] Nested colex lift controls: PG(4,q) (q,n,c*)={pg_checked}; "
        f"PG(4,2)\\L ({sum(len(s) for s in subspaces_by_rk)} flats, c*={cstar28}, "
        f"h={list(h_from_f(fmap[frozenset({0})]))}); explicit asymmetric U_{{5,11}} pure ideal "
        f"(size={len(ideal)}, h={deg_counts})"
    )


def verify_explicit_case1_and_corank2():
    """
    CHECK 9: Self-contained monomial-level end-to-end audit of Theorem 2.2
    (Fibre-system purity), Proposition 2.3 (explicit corank-2 pure order ideal),
    and the single-pass Case 1 descending-lexicographic rule (ZERO backtracking).
    """

    def ids_local(s):
        while s:
            b = s & -s
            yield b.bit_length() - 1
            s ^= b

    def bm_local(indices):
        s = 0
        for i in indices:
            s |= 1 << i
        return s

    def emb_local(indices):
        a = [0]
        for i in indices:
            a += [s | (1 << i) for s in a]
        return a

    def msize(M):
        return (len(M) - 1).bit_length()

    def validate_rk(M):
        full = len(M) - 1
        check(len(M) > 0 and not (len(M) & full) and M[0] == 0, "bad rank-table dims")
        for s, v in enumerate(M):
            check(type(v) is int, "non-int rank entry")
            rem = full ^ s
            while rem:
                b = rem & -rem
                rem ^= b
                u = s | b
                if M[u] - v not in (0, 1):
                    raise RuntimeError("bad rank increment")
                more = rem
                while more:
                    c = more & -more
                    more ^= c
                    if M[u] + M[s | c] < v + M[u | c]:
                        raise RuntimeError("bad rank submodularity")

    def mminor(M, contract, keep):
        check(not (contract & keep) and (contract | keep) < len(M), "bad minor masks")
        return tuple(M[contract | x] - M[contract] for x in emb_local(ids_local(keep)))

    def muniform(r, n):
        return tuple(min(r, s.bit_count()) for s in range(1 << n))

    def mdual(M):
        full = len(M) - 1
        return tuple(s.bit_count() - M[-1] + M[full ^ s] for s in range(len(M)))

    def mdirect(M, N):
        return tuple(v + w for w in N for v in M)

    def mparallel(M, i):
        check(M[1 << i] == 1, "parallel extension at loop")
        return M + tuple(M[s | (1 << i)] for s in range(len(M)))

    def mfree_ext(M):
        return M + tuple(min(M[-1], v + 1) for v in M)

    def mfree_coext(M):
        return mdual(mfree_ext(mdual(M)))

    def mcut_ext(M, seeds):
        return M + tuple(
            M[s] + int(not any(M[s | f] == M[s] for f in seeds))
            for s in range(len(M))
        )

    def msparse_paving(r, n, forbidden):
        blocks = tuple(forbidden)
        for i, s in enumerate(blocks):
            check(0 <= s < (1 << n) and s.bit_count() == r, "bad sparse-paving block")
            check(all((s & z).bit_count() <= r - 2 for z in blocks[:i]), "blocks intersect too much")
        bad = set(blocks)
        return tuple(min(r, s.bit_count()) - int(s in bad) for s in range(1 << n))

    def mhseq(M):
        r = M[-1]
        f = [0] * (r + 1)
        for s, v in enumerate(M):
            if v == s.bit_count():
                f[v] += 1
        return tuple(
            sum(f[j] * ((-1) ** (i - j)) * comb(r - j, i - j) for j in range(i + 1))
            for i in range(r + 1)
        )

    def rsig(M):
        n, r = msize(M), M[-1]
        a = [0] * ((n + 1) * (r + 1))
        for s, v in enumerate(M):
            a[s.bit_count() * (r + 1) + v] += 1
        return n, r, tuple(a)

    def ftables(q):
        if q == 4:
            def mul4(a, b):
                zb = (b << 1) ^ (7 if b & 2 else 0)
                return (b if a & 1 else 0) ^ (zb if a & 2 else 0)

            sub = [[a ^ b for b in range(q)] for a in range(q)]
            mul = [[mul4(a, b) for b in range(q)] for a in range(q)]
        else:
            sub = [[(a - b) % q for b in range(q)] for a in range(q)]
            mul = [[(a * b) % q for b in range(q)] for a in range(q)]
        inv = [0] + [mul[a].index(1) for a in range(1, q)]
        return sub, mul, inv

    def mlinear(q, columns):
        sub, mul, inv = ftables(q)
        dim = len(columns[0])
        spans = [(None,) * dim]
        ranks = [0]
        for col in columns:
            old = len(ranks)
            for s in range(old):
                piv = spans[s]
                v = col
                for i in range(dim):
                    a = v[i]
                    if not a:
                        continue
                    row = piv[i]
                    if row is None:
                        newrow = tuple(mul[inv[a]][x] for x in v)
                        spans.append(piv[:i] + (newrow,) + piv[i + 1 :])
                        ranks.append(ranks[s] + 1)
                        break
                    v = tuple(sub[x][mul[a][y]] for x, y in zip(v, row))
                else:
                    spans.append(piv)
                    ranks.append(ranks[s])
        return tuple(ranks)

    def munits(r):
        return [tuple(int(i == j) for i in range(r)) for j in range(r)]

    def hist(I, r):
        a = [0] * (r + 1)
        for m in I:
            j = sum(m)
            check(0 <= j <= r, "monomial degree out of range")
            a[j] += 1
        return tuple(a)

    def mboxes(peaks):
        I = set()
        for p in peaks:
            I.update(product(*(range(x + 1) for x in p)))
        return frozenset(I)

    def mmove(m, i, dx):
        return m[:i] + (m[i] + dx,) + m[i + 1 :]

    def check_pure_ideal(I, degree, label):
        check(bool(I), f"{label}: empty ideal")
        for a in I:
            for i, x in enumerate(a):
                if x and mmove(a, i, -1) not in I:
                    raise RuntimeError(f"{label}: missing predecessor of {a}")
            if not any(mmove(a, i, 1) in I for i in range(len(a))):
                if sum(a) != degree:
                    raise RuntimeError(f"{label}: non-pure peak {a}, expected deg {degree}")

    # 1. Explicit corank-2 construction (Proposition 2.3) on ALL 229 isomorphism classes (n <= 9)
    def corank2_explicit(K):
        N = mdual(K)
        check(N[-1] == 2, "not corank 2")
        live = {i for i in range(msize(K)) if N[1 << i]}
        parts = []
        while live:
            i = min(live)
            cls = {j for j in live if N[(1 << i) | (1 << j)] == 1}
            parts.append(len(cls))
            live -= cls
        parts.sort(reverse=True)
        d = sum(parts) - 2
        peaks = []
        end = 0
        for p in parts[:-1]:
            end += p
            u = end - 1
            peaks.append((u, d - u))
        return mboxes(peaks)

    def check_c2(K):
        I = corank2_explicit(K)
        full = len(K) - 1
        d = K[-1] - sum(K[full ^ (1 << e)] < K[-1] for e in range(msize(K)))
        check_pure_ideal(I, d, "Proposition 2.3 corank-2")
        check(hist(I, K[-1]) == mhseq(K), "Proposition 2.3 h-vector mismatch")

    def int_parts(n, low=1):
        if not n:
            yield ()
        else:
            for p in range(low, n + 1):
                for rest in int_parts(n - p, p):
                    yield (p,) + rest

    c2_classes = 0
    for nonloops in range(2, 10):
        for parts in int_parts(nonloops):
            if len(parts) < 2:
                continue
            classes = []
            off = 0
            for p in parts:
                classes.append(((1 << p) - 1) << off)
                off += p
            base = tuple(min(2, sum(bool(s & c) for c in classes)) for s in range(1 << nonloops))
            for loops in range(10 - nonloops):
                check_c2(mdual(base * (1 << loops)))
                c2_classes += 1
    check(c2_classes == 229, f"expected 229 corank-2 classes, got {c2_classes}")

    # 2. Based matroid + exact single-pass Case 1 descending-lex rule (Section 3.2)
    class BasedM:
        def __init__(self, M, B):
            self.M = M
            self.B = B
            full = len(M) - 1
            n, r = msize(M), M[-1]
            check(0 <= B <= full and B.bit_count() == M[B] == r, "not a basis")
            R = tuple(ids_local(full ^ B))
            k = self.k = len(R)
            self.R = R
            ps = [bm_local(x for x in ids_local(B) if M[(B ^ (1 << x)) | (1 << e)] == r) for e in R]
            self.ps = ps
            actual = emb_local(R)
            end = 1 << k
            self.loc = [tuple(ids_local(s)) for s in range(end)]
            un = self.un = [0] * end
            for s in range(1, end):
                lb = s & -s
                un[s] = un[s ^ lb] | ps[lb.bit_length() - 1]
            self.b = []
            self.U = []
            self.req = []
            self.K = {}
            for s, ii in enumerate(self.loc):
                u = actual[s]
                v = [0] * k
                for i in ii:
                    y = ps[i] & ~un[s ^ (1 << i)]
                    u |= y
                    v[i] = 1 + y.bit_count()
                self.b.append(tuple(v))
                self.req.append(tuple((i, v[i]) for i in ii))
                self.U.append(u)
                if s and M[u] == u.bit_count():
                    area = actual[s] | un[s]
                    N = mminor(M, u, area ^ u)
                    check(
                        N[-1] == un[s].bit_count() - u.bit_count() and msize(N) - N[-1] == len(ii),
                        "Lemma 2.1 minor invariant mismatch",
                    )
                    self.K[s] = N
            self.d = r - sum(M[full ^ (1 << e)] < r for e in range(n))
            check(self.d == un[-1].bit_count(), "active basis count mismatch")

    def desc_deg(k, d):
        if k == 0:
            if d == 0:
                yield ()
        elif k == 1:
            yield (d,)
        else:
            for v in range(d, -1, -1):
                for z in desc_deg(k - 1, d - v):
                    yield (v,) + z

    def anc(D, s, m):
        a = list(D.b[s])
        for i, v in zip(D.loc[s], m):
            a[i] += v
        return tuple(a)

    def mfires(a, req):
        for i, v in req:
            if a[i] < v:
                return False
        return True

    def mres(a, req):
        return tuple(a[i] - v for i, v in req)

    def has_r8_basis(D):
        for s, K in D.K.items():
            if len(D.loc[s]) == 3 and K[-1] == 2:
                if mhseq(K) == (1, 3, 2) and all(D.b[s][i] == 1 for i in D.loc[s]):
                    loc = D.loc[s]
                    if all(
                        ((1 << x) | (1 << y)) not in D.K
                        and D.b[(1 << x) | (1 << y)][x] == 2
                        and D.b[(1 << x) | (1 << y)][y] == 2
                        for x, y in combinations(loc, 2)
                    ):
                        return True
        return False

    def single_pass_case1_fibres(D):
        # Exact single-pass global descending-lex rule of Section 3.2 (ZERO backtracking)
        order_idx = sorted(range(D.k), key=lambda i: (D.ps[i].bit_count(), i))
        rank_pos = {i: p for p, i in enumerate(order_idx)}
        F = {}
        for s in sorted(D.K.keys(), key=lambda s: (len(D.loc[s]), s)):
            K = D.K[s]
            d = K[-1]
            h = mhseq(K)
            loc = D.loc[s]
            if d == 0:
                F[s] = frozenset({(0,) * len(loc)})
                continue
            ordered_loc = tuple(sorted(loc, key=lambda i: rank_pos[i]))
            perm_to_loc = [ordered_loc.index(i) for i in loc]
            surviving = []
            for m_ord in desc_deg(len(loc), d):
                m = tuple(m_ord[p] for p in perm_to_loc)
                a = anc(D, s, m)
                ok = True
                t = (s - 1) & s
                while t:
                    req = D.req[t]
                    if mfires(a, req):
                        if t not in F or mres(a, req) not in F[t]:
                            ok = False
                            break
                    t = (t - 1) & s
                if ok:
                    surviving.append(m)
            chosen = None
            for peaks in combinations(surviving, h[-1]):
                I = mboxes(peaks)
                if hist(I, d) == h:
                    chosen = I
                    break
            if chosen is None:
                return None
            F[s] = chosen
        return F

    def mgrow(k, ok):
        zero = (0,) * k
        check(ok(zero), "origin missing")
        todo = [zero]
        tested = {zero}
        good = {zero}
        while todo:
            a = todo.pop()
            for i in range(k):
                b = mmove(a, i, 1)
                if b not in tested:
                    tested.add(b)
                    if ok(b):
                        todo.append(b)
                        good.add(b)
        return good

    def audit_full_ideal(D, F):
        check(F is not None and set(F) == set(D.K), "bad fibre index set")
        for s, K in D.K.items():
            I = F[s]
            check_pure_ideal(I, K[-1], "fibre")
            check(hist(I, K[-1]) == mhseq(K), "fibre h mismatch")
            for m in I:
                a = anc(D, s, m)
                t = (s - 1) & s
                while t:
                    req = D.req[t]
                    if mfires(a, req):
                        check(t in F and mres(a, req) in F[t], "downward fibre axiom fail")
                    t = (t - 1) & s
            if len(D.loc[s]) == 2:
                check_c2(K)

        def direct_ok(a):
            for t in range(1, len(D.req)):
                req = D.req[t]
                if mfires(a, req):
                    if t not in F or mres(a, req) not in F[t]:
                        return False
            return True

        P = mgrow(D.k, direct_ok)
        check_pure_ideal(P, D.d, "P*(F)")
        check(hist(P, D.M[-1]) == mhseq(D.M), "Theorem 2.2 h-vector mismatch")

        # Independently verify disjoint stratum-product decomposition & exterior D_S purity
        pieces = set()
        full = len(D.loc) - 1
        for s in [0] + sorted(F):
            rest = full ^ s
            indices = D.loc[rest]
            pos = {i: j for j, i in enumerate(indices)}
            rules = [
                tuple((pos[i], D.b[s | q][i]) for i in D.loc[q])
                for q in range(1, len(D.loc))
                if not (q & s)
            ]
            Ds = mgrow(len(indices), lambda c, rr=rules: not any(mfires(c, req) for req in rr))
            w = (D.un[-1] & ~D.un[s]).bit_count()
            check_pure_ideal(Ds, w, "exterior D_S")
            for m in (F[s] if s else ((),)):
                base = anc(D, s, m)
                for c in Ds:
                    a = list(base)
                    for i, x in zip(indices, c):
                        a[i] = x
                    a = tuple(a)
                    if a in pieces:
                        raise RuntimeError("overlapping strata in stratum-product decomposition")
                    pieces.add(a)
        check(pieces == P, "stratum-product decomposition mismatch")
        return len(P)

    # Concrete two-support exterior control
    for M_ex, exp_h in [(muniform(2, 4), (1, 2, 3)), (mparallel(muniform(2, 3), 2), (1, 2, 2))]:
        D_ex = BasedM(M_ex, 3)
        F_ex = single_pass_case1_fibres(D_ex)
        audit_full_ideal(D_ex, F_ex)
        check(mhseq(M_ex) == exp_h, "concrete pair h mismatch")

    # R_8 negative control + R_8 + free point (contains BOTH an R_8 basis AND an avoiding basis!)
    r8_cols = munits(5) + [(1, 1, 1, 1, 0), (1, 1, 1, 0, 1), (1, 1, 0, 1, 1)]
    R8_mat = mlinear(2, r8_cols)
    D_r8 = BasedM(R8_mat, 0b11111)
    check(has_r8_basis(D_r8) and single_pass_case1_fibres(D_r8) is None, "R_8 must fail at standard basis")
    R8_free = mfree_ext(R8_mat)
    validate_rk(R8_free)
    D_r8f_bad = BasedM(R8_free, 0b11111)
    check(has_r8_basis(D_r8f_bad) and single_pass_case1_fibres(D_r8f_bad) is None, "R_8+free must fail on R_8 basis")

    # Build 70 distinct hard rank-5 matroids
    rng = random.Random(518271)
    pair_v = [3 << (2 * i) for i in range(4)]
    v_blocks = [pair_v[i] | pair_v[j] for i, j in combinations(range(4), 2) if (i, j) != (2, 3)]
    V8 = msparse_paving(4, 8, v_blocks)
    V7 = mminor(V8, 0, 127)
    check(mcut_ext(V7, (bm_local((0, 1, 6)), bm_local((2, 3, 6)), 127)) == V8, "Vamos cut check fail")
    v_lift = mfree_coext(V8)
    check(mminor(v_lift, 1 << 8, 255) == V8, "Vamos lift check fail")

    np_lines = [(0, 1, 2), (3, 4, 5), (0, 4, 6), (3, 1, 6), (0, 5, 7), (3, 2, 7), (1, 5, 8), (4, 2, 8)]
    NP = msparse_paving(3, 9, map(bm_local, np_lines))
    nd_lines = [(6, 0, 3), (6, 1, 4), (6, 2, 5), (0, 1, 7), (3, 4, 7), (0, 2, 8), (3, 5, 8), (1, 2, 9), (4, 5, 9)]
    ND = msparse_paving(3, 10, map(bm_local, nd_lines))
    fano = mlinear(2, [tuple((a >> i) & 1 for i in range(3)) for a in range(1, 8)])
    s8_base = munits(4) + [tuple(int(i != j) for i in range(4)) for j in range(3)] + [(1, 1, 1, 1)]
    s8_mat = mlinear(2, s8_base)
    s8_cols = [v + (0,) for v in s8_base] + [(3, 1, 1, 1, 0), (0, 0, 0, 0, 1)]
    M_s8_col = mlinear(4, s8_cols)
    M_s8_con = mlinear(4, s8_cols + [(1, 0, 0, 0, 1)])
    check(mminor(M_s8_con, 0, 255) == s8_mat and mminor(M_s8_con, 0, bm_local((0, 4, 7, 8))) == muniform(2, 4), "GF4 S8+U24 fail")

    mix = mdirect(muniform(3, 5), muniform(2, 3))
    for i in (0, 0, 5):
        mix = mparallel(mix, i)

    named = [
        ("R8-plus-free-point", R8_free),
        ("uniform-5-8", muniform(5, 8)),
        ("uniform-5-10", muniform(5, 10)),
        ("Vamos-free-coextension", v_lift),
        ("Vamos-cut-plus-coloop", mdirect(V8, muniform(1, 1))),
        ("Vamos-lift-weighted", mparallel(v_lift, 1)),
        ("Vamos-coloop-free-ext", mfree_ext(mdirect(V8, muniform(1, 1)))),
        ("non-Pappus-plus-coloops", mdirect(NP, muniform(2, 2))),
        ("non-Pappus-coext-coloop", mdirect(mfree_coext(NP), muniform(1, 1))),
        ("non-Desargues-plus-coloops", mdirect(ND, muniform(2, 2))),
        ("Fano-plus-triangle", mdirect(fano, muniform(2, 3))),
        ("weighted-Fano-dual-coloop", mparallel(mdirect(mdual(fano), muniform(1, 1)), 0)),
        ("GF4-S8-U24-coloop", M_s8_col),
        ("GF4-S8-U24-connected", M_s8_con),
        ("two-comp-asym-weights", mix),
        ("two-comp-asym-weights-loop", mdirect(mix, muniform(0, 1))),
        ("all-coloops-and-loops", mdirect(muniform(5, 5), muniform(0, 4))),
    ]
    for n_sp, goal in ((9, 8), (10, 13), (11, 18)):
        subs = list(map(bm_local, combinations(range(n_sp), 5)))
        rng.shuffle(subs)
        bad = []
        for s in subs:
            if all((s & t).bit_count() <= 3 for t in bad):
                bad.append(s)
                if len(bad) == goal:
                    break
        named.append((f"sparse-paving-{n_sp}-{len(bad)}", msparse_paving(5, n_sp, bad)))

    seen = set()
    total_audited = 0
    total_monomials = 0
    r8_bases_skipped = 0

    def run_one(name, M):
        nonlocal total_audited, total_monomials, r8_bases_skipped
        validate_rk(M)
        check(M[-1] == 5, f"{name}: rank != 5")
        for B, v in enumerate(M):
            if v != 5 or B.bit_count() != 5:
                continue
            D = BasedM(M, B)
            is_r8 = has_r8_basis(D)
            F = single_pass_case1_fibres(D)
            if is_r8:
                check(F is None, f"{name}: R_8 basis unexpectedly succeeded")
                r8_bases_skipped += 1
                continue
            check(F is not None, f"{name}: R_8-avoiding basis failed single-pass Case 1 rule")
            total_monomials += audit_full_ideal(D, F)
            total_audited += 1
            return
        raise RuntimeError(f"{name}: no avoiding basis found")

    for name, M in named:
        run_one(name, M)
        seen.add(rsig(M))

    for q in (3, 4):
        got = 0
        for attempt in range(3000):
            k = (3, 4, 5, 4, 5, 6)[attempt % 6]
            cols = munits(5) + [(1, 1, 0, 0, 0), (1, 2, 0, 0, 0)]
            while len(cols) < 5 + k:
                w = rng.choice((2, 2, 3, 3, 4, 5))
                ii = sorted(rng.sample(range(5), w))
                a = [0] * 5
                a[ii[0]] = 1
                for i in ii[1:]:
                    a[i] = rng.randrange(1, q)
                v = tuple(a)
                if v not in cols:
                    cols.append(v)
            M = mlinear(q, cols)
            check(mminor(M, 0, bm_local((0, 1, 5, 6))) == muniform(2, 4), "missing U_{2,4} line")
            sig = rsig(M)
            if sig in seen:
                continue
            run_one(f"GF{q}-U24-{got+1:02d}", M)
            seen.add(sig)
            got += 1
            if got == 25:
                break
        check(got == 25, "insufficient distinct field examples")

    check(total_audited == 70 and len(seen) == 70 and r8_bases_skipped >= 1, "Check 9 count mismatch")
    print(
        f"[CHECK 9 PASS] Explicit monomial-ideal audit (Thm 2.2, Prop 2.3, single-pass Case 1 rule): "
        f"corank2_classes={c2_classes} (n<=9), rank5_matroids={total_audited} (distinct_sigs={len(seen)}), "
        f"r8_bases_rejected={r8_bases_skipped}, total_Pstar_monomials_verified={total_monomials}"
    )


def main():
    levels = simple_planes()
    verify_case1_triples(levels)
    verify_case1_quadruples_catalogue_free(levels)
    verify_cogirth_ge_6()
    verify_macaulay_and_eq11()
    verify_sign_and_rank4()
    cuts, rk_n8, cl_n8, flat_idx = verify_all_n8_extensions()
    verify_triangle_splitting_and_nonrep_suite(cuts, rk_n8, cl_n8, flat_idx)
    verify_lemma1_and_parallel_ideal()
    verify_explicit_case1_and_corank2()
    print("ALL 9 FINITE CERTIFICATES AND STRUCTURAL CONTROLS PASSED (CATALOGUE-FREE, ZERO-PREPRINT).")


if __name__ == "__main__":
    main()
