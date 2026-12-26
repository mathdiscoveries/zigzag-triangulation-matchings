"""Hermetic exact computation for the zigzag matching-count paper.

Enumerates every triangulation of a convex n-gon for 5 <= n <= NMAX,
computes the matching polynomial of each, and checks the bound, the
uniqueness claim, the four-term recurrence and the comparison table D(i,j).
"""

# Standard Library
from functools import lru_cache
from itertools import product

# First Party
from ouropen_emit import Emitter

NMAX = 10
DMAX = 10
POLY_NS = (6, 7, 8, 9, 10)
PRINT_N = 8


def padd(a, b):
    """Add coefficient lists."""
    out = [0] * max(len(a), len(b))
    for i, c in enumerate(a):
        out[i] += c
    for i, c in enumerate(b):
        out[i] += c
    return out


def pshift(a, s=1):
    """Multiply a coefficient list by x**s."""
    return [0] * s + list(a)


def pscale(a, c):
    """Scale a coefficient list."""
    return [c * x for x in a]


def pmul(a, b):
    """Multiply coefficient lists."""
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def ptrim(a):
    """Drop trailing zeros, keeping at least one entry."""
    a = list(a)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def pget(a, k):
    """Coefficient of x**k."""
    return a[k] if k < len(a) else 0


def matching_poly(n, edges):
    """Matching polynomial of a graph on 0..n-1 (empty matching counted)."""
    adj = [0] * n
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u

    @lru_cache(maxsize=None)
    def f(mask):
        if mask == 0:
            return (1,)
        v = (mask & -mask).bit_length() - 1
        rest = mask & ~(1 << v)
        out = list(f(rest))
        nb = adj[v] & rest
        while nb:
            u = (nb & -nb).bit_length() - 1
            nb &= nb - 1
            out = padd(out, pshift(f(rest & ~(1 << u))))
        return tuple(out)

    return ptrim(f((1 << n) - 1))


def triangulations(i, j):
    """Diagonal sets of all triangulations of the polygon i, ..., j."""
    if j - i < 2:
        return [frozenset()]
    out = []
    for m in range(i + 1, j):
        for left, right in product(triangulations(i, m),
                                   triangulations(m, j)):
            extra = set()
            if m - i > 1:
                extra.add((i, m))
            if j - m > 1:
                extra.add((m, j))
            out.append(frozenset(left | right | extra))
    return out


def all_triangulations(n):
    """Edge lists of all triangulations of the convex n-gon."""
    sides = {(k, k + 1) for k in range(n - 1)} | {(0, n - 1)}
    seen = set()
    for diag in triangulations(0, n - 1):
        diag = {d for d in diag if d != (0, n - 1)}
        seen.add(frozenset(sides | diag))
    return [sorted(s) for s in seen]


def zigzag_edges(n):
    """Edges of the square of the path on n vertices."""
    return [(a, b) for a in range(n) for b in range(a + 1, n)
            if b - a in (1, 2)]


def is_zigzag_graph(n, edges):
    """Exact graph isomorphism test against the zigzag graph Z_n (n >= 5)."""
    if len(edges) != 2 * n - 3:
        return False
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    ends = [v for v in range(n) if len(adj[v]) == 2]
    if len(ends) != 2:
        return False
    for start in ends:
        nbs = sorted(adj[start])
        for second in nbs:
            order = [start, second]
            used = {start, second}
            while len(order) < n:
                common = [w for w in adj[order[-1]] & adj[order[-2]]
                          if w not in used]
                if len(common) != 1:
                    break
                order.append(common[0])
                used.add(common[0])
            if len(order) == n:
                pos = {v: idx for idx, v in enumerate(order)}
                if all(abs(pos[u] - pos[v]) in (1, 2) for u, v in edges):
                    return True
    return False


def zig_polys(smax):
    """M_0, ..., M_smax via recurrence (1)."""
    m = [[1], [1], [1, 1], [1, 3]]
    for s in range(4, smax + 1):
        v = padd(m[s - 1], pshift(m[s - 2]))
        v = padd(v, pshift(m[s - 3]))
        v = padd(v, pshift(m[s - 4], 2))
        m.append(ptrim(v))
    return m


def poly_tex(a):
    """Render a coefficient list as TeX."""
    return ' & '.join(str(c) for c in a)


def main() -> None:
    e = Emitter()
    zig = zig_polys(max(NMAX + 2, 2 * DMAX))
    # Recurrence (1) against brute force on the actual graphs.
    for s in range(1, NMAX + 1):
        brute = matching_poly(s, zigzag_edges(s))
        e.check(f'zig_brute_{s}', brute == zig[s], f'{brute} vs {zig[s]}')
    e.emit('zig_recurrence_orders', NMAX,
           note='input_param: orders checked for recurrence')
    # Exhaustive bound and uniqueness checks.
    total_tri = 0
    total_pairs = 0
    strict_pairs = 0
    unique_pairs = 0
    total_zig_tri = 0
    for n in range(5, NMAX + 1):
        tris = all_triangulations(n)
        e.check(f'catalan_{n}', len(tris) == catalan(n - 2),
                f'{len(tris)} triangulations')
        total_tri += len(tris)
        target = zig[n]
        # Count triangulations realising the zigzag via exact isomorphism test.
        zcount = 0
        bad_bound = 0
        bad_unique = 0
        for ed in tris:
            poly = matching_poly(n, ed)
            iszig = is_zigzag_graph(n, ed)
            for k in range(max(len(poly), len(target))):
                total_pairs += 1
                if pget(poly, k) > pget(target, k):
                    bad_bound += 1
                if n >= 6 and k >= 2 and 2 * k < n:
                    unique_pairs += 1
                    if pget(poly, k) == pget(target, k):
                        if not iszig:
                            bad_unique += 1
                    else:
                        strict_pairs += 1
            if iszig:
                zcount += 1
        e.check(f'bound_{n}', bad_bound == 0, f'{bad_bound} violations')
        e.check(f'unique_{n}', bad_unique == 0, f'{bad_unique} violations')
        total_zig_tri += zcount
        # Zigzag triangulations: 2 labelled up to dihedral action; count
        # of labelled triangulations whose graph is isomorphic to Z_n.
        e.check(f'nzig_is_n_{n}', zcount == n, f'{zcount} zigzags')
        if n % 2 == 0:
            kk = n // 2
            ties = sum(
                1 for ed in tris
                if pget(matching_poly(n, ed), kk) == pget(target, kk))
            e.check(f'tie_exceeds_zigzag_{n}', ties > zcount)
            e.emit(f'ntie_{n}', ties,
                   note=f'triangulations attaining m_{kk}(Z_{n})')
        e.emit(f'ntri_{n}', len(tris), note=f'triangulations of the {n}-gon')
        e.emit(f'nzig_{n}', zcount,
               note=f'labelled triangulations isomorphic to Z_{n}')
    e.emit('total_tri', total_tri, note='triangulations enumerated')
    e.emit('total_pairs', total_pairs, note='(triangulation, k) bound checks')
    e.emit('unique_pairs', unique_pairs,
           note='(triangulation, k) checks in the uniqueness range')
    e.emit('strict_pairs', strict_pairs,
           note='uniqueness-range checks with strict inequality')
    e.emit('nmax', NMAX, note='input_param: largest polygon order enumerated')
    # Table of M_s.
    rows = []
    for s in range(4, NMAX + 1):
        rows.append(f'{s} & ' + ' & '.join(
            str(pget(zig[s], k)) for k in range(0, NMAX // 2 + 1)) + r' \\')
    e.emit_table('mtable_rows', '\n'.join(rows))
    e.emit_table(
        'mtable_header', '$s$ & ' + ' & '.join(
            f'$m_{k}$' for k in range(0, NMAX // 2 + 1)) + r' \\')
    for k in range(0, 6):
        e.emit(f'z{PRINT_N}_{k}', pget(zig[PRINT_N], k),
               note=f'm_{k}(Z_{PRINT_N})')
    # Comparison polynomials D(i, j).
    def C(i, j):
        t = padd(pmul(zig[i], zig[j - 1]), pmul(zig[i - 1], zig[j]))
        return padd(t, pscale(pmul(zig[i - 1], zig[j - 1]), -1))

    dtab = {}
    ok_all = True
    for i in range(2, DMAX + 1):
        for j in range(i, DMAX + 1):
            ell = i + j - 1
            if ell + 1 > len(zig) - 1:
                continue
            d = padd(padd(zig[ell], zig[ell - 1]), pshift(zig[ell - 2]))
            d = padd(d, pscale(C(i, j), -2))
            d = ptrim(d)
            dtab[(i, j)] = d
            nonneg = all(c >= 0 for c in d) and d[0] == 0
            pos = all(pget(d, q) > 0 for q in range(1, (ell - 1) // 2 + 1))
            ok_all = ok_all and nonneg and pos
            e.check(f'D_{i}_{j}', nonneg and pos, str(d))
    e.emit('d_cases', len(dtab), note='pairs (i, j) with D(i, j) verified')
    e.emit('d_max', DMAX, note='input_param: largest i, j for D table')
    e.emit('l_max', max(i + j - 1 for i, j in dtab),
           note='largest ell = i + j - 1 checked in D table')
    drows = []
    for (i, j) in [(2, 2), (2, 3), (2, 4), (2, 5), (3, 3), (3, 4), (3, 5),
                   (4, 4), (4, 5), (5, 5)]:
        d = dtab[(i, j)]
        drows.append(f'{i} & {j} & ' + ', '.join(str(c) for c in d[1:])
                     + r' \\')
    e.emit_table('dtable_rows', '\n'.join(drows))
    e.emit_table('dtable_header',
                 r'$i$ & $j$ & coefficients of $x, x^2, \ldots$ \\')
    e.check('D_all', ok_all)
    # Deletion fact (6): deleting an internal vertex of Z_s drops m_q.
    del_cases = 0
    s_checked_max = 0
    for s in range(4, NMAX + 2):
        s_checked_max = s
        for d in range(1, s - 1):
            keep = [v for v in range(s) if v != d]
            idx = {v: t for t, v in enumerate(keep)}
            ed = [(idx[a], idx[b]) for a, b in zigzag_edges(s)
                  if a != d and b != d]
            p = matching_poly(s - 1, ed)
            for q in range(1, (s - 1) // 2 + 1):
                del_cases += 1
                e.check(f'delete_{s}_{d}_{q}', pget(p, q) < pget(zig[s - 1], q))
    e.emit('s_max', s_checked_max,
           note='largest order s checked for internal deletion')
    e.emit('delete_cases', del_cases,
           note='(s, d, q) internal-deletion checks')
    box_zig, box_fan = box1_demo()
    fan8 = [(0, k) for k in range(1, 8)] + [(k, k + 1) for k in range(1, 7)]
    e.check('box_zigzag_8',
            box_zig == [1, 13, 46, 43, 5]
            and matching_poly(8, zigzag_edges(8)) == [1, 13, 46, 43, 5])
    e.check('box_fan_8',
            box_fan == [1, 13, 40, 34, 4]
            and matching_poly(8, fan8) == [1, 13, 40, 34, 4])
    for k in range(1, 5):
        e.emit(f'f8_{k}', pget(matching_poly(8, fan8), k),
               note=f'm_{k}(fan on 8 vertices)')
    e.save()
    print(f'COMPUTE CHECK: PASS ({len(e.checks)} checks)')


def mpoly(n, edges):
    adj = {v: {u for e in edges for u in e
               if v in e and u != v}
           for v in range(n)}
    def f(vs):
        if not vs:
            return [1]
        v = min(vs)
        r = vs - {v}
        out = list(f(r))
        for u in adj[v] & r:
            g = f(r - {u})
            out += [0] * (len(g) + 1 - len(out))
            for i, c in enumerate(g):
                out[i + 1] += c
        return out
    return f(frozenset(range(n)))


def box1_demo():
    zig = [(a, b) for a in range(8)
           for b in range(a + 1, 8) if b - a < 3]
    fan = ([(0, k) for k in range(1, 8)]
           + [(k, k + 1) for k in range(1, 7)])
    print(mpoly(8, zig))
    print(mpoly(8, fan))
    return mpoly(8, zig), mpoly(8, fan)


def catalan(m):
    """Catalan number C_m."""
    out = 1
    for i in range(m):
        out = out * 2 * (2 * i + 1) // (i + 2)
    return out


if __name__ == '__main__':
    main()
