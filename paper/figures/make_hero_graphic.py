#!/usr/bin/env python3
"""Page-1 hero graphic (1:1 print scale, 6.51in x 1.60in, 300 DPI).

(a) the zigzag triangulation Z_8 drawn on a convex octagon,
(b) the fan triangulation of the same octagon,
(c) their matching polynomials, with the coefficientwise comparison.
"""

# Standard Library
from math import cos, pi, sin
from pathlib import Path

# Third Party
import matplotlib

matplotlib.use('Agg')
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.patches import FancyBboxPatch  # noqa: E402

HERE = Path(__file__).resolve().parent
W, H = 6.51, 1.60
N = 8

NAVY = '#1B4F72'
GOLD = '#D49B1A'
GREEN = '#1E6B45'
GREEN_BG = '#EAF5EF'
TINT = '#EDF3F7'
MUTED = '#4A5568'
INK = '#1A1A1A'

plt.rcParams.update({
    'font.family': 'DejaVu Sans',
    'mathtext.fontset': 'dejavusans',
    'text.color': INK,
})


def mpoly(n, edges):
    """Matching polynomial coefficients (empty matching counted once)."""
    adj = {v: set() for v in range(n)}
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)

    def f(vs):
        if not vs:
            return [1]
        v = min(vs)
        rest = vs - {v}
        out = list(f(rest))
        for u in adj[v] & rest:
            g = f(rest - {u})
            out += [0] * (len(g) + 1 - len(out))
            for i, c in enumerate(g):
                out[i + 1] += c
        return out

    out = f(frozenset(range(n)))
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def zigzag_edges(n):
    """Edges of the square of the path with labels 0, ..., n-1."""
    return [(a, b) for a in range(n) for b in range(a + 1, n)
            if b - a in (1, 2)]


def fan_edges(n):
    """Fan: apex 0 joined to the path 1, ..., n-1."""
    return [(0, k) for k in range(1, n)] + [(k, k + 1)
                                            for k in range(1, n - 1)]


def cyclic_order(n):
    """Zigzag labels around the polygon: even indices up, odd down."""
    return list(range(0, n, 2)) + list(range(n - 1 if n % 2 == 0 else n - 2,
                                             0, -2))


def draw_polygon(ax, cx, cy, r, order, edges, color):
    pos = {}
    for t, v in enumerate(order):
        ang = pi / 2 + 2 * pi * t / len(order)
        pos[v] = (cx + r * cos(ang), cy + r * sin(ang))
    for k in range(len(order)):
        a, b = order[k], order[(k + 1) % len(order)]
        ax.plot(*zip(pos[a], pos[b]), color=NAVY, lw=1.3, zorder=2)
    cyc = {frozenset((order[k], order[(k + 1) % len(order)]))
           for k in range(len(order))}
    for u, v in edges:
        if frozenset((u, v)) not in cyc:
            ax.plot(*zip(pos[u], pos[v]), color=color, lw=0.9, zorder=2)
    for v, (x, y) in pos.items():
        ax.plot([x], [y], 'o', ms=3.2, color=NAVY, zorder=3)


def box(ax, x, y, w, h, edge, fill):
    ax.add_patch(
        FancyBboxPatch((x, y), w, h, boxstyle='round,pad=0.01,'
                       'rounding_size=0.05', linewidth=0.9, edgecolor=edge,
                       facecolor=fill, zorder=1))


def main():
    fig = plt.figure(figsize=(W, H), dpi=300)
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(0, W)
    ax.set_ylim(0, H)
    ax.axis('off')
    zz, fan = zigzag_edges(N), fan_edges(N)
    pz, pf = mpoly(N, zz), mpoly(N, fan)
    box(ax, 0.04, 0.04, 1.95, 1.52, NAVY, TINT)
    box(ax, 2.05, 0.04, 1.95, 1.52, NAVY, TINT)
    box(ax, 4.06, 0.04, 2.41, 1.52, GREEN, GREEN_BG)
    ax.text(0.15, 1.42, r'(a) Zigzag $Z_8$', fontsize=8.4, weight='bold',
            color=NAVY, va='center')
    ax.text(2.16, 1.42, r'(b) Fan triangulation', fontsize=8.4,
            weight='bold', color=NAVY, va='center')
    draw_polygon(ax, 1.02, 0.70, 0.58, cyclic_order(N), zz, GOLD)
    draw_polygon(ax, 3.03, 0.70, 0.58, list(range(N)), fan, MUTED)
    ax.text(4.17, 1.42, r'(c) Matchings of each size', fontsize=8.4,
            weight='bold', color=GREEN, va='center')
    ax.text(4.17, 1.12, r'$k$', fontsize=8.2, va='center')
    ax.text(4.17, 0.84, r'$m_k(Z_8)$', fontsize=8.2, va='center',
            color=GOLD, weight='bold')
    ax.text(4.17, 0.56, r'$m_k(\mathrm{fan})$', fontsize=8.2, va='center',
            color=MUTED, weight='bold')
    for k in range(5):
        x = 4.97 + 0.31 * k
        ax.text(x, 1.12, str(k), fontsize=8.2, ha='center', va='center')
        ax.text(x, 0.84, str(pz[k] if k < len(pz) else 0), fontsize=8.2,
                ha='center', va='center', color=GOLD, weight='bold')
        ax.text(x, 0.56, str(pf[k] if k < len(pf) else 0), fontsize=8.2,
                ha='center', va='center', color=MUTED)
    ax.text(4.17, 0.24, r'$m_k(G)\leq m_k(Z_n)$ for every triangulation $G$',
            fontsize=8.0, va='center', color=GREEN)
    fig.savefig(HERE / 'hero_graphic.png', dpi=300)


if __name__ == '__main__':
    main()
