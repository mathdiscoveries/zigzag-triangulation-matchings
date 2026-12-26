#!/usr/bin/env python3
"""Proof dependency architecture figure (full text width, 300 DPI).

Left: supporting building blocks. Middle: main theorems and induction.
Right: verification tiers (pure-kernel Lean 4 and exhaustive replay).
"""

# Standard Library
from pathlib import Path

# Third Party
import matplotlib

matplotlib.use('Agg')
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.patches import FancyArrowPatch, FancyBboxPatch  # noqa: E402

HERE = Path(__file__).resolve().parent
W, H = 6.9, 3.25

NAVY = '#1B4F72'
GOLD = '#D49B1A'
GREEN = '#1E6B45'
GREEN_BG = '#EAF5EF'
AMBER_BG = '#FDF6E7'
TINT = '#EDF3F7'
MUTED = '#4A5568'
INK = '#1A1A1A'

plt.rcParams.update({
    'font.family': 'DejaVu Sans',
    'mathtext.fontset': 'dejavusans',
    'text.color': INK,
})


def box(ax, x, y, w, h, edge, fill, lw=0.9):
    ax.add_patch(
        FancyBboxPatch((x, y), w, h, boxstyle='round,pad=0.01,'
                       'rounding_size=0.05', linewidth=lw, edgecolor=edge,
                       facecolor=fill, zorder=1))


def arrow(ax, x0, y0, x1, y1, color=MUTED):
    ax.add_patch(
        FancyArrowPatch((x0, y0), (x1, y1), arrowstyle='-|>',
                        mutation_scale=8.5, lw=1.0, color=color, zorder=3))


def label(ax, x, y, text, **kw):
    kw.setdefault('fontsize', 7.6)
    kw.setdefault('va', 'center')
    ax.text(x, y, text, **kw)


def main():
    fig = plt.figure(figsize=(W, H), dpi=300)
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(0, W)
    ax.set_ylim(0, H)
    ax.axis('off')

    label(ax, 0.12, 3.07, 'Building blocks', weight='bold', color=NAVY,
          fontsize=8.5)
    label(ax, 2.55, 3.07, 'Main theorems', weight='bold', color=NAVY,
          fontsize=8.5)
    label(ax, 5.05, 3.07, 'Verification', weight='bold', color=NAVY,
          fontsize=8.5)

    # Left column: building blocks
    box(ax, 0.10, 2.38, 2.12, 0.48, GOLD, AMBER_BG)
    label(ax, 0.18, 2.70, 'Hamiltonian cycle of $Z_n$', weight='bold')
    label(ax, 0.18, 2.50, 'Cyclic ear-strip construction', fontsize=7.0,
          color=MUTED)

    box(ax, 0.10, 1.66, 2.12, 0.56, GOLD, AMBER_BG)
    label(ax, 0.18, 2.04, 'Prop. 4: Recurrence for $M_s$', weight='bold')
    label(ax, 0.18, 1.82, r'$M_s=M_{s-1}+xM_{s-2}+xM_{s-3}+x^2M_{s-4}$',
          fontsize=6.5, color=MUTED)

    box(ax, 0.10, 0.90, 2.12, 0.60, GOLD, AMBER_BG)
    label(ax, 0.18, 1.32, 'Lemmas 6-8 (written + helpers)', weight='bold')
    label(ax, 0.18, 1.07, r'Join, $D(i,j)\succeq 0$, noncrossing',
          fontsize=6.9, color=MUTED)

    box(ax, 0.10, 0.16, 2.12, 0.56, GOLD, AMBER_BG)
    label(ax, 0.18, 0.54, 'Lemma 5: Internal deletion', weight='bold')
    label(ax, 0.18, 0.32, r'$m_q(Z_s - d) < m_q(Z_{s-1})$', fontsize=7.0,
          color=MUTED)

    # Middle column: main theorems
    box(ax, 2.55, 2.38, 2.12, 0.48, NAVY, TINT)
    label(ax, 2.63, 2.70, 'Theorem 1 (Attainment)', weight='bold', color=NAVY)
    label(ax, 2.63, 2.50, r'$Z_n$ is a triangulation ($n\geq 3$)',
          fontsize=7.0)

    box(ax, 2.55, 1.24, 2.12, 0.78, NAVY, TINT)
    label(ax, 2.63, 1.84, 'Theorem 2 (Zigzag Bound)', weight='bold',
          color=NAVY)
    label(ax, 2.63, 1.60, r'$m_k(G) \leq m_k(Z_n)$ for all $k\geq 0$',
          fontsize=7.1)
    label(ax, 2.63, 1.38, 'Ear-removal induction (Cases A & B)',
          fontsize=6.8, color=MUTED)

    box(ax, 2.55, 0.16, 2.12, 0.78, NAVY, TINT)
    label(ax, 2.63, 0.76, 'Theorem 3 (Equality Case)', weight='bold',
          color=NAVY)
    label(ax, 2.63, 0.52, r'$m_k(G)=m_k(Z_n)\Leftrightarrow G\cong Z_n$', fontsize=7.0)
    label(ax, 2.63, 0.30, r'$n\geq 6$, $2\leq k$, $2k<n$ (Case B + Lem. 5)',
          fontsize=6.7, color=MUTED)

    # Right column: verification tiers
    box(ax, 5.02, 1.48, 1.78, 1.38, GREEN, GREEN_BG)
    label(ax, 5.10, 2.68, 'Pure-kernel Lean 4', weight='bold', color=GREEN)
    label(ax, 5.10, 2.38, '5 of 5 compared', color=GREEN, fontsize=7.3)
    label(ax, 5.10, 2.14, 'declarations:', color=GREEN, fontsize=7.3)
    label(ax, 5.10, 1.88, 'Thms 1-3, Prop. 4, Lem. 5', color=GREEN,
          fontsize=6.7)
    label(ax, 5.10, 1.64, '42 audited; std axioms', color=GREEN,
          fontsize=6.7)

    box(ax, 5.02, 0.16, 1.78, 1.08, NAVY, TINT)
    label(ax, 5.10, 1.04, 'Exhaustive replay', weight='bold', color=NAVY)
    label(ax, 5.10, 0.76, '2,052 triangulations,', color=NAVY, fontsize=7.1)
    label(ax, 5.10, 0.52, r'$5\leq n\leq 10$; 45 $D(i,j)$', color=NAVY,
          fontsize=7.1)
    label(ax, 5.10, 0.29, '154 deletion checks (compute.py)', color=MUTED,
          fontsize=6.6)

    # True mathematical dependency arrows
    # Hamiltonian cycle -> Theorem 1 (standalone)
    arrow(ax, 2.24, 2.62, 2.53, 2.62)
    # Prop. 4 -> Lemmas 6-8 (vertical down) and -> Theorem 2
    arrow(ax, 1.16, 1.64, 1.16, 1.52)
    arrow(ax, 2.24, 1.90, 2.53, 1.76)
    # Lemmas 6-8 -> Theorem 2
    arrow(ax, 2.24, 1.28, 2.53, 1.48)
    # Theorem 2 (Case B equality) -> Theorem 3
    arrow(ax, 3.61, 1.22, 3.61, 0.96)
    # Lemma 5 -> Theorem 3
    arrow(ax, 2.24, 0.44, 2.53, 0.44)

    # Verification arrows (from Theorems 1-3 to Verification)
    arrow(ax, 4.69, 2.56, 5.00, 2.38, color=GREEN)
    arrow(ax, 4.69, 1.74, 5.00, 1.98, color=GREEN)
    arrow(ax, 4.69, 1.46, 5.00, 0.92, color=NAVY)
    arrow(ax, 4.69, 0.55, 5.00, 0.55, color=NAVY)

    fig.savefig(HERE / 'discovery_architecture.png', dpi=300)


if __name__ == '__main__':
    main()
