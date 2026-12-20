/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset

/-!
# Palomar Challenge: Sharp Matching Counts in Polygon Triangulations

Standalone Lean 4 specification (definitions verbatim as in
`ZigzagTriangulationMatchings/Defs.lean`, matched by `Solution.lean` via `comparator.json`)
for sharp per-size matching bounds in triangulated convex polygons:
- `zigzag_is_triangulation`: attainment of `zigzagGraph n` as a polygon triangulation for `n ≥ 3`.
- `zigzag_matchingCount_bound`: `m_k(G) ≤ m_k(Z_n)` for every polygon triangulation `G` and every `k`.
- `zigzag_matchingCount_eq_iff`: for `n ≥ 6` and `2 ≤ k` with `2k < n`, `m_k(G) = m_k(Z_n) ↔ G ≃g Z_n`.
- `zigzag_matchingCount_recurrence`: the 4-term benchmark recurrence `(1)` for `Z_{s+4}`.
- `zigzag_delete_internal_lt`: strict matching drop `(6)` upon deleting an internal vertex of `Z_{s+4}`.
-/

@[expose] public section

open scoped Classical

namespace ZigzagTriangulationMatchings

/-- Boundary edges of the convex `n`-gon on `Fin n` in cyclic order `0, 1, ..., n - 1`:
two distinct vertices consecutive along the polygon boundary. -/
def IsBoundaryEdge {n : ℕ} (u v : Fin n) : Prop :=
  u ≠ v ∧ ((u.1 + 1 = v.1) ∨ (v.1 + 1 = u.1) ∨
    (u.1 = 0 ∧ v.1 + 1 = n) ∨ (v.1 = 0 ∧ u.1 + 1 = n))

/-- A simple graph on the cyclic vertex set `Fin n` is non-crossing if no two edges
have strictly alternating endpoints `a < b < c < d`. -/
def IsNonCrossing {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ a b c d : Fin n, a < b → b < c → c < d → ¬ (G.Adj a c ∧ G.Adj b d)

/-- A simple graph `G` on `Fin n` is the graph of a triangulated convex `n`-gon
(all boundary edges and triangulation diagonals) when `n ≥ 3`, `G` contains all
boundary edges, `G` is non-crossing, and `G` is maximal among non-crossing graphs
on `Fin n`. -/
def IsPolygonTriangulation {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  3 ≤ n ∧
  (∀ u v : Fin n, IsBoundaryEdge u v → G.Adj u v) ∧
  IsNonCrossing G ∧
  (∀ H : SimpleGraph (Fin n), G ≤ H → IsNonCrossing H → H = G)

/-- The zigzag triangulation graph `Z_n` (square of the path `P_n`) on `Fin n`:
vertices `i` and `j` are adjacent iff their labels differ by `1` or `2`. -/
def zigzagGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := (i.1 + 1 = j.1) ∨ (j.1 + 1 = i.1) ∨ (i.1 + 2 = j.1) ∨ (j.1 + 2 = i.1)
  symm := ⟨fun _ _ h =>
    h.elim (fun h1 => Or.inr (Or.inl h1))
      (fun h => h.elim (fun h2 => Or.inl h2)
        (fun h => h.elim (fun h3 => Or.inr (Or.inr (Or.inr h3)))
          (fun h4 => Or.inr (Or.inr (Or.inl h4)))))⟩
  loopless := ⟨fun i h =>
    h.elim (fun h1 => Nat.succ_ne_self i.1 h1)
      (fun h => h.elim (fun h2 => Nat.succ_ne_self i.1 h2)
        (fun h => h.elim (fun h3 => Nat.ne_of_gt (Nat.lt_succ_of_lt (Nat.lt_succ_self i.1)) h3)
          (fun h4 => Nat.ne_of_gt (Nat.lt_succ_of_lt (Nat.lt_succ_self i.1)) h4)))⟩

/-- The number `m_k(G)` of unordered sets of `k` pairwise vertex-disjoint edges of `G`. -/
noncomputable def matchingCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) : ℕ :=
  ((G.edgeFinset.powersetCard k).filter
    (fun M => ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ v : V, ¬ (v ∈ e₁ ∧ v ∈ e₂))).card

/-- **Claim 1 (Attainment):** For every `n ≥ 3`, there exists a triangulated convex `n`-gon
whose graph is isomorphic to `Z_n`. -/
theorem zigzag_is_triangulation (n : ℕ) (hn : 3 ≤ n) :
    ∃ G : SimpleGraph (Fin n), IsPolygonTriangulation G ∧ Nonempty (G ≃g zigzagGraph n) := by
  sorry

/-- **Claim 2 (Per-Size Upper Bound):** For every polygon triangulation `G` of a convex `n`-gon
and every `k : ℕ`, `m_k(G) ≤ m_k(Z_n)`. -/
theorem zigzag_matchingCount_bound {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : IsPolygonTriangulation G) (k : ℕ) :
    matchingCount G k ≤ matchingCount (zigzagGraph n) k := by
  sorry

/-- **Claim 3 (Per-Size Uniqueness for `2 ≤ k` and `2k < n`):** For every `n ≥ 6`, every polygon
triangulation `G` of a convex `n`-gon, and every `k` with `2 ≤ k` and `2k < n`, equality
`m_k(G) = m_k(Z_n)` holds if and only if `G` is isomorphic to `Z_n`. -/
theorem zigzag_matchingCount_eq_iff {n : ℕ} (hn : 6 ≤ n) (G : SimpleGraph (Fin n))
    (hG : IsPolygonTriangulation G) (k : ℕ) (hk : 2 ≤ k) (hkn : 2 * k < n) :
    matchingCount G k = matchingCount (zigzagGraph n) k ↔ Nonempty (G ≃g zigzagGraph n) := by
  sorry

/-- **Claim 4 (Benchmark Recurrence `(1)`):** For every `s, k : ℕ`, the matching counts of
`Z_{s+4}` satisfy `M_{s+4} = M_{s+3} + x M_{s+2} + x M_{s+1} + x^2 M_s`. -/
theorem zigzag_matchingCount_recurrence (s k : ℕ) :
    matchingCount (zigzagGraph (s + 4)) k =
      match k with
      | 0 => 1
      | 1 => matchingCount (zigzagGraph (s + 3)) 1 +
             matchingCount (zigzagGraph (s + 2)) 0 +
             matchingCount (zigzagGraph (s + 1)) 0
      | k + 2 => matchingCount (zigzagGraph (s + 3)) (k + 2) +
                 matchingCount (zigzagGraph (s + 2)) (k + 1) +
                 matchingCount (zigzagGraph (s + 1)) (k + 1) +
                 matchingCount (zigzagGraph s) k := by
  sorry

/-- **Claim 5 (Internal Vertex Deletion `(6)`):** Deleting any internal vertex `d` (`0 < d < s + 3`)
from `Z_{s+4}` strictly lowers `m_q` below `m_q(Z_{s+3})` for every `1 ≤ q` with `2q ≤ s + 3`. -/
theorem zigzag_delete_internal_lt (s : ℕ) (d : Fin (s + 4)) (hd0 : 0 < d.1) (hd1 : d.1 < s + 3)
    (q : ℕ) (hq : 1 ≤ q) (hqs : 2 * q ≤ s + 3) :
    matchingCount ((zigzagGraph (s + 4)).induce {v : Fin (s + 4) | v ≠ d}) q <
      matchingCount (zigzagGraph (s + 3)) q := by
  sorry

end ZigzagTriangulationMatchings
