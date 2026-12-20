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
# Specification Definitions for `ZigzagTriangulationMatchings`

Verbatim definitions matching `Challenge.lean` for boundary edges, non-crossing graphs on a
convex `n`-gon, polygon triangulations, the zigzag graph `Z_n`, and `k`-matching counts `m_k(G)`.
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

end ZigzagTriangulationMatchings
