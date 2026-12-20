/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import ZigzagTriangulationMatchings.Defs
public import ZigzagTriangulationMatchings.Matching

import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Benchmark Zigzag Graph `Z_n`, Attainment, Recurrence `(1)`, Inequality `(2)`, and Deletion `(6)`

Establishes all benchmark results for `zigzagGraph n` (`Z_n`):
1. Explicit cyclic embedding `zigzagEmbedding n : Fin n ≃ Fin n` (evens ascending, odds descending)
   realizing `Z_n` as a convex polygon triangulation for every `n ≥ 3` (`zigzag_is_triangulation`).
2. Benchmark matching recurrence `(1)` (`zigzag_matchingCount_recurrence`) and computable mirror
   `zigM n k = matchingCount (zigzagGraph n) k`.
3. Nonnegativity and strict positivity `(2)` of the comparison polynomial `zigD i j q` for all
   `i, j ≥ 2` and `1 ≤ q ≤ ⌊(i + j - 2) / 2⌋`.
4. Strict matching drop `(6)` upon deleting any internal vertex `d` (`0 < d < s + 3`) of `Z_{s+4}`
   (`zigzag_delete_internal_lt`), using the cyclic boundary Hamiltonian cycle of `zigzagTriang`.
5. Automorphism reversal and degree-2 end characterization of `Z_m` (`m ≥ 4`).
-/

@[expose] public section

open scoped Classical

namespace ZigzagTriangulationMatchings

/-! ## 1. Cyclic Embedding Realizing `Z_n` as a Convex Polygon Triangulation -/

/-- Position in the cyclic order `(0, 2, 4, ..., 5, 3, 1)` of vertex `i : Fin n` of `Z_n`. -/
def zigzagPos (n : ℕ) (i : Fin n) : Fin n :=
  if h : i.1 % 2 = 0 then
    ⟨i.1 / 2, by omega⟩
  else
    ⟨n - 1 - i.1 / 2, by omega⟩

/-- Inverse of `zigzagPos n`: maps cyclic polygon position `p : Fin n` to its `Z_n` label. -/
def zigzagInv (n : ℕ) (p : Fin n) : Fin n :=
  if h : p.1 < (n + 1) / 2 then
    ⟨2 * p.1, by omega⟩
  else
    ⟨2 * (n - 1 - p.1) + 1, by omega⟩

/-- Bijection between `Z_n` labels and cyclic boundary positions of the zigzag triangulation. -/
def zigzagEmbedding (n : ℕ) : Fin n ≃ Fin n where
  toFun := zigzagPos n
  invFun := zigzagInv n
  left_inv i := by
    ext
    by_cases h1 : i.1 % 2 = 0
    · simp only [zigzagPos, zigzagInv, h1, ↓reduceDIte]
      have hlt : i.1 / 2 < (n + 1) / 2 := by have := i.2; omega
      simp only [hlt, ↓reduceDIte]
      omega
    · simp only [zigzagPos, zigzagInv, h1, ↓reduceDIte]
      have hge : ¬ (n - 1 - i.1 / 2 < (n + 1) / 2) := by have := i.2; omega
      simp only [hge, ↓reduceDIte]
      omega
  right_inv p := by
    ext
    by_cases h1 : p.1 < (n + 1) / 2
    · simp only [zigzagPos, zigzagInv, h1, ↓reduceDIte]
      have hev : (2 * p.1) % 2 = 0 := by omega
      simp only [hev, ↓reduceDIte]
      omega
    · simp only [zigzagPos, zigzagInv, h1, ↓reduceDIte]
      have hodd : ¬ ((2 * (n - 1 - p.1) + 1) % 2 = 0) := by omega
      simp only [hodd, ↓reduceDIte]
      have := p.2; omega

/-- The explicit polygon triangulation graph on `Fin n` isomorphic to `Z_n`. -/
def zigzagTriang (n : ℕ) : SimpleGraph (Fin n) :=
  (zigzagGraph n).comap (zigzagEmbedding n).symm

/-- Canonical graph isomorphism `zigzagTriang n ≃g zigzagGraph n`. -/
def zigzagTriangIso (n : ℕ) : zigzagTriang n ≃g zigzagGraph n where
  toEquiv := (zigzagEmbedding n).symm
  map_rel_iff' := Iff.rfl

lemma zigzagTriang_boundary {n : ℕ} (hn : 3 ≤ n) {u v : Fin n} (huv : IsBoundaryEdge u v) :
    (zigzagTriang n).Adj u v := by
  change (zigzagGraph n).Adj (zigzagInv n u) (zigzagInv n v)
  dsimp [zigzagGraph, zigzagInv]
  rcases huv with ⟨hne, h1 | h2 | ⟨h0, hn1⟩ | ⟨h0, hn1⟩⟩ <;>
    (split_ifs <;> dsimp only at * <;> omega)

lemma zigzagTriang_nonCrossing (n : ℕ) : IsNonCrossing (zigzagTriang n) := by
  intro a b c d hab hbc hcd ⟨hac, hbd⟩
  change (zigzagGraph n).Adj (zigzagInv n a) (zigzagInv n c) at hac
  change (zigzagGraph n).Adj (zigzagInv n b) (zigzagInv n d) at hbd
  dsimp [zigzagGraph, zigzagInv] at hac hbd
  have hab' : a.1 < b.1 := hab
  have hbc' : b.1 < c.1 := hbc
  have hcd' : c.1 < d.1 := hcd
  split_ifs at hac hbd <;> dsimp only at hac hbd <;> omega

lemma zigzagTriang_maximal {n : ℕ} (H : SimpleGraph (Fin n))
    (hle : zigzagTriang n ≤ H) (hnc : IsNonCrossing H) : H = zigzagTriang n := by
  apply le_antisymm _ hle
  intro p q hpq
  by_contra hnot
  have hpq_ne : p ≠ q := H.ne_of_adj hpq
  let u : Fin n := zigzagInv n p
  let v : Fin n := zigzagInv n q
  have huv_ne : u ≠ v := fun h => hpq_ne ((zigzagEmbedding n).symm.injective h)
  have hnot_z : ¬ (zigzagGraph n).Adj u v := hnot
  -- WLOG u.1 < v.1 (by symmetry of H and zigzagTriang).
  have hstep : ∀ (p q : Fin n), H.Adj p q → ¬ (zigzagTriang n).Adj p q →
      (zigzagInv n p).1 < (zigzagInv n q).1 → False := by
    intro p q hpq hnot hlt
    let u := zigzagInv n p
    let v := zigzagInv n q
    have hgap : u.1 + 3 ≤ v.1 := by
      change ¬ ((u.1 + 1 = v.1) ∨ (v.1 + 1 = u.1) ∨ (u.1 + 2 = v.1) ∨ (v.1 + 2 = u.1)) at hnot
      omega
    let u1 : Fin n := ⟨u.1 + 1, by omega⟩
    let u2 : Fin n := ⟨u.1 + 2, by omega⟩
    let r1 : Fin n := zigzagPos n u1
    let r2 : Fin n := zigzagPos n u2
    have hr12_z : (zigzagTriang n).Adj r1 r2 := by
      change (zigzagGraph n).Adj ((zigzagEmbedding n).symm (zigzagEmbedding n u1))
        ((zigzagEmbedding n).symm (zigzagEmbedding n u2))
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      left; rfl
    have hr12_H : H.Adj r1 r2 := hle hr12_z
    have hp_eq : p = zigzagPos n u := ((zigzagEmbedding n).apply_symm_apply p).symm
    have hq_eq : q = zigzagPos n v := ((zigzagEmbedding n).apply_symm_apply q).symm
    by_cases hu_even : u.1 % 2 = 0
    · have hp_lt_r2 : p < r2 := by
        rw [Fin.lt_def, hp_eq]; dsimp [r2, u2, zigzagPos]; split_ifs <;> dsimp only at * <;> omega
      have hr2_lt_q : r2 < q := by
        rw [Fin.lt_def, hq_eq]; dsimp [r2, u2, zigzagPos]; split_ifs <;> dsimp only at * <;> omega
      have hq_lt_r1 : q < r1 := by
        rw [Fin.lt_def, hq_eq]; dsimp [r1, u1, zigzagPos]; split_ifs <;> dsimp only at * <;> omega
      exact hnc p r2 q r1 hp_lt_r2 hr2_lt_q hq_lt_r1 ⟨hpq, (H.adj_comm _ _).mp hr12_H⟩
    · have hr1_lt_q : r1 < q := by
        rw [Fin.lt_def, hq_eq]; dsimp [r1, u1, zigzagPos]; split_ifs <;> dsimp only at * <;> omega
      have hq_lt_r2 : q < r2 := by
        rw [Fin.lt_def, hq_eq]; dsimp [r2, u2, zigzagPos]; split_ifs <;> dsimp only at * <;> omega
      have hr2_lt_p : r2 < p := by
        rw [Fin.lt_def, hp_eq]; dsimp [r2, u2, zigzagPos]; split_ifs <;> dsimp only at * <;> omega
      exact hnc r1 q r2 p hr1_lt_q hq_lt_r2 hr2_lt_p ⟨hr12_H, (H.adj_comm _ _).mp hpq⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv_ne) with hlt | hgt
  · exact hstep p q hpq hnot hlt
  · exact hstep q p ((H.adj_comm _ _).mp hpq) (fun h => hnot (((zigzagTriang n).adj_comm _ _).mp h)) hgt

lemma zigzagTriang_isPolygonTriangulation {n : ℕ} (hn : 3 ≤ n) :
    IsPolygonTriangulation (zigzagTriang n) :=
  ⟨hn, fun _ _ huv => zigzagTriang_boundary hn huv,
    zigzagTriang_nonCrossing n, fun H hle hnc => zigzagTriang_maximal H hle hnc⟩

lemma zigzag_is_triangulation_aux (n : ℕ) (hn : 3 ≤ n) :
    ∃ G : SimpleGraph (Fin n), IsPolygonTriangulation G ∧ Nonempty (G ≃g zigzagGraph n) :=
  ⟨zigzagTriang n, zigzagTriang_isPolygonTriangulation hn, ⟨zigzagTriangIso n⟩⟩

/-! ## 2. Benchmark Recurrence `(1)` and Computable Sequence `zigM` -/

lemma zigzagGraph_induce_shift {n m : ℕ} (hm : m ≤ n) :
    Nonempty ((zigzagGraph n).induce {v : Fin n | m ≤ v.1} ≃g zigzagGraph (n - m)) := by
  refine ⟨{
    toFun := fun x => ⟨x.1.1 - m, by have := x.1.2; have := x.2; simp only [Set.mem_ofPred_eq] at this; omega⟩
    invFun := fun y => ⟨⟨y.1 + m, by have := y.2; omega⟩, by simp only [Set.mem_ofPred_eq, Fin.val_mk]; omega⟩
    left_inv := fun x => by ext; have := x.2; simp only [Set.mem_ofPred_eq] at this; dsimp; omega
    right_inv := fun y => by ext; dsimp; omega
    map_rel_iff' := by
      intro a b
      have ha := a.2; have hb := b.2
      simp only [Set.mem_ofPred_eq] at ha hb
      change ((a.1.1 - m) + 1 = (b.1.1 - m) ∨ (b.1.1 - m) + 1 = (a.1.1 - m) ∨
        (a.1.1 - m) + 2 = (b.1.1 - m) ∨ (b.1.1 - m) + 2 = (a.1.1 - m)) ↔
        (a.1.1 + 1 = b.1.1 ∨ b.1.1 + 1 = a.1.1 ∨ a.1.1 + 2 = b.1.1 ∨ b.1.1 + 2 = a.1.1)
      constructor <;> intro h <;> (rcases h with h | h | h | h <;> omega)
  }⟩

lemma zigzagGraph_neighborFinset_zero (s : ℕ) :
    (zigzagGraph (s + 4)).neighborFinset ⟨0, by omega⟩ =
      {⟨1, by omega⟩, ⟨2, by omega⟩} := by
  ext x
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  simp only [Fin.ext_iff]
  change (0 + 1 = x.1 ∨ x.1 + 1 = 0 ∨ 0 + 2 = x.1 ∨ x.1 + 2 = 0) ↔ x.1 = 1 ∨ x.1 = 2
  omega

lemma zigzag_matchingCount_recurrence_aux (s k : ℕ) :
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
  let v0 : Fin (s + 4) := ⟨0, by omega⟩
  let v1f : Fin (s + 4) := ⟨1, by omega⟩
  let v2f : Fin (s + 4) := ⟨2, by omega⟩
  let v3f : Fin (s + 4) := ⟨3, by omega⟩
  have hiso1 : Nonempty ((zigzagGraph (s + 4)).induce {x : Fin (s + 4) | x ≠ v0} ≃g
      zigzagGraph (s + 3)) := by
    refine ⟨{
      toFun := fun x => ⟨x.1.1 - 1, by
        have hx : x.1.1 ≠ 0 := fun h0 => x.2 (Fin.ext h0)
        have := x.1.2; omega⟩
      invFun := fun y => ⟨⟨y.1 + 1, by have := y.2; omega⟩,
        fun h => by have := congrArg Fin.val h; dsimp [v0] at this; omega⟩
      left_inv := fun x => by
        ext
        have hx : x.1.1 ≠ 0 := fun h0 => x.2 (Fin.ext h0)
        dsimp; omega
      right_inv := fun y => by ext; dsimp
      map_rel_iff' := by
        intro a b
        have ha : a.1.1 ≠ 0 := fun h0 => a.2 (Fin.ext h0)
        have hb : b.1.1 ≠ 0 := fun h0 => b.2 (Fin.ext h0)
        change ((a.1.1 - 1) + 1 = (b.1.1 - 1) ∨ (b.1.1 - 1) + 1 = (a.1.1 - 1) ∨
          (a.1.1 - 1) + 2 = (b.1.1 - 1) ∨ (b.1.1 - 1) + 2 = (a.1.1 - 1)) ↔
          (a.1.1 + 1 = b.1.1 ∨ b.1.1 + 1 = a.1.1 ∨ a.1.1 + 2 = b.1.1 ∨ b.1.1 + 2 = a.1.1)
        constructor <;> intro h <;> (rcases h with h | h | h | h <;> omega)
    }⟩
  have hiso2 : Nonempty ((zigzagGraph (s + 4)).induce {x : Fin (s + 4) | x ≠ v0 ∧ x ≠ v1f} ≃g
      zigzagGraph (s + 2)) := by
    refine ⟨{
      toFun := fun x => ⟨x.1.1 - 2, by
        have hx0 : x.1.1 ≠ 0 := fun h0 => x.2.1 (Fin.ext h0)
        have hx1 : x.1.1 ≠ 1 := fun h1 => x.2.2 (Fin.ext h1)
        have := x.1.2; omega⟩
      invFun := fun y => ⟨⟨y.1 + 2, by have := y.2; omega⟩,
        ⟨fun h => by have := congrArg Fin.val h; change y.1 + 2 = 0 at this; omega,
         fun h => by have := congrArg Fin.val h; change y.1 + 2 = 1 at this; omega⟩⟩
      left_inv := fun x => by
        ext
        have hx0 : x.1.1 ≠ 0 := fun h0 => x.2.1 (Fin.ext h0)
        have hx1 : x.1.1 ≠ 1 := fun h1 => x.2.2 (Fin.ext h1)
        dsimp; omega
      right_inv := fun y => by ext; dsimp; omega
      map_rel_iff' := by
        intro a b
        have ha0 : a.1.1 ≠ 0 := fun h0 => a.2.1 (Fin.ext h0)
        have ha1 : a.1.1 ≠ 1 := fun h1 => a.2.2 (Fin.ext h1)
        have hb0 : b.1.1 ≠ 0 := fun h0 => b.2.1 (Fin.ext h0)
        have hb1 : b.1.1 ≠ 1 := fun h1 => b.2.2 (Fin.ext h1)
        change ((a.1.1 - 2) + 1 = (b.1.1 - 2) ∨ (b.1.1 - 2) + 1 = (a.1.1 - 2) ∨
          (a.1.1 - 2) + 2 = (b.1.1 - 2) ∨ (b.1.1 - 2) + 2 = (a.1.1 - 2)) ↔
          (a.1.1 + 1 = b.1.1 ∨ b.1.1 + 1 = a.1.1 ∨ a.1.1 + 2 = b.1.1 ∨ b.1.1 + 2 = a.1.1)
        constructor <;> intro h <;> (rcases h with h | h | h | h <;> omega)
    }⟩
  have h12 : v1f ≠ v2f := by intro h; have := congrArg Fin.val h; change 1 = 2 at this; omega
  cases k with
  | zero => exact matchingCount_zero _
  | succ k' =>
    rw [matchingCount_split_deg2 (zigzagGraph (s + 4)) h12 (zigzagGraph_neighborFinset_zero s) k']
    obtain ⟨φ1⟩ := hiso1
    obtain ⟨φ2⟩ := hiso2
    rw [matchingCount_congr φ1, matchingCount_congr φ2]
    cases k' with
    | zero =>
      rw [matchingCount_zero, matchingCount_zero, matchingCount_zero]
    | succ k'' =>
      let S02 : Set (Fin (s + 4)) := {x | x ≠ v0 ∧ x ≠ v2f}
      let G02 := (zigzagGraph (s + 4)).induce S02
      let v1 : S02 := ⟨v1f, ⟨by intro h; have := congrArg Fin.val h; change 1 = 0 at this; omega,
        by intro h; have := congrArg Fin.val h; change 1 = 2 at this; omega⟩⟩
      let v3 : S02 := ⟨v3f, ⟨by intro h; have := congrArg Fin.val h; change 3 = 0 at this; omega,
        by intro h; have := congrArg Fin.val h; change 3 = 2 at this; omega⟩⟩
      have hnbr1 : G02.neighborFinset v1 = {v3} := by
        ext x
        rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, Subtype.ext_iff, Fin.ext_iff]
        have hx0 : x.1.1 ≠ 0 := fun h0 => x.2.1 (Fin.ext h0)
        have hx2 : x.1.1 ≠ 2 := fun h2 => x.2.2 (Fin.ext h2)
        change (1 + 1 = x.1.1 ∨ x.1.1 + 1 = 1 ∨ 1 + 2 = x.1.1 ∨ x.1.1 + 2 = 1) ↔ x.1.1 = 3
        omega
      rw [matchingCount_split_deg1 G02 hnbr1 k'']
      have hiso3 : Nonempty ((G02.induce {x : S02 | x ≠ v1}) ≃g zigzagGraph (s + 1)) := by
        refine ⟨{
          toFun := fun x => ⟨x.1.1.1 - 3, by
            have hx0 : x.1.1.1 ≠ 0 := fun h0 => x.1.2.1 (Fin.ext h0)
            have hx2 : x.1.1.1 ≠ 2 := fun h2 => x.1.2.2 (Fin.ext h2)
            have hx1 : x.1.1.1 ≠ 1 := fun h1 => x.2 (Subtype.ext (Fin.ext h1))
            have := x.1.1.2; omega⟩
          invFun := fun y => ⟨⟨⟨y.1 + 3, by have := y.2; omega⟩,
            ⟨by intro h; have := congrArg Fin.val h; change y.1 + 3 = 0 at this; omega,
             by intro h; have := congrArg Fin.val h; change y.1 + 3 = 2 at this; omega⟩⟩,
            by intro h; have := congrArg (fun z : S02 => z.1.1) h; change y.1 + 3 = 1 at this; omega⟩
          left_inv := fun x => by
            ext
            have hx0 : x.1.1.1 ≠ 0 := fun h0 => x.1.2.1 (Fin.ext h0)
            have hx2 : x.1.1.1 ≠ 2 := fun h2 => x.1.2.2 (Fin.ext h2)
            have hx1 : x.1.1.1 ≠ 1 := fun h1 => x.2 (Subtype.ext (Fin.ext h1))
            dsimp; omega
          right_inv := fun y => by ext; dsimp; omega
          map_rel_iff' := by
            intro a b
            have ha0 : a.1.1.1 ≠ 0 := fun h0 => a.1.2.1 (Fin.ext h0)
            have ha2 : a.1.1.1 ≠ 2 := fun h2 => a.1.2.2 (Fin.ext h2)
            have ha1 : a.1.1.1 ≠ 1 := fun h1 => a.2 (Subtype.ext (Fin.ext h1))
            have hb0 : b.1.1.1 ≠ 0 := fun h0 => b.1.2.1 (Fin.ext h0)
            have hb2 : b.1.1.1 ≠ 2 := fun h2 => b.1.2.2 (Fin.ext h2)
            have hb1 : b.1.1.1 ≠ 1 := fun h1 => b.2 (Subtype.ext (Fin.ext h1))
            change ((a.1.1.1 - 3) + 1 = (b.1.1.1 - 3) ∨ (b.1.1.1 - 3) + 1 = (a.1.1.1 - 3) ∨
              (a.1.1.1 - 3) + 2 = (b.1.1.1 - 3) ∨ (b.1.1.1 - 3) + 2 = (a.1.1.1 - 3)) ↔
              (a.1.1.1 + 1 = b.1.1.1 ∨ b.1.1.1 + 1 = a.1.1.1 ∨ a.1.1.1 + 2 = b.1.1.1 ∨ b.1.1.1 + 2 = a.1.1.1)
            constructor <;> intro h <;> (rcases h with h | h | h | h <;> omega)
        }⟩
      have hiso4 : Nonempty ((G02.induce {x : S02 | x ≠ v1 ∧ x ≠ v3}) ≃g zigzagGraph s) := by
        refine ⟨{
          toFun := fun x => ⟨x.1.1.1 - 4, by
            have hx0 : x.1.1.1 ≠ 0 := fun h0 => x.1.2.1 (Fin.ext h0)
            have hx2 : x.1.1.1 ≠ 2 := fun h2 => x.1.2.2 (Fin.ext h2)
            have hx1 : x.1.1.1 ≠ 1 := fun h1 => x.2.1 (Subtype.ext (Fin.ext h1))
            have hx3 : x.1.1.1 ≠ 3 := fun h3 => x.2.2 (Subtype.ext (Fin.ext h3))
            have := x.1.1.2; omega⟩
          invFun := fun y => ⟨⟨⟨y.1 + 4, by have := y.2; omega⟩,
            ⟨by intro h; have := congrArg Fin.val h; change y.1 + 4 = 0 at this; omega,
             by intro h; have := congrArg Fin.val h; change y.1 + 4 = 2 at this; omega⟩⟩,
            ⟨by intro h; have := congrArg (fun z : S02 => z.1.1) h; change y.1 + 4 = 1 at this; omega,
             by intro h; have := congrArg (fun z : S02 => z.1.1) h; change y.1 + 4 = 3 at this; omega⟩⟩
          left_inv := fun x => by
            ext
            have hx0 : x.1.1.1 ≠ 0 := fun h0 => x.1.2.1 (Fin.ext h0)
            have hx2 : x.1.1.1 ≠ 2 := fun h2 => x.1.2.2 (Fin.ext h2)
            have hx1 : x.1.1.1 ≠ 1 := fun h1 => x.2.1 (Subtype.ext (Fin.ext h1))
            have hx3 : x.1.1.1 ≠ 3 := fun h3 => x.2.2 (Subtype.ext (Fin.ext h3))
            dsimp; omega
          right_inv := fun y => by ext; dsimp; omega
          map_rel_iff' := by
            intro a b
            have ha0 : a.1.1.1 ≠ 0 := fun h0 => a.1.2.1 (Fin.ext h0)
            have ha2 : a.1.1.1 ≠ 2 := fun h2 => a.1.2.2 (Fin.ext h2)
            have ha1 : a.1.1.1 ≠ 1 := fun h1 => a.2.1 (Subtype.ext (Fin.ext h1))
            have ha3 : a.1.1.1 ≠ 3 := fun h3 => a.2.2 (Subtype.ext (Fin.ext h3))
            have hb0 : b.1.1.1 ≠ 0 := fun h0 => b.1.2.1 (Fin.ext h0)
            have hb2 : b.1.1.1 ≠ 2 := fun h2 => b.1.2.2 (Fin.ext h2)
            have hb1 : b.1.1.1 ≠ 1 := fun h1 => b.2.1 (Subtype.ext (Fin.ext h1))
            have hb3 : b.1.1.1 ≠ 3 := fun h3 => b.2.2 (Subtype.ext (Fin.ext h3))
            change ((a.1.1.1 - 4) + 1 = (b.1.1.1 - 4) ∨ (b.1.1.1 - 4) + 1 = (a.1.1.1 - 4) ∨
              (a.1.1.1 - 4) + 2 = (b.1.1.1 - 4) ∨ (b.1.1.1 - 4) + 2 = (a.1.1.1 - 4)) ↔
              (a.1.1.1 + 1 = b.1.1.1 ∨ b.1.1.1 + 1 = a.1.1.1 ∨ a.1.1.1 + 2 = b.1.1.1 ∨ b.1.1.1 + 2 = a.1.1.1)
            constructor <;> intro h <;> (rcases h with h | h | h | h <;> omega)
        }⟩
      obtain ⟨φ3⟩ := hiso3
      obtain ⟨φ4⟩ := hiso4
      rw [matchingCount_congr φ3, matchingCount_congr φ4]
      change _ = matchingCount (zigzagGraph (s + 3)) (k'' + 2) +
          matchingCount (zigzagGraph (s + 2)) (k'' + 1) +
          matchingCount (zigzagGraph (s + 1)) (k'' + 1) +
          matchingCount (zigzagGraph s) k''
      ring

/-- Computable matching count sequence `M_n(k)` of `Z_n`. -/
def zigM : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | 1, k => if k = 0 then 1 else 0
  | 2, k => if k ≤ 1 then 1 else 0
  | 3, k => match k with | 0 => 1 | 1 => 3 | _ => 0
  | s + 4, 0 => 1
  | s + 4, 1 => zigM (s + 3) 1 + zigM (s + 2) 0 + zigM (s + 1) 0
  | s + 4, k + 2 => zigM (s + 3) (k + 2) + zigM (s + 2) (k + 1) +
                    zigM (s + 1) (k + 1) + zigM s k

lemma zigM_zero (n : ℕ) : zigM n 0 = 1 := by
  match n with
  | 0 | 1 | 2 | 3 | _ + 4 => rfl

lemma matchingCount_le_card_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (hk : Fintype.card V < 2 * k) :
    matchingCount G k = 0 := by
  rw [matchingCount_eq_card, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro M hM
  rw [mem_matchingSet] at hM
  -- Each edge in M has 2 distinct vertices (since G is loopless), and edges are pairwise disjoint.
  let verts (e : Sym2 V) : Finset V := Finset.univ.filter (fun v => v ∈ e)
  have hcard2 : ∀ e ∈ M, (verts e).card = 2 := by
    intro e he
    have heG := hM.1 e he
    rw [SimpleGraph.mem_edgeFinset] at heG
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := G.ne_of_adj heG
      have hv : verts s(u, v) = {u, v} := by
        ext x; simp [verts, Sym2.mem_iff]
      rw [hv, Finset.card_pair huv]
  have hdisj : Set.PairwiseDisjoint (M : Set (Sym2 V)) verts := by
    intro e₁ h1 e₂ h2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact hM.2.2 e₁ h1 e₂ h2 hne v
      ⟨(Finset.mem_filter.mp hv1).2, (Finset.mem_filter.mp hv2).2⟩
  have hbi : (M.biUnion verts).card = ∑ e ∈ M, (verts e).card :=
    Finset.card_biUnion hdisj
  have hsum : ∑ e ∈ M, (verts e).card = 2 * k := by
    rw [Finset.sum_congr rfl hcard2, Finset.sum_const, smul_eq_mul, hM.2.1, mul_comm]
  have hle : (M.biUnion verts).card ≤ Fintype.card V := Finset.card_le_univ _
  omega

lemma zigM_eq_matchingCount (n k : ℕ) : zigM n k = matchingCount (zigzagGraph n) k := by
  induction n using Nat.strong_induction_on generalizing k with
  | _ n ih =>
    match n with
    | 0 =>
      cases k with
      | zero => simp [zigM, matchingCount_zero]
      | succ k' =>
        simp only [zigM, Nat.succ_ne_zero, ↓reduceIte]
        exact (matchingCount_le_card_zero (zigzagGraph 0) (k' + 1) (by simp)).symm
    | 1 =>
      cases k with
      | zero => simp [zigM, matchingCount_zero]
      | succ k' =>
        simp only [zigM, Nat.succ_ne_zero, ↓reduceIte]
        exact (matchingCount_le_card_zero (zigzagGraph 1) (k' + 1) (by simp; omega)).symm
    | 2 =>
      match k with
      | 0 => simp [zigM, matchingCount_zero]
      | 1 =>
        simp only [zigM, le_refl, ↓reduceIte]
        rw [matchingCount_one]
        have h : (zigzagGraph 2).edgeFinset = {s((0 : Fin 2), 1)} := by
          ext e
          induction e using Sym2.ind with
          | _ u v =>
            rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_singleton, Sym2.eq_iff]
            dsimp [zigzagGraph]
            fin_cases u <;> fin_cases v <;> decide
        rw [h, Finset.card_singleton]
      | k' + 2 =>
        simp only [zigM, show ¬ (k' + 2 ≤ 1) by omega, ↓reduceIte]
        exact (matchingCount_le_card_zero (zigzagGraph 2) (k' + 2) (by simp; omega)).symm
    | 3 =>
      match k with
      | 0 => simp [zigM, matchingCount_zero]
      | 1 =>
        simp only [zigM]
        rw [matchingCount_one]
        have h : (zigzagGraph 3).edgeFinset =
            {s((0 : Fin 3), 1), s((0 : Fin 3), 2), s((1 : Fin 3), 2)} := by
          ext e
          induction e using Sym2.ind with
          | _ u v =>
            rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_insert,
              Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, Sym2.eq_iff, Sym2.eq_iff]
            dsimp [zigzagGraph]
            fin_cases u <;> fin_cases v <;> decide
        rw [h]
        decide
      | k' + 2 =>
        simp only [zigM]
        exact (matchingCount_le_card_zero (zigzagGraph 3) (k' + 2) (by simp; omega)).symm
    | s + 4 =>
      rw [zigzag_matchingCount_recurrence_aux]
      cases k with
      | zero => rfl
      | succ k' =>
        cases k' with
        | zero =>
          simp only [zigM]
          rw [ih (s + 3) (by omega), ih (s + 2) (by omega), ih (s + 1) (by omega)]
        | succ k'' =>
          simp only [zigM]
          rw [ih (s + 3) (by omega), ih (s + 2) (by omega),
            ih (s + 1) (by omega), ih s (by omega)]

lemma zigM_eq_zero_of_lt (n k : ℕ) (h : n < 2 * k) : zigM n k = 0 := by
  rw [zigM_eq_matchingCount]
  exact matchingCount_le_card_zero (zigzagGraph n) k (by simpa using h)

lemma zigM_mono (n k : ℕ) : zigM n k ≤ zigM (n + 1) k := by
  rw [zigM_eq_matchingCount, zigM_eq_matchingCount]
  obtain ⟨φ⟩ := zigzagGraph_induce_shift (n := n + 1) (m := 1) (by omega)
  have heq : n + 1 - 1 = n := by omega
  rw [← matchingCount_congr (φ.trans (by rw [heq]))]
  have hsub : matchingCount ((zigzagGraph (n + 1)).induce {v : Fin (n + 1) | 1 ≤ v.1}) k =
      ((matchingSet (zigzagGraph (n + 1)) k).filter
        (fun M => ∀ e ∈ M, ∀ v ∈ e, v ∈ ({v : Fin (n + 1) | 1 ≤ v.1} : Set (Fin (n + 1))))).card := by
    convert (card_matchingSet_subset_set (zigzagGraph (n + 1)) {v : Fin (n + 1) | 1 ≤ v.1} k).symm
  rw [hsub, matchingCount_eq_card]
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-! ## 3. Comparison Polynomial `C(i, j)` and `D(i, j)` (Section 2, Inequality `(2)`) -/

/-- Discrete convolution `[x^q] (M_a(x) M_b(x))`. -/
def convM (a b q : ℕ) : ℕ :=
  ∑ r ∈ Finset.range (q + 1), zigM a r * zigM b (q - r)

/-- `[x^q] C(i, j)` for `i, j ≥ 2`. -/
def zigC (i j q : ℕ) : ℤ :=
  (convM i (j - 1) q : ℤ) + (convM (i - 1) j q : ℤ) - (convM (i - 1) (j - 1) q : ℤ)

/-- `[x^q] D(i, j) = [x^q](M_l + M_{l-1} + x M_{l-2} - 2 C(i, j))` where `l = i + j - 1`. -/
def zigD (i j q : ℕ) : ℤ :=
  (zigM (i + j - 1) q : ℤ) + (zigM (i + j - 2) q : ℤ) +
    (if q = 0 then 0 else (zigM (i + j - 3) (q - 1) : ℤ)) - 2 * zigC i j q

lemma convM_comm (a b q : ℕ) : convM a b q = convM b a q := by
  unfold convM
  refine Finset.sum_bij (fun r _ => q - r) ?_ ?_ ?_ ?_
  · intro r hr; rw [Finset.mem_range] at hr ⊢; omega
  · intro r₁ h1 r₂ h2 hEq
    rw [Finset.mem_range] at h1 h2; omega
  · intro r hr
    rw [Finset.mem_range] at hr
    exact ⟨q - r, Finset.mem_range.mpr (by omega), by omega⟩
  · intro r hr
    rw [Finset.mem_range] at hr
    have hsub : q - (q - r) = r := by omega
    rw [hsub, mul_comm]

lemma zigC_comm (i j q : ℕ) : zigC i j q = zigC j i q := by
  unfold zigC
  rw [convM_comm i (j - 1), convM_comm (i - 1) j, convM_comm (i - 1) (j - 1)]
  ring

lemma zigD_comm (i j q : ℕ) : zigD i j q = zigD j i q := by
  unfold zigD
  rw [add_comm i j, zigC_comm j i]

lemma convM_zero (a b : ℕ) : convM a b 0 = 1 := by
  simp [convM, zigM_zero]

lemma zigC_zero (i j : ℕ) : zigC i j 0 = 1 := by
  simp [zigC, convM_zero]

lemma zigD_zero (i j : ℕ) : zigD i j 0 = 0 := by
  simp [zigD, zigM_zero, zigC_zero]

lemma zigM_step_eq (a r : ℕ) :
    zigM (a + 4) r = zigM (a + 3) r +
      (if 1 ≤ r then zigM (a + 2) (r - 1) + zigM (a + 1) (r - 1) else 0) +
      (if 2 ≤ r then zigM a (r - 2) else 0) := by
  match r with
  | 0 => simp [zigM, zigM_zero]
  | 1 => simp [zigM]; omega
  | r' + 2 => simp [zigM]; omega

lemma convM_step_one (a b : ℕ) :
    convM (a + 4) b 1 = convM (a + 3) b 1 + convM (a + 2) b 0 + convM (a + 1) b 0 := by
  simp only [convM, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.sub_zero, Nat.sub_self, zigM_zero, zigM]
  ring

lemma convM_step_add2 (a b k : ℕ) :
    convM (a + 4) b (k + 2) =
      convM (a + 3) b (k + 2) + convM (a + 2) b (k + 1) +
      convM (a + 1) b (k + 1) + convM a b k := by
  unfold convM
  have h1 : ∀ r, zigM (a + 4) r * zigM b (k + 2 - r) =
      zigM (a + 3) r * zigM b (k + 2 - r) +
      (if 1 ≤ r then (zigM (a + 2) (r - 1) + zigM (a + 1) (r - 1)) * zigM b (k + 2 - r) else 0) +
      (if 2 ≤ r then zigM a (r - 2) * zigM b (k + 2 - r) else 0) := by
    intro r
    rw [zigM_step_eq a r]
    split_ifs <;> ring
  simp_rw [h1, Finset.sum_add_distrib]
  have hshift1 :
      ∑ r ∈ Finset.range (k + 3),
        (if 1 ≤ r then (zigM (a + 2) (r - 1) + zigM (a + 1) (r - 1)) * zigM b (k + 2 - r) else 0) =
      (∑ r ∈ Finset.range (k + 2), zigM (a + 2) r * zigM b (k + 1 - r)) +
      (∑ r ∈ Finset.range (k + 2), zigM (a + 1) r * zigM b (k + 1 - r)) := by
    rw [Finset.sum_range_succ']
    simp only [show ¬ (1 ≤ 0) by omega, ↓reduceIte, add_zero, Nat.succ_le_succ_iff, Nat.zero_le,
      Nat.add_sub_cancel, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    have hs : k + 2 - (r + 1) = k + 1 - r := by omega
    rw [hs]; ring
  have hshift2 :
      ∑ r ∈ Finset.range (k + 3),
        (if 2 ≤ r then zigM a (r - 2) * zigM b (k + 2 - r) else 0) =
      ∑ r ∈ Finset.range (k + 1), zigM a r * zigM b (k - r) := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [show ¬ (2 ≤ 0) by omega, show ¬ (2 ≤ 1) by omega, ↓reduceIte, add_zero]
    apply Finset.sum_congr rfl
    intro r _
    have hge : 2 ≤ r + 1 + 1 := by omega
    have hs1 : r + 1 + 1 - 2 = r := by omega
    have hs2 : k + 2 - (r + 1 + 1) = k - r := by omega
    simp [hge, hs1, hs2]
  rw [hshift1, hshift2]
  ring

lemma zigD_step_one {i j : ℕ} (hi : 2 ≤ i) (hj : 2 ≤ j) :
    zigD (i + 4) j 1 = zigD (i + 3) j 1 := by
  unfold zigD zigC
  have h1 : i + 4 + j - 1 = (i + j - 1) + 4 := by omega
  have h2 : i + 4 + j - 2 = (i + j - 2) + 4 := by omega
  have h3 : i + 4 + j - 3 = (i + j - 3) + 4 := by omega
  have h4 : i + 4 - 1 = (i - 1) + 4 := by omega
  have h5 : i + 3 + j - 1 = (i + j - 1) + 3 := by omega
  have h6 : i + 3 + j - 2 = (i + j - 2) + 3 := by omega
  have h7 : i + 3 + j - 3 = (i + j - 3) + 3 := by omega
  have h8 : i + 3 - 1 = (i - 1) + 3 := by omega
  have hm1 : zigM ((i + j - 1) + 4) 1 = zigM ((i + j - 1) + 3) 1 + 2 := by
    simp [zigM, zigM_zero]
  have hm2 : zigM ((i + j - 2) + 4) 1 = zigM ((i + j - 2) + 3) 1 + 2 := by
    simp [zigM, zigM_zero]
  rw [h1, h2, h3, h4, h5, h6, h7, h8, hm1, hm2,
    convM_step_one i (j - 1), convM_step_one (i - 1) j, convM_step_one (i - 1) (j - 1)]
  simp only [Nat.one_ne_zero, ↓reduceIte, Nat.sub_self, zigM_zero, convM_zero]
  push_cast
  ring

lemma zigD_step_add2 {i j k : ℕ} (hi : 2 ≤ i) (hj : 2 ≤ j) :
    zigD (i + 4) j (k + 2) =
      zigD (i + 3) j (k + 2) + zigD (i + 2) j (k + 1) +
      zigD (i + 1) j (k + 1) + zigD i j k := by
  unfold zigD zigC
  have e1 : i + 4 + j - 1 = (i + j - 1) + 4 := by omega
  have e2 : i + 4 + j - 2 = (i + j - 2) + 4 := by omega
  have e3 : i + 4 + j - 3 = (i + j - 3) + 4 := by omega
  have e4 : i + 4 - 1 = (i - 1) + 4 := by omega
  have e5 : i + 3 + j - 1 = (i + j - 1) + 3 := by omega
  have e6 : i + 3 + j - 2 = (i + j - 2) + 3 := by omega
  have e7 : i + 3 + j - 3 = (i + j - 3) + 3 := by omega
  have e8 : i + 3 - 1 = (i - 1) + 3 := by omega
  have e9 : i + 2 + j - 1 = (i + j - 1) + 2 := by omega
  have e10 : i + 2 + j - 2 = (i + j - 2) + 2 := by omega
  have e11 : i + 2 + j - 3 = (i + j - 3) + 2 := by omega
  have e12 : i + 2 - 1 = (i - 1) + 2 := by omega
  have e13 : i + 1 + j - 1 = (i + j - 1) + 1 := by omega
  have e14 : i + 1 + j - 2 = (i + j - 2) + 1 := by omega
  have e15 : i + 1 + j - 3 = (i + j - 3) + 1 := by omega
  have e16 : i + 1 - 1 = (i - 1) + 1 := by omega
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16]
  rw [convM_step_add2 i (j - 1) k, convM_step_add2 (i - 1) j k, convM_step_add2 (i - 1) (j - 1) k]
  simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
    show k + 2 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega]
  have hm1 : zigM ((i + j - 1) + 4) (k + 2) =
      zigM ((i + j - 1) + 3) (k + 2) + zigM ((i + j - 1) + 2) (k + 1) +
      zigM ((i + j - 1) + 1) (k + 1) + zigM (i + j - 1) k := rfl
  have hm2 : zigM ((i + j - 2) + 4) (k + 2) =
      zigM ((i + j - 2) + 3) (k + 2) + zigM ((i + j - 2) + 2) (k + 1) +
      zigM ((i + j - 2) + 1) (k + 1) + zigM (i + j - 2) k := rfl
  rw [hm1, hm2]
  cases k with
  | zero =>
    have hm3 : zigM ((i + j - 3) + 4) 1 =
        zigM ((i + j - 3) + 3) 1 + zigM ((i + j - 3) + 2) 0 + zigM ((i + j - 3) + 1) 0 := rfl
    rw [hm3]
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, false_and, ↓reduceIte,
      Nat.add_sub_cancel]
    push_cast
    ring
  | succ k' =>
    have hm3 : zigM ((i + j - 3) + 4) (k' + 2) =
        zigM ((i + j - 3) + 3) (k' + 2) + zigM ((i + j - 3) + 2) (k' + 1) +
        zigM ((i + j - 3) + 1) (k' + 1) + zigM (i + j - 3) k' := rfl
    rw [hm3]
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, false_and, ↓reduceIte,
      Nat.add_sub_cancel]
    push_cast
    ring

lemma convM_eq_zero_of_lt (a b q : ℕ) (h : a + b < 2 * q) : convM a b q = 0 := by
  unfold convM
  apply Finset.sum_eq_zero
  intro r hr
  have hr' : r ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  by_cases ha : a < 2 * r
  · rw [zigM_eq_zero_of_lt a r ha, zero_mul]
  · rw [zigM_eq_zero_of_lt b (q - r) (by omega), mul_zero]

lemma zigD_eq_zero_of_lt {i j q : ℕ} (hi : 2 ≤ i) (hj : 2 ≤ j) (h : i + j - 1 < 2 * q) :
    zigD i j q = 0 := by
  unfold zigD zigC
  rw [zigM_eq_zero_of_lt (i + j - 1) q h, zigM_eq_zero_of_lt (i + j - 2) q (by omega)]
  rw [convM_eq_zero_of_lt i (j - 1) q (by omega),
    convM_eq_zero_of_lt (i - 1) j q (by omega),
    convM_eq_zero_of_lt (i - 1) (j - 1) q (by omega)]
  split_ifs with hq
  · simp
  · rw [zigM_eq_zero_of_lt (i + j - 3) (q - 1) (by omega)]
    simp

lemma zigD_base_nonneg : ∀ (a b : Fin 4) (q : Fin 5), 0 ≤ zigD (a.1 + 2) (b.1 + 2) q.1 := by
  decide

lemma zigD_base_pos : ∀ (a b : Fin 4) (q : Fin 5),
    1 ≤ q.1 → 2 * q.1 + 1 ≤ a.1 + b.1 + 3 → 0 < zigD (a.1 + 2) (b.1 + 2) q.1 := by
  decide

/-- **Inequality `(2)` (Section 2):** For all `i, j ≥ 2` and all `q : ℕ`, `0 ≤ D(i, j)[q]`,
and strictly `0 < D(i, j)[q]` whenever `1 ≤ q` and `2q + 1 ≤ i + j - 1`. -/
theorem zigD_nonneg_and_pos (i j : ℕ) (hi : 2 ≤ i) (hj : 2 ≤ j) :
    (∀ q, 0 ≤ zigD i j q) ∧ (∀ q, 1 ≤ q → 2 * q + 1 ≤ i + j - 1 → 0 < zigD i j q) := by
  -- Strong induction on s = i + j.
  suffices h : ∀ s i j, i + j = s → 2 ≤ i → 2 ≤ j →
      (∀ q, 0 ≤ zigD i j q) ∧ (∀ q, 1 ≤ q → 2 * q + 1 ≤ i + j - 1 → 0 < zigD i j q) from
    h (i + j) i j rfl hi hj
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro i j hs hi hj
    by_cases hbase : i ≤ 5 ∧ j ≤ 5
    · constructor
      · intro q
        by_cases hq : q < 5
        · have h1 := zigD_base_nonneg ⟨i - 2, by omega⟩ ⟨j - 2, by omega⟩ ⟨q, hq⟩
          have he1 : i - 2 + 2 = i := by omega
          have he2 : j - 2 + 2 = j := by omega
          simpa [he1, he2] using h1
        · rw [zigD_eq_zero_of_lt hi hj (by omega)]
      · intro q hq1 hq2
        have hq5 : q < 5 := by omega
        have h1 := zigD_base_pos ⟨i - 2, by omega⟩ ⟨j - 2, by omega⟩ ⟨q, hq5⟩ hq1 (by dsimp; omega)
        have he1 : i - 2 + 2 = i := by omega
        have he2 : j - 2 + 2 = j := by omega
        simpa [he1, he2] using h1
    · -- Outside the 5x5 table, by symmetry assume i ≥ 6.
      have hstep : ∀ i' j', i' + j' = s → 6 ≤ i' → 2 ≤ j' →
          (∀ q, 0 ≤ zigD i' j' q) ∧ (∀ q, 1 ≤ q → 2 * q + 1 ≤ i' + j' - 1 → 0 < zigD i' j' q) := by
        intro i' j' hs' hi' hj'
        let i0 := i' - 4
        have hi0 : 2 ≤ i0 := by omega
        have hi'_eq : i' = i0 + 4 := by omega
        rw [hi'_eq] at hs' ⊢
        have ih3 := ih (i0 + 3 + j') (by omega) (i0 + 3) j' rfl (by omega) hj'
        have ih2 := ih (i0 + 2 + j') (by omega) (i0 + 2) j' rfl (by omega) hj'
        have ih1 := ih (i0 + 1 + j') (by omega) (i0 + 1) j' rfl (by omega) hj'
        have ih0 := ih (i0 + j') (by omega) i0 j' rfl hi0 hj'
        constructor
        · intro q
          match q with
          | 0 => rw [zigD_zero]
          | 1 => rw [zigD_step_one hi0 hj']; exact ih3.1 1
          | k + 2 =>
            rw [zigD_step_add2 hi0 hj']
            have a3 := ih3.1 (k + 2)
            have a2 := ih2.1 (k + 1)
            have a1 := ih1.1 (k + 1)
            have a0 := ih0.1 k
            linarith
        · intro q hq1 hq2
          match q with
          | 0 => omega
          | 1 =>
            rw [zigD_step_one hi0 hj']
            exact ih3.2 1 (by omega) (by omega)
          | 2 =>
            rw [zigD_step_add2 hi0 hj']
            have a3 := ih3.1 2
            have a2 := ih2.2 1 (by omega) (by omega)
            have a1 := ih1.1 1
            have a0 := ih0.1 0
            linarith
          | k + 3 =>
            rw [zigD_step_add2 hi0 hj']
            have a3 := ih3.1 (k + 3)
            have a2 := ih2.1 (k + 2)
            have a1 := ih1.1 (k + 2)
            have a0 := ih0.2 (k + 1) (by omega) (by omega)
            linarith
      by_cases hi6 : 6 ≤ i
      · exact hstep i j hs hi6 hj
      · have hj6 : 6 ≤ j := by omega
        have hsym := hstep j i (by omega) hj6 hi
        constructor
        · intro q; rw [zigD_comm]; exact hsym.1 q
        · intro q hq1 hq2; rw [zigD_comm]; exact hsym.2 q hq1 (by omega)

/-- Natural-number form of `zigD ≥ 0` and `zigD > 0` directly usable in Case A. -/
lemma two_convC_le {i j q : ℕ} (hi : 2 ≤ i) (hj : 2 ≤ j) :
    2 * (convM i (j - 1) q + convM (i - 1) j q) ≤
      zigM (i + j - 1) q + zigM (i + j - 2) q +
      (if q = 0 then 0 else zigM (i + j - 3) (q - 1)) +
      2 * convM (i - 1) (j - 1) q := by
  have h := (zigD_nonneg_and_pos i j hi hj).1 q
  unfold zigD zigC at h
  split_ifs at h ⊢ <;> omega

lemma two_convC_lt {i j q : ℕ} (hi : 2 ≤ i) (hj : 2 ≤ j)
    (hq1 : 1 ≤ q) (hq2 : 2 * q + 1 ≤ i + j - 1) :
    2 * (convM i (j - 1) q + convM (i - 1) j q) <
      zigM (i + j - 1) q + zigM (i + j - 2) q +
      (if q = 0 then 0 else zigM (i + j - 3) (q - 1)) +
      2 * convM (i - 1) (j - 1) q := by
  have h := (zigD_nonneg_and_pos i j hi hj).2 q hq1 hq2
  unfold zigD zigC at h
  split_ifs at h ⊢ <;> omega

/-! ## 4. Internal Vertex Deletion Lemma `(6)` (Section 4) -/

/-- Every length-two edge `{u, u + 2}` of `Z_r` (`r ≥ 3`) is a boundary edge under `zigzagEmbedding r`,
hence lies on the Hamiltonian cycle of `Z_r` and extends to a `q`-matching for any `1 ≤ q` with
`2 * q ≤ r`. -/
lemma zigzag_exists_matching_with_step2 {r : ℕ} (hr : 3 ≤ r) {u : ℕ} (hu : u + 2 < r)
    {q : ℕ} (hq1 : 1 ≤ q) (hqr : 2 * q ≤ r) :
    ∃ M ∈ matchingSet (zigzagGraph r) q,
      s((⟨u, by omega⟩ : Fin r), ⟨u + 2, hu⟩) ∈ M := by
  -- Work in the isomorphic cyclic-boundary graph zigzagTriang r.
  let p0 : Fin r := zigzagPos r ⟨u, by omega⟩
  let p1 : Fin r := zigzagPos r ⟨u + 2, hu⟩
  -- p0 and p1 are consecutive along Fin r (either p0 + 1 = p1 or p1 + 1 = p0).
  have hconsec : p0.1 + 1 = p1.1 ∨ p1.1 + 1 = p0.1 := by
    dsimp [p0, p1, zigzagPos]
    split_ifs <;> dsimp only at * <;> omega
  -- Pick starting cyclic offset `off` so that {off, off + 1} = {p0, p1}.
  let off : ℕ := if p0.1 + 1 = p1.1 then p0.1 else p1.1
  have hoff_lt : off < r := by
    dsimp [off]; split_ifs <;> exact Fin.isLt _
  have hoff_pair : ({(⟨off % r, Nat.mod_lt _ (by omega)⟩ : Fin r),
      ⟨(off + 1) % r, Nat.mod_lt _ (by omega)⟩} : Finset (Fin r)) = {p0, p1} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    dsimp [off]
    split_ifs with h
    · have h1 : p0.1 % r = p0.1 := Nat.mod_eq_of_lt p0.2
      have h2 : (p0.1 + 1) % r = p1.1 := by rw [h]; exact Nat.mod_eq_of_lt p1.2
      rw [h1, h2]
    · have h' : p1.1 + 1 = p0.1 := hconsec.resolve_left h
      have h1 : p1.1 % r = p1.1 := Nat.mod_eq_of_lt p1.2
      have h2 : (p1.1 + 1) % r = p0.1 := by rw [h']; exact Nat.mod_eq_of_lt p0.2
      rw [h1, h2]; tauto
  -- Define cyclic vertex rotation rot(j) = (off + j) % r.
  let rot (j : ℕ) : Fin r := ⟨(off + j) % r, Nat.mod_lt _ (by omega)⟩
  have hrot_inj : ∀ j₁ j₂, j₁ < r → j₂ < r → rot j₁ = rot j₂ → j₁ = j₂ := by
    intro j₁ j₂ h1 h2 hEq
    have hv : (off + j₁) % r = (off + j₂) % r := congrArg Fin.val hEq
    have hmod1 : (off + j₁) % r = if off + j₁ < r then off + j₁ else off + j₁ - r := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hmod2 : (off + j₂) % r = if off + j₂ < r then off + j₂ else off + j₂ - r := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod1, hmod2] at hv
    split_ifs at hv <;> omega
  have hrot_adj : ∀ j, j + 1 < r → (zigzagTriang r).Adj (rot j) (rot (j + 1)) := by
    intro j hj
    apply zigzagTriang_boundary hr
    have hne : rot j ≠ rot (j + 1) := fun h => by
      have := hrot_inj j (j + 1) (by omega) hj h; omega
    refine ⟨hne, ?_⟩
    dsimp [rot]
    by_cases hlt : off + j + 1 < r
    · left
      rw [show off + (j + 1) = off + j + 1 by omega,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hlt]
    · by_cases heq : off + j + 1 = r
      · right; right; right
        rw [show off + (j + 1) = off + j + 1 by omega, heq, Nat.mod_self,
          Nat.mod_eq_of_lt (by omega)]
        omega
      · left
        have h1 : (off + j) % r = off + j - r := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have h2 : (off + (j + 1)) % r = off + j + 1 - r := by
          rw [show off + (j + 1) = off + j + 1 by omega,
            Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [h1, h2]; omega
  -- Form the q-matching M0 = { s(rot (2t), rot (2t + 1)) | t ∈ range q } in zigzagTriang r.
  let mkEdge (t : ℕ) : Sym2 (Fin r) := s(rot (2 * t), rot (2 * t + 1))
  let M0 : Finset (Sym2 (Fin r)) := (Finset.range q).image mkEdge
  have hmk_inj : Set.InjOn mkEdge (Finset.range q : Set ℕ) := by
    intro t₁ ht₁ t₂ ht₂ hEq
    have h1 : t₁ < q := Finset.mem_range.mp ht₁
    have h2 : t₂ < q := Finset.mem_range.mp ht₂
    rcases Sym2.eq_iff.mp hEq with ⟨ha, _⟩ | ⟨ha, _⟩
    · have := hrot_inj (2 * t₁) (2 * t₂) (by omega) (by omega) ha; omega
    · have := hrot_inj (2 * t₁) (2 * t₂ + 1) (by omega) (by omega) ha; omega
  have hM0_mem : M0 ∈ matchingSet (zigzagTriang r) q := by
    rw [mem_matchingSet]
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp he
      have ht' : t < q := Finset.mem_range.mp ht
      rw [SimpleGraph.mem_edgeFinset]
      exact hrot_adj (2 * t) (by omega)
    · rw [Finset.card_image_of_injOn hmk_inj, Finset.card_range]
    · intro e₁ h1 e₂ h2 hne x ⟨hx1, hx2⟩
      obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨t₂, ht₂, rfl⟩ := Finset.mem_image.mp h2
      have h1' : t₁ < q := Finset.mem_range.mp ht₁
      have h2' : t₂ < q := Finset.mem_range.mp ht₂
      have htne : t₁ ≠ t₂ := fun h => hne (by rw [h])
      rcases Sym2.mem_iff.mp hx1 with rfl | rfl <;>
      rcases Sym2.mem_iff.mp hx2 with hEq | hEq
      · exact htne (by have := hrot_inj (2 * t₁) (2 * t₂) (by omega) (by omega) hEq; omega)
      · exact htne (by have := hrot_inj (2 * t₁) (2 * t₂ + 1) (by omega) (by omega) hEq; omega)
      · exact htne (by have := hrot_inj (2 * t₁ + 1) (2 * t₂) (by omega) (by omega) hEq; omega)
      · exact htne (by have := hrot_inj (2 * t₁ + 1) (2 * t₂ + 1) (by omega) (by omega) hEq; omega)
  have h0_mem : s(p0, p1) ∈ M0 := by
    have h0in : mkEdge 0 ∈ M0 := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
    have h0eq : mkEdge 0 = s(p0, p1) := by
      dsimp [mkEdge, rot]
      have ha : ({(⟨off % r, Nat.mod_lt _ (by omega)⟩ : Fin r),
          ⟨(off + 1) % r, Nat.mod_lt _ (by omega)⟩} : Finset (Fin r)) = {p0, p1} := hoff_pair
      have hm1 : (⟨off % r, Nat.mod_lt _ (by omega)⟩ : Fin r) ∈ ({p0, p1} : Finset (Fin r)) := by
        rw [← ha]; simp
      have hm2 : (⟨(off + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) ∈ ({p0, p1} : Finset (Fin r)) := by
        rw [← ha]; simp
      have hne12 : (⟨off % r, Nat.mod_lt _ (by omega)⟩ : Fin r) ≠
          ⟨(off + 1) % r, Nat.mod_lt _ (by omega)⟩ :=
        fun h => by have := hrot_inj 0 1 (by omega) (by omega) (by simpa [rot] using h); omega
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
      rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
      · exact (hne12 (h1.trans h2.symm)).elim
      · simp [h1, h2]
      · simp [h1, h2, Sym2.eq_swap]
      · exact (hne12 (h1.trans h2.symm)).elim
    rwa [← h0eq]
  -- Map M0 through zigzagTriangIso r : zigzagTriang r ≃g zigzagGraph r.
  let φ := zigzagTriangIso r
  refine ⟨M0.image (Sym2.map φ), ?_, ?_⟩
  · rw [mem_matchingSet] at hM0_mem ⊢
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
      have h' := hM0_mem.1 e' he'
      rw [SimpleGraph.mem_edgeFinset] at h' ⊢
      induction e' using Sym2.ind with
      | _ a b => simpa [SimpleGraph.mem_edgeSet] using (φ.map_rel_iff (a := a) (b := b)).mpr h'
    · rw [Finset.card_image_of_injective _ (Sym2.map.injective φ.injective)]
      exact hM0_mem.2.1
    · intro e₁ h1 e₂ h2 hne w ⟨hw1, hw2⟩
      obtain ⟨e₁', h1', rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨e₂', h2', rfl⟩ := Finset.mem_image.mp h2
      have hne' : e₁' ≠ e₂' := fun h => hne (by rw [h])
      rw [Sym2.mem_map] at hw1 hw2
      obtain ⟨u₁, hu₁, rfl⟩ := hw1
      obtain ⟨u₂, hu₂, hEq⟩ := hw2
      have hu' : u₂ = u₁ := φ.injective hEq
      subst hu'
      exact hM0_mem.2.2 e₁' h1' e₂' h2' hne' u₂ ⟨hu₁, hu₂⟩
  · refine Finset.mem_image.mpr ⟨s(p0, p1), h0_mem, ?_⟩
    change s((zigzagEmbedding r).symm (zigzagEmbedding r ⟨u, by omega⟩),
      (zigzagEmbedding r).symm (zigzagEmbedding r ⟨u + 2, hu⟩)) = _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- **Claim 5 (Internal Vertex Deletion `(6)`):** Deleting any internal vertex `d` (`0 < d < s + 3`)
from `Z_{s+4}` strictly lowers `m_q` below `m_q(Z_{s+3})` for every `1 ≤ q` with `2q ≤ s + 3`. -/
lemma zigzag_delete_internal_lt_aux (s : ℕ) (d : Fin (s + 4)) (hd0 : 0 < d.1) (hd1 : d.1 < s + 3)
    (q : ℕ) (hq : 1 ≤ q) (hqs : 2 * q ≤ s + 3) :
    matchingCount ((zigzagGraph (s + 4)).induce {v : Fin (s + 4) | v ≠ d}) q <
      matchingCount (zigzagGraph (s + 3)) q := by
  -- Transport (Z_{s+4}).induce {v | v ≠ d} onto Fin (s + 3) via d.succAbove.
  have hsucc_val : ∀ i : Fin (s + 3), (d.succAbove i).1 = if i.1 < d.1 then i.1 else i.1 + 1 := by
    intro i
    dsimp [Fin.succAbove]
    split_ifs with h1 h2
    · exact Fin.val_castSucc i
    · rw [Fin.lt_def, Fin.val_castSucc] at h1; omega
    · rw [Fin.lt_def, Fin.val_castSucc] at h1; omega
    · exact Fin.val_succ i
  let G' : SimpleGraph (Fin (s + 3)) := (zigzagGraph (s + 4)).comap d.succAbove
  have hbij : Nonempty (((zigzagGraph (s + 4)).induce {v : Fin (s + 4) | v ≠ d}) ≃g G') := by
    let e : {v : Fin (s + 4) | v ≠ d} ≃ Fin (s + 3) := {
      toFun := fun x =>
        if h : x.1.1 < d.1 then ⟨x.1.1, by have := x.1.2; omega⟩
        else ⟨x.1.1 - 1, by have := x.1.2; have := x.2; simp [Fin.ext_iff] at this; omega⟩
      invFun := fun i => ⟨d.succAbove i, d.succAbove_ne i⟩
      left_inv := fun x => by
        ext
        have hx : x.1.1 ≠ d.1 := fun h => x.2 (Fin.ext h)
        dsimp
        rw [hsucc_val]
        split_ifs <;> dsimp only at * <;> omega
      right_inv := fun i => by
        ext
        dsimp
        have hv := hsucc_val i
        split_ifs with h
        · dsimp; split_ifs at hv <;> omega
        · dsimp; split_ifs at hv <;> omega
    }
    refine ⟨{
      toEquiv := e
      map_rel_iff' := by
        intro a b
        have heq : ∀ x : {v : Fin (s + 4) | v ≠ d}, d.succAbove (e x) = x.1 := by
          intro x
          have := congrArg Subtype.val (e.left_inv x)
          simpa [e] using this
        change (zigzagGraph (s + 4)).Adj (d.succAbove (e a)) (d.succAbove (e b)) ↔
          (zigzagGraph (s + 4)).Adj a.1 b.1
        rw [heq a, heq b]
    }⟩
  obtain ⟨φ⟩ := hbij
  rw [matchingCount_congr φ]
  -- G' is a subgraph of zigzagGraph (s + 3) since d.succAbove only increases label gaps.
  have hle : G' ≤ zigzagGraph (s + 3) := by
    intro i j hij
    change (zigzagGraph (s + 4)).Adj (d.succAbove i) (d.succAbove j) at hij
    dsimp [zigzagGraph] at hij ⊢
    rw [hsucc_val i, hsucc_val j] at hij
    split_ifs at hij <;> omega
  -- Identify the missing length-2 edge {u, u + 2} of Z_{s+3}.
  let u : ℕ := if d.1 < s + 2 then d.1 - 1 else s
  have hu : u + 2 < s + 3 := by dsimp [u]; split_ifs <;> omega
  have hmiss : ¬ G'.Adj ⟨u, by omega⟩ ⟨u + 2, hu⟩ := by
    change ¬ (zigzagGraph (s + 4)).Adj (d.succAbove ⟨u, by omega⟩) (d.succAbove ⟨u + 2, hu⟩)
    dsimp [zigzagGraph]
    rw [hsucc_val ⟨u, by omega⟩, hsucc_val ⟨u + 2, hu⟩]
    dsimp only [u]
    split_ifs <;> omega
  obtain ⟨M, hM, hmem⟩ := zigzag_exists_matching_with_step2 (r := s + 3) (by omega) hu hq hqs
  apply matchingCount_lt_of_witness hle M hM
  intro hMG'
  have h1 := (mem_matchingSet.mp hMG').1 _ hmem
  rw [SimpleGraph.mem_edgeFinset] at h1
  exact hmiss h1

/-! ## 5. Reversal Automorphism and Degree-2 Ends of `Z_m` (`m ≥ 4`) -/

/-- Reversing labels `i ↦ m - 1 - i` is an automorphism of `Z_m`. -/
def zigzagRevIso (m : ℕ) : zigzagGraph m ≃g zigzagGraph m where
  toFun i := ⟨m - 1 - i.1, by omega⟩
  invFun i := ⟨m - 1 - i.1, by omega⟩
  left_inv i := by ext; dsimp; omega
  right_inv i := by ext; dsimp; omega
  map_rel_iff' := by
    intro a b
    dsimp [zigzagGraph]
    constructor <;> intro h <;> (rcases h with h | h | h | h <;> omega)

/-- For `m ≥ 4`, every vertex `v` of `Z_m` with degree at most `2` is an end (`v = 0` or `v = m - 1`). -/
lemma zigzagGraph_end_of_deg_le_two {m : ℕ} (hm : 4 ≤ m) (v : Fin m)
    (hdeg : ((zigzagGraph m).neighborFinset v).card ≤ 2) :
    v.1 = 0 ∨ v.1 + 1 = m := by
  by_contra h
  push Not at h
  obtain ⟨h0, hm1⟩ := h
  by_cases h1 : v.1 = 1
  · -- Neighbors of 1 include 0, 2, 3 (three distinct vertices).
    have hsub : ({(⟨0, by omega⟩ : Fin m), ⟨2, by omega⟩, ⟨3, by omega⟩} : Finset (Fin m)) ⊆
        (zigzagGraph m).neighborFinset v := by
      intro x hx
      rw [SimpleGraph.mem_neighborFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> (dsimp [zigzagGraph]; omega)
    have h3 : ({(⟨0, by omega⟩ : Fin m), ⟨2, by omega⟩, ⟨3, by omega⟩} : Finset (Fin m)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair]
      · simp [Fin.ext_iff]
      · simp [Fin.ext_iff]
    have := Finset.card_le_card hsub
    omega
  · -- v.1 ≥ 2 and v.1 + 1 < m: neighbors include v - 2, v - 1, v + 1.
    let x1 : Fin m := ⟨v.1 - 2, by omega⟩
    let x2 : Fin m := ⟨v.1 - 1, by omega⟩
    let x3 : Fin m := ⟨v.1 + 1, by omega⟩
    have hsub : ({x1, x2, x3} : Finset (Fin m)) ⊆ (zigzagGraph m).neighborFinset v := by
      intro x hx
      rw [SimpleGraph.mem_neighborFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> (dsimp [zigzagGraph, x1, x2, x3]; omega)
    have h3 : ({x1, x2, x3} : Finset (Fin m)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair]
      · intro h; have := congrArg Fin.val h; dsimp [x2, x3] at this; omega
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => by have := congrArg Fin.val h; dsimp [x1, x2] at this; omega,
          fun h => by have := congrArg Fin.val h; dsimp [x1, x3] at this; omega⟩
    have := Finset.card_le_card hsub
    omega

end ZigzagTriangulationMatchings
