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
public import ZigzagTriangulationMatchings

import Mathlib.Tactic.FinCases

/-!
# Specification Sanity & Hypothesis-Satisfiability Witnesses (`ZigzagTriangulationMatchings`)

Provides:
1. Four binder-ordered hypothesis-satisfiability witnesses (`*_nonvacuous`) for the 4
   hypothesis-bearing compared theorems in `Challenge.lean` / `comparator.json`, plus one input
   witness (`zigzag_matchingCount_recurrence_nonvacuous`, supplying two natural-number inputs) for
   the hypothesis-free recurrence `zigzag_matchingCount_recurrence`.
2. Ten affirmative and negative calibration tests (2 per definition) covering all 5
   specification definitions: `IsBoundaryEdge`, `IsNonCrossing`, `IsPolygonTriangulation`,
   `zigzagGraph`, and `matchingCount`.
-/

@[expose] public section

open scoped Classical

namespace ZigzagTriangulationMatchings.Sanity

/-! ## 1. Hypothesis-Satisfiability Witnesses (4 Hypothesis-Bearing Theorems) and 1 Input Witness (Recurrence) -/

theorem zigzag_is_triangulation_nonvacuous :
    ∃ (n : ℕ) (_ : 3 ≤ n), True :=
  ⟨3, le_refl 3, trivial⟩

theorem zigzag_matchingCount_bound_nonvacuous :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : IsPolygonTriangulation G) (_ : ℕ), True := by
  obtain ⟨G, hG, _⟩ := zigzag_is_triangulation 3 (le_refl 3)
  exact ⟨3, G, hG, 1, trivial⟩

theorem zigzag_matchingCount_eq_iff_nonvacuous :
    ∃ (n : ℕ) (_ : 6 ≤ n) (G : SimpleGraph (Fin n)) (_ : IsPolygonTriangulation G)
      (k : ℕ) (_ : 2 ≤ k) (_ : 2 * k < n), True := by
  obtain ⟨G, hG, _⟩ := zigzag_is_triangulation 6 (by omega)
  exact ⟨6, le_refl 6, G, hG, 2, le_refl 2, by omega, trivial⟩

theorem zigzag_matchingCount_recurrence_nonvacuous :
    ∃ (_ : ℕ) (_ : ℕ), True :=
  ⟨0, 0, trivial⟩

theorem zigzag_delete_internal_lt_nonvacuous :
    ∃ (s : ℕ) (d : Fin (s + 4)) (_ : 0 < d.1) (_ : d.1 < s + 3)
      (q : ℕ) (_ : 1 ≤ q) (_ : 2 * q ≤ s + 3), True :=
  ⟨0, ⟨1, by omega⟩, by decide, by decide, 1, le_refl 1, by omega, trivial⟩

/-! ## 2. Calibration Tests for All 5 Specification Definitions -/

/-- Affirmative test (`IsBoundaryEdge`): wraparound edge `(0, 3)` is a boundary edge of a 4-gon. -/
theorem sanity_isBoundaryEdge_wraparound :
    IsBoundaryEdge (0 : Fin 4) (3 : Fin 4) := by
  refine ⟨by decide, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩

/-- Negative test (`IsBoundaryEdge`): diagonal `(0, 2)` is NOT a boundary edge of a 4-gon. -/
theorem sanity_not_isBoundaryEdge_diag :
    ¬ IsBoundaryEdge (0 : Fin 4) (2 : Fin 4) := by
  rintro ⟨_, h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> simp at *

/-- Affirmative test (`IsNonCrossing`): the empty graph `⊥` on `Fin 4` is non-crossing. -/
theorem sanity_isNonCrossing_bot :
    IsNonCrossing (⊥ : SimpleGraph (Fin 4)) := by
  intro a b c d _ _ _ ⟨hac, _⟩
  exact hac

/-- Negative test (`IsNonCrossing`): the complete graph `⊤` on `Fin 4` has crossing diagonals. -/
theorem sanity_not_isNonCrossing_top4 :
    ¬ IsNonCrossing (⊤ : SimpleGraph (Fin 4)) := by
  intro hnc
  exact hnc 0 1 2 3 (by decide) (by decide) (by decide) ⟨by decide, by decide⟩

/-- Affirmative test (`IsPolygonTriangulation`): `zigzagGraph 3` (`K_3`) is a polygon triangulation. -/
theorem sanity_isPolygonTriangulation_k3 :
    IsPolygonTriangulation (zigzagGraph 3) := by
  refine ⟨le_refl 3, ?_, ?_, ?_⟩
  · intro u v ⟨hne, _⟩
    dsimp [zigzagGraph]
    fin_cases u <;> fin_cases v <;> simp_all
  · intro a b c d hab hbc hcd
    have := a.2; have := b.2; have := c.2; have := d.2
    rw [Fin.lt_def] at hab hbc hcd
    omega
  · intro H hle _
    apply le_antisymm _ hle
    intro u v huv
    have hne := H.ne_of_adj huv
    dsimp [zigzagGraph]
    fin_cases u <;> fin_cases v <;> simp_all

/-- Negative test (`IsPolygonTriangulation`): the empty 4-gon boundary cycle is NOT maximal
(missing a diagonal), so it fails `IsPolygonTriangulation`. -/
theorem sanity_not_isPolygonTriangulation_c4 :
    ¬ IsPolygonTriangulation (SimpleGraph.fromEdgeSet
      {s((0 : Fin 4), 1), s(1, 2), s(2, 3), s(3, 0)}) := by
  intro hT
  let C4 : SimpleGraph (Fin 4) := SimpleGraph.fromEdgeSet
    {s((0 : Fin 4), 1), s(1, 2), s(2, 3), s(3, 0)}
  let H : SimpleGraph (Fin 4) := C4 ⊔ SimpleGraph.fromEdgeSet {s((0 : Fin 4), 2)}
  have hnc : IsNonCrossing H := by
    intro a b c d hab hbc hcd ⟨hac, hbd⟩
    have ha : a = 0 := by
      have := a.2; have := b.2; have := c.2; have := d.2
      rw [Fin.lt_def] at hab hbc hcd; ext; omega
    have hb : b = 1 := by
      have := a.2; have := b.2; have := c.2; have := d.2
      rw [Fin.lt_def] at hab hbc hcd; ext; omega
    have hc : c = 2 := by
      have := a.2; have := b.2; have := c.2; have := d.2
      rw [Fin.lt_def] at hab hbc hcd; ext; omega
    have hd : d = 3 := by
      have := a.2; have := b.2; have := c.2; have := d.2
      rw [Fin.lt_def] at hab hbc hcd; ext; omega
    subst ha; subst hb; subst hc; subst hd
    dsimp [H, C4] at hbd
    rcases hbd with h1 | h2
    · simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff] at h1
      rcases h1.1 with h | h | h | h <;> simp [Sym2.eq_iff] at h
    · simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at h2
      have h2' := h2.1
      simp [Sym2.eq_iff] at h2'
  have hEq := hT.2.2.2 H le_sup_left hnc
  have h02 : H.Adj 0 2 := Or.inr (by simp [SimpleGraph.fromEdgeSet_adj])
  rw [hEq] at h02
  simp only [C4, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff] at h02
  rcases h02.1 with h | h | h | h <;> simp [Sym2.eq_iff] at h

/-- Affirmative test (`zigzagGraph`): vertices `0` and `2` are adjacent in `Z_4`. -/
theorem sanity_zigzagGraph_adj_02 :
    (zigzagGraph 4).Adj 0 2 :=
  Or.inr (Or.inr (Or.inl rfl))

/-- Negative test (`zigzagGraph`): vertices `0` and `3` are NOT adjacent in `Z_4`. -/
theorem sanity_zigzagGraph_not_adj_03 :
    ¬ (zigzagGraph 4).Adj 0 3 := by
  dsimp [zigzagGraph]; omega

/-- Affirmative test (`matchingCount`): `m_0(Z_4) = 1`. -/
theorem sanity_matchingCount_zero_z4 :
    matchingCount (zigzagGraph 4) 0 = 1 := by
  have h : matchingCount (zigzagGraph 4) 0 =
      match 0 with
      | 0 => 1
      | 1 => matchingCount (zigzagGraph 3) 1 + matchingCount (zigzagGraph 2) 0 +
             matchingCount (zigzagGraph 1) 0
      | k + 2 => matchingCount (zigzagGraph 3) (k + 2) + matchingCount (zigzagGraph 2) (k + 1) +
                 matchingCount (zigzagGraph 1) (k + 1) + matchingCount (zigzagGraph 0) k :=
    zigzag_matchingCount_recurrence 0 0
  exact h

/-- Negative test (`matchingCount`): `m_2(Z_3) ≠ 1` (in fact `m_2(Z_3) = 0` since `2 * 2 > 3`). -/
theorem sanity_matchingCount_z3_k2_ne_one :
    matchingCount (zigzagGraph 3) 2 ≠ 1 := by
  intro h
  have hpos : 0 < matchingCount (zigzagGraph 3) 2 := by omega
  unfold matchingCount at hpos
  obtain ⟨M, hM⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_filter, Finset.mem_powersetCard] at hM
  obtain ⟨⟨hsub, hcard⟩, hdisj⟩ := hM
  obtain ⟨e1, e2, hne, rfl⟩ := Finset.card_eq_two.mp hcard
  have he1 : e1 ∈ (zigzagGraph 3).edgeFinset := hsub (Finset.mem_insert_self _ _)
  have he2 : e2 ∈ (zigzagGraph 3).edgeFinset := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  rw [SimpleGraph.mem_edgeFinset] at he1 he2
  induction e1 using Sym2.ind with
  | _ a b =>
    induction e2 using Sym2.ind with
    | _ c d =>
      have hab : a ≠ b := (zigzagGraph 3).ne_of_adj he1
      have hcd : c ≠ d := (zigzagGraph 3).ne_of_adj he2
      have hno : ∀ v : Fin 3, ¬ (v ∈ s(a, b) ∧ v ∈ s(c, d)) :=
        hdisj s(a, b) (Finset.mem_insert_self _ _) s(c, d)
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hne
      have ha_ne_c : a.1 ≠ c.1 := fun he => hno a ⟨Sym2.mem_mk_left _ _, Fin.ext he ▸ Sym2.mem_mk_left _ _⟩
      have ha_ne_d : a.1 ≠ d.1 := fun he => hno a ⟨Sym2.mem_mk_left _ _, Fin.ext he ▸ Sym2.mem_mk_right _ _⟩
      have hb_ne_c : b.1 ≠ c.1 := fun he => hno b ⟨Sym2.mem_mk_right _ _, Fin.ext he ▸ Sym2.mem_mk_left _ _⟩
      have hb_ne_d : b.1 ≠ d.1 := fun he => hno b ⟨Sym2.mem_mk_right _ _, Fin.ext he ▸ Sym2.mem_mk_right _ _⟩
      have hab' : a.1 ≠ b.1 := Fin.val_ne_of_ne hab
      have hcd' : c.1 ≠ d.1 := Fin.val_ne_of_ne hcd
      have := a.2; have := b.2; have := c.2; have := d.2
      omega

end ZigzagTriangulationMatchings.Sanity
