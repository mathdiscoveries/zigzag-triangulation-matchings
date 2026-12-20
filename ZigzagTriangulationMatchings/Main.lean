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
public import ZigzagTriangulationMatchings.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ZigzagTriangulationMatchings.Matching
import ZigzagTriangulationMatchings.Polygon
import ZigzagTriangulationMatchings.Zigzag

/-!
# Main Theorems for `ZigzagTriangulationMatchings`

Proves all five compared theorems in `Challenge.lean` / `comparator.json`:
1. `zigzag_is_triangulation`: explicit cyclic realization of `Z_n` (`n ≥ 3`).
2. `zigzag_matchingCount_bound`: sharp upper bound `m_k(G) ≤ m_k(Z_n)` for all `n, k`.
3. `zigzag_matchingCount_eq_iff`: sharp uniqueness `m_k(G) = m_k(Z_n) ↔ G ≃g Z_n` for all
   `n ≥ 6`, `2 ≤ k`, `2k < n`.
4. `zigzag_matchingCount_recurrence`: 4-term recurrence `(1)` for `Z_{s+4}`.
5. `zigzag_delete_internal_lt`: strict internal vertex deletion inequality `(6)`.

All proof/tactic helper modules are imported privately so the public elaboration surface matches
`Challenge.lean` byte-for-byte.
-/

@[expose] public section

open scoped Classical

namespace ZigzagTriangulationMatchings

private lemma zigM_recurrence_split (n q : ℕ) (hn : 4 ≤ n) :
    zigM n (q + 1) =
      zigM (n - 1) (q + 1) + zigM (n - 2) q + zigM (n - 3) q +
      (if q = 0 then 0 else zigM (n - 4) (q - 1)) := by
  obtain ⟨s, rfl⟩ : ∃ s, n = s + 4 := ⟨n - 4, by omega⟩
  cases q with
  | zero =>
    simp only [zigM, ↓reduceIte, add_zero, show s + 4 - 1 = s + 3 by omega,
      show s + 4 - 2 = s + 2 by omega, show s + 4 - 3 = s + 1 by omega]
  | succ r =>
    simp only [zigM, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
      show s + 4 - 1 = s + 3 by omega, show s + 4 - 2 = s + 2 by omega,
      show s + 4 - 3 = s + 1 by omega, show s + 4 - 4 = s by omega]

private lemma zigzagGraph_adj_iff {n : ℕ} (i j : Fin n) :
    (zigzagGraph n).Adj i j ↔
      i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 ∨ i.1 + 2 = j.1 ∨ j.1 + 2 = i.1 := Iff.rfl

private lemma matchingCount_congr_any {V W : Type*}
    {iV : Fintype V} {dV : DecidableEq V} {iW : Fintype W} {dW : DecidableEq W}
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) (k : ℕ) :
    @matchingCount V iV dV G k = @matchingCount W iW dW H k :=
  @matchingCount_congr V W iV dV iW dW G H φ k

private lemma matchingCount_induce_le_zigM_equiv {n s : ℕ} {G : SimpleGraph (Fin n)}
    (hnc : IsNonCrossing G) (t : Set (Fin n)) (e : t ≃ Fin s) (k : ℕ)
    (hIH : 3 ≤ s → ∀ T : SimpleGraph (Fin s), IsPolygonTriangulation T →
      matchingCount T k ≤ zigM s k)
    {i : Fintype t} {d : DecidableEq t} :
    @matchingCount t i d (G.induce t) k ≤ zigM s k := by
  have hcard : @Fintype.card t (Subtype.fintype (Membership.mem t)) = s :=
    (@Fintype.card_congr _ _ (Subtype.fintype (Membership.mem t)) _ e).trans (Fintype.card_fin s)
  have h0 := matchingCount_induce_le_zigM hnc t hcard k hIH
  have hsub : ∀ (j : Fintype t) (e' : DecidableEq t),
      @matchingCount t i d (G.induce t) k = @matchingCount t j e' (G.induce t) k := fun j e' => by
    rw [Subsingleton.elim i j, Subsingleton.elim d e']
  exact (hsub _ _).trans_le h0

set_option maxHeartbeats 400000 in
/-- Helper for Case B (when vertex `aH = 0` of `H = G' - v0` is an ear of `H`):
proves both the per-size bound and the equality rigidity (`2 ≤ k`, `2k < n`). -/
private lemma caseB_bound_and_eq {n : ℕ} (hn6 : 6 ≤ n) {G' : SimpleGraph (Fin n)}
    (hG' : IsPolygonTriangulation G')
    (hnbr0 : G'.neighborFinset ⟨0, by omega⟩ = {⟨1, by omega⟩, ⟨n - 1, by omega⟩})
    (hH : IsPolygonTriangulation (G'.comap (fun i : Fin (n - 1) => ⟨i.1 + 1, by omega⟩)))
    (hdeg_a : ((G'.comap (fun i : Fin (n - 1) => ⟨i.1 + 1, by omega⟩)).neighborFinset
      ⟨0, by omega⟩).card = 2)
    (hIH : ∀ m : ℕ, 3 ≤ m → m < n → ∀ G₀ : SimpleGraph (Fin m), IsPolygonTriangulation G₀ →
      (∀ k, matchingCount G₀ k ≤ zigM m k) ∧
      (∀ k, 6 ≤ m → 2 ≤ k → 2 * k < m → matchingCount G₀ k = zigM m k →
        Nonempty (G₀ ≃g zigzagGraph m))) :
    (∀ k, matchingCount G' k ≤ zigM n k) ∧
    (∀ k, 2 ≤ k → 2 * k < n → matchingCount G' k = zigM n k →
      Nonempty (G' ≃g zigzagGraph n)) := by
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  let v2 : Fin n := ⟨2, by omega⟩
  let vn : Fin n := ⟨n - 1, by omega⟩
  let H : SimpleGraph (Fin (n - 1)) := G'.comap (fun i : Fin (n - 1) => ⟨i.1 + 1, by omega⟩)
  let aH : Fin (n - 1) := ⟨0, by omega⟩
  let cH : Fin (n - 1) := ⟨1, by omega⟩
  let bH : Fin (n - 1) := ⟨n - 2, by omega⟩
  have hH_ear := triangulation_zero_ear_props (n := n - 1) (by omega) (G := H) hH hdeg_a
  have hnbr_aH : H.neighborFinset aH = {cH, bH} := by
    have h1 : (⟨n - 1 - 1, by omega⟩ : Fin (n - 1)) = bH := by ext; dsimp [bH]; omega
    have h0 := hH_ear.1
    rw [h1] at h0
    convert h0
  have hadj_cb : H.Adj cH bH := by
    have h1 : (⟨n - 1 - 1, by omega⟩ : Fin (n - 1)) = bH := by ext; dsimp [bH]; omega
    simpa [cH, h1] using hH_ear.2.1
  -- T = H.comap (i ↦ i + 1) on Fin (n - 2), which is a polygon triangulation of order l = n - 2.
  let l : ℕ := n - 2
  have hl4 : 4 ≤ l := by omega
  let T : SimpleGraph (Fin l) := H.comap (fun i : Fin l => ⟨i.1 + 1, by omega⟩)
  have hT : IsPolygonTriangulation T := by
    have heq : n - 1 - 1 = l := by omega
    have hT0 := hH_ear.2.2
    let e : Fin l ≃ Fin (n - 1 - 1) := finCongr heq.symm
    have hev : ∀ z : Fin l, (e z).1 = z.1 := fun _ => rfl
    have hesv : ∀ z : Fin (n - 1 - 1), (e.symm z).1 = z.1 := fun _ => rfl
    have hcomp : T = (H.comap (fun i : Fin (n - 1 - 1) => ⟨i.1 + 1, by omega⟩)).comap e := by
      ext x y; rfl
    rw [hcomp]
    rcases hT0 with ⟨hm3, hbd, hnc, hmax⟩
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro x y hxy
      apply hbd
      rcases hxy with ⟨hne, h1 | h2 | ⟨h0, hl1⟩ | ⟨h0, hl1⟩⟩
      · exact ⟨fun h => hne (e.injective h), Or.inl h1⟩
      · exact ⟨fun h => hne (e.injective h), Or.inr (Or.inl h2)⟩
      · exact ⟨fun h => hne (e.injective h), Or.inr (Or.inr (Or.inl ⟨h0, by omega⟩))⟩
      · exact ⟨fun h => hne (e.injective h), Or.inr (Or.inr (Or.inr ⟨h0, by omega⟩))⟩
    · exact isNonCrossing_comap_strictMono (fun x y hxy => by rw [Fin.lt_def] at hxy ⊢; exact hxy) hnc
    · intro K hle hKnc
      have hEq := hmax (K.comap e.symm)
        (fun x y hxy => by
          change K.Adj (e.symm x) (e.symm y)
          apply hle
          change (H.comap (fun i : Fin (n - 1 - 1) => ⟨i.1 + 1, by omega⟩)).Adj (e (e.symm x)) (e (e.symm y))
          simpa using hxy)
        (isNonCrossing_comap_strictMono (fun x y hxy => by rw [Fin.lt_def] at hxy ⊢; exact hxy) hKnc)
      ext x y
      have := congrFun (congrFun (congrArg SimpleGraph.Adj hEq) (e x)) (e y)
      simpa [SimpleGraph.comap] using this
  let cT : Fin l := ⟨0, by omega⟩
  let bT : Fin l := ⟨l - 1, by omega⟩
  -- Canonical isomorphisms between induced subgraphs of G', H, and T.
  let hiso_H : (G'.induce {x : Fin n | x ≠ v0}) ≃g H := {
    toEquiv := {
      toFun := fun x => ⟨x.1.1 - 1, by have := x.1.2; have := x.2; simp [v0, Fin.ext_iff] at this; omega⟩
      invFun := fun i => ⟨⟨i.1 + 1, by have := i.2; omega⟩, by simp [v0, Fin.ext_iff]⟩
      left_inv := fun x => by ext; have := x.2; simp [v0, Fin.ext_iff] at this; change (x.1.1 - 1) + 1 = x.1.1; omega
      right_inv := fun i => by ext; change (i.1 + 1) - 1 = i.1; omega
    }
    map_rel_iff' := by
      intro x y
      have hx : x.1.1 ≠ 0 := by have := x.2; simp [v0, Fin.ext_iff] at this; exact this
      have hy : y.1.1 ≠ 0 := by have := y.2; simp [v0, Fin.ext_iff] at this; exact this
      change G'.Adj ⟨x.1.1 - 1 + 1, _⟩ ⟨y.1.1 - 1 + 1, _⟩ ↔ G'.Adj x.1 y.1
      have hx' : (⟨x.1.1 - 1 + 1, by have := x.1.2; omega⟩ : Fin n) = x.1 := by ext; dsimp only; omega
      have hy' : (⟨y.1.1 - 1 + 1, by have := y.1.2; omega⟩ : Fin n) = y.1 := by ext; dsimp only; omega
      rw [hx', hy']
  }
  let hiso_T : (G'.induce {x : Fin n | x ≠ v0 ∧ x ≠ v1}) ≃g T := {
    toEquiv := {
      toFun := fun x => ⟨x.1.1 - 2, by
        have h1 := x.2.1; have h2 := x.2.2; have := x.1.2
        simp [v0, v1, Fin.ext_iff] at h1 h2; omega⟩
      invFun := fun i => ⟨⟨i.1 + 2, by have := i.2; omega⟩,
        ⟨by simp [v0, Fin.ext_iff], by simp [v1, Fin.ext_iff]⟩⟩
      left_inv := fun x => by
        ext; have h1 := x.2.1; have h2 := x.2.2
        simp [v0, v1, Fin.ext_iff] at h1 h2; change (x.1.1 - 2) + 2 = x.1.1; omega
      right_inv := fun i => by ext; change (i.1 + 2) - 2 = i.1; omega
    }
    map_rel_iff' := by
      intro x y
      have hx1 := x.2.1; have hx2 := x.2.2; have hy1 := y.2.1; have hy2 := y.2.2
      simp [v0, v1, Fin.ext_iff] at hx1 hx2 hy1 hy2
      change G'.Adj ⟨(x.1.1 - 2 + 1) + 1, _⟩ ⟨(y.1.1 - 2 + 1) + 1, _⟩ ↔ G'.Adj x.1 y.1
      have hx' : (⟨(x.1.1 - 2 + 1) + 1, by have := x.1.2; omega⟩ : Fin n) = x.1 := by ext; dsimp only; omega
      have hy' : (⟨(y.1.1 - 2 + 1) + 1, by have := y.1.2; omega⟩ : Fin n) = y.1 := by ext; dsimp only; omega
      rw [hx', hy']
  }
  have hiso_Hb : (G'.induce {x : Fin n | x ≠ v0 ∧ x ≠ vn}) ≃g (H.induce {x : Fin (n - 1) | x ≠ bH}) := {
    toEquiv := {
      toFun := fun x => ⟨⟨x.1.1 - 1, by
        have h1 := x.2.1; have := x.1.2; simp [v0, Fin.ext_iff] at h1; omega⟩,
        by
          have h1 := x.2.1; have h2 := x.2.2
          simp [v0, vn, bH, Fin.ext_iff] at h1 h2 ⊢; omega⟩
      invFun := fun i => ⟨⟨i.1.1 + 1, by have := i.1.2; omega⟩,
        ⟨by simp [v0, Fin.ext_iff], by
          have := i.2; simp [vn, bH, Fin.ext_iff] at this ⊢; omega⟩⟩
      left_inv := fun x => by
        ext; have h1 := x.2.1; simp [v0, Fin.ext_iff] at h1; change (x.1.1 - 1) + 1 = x.1.1; omega
      right_inv := fun i => by ext; change (i.1.1 + 1) - 1 = i.1.1; omega
    }
    map_rel_iff' := by
      intro x y
      have hx1 := x.2.1; have hy1 := y.2.1
      simp [v0, Fin.ext_iff] at hx1 hy1
      change G'.Adj ⟨x.1.1 - 1 + 1, _⟩ ⟨y.1.1 - 1 + 1, _⟩ ↔ G'.Adj x.1 y.1
      have hx' : (⟨x.1.1 - 1 + 1, by have := x.1.2; omega⟩ : Fin n) = x.1 := by ext; dsimp only; omega
      have hy' : (⟨y.1.1 - 1 + 1, by have := y.1.2; omega⟩ : Fin n) = y.1 := by ext; dsimp only; omega
      rw [hx', hy']
  }
  -- In Hb := H.induce {x | x ≠ bH}, vertex aH_sub has unique neighbor cH_sub.
  let Hb := H.induce {x : Fin (n - 1) | x ≠ bH}
  let aH_sub : {x : Fin (n - 1) | x ≠ bH} := ⟨aH, by simp [aH, bH, Fin.ext_iff]; omega⟩
  let cH_sub : {x : Fin (n - 1) | x ≠ bH} := ⟨cH, by simp [cH, bH, Fin.ext_iff]; omega⟩
  have hnbr_aHb : Hb.neighborFinset aH_sub = {cH_sub} := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, Subtype.ext_iff]
    change H.Adj aH x.1 ↔ x.1 = cH
    rw [← SimpleGraph.mem_neighborFinset, hnbr_aH, Finset.mem_insert, Finset.mem_singleton]
    have hxb : x.1 ≠ bH := x.2
    constructor
    · rintro (h | h)
      · exact h
      · exact (hxb h).elim
    · intro h; left; exact h
  have hiso_Tb : (Hb.induce {x | x ≠ aH_sub}) ≃g (T.induce {x : Fin l | x ≠ bT}) := {
    toEquiv := {
      toFun := fun x => ⟨⟨x.1.1.1 - 1, by
        have h1 := x.1.2; have h2 := x.2; have := x.1.1.2
        simp [aH_sub, aH, bH, Subtype.ext_iff, Fin.ext_iff] at h1 h2; omega⟩,
        by
          have h1 := x.1.2; have h2 := x.2
          simp [aH_sub, aH, bH, bT, Subtype.ext_iff, Fin.ext_iff] at h1 h2 ⊢; omega⟩
      invFun := fun i => ⟨⟨⟨i.1.1 + 1, by have := i.1.2; omega⟩,
        by have := i.2; simp [bH, bT, Fin.ext_iff] at this ⊢; omega⟩,
        by simp [aH_sub, aH, Subtype.ext_iff, Fin.ext_iff]⟩
      left_inv := fun x => by
        ext; have h2 := x.2; simp [aH_sub, aH, Subtype.ext_iff, Fin.ext_iff] at h2; change (x.1.1.1 - 1) + 1 = x.1.1.1; omega
      right_inv := fun i => by ext; change (i.1.1 + 1) - 1 = i.1.1; omega
    }
    map_rel_iff' := by
      intro x y
      have hx2 := x.2; have hy2 := y.2
      simp [aH_sub, aH, Subtype.ext_iff, Fin.ext_iff] at hx2 hy2
      change H.Adj ⟨x.1.1.1 - 1 + 1, _⟩ ⟨y.1.1.1 - 1 + 1, _⟩ ↔ H.Adj x.1.1 y.1.1
      have hx' : (⟨x.1.1.1 - 1 + 1, by have := x.1.1.2; omega⟩ : Fin (n - 1)) = x.1.1 := by ext; dsimp only; omega
      have hy' : (⟨y.1.1.1 - 1 + 1, by have := y.1.1.2; omega⟩ : Fin (n - 1)) = y.1.1 := by ext; dsimp only; omega
      rw [hx', hy']
  }
  have hiso_Tbc : (Hb.induce {x | x ≠ aH_sub ∧ x ≠ cH_sub}) ≃g
      (T.induce {x : Fin l | x ≠ bT ∧ x ≠ cT}) := {
    toEquiv := {
      toFun := fun x => ⟨⟨x.1.1.1 - 1, by
        have h1 := x.1.2; have h2 := x.2.1; have := x.1.1.2
        simp [aH_sub, aH, bH, Subtype.ext_iff, Fin.ext_iff] at h1 h2; omega⟩,
        ⟨by
          have h1 := x.1.2; have h2 := x.2.1
          simp [aH_sub, aH, bH, bT, Subtype.ext_iff, Fin.ext_iff] at h1 h2 ⊢; omega,
         by
          have h2 := x.2.1; have h3 := x.2.2
          simp [aH_sub, cH_sub, aH, cH, cT, Subtype.ext_iff, Fin.ext_iff] at h2 h3 ⊢; omega⟩⟩
      invFun := fun i => ⟨⟨⟨i.1.1 + 1, by have := i.1.2; omega⟩,
        by have := i.2.1; simp [bH, bT, Fin.ext_iff] at this ⊢; omega⟩,
        ⟨by simp [aH_sub, aH, Subtype.ext_iff, Fin.ext_iff],
         by have := i.2.2; simp [cH_sub, cH, cT, Subtype.ext_iff, Fin.ext_iff] at this ⊢; omega⟩⟩
      left_inv := fun x => by
        ext; have h2 := x.2.1; simp [aH_sub, aH, Subtype.ext_iff, Fin.ext_iff] at h2; change (x.1.1.1 - 1) + 1 = x.1.1.1; omega
      right_inv := fun i => by ext; change (i.1.1 + 1) - 1 = i.1.1; omega
    }
    map_rel_iff' := by
      intro x y
      have hx2 := x.2.1; have hy2 := y.2.1
      simp [aH_sub, aH, Subtype.ext_iff, Fin.ext_iff] at hx2 hy2
      change H.Adj ⟨x.1.1.1 - 1 + 1, _⟩ ⟨y.1.1.1 - 1 + 1, _⟩ ↔ H.Adj x.1.1 y.1.1
      have hx' : (⟨x.1.1.1 - 1 + 1, by have := x.1.1.2; omega⟩ : Fin (n - 1)) = x.1.1 := by ext; dsimp only; omega
      have hy' : (⟨y.1.1.1 - 1 + 1, by have := y.1.1.2; omega⟩ : Fin (n - 1)) = y.1.1 := by ext; dsimp only; omega
      rw [hx', hy']
  }
  -- Equation (5) identity for k = r + 2.
  have heq5 : ∀ r : ℕ,
      matchingCount G' (r + 2) =
        matchingCount H (r + 2) + matchingCount T (r + 1) +
        matchingCount (T.induce {x : Fin l | x ≠ bT}) (r + 1) +
        matchingCount (T.induce {x : Fin l | x ≠ bT ∧ x ≠ cT}) r := by
    intro r
    have h1n : v1 ≠ vn := by simp [v1, vn, Fin.ext_iff]; omega
    rw [matchingCount_split_deg2 G' h1n hnbr0 (r + 1)]
    rw [matchingCount_congr_any hiso_H, matchingCount_congr_any hiso_T, matchingCount_congr_any hiso_Hb]
    rw [matchingCount_split_deg1 Hb hnbr_aHb r]
    rw [matchingCount_congr_any hiso_Tb, matchingCount_congr_any hiso_Tbc]
    ring
  -- Individual bounds for all four pieces via IH + matchingCount_induce_le_zigM.
  have hH_le : ∀ k, matchingCount H k ≤ zigM (n - 1) k :=
    (hIH (n - 1) (by omega) (by omega) H hH).1
  have hT_le : ∀ k, matchingCount T k ≤ zigM l k :=
    (hIH l (by omega) (by omega) T hT).1
  have hTb_le : ∀ k, matchingCount (T.induce {x : Fin l | x ≠ bT}) k ≤ zigM (l - 1) k := by
    intro k
    let e : ({x : Fin l | x ≠ bT} : Set (Fin l)) ≃ Fin (l - 1) := {
      toFun := fun x => ⟨x.1.1, by have := x.1.2; have := x.2; simp [bT, Fin.ext_iff] at this; omega⟩
      invFun := fun i => ⟨⟨i.1, by have := i.2; omega⟩, by simp [bT, Fin.ext_iff]; have := i.2; omega⟩
      left_inv := fun x => by ext; rfl
      right_inv := fun i => by ext; rfl
    }
    exact matchingCount_induce_le_zigM_equiv hT.2.2.1 _ e k
      (fun hm3 K hK => (hIH (l - 1) hm3 (by omega) K hK).1 k)
  have hTbc_le : ∀ k, matchingCount (T.induce {x : Fin l | x ≠ bT ∧ x ≠ cT}) k ≤ zigM (l - 2) k := by
    intro k
    let e : ({x : Fin l | x ≠ bT ∧ x ≠ cT} : Set (Fin l)) ≃ Fin (l - 2) := {
      toFun := fun x => ⟨x.1.1 - 1, by
        have := x.1.2; have h1 := x.2.1; have h2 := x.2.2
        simp [bT, cT, Fin.ext_iff] at h1 h2; omega⟩
      invFun := fun i => ⟨⟨i.1 + 1, by have := i.2; omega⟩,
        ⟨by simp [bT, Fin.ext_iff]; have := i.2; omega, by simp [cT, Fin.ext_iff]⟩⟩
      left_inv := fun x => by
        ext; have h2 := x.2.2; simp [cT, Fin.ext_iff] at h2; change (x.1.1 - 1) + 1 = x.1.1; omega
      right_inv := fun i => by ext; change (i.1 + 1) - 1 = i.1; omega
    }
    exact matchingCount_induce_le_zigM_equiv hT.2.2.1 _ e k
      (fun hm3 K hK => (hIH (l - 2) hm3 (by omega) K hK).1 k)
  constructor
  · -- Part 1: upper bound for all k.
    intro k
    match k with
    | 0 => rw [matchingCount_zero, zigM_zero]
    | 1 =>
      have h1n : v1 ≠ vn := by simp [v1, vn, Fin.ext_iff]; omega
      rw [matchingCount_split_deg2 G' h1n hnbr0 0, matchingCount_congr_any hiso_H,
        matchingCount_zero, matchingCount_zero]
      have hrec := zigM_recurrence_split n 0 (by omega)
      simp only [↓reduceIte, add_zero, zigM_zero] at hrec
      change zigM n 1 = zigM (n - 1) 1 + 1 + 1 at hrec
      change matchingCount H 1 + 1 + 1 ≤ zigM n 1
      have hH1 := hH_le 1
      omega
    | r + 2 =>
      rw [heq5 r]
      have hrec := zigM_recurrence_split n (r + 1) (by omega)
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hrec
      have he1 : n - 2 = l := rfl
      have he2 : n - 3 = l - 1 := by omega
      have he3 : n - 4 = l - 2 := by omega
      rw [he1, he2, he3] at hrec
      change zigM n (r + 2) = zigM (n - 1) (r + 2) + zigM l (r + 1) + zigM (l - 1) (r + 1) + zigM (l - 2) r at hrec
      have b1 := hH_le (r + 2)
      have b2 := hT_le (r + 1)
      have b3 := hTb_le (r + 1)
      have b4 := hTbc_le r
      omega
  · -- Part 2: equality for 2 ≤ k, 2k < n forces G' ≃g Z_n.
    intro k hk2 hkn hEq
    obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
    rw [heq5 r] at hEq
    have hrec := zigM_recurrence_split n (r + 1) (by omega)
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hrec
    have he1 : n - 2 = l := rfl
    have he2 : n - 3 = l - 1 := by omega
    have he3 : n - 4 = l - 2 := by omega
    rw [he1, he2, he3] at hrec
    change zigM n (r + 2) = zigM (n - 1) (r + 2) + zigM l (r + 1) + zigM (l - 1) (r + 1) + zigM (l - 2) r at hrec
    have b1 := hH_le (r + 2)
    have b2 := hT_le (r + 1)
    have b3 := hTb_le (r + 1)
    have b4 := hTbc_le r
    have hEqH : matchingCount H (r + 2) = zigM (n - 1) (r + 2) := by omega
    have hEqT : matchingCount T (r + 1) = zigM l (r + 1) := by omega
    have hEqTb : matchingCount (T.induce {x : Fin l | x ≠ bT}) (r + 1) = zigM (l - 1) (r + 1) := by omega
    have hEqTbc : matchingCount (T.induce {x : Fin l | x ≠ bT ∧ x ≠ cT}) r = zigM (l - 2) r := by omega
    cases r with
    | zero =>
      -- Subcase k = 2: equality for H forces H ≃g Z_{n-1}.
      have hH_iso : Nonempty (H ≃g zigzagGraph (n - 1)) := by
        by_cases hn6' : n = 6
        · exact triangulation_iso_zigzag_of_le_five (by omega) (by omega) hH
        · exact (hIH (n - 1) (by omega) (by omega) H hH).2 2 (by omega) (by omega) (by omega) hEqH
      obtain ⟨φH0⟩ := hH_iso
      -- Vertex φH0 aH has degree 2 in Z_{n-1} (n - 1 ≥ 5 ≥ 4), hence is 0 or n - 2.
      have hdeg_img : ((zigzagGraph (n - 1)).neighborFinset (φH0 aH)).card ≤ 2 := by
        have himg : (H.neighborFinset aH).image φH0 = (zigzagGraph (n - 1)).neighborFinset (φH0 aH) := by
          ext y
          simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset]
          constructor
          · rintro ⟨x, hx, rfl⟩; exact (φH0.map_rel_iff).mpr hx
          · intro hy
            refine ⟨φH0.symm y, (φH0.map_rel_iff).mp (by simpa using hy), Equiv.apply_symm_apply _ _⟩
        rw [← himg, Finset.card_image_of_injective _ φH0.injective, hdeg_a]
      have hend := zigzagGraph_end_of_deg_le_two (m := n - 1) (by omega) (φH0 aH) hdeg_img
      -- Orient φH so φH aH = 0.
      obtain ⟨φH, hφa⟩ : ∃ φ : H ≃g zigzagGraph (n - 1), φ aH = ⟨0, by omega⟩ := by
        rcases hend with h0 | hm1
        · exact ⟨φH0, Fin.ext h0⟩
        · refine ⟨φH0.trans (zigzagRevIso (n - 1)), ?_⟩
          ext; dsimp [zigzagRevIso]; omega
      -- Since H.Adj aH bH, φH bH ∈ {1, 2}.
      have hadj_ab : H.Adj aH bH := by
        rw [← SimpleGraph.mem_neighborFinset, hnbr_aH]; simp
      have hφab : (zigzagGraph (n - 1)).Adj ⟨0, by omega⟩ (φH bH) := by
        rw [← hφa]; exact (φH.map_rel_iff).mpr hadj_ab
      have hb12 : (φH bH).1 = 1 ∨ (φH bH).1 = 2 := by
        dsimp [zigzagGraph] at hφab; omega
      rcases hb12 with hb1 | hb2
      · -- Glue ear v0 onto H ≃g Z_{n-1} via φ := hiso_H.trans φH.
        let φ := hiso_H.trans φH
        have hφ_v1 : φ ⟨v1, by simp [v0, v1, Fin.ext_iff]⟩ = ⟨0, by omega⟩ := by
          change φH (hiso_H ⟨v1, _⟩) = ⟨0, by omega⟩
          have : hiso_H ⟨v1, by simp [v0, v1, Fin.ext_iff]⟩ = aH := by ext; dsimp [hiso_H, v1, aH]
          rw [this, hφa]
        have hφ_vn : φ ⟨vn, by simp [v0, vn, Fin.ext_iff]; omega⟩ = ⟨1, by omega⟩ := by
          change φH (hiso_H ⟨vn, _⟩) = ⟨1, by omega⟩
          have : hiso_H ⟨vn, by simp [v0, vn, Fin.ext_iff]; omega⟩ = bH := by
            ext; dsimp [hiso_H, vn, bH]; omega
          rw [this]; exact Fin.ext hb1
        exact glue_ear_to_zigzag (by omega) (by simp [v1, vn, Fin.ext_iff]; omega)
          (by simp [v0, v1, Fin.ext_iff]) (by simp [v0, vn, Fin.ext_iff]; omega)
          hnbr0 φ hφ_v1 hφ_vn
      · -- Contradiction: (φH bH).1 = 2 makes bT internal (label 1) in T ≃g Z_l, violating hEqTb at q = 1.
        exfalso
        let d : Fin l := ⟨1, by omega⟩
        have hiso_Tb_Z : (T.induce {x : Fin l | x ≠ bT}) ≃g
            ((zigzagGraph l).induce {y : Fin l | y ≠ d}) := {
          toEquiv := {
            toFun := fun x =>
              let hx0 : (φH ⟨x.1.1 + 1, by have := x.1.2; omega⟩).1 ≠ 0 := by
                intro h0
                have hEq' : φH ⟨x.1.1 + 1, by have := x.1.2; omega⟩ = φH aH := by
                  rw [hφa]; exact Fin.ext h0
                have := congrArg Fin.val (φH.injective hEq')
                dsimp [aH] at this; omega
              ⟨⟨(φH ⟨x.1.1 + 1, by have := x.1.2; omega⟩).1 - 1, by
                have := (φH ⟨x.1.1 + 1, by have := x.1.2; omega⟩).2; omega⟩,
               by
                intro heq
                have hv : (φH ⟨x.1.1 + 1, by have := x.1.2; omega⟩).1 = 2 := by
                  have := congrArg Fin.val heq; dsimp [d] at this; omega
                have hEq' : φH ⟨x.1.1 + 1, by have := x.1.2; omega⟩ = φH bH := by
                  ext; omega
                have := congrArg Fin.val (φH.injective hEq')
                have hxb := x.2; simp [bT, bH, Fin.ext_iff] at hxb this; omega⟩
            invFun := fun y =>
              let z := φH.symm ⟨y.1.1 + 1, by have := y.1.2; omega⟩
              have hz0 : z.1 ≠ 0 := by
                intro h0
                have hz_eq : z = aH := Fin.ext h0
                have h1 := congrArg φH hz_eq
                simp only [z, Equiv.apply_symm_apply, hφa] at h1
                have := congrArg Fin.val h1; simp at this
              ⟨⟨z.1 - 1, by have := z.2; omega⟩,
               by
                intro heq
                have hzb : z = bH := by
                  ext; have := congrArg Fin.val heq; dsimp [bT, bH] at this ⊢; omega
                have h1 := congrArg φH hzb
                simp only [z, Equiv.apply_symm_apply] at h1
                have := congrArg Fin.val h1
                have hyne := y.2; simp [d, Fin.ext_iff] at hyne this; omega⟩
            left_inv := fun x => by
              ext
              have hx0 : (φH ⟨x.1.1 + 1, by have := x.1.2; omega⟩).1 ≠ 0 := by
                intro h0
                have hEq' : φH ⟨x.1.1 + 1, by have := x.1.2; omega⟩ = φH aH := by
                  rw [hφa]; exact Fin.ext h0
                have := congrArg Fin.val (φH.injective hEq')
                dsimp [aH] at this; omega
              have hsub : (⟨(φH ⟨x.1.1 + 1, by have := x.1.2; omega⟩).1 - 1 + 1,
                  by have := (φH ⟨x.1.1 + 1, by have := x.1.2; omega⟩).2; omega⟩ : Fin (n - 1)) =
                  φH ⟨x.1.1 + 1, by have := x.1.2; omega⟩ := by ext; dsimp only; omega
              dsimp only
              rw [hsub, φH.symm_apply_apply]
              change (x.1.1 + 1) - 1 = x.1.1; omega
            right_inv := fun y => by
              ext
              let z := φH.symm ⟨y.1.1 + 1, by have := y.1.2; omega⟩
              have hz0 : z.1 ≠ 0 := by
                intro h0
                have hz_eq : z = aH := Fin.ext h0
                have h1 := congrArg φH hz_eq
                simp only [z, φH.apply_symm_apply, hφa] at h1
                have := congrArg Fin.val h1; simp at this
              have hsub : (⟨z.1 - 1 + 1, by have := z.2; omega⟩ : Fin (n - 1)) = z := by ext; dsimp only; omega
              dsimp only [z] at hsub ⊢
              rw [hsub, φH.apply_symm_apply]
              change (y.1.1 + 1) - 1 = y.1.1; omega
          }
          map_rel_iff' := by
            intro x y
            have hx0 : (φH ⟨x.1.1 + 1, by have := x.1.2; omega⟩).1 ≠ 0 := by
              intro h0
              have hEq' : φH ⟨x.1.1 + 1, by have := x.1.2; omega⟩ = φH aH := by
                rw [hφa]; exact Fin.ext h0
              have := congrArg Fin.val (φH.injective hEq')
              dsimp [aH] at this; omega
            have hy0 : (φH ⟨y.1.1 + 1, by have := y.1.2; omega⟩).1 ≠ 0 := by
              intro h0
              have hEq' : φH ⟨y.1.1 + 1, by have := y.1.2; omega⟩ = φH aH := by
                rw [hφa]; exact Fin.ext h0
              have := congrArg Fin.val (φH.injective hEq')
              dsimp [aH] at this; omega
            have hrel := φH.map_rel_iff (a := ⟨x.1.1 + 1, by have := x.1.2; omega⟩)
              (b := ⟨y.1.1 + 1, by have := y.1.2; omega⟩)
            change (zigzagGraph l).Adj
              ⟨(φH ⟨x.1.1 + 1, by have := x.1.2; omega⟩).1 - 1, by have := (φH ⟨x.1.1 + 1, by have := x.1.2; omega⟩).2; omega⟩
              ⟨(φH ⟨y.1.1 + 1, by have := y.1.2; omega⟩).1 - 1, by have := (φH ⟨y.1.1 + 1, by have := y.1.2; omega⟩).2; omega⟩ ↔
              H.Adj ⟨x.1.1 + 1, _⟩ ⟨y.1.1 + 1, _⟩
            rw [← hrel, zigzagGraph_adj_iff, zigzagGraph_adj_iff]
            dsimp only
            constructor <;> (
              rintro (h | h | h | h)
              · exact Or.inl (by omega)
              · exact Or.inr (Or.inl (by omega))
              · exact Or.inr (Or.inr (Or.inl (by omega)))
              · exact Or.inr (Or.inr (Or.inr (by omega))))
        }
        have hlt := zigzag_delete_internal_lt_aux (l - 4)
          ⟨1, by omega⟩ (by change 0 < 1; omega) (by change 1 < l - 4 + 3; omega) 1 (by omega) (by omega)
        have hl_eq : l - 4 + 4 = l := by omega
        have hl3_eq : l - 4 + 3 = l - 1 := by omega
        have hlt' : matchingCount ((zigzagGraph l).induce {y : Fin l | y ≠ d}) 1 < zigM (l - 1) 1 := by
          rw [zigM_eq_matchingCount]
          have : ∀ (m1 m2 : ℕ) (he : m1 = m2) (d1 : Fin m1) (d2 : Fin m2),
              d1.1 = d2.1 →
              matchingCount ((zigzagGraph m1).induce {y | y ≠ d1}) 1 =
              matchingCount ((zigzagGraph m2).induce {y | y ≠ d2}) 1 := by
            rintro m1 _ rfl d1 d2 hd
            have : d1 = d2 := Fin.ext hd
            rw [this]
          have h1 := this (l - 4 + 4) l hl_eq ⟨1, by omega⟩ d rfl
          rw [h1, hl3_eq] at hlt
          exact hlt
        rw [← matchingCount_congr_any hiso_Tb_Z] at hlt'
        change matchingCount (T.induce {x : Fin l | x ≠ bT}) 1 = zigM (l - 1) 1 at hEqTb
        omega
    | succ r' =>
      -- Subcase k = r' + 3 ≥ 3: l = n - 2 ≥ 5 and 2(r' + 2) < l.
      have hl5 : 5 ≤ l := by omega
      have hT_iso : Nonempty (T ≃g zigzagGraph l) := by
        by_cases hl5' : l = 5
        · exact triangulation_iso_zigzag_of_le_five (by omega) (by omega) hT
        · exact (hIH l (by omega) (by omega) T hT).2 (r' + 2) (by omega) (by omega) (by omega) hEqT
      obtain ⟨ψT0⟩ := hT_iso
      -- By (6) applied to T - bT at q = r' + 2 (1 ≤ q, 2q ≤ l - 1), ψT0 bT must be an end of Z_l.
      have hb_end : (ψT0 bT).1 = 0 ∨ (ψT0 bT).1 + 1 = l := by
        by_contra hnot
        push Not at hnot
        obtain ⟨hb0, hbl⟩ := hnot
        have hiso_del : (T.induce {x : Fin l | x ≠ bT}) ≃g
            ((zigzagGraph l).induce {y : Fin l | y ≠ ψT0 bT}) := {
          toEquiv := {
            toFun := fun x => ⟨ψT0 x.1, fun h => x.2 (ψT0.injective h)⟩
            invFun := fun y => ⟨ψT0.symm y.1, fun h => y.2 (by
              have := congrArg ψT0 h; simpa using this)⟩
            left_inv := fun x => by ext; simp
            right_inv := fun y => by ext; simp
          }
          map_rel_iff' := ψT0.map_rel_iff
        }
        have hlt := zigzag_delete_internal_lt_aux (l - 4)
          ⟨(ψT0 bT).1, by have := (ψT0 bT).2; omega⟩ (by dsimp; omega) (by dsimp; have := (ψT0 bT).2; omega)
          (r' + 2) (by omega) (by omega)
        have hl_eq : l - 4 + 4 = l := by omega
        have hl3_eq : l - 4 + 3 = l - 1 := by omega
        have hlt' : matchingCount ((zigzagGraph l).induce {y : Fin l | y ≠ ψT0 bT}) (r' + 2) <
            zigM (l - 1) (r' + 2) := by
          rw [zigM_eq_matchingCount]
          have : ∀ (m1 m2 : ℕ) (he : m1 = m2) (d1 : Fin m1) (d2 : Fin m2),
              d1.1 = d2.1 →
              matchingCount ((zigzagGraph m1).induce {y | y ≠ d1}) (r' + 2) =
              matchingCount ((zigzagGraph m2).induce {y | y ≠ d2}) (r' + 2) := by
            rintro m1 _ rfl d1 d2 hd
            have : d1 = d2 := Fin.ext hd
            rw [this]
          have h1 := this (l - 4 + 4) l hl_eq ⟨(ψT0 bT).1, by have := (ψT0 bT).2; omega⟩ (ψT0 bT) rfl
          rw [h1, hl3_eq] at hlt
          exact hlt
        rw [← matchingCount_congr_any hiso_del] at hlt'
        change matchingCount (T.induce {x : Fin l | x ≠ bT}) (r' + 2) = zigM (l - 1) (r' + 2) at hEqTb
        omega
      -- Orient ψT so ψT bT = 0.
      obtain ⟨ψT, hψb⟩ : ∃ ψ : T ≃g zigzagGraph l, ψ bT = ⟨0, by omega⟩ := by
        rcases hb_end with h0 | hl1
        · exact ⟨ψT0, Fin.ext h0⟩
        · refine ⟨ψT0.trans (zigzagRevIso l), ?_⟩
          ext; dsimp [zigzagRevIso]; omega
      -- Since T.Adj bT cT, (ψT cT).1 ∈ {1, 2}.
      have hadj_bcT : T.Adj bT cT := by
        change H.Adj ⟨l - 1 + 1, _⟩ ⟨0 + 1, _⟩
        have h1 : (⟨l - 1 + 1, by omega⟩ : Fin (n - 1)) = bH := by ext; dsimp [bH, l]; omega
        have h2 : (⟨0 + 1, by omega⟩ : Fin (n - 1)) = cH := by ext; dsimp [cH]
        rw [h1, h2]
        exact (H.adj_comm _ _).mp hadj_cb
      have hψbc : (zigzagGraph l).Adj ⟨0, by omega⟩ (ψT cT) := by
        rw [← hψb]; exact (ψT.map_rel_iff).mpr hadj_bcT
      have hc12 : (ψT cT).1 = 1 ∨ (ψT cT).1 = 2 := by
        dsimp [zigzagGraph] at hψbc; omega
      rcases hc12 with hc1 | hc2
      · -- Glue two ears v0 and v1 onto T ≃g Z_l via ψ := hiso_T.trans ψT.
        let ψ := hiso_T.trans ψT
        have hnbr_v1 : G'.neighborFinset v1 = {v0, vn, v2} := by
          ext x
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
          by_cases hx0 : x = v0
          · subst hx0
            have h01 : G'.Adj v1 v0 := by
              dsimp only [v0, v1]
              rw [SimpleGraph.adj_comm, ← SimpleGraph.mem_neighborFinset, hnbr0]; simp
            simp [h01]
          · have hx_pos : 0 < x.1 := by simp [v0, Fin.ext_iff] at hx0; omega
            let xH : Fin (n - 1) := ⟨x.1 - 1, by have := x.2; omega⟩
            have hrel : G'.Adj v1 x ↔ H.Adj aH xH := by
              change G'.Adj v1 x ↔ G'.Adj ⟨0 + 1, _⟩ ⟨x.1 - 1 + 1, _⟩
              have h1 : (⟨0 + 1, by omega⟩ : Fin n) = v1 := by ext; rfl
              have h2 : (⟨x.1 - 1 + 1, by have := x.2; omega⟩ : Fin n) = x := by ext; dsimp only; omega
              rw [h1, h2]
            rw [hrel, ← SimpleGraph.mem_neighborFinset, hnbr_aH, Finset.mem_insert, Finset.mem_singleton]
            simp only [hx0, false_or, Fin.ext_iff, xH, cH, bH, v2, vn]
            omega
        have hψ_vn : ψ ⟨vn, ⟨by simp [v0, vn, Fin.ext_iff]; omega, by simp [v1, vn, Fin.ext_iff]; omega⟩⟩ =
            ⟨0, by omega⟩ := by
          change ψT (hiso_T ⟨vn, _⟩) = ⟨0, by omega⟩
          have : hiso_T ⟨vn, ⟨by simp [v0, vn, Fin.ext_iff]; omega, by simp [v1, vn, Fin.ext_iff]; omega⟩⟩ = bT := by
            ext; dsimp [hiso_T, vn, bT, l]; omega
          rw [this, hψb]
        have hψ_v2 : ψ ⟨v2, ⟨by simp [v0, v2, Fin.ext_iff], by simp [v1, v2, Fin.ext_iff]⟩⟩ =
            ⟨1, by omega⟩ := by
          change ψT (hiso_T ⟨v2, _⟩) = ⟨1, by omega⟩
          have : hiso_T ⟨v2, ⟨by simp [v0, v2, Fin.ext_iff], by simp [v1, v2, Fin.ext_iff]⟩⟩ = cT := by
            ext; dsimp [hiso_T, v2, cT]
          rw [this]; exact Fin.ext hc1
        exact glue_two_ears_to_zigzag (by omega)
          (by simp [v0, v1, Fin.ext_iff]) (by simp [v0, vn, Fin.ext_iff]; omega)
          (by simp [v0, v2, Fin.ext_iff]) (by simp [v1, vn, Fin.ext_iff]; omega)
          (by simp [v1, v2, Fin.ext_iff]) (by simp [vn, v2, Fin.ext_iff]; omega)
          hnbr0 hnbr_v1 ψ hψ_vn hψ_v2
      · -- Contradiction: (ψT cT).1 = 2 makes cT internal (label 1) in T - bT ≃g Z_{l-1},
        -- violating hEqTbc at q = r' + 1.
        exfalso
        let d : Fin (l - 1) := ⟨1, by omega⟩
        have hiso_Tbc_Z : (T.induce {x : Fin l | x ≠ bT ∧ x ≠ cT}) ≃g
            ((zigzagGraph (l - 1)).induce {y : Fin (l - 1) | y ≠ d}) := {
          toEquiv := {
            toFun := fun x =>
              have hx0 : (ψT x.1).1 ≠ 0 := by
                intro h0
                have hEq' : ψT x.1 = ψT bT := by rw [hψb]; exact Fin.ext h0
                exact x.2.1 (ψT.injective hEq')
              ⟨⟨(ψT x.1).1 - 1, by have := (ψT x.1).2; omega⟩,
               by
                intro heq
                have hv : (ψT x.1).1 = 2 := by
                  have := congrArg Fin.val heq; dsimp [d] at this; omega
                have hEq' : ψT x.1 = ψT cT := by ext; omega
                exact x.2.2 (ψT.injective hEq')⟩
            invFun := fun y =>
              let z := ψT.symm ⟨y.1.1 + 1, by have := y.1.2; omega⟩
              ⟨z,
               ⟨by
                  intro hzb
                  have h1 := congrArg ψT hzb
                  simp only [z, Equiv.apply_symm_apply, hψb] at h1
                  have := congrArg Fin.val h1; simp at this,
                by
                  intro hzc
                  have h1 := congrArg ψT hzc
                  simp only [z, Equiv.apply_symm_apply] at h1
                  have := congrArg Fin.val h1
                  have hyne := y.2; simp [d, Fin.ext_iff] at hyne this; omega⟩⟩
            left_inv := fun x => by
              ext
              have hx0 : (ψT x.1).1 ≠ 0 := by
                intro h0
                have hEq' : ψT x.1 = ψT bT := by rw [hψb]; exact Fin.ext h0
                exact x.2.1 (ψT.injective hEq')
              have hsub : (⟨(ψT x.1).1 - 1 + 1, by have := (ψT x.1).2; omega⟩ : Fin l) = ψT x.1 := by
                ext; dsimp only; omega
              dsimp only; rw [hsub, ψT.symm_apply_apply]
            right_inv := fun y => by
              ext; dsimp only; rw [ψT.apply_symm_apply]; change (y.1.1 + 1) - 1 = y.1.1; omega
          }
          map_rel_iff' := by
            intro x y
            have hx0 : (ψT x.1).1 ≠ 0 := by
              intro h0; exact x.2.1 (ψT.injective (by rw [hψb]; exact Fin.ext h0))
            have hy0 : (ψT y.1).1 ≠ 0 := by
              intro h0; exact y.2.1 (ψT.injective (by rw [hψb]; exact Fin.ext h0))
            have hrel := ψT.map_rel_iff (a := x.1) (b := y.1)
            change (zigzagGraph (l - 1)).Adj
              ⟨(ψT x.1).1 - 1, by have := (ψT x.1).2; omega⟩
              ⟨(ψT y.1).1 - 1, by have := (ψT y.1).2; omega⟩ ↔
              T.Adj x.1 y.1
            rw [← hrel, zigzagGraph_adj_iff, zigzagGraph_adj_iff]
            dsimp only
            constructor <;> (
              rintro (h | h | h | h)
              · exact Or.inl (by omega)
              · exact Or.inr (Or.inl (by omega))
              · exact Or.inr (Or.inr (Or.inl (by omega)))
              · exact Or.inr (Or.inr (Or.inr (by omega))))
        }
        have hlt := zigzag_delete_internal_lt_aux (l - 5)
          ⟨1, by omega⟩ (by change 0 < 1; omega) (by change 1 < l - 5 + 3; omega) (r' + 1) (by omega) (by omega)
        have hl1_eq : l - 5 + 4 = l - 1 := by omega
        have hl2_eq : l - 5 + 3 = l - 2 := by omega
        have hlt' : matchingCount ((zigzagGraph (l - 1)).induce {y : Fin (l - 1) | y ≠ d}) (r' + 1) <
            zigM (l - 2) (r' + 1) := by
          rw [zigM_eq_matchingCount]
          have : ∀ (m1 m2 : ℕ) (he : m1 = m2) (d1 : Fin m1) (d2 : Fin m2),
              d1.1 = d2.1 →
              matchingCount ((zigzagGraph m1).induce {y | y ≠ d1}) (r' + 1) =
              matchingCount ((zigzagGraph m2).induce {y | y ≠ d2}) (r' + 1) := by
            rintro m1 _ rfl d1 d2 hd
            have : d1 = d2 := Fin.ext hd
            rw [this]
          have h1 := this (l - 5 + 4) (l - 1) hl1_eq ⟨1, by omega⟩ d rfl
          rw [h1, hl2_eq] at hlt
          exact hlt
        rw [← matchingCount_congr_any hiso_Tbc_Z] at hlt'
        omega

/-- Combined strong induction establishing both `matchingCount G k ≤ zigM n k` (all `n, k`)
and equality rigidity `matchingCount G k = zigM n k → Nonempty (G ≃g zigzagGraph n)` for
`n ≥ 6`, `2 ≤ k`, `2k < n`. -/
private theorem zigzag_bound_and_eq_aux :
    ∀ n : ℕ, 3 ≤ n → ∀ G : SimpleGraph (Fin n), IsPolygonTriangulation G →
      (∀ k, matchingCount G k ≤ zigM n k) ∧
      (∀ k, 6 ≤ n → 2 ≤ k → 2 * k < n → matchingCount G k = zigM n k →
        Nonempty (G ≃g zigzagGraph n)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn3 G hG
    by_cases hn5 : n ≤ 5
    · obtain ⟨φ⟩ := triangulation_iso_zigzag_of_le_five hn3 hn5 hG
      refine ⟨fun k => ?_, fun _ hn6 _ _ _ => by omega⟩
      rw [matchingCount_congr φ, ← zigM_eq_matchingCount]
    · have hn6 : 6 ≤ n := by omega
      obtain ⟨G', hG', ⟨φG⟩, hnbr0, _, hH⟩ := triangulation_exists_rot_ear (by omega) hG
      -- Reduce to G' via φG : G ≃g G'.
      suffices hmain :
          (∀ k, matchingCount G' k ≤ zigM n k) ∧
          (∀ k, 2 ≤ k → 2 * k < n → matchingCount G' k = zigM n k →
            Nonempty (G' ≃g zigzagGraph n)) by
        refine ⟨fun k => by rw [matchingCount_congr φG]; exact hmain.1 k,
          fun k _ hk2 hkn hEq => ?_⟩
        rw [matchingCount_congr φG] at hEq
        obtain ⟨ψ⟩ := hmain.2 k hk2 hkn hEq
        exact ⟨φG.trans ψ⟩
      let H : SimpleGraph (Fin (n - 1)) := G'.comap (fun i : Fin (n - 1) => ⟨i.1 + 1, by omega⟩)
      let aH : Fin (n - 1) := ⟨0, by omega⟩
      let bH : Fin (n - 1) := ⟨n - 2, by omega⟩
      have hdeg_ge2 : ∀ u : Fin (n - 1), 2 ≤ (H.neighborFinset u).card := by
        intro u
        let u1 : Fin (n - 1) := ⟨(u.1 + 1) % (n - 1), Nat.mod_lt _ (by omega)⟩
        let u2 : Fin (n - 1) := ⟨(u.1 + (n - 2)) % (n - 1), Nat.mod_lt _ (by omega)⟩
        have hu1 : IsBoundaryEdge u u1 := by
          refine ⟨?_, ?_⟩
          · intro hEq; have hval := congrArg Fin.val hEq; dsimp [u1] at hval
            by_cases h : u.1 + 1 < n - 1
            · rw [Nat.mod_eq_of_lt h] at hval; omega
            · have hlast : u.1 + 1 = n - 1 := by have := u.2; omega
              rw [hlast, Nat.mod_self] at hval; omega
          · by_cases h : u.1 + 1 < n - 1
            · left; dsimp [u1]; rw [Nat.mod_eq_of_lt h]
            · right; right; right
              have hlast : u.1 + 1 = n - 1 := by have := u.2; omega
              exact ⟨by dsimp [u1]; rw [hlast, Nat.mod_self], hlast⟩
        have hu2 : IsBoundaryEdge u u2 := by
          refine ⟨?_, ?_⟩
          · intro hEq; have := congrArg Fin.val hEq; dsimp [u2] at this
            by_cases h0 : u.1 = 0
            · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)] at this; omega
            · have hmod : (u.1 + (n - 2)) % (n - 1) = u.1 - 1 := by
                rw [Nat.mod_eq_sub_mod (by omega), show u.1 + (n - 2) - (n - 1) = u.1 - 1 by omega,
                  Nat.mod_eq_of_lt (by have := u.2; omega)]
              rw [hmod] at this; omega
          · by_cases h0 : u.1 = 0
            · right; right; left
              exact ⟨h0, by dsimp [u2]; rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]; omega⟩
            · right; left
              have hmod : (u.1 + (n - 2)) % (n - 1) = u.1 - 1 := by
                rw [Nat.mod_eq_sub_mod (by omega), show u.1 + (n - 2) - (n - 1) = u.1 - 1 by omega,
                  Nat.mod_eq_of_lt (by have := u.2; omega)]
              dsimp [u2]; rw [hmod]; omega
        have hu12 : u1 ≠ u2 := by
          intro hEq; have := congrArg Fin.val hEq; dsimp [u1, u2] at this
          by_cases h0 : u.1 = 0
          · rw [h0, zero_add, zero_add, Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega)] at this; omega
          · by_cases hlast : u.1 + 1 = n - 1
            · rw [hlast, Nat.mod_self] at this
              have hmod : (u.1 + (n - 2)) % (n - 1) = u.1 - 1 := by
                rw [Nat.mod_eq_sub_mod (by omega), show u.1 + (n - 2) - (n - 1) = u.1 - 1 by omega,
                  Nat.mod_eq_of_lt (by have := u.2; omega)]
              rw [hmod] at this; omega
            · rw [Nat.mod_eq_of_lt (by have := u.2; omega)] at this
              have hmod : (u.1 + (n - 2)) % (n - 1) = u.1 - 1 := by
                rw [Nat.mod_eq_sub_mod (by omega), show u.1 + (n - 2) - (n - 1) = u.1 - 1 by omega,
                  Nat.mod_eq_of_lt (by have := u.2; omega)]
              rw [hmod] at this; omega
        have hsub : ({u1, u2} : Finset (Fin (n - 1))) ⊆ H.neighborFinset u := by
          intro x hx
          rw [SimpleGraph.mem_neighborFinset]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hH.2.1 u u1 hu1
          · exact hH.2.1 u u2 hu2
        have hle := Finset.card_le_card hsub
        rwa [Finset.card_pair hu12] at hle
      by_cases hdeg_a2 : (H.neighborFinset aH).card = 2
      · exact caseB_bound_and_eq hn6 hG' hnbr0 hH hdeg_a2 (fun m hm3 hmn => ih m hmn hm3)
      · by_cases hdeg_b2 : (H.neighborFinset bH).card = 2
        · -- Reflect G' fixing 0 and swapping 1 ↔ n - 1, reducing to hdeg_a2.
          let eFlip : Fin n ≃ Fin n := (finRev n).trans (finRot n 1)
          let G'' := G'.comap eFlip
          have hG'' : IsPolygonTriangulation G'' :=
            isPolygonTriangulation_comap_finRev (isPolygonTriangulation_comap_finRot 1 hG')
          have hiso_flip : G' ≃g G'' := (comapEquivIso G' eFlip).symm
          have heFlip0 : eFlip ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
            ext; dsimp [eFlip]; rw [finRot_val (by omega)]; dsimp [finRev]
            rw [show n - 1 + 1 = n by omega, Nat.mod_self]
          have heFlip1 : eFlip ⟨1, by omega⟩ = ⟨n - 1, by omega⟩ := by
            ext; dsimp [eFlip]; rw [finRot_val (by omega)]; dsimp [finRev]
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          have heFlipn : eFlip ⟨n - 1, by omega⟩ = ⟨1, by omega⟩ := by
            ext; dsimp [eFlip]; rw [finRot_val (by omega)]; dsimp [finRev]
            rw [show n - 1 - (n - 1) + 1 = 1 by omega, Nat.mod_eq_of_lt (by omega)]
          have h0deg'' : (G''.neighborFinset ⟨0, by omega⟩).card = 2 := by
            have himg : (G''.neighborFinset ⟨0, by omega⟩).image eFlip = G'.neighborFinset ⟨0, by omega⟩ := by
              ext y
              simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset]
              constructor
              · rintro ⟨x, hx, rfl⟩
                change G'.Adj (eFlip ⟨0, by omega⟩) (eFlip x) at hx
                rwa [heFlip0] at hx
              · intro hy
                refine ⟨eFlip.symm y, ?_, Equiv.apply_symm_apply _ _⟩
                change G'.Adj (eFlip ⟨0, by omega⟩) (eFlip (eFlip.symm y))
                rw [heFlip0, Equiv.apply_symm_apply]; exact hy
            rw [← Finset.card_image_of_injective _ eFlip.injective, himg, hnbr0,
              Finset.card_pair (by simp [Fin.ext_iff]; omega)]
          have hprops'' := triangulation_zero_ear_props (by omega) hG'' h0deg''
          have hdeg_a'' : ((G''.comap (fun i : Fin (n - 1) => ⟨i.1 + 1, by omega⟩)).neighborFinset
              ⟨0, by omega⟩).card = 2 := by
            have himg : ((G''.comap (fun i : Fin (n - 1) => ⟨i.1 + 1, by omega⟩)).neighborFinset
                ⟨0, by omega⟩).image (fun i : Fin (n - 1) =>
                  (⟨(eFlip ⟨i.1 + 1, by omega⟩).1 - 1, by
                    have hne0 : eFlip ⟨i.1 + 1, by omega⟩ ≠ ⟨0, by omega⟩ := by
                      intro h; have := eFlip.injective (h.trans heFlip0.symm)
                      have := congrArg Fin.val this; simp at this
                    have := (eFlip ⟨i.1 + 1, by omega⟩).2
                    simp [Fin.ext_iff] at hne0; omega⟩ : Fin (n - 1))) = H.neighborFinset bH := by
              ext y
              simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset]
              constructor
              · rintro ⟨x, hx, rfl⟩
                change G'.Adj (eFlip ⟨1, by omega⟩) (eFlip ⟨x.1 + 1, by omega⟩) at hx
                rw [heFlip1] at hx
                have hne0 : (eFlip ⟨x.1 + 1, by omega⟩).1 ≠ 0 := by
                  intro h0; have := eFlip.injective ((Fin.ext h0).trans heFlip0.symm)
                  have := congrArg Fin.val this; simp at this
                change G'.Adj ⟨n - 2 + 1, _⟩ ⟨(eFlip ⟨x.1 + 1, by omega⟩).1 - 1 + 1, _⟩
                have h1 : (⟨n - 2 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := by ext; dsimp only; omega
                have h2 : (⟨(eFlip ⟨x.1 + 1, by omega⟩).1 - 1 + 1, by
                  have := (eFlip ⟨x.1 + 1, by omega⟩).2; omega⟩ : Fin n) = eFlip ⟨x.1 + 1, by omega⟩ := by
                  ext; dsimp only; omega
                rw [h1, h2]; exact hx
              · intro hy
                change G'.Adj ⟨n - 2 + 1, _⟩ ⟨y.1 + 1, _⟩ at hy
                let z : Fin n := eFlip.symm ⟨y.1 + 1, by omega⟩
                have hz0 : z.1 ≠ 0 := by
                  intro h0
                  have hz_eq : z = ⟨0, by omega⟩ := Fin.ext h0
                  have h1 := congrArg eFlip hz_eq
                  simp only [z, Equiv.apply_symm_apply, heFlip0] at h1
                  have := congrArg Fin.val h1; simp at this
                let x : Fin (n - 1) := ⟨z.1 - 1, by have := z.2; omega⟩
                have hx_eq : (⟨x.1 + 1, by omega⟩ : Fin n) = z := by ext; dsimp [x]; omega
                refine ⟨x, ?_, ?_⟩
                · change G'.Adj (eFlip ⟨1, by omega⟩) (eFlip ⟨x.1 + 1, by omega⟩)
                  rw [heFlip1, hx_eq, Equiv.apply_symm_apply]
                  have h1 : (⟨n - 2 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := by ext; dsimp only; omega
                  rwa [← h1]
                · ext; dsimp only; rw [hx_eq, Equiv.apply_symm_apply]; change (y.1 + 1) - 1 = y.1; omega
            have hinj : Function.Injective (fun i : Fin (n - 1) =>
                (⟨(eFlip ⟨i.1 + 1, by omega⟩).1 - 1, by
                  have hne0 : eFlip ⟨i.1 + 1, by omega⟩ ≠ ⟨0, by omega⟩ := by
                    intro h; have := eFlip.injective (h.trans heFlip0.symm)
                    have := congrArg Fin.val this; simp at this
                  have := (eFlip ⟨i.1 + 1, by omega⟩).2
                  simp [Fin.ext_iff] at hne0; omega⟩ : Fin (n - 1))) := by
              intro i j hEq
              have hi0 : (eFlip ⟨i.1 + 1, by omega⟩).1 ≠ 0 := by
                intro h; have := eFlip.injective ((Fin.ext h).trans heFlip0.symm)
                have := congrArg Fin.val this; simp at this
              have hj0 : (eFlip ⟨j.1 + 1, by omega⟩).1 ≠ 0 := by
                intro h; have := eFlip.injective ((Fin.ext h).trans heFlip0.symm)
                have := congrArg Fin.val this; simp at this
              have hv := congrArg Fin.val hEq; dsimp at hv
              have he : eFlip ⟨i.1 + 1, by omega⟩ = eFlip ⟨j.1 + 1, by omega⟩ := Fin.ext (by omega)
              have := congrArg Fin.val (eFlip.injective he); dsimp at this; exact Fin.ext (by omega)
            rw [← Finset.card_image_of_injective _ hinj, himg, hdeg_b2]
          have hB := caseB_bound_and_eq hn6 hG'' hprops''.1 hprops''.2.2 hdeg_a''
            (fun m hm3 hmn => ih m hmn hm3)
          refine ⟨fun k => by rw [matchingCount_congr hiso_flip]; exact hB.1 k,
            fun k hk2 hkn hEq => ?_⟩
          rw [matchingCount_congr hiso_flip] at hEq
          obtain ⟨ψ⟩ := hB.2 k hk2 hkn hEq
          exact ⟨hiso_flip.trans ψ⟩
        · -- Case A: neither aH nor bH is an ear of H (both have degree ≥ 3).
          have hda3 : 3 ≤ (H.neighborFinset aH).card := by have := hdeg_ge2 aH; omega
          have hdb3 : 3 ≤ (H.neighborFinset bH).card := by have := hdeg_ge2 bH; omega
          have hIH_cut : ∀ s : ℕ, 3 ≤ s → s ≤ (n - 1) - 2 →
              ∀ T : SimpleGraph (Fin s), IsPolygonTriangulation T → ∀ r, matchingCount T r ≤ zigM s r :=
            fun s hs3 hsm T hT r => (ih s (by omega) hs3 T hT).1 r
          obtain ⟨i1, j1, hi1, hj1, hl1, hcutA⟩ :=
            triangulation_delete_non_ear_cut (m := n - 1) (by omega) (H := H) hH aH hda3 hIH_cut
          obtain ⟨i2, j2, hi2, hj2, hl2, hcutB⟩ :=
            triangulation_delete_non_ear_cut (m := n - 1) (by omega) (H := H) hH bH hdb3 hIH_cut
          have hl1' : i1 + j1 - 1 = n - 2 := by omega
          have hl2' : i2 + j2 - 1 = n - 2 := by omega
          -- Connect G' - {0, 1} and G' - {0, n - 1} to H - aH and H - bH.
          let v0 : Fin n := ⟨0, by omega⟩
          let v1 : Fin n := ⟨1, by omega⟩
          let vn : Fin n := ⟨n - 1, by omega⟩
          have hiso_H : (G'.induce {x : Fin n | x ≠ v0}) ≃g H := {
            toEquiv := {
              toFun := fun x => ⟨x.1.1 - 1, by have := x.1.2; have := x.2; simp [v0, Fin.ext_iff] at this; omega⟩
              invFun := fun i => ⟨⟨i.1 + 1, by have := i.2; omega⟩, by simp [v0, Fin.ext_iff]⟩
              left_inv := fun x => by ext; have := x.2; simp [v0, Fin.ext_iff] at this; change (x.1.1 - 1) + 1 = x.1.1; omega
              right_inv := fun i => by ext; change (i.1 + 1) - 1 = i.1; omega
            }
            map_rel_iff' := by
              intro x y
              have hx := x.2; have hy := y.2; simp [v0, Fin.ext_iff] at hx hy
              change G'.Adj ⟨x.1.1 - 1 + 1, _⟩ ⟨y.1.1 - 1 + 1, _⟩ ↔ G'.Adj x.1 y.1
              have hx' : (⟨x.1.1 - 1 + 1, by have := x.1.2; omega⟩ : Fin n) = x.1 := by ext; dsimp only; omega
              have hy' : (⟨y.1.1 - 1 + 1, by have := y.1.2; omega⟩ : Fin n) = y.1 := by ext; dsimp only; omega
              rw [hx', hy']
          }
          have hiso_Ha : (G'.induce {x : Fin n | x ≠ v0 ∧ x ≠ v1}) ≃g
              (H.induce {x : Fin (n - 1) | x ≠ aH}) := {
            toEquiv := {
              toFun := fun x => ⟨⟨x.1.1 - 1, by
                have h1 := x.2.1; have := x.1.2; simp [v0, Fin.ext_iff] at h1; omega⟩,
                by have h1 := x.2.1; have h2 := x.2.2; simp [v0, v1, aH, Fin.ext_iff] at h1 h2 ⊢; omega⟩
              invFun := fun i => ⟨⟨i.1.1 + 1, by have := i.1.2; omega⟩,
                ⟨by simp [v0, Fin.ext_iff], by have := i.2; simp [v1, aH, Fin.ext_iff] at this ⊢; omega⟩⟩
              left_inv := fun x => by ext; have h1 := x.2.1; simp [v0, Fin.ext_iff] at h1; change (x.1.1 - 1) + 1 = x.1.1; omega
              right_inv := fun i => by ext; change (i.1.1 + 1) - 1 = i.1.1; omega
            }
            map_rel_iff' := by
              intro x y
              have hx := x.2.1; have hy := y.2.1; simp [v0, Fin.ext_iff] at hx hy
              change G'.Adj ⟨x.1.1 - 1 + 1, _⟩ ⟨y.1.1 - 1 + 1, _⟩ ↔ G'.Adj x.1 y.1
              have hx' : (⟨x.1.1 - 1 + 1, by have := x.1.2; omega⟩ : Fin n) = x.1 := by ext; dsimp only; omega
              have hy' : (⟨y.1.1 - 1 + 1, by have := y.1.2; omega⟩ : Fin n) = y.1 := by ext; dsimp only; omega
              rw [hx', hy']
          }
          have hiso_Hb : (G'.induce {x : Fin n | x ≠ v0 ∧ x ≠ vn}) ≃g
              (H.induce {x : Fin (n - 1) | x ≠ bH}) := {
            toEquiv := {
              toFun := fun x => ⟨⟨x.1.1 - 1, by
                have h1 := x.2.1; have := x.1.2; simp [v0, Fin.ext_iff] at h1; omega⟩,
                by have h1 := x.2.1; have h2 := x.2.2; simp [v0, vn, bH, Fin.ext_iff] at h1 h2 ⊢; omega⟩
              invFun := fun i => ⟨⟨i.1.1 + 1, by have := i.1.2; omega⟩,
                ⟨by simp [v0, Fin.ext_iff], by have := i.2; simp [vn, bH, Fin.ext_iff] at this ⊢; omega⟩⟩
              left_inv := fun x => by ext; have h1 := x.2.1; simp [v0, Fin.ext_iff] at h1; change (x.1.1 - 1) + 1 = x.1.1; omega
              right_inv := fun i => by ext; change (i.1.1 + 1) - 1 = i.1.1; omega
            }
            map_rel_iff' := by
              intro x y
              have hx := x.2.1; have hy := y.2.1; simp [v0, Fin.ext_iff] at hx hy
              change G'.Adj ⟨x.1.1 - 1 + 1, _⟩ ⟨y.1.1 - 1 + 1, _⟩ ↔ G'.Adj x.1 y.1
              have hx' : (⟨x.1.1 - 1 + 1, by have := x.1.2; omega⟩ : Fin n) = x.1 := by ext; dsimp only; omega
              have hy' : (⟨y.1.1 - 1 + 1, by have := y.1.2; omega⟩ : Fin n) = y.1 := by ext; dsimp only; omega
              rw [hx', hy']
          }
          have hH_le : ∀ k, matchingCount H k ≤ zigM (n - 1) k :=
            (ih (n - 1) (by omega) (by omega) H hH).1
          have h1n : v1 ≠ vn := by simp [v1, vn, Fin.ext_iff]; omega
          constructor
          · intro k
            cases k with
            | zero => rw [matchingCount_zero, zigM_zero]
            | succ q =>
              rw [matchingCount_split_deg2 G' h1n hnbr0 q,
                matchingCount_congr hiso_H, matchingCount_congr hiso_Ha, matchingCount_congr hiso_Hb]
              have hA := hcutA q
              have hB := hcutB q
              have hC1 := two_convC_le (q := q) hi1 hj1
              have hC2 := two_convC_le (q := q) hi2 hj2
              have he1 : i1 + j1 - 2 = n - 3 := by omega
              have he2 : i1 + j1 - 3 = n - 4 := by omega
              have he3 : i2 + j2 - 2 = n - 3 := by omega
              have he4 : i2 + j2 - 3 = n - 4 := by omega
              rw [hl1', he1, he2] at hC1
              rw [hl2', he3, he4] at hC2
              have hrec := zigM_recurrence_split n q (by omega)
              have hHq := hH_le (q + 1)
              omega
          · intro k hk2 hkn hEq
            exfalso
            obtain ⟨q, rfl⟩ : ∃ q, k = q + 1 := ⟨k - 1, by omega⟩
            rw [matchingCount_split_deg2 G' h1n hnbr0 q,
              matchingCount_congr hiso_H, matchingCount_congr hiso_Ha, matchingCount_congr hiso_Hb] at hEq
            have hA := hcutA q
            have hB := hcutB q
            have hC1 := two_convC_lt (q := q) hi1 hj1 (by omega) (by omega)
            have hC2 := two_convC_lt (q := q) hi2 hj2 (by omega) (by omega)
            have he1 : i1 + j1 - 2 = n - 3 := by omega
            have he2 : i1 + j1 - 3 = n - 4 := by omega
            have he3 : i2 + j2 - 2 = n - 3 := by omega
            have he4 : i2 + j2 - 3 = n - 4 := by omega
            rw [hl1', he1, he2] at hC1
            rw [hl2', he3, he4] at hC2
            have hrec := zigM_recurrence_split n q (by omega)
            have hHq := hH_le (q + 1)
            omega

/-- **Claim 1 (Attainment):** For every `n ≥ 3`, there exists a triangulated convex `n`-gon
whose graph is isomorphic to `Z_n`. -/
theorem zigzag_is_triangulation (n : ℕ) (hn : 3 ≤ n) :
    ∃ G : SimpleGraph (Fin n), IsPolygonTriangulation G ∧ Nonempty (G ≃g zigzagGraph n) :=
  zigzag_is_triangulation_aux n hn

/-- **Claim 2 (Per-Size Upper Bound):** For every polygon triangulation `G` of a convex `n`-gon
and every `k : ℕ`, `m_k(G) ≤ m_k(Z_n)`. -/
theorem zigzag_matchingCount_bound {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : IsPolygonTriangulation G) (k : ℕ) :
    matchingCount G k ≤ matchingCount (zigzagGraph n) k := by
  rw [← zigM_eq_matchingCount]
  exact (zigzag_bound_and_eq_aux n hG.1 G hG).1 k

/-- **Claim 3 (Per-Size Uniqueness for `2 ≤ k` and `2k < n`):** For every `n ≥ 6`, every polygon
triangulation `G` of a convex `n`-gon, and every `k` with `2 ≤ k` and `2k < n`, equality
`m_k(G) = m_k(Z_n)` holds if and only if `G` is isomorphic to `Z_n`. -/
theorem zigzag_matchingCount_eq_iff {n : ℕ} (hn : 6 ≤ n) (G : SimpleGraph (Fin n))
    (hG : IsPolygonTriangulation G) (k : ℕ) (hk : 2 ≤ k) (hkn : 2 * k < n) :
    matchingCount G k = matchingCount (zigzagGraph n) k ↔ Nonempty (G ≃g zigzagGraph n) := by
  constructor
  · intro hEq
    rw [← zigM_eq_matchingCount] at hEq
    exact (zigzag_bound_and_eq_aux n hG.1 G hG).2 k hn hk hkn hEq
  · rintro ⟨φ⟩
    exact matchingCount_congr φ k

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
                 matchingCount (zigzagGraph s) k :=
  zigzag_matchingCount_recurrence_aux s k

/-- **Claim 5 (Internal Vertex Deletion `(6)`):** Deleting any internal vertex `d` (`0 < d < s + 3`)
from `Z_{s+4}` strictly lowers `m_q` below `m_q(Z_{s+3})` for every `1 ≤ q` with `2q ≤ s + 3`. -/
theorem zigzag_delete_internal_lt (s : ℕ) (d : Fin (s + 4)) (hd0 : 0 < d.1) (hd1 : d.1 < s + 3)
    (q : ℕ) (hq : 1 ≤ q) (hqs : 2 * q ≤ s + 3) :
    matchingCount ((zigzagGraph (s + 4)).induce {v : Fin (s + 4) | v ≠ d}) q <
      matchingCount (zigzagGraph (s + 3)) q :=
  zigzag_delete_internal_lt_aux s d hd0 hd1 q hq hqs

end ZigzagTriangulationMatchings
