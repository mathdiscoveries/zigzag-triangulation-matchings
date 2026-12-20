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
public import ZigzagTriangulationMatchings.Matching
public import ZigzagTriangulationMatchings.Zigzag

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Convex Polygon Triangulation Combinatorics (`ZigzagTriangulationMatchings`)

Establishes all structural lemmas for convex polygon triangulations `IsPolygonTriangulation G`:
1. Cyclic rotation (`finRot`) and reflection (`finRev`) invariance of `IsBoundaryEdge`,
   `IsNonCrossing`, and `IsPolygonTriangulation`, plus `StrictMono` preservation of `IsNonCrossing`.
2. Non-crossing completion (`nonCrossing_exists_triangulation`) and small-order matching bounds
   for `|V| ≤ 2` and any induced subgraph of a non-crossing graph.
3. Diagonal crossing characterization (`triangulation_adj_or_crosses`), subpolygon chord splitting
   (`triangulation_chord_split`), ear existence (`triangulation_exists_rot_ear`), and base-order
   isomorphisms `n = 3, 4, 5` (`triangulation_iso_zigzag_of_le_five`).
4. Case A diagonal cut-vertex decomposition of `H - u` when `deg_H(u) ≥ 3`
   (`triangulation_delete_non_ear_cut`).
5. Case B ear-gluing isomorphisms (`glue_ear_to_zigzag`, `glue_two_ears_to_zigzag`) for the
   equality characterization in Section 4.
-/

@[expose] public section

open scoped Classical

namespace ZigzagTriangulationMatchings

/-! ## 1. Cyclic Rotations, Reflections, and Monotone Embeddings -/

lemma isNonCrossing_comap_strictMono {m n : ℕ} {f : Fin m → Fin n} (hf : StrictMono f)
    {G : SimpleGraph (Fin n)} (hnc : IsNonCrossing G) :
    IsNonCrossing (G.comap f) := by
  intro a b c d hab hbc hcd ⟨hac, hbd⟩
  exact hnc (f a) (f b) (f c) (f d) (hf hab) (hf hbc) (hf hcd) ⟨hac, hbd⟩

/-- Cyclic shift on `Fin n`: maps `0 ↦ n - 1` and `k + 1 ↦ k`. -/
def finShift1 : (n : ℕ) → (Fin n ≃ Fin n)
  | 0 => Equiv.refl (Fin 0)
  | m + 1 => {
      toFun := fun i => if h : i.1 = 0 then ⟨m, by omega⟩ else ⟨i.1 - 1, by omega⟩
      invFun := fun i => if h : i.1 = m then ⟨0, by omega⟩ else ⟨i.1 + 1, by omega⟩
      left_inv := fun i => by
        ext
        by_cases h : i.1 = 0
        · simp only [h, ↓reduceDIte]
        · simp only [h, ↓reduceDIte]
          have hne : ¬ (i.1 - 1 = m) := by have := i.2; omega
          simp only [hne, ↓reduceDIte]
          omega
      right_inv := fun i => by
        ext
        by_cases h : i.1 = m
        · simp only [h, ↓reduceDIte]
        · simp only [h, ↓reduceDIte]
          have hne : ¬ (i.1 + 1 = 0) := by omega
          simp only [hne, ↓reduceDIte]
          omega
    }

lemma finShift1_val {m : ℕ} (i : Fin (m + 1)) :
    (finShift1 (m + 1) i).1 = if i.1 = 0 then m else i.1 - 1 := by
  by_cases h : i.1 = 0 <;> simp only [finShift1, Equiv.coe_fn_mk, h, ↓reduceDIte, ↓reduceIte]

lemma finShift1_symm_val {m : ℕ} (i : Fin (m + 1)) :
    ((finShift1 (m + 1)).symm i).1 = if i.1 = m then 0 else i.1 + 1 := by
  by_cases h : i.1 = m <;> simp [finShift1, h]

lemma isBoundaryEdge_finShift1 {n : ℕ} (u v : Fin n) :
    IsBoundaryEdge (finShift1 n u) (finShift1 n v) ↔ IsBoundaryEdge u v := by
  cases n with
  | zero => exact Fin.elim0 u
  | succ m =>
    unfold IsBoundaryEdge
    have hu := finShift1_val u
    have hv := finShift1_val v
    constructor
    · rintro ⟨hne, h⟩
      refine ⟨fun heq => hne (by rw [heq]), ?_⟩
      rw [hu, hv] at h
      have hu2 := u.2; have hv2 := v.2
      split_ifs at h <;> (rcases h with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
    · rintro ⟨hne, h⟩
      refine ⟨fun heq => hne ((finShift1 (m + 1)).injective heq), ?_⟩
      rw [hu, hv]
      have hu2 := u.2; have hv2 := v.2
      split_ifs <;> (rcases h with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)

lemma isNonCrossing_comap_finShift1 {n : ℕ} {G : SimpleGraph (Fin n)}
    (hnc : IsNonCrossing G) : IsNonCrossing (G.comap (finShift1 n)) := by
  cases n with
  | zero => intro a; exact Fin.elim0 a
  | succ m =>
    intro a b c d hab hbc hcd ⟨hac, hbd⟩
    change G.Adj (finShift1 (m + 1) a) (finShift1 (m + 1) c) at hac
    change G.Adj (finShift1 (m + 1) b) (finShift1 (m + 1) d) at hbd
    have hab' : a.1 < b.1 := hab
    have hbc' : b.1 < c.1 := hbc
    have hcd' : c.1 < d.1 := hcd
    have ha := finShift1_val a; have hb := finShift1_val b
    have hc := finShift1_val c; have hd := finShift1_val d
    by_cases ha0 : a.1 = 0
    · have h1 : finShift1 (m + 1) b < finShift1 (m + 1) c := by
        rw [Fin.lt_def, hb, hc]; split_ifs <;> omega
      have h2 : finShift1 (m + 1) c < finShift1 (m + 1) d := by
        rw [Fin.lt_def, hc, hd]; split_ifs <;> omega
      have h3 : finShift1 (m + 1) d < finShift1 (m + 1) a := by
        rw [Fin.lt_def, hd, ha]; have := d.2; split_ifs <;> omega
      exact hnc _ _ _ _ h1 h2 h3 ⟨hbd, (G.adj_comm _ _).mp hac⟩
    · have h1 : finShift1 (m + 1) a < finShift1 (m + 1) b := by
        rw [Fin.lt_def, ha, hb]; split_ifs <;> omega
      have h2 : finShift1 (m + 1) b < finShift1 (m + 1) c := by
        rw [Fin.lt_def, hb, hc]; split_ifs <;> omega
      have h3 : finShift1 (m + 1) c < finShift1 (m + 1) d := by
        rw [Fin.lt_def, hc, hd]; split_ifs <;> omega
      exact hnc _ _ _ _ h1 h2 h3 ⟨hac, hbd⟩

lemma isNonCrossing_comap_finShift1_symm {n : ℕ} {G : SimpleGraph (Fin n)}
    (hnc : IsNonCrossing G) : IsNonCrossing (G.comap (finShift1 n).symm) := by
  cases n with
  | zero => intro a; exact Fin.elim0 a
  | succ m =>
    intro a b c d hab hbc hcd ⟨hac, hbd⟩
    change G.Adj ((finShift1 (m + 1)).symm a) ((finShift1 (m + 1)).symm c) at hac
    change G.Adj ((finShift1 (m + 1)).symm b) ((finShift1 (m + 1)).symm d) at hbd
    have hab' : a.1 < b.1 := hab
    have hbc' : b.1 < c.1 := hbc
    have hcd' : c.1 < d.1 := hcd
    have ha := finShift1_symm_val a; have hb := finShift1_symm_val b
    have hc := finShift1_symm_val c; have hd := finShift1_symm_val d
    by_cases hdm : d.1 = m
    · have h1 : (finShift1 (m + 1)).symm d < (finShift1 (m + 1)).symm a := by
        rw [Fin.lt_def, hd, ha]; have := d.2; split_ifs <;> omega
      have h2 : (finShift1 (m + 1)).symm a < (finShift1 (m + 1)).symm b := by
        rw [Fin.lt_def, ha, hb]; split_ifs <;> omega
      have h3 : (finShift1 (m + 1)).symm b < (finShift1 (m + 1)).symm c := by
        rw [Fin.lt_def, hb, hc]; split_ifs <;> omega
      exact hnc _ _ _ _ h1 h2 h3 ⟨(G.adj_comm _ _).mp hbd, hac⟩
    · have h1 : (finShift1 (m + 1)).symm a < (finShift1 (m + 1)).symm b := by
        rw [Fin.lt_def, ha, hb]; split_ifs <;> omega
      have h2 : (finShift1 (m + 1)).symm b < (finShift1 (m + 1)).symm c := by
        rw [Fin.lt_def, hb, hc]; split_ifs <;> omega
      have h3 : (finShift1 (m + 1)).symm c < (finShift1 (m + 1)).symm d := by
        rw [Fin.lt_def, hc, hd]; split_ifs <;> omega
      exact hnc _ _ _ _ h1 h2 h3 ⟨hac, hbd⟩

lemma isPolygonTriangulation_comap_equiv {n : ℕ} (e : Fin n ≃ Fin n)
    (hb : ∀ u v, IsBoundaryEdge u v → IsBoundaryEdge (e u) (e v))
    (hnc1 : ∀ G : SimpleGraph (Fin n), IsNonCrossing G → IsNonCrossing (G.comap e))
    (hnc2 : ∀ G : SimpleGraph (Fin n), IsNonCrossing G → IsNonCrossing (G.comap e.symm))
    {G : SimpleGraph (Fin n)} (hG : IsPolygonTriangulation G) :
    IsPolygonTriangulation (G.comap e) := by
  rcases hG with ⟨hn, hbd, hnc, hmax⟩
  refine ⟨hn, fun u v huv => hbd _ _ (hb u v huv), hnc1 G hnc, ?_⟩
  intro H hle hHnc
  have hle' : G ≤ H.comap e.symm := by
    intro u v huv
    change H.Adj (e.symm u) (e.symm v)
    apply hle
    change G.Adj (e (e.symm u)) (e (e.symm v))
    simpa using huv
  have heq := hmax (H.comap e.symm) hle' (hnc2 H hHnc)
  ext u v
  change H.Adj u v ↔ G.Adj (e u) (e v)
  have := congrFun (congrFun (congrArg SimpleGraph.Adj heq) (e u)) (e v)
  simpa [SimpleGraph.comap] using this

lemma isPolygonTriangulation_comap_finShift1_symm {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : IsPolygonTriangulation G) : IsPolygonTriangulation (G.comap (finShift1 n).symm) := by
  refine isPolygonTriangulation_comap_equiv (finShift1 n).symm ?_
    (fun _ h => isNonCrossing_comap_finShift1_symm h)
    (fun _ h => isNonCrossing_comap_finShift1 h) hG
  intro u v huv
  rw [← isBoundaryEdge_finShift1]
  simpa using huv

/-- Cyclic rotation on `Fin n` shifting index `i` to `(i + r) % n`. -/
def finRot (n : ℕ) : ℕ → (Fin n ≃ Fin n)
  | 0 => Equiv.refl (Fin n)
  | r + 1 => (finRot n r).trans (finShift1 n).symm

lemma finRot_val {n : ℕ} (hn : 0 < n) (r : ℕ) (i : Fin n) :
    (finRot n r i).1 = (i.1 + r) % n := by
  cases n with
  | zero => omega
  | succ m =>
    induction r with
    | zero =>
      simp [finRot, Nat.mod_eq_of_lt i.2]
    | succ r ih =>
      change ((finShift1 (m + 1)).symm (finRot (m + 1) r i)).1 = (i.1 + (r + 1)) % (m + 1)
      have hlt : (finRot (m + 1) r i).1 < m + 1 := (finRot (m + 1) r i).2
      rw [finShift1_symm_val]
      split_ifs with h
      · have h1 : (i.1 + r) % (m + 1) = m := ih ▸ h
        have h2 : (i.1 + (r + 1)) % (m + 1) = ((i.1 + r) % (m + 1) + 1) % (m + 1) := by
          rw [show i.1 + (r + 1) = (i.1 + r) + 1 by omega, Nat.add_mod]
          simp [Nat.add_mod]
        rw [h2, h1, Nat.mod_self]
      · have h1 : (i.1 + r) % (m + 1) < m := by omega
        have h2 : (i.1 + (r + 1)) % (m + 1) = ((i.1 + r) % (m + 1) + 1) % (m + 1) := by
          rw [show i.1 + (r + 1) = (i.1 + r) + 1 by omega, Nat.add_mod]
          simp [Nat.add_mod]
        rw [h2, Nat.mod_eq_of_lt (by omega), ← ih]

lemma finRot_zero_apply {n : ℕ} (v : Fin n) :
    finRot n v.1 ⟨0, by have := v.2; omega⟩ = v := by
  ext
  have hpos : 0 < n := by have := v.2; omega
  rw [finRot_val hpos, zero_add, Nat.mod_eq_of_lt v.2]

lemma isPolygonTriangulation_comap_finRot {n : ℕ} (r : ℕ) {G : SimpleGraph (Fin n)}
    (hG : IsPolygonTriangulation G) : IsPolygonTriangulation (G.comap (finRot n r)) := by
  induction r generalizing G with
  | zero => exact hG
  | succ r ih =>
    have hcomp : G.comap (finRot n (r + 1)) = (G.comap (finShift1 n).symm).comap (finRot n r) := rfl
    rw [hcomp]
    exact ih (isPolygonTriangulation_comap_finShift1_symm hG)

/-- Reflection on `Fin n`: maps `i ↦ n - 1 - i`. -/
def finRev (n : ℕ) : Fin n ≃ Fin n where
  toFun i := ⟨n - 1 - i.1, by omega⟩
  invFun i := ⟨n - 1 - i.1, by omega⟩
  left_inv i := by ext; dsimp; omega
  right_inv i := by ext; dsimp; omega

lemma isBoundaryEdge_finRev {n : ℕ} (u v : Fin n) :
    IsBoundaryEdge u v → IsBoundaryEdge (finRev n u) (finRev n v) := by
  rintro ⟨hne, h⟩
  refine ⟨fun heq => hne ((finRev n).injective heq), ?_⟩
  dsimp [finRev]
  rcases h with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

lemma isNonCrossing_comap_finRev {n : ℕ} {G : SimpleGraph (Fin n)}
    (hnc : IsNonCrossing G) : IsNonCrossing (G.comap (finRev n)) := by
  intro a b c d hab hbc hcd ⟨hac, hbd⟩
  have h1 : finRev n d < finRev n c := by rw [Fin.lt_def]; dsimp [finRev]; omega
  have h2 : finRev n c < finRev n b := by rw [Fin.lt_def]; dsimp [finRev]; omega
  have h3 : finRev n b < finRev n a := by rw [Fin.lt_def]; dsimp [finRev]; omega
  exact hnc _ _ _ _ h1 h2 h3 ⟨(G.adj_comm _ _).mp hbd, (G.adj_comm _ _).mp hac⟩

lemma isPolygonTriangulation_comap_finRev {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : IsPolygonTriangulation G) : IsPolygonTriangulation (G.comap (finRev n)) := by
  refine isPolygonTriangulation_comap_equiv (finRev n)
    (fun u v huv => isBoundaryEdge_finRev u v huv)
    (fun _ h => isNonCrossing_comap_finRev h)
    (fun _ h => isNonCrossing_comap_finRev h) hG

/-- Canonical graph isomorphism `G.comap e ≃g G` for any bijection `e`. -/
def comapEquivIso {V W : Type*} (G : SimpleGraph W) (e : V ≃ W) : G.comap e ≃g G where
  toEquiv := e
  map_rel_iff' := Iff.rfl

/-! ## 2. Non-Crossing Completion and Small-Order / Induced-Subgraph Bounds -/

/-- The polygon boundary cycle graph on `Fin n`. -/
def boundaryGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj := IsBoundaryEdge
  symm := ⟨by
    intro u v ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rcases h with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩
  loopless := ⟨fun u ⟨hne, _⟩ => hne rfl⟩

lemma not_isBoundaryEdge_of_between {n : ℕ} {a b c d : Fin n}
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ¬ IsBoundaryEdge a c ∧ ¬ IsBoundaryEdge b d := by
  have h1 : a.1 < b.1 := hab
  have h2 : b.1 < c.1 := hbc
  have h3 : c.1 < d.1 := hcd
  have h4 : d.1 < n := d.2
  constructor
  · rintro ⟨_, h | h | ⟨h0, hn⟩ | ⟨h0, hn⟩⟩ <;> omega
  · rintro ⟨_, h | h | ⟨h0, hn⟩ | ⟨h0, hn⟩⟩ <;> omega

lemma isNonCrossing_sup_boundary {n : ℕ} {G : SimpleGraph (Fin n)} (hnc : IsNonCrossing G) :
    IsNonCrossing (G ⊔ boundaryGraph n) := by
  intro a b c d hab hbc hcd ⟨hac, hbd⟩
  have ⟨hnot1, hnot2⟩ := not_isBoundaryEdge_of_between hab hbc hcd
  rcases hac with hac | hac
  · rcases hbd with hbd | hbd
    · exact hnc a b c d hab hbc hcd ⟨hac, hbd⟩
    · exact hnot2 hbd
  · exact hnot1 hac

/-- Every non-crossing graph on `Fin n` (`n ≥ 3`) extends to a polygon triangulation on `Fin n`. -/
theorem nonCrossing_exists_triangulation {n : ℕ} (hn : 3 ≤ n)
    (G : SimpleGraph (Fin n)) (hnc : IsNonCrossing G) :
    ∃ T : SimpleGraph (Fin n), G ≤ T ∧ IsPolygonTriangulation T := by
  -- First add boundary edges, then induct on missing edge count to reach a maximal non-crossing graph.
  suffices h : ∀ (d : ℕ) (H : SimpleGraph (Fin n)),
      Fintype.card (Sym2 (Fin n)) - H.edgeFinset.card ≤ d →
      boundaryGraph n ≤ H → IsNonCrossing H →
      ∃ T : SimpleGraph (Fin n), H ≤ T ∧ IsPolygonTriangulation T by
    have hsup_nc := isNonCrossing_sup_boundary hnc
    obtain ⟨T, hle, hT⟩ := h (Fintype.card (Sym2 (Fin n))) (G ⊔ boundaryGraph n)
      (Nat.sub_le _ _) le_sup_right hsup_nc
    exact ⟨T, le_sup_left.trans hle, hT⟩
  intro d
  induction d with
  | zero =>
    intro H hd hbd hHnc
    refine ⟨H, le_refl H, hn, fun u v huv => hbd huv, hHnc, ?_⟩
    intro H' hle _
    by_contra hne
    have hlt : H.edgeFinset ⊂ H'.edgeFinset := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun e he => ?_, fun hEq => hne ?_⟩
      · rw [SimpleGraph.mem_edgeFinset] at he ⊢; exact SimpleGraph.edgeSet_mono hle he
      · ext u v
        have := Finset.ext_iff.mp hEq s(u, v)
        simpa [SimpleGraph.mem_edgeFinset] using this.symm
    have hcard_lt : H.edgeFinset.card < H'.edgeFinset.card := Finset.card_lt_card hlt
    have hle_univ : H'.edgeFinset.card ≤ Fintype.card (Sym2 (Fin n)) := Finset.card_le_univ _
    omega
  | succ d ih =>
    intro H hd hbd hHnc
    by_cases hmax : ∀ H' : SimpleGraph (Fin n), H ≤ H' → IsNonCrossing H' → H' = H
    · exact ⟨H, le_refl H, hn, fun u v huv => hbd huv, hHnc, hmax⟩
    · push Not at hmax
      obtain ⟨H', hle, hH'nc, hne⟩ := hmax
      have hlt : H.edgeFinset ⊂ H'.edgeFinset := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun e he => ?_, fun hEq => hne ?_⟩
        · rw [SimpleGraph.mem_edgeFinset] at he ⊢; exact SimpleGraph.edgeSet_mono hle he
        · ext u v
          have := Finset.ext_iff.mp hEq s(u, v)
          simpa [SimpleGraph.mem_edgeFinset] using this.symm
      have hcard_lt : H.edgeFinset.card < H'.edgeFinset.card := Finset.card_lt_card hlt
      obtain ⟨T, hH'T, hT⟩ := ih H' (by omega) (hbd.trans hle) hH'nc
      exact ⟨T, hle.trans hH'T, hT⟩

/-- Base matching count bound for any simple graph on at most 2 vertices. -/
lemma matchingCount_le_zigM_of_card_le_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hcard : Fintype.card V ≤ 2) (k : ℕ) :
    matchingCount G k ≤ zigM (Fintype.card V) k := by
  have h012 : Fintype.card V = 0 ∨ Fintype.card V = 1 ∨ Fintype.card V = 2 := by omega
  rcases h012 with hm | hm | hm
  · rw [hm]
    cases k with
    | zero => rw [matchingCount_zero]; simp [zigM]
    | succ k' => rw [matchingCount_le_card_zero G (k' + 1) (by omega)]; simp [zigM]
  · rw [hm]
    cases k with
    | zero => rw [matchingCount_zero]; simp [zigM]
    | succ k' => rw [matchingCount_le_card_zero G (k' + 1) (by omega)]; simp [zigM]
  · rw [hm]
    match k with
    | 0 => rw [matchingCount_zero]; simp [zigM]
    | 1 =>
      rw [matchingCount_one]
      simp only [zigM, le_refl, ↓reduceIte]
      -- A loopless graph on 2 vertices has at most 1 edge.
      have hsub : G.edgeFinset.card ≤ 1 := by
        obtain ⟨x, y, hxy, huniv⟩ := Finset.card_eq_two.mp (show (Finset.univ : Finset V).card = 2 from hm)
        have hss : G.edgeFinset ⊆ {s(x, y)} := by
          intro e he
          rw [SimpleGraph.mem_edgeFinset] at he
          induction e using Sym2.ind with
          | _ u v =>
            have huv : u ≠ v := G.ne_of_adj he
            have hu : u = x ∨ u = y := by
              have : u ∈ ({x, y} : Finset V) := huniv ▸ Finset.mem_univ u
              simpa using this
            have hv : v = x ∨ v = y := by
              have : v ∈ ({x, y} : Finset V) := huniv ▸ Finset.mem_univ v
              simpa using this
            rw [Finset.mem_singleton]
            rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
            · exact (huv rfl).elim
            · rfl
            · exact Sym2.eq_swap
            · exact (huv rfl).elim
        exact (Finset.card_le_card hss).trans (by simp)
      exact hsub
    | k' + 2 =>
      rw [matchingCount_le_card_zero G (k' + 2) (by omega)]
      simp [zigM]

/-- Given the triangulation matching bound for order `m`, any induced subgraph of size `m`
of a non-crossing graph on `Fin n` satisfies `matchingCount (G.induce s) k ≤ zigM m k`. -/
lemma matchingCount_induce_le_zigM {n m : ℕ} {G : SimpleGraph (Fin n)} (hnc : IsNonCrossing G)
    (s : Set (Fin n)) (hcard : Fintype.card s = m) (k : ℕ)
    (hbound : 3 ≤ m → ∀ T : SimpleGraph (Fin m), IsPolygonTriangulation T →
      matchingCount T k ≤ zigM m k) :
    matchingCount (G.induce s) k ≤ zigM m k := by
  by_cases hm : m ≤ 2
  · rw [← hcard]
    exact matchingCount_le_zigM_of_card_le_two (G.induce s) (by omega) k
  · have hm3 : 3 ≤ m := by omega
    let Sfin : Finset (Fin n) := Set.toFinset s
    have hScard : Sfin.card = m := by
      rw [← hcard]; simp [Sfin, Set.toFinset_card]
    let eFin : Fin m ≃o Sfin := Sfin.orderIsoOfFin hScard
    let f : Fin m → Fin n := fun i => (eFin i).1
    have hf_strict : StrictMono f := fun a b hab => eFin.strictMono hab
    let eSub : Fin m ≃ s := {
      toFun := fun i => ⟨(eFin i).1, Set.mem_toFinset.mp (eFin i).2⟩
      invFun := fun x => eFin.symm ⟨x.1, Set.mem_toFinset.mpr x.2⟩
      left_inv := fun i => by simp
      right_inv := fun x => by ext; simp
    }
    have hiso : (G.comap f) ≃g (G.induce s) := {
      toEquiv := eSub
      map_rel_iff' := Iff.rfl
    }
    rw [← matchingCount_congr hiso]
    have hnc_f : IsNonCrossing (G.comap f) := isNonCrossing_comap_strictMono hf_strict hnc
    obtain ⟨T, hle, hT⟩ := nonCrossing_exists_triangulation hm3 (G.comap f) hnc_f
    exact (matchingCount_mono hle k).trans (hbound hm3 T hT)

/-! ## 3. Diagonal Crossings, Subpolygon Splitting, Ear Existence, and Base Orders -/

/-- In a polygon triangulation, any non-edge `{u, v}` (`u < v`) is strictly crossed by some edge
`{x, y}` of `G`. -/
lemma triangulation_adj_or_crosses {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : IsPolygonTriangulation G) {u v : Fin n} (huv : u < v) (hnot : ¬ G.Adj u v) :
    ∃ x y : Fin n, x < y ∧ G.Adj x y ∧
      ((u < x ∧ x < v ∧ v < y) ∨ (x < u ∧ u < y ∧ y < v)) := by
  rcases hG with ⟨_, _, hnc, hmax⟩
  let H : SimpleGraph (Fin n) := G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
  have hle : G ≤ H := le_sup_left
  have hHuv : H.Adj u v := by
    right
    simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]
    exact ⟨trivial, ne_of_lt huv⟩
  have hne : H ≠ G := fun hEq => hnot (hEq ▸ hHuv)
  have hnotnc : ¬ IsNonCrossing H := fun hHnc => hne (hmax H hle hHnc)
  unfold IsNonCrossing at hnotnc
  push Not at hnotnc
  obtain ⟨a, b, c, d, hab, hbc, hcd, hac, hbd⟩ := hnotnc
  have hfrom : ∀ p q : Fin n, p < q → (SimpleGraph.fromEdgeSet {s(u, v)}).Adj p q →
      p = u ∧ q = v := by
    intro p q hpq hadj
    simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hadj
    rcases hadj.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact (lt_asymm hpq huv).elim
  rcases hac with hacG | hacF
  · rcases hbd with hbdG | hbdF
    · exact (hnc a b c d hab hbc hcd ⟨hacG, hbdG⟩).elim
    · obtain ⟨rfl, rfl⟩ := hfrom b d (hbc.trans hcd) hbdF
      exact ⟨a, c, hab.trans hbc, hacG, Or.inr ⟨hab, hbc, hcd⟩⟩
  · obtain ⟨rfl, rfl⟩ := hfrom a c (hab.trans hbc) hacF
    rcases hbd with hbdG | hbdF
    · exact ⟨b, d, hbc.trans hcd, hbdG, Or.inl ⟨hab, hbc, hcd⟩⟩
    · obtain ⟨hbu, _⟩ := hfrom b d (hbc.trans hcd) hbdF
      exact (ne_of_lt hab hbu.symm).elim

/-- Any chord `{u, v}` (`u < v`, `v - u ≥ 2`) of a triangulation `G` isolates the interval `[u, v]`
and induces a polygon triangulation on `Fin (v - u + 1)`. -/
lemma triangulation_chord_split {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : IsPolygonTriangulation G) {u v : Fin n} (huv : u.1 + 2 ≤ v.1) (hadj : G.Adj u v) :
    let m := v.1 - u.1 + 1
    let f : Fin m → Fin n := fun i => ⟨u.1 + i.1, by omega⟩
    IsPolygonTriangulation (G.comap f) ∧
    (∀ x y : Fin n, u < x → x < v → G.Adj x y → u ≤ y ∧ y ≤ v) := by
  intro m f
  have hnc := hG.2.2.1
  have hf_strict : StrictMono f := by
    intro a b hab; rw [Fin.lt_def] at hab ⊢; dsimp [f]; omega
  have hseg : ∀ x y : Fin n, u < x → x < v → G.Adj x y → u ≤ y ∧ y ≤ v := by
    intro x y hux hxv hxy
    constructor
    · by_contra hlt; push Not at hlt
      exact hnc y u x v hlt hux hxv ⟨(G.adj_comm _ _).mp hxy, hadj⟩
    · by_contra hlt; push Not at hlt
      exact hnc u x v y hux hxv hlt ⟨hadj, hxy⟩
  refine ⟨⟨by omega, ?_, isNonCrossing_comap_strictMono hf_strict hnc, ?_⟩, hseg⟩
  · intro a b hab
    change G.Adj (f a) (f b)
    rcases hab with ⟨hne, h1 | h2 | ⟨h0, hm1⟩ | ⟨h0, hm1⟩⟩
    · apply hG.2.1
      refine ⟨fun h => hne (hf_strict.injective h), Or.inl ?_⟩
      dsimp [f]; omega
    · apply hG.2.1
      refine ⟨fun h => hne (hf_strict.injective h), Or.inr (Or.inl ?_)⟩
      dsimp [f]; omega
    · have hfa : f a = u := by ext; dsimp [f]; omega
      have hfb : f b = v := by ext; dsimp [f, m]; omega
      rw [hfa, hfb]; exact hadj
    · have hfa : f a = v := by ext; dsimp [f, m]; omega
      have hfb : f b = u := by ext; dsimp [f]; omega
      rw [hfa, hfb]; exact (G.adj_comm _ _).mp hadj
  · intro H hle hHnc
    apply le_antisymm _ hle
    intro p q hpq
    by_contra hnot
    -- Adding edge {f p, f q} to G remains non-crossing in G, contradicting maximality of G.
    have hpq_ne : p ≠ q := H.ne_of_adj hpq
    let G' : SimpleGraph (Fin n) := G ⊔ SimpleGraph.fromEdgeSet {s(f p, f q)}
    have hG'nc : IsNonCrossing G' := by
      intro a b c d hab hbc hcd hpair
      rcases hpair with ⟨hac, hbd⟩
      have hcross : ∀ x y : Fin n, G.Adj x y →
          ¬ ((f p < x ∧ x < f q ∧ f q < y) ∨ (x < f p ∧ f p < y ∧ y < f q) ∨
             (f q < x ∧ x < f p ∧ f p < y) ∨ (x < f q ∧ f q < y ∧ y < f p)) := by
        intro x y hxy hc
        -- WLOG assume r < s where {r, s} = {p, q}.
        have hmain : ∀ r s : Fin m, r < s → H.Adj r s →
            ¬ ((f r < x ∧ x < f s ∧ f s < y) ∨ (x < f r ∧ f r < y ∧ y < f s)) := by
          intro r s hrs hHrs hc'
          rcases hc' with ⟨hrx, hxs, hsy⟩ | ⟨hxr, hry, hys⟩
          · have hux : u < x := by
              have : u ≤ f r := by rw [Fin.le_def]; dsimp [f]; omega
              exact lt_of_le_of_lt this hrx
            have hxv : x < v := by
              have : f s ≤ v := by rw [Fin.le_def]; dsimp [f, m]; omega
              exact lt_of_lt_of_le hxs this
            obtain ⟨huy, hyv⟩ := hseg x y hux hxv hxy
            let x' : Fin m := ⟨x.1 - u.1, by rw [Fin.le_def] at hyv; dsimp [m]; omega⟩
            let y' : Fin m := ⟨y.1 - u.1, by rw [Fin.le_def] at hyv; dsimp [m]; omega⟩
            have hfx : f x' = x := by ext; dsimp [f, x']; rw [Fin.lt_def] at hux; omega
            have hfy : f y' = y := by ext; dsimp [f, y']; rw [Fin.le_def] at huy; omega
            have hHxy : H.Adj x' y' := hle (by change G.Adj (f x') (f y'); rwa [hfx, hfy])
            exact hHnc r x' s y'
              (hf_strict.lt_iff_lt.mp (hfx.symm ▸ hrx))
              (hf_strict.lt_iff_lt.mp (hfx.symm ▸ hxs))
              (hf_strict.lt_iff_lt.mp (hfy.symm ▸ hsy)) ⟨hHrs, hHxy⟩
          · have huy : u < y := by
              have : u ≤ f r := by rw [Fin.le_def]; dsimp [f]; omega
              exact lt_of_le_of_lt this hry
            have hyv : y < v := by
              have : f s ≤ v := by rw [Fin.le_def]; dsimp [f, m]; omega
              exact lt_of_lt_of_le hys this
            obtain ⟨hux, hxv⟩ := hseg y x huy hyv ((G.adj_comm _ _).mp hxy)
            let x' : Fin m := ⟨x.1 - u.1, by rw [Fin.le_def] at hxv; dsimp [m]; omega⟩
            let y' : Fin m := ⟨y.1 - u.1, by rw [Fin.le_def] at hxv; dsimp [m]; omega⟩
            have hfx : f x' = x := by ext; dsimp [f, x']; rw [Fin.le_def] at hux; omega
            have hfy : f y' = y := by ext; dsimp [f, y']; rw [Fin.lt_def] at huy; omega
            have hHxy : H.Adj x' y' := hle (by change G.Adj (f x') (f y'); rwa [hfx, hfy])
            exact hHnc x' r y' s
              (hf_strict.lt_iff_lt.mp (hfx.symm ▸ hxr))
              (hf_strict.lt_iff_lt.mp (hfy.symm ▸ hry))
              (hf_strict.lt_iff_lt.mp (hfy.symm ▸ hys)) ⟨hHxy, hHrs⟩
        rcases lt_or_gt_of_ne hpq_ne with hlt | hgt
        · rcases hc with h | h | ⟨h1, h2, _⟩ | ⟨_, h2, h3⟩
          · exact hmain p q hlt hpq (Or.inl h)
          · exact hmain p q hlt hpq (Or.inr h)
          · exact (lt_asymm (hf_strict hlt) (h1.trans h2)).elim
          · exact (lt_asymm (hf_strict hlt) (h2.trans h3)).elim
        · rcases hc with ⟨h1, h2, _⟩ | ⟨_, h2, h3⟩ | h | h
          · exact (lt_asymm (hf_strict hgt) (h1.trans h2)).elim
          · exact (lt_asymm (hf_strict hgt) (h2.trans h3)).elim
          · exact hmain q p hgt ((H.adj_comm _ _).mp hpq) (Or.inl h)
          · exact hmain q p hgt ((H.adj_comm _ _).mp hpq) (Or.inr h)
      rcases hac with hacG | hacF
      · rcases hbd with hbdG | hbdF
        · exact hnc a b c d hab hbc hcd ⟨hacG, hbdG⟩
        · simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hbdF
          rcases hbdF.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hcross a c hacG (Or.inr (Or.inl ⟨hab, hbc, hcd⟩))
          · exact hcross a c hacG (Or.inr (Or.inr (Or.inr ⟨hab, hbc, hcd⟩)))
      · simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hacF
        rcases hbd with hbdG | hbdF
        · rcases hacF.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hcross b d hbdG (Or.inl ⟨hab, hbc, hcd⟩)
          · exact hcross b d hbdG (Or.inr (Or.inr (Or.inl ⟨hab, hbc, hcd⟩)))
        · simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hbdF
          rcases hacF.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hbdF.1 with ⟨h3, h4⟩ | ⟨h3, h4⟩
          · exact (ne_of_lt hab (h1.trans h3.symm)).elim
          · exact (ne_of_lt hbc (h3.trans h2.symm)).elim
          · exact (ne_of_lt (hab.trans (hbc.trans hcd)) (h1.trans h4.symm)).elim
          · exact (ne_of_lt hcd (h2.trans h4.symm)).elim
    have hEq := hG.2.2.2 G' le_sup_left hG'nc
    have hadj_G' : G'.Adj (f p) (f q) := by
      right
      simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]
      exact ⟨trivial, fun h => hpq_ne (hf_strict.injective h)⟩
    rw [hEq] at hadj_G'
    exact hnot hadj_G'

/-- Every polygon triangulation on `n ≥ 4` vertices has an interior ear `v` (`0 < v < n - 1`)
of degree `2`. -/
lemma triangulation_exists_interior_ear :
    ∀ n : ℕ, 4 ≤ n → ∀ G : SimpleGraph (Fin n), IsPolygonTriangulation G →
      ∃ v : Fin n, 0 < v.1 ∧ v.1 + 1 < n ∧ (G.neighborFinset v).card = 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn G hG
    -- Find an internal diagonal {u, v} with u < v, u + 2 ≤ v, and v - u + 1 < n.
    have hex_diag : ∃ u v : Fin n, u.1 + 2 ≤ v.1 ∧ v.1 - u.1 + 1 < n ∧ G.Adj u v := by
      let v0 : Fin n := ⟨0, by omega⟩
      let v2 : Fin n := ⟨2, by omega⟩
      by_cases h02 : G.Adj v0 v2
      · exact ⟨v0, v2, by dsimp [v0, v2]; omega, by dsimp [v0, v2]; omega, h02⟩
      · obtain ⟨x, y, hxy, hadj, hcross⟩ :=
          triangulation_adj_or_crosses hG (by rw [Fin.lt_def]; dsimp [v0, v2]; omega) h02
        rcases hcross with ⟨h0x, hx2, h2y⟩ | ⟨hx0, _, _⟩
        · have hx1 : x.1 = 1 := by
            rw [Fin.lt_def] at h0x hx2; dsimp [v0, v2] at h0x hx2; omega
          have hy3 : 3 ≤ y.1 := by rw [Fin.lt_def] at h2y; dsimp [v2] at h2y; omega
          exact ⟨x, y, by omega, by have := y.2; omega, hadj⟩
        · rw [Fin.lt_def] at hx0; dsimp [v0] at hx0; omega
    obtain ⟨u, v, huv, hlt_n, hadj⟩ := hex_diag
    obtain ⟨hGS, hseg⟩ := triangulation_chord_split hG huv hadj
    set m := v.1 - u.1 + 1
    let f : Fin m → Fin n := fun i => ⟨u.1 + i.1, by omega⟩
    by_cases hm3 : m = 3
    · -- Unique interior vertex w = u + 1 has neighbors exactly {u, v}.
      let w : Fin n := ⟨u.1 + 1, by omega⟩
      refine ⟨w, by dsimp [w]; omega, by dsimp [w]; have := v.2; omega, ?_⟩
      have hnbr : G.neighborFinset w = {u, v} := by
        ext y
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hwy
          obtain ⟨huy, hyv⟩ := hseg w y (by rw [Fin.lt_def]; dsimp [w]; omega)
            (by rw [Fin.lt_def]; dsimp [w]; omega) hwy
          have hne : y ≠ w := (G.ne_of_adj hwy).symm
          rw [Fin.le_def] at huy hyv
          have hne' : y.1 ≠ u.1 + 1 := fun h => hne (Fin.ext h)
          by_cases h1 : y.1 = u.1
          · left; exact Fin.ext h1
          · right; exact Fin.ext (by omega)
        · rintro (hy | hy)
          · rw [hy]; exact hG.2.1 w u ⟨by intro h; have := congrArg Fin.val h; dsimp [w] at this; omega, Or.inr (Or.inl (by dsimp [w]))⟩
          · rw [hy]; exact hG.2.1 w v ⟨by intro h; have := congrArg Fin.val h; dsimp [w] at this; omega, Or.inl (by dsimp [w]; omega)⟩
      rw [hnbr, Finset.card_pair (by simp [Fin.ext_iff]; omega)]
    · have hm4 : 4 ≤ m := by omega
      obtain ⟨w, hw0, hwm, hwdeg⟩ := ih m (by omega) hm4 (G.comap f) hGS
      refine ⟨f w, by dsimp [f]; omega, by dsimp [f]; have := v.2; omega, ?_⟩
      -- Neighbors of f w in G biject with neighbors of w in G.comap f via f.
      have hf_inj : Function.Injective f := fun a b h => by
        ext; have := congrArg Fin.val h; dsimp [f] at this; omega
      have himg : ((G.comap f).neighborFinset w).image f = G.neighborFinset (f w) := by
        ext y
        simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset, SimpleGraph.comap_adj]
        constructor
        · rintro ⟨z, hwz, rfl⟩; exact hwz
        · intro hwy
          obtain ⟨huy, hyv⟩ := hseg (f w) y
            (by rw [Fin.lt_def]; dsimp [f]; omega)
            (by rw [Fin.lt_def]; dsimp [f]; omega) hwy
          let z : Fin m := ⟨y.1 - u.1, by rw [Fin.le_def] at hyv; omega⟩
          have hfz : f z = y := by ext; dsimp [f, z]; rw [Fin.le_def] at huy; omega
          exact ⟨z, hfz.symm ▸ hwy, hfz⟩
      rw [← himg, Finset.card_image_of_injective _ hf_inj]
      exact hwdeg

/-- For a polygon triangulation `G` on `Fin n` (`n ≥ 4`), if vertex `0` has degree `2`, then its
neighbors are `{1, n - 1}`, `{1, n - 1}` is an edge of `G`, and `G.comap Fin.succ` is a polygon
triangulation on `Fin (n - 1)`. -/
lemma triangulation_zero_ear_props {n : ℕ} (hn : 4 ≤ n) {G : SimpleGraph (Fin n)}
    (hG : IsPolygonTriangulation G) (hdeg : (G.neighborFinset ⟨0, by omega⟩).card = 2) :
    let v0 : Fin n := ⟨0, by omega⟩
    let v1 : Fin n := ⟨1, by omega⟩
    let vn : Fin n := ⟨n - 1, by omega⟩
    G.neighborFinset v0 = {v1, vn} ∧
    G.Adj v1 vn ∧
    IsPolygonTriangulation (G.comap (fun i : Fin (n - 1) => ⟨i.1 + 1, by omega⟩)) := by
  intro v0 v1 vn
  have h1 : v1 ∈ G.neighborFinset v0 := by
    rw [SimpleGraph.mem_neighborFinset]
    exact hG.2.1 v0 v1 ⟨by simp [v0, v1, Fin.ext_iff], Or.inl rfl⟩
  have hn1 : vn ∈ G.neighborFinset v0 := by
    rw [SimpleGraph.mem_neighborFinset]
    exact hG.2.1 v0 vn ⟨by simp [v0, vn, Fin.ext_iff]; omega, Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp [vn]; omega⟩))⟩
  have hsub : ({v1, vn} : Finset (Fin n)) ⊆ G.neighborFinset v0 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hdeg0 : (G.neighborFinset v0).card = 2 := hdeg
  have hcard2 : ({v1, vn} : Finset (Fin n)).card = 2 :=
    Finset.card_pair (by simp [v1, vn, Fin.ext_iff]; omega)
  have hnbr : G.neighborFinset v0 = {v1, vn} :=
    (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hadj1n : G.Adj v1 vn := by
    by_contra hnot
    obtain ⟨x, y, hxy, hadj, hcross⟩ :=
      triangulation_adj_or_crosses hG (by rw [Fin.lt_def]; dsimp [v1, vn]; omega) hnot
    rcases hcross with ⟨_, _, hny⟩ | ⟨hx1, h1y, hyn⟩
    · rw [Fin.lt_def] at hny; dsimp [vn] at hny; have := y.2; omega
    · have hx0 : x = v0 := by ext; rw [Fin.lt_def] at hx1; dsimp [v0, v1] at hx1 ⊢; omega
      subst hx0
      have hy_mem : y ∈ G.neighborFinset v0 := (SimpleGraph.mem_neighborFinset G v0 y).mpr hadj
      rw [hnbr, Finset.mem_insert, Finset.mem_singleton] at hy_mem
      rw [Fin.lt_def] at h1y hyn
      rcases hy_mem with rfl | rfl <;> (dsimp [v1, vn] at h1y hyn; omega)
  obtain ⟨hGS, _⟩ := triangulation_chord_split hG (u := v1) (v := vn) (by dsimp [v1, vn]; omega) hadj1n
  have heq_m : vn.1 - v1.1 + 1 = n - 1 := by dsimp [v1, vn]; omega
  refine ⟨hnbr, hadj1n, ?_⟩
  -- Transport hGS along heq_m : vn.1 - v1.1 + 1 = n - 1.
  let e : Fin (n - 1) ≃ Fin (vn.1 - v1.1 + 1) := finCongr heq_m.symm
  have hcomp : G.comap (fun i : Fin (n - 1) => ⟨i.1 + 1, by omega⟩) =
      (G.comap (fun j : Fin (vn.1 - v1.1 + 1) => ⟨v1.1 + j.1, by omega⟩)).comap e := by
    ext a b
    change G.Adj ⟨a.1 + 1, _⟩ ⟨b.1 + 1, _⟩ ↔ G.Adj ⟨v1.1 + (e a).1, _⟩ ⟨v1.1 + (e b).1, _⟩
    have ha : (⟨a.1 + 1, by omega⟩ : Fin n) = ⟨v1.1 + (e a).1, by have := (e a).2; dsimp [v1, vn] at this ⊢; omega⟩ := by
      ext; dsimp [v1, e]; omega
    have hb : (⟨b.1 + 1, by omega⟩ : Fin n) = ⟨v1.1 + (e b).1, by have := (e b).2; dsimp [v1, vn] at this ⊢; omega⟩ := by
      ext; dsimp [v1, e]; omega
    rw [ha, hb]
  rw [hcomp]
  rcases hGS with ⟨hm3, hbd, hnc, hmax⟩
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro a b hab
    apply hbd
    rcases hab with ⟨hne, h1 | h2 | ⟨h0, hn1'⟩ | ⟨h0, hn1'⟩⟩
    · exact ⟨fun h => hne (e.injective h), Or.inl (by simpa [e] using h1)⟩
    · exact ⟨fun h => hne (e.injective h), Or.inr (Or.inl (by simpa [e] using h2))⟩
    · exact ⟨fun h => hne (e.injective h), Or.inr (Or.inr (Or.inl ⟨by simpa [e] using h0, by dsimp [e]; omega⟩))⟩
    · exact ⟨fun h => hne (e.injective h), Or.inr (Or.inr (Or.inr ⟨by simpa [e] using h0, by dsimp [e]; omega⟩))⟩
  · exact isNonCrossing_comap_strictMono (fun a b hab => by rw [Fin.lt_def] at hab ⊢; exact hab) hnc
  · intro H hle hHnc
    have heq := hmax (H.comap e.symm)
      (fun a b hab => by
        change H.Adj (e.symm a) (e.symm b)
        apply hle
        have h1 : e (e.symm a) = a := Equiv.apply_symm_apply e a
        have h2 : e (e.symm b) = b := Equiv.apply_symm_apply e b
        change (G.comap (fun j : Fin (vn.1 - v1.1 + 1) => ⟨v1.1 + j.1, by omega⟩)).Adj (e (e.symm a)) (e (e.symm b))
        rwa [h1, h2])
      (isNonCrossing_comap_strictMono (fun a b hab => by rw [Fin.lt_def] at hab ⊢; exact hab) hHnc)
    ext a b
    have := congrFun (congrFun (congrArg SimpleGraph.Adj heq) (e a)) (e b)
    simpa [SimpleGraph.comap] using this

/-- Rotated ear extraction: every polygon triangulation `G` on `Fin n` (`n ≥ 4`) is isomorphic
to a polygon triangulation `G'` on `Fin n` whose vertex `0` is an ear with neighbors `{1, n - 1}`,
edge `{1, n - 1}`, and sub-triangulation `G'.comap (i ↦ i + 1)` on `Fin (n - 1)`. -/
theorem triangulation_exists_rot_ear {n : ℕ} (hn : 4 ≤ n) {G : SimpleGraph (Fin n)}
    (hG : IsPolygonTriangulation G) :
    ∃ G' : SimpleGraph (Fin n),
      IsPolygonTriangulation G' ∧
      Nonempty (G ≃g G') ∧
      G'.neighborFinset ⟨0, by omega⟩ = {⟨1, by omega⟩, ⟨n - 1, by omega⟩} ∧
      G'.Adj ⟨1, by omega⟩ ⟨n - 1, by omega⟩ ∧
      IsPolygonTriangulation (G'.comap (fun i : Fin (n - 1) => ⟨i.1 + 1, by omega⟩)) := by
  obtain ⟨v, _, _, hvdeg⟩ := triangulation_exists_interior_ear n hn G hG
  let G' := G.comap (finRot n v.1)
  have hG' : IsPolygonTriangulation G' := isPolygonTriangulation_comap_finRot v.1 hG
  have hiso : G' ≃g G := comapEquivIso G (finRot n v.1)
  have h0deg : (G'.neighborFinset ⟨0, by omega⟩).card = 2 := by
    have hbij : (G'.neighborFinset ⟨0, by omega⟩).image (finRot n v.1) = G.neighborFinset v := by
      ext y
      simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨x, hx, rfl⟩
        change G.Adj (finRot n v.1 ⟨0, by omega⟩) (finRot n v.1 x) at hx
        rwa [finRot_zero_apply v] at hx
      · intro hvy
        refine ⟨(finRot n v.1).symm y, ?_, Equiv.apply_symm_apply _ _⟩
        change G.Adj (finRot n v.1 ⟨0, by omega⟩) (finRot n v.1 ((finRot n v.1).symm y))
        rw [finRot_zero_apply v, Equiv.apply_symm_apply]
        exact hvy
    rw [← Finset.card_image_of_injective _ (finRot n v.1).injective, hbij, hvdeg]
  obtain ⟨hnbr, hadj, hsub⟩ := triangulation_zero_ear_props hn hG' h0deg
  exact ⟨G', hG', ⟨hiso.symm⟩, hnbr, hadj, hsub⟩

/-- Base orders `n = 3, 4, 5`: every polygon triangulation on `n ∈ {3, 4, 5}` vertices is
isomorphic to `zigzagGraph n`. -/
theorem triangulation_iso_zigzag_of_le_five {n : ℕ} (hn3 : 3 ≤ n) (hn5 : n ≤ 5)
    {G : SimpleGraph (Fin n)} (hG : IsPolygonTriangulation G) :
    Nonempty (G ≃g zigzagGraph n) := by
  have hcases : n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases hcases with rfl | rfl | rfl
  · -- n = 3: every triangulation on Fin 3 equals zigzagGraph 3 (K_3).
    have hEq : G = zigzagGraph 3 := by
      ext u v
      constructor
      · intro h
        have hne := G.ne_of_adj h
        dsimp [zigzagGraph]
        fin_cases u <;> fin_cases v <;> simp_all
      · intro h
        apply hG.2.1
        dsimp [zigzagGraph] at h
        dsimp [IsBoundaryEdge]
        fin_cases u <;> fin_cases v <;> simp_all
    rw [hEq]; exact ⟨SimpleGraph.Iso.refl⟩
  · -- n = 4: rotate an ear to 0 so {1, 3} is the unique diagonal.
    obtain ⟨G', hG', ⟨φ⟩, hnbr, hadj13, _⟩ := triangulation_exists_rot_ear (by omega) hG
    have hnot02 : ¬ G'.Adj 0 2 := by
      intro h02
      have hmem : (2 : Fin 4) ∈ G'.neighborFinset ⟨0, by omega⟩ := (SimpleGraph.mem_neighborFinset _ _ _).mpr h02
      rw [hnbr] at hmem
      simp [Fin.ext_iff] at hmem
    -- Map 0 ↦ 0, 1 ↦ 1, 3 ↦ 2, 2 ↦ 3 onto zigzagGraph 4.
    let e : Fin 4 ≃ Fin 4 := {
      toFun := fun i => match i with | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2
      invFun := fun i => match i with | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun i => by fin_cases i <;> rfl
    }
    have hIso : G' ≃g zigzagGraph 4 := {
      toEquiv := e
      map_rel_iff' := by
        intro a b
        have hbd := hG'.2.1
        have hlo : ∀ x, ¬ G'.Adj x x := fun x h => G'.ne_of_adj h rfl
        have hsym : ∀ {x y}, G'.Adj x y → G'.Adj y x := fun h => (G'.adj_comm _ _).mp h
        fin_cases a <;> fin_cases b <;> dsimp [e, zigzagGraph]
        · exact ⟨by omega, fun h => (hlo 0 h).elim⟩
        · exact ⟨fun _ => hbd 0 1 ⟨by decide, Or.inl rfl⟩, fun _ => Or.inl rfl⟩
        · exact ⟨by omega, fun h => (hnot02 h).elim⟩
        · exact ⟨fun _ => hbd 0 3 ⟨by decide, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩,
            fun _ => Or.inr (Or.inr (Or.inl rfl))⟩
        · exact ⟨fun _ => hbd 1 0 ⟨by decide, Or.inr (Or.inl rfl)⟩, fun _ => Or.inr (Or.inl rfl)⟩
        · exact ⟨by omega, fun h => (hlo 1 h).elim⟩
        · exact ⟨fun _ => hbd 1 2 ⟨by decide, Or.inl rfl⟩, fun _ => Or.inr (Or.inr (Or.inl rfl))⟩
        · exact ⟨fun _ => hadj13, fun _ => Or.inl rfl⟩
        · exact ⟨by omega, fun h => (hnot02 (hsym h)).elim⟩
        · exact ⟨fun _ => hbd 2 1 ⟨by decide, Or.inr (Or.inl rfl)⟩, fun _ => Or.inr (Or.inr (Or.inr rfl))⟩
        · exact ⟨by omega, fun h => (hlo 2 h).elim⟩
        · exact ⟨fun _ => hbd 2 3 ⟨by decide, Or.inl rfl⟩, fun _ => Or.inr (Or.inl rfl)⟩
        · exact ⟨fun _ => hbd 3 0 ⟨by decide, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩,
            fun _ => Or.inr (Or.inr (Or.inr rfl))⟩
        · exact ⟨fun _ => hsym hadj13, fun _ => Or.inr (Or.inl rfl)⟩
        · exact ⟨fun _ => hbd 3 2 ⟨by decide, Or.inr (Or.inl rfl)⟩, fun _ => Or.inl rfl⟩
        · exact ⟨by omega, fun h => (hlo 3 h).elim⟩
    }
    exact ⟨φ.trans hIso⟩
  · -- n = 5: rotate an ear to 0 so {1, 4} is a diagonal; the remaining 4-gon {1, 2, 3, 4} has
    -- unique diagonal either {1, 3} or {2, 4}.
    obtain ⟨G', hG', ⟨φ⟩, hnbr, hadj14, _⟩ := triangulation_exists_rot_ear (by omega) hG
    have hnot0 : ∀ x : Fin 5, x ≠ 1 → x ≠ 4 → ¬ G'.Adj 0 x := by
      intro x hx1 hx4 hadj
      have hmem : x ∈ G'.neighborFinset ⟨0, by omega⟩ := (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj
      rw [hnbr, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · exact hx1 rfl
      · exact hx4 rfl
    have hdiag : G'.Adj 1 3 ∨ G'.Adj 2 4 := by
      by_contra hneither
      push Not at hneither
      obtain ⟨h13, h24⟩ := hneither
      obtain ⟨x, y, hxy, hadj, hcross⟩ :=
        triangulation_adj_or_crosses hG' (u := (1 : Fin 5)) (v := 3) (by decide) h13
      fin_cases x <;> fin_cases y
      all_goals
        try (exfalso; revert hxy; decide)
      all_goals
        try (exfalso; revert hcross; decide)
      · exact hnot0 2 (by decide) (by decide) hadj
      · exact h24 hadj
    have hnot_both : ¬ (G'.Adj 1 3 ∧ G'.Adj 2 4) :=
      hG'.2.2.1 1 2 3 4 (by decide) (by decide) (by decide)
    rcases hdiag with h13 | h24
    · have hnot24 : ¬ G'.Adj 2 4 := fun h => hnot_both ⟨h13, h⟩
      -- Map 0 ↦ 0, 4 ↦ 1, 1 ↦ 2, 3 ↦ 3, 2 ↦ 4 onto zigzagGraph 5.
      let e : Fin 5 ≃ Fin 5 := {
        toFun := fun i => match i with | 0 => 0 | 1 => 2 | 2 => 4 | 3 => 3 | 4 => 1
        invFun := fun i => match i with | 0 => 0 | 1 => 4 | 2 => 1 | 3 => 3 | 4 => 2
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun i => by fin_cases i <;> rfl
      }
      have hIso : G' ≃g zigzagGraph 5 := {
        toEquiv := e
        map_rel_iff' := by
          intro a b
          have hbd := hG'.2.1
          have hlo : ∀ x, ¬ G'.Adj x x := fun x h => G'.ne_of_adj h rfl
          have hsym : ∀ {x y}, G'.Adj x y → G'.Adj y x := fun h => (G'.adj_comm _ _).mp h
          have hnot02 := hnot0 2 (by decide) (by decide)
          have hnot03 := hnot0 3 (by decide) (by decide)
          fin_cases a <;> fin_cases b <;> dsimp [e, zigzagGraph]
          all_goals first
            | exact ⟨by omega, fun h => (hlo _ h).elim⟩
            | exact ⟨fun _ => hbd _ _ ⟨by decide, by decide⟩, fun _ => by omega⟩
            | exact ⟨fun _ => h13, fun _ => by omega⟩
            | exact ⟨fun _ => hsym h13, fun _ => by omega⟩
            | exact ⟨fun _ => hadj14, fun _ => by omega⟩
            | exact ⟨fun _ => hsym hadj14, fun _ => by omega⟩
            | exact ⟨by omega, fun h => (hnot02 h).elim⟩
            | exact ⟨by omega, fun h => (hnot02 (hsym h)).elim⟩
            | exact ⟨by omega, fun h => (hnot03 h).elim⟩
            | exact ⟨by omega, fun h => (hnot03 (hsym h)).elim⟩
            | exact ⟨by omega, fun h => (hnot24 h).elim⟩
            | exact ⟨by omega, fun h => (hnot24 (hsym h)).elim⟩
      }
      exact ⟨φ.trans hIso⟩
    · have hnot13 : ¬ G'.Adj 1 3 := fun h => hnot_both ⟨h, h24⟩
      -- Map 0 ↦ 0, 1 ↦ 1, 4 ↦ 2, 2 ↦ 3, 3 ↦ 4 onto zigzagGraph 5.
      let e : Fin 5 ≃ Fin 5 := {
        toFun := fun i => match i with | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 4 | 4 => 2
        invFun := fun i => match i with | 0 => 0 | 1 => 1 | 2 => 4 | 3 => 2 | 4 => 3
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun i => by fin_cases i <;> rfl
      }
      have hIso : G' ≃g zigzagGraph 5 := {
        toEquiv := e
        map_rel_iff' := by
          intro a b
          have hbd := hG'.2.1
          have hlo : ∀ x, ¬ G'.Adj x x := fun x h => G'.ne_of_adj h rfl
          have hsym : ∀ {x y}, G'.Adj x y → G'.Adj y x := fun h => (G'.adj_comm _ _).mp h
          have hnot02 := hnot0 2 (by decide) (by decide)
          have hnot03 := hnot0 3 (by decide) (by decide)
          fin_cases a <;> fin_cases b <;> dsimp [e, zigzagGraph]
          all_goals first
            | exact ⟨by omega, fun h => (hlo _ h).elim⟩
            | exact ⟨fun _ => hbd _ _ ⟨by decide, by decide⟩, fun _ => by omega⟩
            | exact ⟨fun _ => h24, fun _ => by omega⟩
            | exact ⟨fun _ => hsym h24, fun _ => by omega⟩
            | exact ⟨fun _ => hadj14, fun _ => by omega⟩
            | exact ⟨fun _ => hsym hadj14, fun _ => by omega⟩
            | exact ⟨by omega, fun h => (hnot02 h).elim⟩
            | exact ⟨by omega, fun h => (hnot02 (hsym h)).elim⟩
            | exact ⟨by omega, fun h => (hnot03 h).elim⟩
            | exact ⟨by omega, fun h => (hnot03 (hsym h)).elim⟩
            | exact ⟨by omega, fun h => (hnot13 h).elim⟩
            | exact ⟨by omega, fun h => (hnot13 (hsym h)).elim⟩
      }
      exact ⟨φ.trans hIso⟩

/-! ## 4. Case A: Cut-Vertex Split of `H - u` When `deg_H(u) ≥ 3` -/

private lemma cut_vertex_term_bound {A Aw B Bw Mi Mi1 Mj Mj1 : ℕ}
    (hA : A ≤ Mi) (hAw : Aw ≤ Mi1) (hB : B ≤ Mj) (hBw : Bw ≤ Mj1)
    (hBwB : Bw ≤ B) (hMi : Mi1 ≤ Mi) :
    A * Bw + Aw * (B - Bw) + Mi1 * Mj1 ≤ Mi * Mj1 + Mi1 * Mj := by
  have h1 : A * Bw + Aw * (B - Bw) ≤ Mi * Bw + Mi1 * (B - Bw) :=
    Nat.add_le_add (Nat.mul_le_mul_right _ hA) (Nat.mul_le_mul_right _ hAw)
  zify [hBwB] at h1 ⊢
  have h2 : (Mi1 : ℤ) * (B : ℤ) ≤ (Mi1 : ℤ) * (Mj : ℤ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hB) (Nat.cast_nonneg _)
  have h3 : ((Mi : ℤ) - (Mi1 : ℤ)) * (Bw : ℤ) ≤ ((Mi : ℤ) - (Mi1 : ℤ)) * (Mj1 : ℤ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hBw) (sub_nonneg.mpr (by exact_mod_cast hMi))
  linarith

/-- When vertex `u` of a polygon triangulation `H` on `Fin m` (`m ≥ 5`) has degree at least `3`,
`H - u` decomposes into two induced subgraphs meeting at a single cut vertex `w` with sizes
`i, j ≥ 2` and `i + j - 1 = m - 1`, giving `matchingCount (H - u) q ≤ C(i, j)[q]` under IH. -/
theorem triangulation_delete_non_ear_cut {m : ℕ} (hm : 5 ≤ m) {H : SimpleGraph (Fin m)}
    (hH : IsPolygonTriangulation H) (u : Fin m) (hdeg : 3 ≤ (H.neighborFinset u).card)
    (hIH : ∀ s : ℕ, 3 ≤ s → s ≤ m - 2 →
      ∀ T : SimpleGraph (Fin s), IsPolygonTriangulation T → ∀ r, matchingCount T r ≤ zigM s r) :
    ∃ i j : ℕ, 2 ≤ i ∧ 2 ≤ j ∧ i + j - 1 = m - 1 ∧
      ∀ q : ℕ,
        matchingCount (H.induce {x : Fin m | x ≠ u}) q + convM (i - 1) (j - 1) q ≤
          convM i (j - 1) q + convM (i - 1) j q := by
  -- Rotate H so u becomes 0.
  let H' := H.comap (finRot m u.1)
  have hH' : IsPolygonTriangulation H' := isPolygonTriangulation_comap_finRot u.1 hH
  let v0 : Fin m := ⟨0, by omega⟩
  have hiso_del : (H'.induce {x : Fin m | x ≠ v0}) ≃g (H.induce {x : Fin m | x ≠ u}) := {
    toEquiv := {
      toFun := fun x => ⟨finRot m u.1 x.1, fun heq => x.2 ((finRot m u.1).injective (heq.trans (finRot_zero_apply u).symm))⟩
      invFun := fun y => ⟨(finRot m u.1).symm y.1, fun heq => y.2 (by
        have := congrArg (finRot m u.1) heq
        rw [Equiv.apply_symm_apply, finRot_zero_apply u] at this
        exact this)⟩
      left_inv := fun x => by ext; simp
      right_inv := fun y => by ext; simp
    }
    map_rel_iff' := Iff.rfl
  }
  have h0deg : 3 ≤ (H'.neighborFinset v0).card := by
    have hbij : (H'.neighborFinset v0).image (finRot m u.1) = H.neighborFinset u := by
      ext y
      simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨x, hx, rfl⟩
        change H.Adj (finRot m u.1 v0) (finRot m u.1 x) at hx
        rwa [finRot_zero_apply u] at hx
      · intro huy
        refine ⟨(finRot m u.1).symm y, ?_, Equiv.apply_symm_apply _ _⟩
        change H.Adj (finRot m u.1 v0) (finRot m u.1 ((finRot m u.1).symm y))
        rw [finRot_zero_apply u, Equiv.apply_symm_apply]
        exact huy
    rw [← Finset.card_image_of_injective _ (finRot m u.1).injective, hbij]
    exact hdeg
  -- Find a diagonal neighbor w of v0 with 2 ≤ w.1 and w.1 + 2 ≤ m.
  have hex_w : ∃ w : Fin m, 2 ≤ w.1 ∧ w.1 + 2 ≤ m ∧ H'.Adj v0 w := by
    let v1 : Fin m := ⟨1, by omega⟩
    let vm : Fin m := ⟨m - 1, by omega⟩
    have hnot_sub : ¬ (H'.neighborFinset v0 ⊆ {v1, vm}) := by
      intro hsub
      have hle := Finset.card_le_card hsub
      have h2 : ({v1, vm} : Finset (Fin m)).card ≤ 2 := Finset.card_le_two
      omega
    obtain ⟨w, hw_mem, hw_not⟩ := Finset.not_subset.mp hnot_sub
    rw [SimpleGraph.mem_neighborFinset] at hw_mem
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff, v1, vm] at hw_not
    have hw0 : w.1 ≠ 0 := fun h0 => H'.ne_of_adj hw_mem (by
      have : w = v0 := Fin.ext h0
      exact this.symm)
    exact ⟨w, by omega, by have := w.2; omega, hw_mem⟩
  obtain ⟨w, hw2, hwm, h0w⟩ := hex_w
  let i : ℕ := w.1
  let j : ℕ := m - w.1
  refine ⟨i, j, by omega, by omega, by omega, ?_⟩
  intro q
  rw [← matchingCount_congr hiso_del]
  -- Define cut sets S, T on {x : Fin m | x ≠ v0} meeting at w_sub.
  let V := {x : Fin m | x ≠ v0}
  let w_sub : V := ⟨w, fun h => by have := congrArg Fin.val h; dsimp [v0] at this; omega⟩
  let S : Set V := {x | x.1.1 ≤ w.1}
  let T : Set V := {x | w.1 ≤ x.1.1}
  have hwS : w_sub ∈ S := le_refl w.1
  have hwT : w_sub ∈ T := le_refl w.1
  have hinter : ∀ x : V, x ∈ S → x ∈ T → x = w_sub := by
    intro x hxS hxT
    ext
    exact le_antisymm hxS hxT
  have hedge : ∀ x y : V, (H'.induce {x : Fin m | x ≠ v0}).Adj x y →
      (x ∈ S ∧ y ∈ S) ∨ (x ∈ T ∧ y ∈ T) := by
    intro x y hxy
    have hxy' : H'.Adj x.1 y.1 := hxy
    have hx0 : 0 < x.1.1 := by
      by_contra h
      exact x.2 (Fin.ext (by dsimp [v0]; omega))
    have hy0 : 0 < y.1.1 := by
      by_contra h
      exact y.2 (Fin.ext (by dsimp [v0]; omega))
    by_cases hxs : x.1.1 ≤ w.1
    · by_cases hys : y.1.1 ≤ w.1
      · exact Or.inl ⟨hxs, hys⟩
      · by_cases hxw : x.1.1 = w.1
        · exact Or.inr ⟨le_of_eq hxw.symm, by change w.1 ≤ y.1.1; omega⟩
        · exfalso
          exact hH'.2.2.1 v0 x.1 w y.1
            (by rw [Fin.lt_def]; dsimp [v0]; exact hx0)
            (by rw [Fin.lt_def]; omega)
            (by rw [Fin.lt_def]; omega) ⟨h0w, hxy'⟩
    · by_cases hys : w.1 ≤ y.1.1
      · exact Or.inr ⟨by change w.1 ≤ x.1.1; omega, hys⟩
      · exfalso
        exact hH'.2.2.1 v0 y.1 w x.1
          (by rw [Fin.lt_def]; dsimp [v0]; exact hy0)
          (by rw [Fin.lt_def]; omega)
          (by rw [Fin.lt_def]; omega) ⟨h0w, (H'.adj_comm _ _).mp hxy'⟩
  -- Apply cut-vertex identity (3) to H'.induce V.
  rw [matchingCount_cut_vertex (H'.induce {x : Fin m | x ≠ v0}) S T w_sub hwS hwT hinter hedge q]
  -- Bound the four induced subgraphs by zigM of orders i, j, i - 1, j - 1.
  let G_del := H'.induce {x : Fin m | x ≠ v0}
  have hbound_sub : ∀ (U : Set V) {_ : Fintype U} (s : ℕ), s ≤ m - 2 →
      (∀ (t : Set (Fin m)), t ≃ Fin s →
        Nonempty ((G_del.induce U) ≃g (H'.induce t)) →
        ∀ r, matchingCount (G_del.induce U) r ≤ zigM s r) := by
    intro U _ s hs t e ⟨φ⟩ r
    rw [matchingCount_congr φ]
    have ht : Fintype.card t = s := (Fintype.card_congr e).trans (Fintype.card_fin s)
    exact matchingCount_induce_le_zigM hH'.2.2.1 t ht r (fun hs3 T hT => hIH s hs3 hs T hT r)
  -- Helper: G_del.induce U ≃g H'.induce (Subtype.val '' U).
  have hiso_img : ∀ U : Set V,
      Nonempty ((G_del.induce U) ≃g (H'.induce {z : Fin m | ∃ h : z ≠ v0, (⟨z, h⟩ : V) ∈ U})) := by
    intro U
    refine ⟨{
      toEquiv := {
        toFun := fun x => ⟨x.1.1, ⟨x.1.2, x.2⟩⟩
        invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
        left_inv := fun x => by ext; rfl
        right_inv := fun y => by ext; rfl
      }
      map_rel_iff' := Iff.rfl
    }⟩
  have hS_bound : ∀ {_ : Fintype S} (r : ℕ), matchingCount (G_del.induce S) r ≤ zigM i r := by
    intro _
    let tS : Set (Fin m) := {z : Fin m | ∃ h : z ≠ v0, (⟨z, h⟩ : V) ∈ S}
    let e : tS ≃ Fin i := {
      toFun := fun x => ⟨x.1.1 - 1, by
        obtain ⟨hx0, hxw⟩ := x.2
        have hx0' : x.1.1 ≠ 0 := fun h => hx0 (Fin.ext (by dsimp [v0]; exact h))
        dsimp [S] at hxw; omega⟩
      invFun := fun k => ⟨⟨k.1 + 1, by have := k.2; omega⟩,
        ⟨fun h => by have := congrArg Fin.val h; dsimp [v0] at this; omega,
         by dsimp [S]; have := k.2; omega⟩⟩
      left_inv := fun x => by
        ext; obtain ⟨hx0, _⟩ := x.2
        have hx0' : x.1.1 ≠ 0 := fun h => hx0 (Fin.ext (by dsimp [v0]; exact h))
        change (x.1.1 - 1) + 1 = x.1.1; omega
      right_inv := fun k => by ext; change (k.1 + 1) - 1 = k.1; omega
    }
    exact hbound_sub S i (by omega) tS e (hiso_img S)
  have hSw_bound : ∀ {_ : Fintype (S \ {w_sub} : Set V)} (r : ℕ),
      matchingCount (G_del.induce (S \ {w_sub})) r ≤ zigM (i - 1) r := by
    intro _
    let tSw : Set (Fin m) := {z : Fin m | ∃ h : z ≠ v0, (⟨z, h⟩ : V) ∈ S \ {w_sub}}
    let e : tSw ≃ Fin (i - 1) := {
      toFun := fun x => ⟨x.1.1 - 1, by
        obtain ⟨hx0, hxw, hxne⟩ := x.2
        have hx0' : x.1.1 ≠ 0 := fun h => hx0 (Fin.ext (by dsimp [v0]; exact h))
        have hxne' : x.1.1 ≠ w.1 := fun h => hxne (Subtype.ext (Fin.ext h))
        dsimp [S] at hxw; omega⟩
      invFun := fun k => ⟨⟨k.1 + 1, by have := k.2; omega⟩,
        ⟨fun h => by have := congrArg Fin.val h; dsimp [v0] at this; omega,
         ⟨by dsimp [S]; have := k.2; omega,
          fun h => by have := congrArg (fun z : V => z.1.1) h; dsimp [w_sub] at this; have := k.2; omega⟩⟩⟩
      left_inv := fun x => by
        ext; obtain ⟨hx0, _⟩ := x.2
        have hx0' : x.1.1 ≠ 0 := fun h => hx0 (Fin.ext (by dsimp [v0]; exact h))
        change (x.1.1 - 1) + 1 = x.1.1; omega
      right_inv := fun k => by ext; change (k.1 + 1) - 1 = k.1; omega
    }
    exact hbound_sub (S \ {w_sub}) (i - 1) (by omega) tSw e (hiso_img (S \ {w_sub}))
  have hT_bound : ∀ {_ : Fintype T} (r : ℕ), matchingCount (G_del.induce T) r ≤ zigM j r := by
    intro _
    let tT : Set (Fin m) := {z : Fin m | ∃ h : z ≠ v0, (⟨z, h⟩ : V) ∈ T}
    let e : tT ≃ Fin j := {
      toFun := fun x => ⟨x.1.1 - w.1, by
        obtain ⟨_, hxw⟩ := x.2
        dsimp [T] at hxw; have := x.1.2; omega⟩
      invFun := fun k => ⟨⟨k.1 + w.1, by have := k.2; omega⟩,
        ⟨fun h => by have := congrArg Fin.val h; dsimp [v0] at this; omega,
         by dsimp [T]; omega⟩⟩
      left_inv := fun x => by
        ext; obtain ⟨_, hxw⟩ := x.2; dsimp [T] at hxw; change (x.1.1 - w.1) + w.1 = x.1.1; omega
      right_inv := fun k => by ext; change (k.1 + w.1) - w.1 = k.1; omega
    }
    exact hbound_sub T j (by omega) tT e (hiso_img T)
  have hTw_bound : ∀ {_ : Fintype (T \ {w_sub} : Set V)} (r : ℕ),
      matchingCount (G_del.induce (T \ {w_sub})) r ≤ zigM (j - 1) r := by
    intro _
    let tTw : Set (Fin m) := {z : Fin m | ∃ h : z ≠ v0, (⟨z, h⟩ : V) ∈ T \ {w_sub}}
    let e : tTw ≃ Fin (j - 1) := {
      toFun := fun x => ⟨x.1.1 - (w.1 + 1), by
        obtain ⟨_, hxw, hxne⟩ := x.2
        have hxne' : x.1.1 ≠ w.1 := fun h => hxne (Subtype.ext (Fin.ext h))
        dsimp [T] at hxw; have := x.1.2; omega⟩
      invFun := fun k => ⟨⟨k.1 + (w.1 + 1), by have := k.2; omega⟩,
        ⟨fun h => by have := congrArg Fin.val h; dsimp [v0] at this; omega,
         ⟨by dsimp [T]; omega,
          fun h => by have := congrArg (fun z : V => z.1.1) h; dsimp [w_sub] at this; omega⟩⟩⟩
      left_inv := fun x => by
        ext; obtain ⟨_, hxw, hxne⟩ := x.2
        have hxne' : x.1.1 ≠ w.1 := fun h => hxne (Subtype.ext (Fin.ext h))
        dsimp [T] at hxw; change (x.1.1 - (w.1 + 1)) + (w.1 + 1) = x.1.1; omega
      right_inv := fun k => by ext; change (k.1 + (w.1 + 1)) - (w.1 + 1) = k.1; omega
    }
    exact hbound_sub (T \ {w_sub}) (j - 1) (by omega) tTw e (hiso_img (T \ {w_sub}))
  -- Prove eq. (3) term-by-term over a ∈ range (q + 1).
  unfold convM
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hsum_le : ∀ (s : Finset ℕ) (f g : ℕ → ℕ),
      (∀ x ∈ s, f x ≤ g x) → ∑ x ∈ s, f x ≤ ∑ x ∈ s, g x := by
    intro s f g hfg
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact Nat.add_le_add (hfg a (Finset.mem_insert_self a s))
        (ih (fun x hx => hfg x (Finset.mem_insert_of_mem hx)))
  apply hsum_le
  intro a _
  set b := q - a
  have hSw_le_S : zigM (i - 1) a ≤ zigM i a := by
    have : i = (i - 1) + 1 := by omega
    rw [this]; exact zigM_mono (i - 1) a
  apply cut_vertex_term_bound
  · exact hS_bound a
  · exact hSw_bound a
  · exact hT_bound b
  · exact hTw_bound b
  · have hmono : ∀ {i1 : Fintype (T \ {w_sub} : Set V)} {d1 : DecidableEq (T \ {w_sub} : Set V)}
        {i2 : Fintype T} {d2 : DecidableEq T},
        @matchingCount _ i1 d1 (G_del.induce (T \ {w_sub})) b ≤
          @matchingCount _ i2 d2 (G_del.induce T) b := by
      intro i1 d1 i2 d2
      have h0 := matchingCount_induce_mono G_del (s := T \ {w_sub}) (t := T) Set.sdiff_subset b
      have hsub1 : ∀ (j1 : Fintype _) (e1 : DecidableEq _),
          @matchingCount _ i1 d1 (G_del.induce (T \ {w_sub})) b =
            @matchingCount _ j1 e1 (G_del.induce (T \ {w_sub})) b := fun j1 e1 => by
        rw [Subsingleton.elim i1 j1, Subsingleton.elim d1 e1]
      have hsub2 : ∀ (j2 : Fintype _) (e2 : DecidableEq _),
          @matchingCount _ j2 e2 (G_del.induce T) b =
            @matchingCount _ i2 d2 (G_del.induce T) b := fun j2 e2 => by
        rw [Subsingleton.elim j2 i2, Subsingleton.elim e2 d2]
      exact (hsub1 _ _).trans_le (h0.trans_eq (hsub2 _ _))
    exact hmono
  · exact hSw_le_S

/-! ## 5. Case B: Ear-Gluing Isomorphisms Back to `Z_n` -/

private lemma zigzagGraph_adj_iff {n : ℕ} (i j : Fin n) :
    (zigzagGraph n).Adj i j ↔
      i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 ∨ i.1 + 2 = j.1 ∨ j.1 + 2 = i.1 := Iff.rfl

/-- Gluing one ear `v` onto `Z_{n-1}` via its end edge `{0, 1}` yields `Z_n`. -/
lemma glue_ear_to_zigzag {n : ℕ} (hn : 4 ≤ n) {G : SimpleGraph (Fin n)}
    {v a b : Fin n} (hab : a ≠ b) (hva : v ≠ a) (hvb : v ≠ b)
    (hnbr : G.neighborFinset v = {a, b})
    (φ : (G.induce {x : Fin n | x ≠ v}) ≃g zigzagGraph (n - 1))
    (hφa : φ ⟨a, hva.symm⟩ = ⟨0, by omega⟩)
    (hφb : φ ⟨b, hvb.symm⟩ = ⟨1, by omega⟩) :
    Nonempty (G ≃g zigzagGraph n) := by
  let toF : Fin n → Fin n := fun x =>
    if h : x = v then ⟨0, by omega⟩
    else ⟨(φ ⟨x, h⟩).1 + 1, by have := (φ ⟨x, h⟩).2; omega⟩
  let invF : Fin n → Fin n := fun y =>
    if h : y.1 = 0 then v
    else (φ.symm ⟨y.1 - 1, by have := y.2; omega⟩).1
  refine ⟨{
    toFun := toF
    invFun := invF
    left_inv := fun x => by
      dsimp only [toF, invF]
      by_cases hx : x = v
      · simp only [hx, ↓reduceDIte]
      · simp only [hx, ↓reduceDIte]
        have hne0 : ¬ ((φ ⟨x, hx⟩).1 + 1 = 0) := by omega
        simp only [hne0, ↓reduceDIte]
        have hsub : (⟨(φ ⟨x, hx⟩).1 + 1 - 1, by have := (φ ⟨x, hx⟩).2; omega⟩ : Fin (n - 1)) =
            φ ⟨x, hx⟩ := Fin.ext (by change ((φ ⟨x, hx⟩).1 + 1) - 1 = (φ ⟨x, hx⟩).1; omega)
        rw [hsub, φ.symm_apply_apply]
    right_inv := fun y => by
      dsimp only [toF, invF]
      by_cases hy0 : y.1 = 0
      · simp only [hy0, ↓reduceDIte]
        exact Fin.ext hy0.symm
      · simp only [hy0, ↓reduceDIte]
        have hne : (φ.symm ⟨y.1 - 1, by have := y.2; omega⟩).1 ≠ v :=
          (φ.symm ⟨y.1 - 1, by have := y.2; omega⟩).2
        simp only [hne, ↓reduceDIte]
        apply Fin.ext
        have hval : (φ ⟨(φ.symm ⟨y.1 - 1, by have := y.2; omega⟩).1, hne⟩).1 = y.1 - 1 :=
          congrArg Fin.val (φ.apply_symm_apply ⟨y.1 - 1, by have := y.2; omega⟩)
        change (φ ⟨(φ.symm ⟨y.1 - 1, by have := y.2; omega⟩).1, hne⟩).1 + 1 = y.1
        omega
    map_rel_iff' := by
      intro x y
      change (zigzagGraph n).Adj (toF x) (toF y) ↔ G.Adj x y
      dsimp only [toF]
      by_cases hx : x = v
      · subst hx
        by_cases hy : y = x
        · subst hy
          simp only [↓reduceDIte, SimpleGraph.irrefl]
        · simp only [↓reduceDIte, hy]
          rw [zigzagGraph_adj_iff]
          dsimp only
          have hmem : G.Adj x y ↔ y ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset G x y).symm
          rw [hmem, hnbr, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro h
            have h01 : (φ ⟨y, hy⟩).1 = 0 ∨ (φ ⟨y, hy⟩).1 = 1 := by
              rcases h with h | h | h | h <;> omega
            rcases h01 with h0 | h1
            · left
              have hEq : φ ⟨y, hy⟩ = φ ⟨a, hva.symm⟩ := by rw [hφa]; exact Fin.ext h0
              exact congrArg Subtype.val (φ.injective hEq)
            · right
              have hEq : φ ⟨y, hy⟩ = φ ⟨b, hvb.symm⟩ := by rw [hφb]; exact Fin.ext h1
              exact congrArg Subtype.val (φ.injective hEq)
          · rintro (rfl | rfl)
            · rw [hφa]; left; rfl
            · rw [hφb]; right; right; left; rfl
      · by_cases hy : y = v
        · subst hy
          simp only [hx, ↓reduceDIte]
          rw [zigzagGraph_adj_iff]
          dsimp only
          have hmem : G.Adj x y ↔ x ∈ G.neighborFinset y := by
            rw [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
          rw [hmem, hnbr, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro h
            have h01 : (φ ⟨x, hx⟩).1 = 0 ∨ (φ ⟨x, hx⟩).1 = 1 := by
              rcases h with h | h | h | h <;> omega
            rcases h01 with h0 | h1
            · left
              have hEq : φ ⟨x, hx⟩ = φ ⟨a, hva.symm⟩ := by rw [hφa]; exact Fin.ext h0
              exact congrArg Subtype.val (φ.injective hEq)
            · right
              have hEq : φ ⟨x, hx⟩ = φ ⟨b, hvb.symm⟩ := by rw [hφb]; exact Fin.ext h1
              exact congrArg Subtype.val (φ.injective hEq)
          · rintro (rfl | rfl)
            · rw [hφa]; right; left; rfl
            · rw [hφb]; right; right; right; rfl
        · simp only [hx, hy, ↓reduceDIte]
          have hrel := φ.map_rel_iff (a := ⟨x, hx⟩) (b := ⟨y, hy⟩)
          change (zigzagGraph (n - 1)).Adj (φ ⟨x, hx⟩) (φ ⟨y, hy⟩) ↔ G.Adj x y at hrel
          rw [← hrel, zigzagGraph_adj_iff, zigzagGraph_adj_iff]
          constructor <;> (
            rintro (h | h | h | h) <;> dsimp only at h ⊢
            · exact Or.inl (by omega)
            · exact Or.inr (Or.inl (by omega))
            · exact Or.inr (Or.inr (Or.inl (by omega)))
            · exact Or.inr (Or.inr (Or.inr (by omega))))
  }⟩

/-- Gluing two successive ears `v` (neighbors `{a, b}`) and `a` (neighbors `{v, b, c}`) onto
`Z_{n-2}` via its end edge `{0, 1}` yields `Z_n`. -/
lemma glue_two_ears_to_zigzag {n : ℕ} (hn : 5 ≤ n) {G : SimpleGraph (Fin n)}
    {v a b c : Fin n}
    (hva : v ≠ a) (hvb : v ≠ b) (hvc : v ≠ c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hnbr_v : G.neighborFinset v = {a, b})
    (hnbr_a : G.neighborFinset a = {v, b, c})
    (ψ : (G.induce {x : Fin n | x ≠ v ∧ x ≠ a}) ≃g zigzagGraph (n - 2))
    (hψb : ψ ⟨b, ⟨hvb.symm, hab.symm⟩⟩ = ⟨0, by omega⟩)
    (hψc : ψ ⟨c, ⟨hvc.symm, hac.symm⟩⟩ = ⟨1, by omega⟩) :
    Nonempty (G ≃g zigzagGraph n) := by
  let toF : Fin n → Fin n := fun x =>
    if hv : x = v then ⟨0, by omega⟩
    else if ha : x = a then ⟨1, by omega⟩
    else ⟨(ψ ⟨x, ⟨hv, ha⟩⟩).1 + 2, by have := (ψ ⟨x, ⟨hv, ha⟩⟩).2; omega⟩
  let invF : Fin n → Fin n := fun y =>
    if h0 : y.1 = 0 then v
    else if h1 : y.1 = 1 then a
    else (ψ.symm ⟨y.1 - 2, by have := y.2; omega⟩).1
  refine ⟨{
    toFun := toF
    invFun := invF
    left_inv := fun x => by
      dsimp only [toF, invF]
      by_cases hv : x = v
      · simp only [hv, ↓reduceDIte]
      · by_cases ha : x = a
        · simp only [hv, ↓reduceDIte]
          simp only [ha, ↓reduceDIte]
          have h10 : ¬ ((⟨1, by omega⟩ : Fin n).1 = 0) := by change ¬ (1 = 0); omega
          simp only [h10, ↓reduceDIte]
        · simp only [hv, ha, ↓reduceDIte]
          have hne0 : ¬ ((ψ ⟨x, ⟨hv, ha⟩⟩).1 + 2 = 0) := by omega
          have hne1 : ¬ ((ψ ⟨x, ⟨hv, ha⟩⟩).1 + 2 = 1) := by omega
          simp only [hne0, hne1, ↓reduceDIte]
          have hsub : (⟨(ψ ⟨x, ⟨hv, ha⟩⟩).1 + 2 - 2, by have := (ψ ⟨x, ⟨hv, ha⟩⟩).2; omega⟩ : Fin (n - 2)) =
              ψ ⟨x, ⟨hv, ha⟩⟩ := Fin.ext (by change ((ψ ⟨x, ⟨hv, ha⟩⟩).1 + 2) - 2 = (ψ ⟨x, ⟨hv, ha⟩⟩).1; omega)
          rw [hsub, ψ.symm_apply_apply]
    right_inv := fun y => by
      dsimp only [toF, invF]
      by_cases h0 : y.1 = 0
      · simp only [h0, ↓reduceDIte]
        exact Fin.ext h0.symm
      · by_cases h1 : y.1 = 1
        · simp only [h0, ↓reduceDIte]
          simp only [h1, ↓reduceDIte]
          simp only [hva.symm, ↓reduceDIte]
          exact Fin.ext h1.symm
        · simp only [h0, h1, ↓reduceDIte]
          have hnev : (ψ.symm ⟨y.1 - 2, by have := y.2; omega⟩).1 ≠ v :=
            (ψ.symm ⟨y.1 - 2, by have := y.2; omega⟩).2.1
          have hnea : (ψ.symm ⟨y.1 - 2, by have := y.2; omega⟩).1 ≠ a :=
            (ψ.symm ⟨y.1 - 2, by have := y.2; omega⟩).2.2
          simp only [hnev, hnea, ↓reduceDIte]
          apply Fin.ext
          have hval : (ψ ⟨(ψ.symm ⟨y.1 - 2, by have := y.2; omega⟩).1, ⟨hnev, hnea⟩⟩).1 = y.1 - 2 :=
            congrArg Fin.val (ψ.apply_symm_apply ⟨y.1 - 2, by have := y.2; omega⟩)
          change (ψ ⟨(ψ.symm ⟨y.1 - 2, by have := y.2; omega⟩).1, ⟨hnev, hnea⟩⟩).1 + 2 = y.1
          omega
    map_rel_iff' := by
      intro x y
      change (zigzagGraph n).Adj (toF x) (toF y) ↔ G.Adj x y
      have hva_adj : G.Adj v a := by
        rw [← SimpleGraph.mem_neighborFinset, hnbr_v]; simp
      dsimp only [toF]
      by_cases hxv : x = v
      · subst hxv
        by_cases hyv : y = x
        · subst hyv
          simp only [↓reduceDIte, SimpleGraph.irrefl]
        · by_cases hya : y = a
          · subst hya
            simp only [↓reduceDIte, hyv]
            rw [zigzagGraph_adj_iff]
            exact iff_of_true (Or.inl rfl) hva_adj
          · simp only [↓reduceDIte, hyv, hya]
            rw [zigzagGraph_adj_iff]
            dsimp only
            have hmem : G.Adj x y ↔ y ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset G x y).symm
            rw [hmem, hnbr_v, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro h
              have h0 : (ψ ⟨y, ⟨hyv, hya⟩⟩).1 = 0 := by rcases h with h | h | h | h <;> omega
              right
              have hEq : ψ ⟨y, ⟨hyv, hya⟩⟩ = ψ ⟨b, ⟨hvb.symm, hab.symm⟩⟩ := by rw [hψb]; exact Fin.ext h0
              exact congrArg Subtype.val (ψ.injective hEq)
            · rintro (rfl | rfl)
              · exact (hya rfl).elim
              · rw [hψb]; right; right; left; rfl
      · by_cases hxa : x = a
        · subst hxa
          by_cases hyv : y = v
          · subst hyv
            simp only [hxv, ↓reduceDIte]
            rw [zigzagGraph_adj_iff]
            exact iff_of_true (Or.inr (Or.inl rfl)) ((G.adj_comm _ _).mp hva_adj)
          · by_cases hya : y = x
            · subst hya
              simp only [hxv, ↓reduceDIte, SimpleGraph.irrefl]
            · simp only [hxv, hyv, hya, ↓reduceDIte]
              rw [zigzagGraph_adj_iff]
              dsimp only
              have hmem : G.Adj x y ↔ y ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset G x y).symm
              rw [hmem, hnbr_a, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · intro h
                have h01 : (ψ ⟨y, ⟨hyv, hya⟩⟩).1 = 0 ∨ (ψ ⟨y, ⟨hyv, hya⟩⟩).1 = 1 := by
                  rcases h with h | h | h | h <;> omega
                rcases h01 with h0 | h1
                · right; left
                  have hEq : ψ ⟨y, ⟨hyv, hya⟩⟩ = ψ ⟨b, ⟨hvb.symm, hab.symm⟩⟩ := by rw [hψb]; exact Fin.ext h0
                  exact congrArg Subtype.val (ψ.injective hEq)
                · right; right
                  have hEq : ψ ⟨y, ⟨hyv, hya⟩⟩ = ψ ⟨c, ⟨hvc.symm, hac.symm⟩⟩ := by rw [hψc]; exact Fin.ext h1
                  exact congrArg Subtype.val (ψ.injective hEq)
              · rintro (rfl | rfl | rfl)
                · exact (hyv rfl).elim
                · rw [hψb]; left; rfl
                · rw [hψc]; right; right; left; rfl
        · by_cases hyv : y = v
          · subst hyv
            simp only [hxv, hxa, ↓reduceDIte]
            rw [zigzagGraph_adj_iff]
            dsimp only
            have hmem : G.Adj x y ↔ x ∈ G.neighborFinset y := by
              rw [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
            rw [hmem, hnbr_v, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro h
              have h0 : (ψ ⟨x, ⟨hxv, hxa⟩⟩).1 = 0 := by rcases h with h | h | h | h <;> omega
              right
              have hEq : ψ ⟨x, ⟨hxv, hxa⟩⟩ = ψ ⟨b, ⟨hvb.symm, hab.symm⟩⟩ := by rw [hψb]; exact Fin.ext h0
              exact congrArg Subtype.val (ψ.injective hEq)
            · rintro (rfl | rfl)
              · exact (hxa rfl).elim
              · rw [hψb]; right; right; right; rfl
          · by_cases hya : y = a
            · subst hya
              simp only [hxv, hxa, hyv, ↓reduceDIte]
              rw [zigzagGraph_adj_iff]
              dsimp only
              have hmem : G.Adj x y ↔ x ∈ G.neighborFinset y := by
                rw [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
              rw [hmem, hnbr_a, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · intro h
                have h01 : (ψ ⟨x, ⟨hxv, hxa⟩⟩).1 = 0 ∨ (ψ ⟨x, ⟨hxv, hxa⟩⟩).1 = 1 := by
                  rcases h with h | h | h | h <;> omega
                rcases h01 with h0 | h1
                · right; left
                  have hEq : ψ ⟨x, ⟨hxv, hxa⟩⟩ = ψ ⟨b, ⟨hvb.symm, hab.symm⟩⟩ := by rw [hψb]; exact Fin.ext h0
                  exact congrArg Subtype.val (ψ.injective hEq)
                · right; right
                  have hEq : ψ ⟨x, ⟨hxv, hxa⟩⟩ = ψ ⟨c, ⟨hvc.symm, hac.symm⟩⟩ := by rw [hψc]; exact Fin.ext h1
                  exact congrArg Subtype.val (ψ.injective hEq)
              · rintro (rfl | rfl | rfl)
                · exact (hxv rfl).elim
                · rw [hψb]; right; left; rfl
                · rw [hψc]; right; right; right; rfl
            · simp only [hxv, hxa, hyv, hya, ↓reduceDIte]
              have hrel := ψ.map_rel_iff (a := ⟨x, ⟨hxv, hxa⟩⟩) (b := ⟨y, ⟨hyv, hya⟩⟩)
              change (zigzagGraph (n - 2)).Adj (ψ ⟨x, ⟨hxv, hxa⟩⟩) (ψ ⟨y, ⟨hyv, hya⟩⟩) ↔ G.Adj x y at hrel
              rw [← hrel, zigzagGraph_adj_iff, zigzagGraph_adj_iff]
              constructor <;> (
                rintro (h | h | h | h) <;> dsimp only at h ⊢
                · exact Or.inl (by omega)
                · exact Or.inr (Or.inl (by omega))
                · exact Or.inr (Or.inr (Or.inl (by omega)))
                · exact Or.inr (Or.inr (Or.inr (by omega))))
  }⟩

end ZigzagTriangulationMatchings
