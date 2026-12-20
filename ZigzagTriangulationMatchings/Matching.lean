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

import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General Finite-Graph Matching Count Toolkit (`ZigzagTriangulationMatchings`)

Core identities for `matchingCount G k`:
- Base cases (`k = 0`, `k = 1`, `2k > |V|`), isomorphism invariance, and subgraph monotonicity.
- Strict increase `matchingCount G k < matchingCount H k` whenever `G ≤ H` misses an edge
  participating in some `k`-matching of `H`.
- Vertex-splitting identity partitioning matchings by whether a vertex `v` is covered and
  by which neighbor `u ∈ G.neighborFinset v` it matches with (yielding equations `(4)` and `(5)`).
- Vertex-gluing convolution identity for two subgraphs meeting at a single cut vertex `w`
  (yielding equation `(3)`).
-/

@[expose] public section

open scoped Classical

namespace ZigzagTriangulationMatchings

/-- The finite set of all `k`-matchings of `G`. -/
noncomputable def matchingSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) : Finset (Finset (Sym2 V)) :=
  (G.edgeFinset.powersetCard k).filter
    (fun M => ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ v : V, ¬ (v ∈ e₁ ∧ v ∈ e₂))

lemma matchingCount_eq_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) :
    matchingCount G k = (matchingSet G k).card := rfl

lemma mem_matchingSet {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} {M : Finset (Sym2 V)} :
    M ∈ matchingSet G k ↔
      (∀ e ∈ M, e ∈ G.edgeFinset) ∧ M.card = k ∧
      (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ v : V, ¬ (v ∈ e₁ ∧ v ∈ e₂)) := by
  simp only [matchingSet, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff]
  tauto

lemma matchingCount_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : matchingCount G 0 = 1 := by
  rw [matchingCount_eq_card]
  have h : matchingSet G 0 = {∅} := by
    ext M
    simp only [mem_matchingSet, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hcard, _⟩; exact Finset.card_eq_zero.mp hcard
    · rintro rfl; simp
  rw [h, Finset.card_singleton]

lemma matchingCount_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : matchingCount G 1 = G.edgeFinset.card := by
  rw [matchingCount_eq_card]
  have h : matchingSet G 1 = G.edgeFinset.image (fun e => ({e} : Finset (Sym2 V))) := by
    ext M
    simp only [mem_matchingSet, Finset.mem_image]
    constructor
    · rintro ⟨hsub, hcard, _⟩
      obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hcard
      exact ⟨e, hsub e (Finset.mem_singleton_self e), rfl⟩
    · rintro ⟨e, he, rfl⟩
      refine ⟨fun x hx => by rw [Finset.mem_singleton.mp hx]; exact he, Finset.card_singleton e, ?_⟩
      intro e₁ h1 e₂ h2 hne
      rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2] at hne
      exact (hne rfl).elim
  rw [h, Finset.card_image_of_injective _ Finset.singleton_injective]

lemma matchingCount_mono {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} (h : G ≤ H) (k : ℕ) :
    matchingCount G k ≤ matchingCount H k := by
  rw [matchingCount_eq_card, matchingCount_eq_card]
  apply Finset.card_le_card
  intro M hM
  rw [mem_matchingSet] at hM ⊢
  refine ⟨fun e he => ?_, hM.2.1, hM.2.2⟩
  have he' := hM.1 e he
  rw [SimpleGraph.mem_edgeFinset] at he' ⊢
  exact SimpleGraph.edgeSet_mono h he'

lemma matchingCount_lt_of_witness {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} (h : G ≤ H) {k : ℕ}
    (M : Finset (Sym2 V)) (hM : M ∈ matchingSet H k) (hnot : M ∉ matchingSet G k) :
    matchingCount G k < matchingCount H k := by
  rw [matchingCount_eq_card, matchingCount_eq_card]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨M, hM, hnot⟩
  · intro N hN
    rw [mem_matchingSet] at hN ⊢
    refine ⟨fun e he => ?_, hN.2.1, hN.2.2⟩
    have he' := hN.1 e he
    rw [SimpleGraph.mem_edgeFinset] at he' ⊢
    exact SimpleGraph.edgeSet_mono h he'

lemma matchingCount_congr {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) (k : ℕ) :
    matchingCount G k = matchingCount H k := by
  rw [matchingCount_eq_card, matchingCount_eq_card]
  refine Finset.card_bij (fun M _ => M.image (Sym2.map φ)) ?_ ?_ ?_
  · intro M hM
    rw [mem_matchingSet] at hM ⊢
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
      have h' := hM.1 e' he'
      rw [SimpleGraph.mem_edgeFinset] at h' ⊢
      induction e' using Sym2.ind with
      | _ u v =>
        simpa [SimpleGraph.mem_edgeSet] using (φ.map_rel_iff (a := u) (b := v)).mpr h'
    · rw [Finset.card_image_of_injective _ (Sym2.map.injective φ.injective)]
      exact hM.2.1
    · intro e₁ h1 e₂ h2 hne w ⟨hw1, hw2⟩
      obtain ⟨e₁', h1', rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨e₂', h2', rfl⟩ := Finset.mem_image.mp h2
      have hne' : e₁' ≠ e₂' := fun heq => hne (by rw [heq])
      rw [Sym2.mem_map] at hw1 hw2
      obtain ⟨u₁, hu₁, rfl⟩ := hw1
      obtain ⟨u₂, hu₂, hEq⟩ := hw2
      have hu : u₂ = u₁ := φ.injective hEq
      subst hu
      exact hM.2.2 e₁' h1' e₂' h2' hne' u₂ ⟨hu₁, hu₂⟩
  · intro M₁ _ M₂ _ hEq
    ext e
    have hmem : Sym2.map φ e ∈ M₁.image (Sym2.map φ) ↔ Sym2.map φ e ∈ M₂.image (Sym2.map φ) := by
      rw [hEq]
    have hiff : ∀ M : Finset (Sym2 V), Sym2.map φ e ∈ M.image (Sym2.map φ) ↔ e ∈ M := fun M =>
      ⟨fun hm => by obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp hm; rwa [Sym2.map.injective φ.injective hae] at ha,
       fun he => Finset.mem_image.mpr ⟨e, he, rfl⟩⟩
    rwa [hiff M₁, hiff M₂] at hmem
  · intro N hN
    refine ⟨N.image (Sym2.map φ.symm), ?_, ?_⟩
    · rw [mem_matchingSet] at hN ⊢
      refine ⟨?_, ?_, ?_⟩
      · intro e he
        obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
        have h' := hN.1 e' he'
        rw [SimpleGraph.mem_edgeFinset] at h' ⊢
        induction e' using Sym2.ind with
        | _ u v =>
          simpa [SimpleGraph.mem_edgeSet] using (φ.symm.map_rel_iff (a := u) (b := v)).mpr h'
      · rw [Finset.card_image_of_injective _ (Sym2.map.injective φ.symm.injective)]
        exact hN.2.1
      · intro e₁ h1 e₂ h2 hne v ⟨hv1, hv2⟩
        obtain ⟨e₁', h1', rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨e₂', h2', rfl⟩ := Finset.mem_image.mp h2
        have hne' : e₁' ≠ e₂' := fun heq => hne (by rw [heq])
        rw [Sym2.mem_map] at hv1 hv2
        obtain ⟨u₁, hu₁, rfl⟩ := hv1
        obtain ⟨u₂, hu₂, hEq⟩ := hv2
        have hu : u₂ = u₁ := φ.symm.injective hEq
        subst hu
        exact hN.2.2 e₁' h1' e₂' h2' hne' u₂ ⟨hu₁, hu₂⟩
    · ext e
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨e', he', rfl⟩, rfl⟩
        have hcomp : Sym2.map φ (Sym2.map φ.symm e') = e' := by
          rw [Sym2.map_map]
          have : (⇑φ ∘ ⇑φ.symm) = id := by ext x; simp
          rw [this, Sym2.map_id]
          rfl
        rwa [hcomp]
      · intro he
        refine ⟨Sym2.map φ.symm e, ⟨e, he, rfl⟩, ?_⟩
        rw [Sym2.map_map]
        have : (⇑φ ∘ ⇑φ.symm) = id := by ext x; simp
        rw [this, Sym2.map_id]
        rfl

lemma matchingCount_induce_mono {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {s t : Set V} (hst : s ⊆ t) (k : ℕ) :
    matchingCount (G.induce s) k ≤ matchingCount (G.induce t) k := by
  rw [matchingCount_eq_card, matchingCount_eq_card]
  let f : s → t := fun x => ⟨x.1, hst x.2⟩
  have hf : Function.Injective f := fun a b h => Subtype.ext (congrArg (fun x : t => x.1) h)
  refine Finset.card_le_card_of_injOn (fun M => M.image (Sym2.map f)) ?_ ?_
  · intro M hM
    rw [Finset.mem_coe, mem_matchingSet] at hM ⊢
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
      have h' := hM.1 e' he'
      rw [SimpleGraph.mem_edgeFinset] at h' ⊢
      induction e' using Sym2.ind with
      | _ u v => exact h'
    · rw [Finset.card_image_of_injective _ (Sym2.map.injective hf)]
      exact hM.2.1
    · intro e₁ h1 e₂ h2 hne w ⟨hw1, hw2⟩
      obtain ⟨e₁', h1', rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨e₂', h2', rfl⟩ := Finset.mem_image.mp h2
      have hne' : e₁' ≠ e₂' := fun heq => hne (by rw [heq])
      rw [Sym2.mem_map] at hw1 hw2
      obtain ⟨u₁, hu₁, rfl⟩ := hw1
      obtain ⟨u₂, hu₂, hEq⟩ := hw2
      have hu : u₂ = u₁ := hf hEq
      subst hu
      exact hM.2.2 e₁' h1' e₂' h2' hne' u₂ ⟨hu₁, hu₂⟩
  · intro M₁ _ M₂ _ hEq
    dsimp only at hEq
    ext e
    have hmem : Sym2.map f e ∈ M₁.image (Sym2.map f) ↔ Sym2.map f e ∈ M₂.image (Sym2.map f) := by
      rw [hEq]
    have hiff : ∀ M : Finset (Sym2 s), Sym2.map f e ∈ M.image (Sym2.map f) ↔ e ∈ M := fun M =>
      ⟨fun hm => by obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp hm; rwa [Sym2.map.injective hf hae] at ha,
       fun he => Finset.mem_image.mpr ⟨e, he, rfl⟩⟩
    rwa [hiff M₁, hiff M₂] at hmem

/-- Cardinality of matchings of `G` whose edges all lie inside `s : Set V` equals
`matchingCount (G.induce s) k`. -/
lemma card_matchingSet_subset_set {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (s : Set V) (k : ℕ) :
    ((matchingSet G k).filter (fun M => ∀ e ∈ M, ∀ v ∈ e, v ∈ s)).card =
      matchingCount (G.induce s) k := by
  rw [matchingCount_eq_card]
  symm
  let inc : s → V := Subtype.val
  have hinc : Function.Injective inc := Subtype.val_injective
  refine Finset.card_bij (fun M _ => M.image (Sym2.map inc)) ?_ ?_ ?_
  · intro M hM
    rw [Finset.mem_filter, mem_matchingSet]
    rw [mem_matchingSet] at hM
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro e he
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
      have h' := hM.1 e' he'
      rw [SimpleGraph.mem_edgeFinset] at h' ⊢
      induction e' using Sym2.ind with
      | _ u v => exact h'
    · rw [Finset.card_image_of_injective _ (Sym2.map.injective hinc)]
      exact hM.2.1
    · intro e₁ h1 e₂ h2 hne v ⟨hv1, hv2⟩
      obtain ⟨e₁', h1', rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨e₂', h2', rfl⟩ := Finset.mem_image.mp h2
      have hne' : e₁' ≠ e₂' := fun heq => hne (by rw [heq])
      rw [Sym2.mem_map] at hv1 hv2
      obtain ⟨u₁, hu₁, rfl⟩ := hv1
      obtain ⟨u₂, hu₂, hEq⟩ := hv2
      have hu : u₂ = u₁ := hinc hEq
      subst hu
      exact hM.2.2 e₁' h1' e₂' h2' hne' u₂ ⟨hu₁, hu₂⟩
    · intro e he v hv
      obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp he
      rw [Sym2.mem_map] at hv
      obtain ⟨u, _, rfl⟩ := hv
      exact u.2
  · intro M₁ _ M₂ _ hEq
    ext e
    have hmem : Sym2.map inc e ∈ M₁.image (Sym2.map inc) ↔ Sym2.map inc e ∈ M₂.image (Sym2.map inc) := by
      rw [hEq]
    have hiff : ∀ M : Finset (Sym2 s), Sym2.map inc e ∈ M.image (Sym2.map inc) ↔ e ∈ M := fun M =>
      ⟨fun hm => by obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp hm; rwa [Sym2.map.injective hinc hae] at ha,
       fun he => Finset.mem_image.mpr ⟨e, he, rfl⟩⟩
    rwa [hiff M₁, hiff M₂] at hmem
  · intro M hM
    rw [Finset.mem_filter, mem_matchingSet] at hM
    let N : Finset (Sym2 s) :=
      (G.induce s).edgeFinset.filter (fun e' => Sym2.map inc e' ∈ M)
    have hN_img : N.image (Sym2.map inc) = M := by
      ext e
      simp only [N, Finset.mem_image, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
      constructor
      · rintro ⟨e', ⟨_, he'M⟩, rfl⟩; exact he'M
      · intro heM
        have heG := hM.1.1 e heM
        rw [SimpleGraph.mem_edgeFinset] at heG
        induction e using Sym2.ind with
        | _ u v =>
          have hu : u ∈ s := hM.2 s(u, v) heM u (Sym2.mem_mk_left u v)
          have hv : v ∈ s := hM.2 s(u, v) heM v (Sym2.mem_mk_right u v)
          exact ⟨s(⟨u, hu⟩, ⟨v, hv⟩), ⟨heG, heM⟩, rfl⟩
    refine ⟨N, ?_, hN_img⟩
    rw [mem_matchingSet]
    refine ⟨?_, ?_, ?_⟩
    · intro e' he'
      exact (Finset.mem_filter.mp he').1
    · have hcard : N.card = (N.image (Sym2.map inc)).card :=
        (Finset.card_image_of_injective N (Sym2.map.injective hinc)).symm
      rw [hcard, hN_img]
      exact hM.1.2.1
    · intro e₁ h1 e₂ h2 hne x ⟨hx1, hx2⟩
      have h1M : Sym2.map inc e₁ ∈ M := (Finset.mem_filter.mp h1).2
      have h2M : Sym2.map inc e₂ ∈ M := (Finset.mem_filter.mp h2).2
      have hne' : Sym2.map inc e₁ ≠ Sym2.map inc e₂ :=
        fun hEq => hne (Sym2.map.injective hinc hEq)
      exact hM.1.2.2 _ h1M _ h2M hne' x.1
        ⟨Sym2.mem_map.mpr ⟨x, hx1, rfl⟩, Sym2.mem_map.mpr ⟨x, hx2, rfl⟩⟩

lemma card_matchingSet_avoiding_vertex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) (k : ℕ) :
    ((matchingSet G k).filter (fun M => ∀ e ∈ M, v ∉ e)).card =
      matchingCount (G.induce {x : V | x ≠ v}) k := by
  have h1 := card_matchingSet_subset_set G {x : V | x ≠ v} k
  have heq : (matchingSet G k).filter (fun M => ∀ e ∈ M, v ∉ e) =
      (matchingSet G k).filter (fun M => ∀ e ∈ M, ∀ x ∈ e, x ∈ ({x : V | x ≠ v} : Set V)) := by
    ext M
    simp only [Finset.mem_filter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hM, hav⟩
      exact ⟨hM, fun e he x hx hxv => hav e he (hxv ▸ hx)⟩
    · rintro ⟨hM, hsub⟩
      exact ⟨hM, fun e he hv => hsub e he v hv rfl⟩
  rw [heq]
  convert h1

lemma card_matchingSet_containing_edge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {v u : V} (hvu : G.Adj v u) (k : ℕ) :
    ((matchingSet G (k + 1)).filter (fun M => s(v, u) ∈ M)).card =
      matchingCount (G.induce {x : V | x ≠ v ∧ x ≠ u}) k := by
  have hsub_eq : matchingCount (G.induce {x : V | x ≠ v ∧ x ≠ u}) k =
      ((matchingSet G k).filter (fun M => ∀ e ∈ M, ∀ x ∈ e, x ∈ ({x : V | x ≠ v ∧ x ≠ u} : Set V))).card := by
    convert (card_matchingSet_subset_set G {x : V | x ≠ v ∧ x ≠ u} k).symm
  rw [hsub_eq]
  refine Finset.card_bij (fun M _ => M.erase s(v, u)) ?_ ?_ ?_
  · intro M hM
    rw [Finset.mem_filter] at hM ⊢
    rw [mem_matchingSet] at hM ⊢
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro e he; exact hM.1.1 e (Finset.mem_of_mem_erase he)
    · rw [Finset.card_erase_of_mem hM.2, hM.1.2.1]; simp
    · intro e₁ h1 e₂ h2 hne
      exact hM.1.2.2 e₁ (Finset.mem_of_mem_erase h1) e₂ (Finset.mem_of_mem_erase h2) hne
    · intro e he x hx
      have hne : e ≠ s(v, u) := (Finset.mem_erase.mp he).1
      have heM : e ∈ M := (Finset.mem_erase.mp he).2
      refine ⟨fun hxv => ?_, fun hxu => ?_⟩
      · exact hM.1.2.2 e heM s(v, u) hM.2 hne v ⟨hxv ▸ hx, Sym2.mem_mk_left v u⟩
      · exact hM.1.2.2 e heM s(v, u) hM.2 hne u ⟨hxu ▸ hx, Sym2.mem_mk_right v u⟩
  · intro M₁ h1 M₂ h2 hEq
    rw [Finset.mem_filter] at h1 h2
    have h1' := Finset.insert_erase h1.2
    have h2' := Finset.insert_erase h2.2
    rw [← h1', ← h2', hEq]
  · intro N hN
    rw [Finset.mem_filter, mem_matchingSet] at hN
    have hnot : s(v, u) ∉ N := fun hmem =>
      (hN.2 s(v, u) hmem v (Sym2.mem_mk_left v u)).1 rfl
    refine ⟨insert s(v, u) N, ?_, Finset.erase_insert hnot⟩
    rw [Finset.mem_filter, mem_matchingSet]
    refine ⟨⟨?_, ?_, ?_⟩, Finset.mem_insert_self _ _⟩
    · intro e he
      rcases Finset.mem_insert.mp he with rfl | heN
      · rw [SimpleGraph.mem_edgeFinset]; exact hvu
      · exact hN.1.1 e heN
    · rw [Finset.card_insert_of_notMem hnot, hN.1.2.1]
    · intro e₁ h1 e₂ h2 hne x ⟨hx1, hx2⟩
      rcases Finset.mem_insert.mp h1 with rfl | h1N <;>
      rcases Finset.mem_insert.mp h2 with rfl | h2N
      · exact hne rfl
      · rcases Sym2.mem_iff.mp hx1 with rfl | rfl
        · exact (hN.2 e₂ h2N x hx2).1 rfl
        · exact (hN.2 e₂ h2N x hx2).2 rfl
      · rcases Sym2.mem_iff.mp hx2 with rfl | rfl
        · exact (hN.2 e₁ h1N x hx1).1 rfl
        · exact (hN.2 e₁ h1N x hx1).2 rfl
      · exact hN.1.2.2 e₁ h1N e₂ h2N hne x ⟨hx1, hx2⟩

/-- **Vertex-splitting identity:** Every `(k + 1)`-matching of `G` either avoids vertex `v`
or pairs `v` with a unique neighbor `u ∈ G.neighborFinset v`. -/
theorem matchingCount_split_vertex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) (k : ℕ) :
    matchingCount G (k + 1) =
      matchingCount (G.induce {x : V | x ≠ v}) (k + 1) +
      ∑ u ∈ G.neighborFinset v, matchingCount (G.induce {x : V | x ≠ v ∧ x ≠ u}) k := by
  rw [matchingCount_eq_card]
  have hpart := (Finset.card_filter_add_card_filter_not (s := matchingSet G (k + 1))
    (p := fun M => ∀ e ∈ M, v ∉ e)).symm
  rw [hpart, card_matchingSet_avoiding_vertex]
  congr 1
  have hcov : (matchingSet G (k + 1)).filter (fun M => ¬ ∀ e ∈ M, v ∉ e) =
      (G.neighborFinset v).biUnion (fun u => (matchingSet G (k + 1)).filter (fun M => s(v, u) ∈ M)) := by
    ext M
    simp only [Finset.mem_filter, Finset.mem_biUnion, SimpleGraph.mem_neighborFinset, not_forall,
      Classical.not_not]
    constructor
    · rintro ⟨hM, e, heM, hve⟩
      have heG := (mem_matchingSet.mp hM).1 e heM
      rw [SimpleGraph.mem_edgeFinset] at heG
      induction e using Sym2.ind with
      | _ x y =>
        rcases Sym2.mem_iff.mp hve with rfl | rfl
        · exact ⟨y, heG, hM, heM⟩
        · exact ⟨x, (G.adj_comm _ _).mp heG, hM, by rwa [Sym2.eq_swap]⟩
    · rintro ⟨u, _, hM, hmem⟩
      exact ⟨hM, s(v, u), hmem, Sym2.mem_mk_left v u⟩
  rw [hcov, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro u hu
    rw [SimpleGraph.mem_neighborFinset] at hu
    exact card_matchingSet_containing_edge G hu k
  · intro u₁ _ u₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro M h1 h2
    rw [Finset.mem_filter] at h1 h2
    have hene : s(v, u₁) ≠ s(v, u₂) := by
      intro hEq
      rcases Sym2.eq_iff.mp hEq with ⟨_, rfl⟩ | ⟨hvu, rfl⟩
      · exact hne rfl
      · exact hne hvu
    exact (mem_matchingSet.mp h1.1).2.2 _ h1.2 _ h2.2 hene v
      ⟨Sym2.mem_mk_left v u₁, Sym2.mem_mk_left v u₂⟩

/-- Special case of `matchingCount_split_vertex` when `v` has degree 1 with unique neighbor `c`. -/
lemma matchingCount_split_deg1 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {v c : V} (hnbr : G.neighborFinset v = {c}) (k : ℕ) :
    matchingCount G (k + 1) =
      matchingCount (G.induce {x : V | x ≠ v}) (k + 1) +
      matchingCount (G.induce {x : V | x ≠ v ∧ x ≠ c}) k := by
  rw [matchingCount_split_vertex G v k, hnbr, Finset.sum_singleton]

/-- Special case of `matchingCount_split_vertex` when `v` has degree 2 with distinct neighbors `a, b`. -/
lemma matchingCount_split_deg2 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {v a b : V} (hab : a ≠ b) (hnbr : G.neighborFinset v = {a, b}) (k : ℕ) :
    matchingCount G (k + 1) =
      matchingCount (G.induce {x : V | x ≠ v}) (k + 1) +
      matchingCount (G.induce {x : V | x ≠ v ∧ x ≠ a}) k +
      matchingCount (G.induce {x : V | x ≠ v ∧ x ≠ b}) k := by
  rw [matchingCount_split_vertex G v k, hnbr, Finset.sum_pair hab, add_assoc]

/-- **Cut-vertex gluing identity (Section 2, eq. `(3)` identity):**
If `S, T : Set V` meet only at `w` (`S ∩ T = {w}`) and every edge of `G` lies entirely inside
`S` or entirely inside `T`, then a `k`-matching of `G` splits uniquely into matchings of `G|_S`
and `G|_T` covering `w` in at most one side. -/
theorem matchingCount_cut_vertex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S T : Set V) (w : V)
    (hwS : w ∈ S) (hwT : w ∈ T)
    (hinter : ∀ x, x ∈ S → x ∈ T → x = w)
    (hedge : ∀ u v, G.Adj u v → (u ∈ S ∧ v ∈ S) ∨ (u ∈ T ∧ v ∈ T))
    (k : ℕ) :
    matchingCount G k =
      ∑ a ∈ Finset.range (k + 1),
        (matchingCount (G.induce S) a * matchingCount (G.induce (T \ {w})) (k - a) +
         matchingCount (G.induce (S \ {w})) a *
           (matchingCount (G.induce T) (k - a) - matchingCount (G.induce (T \ {w})) (k - a))) := by
  -- Helper: classify each matching M by whether its S-part avoids w or its T-part avoids w.
  let MS (a : ℕ) : Finset (Finset (Sym2 V)) :=
    (matchingSet G a).filter (fun M => ∀ e ∈ M, ∀ x ∈ e, x ∈ S)
  let MSw (a : ℕ) : Finset (Finset (Sym2 V)) :=
    (matchingSet G a).filter (fun M => ∀ e ∈ M, ∀ x ∈ e, x ∈ S \ {w})
  let MT (b : ℕ) : Finset (Finset (Sym2 V)) :=
    (matchingSet G b).filter (fun M => ∀ e ∈ M, ∀ x ∈ e, x ∈ T)
  let MTw (b : ℕ) : Finset (Finset (Sym2 V)) :=
    (matchingSet G b).filter (fun M => ∀ e ∈ M, ∀ x ∈ e, x ∈ T \ {w})
  let MTcov (b : ℕ) : Finset (Finset (Sym2 V)) :=
    (MT b).filter (fun M => ∃ e ∈ M, w ∈ e)
  have hMS_card : ∀ a, (MS a).card = matchingCount (G.induce S) a :=
    fun a => by convert card_matchingSet_subset_set G S a
  have hMSw_card : ∀ a, (MSw a).card = matchingCount (G.induce (S \ {w})) a :=
    fun a => by convert card_matchingSet_subset_set G (S \ {w}) a
  have hMT_card : ∀ b, (MT b).card = matchingCount (G.induce T) b :=
    fun b => by convert card_matchingSet_subset_set G T b
  have hMTw_card : ∀ b, (MTw b).card = matchingCount (G.induce (T \ {w})) b :=
    fun b => by convert card_matchingSet_subset_set G (T \ {w}) b
  have hMTcov_card : ∀ b, (MTcov b).card =
      matchingCount (G.induce T) b - matchingCount (G.induce (T \ {w})) b := by
    intro b
    have hsplit := (Finset.card_filter_add_card_filter_not
      (s := MT b) (p := fun M => ∃ e ∈ M, w ∈ e)).symm
    have hneg : (MT b).filter (fun M => ¬ ∃ e ∈ M, w ∈ e) = MTw b := by
      ext M
      simp only [MT, MTw, Finset.mem_filter, not_exists, not_and, Set.mem_sdiff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨hM, hT⟩, hav⟩
        exact ⟨hM, fun e he x hx => ⟨hT e he x hx, fun hxw => hav e he (hxw ▸ hx)⟩⟩
      · rintro ⟨hM, hTw⟩
        exact ⟨⟨hM, fun e he x hx => (hTw e he x hx).1⟩, fun e he hw => (hTw e he w hw).2 rfl⟩
    rw [hneg, hMT_card, hMTw_card] at hsplit
    change matchingCount (G.induce T) b = (MTcov b).card + matchingCount (G.induce (T \ {w})) b at hsplit
    omega
  -- An edge of G cannot lie in both S and T (else both endpoints equal w, contradicting loopless).
  have hedge_excl : ∀ e ∈ G.edgeFinset,
      ¬ ((∀ x ∈ e, x ∈ S) ∧ (∀ x ∈ e, x ∈ T)) := by
    intro e he ⟨hS, hT⟩
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      have hu : u = w := hinter u (hS u (Sym2.mem_mk_left u v)) (hT u (Sym2.mem_mk_left u v))
      have hv : v = w := hinter v (hS v (Sym2.mem_mk_right u v)) (hT v (Sym2.mem_mk_right u v))
      subst hu; subst hv
      exact G.ne_of_adj he rfl
  have hedge_or : ∀ e ∈ G.edgeFinset, (∀ x ∈ e, x ∈ S) ∨ (∀ x ∈ e, x ∈ T) := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      rcases hedge u v he with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · left; intro x hx; rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
      · right; intro x hx; rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
  -- Helper: build union matching from a pair (A, B) whose sets share no vertex.
  have hunion_mem : ∀ {a b : ℕ} {A B : Finset (Sym2 V)},
      a + b = k →
      ((A ∈ MS a ∧ B ∈ MTw b) ∨ (A ∈ MSw a ∧ B ∈ MTcov b)) →
      A ∪ B ∈ matchingSet G k ∧
        (A ∪ B).filter (fun e => ∀ x ∈ e, x ∈ S) = A ∧
        (A ∪ B).filter (fun e => ∀ x ∈ e, x ∈ T) = B := by
    intro a b A B hab hcase
    have hA_M : A ∈ matchingSet G a := by
      rcases hcase with ⟨hA, _⟩ | ⟨hA, _⟩
      · exact (Finset.mem_filter.mp hA).1
      · exact (Finset.mem_filter.mp hA).1
    have hB_M : B ∈ matchingSet G b := by
      rcases hcase with ⟨_, hB⟩ | ⟨_, hB⟩
      · exact (Finset.mem_filter.mp hB).1
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).1
    have hA_S : ∀ e ∈ A, ∀ x ∈ e, x ∈ S := by
      rcases hcase with ⟨hA, _⟩ | ⟨hA, _⟩
      · exact (Finset.mem_filter.mp hA).2
      · intro e he x hx; exact ((Finset.mem_filter.mp hA).2 e he x hx).1
    have hB_T : ∀ e ∈ B, ∀ x ∈ e, x ∈ T := by
      rcases hcase with ⟨_, hB⟩ | ⟨_, hB⟩
      · intro e he x hx; exact ((Finset.mem_filter.mp hB).2 e he x hx).1
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2
    have hdisj_v : ∀ e₁ ∈ A, ∀ e₂ ∈ B, ∀ x, ¬ (x ∈ e₁ ∧ x ∈ e₂) := by
      intro e₁ h1 e₂ h2 x ⟨hx1, hx2⟩
      have hxS : x ∈ S := hA_S e₁ h1 x hx1
      have hxT : x ∈ T := hB_T e₂ h2 x hx2
      have hxw : x = w := hinter x hxS hxT
      subst hxw
      rcases hcase with ⟨_, hB⟩ | ⟨hA, _⟩
      · exact ((Finset.mem_filter.mp hB).2 e₂ h2 x hx2).2 rfl
      · exact ((Finset.mem_filter.mp hA).2 e₁ h1 x hx1).2 rfl
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro e hA hB
      exact hedge_excl e ((mem_matchingSet.mp hA_M).1 e hA) ⟨hA_S e hA, hB_T e hB⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_matchingSet]
      refine ⟨?_, ?_, ?_⟩
      · intro e he
        rcases Finset.mem_union.mp he with hA | hB
        · exact (mem_matchingSet.mp hA_M).1 e hA
        · exact (mem_matchingSet.mp hB_M).1 e hB
      · rw [Finset.card_union_of_disjoint hdisj,
          (mem_matchingSet.mp hA_M).2.1, (mem_matchingSet.mp hB_M).2.1, hab]
      · intro e₁ h1 e₂ h2 hne x ⟨hx1, hx2⟩
        rcases Finset.mem_union.mp h1 with h1A | h1B <;>
        rcases Finset.mem_union.mp h2 with h2A | h2B
        · exact (mem_matchingSet.mp hA_M).2.2 e₁ h1A e₂ h2A hne x ⟨hx1, hx2⟩
        · exact hdisj_v e₁ h1A e₂ h2B x ⟨hx1, hx2⟩
        · exact hdisj_v e₂ h2A e₁ h1B x ⟨hx2, hx1⟩
        · exact (mem_matchingSet.mp hB_M).2.2 e₁ h1B e₂ h2B hne x ⟨hx1, hx2⟩
    · ext e
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hA | hB, hS⟩
        · exact hA
        · exact (hedge_excl e ((mem_matchingSet.mp hB_M).1 e hB) ⟨hS, hB_T e hB⟩).elim
      · intro hA; exact ⟨Or.inl hA, hA_S e hA⟩
    · ext e
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hA | hB, hT⟩
        · exact (hedge_excl e ((mem_matchingSet.mp hA_M).1 e hA) ⟨hA_S e hA, hT⟩).elim
        · exact hB
      · intro hB; exact ⟨Or.inr hB, hB_T e hB⟩
  -- Now construct the explicit disjoint biUnion decomposition of matchingSet G k.
  let part1 (a : ℕ) : Finset (Finset (Sym2 V)) :=
    (MS a ×ˢ MTw (k - a)).image (fun p => p.1 ∪ p.2)
  let part2 (a : ℕ) : Finset (Finset (Sym2 V)) :=
    (MSw a ×ˢ MTcov (k - a)).image (fun p => p.1 ∪ p.2)
  have hpart1_card : ∀ a ∈ Finset.range (k + 1),
      (part1 a).card = matchingCount (G.induce S) a * matchingCount (G.induce (T \ {w})) (k - a) := by
    intro a ha
    have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hcard : (part1 a).card = (MS a ×ˢ MTw (k - a)).card := by
      apply Finset.card_image_of_injOn
      intro p₁ hp₁ p₂ hp₂ hEq
      dsimp only at hEq
      rw [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
      have h1 := hunion_mem (Nat.add_sub_of_le hak) (Or.inl hp₁)
      have h2 := hunion_mem (Nat.add_sub_of_le hak) (Or.inl hp₂)
      ext1
      · rw [← h1.2.1, ← h2.2.1, hEq]
      · rw [← h1.2.2, ← h2.2.2, hEq]
    rw [hcard, Finset.card_product, hMS_card, hMTw_card]
  have hpart2_card : ∀ a ∈ Finset.range (k + 1),
      (part2 a).card = matchingCount (G.induce (S \ {w})) a *
        (matchingCount (G.induce T) (k - a) - matchingCount (G.induce (T \ {w})) (k - a)) := by
    intro a ha
    have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hcard : (part2 a).card = (MSw a ×ˢ MTcov (k - a)).card := by
      apply Finset.card_image_of_injOn
      intro p₁ hp₁ p₂ hp₂ hEq
      dsimp only at hEq
      rw [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
      have h1 := hunion_mem (Nat.add_sub_of_le hak) (Or.inr hp₁)
      have h2 := hunion_mem (Nat.add_sub_of_le hak) (Or.inr hp₂)
      ext1
      · rw [← h1.2.1, ← h2.2.1, hEq]
      · rw [← h1.2.2, ← h2.2.2, hEq]
    rw [hcard, Finset.card_product, hMSw_card, hMTcov_card]
  have hdisj12 : ∀ a ∈ Finset.range (k + 1), Disjoint (part1 a) (part2 a) := by
    intro a ha
    have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [Finset.disjoint_left]
    intro M h1 h2
    obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨p₂, hp₂, hEq⟩ := Finset.mem_image.mp h2
    rw [Finset.mem_product] at hp₁ hp₂
    have hr1 := hunion_mem (Nat.add_sub_of_le hak) (Or.inl hp₁)
    have hr2 := hunion_mem (Nat.add_sub_of_le hak) (Or.inr hp₂)
    have hB : p₁.2 = p₂.2 := by rw [← hr1.2.2, ← hr2.2.2, hEq]
    obtain ⟨e, he2, hwe⟩ := (Finset.mem_filter.mp hp₂.2).2
    rw [← hB] at he2
    exact ((Finset.mem_filter.mp hp₁.2).2 e he2 w hwe).2 rfl
  have hdecomp : matchingSet G k = (Finset.range (k + 1)).biUnion (fun a => part1 a ∪ part2 a) := by
    ext M
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_union]
    constructor
    · intro hM
      let A := M.filter (fun e => ∀ x ∈ e, x ∈ S)
      let B := M.filter (fun e => ∀ x ∈ e, x ∈ T)
      have hAB_union : A ∪ B = M := by
        ext e
        simp only [A, B, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
        · intro he
          rcases hedge_or e ((mem_matchingSet.mp hM).1 e he) with hS | hT
          · exact Or.inl ⟨he, hS⟩
          · exact Or.inr ⟨he, hT⟩
      have hAB_disj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro e hA hB
        exact hedge_excl e ((mem_matchingSet.mp hM).1 e (Finset.mem_filter.mp hA).1)
          ⟨(Finset.mem_filter.mp hA).2, (Finset.mem_filter.mp hB).2⟩
      have hcards : A.card + B.card = k := by
        rw [← Finset.card_union_of_disjoint hAB_disj, hAB_union]
        exact (mem_matchingSet.mp hM).2.1
      have hA_M : A ∈ matchingSet G A.card := by
        rw [mem_matchingSet]
        refine ⟨fun e he => (mem_matchingSet.mp hM).1 e (Finset.mem_filter.mp he).1, rfl, ?_⟩
        intro e₁ h1 e₂ h2 hne
        exact (mem_matchingSet.mp hM).2.2 e₁ (Finset.mem_filter.mp h1).1
          e₂ (Finset.mem_filter.mp h2).1 hne
      have hB_M : B ∈ matchingSet G (k - A.card) := by
        rw [mem_matchingSet]
        refine ⟨fun e he => (mem_matchingSet.mp hM).1 e (Finset.mem_filter.mp he).1, by omega, ?_⟩
        intro e₁ h1 e₂ h2 hne
        exact (mem_matchingSet.mp hM).2.2 e₁ (Finset.mem_filter.mp h1).1
          e₂ (Finset.mem_filter.mp h2).1 hne
      refine ⟨A.card, by omega, ?_⟩
      by_cases hBcov : ∃ e ∈ B, w ∈ e
      · right
        refine Finset.mem_image.mpr ⟨(A, B), Finset.mem_product.mpr ⟨?_, ?_⟩, hAB_union⟩
        · rw [Finset.mem_filter]
          refine ⟨hA_M, fun e he x hx => ⟨(Finset.mem_filter.mp he).2 x hx, fun hxw => ?_⟩⟩
          subst hxw
          obtain ⟨eB, heB, hweB⟩ := hBcov
          have hne : e ≠ eB := fun hEq =>
            Finset.disjoint_left.mp hAB_disj he (hEq ▸ heB)
          exact (mem_matchingSet.mp hM).2.2 e (Finset.mem_filter.mp he).1
            eB (Finset.mem_filter.mp heB).1 hne x ⟨hx, hweB⟩
        · rw [Finset.mem_filter]
          exact ⟨Finset.mem_filter.mpr ⟨hB_M, fun e he => (Finset.mem_filter.mp he).2⟩, hBcov⟩
      · left
        refine Finset.mem_image.mpr ⟨(A, B), Finset.mem_product.mpr ⟨?_, ?_⟩, hAB_union⟩
        · exact Finset.mem_filter.mpr ⟨hA_M, fun e he => (Finset.mem_filter.mp he).2⟩
        · rw [Finset.mem_filter]
          refine ⟨hB_M, fun e he x hx => ⟨(Finset.mem_filter.mp he).2 x hx, fun hxw => ?_⟩⟩
          exact hBcov ⟨e, he, hxw ▸ hx⟩
    · rintro ⟨a, ha, h1 | h2⟩
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h1
        exact (hunion_mem (Nat.add_sub_of_le (Nat.lt_succ_iff.mp ha))
          (Or.inl (Finset.mem_product.mp hp))).1
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h2
        exact (hunion_mem (Nat.add_sub_of_le (Nat.lt_succ_iff.mp ha))
          (Or.inr (Finset.mem_product.mp hp))).1
  rw [matchingCount_eq_card, hdecomp, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.card_union_of_disjoint (hdisj12 a ha), hpart1_card a ha, hpart2_card a ha]
  · intro a₁ h1 a₂ h2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro M hm1 hm2
    have hcard_S : ∀ {a : ℕ}, a < k + 1 → M ∈ part1 a ∪ part2 a →
        (M.filter (fun e => ∀ x ∈ e, x ∈ S)).card = a := by
      intro a ha hmem
      rcases Finset.mem_union.mp hmem with h1' | h2'
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h1'
        have hr := hunion_mem (Nat.add_sub_of_le (Nat.lt_succ_iff.mp ha))
          (Or.inl (Finset.mem_product.mp hp))
        rw [hr.2.1]
        exact (mem_matchingSet.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).1).2.1
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h2'
        have hr := hunion_mem (Nat.add_sub_of_le (Nat.lt_succ_iff.mp ha))
          (Or.inr (Finset.mem_product.mp hp))
        rw [hr.2.1]
        exact (mem_matchingSet.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).1).2.1
    have hc1 := hcard_S (Finset.mem_range.mp h1) hm1
    have hc2 := hcard_S (Finset.mem_range.mp h2) hm2
    exact hne (hc1.symm.trans hc2)

end ZigzagTriangulationMatchings
