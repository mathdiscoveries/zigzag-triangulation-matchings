/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZigzagTriangulationMatchings
public import ZigzagTriangulationMatchings.Matching
public import ZigzagTriangulationMatchings.Zigzag
public import ZigzagTriangulationMatchings.Polygon

/-!
# Axiom Verification for `ZigzagTriangulationMatchings`

Standalone `#print axioms` audit covering 42 public theorems and lemmas across
`Main.lean` (all 5 compared theorems in `comparator.json`), `Matching.lean` (11),
`Zigzag.lean` (15), and `Polygon.lean` (11).
All declarations rely only on the standard Lean 4 kernel axioms
`{propext, Classical.choice, Quot.sound}` (`0 sorry`, `0 native_decide`).
-/

-- Compared theorems (5)
#print axioms ZigzagTriangulationMatchings.zigzag_is_triangulation
#print axioms ZigzagTriangulationMatchings.zigzag_matchingCount_bound
#print axioms ZigzagTriangulationMatchings.zigzag_matchingCount_eq_iff
#print axioms ZigzagTriangulationMatchings.zigzag_matchingCount_recurrence
#print axioms ZigzagTriangulationMatchings.zigzag_delete_internal_lt

-- Matching toolkit (11)
#print axioms ZigzagTriangulationMatchings.matchingCount_eq_card
#print axioms ZigzagTriangulationMatchings.mem_matchingSet
#print axioms ZigzagTriangulationMatchings.matchingCount_zero
#print axioms ZigzagTriangulationMatchings.matchingCount_one
#print axioms ZigzagTriangulationMatchings.matchingCount_mono
#print axioms ZigzagTriangulationMatchings.matchingCount_lt_of_witness
#print axioms ZigzagTriangulationMatchings.matchingCount_congr
#print axioms ZigzagTriangulationMatchings.matchingCount_induce_mono
#print axioms ZigzagTriangulationMatchings.matchingCount_split_vertex
#print axioms ZigzagTriangulationMatchings.matchingCount_split_deg1
#print axioms ZigzagTriangulationMatchings.matchingCount_cut_vertex

-- Benchmark zigzag module (15)
#print axioms ZigzagTriangulationMatchings.zigzagTriang_boundary
#print axioms ZigzagTriangulationMatchings.zigzagTriang_nonCrossing
#print axioms ZigzagTriangulationMatchings.zigzagTriang_maximal
#print axioms ZigzagTriangulationMatchings.zigzagTriang_isPolygonTriangulation
#print axioms ZigzagTriangulationMatchings.zigzag_is_triangulation_aux
#print axioms ZigzagTriangulationMatchings.zigzag_matchingCount_recurrence_aux
#print axioms ZigzagTriangulationMatchings.matchingCount_le_card_zero
#print axioms ZigzagTriangulationMatchings.zigM_eq_matchingCount
#print axioms ZigzagTriangulationMatchings.zigM_mono
#print axioms ZigzagTriangulationMatchings.zigD_nonneg_and_pos
#print axioms ZigzagTriangulationMatchings.two_convC_le
#print axioms ZigzagTriangulationMatchings.two_convC_lt
#print axioms ZigzagTriangulationMatchings.zigzag_exists_matching_with_step2
#print axioms ZigzagTriangulationMatchings.zigzag_delete_internal_lt_aux
#print axioms ZigzagTriangulationMatchings.zigzagGraph_end_of_deg_le_two

-- Polygon combinatorics module (11)
#print axioms ZigzagTriangulationMatchings.isNonCrossing_comap_strictMono
#print axioms ZigzagTriangulationMatchings.isPolygonTriangulation_comap_finRot
#print axioms ZigzagTriangulationMatchings.isPolygonTriangulation_comap_finRev
#print axioms ZigzagTriangulationMatchings.nonCrossing_exists_triangulation
#print axioms ZigzagTriangulationMatchings.matchingCount_induce_le_zigM
#print axioms ZigzagTriangulationMatchings.triangulation_adj_or_crosses
#print axioms ZigzagTriangulationMatchings.triangulation_chord_split
#print axioms ZigzagTriangulationMatchings.triangulation_exists_interior_ear
#print axioms ZigzagTriangulationMatchings.triangulation_exists_rot_ear
#print axioms ZigzagTriangulationMatchings.triangulation_iso_zigzag_of_le_five
#print axioms ZigzagTriangulationMatchings.triangulation_delete_non_ear_cut
