# ZigzagTriangulationMatchings

Pure-kernel Lean 4 (`v4.35.0`) + Mathlib (`v4.35.0`) formalization of sharp per-size matching-count bounds in triangulated convex polygons.

## Main Results (5 Compared Theorems)

1. `ZigzagTriangulationMatchings.zigzag_is_triangulation`: For every `n ≥ 3`, there exists a convex `n`-gon triangulation isomorphic to the zigzag graph `Z_n` (`zigzagGraph n`, the square of the path `P_n`).
2. `ZigzagTriangulationMatchings.zigzag_matchingCount_bound`: For every polygon triangulation `G` on `Fin n` and every `k : ℕ`, `matchingCount G k ≤ matchingCount (zigzagGraph n) k`.
3. `ZigzagTriangulationMatchings.zigzag_matchingCount_eq_iff`: For every `n ≥ 6`, polygon triangulation `G` on `Fin n`, and `k` with `2 ≤ k` and `2 * k < n`, `matchingCount G k = matchingCount (zigzagGraph n) k ↔ Nonempty (G ≃g zigzagGraph n)`.
4. `ZigzagTriangulationMatchings.zigzag_matchingCount_recurrence`: Four-term matching-count recurrence `M_{s+4} = M_{s+3} + x M_{s+2} + x M_{s+1} + x^2 M_s`.
5. `ZigzagTriangulationMatchings.zigzag_delete_internal_lt`: Strict matching drop `m_q(Z_{s+4} - d) < m_q(Z_{s+3})` upon deleting any internal vertex `0 < d < s + 3` for every `1 ≤ q` with `2 * q ≤ s + 3`.

## Structure

- `ZigzagTriangulationMatchings/Defs.lean`: Core definitions (`IsBoundaryEdge`, `IsNonCrossing`, `IsPolygonTriangulation`, `zigzagGraph`, `matchingCount`).
- `ZigzagTriangulationMatchings/Matching.lean`: General finite-graph matching toolkit (monotone, isomorphism-invariant, vertex-splitting, and cut-vertex convolution identities).
- `ZigzagTriangulationMatchings/Zigzag.lean`: Explicit cyclic realization of `Z_n`, computable matching sequence `zigM`, polynomial comparison `zigD ≥ 0` and strict positivity, and internal vertex deletion `(6)`.
- `ZigzagTriangulationMatchings/Polygon.lean`: Cyclic rotations/reflections, non-crossing completion, chord splitting, ear extraction, base orders `n = 3, 4, 5`, Case A cut-vertex split, and ear-gluing isomorphisms.
- `ZigzagTriangulationMatchings/Main.lean`: Combined strong induction (`zigzag_bound_and_eq_aux`) proving the per-size upper bound (`zigzag_matchingCount_bound`) and forward uniqueness implication (`zigzag_matchingCount_eq_iff`, whose reverse direction uses isomorphism invariance `matchingCount_congr` from `Matching.lean`), and assembling all 5 compared theorems by re-exporting attainment (`zigzag_is_triangulation`), the four-term recurrence (`zigzag_matchingCount_recurrence`), and internal vertex deletion (`zigzag_delete_internal_lt`) from `Zigzag.lean` (`0 sorry`, `0 native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}`).
- `ZigzagTriangulationMatchings/Sanity.lean`: Four hypothesis-satisfiability witnesses (for the four hypothesis-bearing compared theorems), one input witness for the hypothesis-free recurrence `zigzag_matchingCount_recurrence`, and 10 calibration tests across all 5 definitions.
- `ZigzagTriangulationMatchings/Verify.lean`: Standalone `#print axioms` audit (42 declarations).

## Prior Work

- **Kexiang Xu and Lihua Wei**, *"On the number of matchings in maximal outerplanar graphs"*, *Comput. Appl. Math.* **45**, Article 274 (2026), `https://doi.org/10.1007/s40314-026-03687-4` — Full 13-page published PDF read (`PR-0086`): proves total Hosoya index maximization by $P_n^2 = Z_n$ (Theorem 3.3) and minimization by the fan $FA_n$ (Theorem 3.5) for $n \ge 9$ via scalar $Z$-identities; does not prove per-size bounds $m_k(G) \le m_k(Z_n)$ or per-$k$ uniqueness; not invoked as an external axiom.
- **Stephan Wagner and Ivan Gutman**, *"Maxima and minima of the Hosoya index and the Merrifield–Simmons index: a survey of results and techniques"*, *Acta Appl. Math.* **112** (2010), 323–346, `https://doi.org/10.1007/s10440-010-9575-5` — Background survey on Hosoya index bounds; paywalled full text unread, not invoked as an external axiom.
- **A. F. Alameddine**, *"Bounds on the Fibonacci Number of a Maximal Outerplanar Graph"*, *Fibonacci Quart.* **36**(3) (1998), 206–210, `https://www.fq.math.ca/Scanned/36-3/alameddine.pdf` — Background on independent-set counts (Merrifield–Simmons index) in maximal outerplanar graphs; full text unread, not invoked as an external axiom.
- **Emeric Deutsch**, *OEIS Entry A101350* (2004), `https://oeis.org/A101350` — Records the triangle $T(n,k)$ of $k$-matchings of the zigzag triangulation $Z_n$ and the generating function $1/(1 - z - tz^2 - tz^3 - t^2z^4)$ (equivalent to `zigzag_matchingCount_recurrence`); full OEIS entry read, proved self-containedly in Lean without external axioms.

## Status & Disclosure

No human mathematician has yet refereed the proof. This formalization was constructed with AI systems. See https://mathdiscoveries.org/results/zigzag-triangulation-matchings.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
