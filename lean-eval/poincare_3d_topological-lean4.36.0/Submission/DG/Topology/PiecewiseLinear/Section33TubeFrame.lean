-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/FineSimplexTriangulation.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section33TubeFrame.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.CellMapTriangulation
import Submission.DG.Topology.PiecewiseLinear.DualCells
import Submission.DG.Topology.PiecewiseLinear.GeneralPosition
import Submission.DG.Topology.PiecewiseLinear.SimplexBoundary
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.HeineCantor
import Submission.DG.Topology.PiecewiseLinear.SubdivisionEndPoints
import Submission.DG.Topology.PiecewiseLinear.TubeOfGraphDualCells

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/FineSimplexTriangulation.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
theorem exists_simplex_subdivision_graphDualCell_diam_lt [FiniteDimensional ℝ E] {n : ℕ}
    (hn : Module.finrank ℝ E = n + 1) (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    {N : ℕ} (hcard : ∀ s ∈ L.faces, s.card ≤ N) {ε : ℝ} (hε : 0 < ε) :
    ∃ T L' : Geometry.SimplicialComplex ℝ E, T.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary (n + 1) T ∧ IsSubdivision L' L ∧
      L'.faces ⊆ T.faces ∧ L.space ⊆ interior T.space ∧ (∀ s ∈ L'.faces, s.card ≤ N) ∧
      ∀ v, Metric.diam (graphDualCell T L' v).space < ε := by
  classical
  obtain ⟨Δ, hΔ, hΔcard, hLΔ⟩ := exists_affineIndependent_openSimplex_superset (n + 1) hn
    (SimplicialComplex.isCompact_geometricSpace L).isBounded
  let _ : Finite (simplexComplex Δ hΔ).faces := (simplexComplex_faces_finite Δ hΔ).to_subtype
  have hΔsp : (simplexComplex Δ hΔ).space = convexHull ℝ (Δ : Set E) :=
    simplexComplex_space Δ hΔ (Finset.card_pos.mp (by omega))
  obtain ⟨L₀, T₀, -, hT₀fin, hL₀, hT₀, hmap, -⟩ := exists_isSubdivision_affineMap L
    (simplexComplex Δ hΔ) (AffineMap.id ℝ E) fun x hx => by
      rw [hΔsp]
      exact openSimplex_subset_convexHull Δ (hLΔ hx)
  let _ : Finite T₀.faces := hT₀fin.to_subtype
  have hL₀T₀ : L₀.faces ⊆ T₀.faces := fun s hs => by simpa using hmap s hs
  obtain ⟨T, L', hT, hL', hTfin, hL'T, hcard', hdiam⟩ :=
    exists_isSubdivision_graphDualCell_diam_lt T₀ L₀ hL₀T₀ (fun s hs => hL₀.card_le hcard hs) hε
  let _ : Finite T.faces := hTfin.to_subtype
  have hTsp : T.space = convexHull ℝ (Δ : Set E) := by
    rw [hT.space_eq, hT₀.space_eq, hΔsp]
  refine ⟨T, L', hTfin, ?_, hL'.trans hL₀, hL'T, ?_, hcard', hdiam⟩
  · apply IsPLBall.isCombinatorialManifoldWithBoundary
    rw [hTsp]
    exact isPLBall_convexHull_of_affineIndependent Δ hΔ hΔcard
  · rw [hTsp, interior_convexHull_eq_openSimplex hΔ (by rw [hΔcard, hn])]
    exact hLΔ

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/FineSimplexTriangulation.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section33TubeFrame.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

section Leaves

variable {K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))}
  {N N' : Set (EuclideanSpace ℝ (Fin 3))}
  {C Cpp : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3))}
  {D Dbd Ec Eint Ebd : Finset (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3))}
  {h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {XK : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))}
  {AK : EuclideanSpace ℝ (Fin 3) → Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))}

open Classical in
theorem exists_section33TubeFrame
    (L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite L.faces]
    (hdim : ∀ s ∈ L.faces, s.card ≤ 2) (hedge : ∃ e ∈ L.faces, e.card = 2)
    (hend : ∀ v : L.vertices, ((SimplicialComplex.edgeGraph L).neighborSet v).ncard ≠ 1)
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U) (hLU : L.space ⊆ U)
    (hh : Topology.IsEmbedding (U.domRestrict h)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (T L' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
      (C : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3)))
      (D Dbd : Finset (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3))),
      T.faces.Finite ∧ IsSubdivision L' L ∧ L'.faces ⊆ T.faces ∧
      IsCombinatorialManifoldWithBoundary 3 T ∧
      IsCombinatorialManifoldWithBoundary 3 (derivedNeighborhood T L') ∧
      (derivedNeighborhood T L').space ⊆ U ∧
      (∀ v : L'.vertices, ((SimplicialComplex.edgeGraph L').neighborSet v).ncard ≠ 1) ∧
      IsTube L' (derivedNeighborhood T L').space C D Dbd h
        (h '' (derivedNeighborhood T L').space) ∧
      (∀ v ∈ L'.vertices, C v = (graphDualCell T L' v).space) ∧
      ∀ v ∈ L'.vertices, ∀ x ∈ C v, ∀ y ∈ C v, dist (h x) (h y) < ε / 4 := by
  have hLc : IsCompact L.space := SimplicialComplex.isCompact_geometricSpace L
  obtain ⟨δ, hδ, hthick⟩ := hLc.exists_cthickening_subset_open hU hLU
  have hcont : ContinuousOn h (Metric.cthickening δ L.space) :=
    (continuousOn_iff_continuous_domRestrict.mpr hh.continuous).mono hthick
  obtain ⟨η, hη, hunif⟩ := Metric.uniformContinuousOn_iff.mp
    ((hLc.cthickening (r := δ)).uniformContinuousOn_of_continuous hcont) (ε / 4) (by positivity)
  obtain ⟨T, L', hTfin, hT, hL', hL'T, hLint, hcard', hdiam⟩ :=
    exists_simplex_subdivision_graphDualCell_diam_lt (n := 2) finrank_euclideanSpace_fin L hdim
      (lt_min hδ hη)
  let _ : Finite T.faces := hTfin.to_subtype
  let _ : Finite L'.faces := (hTfin.subset hL'T).to_subtype
  have hvL : ∀ v ∈ L'.vertices, v ∈ L.space := fun v hv => by
    rw [← hL'.space_eq]
    exact L'.convexHull_subset_space hv (subset_convexHull ℝ _ (by simp))
  have hsmall : ∀ v ∈ L'.vertices, ∀ x ∈ (graphDualCell T L' v).space,
      ∀ y ∈ (graphDualCell T L' v).space, x ∈ Metric.cthickening δ L.space ∧ dist x y < η := by
    intro v hv x hx y hy
    let _ : Finite (graphDualCell T L' v).faces := (graphDualCell_faces_finite T L' v).to_subtype
    have hbdd := (SimplicialComplex.isCompact_geometricSpace (graphDualCell T L' v)).isBounded
    have hvC := mem_graphDualCell_space_of_singleton_mem T L' hL'T hv
    have hxv := (Metric.dist_le_diam_of_mem hbdd hx hvC).trans_lt (hdiam v)
    exact ⟨Metric.mem_cthickening_of_dist_le x v δ L.space (hvL v hv)
        (hxv.le.trans (min_le_left _ _)),
      (Metric.dist_le_diam_of_mem hbdd hx hy).trans_lt ((hdiam v).trans_le (min_le_right _ _))⟩
  have hNU : (⋃ v ∈ L'.vertices, (graphDualCell T L' v).space) ⊆ U :=
    iUnion₂_subset fun v hv x hx => hthick (hsmall v hv x hx x hx).1
  have hh' : IsEmbedding ((⋃ v ∈ L'.vertices, (graphDualCell T L' v).space).domRestrict h) :=
    hh.comp (IsEmbedding.inclusion hNU)
  obtain ⟨C, D, Dbd, htube, hCpin⟩ :
      ∃ (C : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3)))
        (D Dbd : Finset (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3))),
      IsTube L' (⋃ v ∈ L'.vertices, (graphDualCell T L' v).space) C D Dbd h
        (h '' ⋃ v ∈ L'.vertices, (graphDualCell T L' v).space) ∧
      ∀ v ∈ L'.vertices, C v = (graphDualCell T L' v).space :=
    ⟨_, _, _, (isTube_graphDualCell hTfin hT hL'T hcard'
      (hL'.exists_mem_faces_card_eq_two hdim hedge) fun v hv => hLint (hvL v hv)).of_isEmbedding
        hh', fun v _ => rfl⟩
  have hNeq : ∀ inst : DecidableEq (EuclideanSpace ℝ (Fin 3)),
      (@derivedNeighborhood _ _ _ inst T L').space =
        ⋃ v ∈ L'.vertices, (graphDualCell T L' v).space := by
    intro inst
    obtain rfl : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
    exact (iUnion_graphDualCell_space T L' hL'T).symm
  have hNman : ∀ inst : DecidableEq (EuclideanSpace ℝ (Fin 3)),
      IsCombinatorialManifoldWithBoundary 3 (@derivedNeighborhood _ _ _ inst T L') := by
    intro inst
    obtain rfl : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
    exact hT.derivedNeighborhood L'
  refine ⟨T, L', C, D, Dbd, hTfin, hL', hL'T, hT, hNman _, ?_,
    hL'.edgeGraph_neighborSet_ncard_ne_one hdim hend, ?_, hCpin, ?_⟩
  · rw [hNeq]
    exact hNU
  · rw [hNeq]
    exact htube
  · intro v hv x hx y hy
    rw [hCpin v hv] at hx hy
    exact hunif x (hsmall v hv x hx y hy).1 y (hsmall v hv y hy x hx).1 (hsmall v hv x hx y hy).2

end Leaves

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section33TubeFrame.lean ======
