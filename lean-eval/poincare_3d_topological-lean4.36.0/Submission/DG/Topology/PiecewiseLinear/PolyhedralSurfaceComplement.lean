-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/EuclideanPolyhedralManifold.lean, DifferentialGeometry/Topology/PiecewiseLinear/PolyhedralSurfaceComplement.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.PolyhedralManifold
import Submission.DG.Topology.PiecewiseLinear.SurfaceComplement

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/EuclideanPolyhedralManifold.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

open Classical in
theorem PLPieceIn.isPLHomeomorphOn_euclidean {S : Set (EuclideanSpace ℝ (Fin n))}
    (T : PLPieceIn E n (EuclideanSpace ℝ (Fin n)) S) :
    IsPLHomeomorphOn T.map T.complex.space S := by
  refine ⟨T.bijOn, ?_, ?_⟩
  · have h := T.isPiecewiseAffineOn_chart (chartAt (EuclideanSpace ℝ (Fin n)) 0)
      (chart_mem_atlas _ _)
    simpa [chartAt_self_eq] using h
  · have h := T.isPiecewiseAffineOn_chart_symm (chartAt (EuclideanSpace ℝ (Fin n)) 0)
      (chart_mem_atlas _ _)
    simpa [chartAt_self_eq] using h

open Classical in
theorem IsPolyhedralManifold.exists_simplicialComplex {m n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsPolyhedralManifold (n := n) m S) :
    ∃ K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)),
      K.faces.Finite ∧ K.space = S ∧ IsCombinatorialManifold m K := by
  obtain ⟨T, hT⟩ := hS
  let _ : Finite T.piece.complex.faces := T.piece.finite_faces.to_subtype
  have hf := T.piece.isPLHomeomorphOn_euclidean
  have hpoly : IsPolyhedron S := by
    rw [← hf.image_eq]
    exact T.piece.isPolyhedron_space.image_of_isPiecewiseAffineOn hf.isPiecewiseAffineOn
        hf.bijOn.injOn
  obtain ⟨K, hfinite, hspace⟩ := hpoly.exists_simplicialComplex
  let _ : Finite K.faces := hfinite.to_subtype
  refine ⟨K, hfinite, hspace, hT.of_isPLHomeomorphOn (f := T.piece.map) ?_⟩
  rwa [hspace]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/EuclideanPolyhedralManifold.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PolyhedralSurfaceComplement.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPolyhedralManifold.not_isPreconnected_compl
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : IsPolyhedralManifold (n := 3) 2 S)
    (hne : S.Nonempty) : ¬IsPreconnected Sᶜ := by
  obtain ⟨K, hfinite, hspace, hK⟩ := hS.exists_simplicialComplex
  let _ : Finite K.faces := hfinite.to_subtype
  rw [← hspace] at hne ⊢
  exact hK.not_isPreconnected_compl K (by simp) hne

theorem IsPolyhedralManifold.exists_connectedComponentIn_pair_compl
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : IsPolyhedralManifold (n := 3) 2 S)
    (hconn : IsConnected S) :
    ∃ a ∈ Sᶜ, ∃ b ∈ Sᶜ,
      let A := connectedComponentIn Sᶜ a
      let B := connectedComponentIn Sᶜ b
      Disjoint A B ∧ A ∪ B = Sᶜ ∧ closure A ∪ closure B = univ ∧
        closure A ∩ closure B = S ∧ frontier A = S ∧ frontier B = S := by
  obtain ⟨K, hfinite, hspace, hK⟩ := hS.exists_simplicialComplex
  let _ : Finite K.faces := hfinite.to_subtype
  rw [← hspace] at hconn ⊢
  exact hK.exists_connectedComponentIn_pair_compl K (by simp) hconn

theorem IsPolyhedralManifold.isTwoSided
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : IsPolyhedralManifold (n := 3) 2 S)
    (hconn : IsConnected S) : Topology.IsTwoSided S := by
  obtain ⟨K, hfinite, hspace, hK⟩ := hS.exists_simplicialComplex
  let _ : Finite K.faces := hfinite.to_subtype
  rw [← hspace] at hconn ⊢
  exact hK.isTwoSided K (by simp) hconn

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PolyhedralSurfaceComplement.lean ======
