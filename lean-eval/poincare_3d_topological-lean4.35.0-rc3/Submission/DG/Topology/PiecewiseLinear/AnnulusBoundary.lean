-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/CurvePrism.lean, DifferentialGeometry/Topology/PiecewiseLinear/AnnulusBoundary.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.Prism
import Submission.DG.Topology.PiecewiseLinear.FrontierBoundary
import Submission.DG.Topology.PiecewiseLinear.ClosedStarNeighborhood
import Submission.DG.Topology.PiecewiseLinear.ManifoldNeighborhood

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CurvePrism.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem boundaryComplex_space_prism_one [d : DecidableEq (E × ℝ)]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsPLBall 1 K.space) {a b : ℝ} (hab : a < b)
    (A : Geometry.SimplicialComplex ℝ (E × ℝ)) [Finite A.faces]
    (hAspace : A.space = K.space ×ˢ Icc a b) :
    (boundaryComplex 2 A).space =
      K.space ×ˢ {a, b} ∪ (boundaryComplex 1 K).space ×ˢ Icc a b := by
  have hd : d = fun x y => Classical.propDecidable (x = y) := Subsingleton.elim _ _
  subst d
  let _ : DecidableEq (E × ℝ) := Classical.decEq _
  let _ : DecidableEq ℝ := Classical.decEq _
  let _ : DecidableEq (ℝ × ℝ) := Classical.decEq _
  obtain ⟨T, hTfin, hTspace⟩ :=
    (isPLBall_Icc zero_lt_one).isPolyhedron.exists_simplicialComplex
  let _ : Finite T.faces := hTfin.to_subtype
  have hT : IsPLBall 1 T.space := hTspace.symm ▸ isPLBall_Icc zero_lt_one
  obtain ⟨f, hf⟩ := exists_isPLHomeomorphOn_Icc_of_isPLBall_one hK
  have hfT : IsPLHomeomorphOn f T.space K.space := hTspace.symm ▸ hf
  have hprod := isPLBall_two_prod hT (isPLBall_Icc hab)
  obtain ⟨R, hRfin, hRspace⟩ := hprod.isPolyhedron.exists_simplicialComplex
  let _ : Finite R.faces := hRfin.to_subtype
  have hR : IsPLBall 2 R.space := hRspace.symm ▸ hprod
  have hboundary : (boundaryComplex 2 R).space =
      T.space ×ˢ {a, b} ∪ (boundaryComplex 1 T).space ×ˢ Icc a b := by
    rw [← frontier_space_eq_boundaryComplex_space_of_finrank
      (by simp [Module.finrank_prod]) R hR.isCombinatorialManifoldWithBoundary,
      hRspace, frontier_prod_eq, (isPolyhedron_space T).isClosed.closure_eq,
      frontier_Icc hab.le, isClosed_Icc.closure_eq,
      frontier_space_eq_boundaryComplex_space_of_finrank (by simp) T
        hT.isCombinatorialManifoldWithBoundary]
  have hmap : IsPLHomeomorphOn (Prod.map f id) R.space A.space := by
    rw [hRspace, hAspace]
    exact hfT.prodMap (isPLBall_Icc hab).isPolyhedron.isPLHomeomorphOn_id
  rw [boundaryComplex_space_of_isPLHomeomorphOn R A hR.isCombinatorialManifoldWithBoundary hmap,
    hboundary, image_union, prodMap_image_prod, prodMap_image_prod, image_id, image_id,
    hfT.image_eq, ← boundaryComplex_space_of_isPLHomeomorphOn T K
      hT.isCombinatorialManifoldWithBoundary hfT]

theorem IsCombinatorialManifoldWithBoundary.prod_Icc_one
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 1 K) {a b : ℝ} (hab : a < b)
    (R : Geometry.SimplicialComplex ℝ (E × ℝ)) [Finite R.faces]
    (hRspace : R.space = K.space ×ˢ Icc a b) : IsCombinatorialManifoldWithBoundary 2 R := by
  apply isCombinatorialManifoldWithBoundary_of_isPLBall_neighborhoods
  intro p hp
  have hp' : p ∈ K.space ×ˢ Icc a b := hRspace ▸ hp
  obtain ⟨A, hA, hAK, hAnhds⟩ :=
    hK.exists_isPLBall_subset_of_mem_nhdsWithin hp'.1 self_mem_nhdsWithin
  refine ⟨A ×ˢ Icc a b, isPLBall_two_prod hA (isPLBall_Icc hab), ?_, ?_⟩
  · rw [hRspace]
    exact prod_mono (hAK.trans inter_subset_left) Subset.rfl
  · rw [hRspace]
    exact nhdsWithin_prod hAnhds self_mem_nhdsWithin

open Classical in
theorem boundaryComplex_space_prod_Icc_one [d : DecidableEq (E × ℝ)]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 1 K) {a b : ℝ} (hab : a < b)
    (R : Geometry.SimplicialComplex ℝ (E × ℝ)) [Finite R.faces]
    (hRspace : R.space = K.space ×ˢ Icc a b) :
    (boundaryComplex 2 R).space =
      K.space ×ˢ {a, b} ∪ (boundaryComplex 1 K).space ×ˢ Icc a b := by
  have hd : d = fun x y => Classical.propDecidable (x = y) := Subsingleton.elim _ _
  subst d
  let _ : DecidableEq (E × ℝ) := Classical.decEq _
  have hR := hK.prod_Icc_one K hab R hRspace
  have hsub : K.space ×ˢ {a, b} ∪ (boundaryComplex 1 K).space ×ˢ Icc a b ⊆ R.space := by
    rw [hRspace]
    rintro p (⟨hp, ht⟩ | ⟨hp, ht⟩)
    · rcases ht with rfl | rfl
      · exact ⟨hp, le_rfl, hab.le⟩
      · exact ⟨hp, hab.le, le_rfl⟩
    · exact ⟨boundaryComplex_space_subset 1 K hp, ht⟩
  ext p
  by_cases hp : p ∈ R.space
  · have hp' : p ∈ K.space ×ˢ Icc a b := hRspace ▸ hp
    obtain ⟨D, hD, hDK, hDnhds⟩ :=
      hK.exists_isPLBall_subset_of_mem_nhdsWithin hp'.1 self_mem_nhdsWithin
    obtain ⟨A, hAfin, hAspace⟩ := hD.isPolyhedron.exists_simplicialComplex
    let _ : Finite A.faces := hAfin.to_subtype
    have hA : IsPLBall 1 A.space := hAspace.symm ▸ hD
    have hAK : A.space ⊆ K.space := hAspace.subset.trans (hDK.trans inter_subset_left)
    have hAnhds : A.space ∈ 𝓝[K.space] p.1 := hAspace.symm ▸ hDnhds
    have hpA : p.1 ∈ A.space := mem_of_mem_nhdsWithin hp'.1 hAnhds
    have hprod := isPLBall_two_prod hA (isPLBall_Icc hab)
    obtain ⟨Q, hQfin, hQspace⟩ := hprod.isPolyhedron.exists_simplicialComplex
    let _ : Finite Q.faces := hQfin.to_subtype
    have hQ : IsPLBall 2 Q.space := hQspace.symm ▸ hprod
    have hQR : Q.space ⊆ R.space := by
      rw [hQspace, hRspace]
      exact prod_mono hAK Subset.rfl
    have hpQ : p ∈ Q.space := hQspace.symm ▸ ⟨hpA, hp'.2⟩
    have hQnhds : Q.space ∈ 𝓝[R.space] p := by
      rw [hQspace, hRspace]
      exact nhdsWithin_prod hAnhds self_mem_nhdsWithin
    have hloc := mem_boundaryComplex_space_iff_of_space_mem_nhdsWithin R Q hR
      hQ.isCombinatorialManifoldWithBoundary hQR hpQ hQnhds
    have hlocA := mem_boundaryComplex_space_iff_of_space_mem_nhdsWithin K A hK
      hA.isCombinatorialManifoldWithBoundary hAK hpA hAnhds
    rw [← hloc, boundaryComplex_space_prism_one A hA hab Q hQspace]
    simp only [mem_union, mem_prod, hpA, hp'.1, hp'.2, hlocA, true_and, and_true]
  · exact iff_of_false (fun hx => hp (boundaryComplex_space_subset 2 R hx))
      (fun hx => hp (hsub hx))

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CurvePrism.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/AnnulusBoundary.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

open Classical in
theorem IsPLHomeomorphOn.exists_annulus_complex {J : Set E} (hJ : IsPLSphere 1 J)
    {a b : ℝ} (hab : a < b) {W : Set F} {ρ : E × ℝ → F}
    (hρ : IsPLHomeomorphOn ρ (J ×ˢ Icc a b) W) :
    ∃ A : Geometry.SimplicialComplex ℝ F, A.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary 2 A ∧ IsConnected A.space ∧ A.space = W ∧
      (boundaryComplex 2 A).space = ρ '' (J ×ˢ {a, b}) := by
  let _ : DecidableEq (E × ℝ) := Classical.decEq _
  obtain ⟨L, hLfin, hLspace⟩ := hJ.isPolyhedron.exists_simplicialComplex
  let _ : Finite L.faces := hLfin.to_subtype
  have hL : IsCombinatorialManifold 1 L := (hLspace.symm ▸ hJ).isCombinatorialManifold
  have hLbd : (boundaryComplex 1 L).space = ∅ := by
    rw [Geometry.SimplicialComplex.space, hL.boundaryComplex_faces_eq_empty L]
    simp
  obtain ⟨P, hPfin, hPspace⟩ :=
    (hJ.isPolyhedron.prod (isPLBall_Icc hab).isPolyhedron).exists_simplicialComplex
  let _ : Finite P.faces := hPfin.to_subtype
  have hLP : P.space = L.space ×ˢ Icc a b := by rw [hLspace, hPspace]
  have hP := hL.isCombinatorialManifoldWithBoundary.prod_Icc_one L hab P hLP
  have hPbd : (boundaryComplex 2 P).space = J ×ˢ {a, b} := by
    rw [boundaryComplex_space_prod_Icc_one L hL.isCombinatorialManifoldWithBoundary hab P hLP,
      hLbd, empty_prod, union_empty, hLspace]
  have hW : IsPolyhedron W := hρ.image_eq ▸
    (hJ.isPolyhedron.prod (isPLBall_Icc hab).isPolyhedron).image_of_isPiecewiseAffineOn
      hρ.isPiecewiseAffineOn hρ.bijOn.injOn
  obtain ⟨A, hAfin, hAspace⟩ := hW.exists_simplicialComplex
  let _ : Finite A.faces := hAfin.to_subtype
  have hmap : IsPLHomeomorphOn ρ P.space A.space := by
    rw [hPspace, hAspace]
    exact hρ
  have hAc : IsConnected A.space := by
    rw [hAspace, ← hρ.image_eq]
    exact (hJ.isConnected.prod
      ((convex_Icc a b).isConnected ⟨a, le_rfl, hab.le⟩)).image
        _ hρ.isPiecewiseAffineOn.continuousOn
  refine ⟨A, hAfin, hP.of_isPLHomeomorphOn hmap, hAc, hAspace, ?_⟩
  rw [boundaryComplex_space_of_isPLHomeomorphOn P A hP hmap, hPbd]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/AnnulusBoundary.lean ======
