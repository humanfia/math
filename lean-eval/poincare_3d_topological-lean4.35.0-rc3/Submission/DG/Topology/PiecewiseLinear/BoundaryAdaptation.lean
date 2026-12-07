-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/NormalCellProperness.lean, DifferentialGeometry/Topology/PiecewiseLinear/BoundaryAdaptation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.DiskCrosscut
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.BoundaryCrossing
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.ProjectedCellInDouble
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.CrossSeamResolvedCell
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.ProjectedBoundaryHalfSpace

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/NormalCellProperness.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

namespace NormalSingularCellData

universe u

variable {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  {D : SingularTwoCell X} {BdM B : Set X}

theorem preimage_boundary_eq_frontier (hD : NormalSingularCellData D BdM B) :
    D.domain ∩ D ⁻¹' BdM = frontier D.domain := by
  apply Subset.antisymm
  · rintro x ⟨hx, hxb⟩
    have hrange : D x ∈ Set.range D.boundary := by
      rw [← hD.image_inter_boundary]
      exact ⟨⟨x, hx, rfl⟩, hxb⟩
    obtain ⟨z, hz⟩ := hrange
    have hzx : D (z : EuclideanSpace ℝ (Fin 2)) = D x := by simpa using hz
    by_cases hxz : x = (z : EuclideanSpace ℝ (Fin 2))
    · rw [hxz]
      exact z.2
    · have hdouble : D x ∈ doublePointSet D D.domain :=
        ⟨x, hx, (z : EuclideanSpace ℝ (Fin 2)),
          D.frontier_subset_domain z.2, hxz, rfl, hzx⟩
      obtain ⟨e, -, hye, N, hcross⟩ :=
        hD.exists_boundary_crossing_chart ⟨hdouble, hxb⟩
      exact hD.fiber_subset_frontier_of_boundary_crossing hye hcross ⟨hx, rfl⟩
  · intro z hz
    have hrange : D z ∈ Set.range D.boundary := ⟨⟨z, hz⟩, rfl⟩
    rw [← hD.image_inter_boundary] at hrange
    exact ⟨D.frontier_subset_domain hz, hrange.2⟩

theorem image_interior_subset_or_subset (hD : NormalSingularCellData D BdM B)
    {W₁ W₂ : Set X} (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂)
    (hcover : BdMᶜ = W₁ ∪ W₂) (hdisjoint : Disjoint W₁ W₂) :
    D '' interior D.domain ⊆ W₁ ∨ D '' interior D.domain ⊆ W₂ := by
  have hsub : D '' interior D.domain ⊆ W₁ ∪ W₂ := by
    rintro _ ⟨x, hx, rfl⟩
    rw [← hcover, Set.mem_compl_iff]
    intro hxb
    have hfrontier : x ∈ frontier D.domain := by
      rw [← hD.preimage_boundary_eq_frontier]
      exact ⟨interior_subset hx, hxb⟩
    exact (mem_frontier_iff_notMem_interior (interior_subset hx)).mp hfrontier hx
  have hconn : IsPreconnected (D '' interior D.domain) :=
    D.isPLBall_domain.isConnected_interior.isPreconnected.image D
      (D.continuousOn.mono interior_subset)
  exact hconn.subset_or_subset hW₁ hW₂ hdisjoint hsub

end NormalSingularCellData

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/NormalCellProperness.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/BoundaryAdaptation.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

def IsPLHalfSpacePairAt {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (W H : Set M) (z : M) : Prop :=
  ∃ (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ),
    e ∈ (plGroupoid 3).maximalAtlas M ∧ ℓ ≠ 0 ∧ z ∈ e.source ∧
      (∀ y ∈ e.source, y ∈ W ↔ 0 ≤ ℓ (e y)) ∧
      ∀ y ∈ e.source, y ∈ H ↔ ℓ (e y) = 0

def IsPLBoundarySide {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (D : SingularTwoCell M) (W BdM : Set M) : Prop :=
  D '' D.domain ⊆ W ∧
    IsClosed W ∧
    IsClosed BdM ∧
    D '' (D.domain \ frontier D.domain) ⊆ interior W ∧
    ∀ z ∈ D '' frontier D.domain, IsPLHalfSpacePairAt W BdM z

theorem IsPLBoundarySide.image_sdiff_frontier_subset_interior_sdiff {M : Type u}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {D : SingularTwoCell M} {W BdM : Set M} (hside : IsPLBoundarySide D W BdM)
    (hproper : D.domain ∩ ⇑D ⁻¹' BdM = frontier D.domain) :
    D '' (D.domain \ frontier D.domain) ⊆ interior (W \ BdM) := by
  obtain ⟨-, -, hBd, hint, -⟩ := hside
  have hsub : interior W ∩ BdMᶜ ⊆ interior (W \ BdM) := by
    rw [Set.sdiff_eq, interior_inter, hBd.isOpen_compl.interior_eq]
  rintro _ ⟨x, hx, rfl⟩
  refine hsub ⟨hint ⟨x, hx, rfl⟩, fun hmem => hx.2 ?_⟩
  rw [← hproper]
  exact ⟨hx.1, hmem⟩

def IsPLBoundaryTubeProducer (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] : Prop :=
  ∀ (D : SingularTwoCell M) (BdM B W : Set M)
    (hD : NormalSingularCellData D BdM B)
    (c : hD.singularSet.Branch), hD.singularSet.IsBoundaryBranch c →
    IsPLBoundarySide D W BdM →
    (∀ z ∈ Set.range D.boundary, B ∈ 𝓝[BdM] z) →
    ∃ (U : Set M) (T : CrossSeamTubeData hD c U),
      Nonempty (PLSeamTubeChart M T.chart) ∧
        T.chart '' spliceCylinder ⊆ W ∧
        T.chart '' spliceCylinder ∩ BdM = T.chart '' spliceEndDisks ∧
        ∀ z ∈ T.chart '' spliceEndDisks, B ∈ 𝓝[BdM] z

open Classical in
theorem isPLBoundarySide_double
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) :
    letI := combinatorialChartedSpace (double 3 K)
      (isCombinatorialManifold_double_succ_succ K hK)
    let ι := simplicialMap K (glueEmbed₂ (boundaryComplex 3 K) id)
    let C := ((↑) : (double 3 K).space → E × E × ℝ) ⁻¹' (ι '' K.space)
    let Bd := ((↑) : (double 3 K).space → E × E × ℝ) ⁻¹'
      (ι '' (boundaryComplex 3 K).space)
    ∀ {D : SingularTwoCell (double 3 K).space},
      MapsTo D D.domain C →
      D.domain ∩ D ⁻¹' Bd = frontier D.domain →
      IsPLBoundarySide D C Bd := by
  classical
  let _ := combinatorialChartedSpace (double 3 K)
    (isCombinatorialManifold_double_succ_succ K hK)
  let ι := simplicialMap K (glueEmbed₂ (boundaryComplex 3 K) id)
  let C := ((↑) : (double 3 K).space → E × E × ℝ) ⁻¹' (ι '' K.space)
  let Bd := ((↑) : (double 3 K).space → E × E × ℝ) ⁻¹'
    (ι '' (boundaryComplex 3 K).space)
  change ∀ {D : SingularTwoCell (double 3 K).space},
    MapsTo D D.domain C →
    D.domain ∩ D ⁻¹' Bd = frontier D.domain →
    IsPLBoundarySide D C Bd
  intro D hmap hproper
  obtain ⟨x₀, hx₀⟩ := D.isPLBall_domain.nonempty
  have hDx₀ := hmap hx₀
  change (D x₀ : E × E × ℝ) ∈ ι '' K.space at hDx₀
  obtain ⟨y₀, hy₀, -⟩ := hDx₀
  let p : K.space := ⟨y₀, hy₀⟩
  have hC : C = ((↑) : (double 3 K).space → E × E × ℝ) ⁻¹'
      (glued₂ K (boundaryComplex 3 K) id).space := by
    rw [glued₂_space]
  let _ : Finite (glued₂ K (boundaryComplex 3 K) id).faces :=
    (glued₂_faces_finite K (boundaryComplex 3 K) id).to_subtype
  have hclosed : IsClosed C := by
    rw [hC]
    exact (isPolyhedron_space (glued₂ K (boundaryComplex 3 K) id)).isClosed.preimage
      continuous_subtype_val
  have hfront : frontier C = Bd := by
    rw [hC]
    exact frontier_preimage_glued₂_space_in_double K hK
  have hinterior : interior C = C \ Bd := by
    rw [← self_sdiff_frontier C, hfront]
  have hBdclosed : IsClosed Bd := by
    rw [← hfront]
    exact isClosed_frontier
  refine ⟨image_subset_iff.mpr hmap, hclosed, hBdclosed, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [hinterior]
    refine ⟨hmap hx.1, ?_⟩
    intro hyBd
    have hxfront : x ∈ frontier D.domain := by
      rw [← hproper]
      exact ⟨hx.1, hyBd⟩
    exact hx.2 hxfront
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := hy
    have hyBd : D x ∈ Bd := by
      have hpair : x ∈ D.domain ∩ D ⁻¹' Bd := by
        rw [hproper]
        exact hx
      exact hpair.2
    have hyfront : D x ∈ frontier C := by
      rw [hfront]
      exact hyBd
    obtain ⟨e, ℓ, he, hℓ, hye, hCmem, hBdmem⟩ :=
      exists_halfSpace_chart_glued₂_space_in_double K hK p (D x) hyfront
    refine ⟨e, ℓ, he, hℓ, hye, ?_, ?_⟩
    · exact hCmem
    · intro z hz
      have hBdmem' := hBdmem z hz
      change z ∈ frontier C ↔ ℓ (e z) = 0 at hBdmem'
      rw [hfront] at hBdmem'
      exact hBdmem'

open Classical in
theorem isPLBoundarySide_double_of_normal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) :
    letI := combinatorialChartedSpace (double 3 K)
      (isCombinatorialManifold_double_succ_succ K hK)
    let ι := simplicialMap K (glueEmbed₂ (boundaryComplex 3 K) id)
    let C := ((↑) : (double 3 K).space → E × E × ℝ) ⁻¹' (ι '' K.space)
    let Bd := ((↑) : (double 3 K).space → E × E × ℝ) ⁻¹'
      (ι '' (boundaryComplex 3 K).space)
    ∀ {D : SingularTwoCell (double 3 K).space} {B : Set (double 3 K).space},
      NormalSingularCellData D Bd B → MapsTo D D.domain C →
      IsPLBoundarySide D C Bd := by
  classical
  let _ := combinatorialChartedSpace (double 3 K)
    (isCombinatorialManifold_double_succ_succ K hK)
  let ι := simplicialMap K (glueEmbed₂ (boundaryComplex 3 K) id)
  let C := ((↑) : (double 3 K).space → E × E × ℝ) ⁻¹' (ι '' K.space)
  let Bd := ((↑) : (double 3 K).space → E × E × ℝ) ⁻¹'
    (ι '' (boundaryComplex 3 K).space)
  change ∀ {D : SingularTwoCell (double 3 K).space} {B : Set (double 3 K).space},
    NormalSingularCellData D Bd B → MapsTo D D.domain C →
    IsPLBoundarySide D C Bd
  intro D B hD hmap
  apply isPLBoundarySide_double K hK hmap
  simpa only using hD.preimage_boundary_eq_frontier

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/BoundaryAdaptation.lean ======
