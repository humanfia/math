import Submission.RelativeSurfaceTriangulation

/-!
# Topology of an ambient C¹ bordered disk

This file isolates the topological use of the supplied closed-disk homeomorphism.  In
particular, no conformal or differentiable regularity is attributed to that homeomorphism.
-/

open LeanEval.Geometry
open LeanEval.Topology.ClassificationOfSurfaces
open scoped Manifold Topology

namespace Submission.BorderedDiskUniformization

open Set
open ComplexCoordinateDisk

noncomputable section

/-- The intrinsic boundary stratum of a manifold with boundary is invariant under an arbitrary
homeomorphism.  This uses only invariance of domain, not differentiability of the homeomorphism. -/
theorem homeomorph_isBoundaryPoint_iff
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners 𝕜 E H)
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [ChartedSpace H N]
    [InvarianceOfDomain.HasInvarianceOfDomain E]
    (e : M ≃ₜ N) (x : M) :
    I.IsBoundaryPoint x ↔ I.IsBoundaryPoint (e x) := by
  let c : OpenPartialHomeomorph M H := chartAt H x
  let d : OpenPartialHomeomorph N H := e.symm.transOpenPartialHomeomorph c
  have hxc : x ∈ c.source := ChartedSpace.mem_chart_source x
  have hexd : e x ∈ d.source := by
    change e.symm (e x) ∈ c.source
    simpa only [e.symm_apply_apply] using hxc
  rw [InvarianceOfDomain.isBoundaryPoint_iff_any_chart I hxc,
    InvarianceOfDomain.isBoundaryPoint_iff_any_chart I hexd]
  simp [c, d]

/-- The ordinary closed unit disk, viewed as one of the coordinate disks used by the ambient
half-plane-atlas construction. -/
def unitCoordinateDisk : ComplexCoordinateDisk ℂ where
  center := 0
  radius := 1
  radius_pos := zero_lt_one
  closedBall_subset_target := by
    rw [chartAt_self_eq]
    exact subset_univ _

@[simp] theorem unitCoordinateDisk_carrier :
    unitCoordinateDisk.carrier = Metric.closedBall (0 : ℂ) 1 := by
  ext z
  simp [unitCoordinateDisk, ComplexCoordinateDisk.carrier, chartAt_self_eq]

@[simp] theorem unitCoordinateDisk_openCarrier :
    unitCoordinateDisk.openCarrier = Metric.ball (0 : ℂ) 1 := by
  ext z
  simp [unitCoordinateDisk, ComplexCoordinateDisk.openCarrier, chartAt_self_eq]

/-- The canonical ambient half-plane atlas on the closed unit disk. -/
def unitDiskHalfPlaneAtlas :
    AmbientC1HalfPlaneAtlas ℂ (Metric.closedBall (0 : ℂ) 1) := by
  rw [← unitCoordinateDisk_carrier]
  exact AmbientC1CompactSurface.halfPlaneAtlas {
    carrier := unitCoordinateDisk.carrier
    isCompact_carrier := unitCoordinateDisk.isCompact_carrier
    isConnected_carrier := unitCoordinateDisk.isConnected_carrier
    closure_interior_carrier := by
      rw [unitCoordinateDisk.interior_carrier_eq]
      simpa only [unitCoordinateDisk_openCarrier, unitCoordinateDisk_carrier] using
        (closure_ball (0 : ℂ) one_ne_zero)
    exists_ambient_halfPlane_model := by
      intro p hp
      rw [unitCoordinateDisk.frontier_carrier_eq] at hp
      obtain ⟨t, _ht, htp⟩ :=
        unitCoordinateDisk.boundaryCarrier_subset_circleMap_image_Icc hp
      exact ⟨unitCoordinateDisk.ambientC1SingleBoundaryChart t,
        by
          rw [← htp]
          exact unitCoordinateDisk.circleMap_mem_ambientC1SingleBoundaryChart_source t,
        unitCoordinateDisk.ambientC1SingleBoundaryChart_isImage_carrier t⟩ }

/-- Every closed-disk homeomorphism supplied in the theorem carries the ambient interior of the
bordered carrier to the ordinary open unit disk. -/
theorem mem_interior_iff_image_mem_unitBall
    {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold mℂ 1 X]
    (K : AmbientC1CompactSurface X)
    (H : K.carrier ≃ₜ Metric.closedBall (0 : ℂ) 1)
    (x : K.carrier) :
    x.1 ∈ interior K.carrier ↔ (H x).1 ∈ Metric.ball (0 : ℂ) 1 := by
  let AK := K.halfPlaneAtlas
  let AD := unitDiskHalfPlaneAtlas
  let _ : ChartedSpace (EuclideanHalfSpace 2) K.carrier := AK.chartedSpace
  let _ : ChartedSpace (EuclideanHalfSpace 2) (Metric.closedBall (0 : ℂ) 1) :=
    AD.chartedSpace
  have hKBoundary :
      (modelWithCornersEuclideanHalfSpace 2).IsBoundaryPoint x ↔
        x.1 ∈ frontier K.carrier := by
    exact Submission.BoundaryRegularTriangulation.AmbientC1HalfPlaneAtlas.isBoundaryPoint_iff_ambient_frontier
      AK x
  have hDBoundary :
      (modelWithCornersEuclideanHalfSpace 2).IsBoundaryPoint (H x) ↔
        (H x).1 ∈ frontier (Metric.closedBall (0 : ℂ) 1) := by
    exact Submission.BoundaryRegularTriangulation.AmbientC1HalfPlaneAtlas.isBoundaryPoint_iff_ambient_frontier
      AD (H x)
  rw [mem_interior_iff_notMem_frontier x.2]
  rw [← hKBoundary]
  rw [homeomorph_isBoundaryPoint_iff (modelWithCornersEuclideanHalfSpace 2) H x]
  rw [hDBoundary]
  rw [← mem_interior_iff_notMem_frontier (H x).2]
  rw [interior_closedBall (0 : ℂ) one_ne_zero]

/-- Restriction of the supplied closed-disk homeomorphism to the two ambient interiors. -/
noncomputable def interiorHomeomorph
    {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold mℂ 1 X]
    (K : AmbientC1CompactSurface X)
    (H : K.carrier ≃ₜ Metric.closedBall (0 : ℂ) 1) :
    interior K.carrier ≃ₜ Metric.ball (0 : ℂ) 1 where
  toFun x :=
    ⟨(H ⟨x.1, interior_subset x.2⟩).1,
      (mem_interior_iff_image_mem_unitBall K H
        ⟨x.1, interior_subset x.2⟩).mp x.2⟩
  invFun z := by
    let z' : Metric.closedBall (0 : ℂ) 1 :=
      ⟨z.1, Metric.ball_subset_closedBall z.2⟩
    let x := H.symm z'
    exact ⟨x.1, (mem_interior_iff_image_mem_unitBall K H x).mpr (by
      rw [show H x = z' by exact H.apply_symm_apply z']
      exact z.2)⟩
  left_inv x := by
    apply Subtype.ext
    change (H.symm (H ⟨x.1, interior_subset x.2⟩)).1 = x.1
    exact congrArg Subtype.val (H.symm_apply_apply ⟨x.1, interior_subset x.2⟩)
  right_inv z := by
    apply Subtype.ext
    let z' : Metric.closedBall (0 : ℂ) 1 :=
      ⟨z.1, Metric.ball_subset_closedBall z.2⟩
    change (H (H.symm z')).1 = z.1
    exact congrArg Subtype.val (H.apply_symm_apply z')
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp
      (H.continuous.comp (Continuous.subtype_mk continuous_subtype_val _))
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp
      (H.symm.continuous.comp (Continuous.subtype_mk continuous_subtype_val _))

/-- A compact carrier homeomorphic to the closed unit disk has nonempty ambient frontier. -/
theorem frontier_carrier_nonempty_of_closedDisk_homeomorph
    {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold mℂ 1 X]
    (K : AmbientC1CompactSurface X)
    (H : K.carrier ≃ₜ Metric.closedBall (0 : ℂ) 1) :
    (frontier K.carrier).Nonempty := by
  let z : Metric.closedBall (0 : ℂ) 1 := ⟨1, by
    rw [Metric.mem_closedBall]
    norm_num⟩
  let x : K.carrier := H.symm z
  refine ⟨x.1, ?_⟩
  rw [frontier, K.isCompact_carrier.isClosed.closure_eq]
  refine ⟨x.2, ?_⟩
  intro hxInterior
  have hzBall := (mem_interior_iff_image_mem_unitBall K H x).mp hxInterior
  rw [show H x = z by exact H.apply_symm_apply z] at hzBall
  change (1 : ℂ) ∈ Metric.ball 0 1 at hzBall
  rw [Metric.mem_ball] at hzBall
  norm_num at hzBall

end

end Submission.BorderedDiskUniformization
