import Submission.BorderedDiskUniformization.GreenProper
import Submission.BorderedDiskUniformization.ProperFiberDegree

set_option linter.style.haveILetI false

/-!
# Degree one for the Green map

The Green map has a single simple zero at its pole.  Proper holomorphic
mapping degree therefore shows that it is a bijection from the bordered
interior to the open unit disk.
-/

open LeanEval.Geometry Set Topology Metric Filter Complex Function
open scoped ContDiff Manifold Topology

namespace Submission.BorderedDiskUniformization

open Submission ComplexCoordinateDisk Rado

noncomputable section

/-- Corestriction to an open submanifold does not change pointwise
smoothness. -/
theorem contMDiffAt_subtypeVal_comp_iff
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners 𝕜 E' H')
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    (U : TopologicalSpace.Opens M') (f : M → U) (n : ℕ∞ω) (x : M) :
    ContMDiffAt I I' n (Subtype.val ∘ f) x ↔ ContMDiffAt I I' n f x := by
  change ChartedSpace.LiftPropWithinAt (ContDiffWithinAtProp I I' n)
      (Subtype.val ∘ f) univ x ↔
    ChartedSpace.LiftPropWithinAt (ContDiffWithinAtProp I I' n) f univ x
  exact ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff ..

/-- The pole, regarded as a point of the bordered interior. -/
def greenCenter
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {K : AmbientC1CompactSurface X} {a : X}
    (D : GreenMapData K a) : interiorOpen K := by
  have hcenter : D.disk.center ∈ interior K.carrier :=
    D.disk_subset (D.disk.openCarrier_subset_carrier D.disk.center_mem_openCarrier)
  exact ⟨a, D.disk_center ▸ hcenter⟩

@[simp] theorem greenCenter_coe
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {K : AmbientC1CompactSurface X} {a : X}
    (D : GreenMapData K a) : (greenCenter D : X) = a := rfl

/-- Zero, regarded as a point of the open unit disk. -/
def unitBallZero : unitBallOpen := ⟨0, by simp [unitBallOpen]⟩

@[simp] theorem unitBallZero_coe : (unitBallZero : ℂ) = 0 := rfl

@[simp] theorem greenDiskMap_center
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {K : AmbientC1CompactSurface X} {a : X}
    (D : GreenMapData K a) : greenDiskMap D (greenCenter D) = unitBallZero := by
  apply Subtype.ext
  exact D.map_zero

/-- Away from the pole, the Green map cannot vanish because its modulus is a
positive exponential. -/
theorem greenDiskMap_ne_zero
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {K : AmbientC1CompactSurface X} {a : X}
    (D : GreenMapData K a) (x : interiorOpen K) (hxa : (x : X) ≠ a) :
    greenDiskMap D x ≠ unitBallZero := by
  intro hzero
  have hval : D.map x = 0 := congrArg Subtype.val hzero
  have hnorm := D.isGreenBranch.norm_eq x.property
  rw [greenRadius, if_neg hxa, hval, norm_zero] at hnorm
  exact (Real.exp_ne_zero (-D.green x)) hnorm.symm

/-- The restricted Green map is holomorphic. -/
theorem contMDiff_greenDiskMap
    {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold mℂ 1 X]
    {K : AmbientC1CompactSurface X} {a : X}
    (D : GreenMapData K a) : ContMDiff mℂ mℂ ω (greenDiskMap D) := by
  letI : IsManifold mℂ ω X := isManifold_omega_of_one inferInstance
  intro x
  rw [← contMDiffAt_subtypeVal_comp_iff mℂ mℂ unitBallOpen]
  change ContMDiffAt mℂ mℂ ω (fun x : interiorOpen K ↦ D.map x) x
  rw [contMDiffAt_subtype_iff]
  exact (RS.contMDiffAt_iff_analyticAt).2
    (D.isGreenBranch.holomorphicOn x x.property)

/-- The restricted Green map is genuinely nonconstant. -/
theorem greenDiskMap_not_const
    {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold mℂ 1 X]
    {K : AmbientC1CompactSurface X} {a : X}
    (D : GreenMapData K a) : ¬ ∃ c, ∀ x, greenDiskMap D x = c := by
  let p := greenCenter D
  letI : (𝓝[≠] p).NeBot := RS.nhdsNE_neBot p
  have hne : ∀ᶠ x in 𝓝[≠] p, x ≠ p := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    simpa only [mem_compl_iff, mem_singleton_iff] using hx
  obtain ⟨x, hx⟩ := hne.exists
  rintro ⟨c, hc⟩
  have hxp : greenDiskMap D x = greenDiskMap D p := (hc x).trans (hc p).symm
  apply greenDiskMap_ne_zero D x
  · intro hxa
    apply hx
    apply Subtype.ext
    exact hxa
  · simpa only [p, greenDiskMap_center] using hxp

/-- The Green map is injective on a neighborhood of its pole. -/
theorem greenDiskMap_injOn_nhds_center
    {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold mℂ 1 X]
    {K : AmbientC1CompactSurface X} {a : X}
    (D : GreenMapData K a) :
    ∃ U ∈ 𝓝 (greenCenter D), Set.InjOn (greenDiskMap D) U := by
  let g : ℂ → ℂ := D.map ∘ D.disk.chart.symm
  let R : OpenPartialHomeomorph ℂ ℂ :=
    (D.map_chart_analytic.hasStrictDerivAt.hasStrictFDerivAt_equiv
      D.map_chart_deriv_ne).toOpenPartialHomeomorph g
  let W : Set X := D.disk.chart.source ∩ D.disk.chart ⁻¹' R.source
  let U : Set (interiorOpen K) := ((↑) : interiorOpen K → X) ⁻¹' W
  have hRsource : D.disk.chart D.disk.center ∈ R.source :=
    (D.map_chart_analytic.hasStrictDerivAt.hasStrictFDerivAt_equiv
      D.map_chart_deriv_ne).mem_toOpenPartialHomeomorph_source
  have hWopen : IsOpen W :=
    D.disk.chart.continuousOn.isOpen_inter_preimage
      D.disk.chart.open_source R.open_source
  have hcenterW : (greenCenter D : X) ∈ W := by
    change a ∈ D.disk.chart.source ∩ D.disk.chart ⁻¹' R.source
    have hsource : a ∈ D.disk.chart.source :=
      Eq.mp (congrArg (fun q : X ↦ q ∈ D.disk.chart.source) D.disk_center)
        (mem_chart_source ℂ D.disk.center)
    have hchart : D.disk.chart a = D.disk.chart D.disk.center :=
      congrArg D.disk.chart D.disk_center.symm
    exact ⟨hsource,
      Eq.mpr (congrArg (fun z : ℂ ↦ z ∈ R.source) hchart) hRsource⟩
  refine ⟨U, (hWopen.preimage continuous_subtype_val).mem_nhds hcenterW, ?_⟩
  intro x hx y hy hxy
  apply Subtype.ext
  apply D.disk.chart.injOn hx.1 hy.1
  apply R.injOn hx.2 hy.2
  change g (D.disk.chart x) = g (D.disk.chart y)
  simp only [g, Function.comp_apply, D.disk.chart.left_inv hx.1,
    D.disk.chart.left_inv hy.1]
  exact congrArg Subtype.val hxy

/-- The pole is a simple point of the Green map. -/
theorem greenDiskMap_multiplicity_center
    {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold mℂ 1 X]
    {K : AmbientC1CompactSurface X} {a : X}
    (H : K.carrier ≃ₜ closedBall (0 : ℂ) 1)
    (D : GreenMapData K a) :
    RS.multiplicity (greenDiskMap D) (greenCenter D) = 1 := by
  letI : IsManifold mℂ ω X := isManifold_omega_of_one inferInstance
  letI : ConnectedSpace (interiorOpen K) := by
    apply (interiorHomeomorph K H).connectedSpace_iff.mpr
    apply Subtype.connectedSpace
    exact Metric.isConnected_ball (by norm_num)
  rw [RS.multiplicity_eq_one_iff_injOn (contMDiff_greenDiskMap D (greenCenter D))
    (RS.not_eventuallyConst (contMDiff_greenDiskMap D)
      (greenDiskMap_not_const D) (greenCenter D))]
  exact greenDiskMap_injOn_nhds_center D

/-- The zero fiber consists only of the pole. -/
theorem greenDiskMap_zero_fiber
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {K : AmbientC1CompactSurface X} {a : X}
    (D : GreenMapData K a) :
    greenDiskMap D ⁻¹' ({unitBallZero} : Set unitBallOpen) = {greenCenter D} := by
  ext x
  simp only [mem_preimage, mem_singleton_iff]
  constructor
  · intro hx
    by_contra hxc
    exact greenDiskMap_ne_zero D x (fun hxa ↦ hxc (Subtype.ext hxa)) hx
  · rintro rfl
    exact greenDiskMap_center D

/-- The Green map has degree one and hence is bijective. -/
theorem bijective_greenDiskMap
    {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold mℂ 1 X]
    {K : AmbientC1CompactSurface X} {a : X}
    (H : K.carrier ≃ₜ closedBall (0 : ℂ) 1)
    (D : GreenMapData K a) : Function.Bijective (greenDiskMap D) := by
  letI : IsManifold mℂ ω X := isManifold_omega_of_one inferInstance
  letI : ConnectedSpace (interiorOpen K) := by
    apply (interiorHomeomorph K H).connectedSpace_iff.mpr
    apply Subtype.connectedSpace
    exact Metric.isConnected_ball (by norm_num)
  letI : ConnectedSpace unitBallOpen := by
    apply Subtype.connectedSpace
    exact Metric.isConnected_ball (by norm_num)
  apply RS.bijective_of_isProperMap_of_fiberMultSum_eq_one
    (isProperMap_greenDiskMap D) (contMDiff_greenDiskMap D)
    (greenDiskMap_not_const D) unitBallZero
  have hfin : ((greenDiskMap D) ⁻¹' ({unitBallZero} : Set unitBallOpen)).Finite := by
    rw [greenDiskMap_zero_fiber D]
    exact Set.finite_singleton _
  rw [RS.fiberMultSum_eq_finset_sum hfin]
  simpa only [greenDiskMap_zero_fiber D, Set.Finite.toFinset_singleton,
    Finset.sum_singleton] using greenDiskMap_multiplicity_center H D

end

end Submission.BorderedDiskUniformization
