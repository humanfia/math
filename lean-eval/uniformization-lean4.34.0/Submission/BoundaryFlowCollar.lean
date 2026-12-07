import Submission.BoundaryUniformFlow
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open LeanEval.Geometry
open scoped Manifold ContDiff Topology

namespace Submission

open Set
open Function
open Topology

noncomputable section

namespace AmbientC1CompactSurface

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  [SecondCountableTopology X] [ChartedSpace ℂ X] [IsManifold mℂ 1 X]

local notation "realModel" => modelWithCornersSelf ℝ ℂ
local notation "planeModel" => modelWithCornersSelf ℝ (ℝ × ℝ)

local instance collarRealC1Manifold : IsManifold realModel 1 X :=
  complex_c1_manifold_is_real_c1

local instance collarBoundarylessManifold : BoundarylessManifold realModel X := by
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- In every ambient boundary chart, the normal coordinate of a component-flow trajectory has
derivative equal to the chart-normal component of the global vector field. -/
theorem boundaryFlow_chartNormal_hasDerivAt
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier))
    (e : AmbientRealC1OpenPartialHomeomorph X)
    (z : K.BoundaryComponentType c) {t : ℝ}
    (ht : t ∈ Ioo (-K.boundaryUniformTimeRadius c)
      (K.boundaryUniformTimeRadius c))
    (hsource : K.boundaryFlow c (z, t) ∈ e.toOpenPartialHomeomorph.source) :
    HasDerivAt
      (fun s => (e.toOpenPartialHomeomorph (K.boundaryFlow c (z, s))).1)
      (chartNormalAlongSection e K.smoothInwardTransverseField
        (K.boundaryFlow c (z, t))) t := by
  let γ : ℝ → X := fun s => K.boundaryFlow c (z, s)
  have hγWithin := K.boundaryFlow_isMIntegralCurveOn c z t ht
  have hγAt := hγWithin.hasMFDerivAt (Ioo_mem_nhds ht.1 ht.2)
  have heMDWithin := e.mdifferentiable.1 _ hsource
  have heMDAt := heMDWithin.mdifferentiableAt
    (e.toOpenPartialHomeomorph.open_source.mem_nhds hsource)
  have heMF := heMDAt.hasMFDerivAt
  have hcompMF := HasMFDerivAt.comp t heMF hγAt
  have hcompMF' : HasMFDerivAt (modelWithCornersSelf ℝ ℝ) planeModel
      (e.toOpenPartialHomeomorph ∘ γ) t
      (ContinuousLinearMap.smulRight
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) t).toContinuousLinearMap
        ((mfderiv realModel planeModel e.toOpenPartialHomeomorph
          (γ t)) (K.smoothInwardTransverseField (γ t)))) := by
    refine hcompMF.congr_mfderiv ?_
    rw [ContinuousLinearMap.ext_iff]
    intro a
    rw [ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, map_smul,
      ← one_apply_eq_self
        (F := TangentSpace (modelWithCornersSelf ℝ ℝ) t →L[ℝ]
          TangentSpace (modelWithCornersSelf ℝ ℝ) t) a,
      ← ContinuousLinearMap.smulRight_apply]
    rfl
  have hcompF : HasFDerivAt
      (e.toOpenPartialHomeomorph ∘ γ)
      (ContinuousLinearMap.smulRight
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) t).toContinuousLinearMap
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (e.toOpenPartialHomeomorph (γ t))
          ((mfderiv realModel planeModel e.toOpenPartialHomeomorph
            (γ t)) (K.smoothInwardTransverseField (γ t))))) t := by
    exact hasMFDerivAt_iff_hasFDerivAt.mp hcompMF'
  have hfstD := hcompF.fst.hasDerivAt
  change HasDerivAt
    (fun s => (e.toOpenPartialHomeomorph (K.boundaryFlow c (z, s))).1) _ t at hfstD
  refine hfstD.congr_deriv ?_
  rw [chartNormalAlongSection_eq e K.smoothInwardTransverseField hsource]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply]
  simp [NormedSpace.fromTangentSpace, tangentSpaceCastModel, γ]

/-- A local boundary-flow box.  Its selected ambient chart sees every nearby trajectory with
strictly positive normal velocity for a common symmetric time interval. -/
structure BoundaryFlowBox (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier))
    (z : K.BoundaryComponentType c) where
  chart : AmbientRealC1OpenPartialHomeomorph X
  chart_isImage : chart.toOpenPartialHomeomorph.IsImage
    K.carrier ComplexCoordinateDisk.coordinateHalfPlane
  base : Set (K.BoundaryComponentType c)
  isOpen_base : IsOpen base
  center_mem_base : z ∈ base
  radius : ℝ
  radius_pos : 0 < radius
  radius_lt_uniform : radius < K.boundaryUniformTimeRadius c
  flow_mem_source : ∀ {w : K.BoundaryComponentType c} {t : ℝ},
    w ∈ base → t ∈ Ioo (-radius) radius →
      K.boundaryFlow c (w, t) ∈ chart.toOpenPartialHomeomorph.source
  flow_normal_pos : ∀ {w : K.BoundaryComponentType c} {t : ℝ},
    w ∈ base → t ∈ Ioo (-radius) radius →
      0 < chartNormalAlongSection chart K.smoothInwardTransverseField
        (K.boundaryFlow c (w, t))
  center_normal_zero :
    (chart.toOpenPartialHomeomorph (K.boundaryComponentInclusion c z)).1 = 0

/-- Every point of a compact frontier component has a local flow box. -/
theorem exists_boundaryFlowBox (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier))
    (z : K.BoundaryComponentType c) : Nonempty (BoundaryFlowBox K c z) := by
  let p : frontier K.carrier := z.1
  let e := K.boundaryC1Chart p
  have hpSource : K.boundaryComponentInclusion c z ∈
      e.toOpenPartialHomeomorph.source := by
    exact K.mem_boundaryC1Chart_source p
  have heImage : e.toOpenPartialHomeomorph.IsImage K.carrier
      ComplexCoordinateDisk.coordinateHalfPlane :=
    K.boundaryC1Chart_isImage p
  have hpNormal : 0 < chartNormalAlongSection e
      K.smoothInwardTransverseField (K.boundaryComponentInclusion c z) := by
    rw [chartNormalAlongSection_eq e K.smoothInwardTransverseField hpSource]
    exact K.smoothInwardTransverseField_boundaryNormal_pos p.2
  have hsection : ContinuousAt
      (fun y => (⟨y, K.smoothInwardTransverseField y⟩ :
        TangentBundle realModel X)) (K.boundaryComponentInclusion c z) :=
    K.smoothInwardTransverseField_contMDiff.continuous.continuousAt
  have hnormal : ContinuousAt
      (chartNormalAlongSection e K.smoothInwardTransverseField)
      (K.boundaryComponentInclusion c z) :=
    continuousAt_chartNormalAlongSection e K.smoothInwardTransverseField
      hpSource hsection
  let good : Set X := e.toOpenPartialHomeomorph.source ∩
    chartNormalAlongSection e K.smoothInwardTransverseField ⁻¹' Ioi 0
  have hgood : good ∈ 𝓝 (K.boundaryComponentInclusion c z) := by
    exact Filter.inter_mem
      (e.toOpenPartialHomeomorph.open_source.mem_nhds hpSource)
      (hnormal (isOpen_Ioi.mem_nhds hpNormal))
  have hzeroTime : (0 : ℝ) ∈ Ioo (-K.boundaryUniformTimeRadius c)
      (K.boundaryUniformTimeRadius c) := by
    simpa only [mem_Ioo, neg_lt_zero] using
      And.intro (K.boundaryUniformTimeRadius_pos c)
        (K.boundaryUniformTimeRadius_pos c)
  have hflowAt : ContinuousAt (K.boundaryFlow c) (z, 0) := by
    exact (K.boundaryFlow_continuousOn c (z, 0)
      ⟨mem_univ z, hzeroTime⟩).continuousAt
        ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ z, hzeroTime⟩)
  have hgoodAtFlow : good ∈ 𝓝 (K.boundaryFlow c (z, 0)) := by
    simpa only [boundaryFlow_zero] using hgood
  have hpreimage : K.boundaryFlow c ⁻¹' good ∈ 𝓝 (z, 0) :=
    hflowAt hgoodAtFlow
  obtain ⟨V, hV, T, hT, hVT⟩ := mem_nhds_prod_iff.mp hpreimage
  have htimeNhds : T ∩ Ioo (-K.boundaryUniformTimeRadius c)
      (K.boundaryUniformTimeRadius c) ∈ 𝓝 (0 : ℝ) :=
    Filter.inter_mem hT (Ioo_mem_nhds hzeroTime.1 hzeroTime.2)
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp htimeNhds
  let r := δ / 2
  have hr : 0 < r := half_pos hδ
  have hrδ : r < δ := half_lt_self hδ
  have hrBall : r ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq]
    simpa only [sub_zero, abs_of_pos hr] using hrδ
  have hrUniform : r < K.boundaryUniformTimeRadius c :=
    (hδsub hrBall).2.2
  have hzInterior : z ∈ interior V := mem_interior_iff_mem_nhds.mpr hV
  refine ⟨{
    chart := e
    chart_isImage := heImage
    base := interior V
    isOpen_base := isOpen_interior
    center_mem_base := hzInterior
    radius := r
    radius_pos := hr
    radius_lt_uniform := hrUniform
    flow_mem_source := ?_
    flow_normal_pos := ?_
    center_normal_zero := ?_ }⟩
  · intro w t hw ht
    have htBall : t ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq]
      have habs : |t| < r := abs_lt.mpr ht
      simpa only [sub_zero] using habs.trans hrδ
    have htT : t ∈ T := (hδsub htBall).1
    exact (hVT ⟨interior_subset hw, htT⟩).1
  · intro w t hw ht
    have htBall : t ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq]
      have habs : |t| < r := abs_lt.mpr ht
      simpa only [sub_zero] using habs.trans hrδ
    have htT : t ∈ T := (hδsub htBall).1
    exact (hVT ⟨interior_subset hw, htT⟩).2
  · have hpFrontier : e.toOpenPartialHomeomorph
        (K.boundaryComponentInclusion c z) ∈
        frontier ComplexCoordinateDisk.coordinateHalfPlane :=
      (heImage.frontier.apply_mem_iff hpSource).mpr p.2
    have hpLine : e.toOpenPartialHomeomorph
        (K.boundaryComponentInclusion c z) ∈
        coordinateBoundaryLine := by
      rw [← frontier_coordinateHalfPlane]
      exact hpFrontier
    exact hpLine

/-- A fixed local flow box centered at a boundary-component point. -/
noncomputable def boundaryFlowBoxAt (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier))
    (z : K.BoundaryComponentType c) : BoundaryFlowBox K c z :=
  Classical.choice (K.exists_boundaryFlowBox c z)

namespace BoundaryFlowBox

variable {K : AmbientC1CompactSurface X}
  {c : ConnectedComponents (frontier K.carrier)}
  {z : K.BoundaryComponentType c}

/-- The normal coordinate along every trajectory in a local flow box is strictly increasing. -/
theorem strictMonoOn_chartNormal (B : BoundaryFlowBox K c z)
    {w : K.BoundaryComponentType c} (hw : w ∈ B.base) :
    StrictMonoOn
      (fun t => (B.chart.toOpenPartialHomeomorph (K.boundaryFlow c (w, t))).1)
      (Ioo (-B.radius) B.radius) := by
  let f : ℝ → ℝ := fun t =>
    (B.chart.toOpenPartialHomeomorph (K.boundaryFlow c (w, t))).1
  let f' : ℝ → ℝ := fun t =>
    chartNormalAlongSection B.chart K.smoothInwardTransverseField
      (K.boundaryFlow c (w, t))
  have hderiv : ∀ t ∈ Ioo (-B.radius) B.radius, HasDerivAt f (f' t) t := by
    intro t ht
    exact K.boundaryFlow_chartNormal_hasDerivAt c B.chart w
      ((Ioo_subset_Ioo (neg_le_neg B.radius_lt_uniform.le)
        B.radius_lt_uniform.le) ht)
      (B.flow_mem_source hw ht)
  apply strictMonoOn_of_hasDerivWithinAt_pos
    (D := Ioo (-B.radius) B.radius) (convex_Ioo _ _)
  · intro t ht
    exact (hderiv t ht).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ioo] at ht
    exact (hderiv t ht).hasDerivWithinAt
  · intro t ht
    rw [interior_Ioo] at ht
    exact B.flow_normal_pos hw ht

theorem chartNormal_zero (B : BoundaryFlowBox K c z)
    {w : K.BoundaryComponentType c} (hw : w ∈ B.base) :
    (B.chart.toOpenPartialHomeomorph (K.boundaryFlow c (w, 0))).1 = 0 := by
  have hzero : (0 : ℝ) ∈ Ioo (-B.radius) B.radius := by
    simpa only [mem_Ioo, neg_lt_zero] using And.intro B.radius_pos B.radius_pos
  have hsourceFlow := B.flow_mem_source hw hzero
  have hsource : K.boundaryComponentInclusion c w ∈
      B.chart.toOpenPartialHomeomorph.source := by
    simpa only [boundaryFlow_zero] using hsourceFlow
  have hfrontier : B.chart.toOpenPartialHomeomorph
      (K.boundaryComponentInclusion c w) ∈
      frontier ComplexCoordinateDisk.coordinateHalfPlane :=
    (B.chart_isImage.frontier.apply_mem_iff hsource).mpr w.1.2
  have hline : B.chart.toOpenPartialHomeomorph
      (K.boundaryComponentInclusion c w) ∈ coordinateBoundaryLine := by
    rw [← frontier_coordinateHalfPlane]
    exact hfrontier
  change (B.chart.toOpenPartialHomeomorph
    (K.boundaryComponentInclusion c w)).1 = 0 at hline
  simpa only [boundaryFlow_zero] using hline

theorem chartNormal_pos_of_pos (B : BoundaryFlowBox K c z)
    {w : K.BoundaryComponentType c} (hw : w ∈ B.base)
    {t : ℝ} (ht : t ∈ Ioo 0 B.radius) :
    0 < (B.chart.toOpenPartialHomeomorph (K.boundaryFlow c (w, t))).1 := by
  have hzero : (0 : ℝ) ∈ Ioo (-B.radius) B.radius := by
    simpa only [mem_Ioo, neg_lt_zero] using And.intro B.radius_pos B.radius_pos
  have htDomain : t ∈ Ioo (-B.radius) B.radius :=
    ⟨(neg_lt_zero.mpr B.radius_pos).trans ht.1, ht.2⟩
  have hmono := B.strictMonoOn_chartNormal hw hzero htDomain ht.1
  change (B.chart.toOpenPartialHomeomorph (K.boundaryFlow c (w, 0))).1 <
    (B.chart.toOpenPartialHomeomorph (K.boundaryFlow c (w, t))).1 at hmono
  rwa [B.chartNormal_zero hw] at hmono

theorem chartNormal_neg_of_neg (B : BoundaryFlowBox K c z)
    {w : K.BoundaryComponentType c} (hw : w ∈ B.base)
    {t : ℝ} (ht : t ∈ Ioo (-B.radius) 0) :
    (B.chart.toOpenPartialHomeomorph (K.boundaryFlow c (w, t))).1 < 0 := by
  have hzero : (0 : ℝ) ∈ Ioo (-B.radius) B.radius := by
    simpa only [mem_Ioo, neg_lt_zero] using And.intro B.radius_pos B.radius_pos
  have htDomain : t ∈ Ioo (-B.radius) B.radius :=
    ⟨ht.1, ht.2.trans B.radius_pos⟩
  have hmono := B.strictMonoOn_chartNormal hw htDomain hzero ht.2
  change (B.chart.toOpenPartialHomeomorph (K.boundaryFlow c (w, t))).1 <
    (B.chart.toOpenPartialHomeomorph (K.boundaryFlow c (w, 0))).1 at hmono
  rwa [B.chartNormal_zero hw] at hmono

theorem boundaryFlow_mem_interior_of_pos (B : BoundaryFlowBox K c z)
    {w : K.BoundaryComponentType c} (hw : w ∈ B.base)
    {t : ℝ} (ht : t ∈ Ioo 0 B.radius) :
    K.boundaryFlow c (w, t) ∈ interior K.carrier := by
  have htDomain : t ∈ Ioo (-B.radius) B.radius :=
    ⟨(neg_lt_zero.mpr B.radius_pos).trans ht.1, ht.2⟩
  have hsource := B.flow_mem_source hw htDomain
  have hcoord : B.chart.toOpenPartialHomeomorph (K.boundaryFlow c (w, t)) ∈
      interior ComplexCoordinateDisk.coordinateHalfPlane := by
    rw [SurfaceLayer.interior_coordinateHalfPlane_eq]
    exact B.chartNormal_pos_of_pos hw ht
  exact (B.chart_isImage.interior.apply_mem_iff hsource).mp hcoord

theorem boundaryFlow_not_mem_carrier_of_neg (B : BoundaryFlowBox K c z)
    {w : K.BoundaryComponentType c} (hw : w ∈ B.base)
    {t : ℝ} (ht : t ∈ Ioo (-B.radius) 0) :
    K.boundaryFlow c (w, t) ∉ K.carrier := by
  have htDomain : t ∈ Ioo (-B.radius) B.radius :=
    ⟨ht.1, ht.2.trans B.radius_pos⟩
  have hsource := B.flow_mem_source hw htDomain
  intro hcarrier
  have hcoord : B.chart.toOpenPartialHomeomorph (K.boundaryFlow c (w, t)) ∈
      ComplexCoordinateDisk.coordinateHalfPlane :=
    (B.chart_isImage.apply_mem_iff hsource).mpr hcarrier
  exact (not_le.mpr (B.chartNormal_neg_of_neg hw ht)) hcoord

end BoundaryFlowBox

/-- Compactness extracts finitely many local flow boxes covering a boundary component. -/
theorem exists_finite_boundaryFlowBox_cover (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    ∃ s : Finset (K.BoundaryComponentType c),
      (univ : Set (K.BoundaryComponentType c)) ⊆
        ⋃ z ∈ s, (K.boundaryFlowBoxAt c z).base := by
  let U : K.BoundaryComponentType c → Set (K.BoundaryComponentType c) :=
    fun z => (K.boundaryFlowBoxAt c z).base
  have hUopen : ∀ z, IsOpen (U z) := fun z => (K.boundaryFlowBoxAt c z).isOpen_base
  have hcover : (univ : Set (K.BoundaryComponentType c)) ⊆ ⋃ z, U z := by
    intro z _hz
    exact mem_iUnion.mpr ⟨z, (K.boundaryFlowBoxAt c z).center_mem_base⟩
  exact isCompact_univ.elim_finite_subcover U hUopen hcover

/-- A fixed finite cover by local boundary-flow boxes. -/
noncomputable def boundaryFlowBoxCenters (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    Finset (K.BoundaryComponentType c) :=
  Classical.choose (K.exists_finite_boundaryFlowBox_cover c)

theorem boundaryFlowBoxCenters_cover (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    (univ : Set (K.BoundaryComponentType c)) ⊆
      ⋃ z ∈ K.boundaryFlowBoxCenters c, (K.boundaryFlowBoxAt c z).base :=
  Classical.choose_spec (K.exists_finite_boundaryFlowBox_cover c)

theorem boundaryFlowBoxCenters_nonempty (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    (K.boundaryFlowBoxCenters c).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  let z : K.BoundaryComponentType c := Classical.choice inferInstance
  have hz := K.boundaryFlowBoxCenters_cover c (show z ∈ (univ : Set _) by simp)
  simp [hne] at hz

/-- Half the minimum local flow-box radius is a common radius on the whole component. -/
noncomputable def boundaryComponentCollarRadius (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) : ℝ :=
  (K.boundaryFlowBoxCenters c).inf' (K.boundaryFlowBoxCenters_nonempty c)
    (fun z => (K.boundaryFlowBoxAt c z).radius) / 2

theorem boundaryComponentCollarRadius_pos (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    0 < K.boundaryComponentCollarRadius c := by
  rw [boundaryComponentCollarRadius]
  apply half_pos
  rw [Finset.lt_inf'_iff]
  intro z hz
  exact (K.boundaryFlowBoxAt c z).radius_pos

theorem boundaryComponentCollarRadius_lt_box (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier))
    {z : K.BoundaryComponentType c} (hz : z ∈ K.boundaryFlowBoxCenters c) :
    K.boundaryComponentCollarRadius c < (K.boundaryFlowBoxAt c z).radius := by
  calc
    K.boundaryComponentCollarRadius c ≤
        (K.boundaryFlowBoxAt c z).radius / 2 := by
      exact div_le_div_of_nonneg_right (Finset.inf'_le _ hz) zero_le_two
    _ < (K.boundaryFlowBoxAt c z).radius :=
      half_lt_self (K.boundaryFlowBoxAt c z).radius_pos

theorem two_mul_boundaryComponentCollarRadius_le_box
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier))
    {z : K.BoundaryComponentType c} (hz : z ∈ K.boundaryFlowBoxCenters c) :
    2 * K.boundaryComponentCollarRadius c ≤ (K.boundaryFlowBoxAt c z).radius := by
  have hle :
      (K.boundaryFlowBoxCenters c).inf' (K.boundaryFlowBoxCenters_nonempty c)
        (fun w => (K.boundaryFlowBoxAt c w).radius) ≤
        (K.boundaryFlowBoxAt c z).radius :=
    Finset.inf'_le _ hz
  rw [boundaryComponentCollarRadius]
  nlinarith

theorem two_mul_boundaryComponentCollarRadius_lt_uniform
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    2 * K.boundaryComponentCollarRadius c < K.boundaryUniformTimeRadius c := by
  obtain ⟨z, hz⟩ := K.boundaryFlowBoxCenters_nonempty c
  exact (K.two_mul_boundaryComponentCollarRadius_le_box c hz).trans_lt
    (K.boundaryFlowBoxAt c z).radius_lt_uniform

theorem boundaryComponentCollarRadius_lt_uniform
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    K.boundaryComponentCollarRadius c < K.boundaryUniformTimeRadius c := by
  have hr := K.boundaryComponentCollarRadius_pos c
  have htwo := K.two_mul_boundaryComponentCollarRadius_lt_uniform c
  linarith

theorem exists_boundaryFlowBoxCenter (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier))
    (w : K.BoundaryComponentType c) :
    ∃ z ∈ K.boundaryFlowBoxCenters c, w ∈ (K.boundaryFlowBoxAt c z).base := by
  have hw := K.boundaryFlowBoxCenters_cover c (show w ∈ (univ : Set _) by simp)
  rw [mem_iUnion] at hw
  obtain ⟨z, hz⟩ := hw
  rw [mem_iUnion] at hz
  exact ⟨z, hz.1, hz.2⟩

/-- Uniqueness for two boundary-flow trajectories, expressed after translating both comparison
times to zero. -/
theorem boundaryFlow_shift_eqOn (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier))
    (z₁ z₂ : K.BoundaryComponentType c) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Ioo (-K.boundaryComponentCollarRadius c)
      (K.boundaryComponentCollarRadius c))
    (ht₂ : t₂ ∈ Ioo (-K.boundaryComponentCollarRadius c)
      (K.boundaryComponentCollarRadius c))
    (heq : K.boundaryFlow c (z₁, t₁) = K.boundaryFlow c (z₂, t₂)) :
    EqOn
      (fun s => K.boundaryFlow c (z₁, s + t₁))
      (fun s => K.boundaryFlow c (z₂, s + t₂))
      (Ioo (-K.boundaryComponentCollarRadius c)
        (K.boundaryComponentCollarRadius c)) := by
  let r := K.boundaryComponentCollarRadius c
  let u := K.boundaryUniformTimeRadius c
  have htwo : 2 * r < u := K.two_mul_boundaryComponentCollarRadius_lt_uniform c
  have hshift₁ : Ioo (-r) r ⊆ {s | s + t₁ ∈ Ioo (-u) u} := by
    intro s hs
    constructor <;>
      linarith [hs.1, hs.2, ht₁.1, ht₁.2, htwo]
  have hshift₂ : Ioo (-r) r ⊆ {s | s + t₂ ∈ Ioo (-u) u} := by
    intro s hs
    constructor <;>
      linarith [hs.1, hs.2, ht₂.1, ht₂.2, htwo]
  have hcurve₁ := (K.boundaryFlow_isMIntegralCurveOn c z₁).comp_add t₁
  have hcurve₂ := (K.boundaryFlow_isMIntegralCurveOn c z₂).comp_add t₂
  have hcurve₁' : IsMIntegralCurveOn
      (fun s => K.boundaryFlow c (z₁, s + t₁))
      K.smoothInwardTransverseField (Ioo (-r) r) := by
    exact hcurve₁.mono hshift₁
  have hcurve₂' : IsMIntegralCurveOn
      (fun s => K.boundaryFlow c (z₂, s + t₂))
      K.smoothInwardTransverseField (Ioo (-r) r) := by
    exact hcurve₂.mono hshift₂
  have hzero : (0 : ℝ) ∈ Ioo (-r) r := by
    simpa only [mem_Ioo, neg_lt_zero] using And.intro
      (K.boundaryComponentCollarRadius_pos c)
      (K.boundaryComponentCollarRadius_pos c)
  exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless
    (I := realModel) hzero
    (K.smoothInwardTransverseField_contMDiff.of_le (by simp))
    hcurve₁' hcurve₂' (by simpa only [zero_add] using heq)

/-- Two trajectories starting on the frontier cannot meet at distinct sufficiently small times. -/
theorem boundaryFlow_ne_of_time_lt (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier))
    (z₁ z₂ : K.BoundaryComponentType c) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Ioo (-K.boundaryComponentCollarRadius c)
      (K.boundaryComponentCollarRadius c))
    (ht₂ : t₂ ∈ Ioo (-K.boundaryComponentCollarRadius c)
      (K.boundaryComponentCollarRadius c))
    (hlt : t₁ < t₂) :
    K.boundaryFlow c (z₁, t₁) ≠ K.boundaryFlow c (z₂, t₂) := by
  intro heq
  let r := K.boundaryComponentCollarRadius c
  have hshift := K.boundaryFlow_shift_eqOn c z₁ z₂ ht₁ ht₂ heq
  have hnegTime : -t₁ ∈ Ioo (-r) r := by
    constructor <;> dsimp only [r] <;> linarith [ht₁.1, ht₁.2]
  have hreturn := hshift hnegTime
  change K.boundaryFlow c (z₁, -t₁ + t₁) =
    K.boundaryFlow c (z₂, -t₁ + t₂) at hreturn
  rw [show -t₁ + t₁ = 0 by ring,
    show -t₁ + t₂ = t₂ - t₁ by ring, boundaryFlow_zero] at hreturn
  obtain ⟨z, hz, hz₂⟩ := K.exists_boundaryFlowBoxCenter c z₂
  let B := K.boundaryFlowBoxAt c z
  have hdiff_lt_two : t₂ - t₁ < 2 * r := by
    dsimp only [r]
    linarith [ht₁.1, ht₂.2]
  have hdiff_lt_box : t₂ - t₁ < B.radius :=
    hdiff_lt_two.trans_le (K.two_mul_boundaryComponentCollarRadius_le_box c hz)
  have hinside : K.boundaryFlow c (z₂, t₂ - t₁) ∈ interior K.carrier :=
    B.boundaryFlow_mem_interior_of_pos hz₂ ⟨sub_pos.mpr hlt, hdiff_lt_box⟩
  have hz₁Interior : K.boundaryComponentInclusion c z₁ ∈ interior K.carrier := by
    rw [hreturn]
    exact hinside
  exact Set.disjoint_left.mp disjoint_interior_frontier hz₁Interior z₁.1.2

/-- The component flow is injective on the common small time band. -/
theorem boundaryFlow_injectiveOn (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    InjOn (K.boundaryFlow c)
      (univ ×ˢ Ioo (-K.boundaryComponentCollarRadius c)
        (K.boundaryComponentCollarRadius c)) := by
  rintro ⟨z₁, t₁⟩ ⟨_hz₁, ht₁⟩ ⟨z₂, t₂⟩ ⟨_hz₂, ht₂⟩ heq
  have hnlt₁₂ : ¬t₁ < t₂ := fun hlt =>
    K.boundaryFlow_ne_of_time_lt c z₁ z₂ ht₁ ht₂ hlt heq
  have hnlt₂₁ : ¬t₂ < t₁ := fun hlt =>
    K.boundaryFlow_ne_of_time_lt c z₂ z₁ ht₂ ht₁ hlt heq.symm
  have ht : t₁ = t₂ := le_antisymm (le_of_not_gt hnlt₂₁) (le_of_not_gt hnlt₁₂)
  subst t₂
  have hshift := K.boundaryFlow_shift_eqOn c z₁ z₂ ht₁ ht₁ heq
  have hnegTime : -t₁ ∈ Ioo (-K.boundaryComponentCollarRadius c)
      (K.boundaryComponentCollarRadius c) := by
    constructor <;> linarith [ht₁.1, ht₁.2]
  have hstart := hshift hnegTime
  change K.boundaryFlow c (z₁, -t₁ + t₁) =
    K.boundaryFlow c (z₂, -t₁ + t₁) at hstart
  rw [show -t₁ + t₁ = 0 by ring, boundaryFlow_zero,
    boundaryFlow_zero] at hstart
  have hz : z₁ = z₂ := (K.boundaryComponentInclusion_isEmbedding c).injective hstart
  subst z₂
  rfl

/-- Positive component-flow time moves the entire compact boundary component into the surface. -/
theorem boundaryFlow_mem_interior_of_pos (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier))
    (w : K.BoundaryComponentType c) {t : ℝ}
    (ht : t ∈ Ioo 0 (K.boundaryComponentCollarRadius c)) :
    K.boundaryFlow c (w, t) ∈ interior K.carrier := by
  obtain ⟨z, hz, hw⟩ := K.exists_boundaryFlowBoxCenter c w
  let B := K.boundaryFlowBoxAt c z
  have htB : t ∈ Ioo 0 B.radius :=
    ⟨ht.1, ht.2.trans (K.boundaryComponentCollarRadius_lt_box c hz)⟩
  exact B.boundaryFlow_mem_interior_of_pos hw htB

/-- Negative component-flow time moves the entire compact boundary component to the exterior. -/
theorem boundaryFlow_not_mem_carrier_of_neg (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier))
    (w : K.BoundaryComponentType c) {t : ℝ}
    (ht : t ∈ Ioo (-K.boundaryComponentCollarRadius c) 0) :
    K.boundaryFlow c (w, t) ∉ K.carrier := by
  obtain ⟨z, hz, hw⟩ := K.exists_boundaryFlowBoxCenter c w
  let B := K.boundaryFlowBoxAt c z
  have hrad := K.boundaryComponentCollarRadius_lt_box c hz
  have htB : t ∈ Ioo (-B.radius) 0 :=
    ⟨(neg_lt_neg hrad).trans ht.1, ht.2⟩
  exact B.boundaryFlow_not_mem_carrier_of_neg hw htB

/-- The componentwise collar map with the accepted sign convention: negative collar time is
inside the surface and positive collar time is outside. -/
noncomputable def reflectedBoundaryFlow (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    K.BoundaryComponentType c × ℝ → X := fun zt =>
  K.boundaryFlow c (zt.1, -zt.2)

set_option maxHeartbeats 400000 in
theorem reflectedBoundaryFlow_continuousOn (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    ContinuousOn (K.reflectedBoundaryFlow c)
      (univ ×ˢ Ioo (-K.boundaryComponentCollarRadius c)
        (K.boundaryComponentCollarRadius c)) := by
  let reflectTime : K.BoundaryComponentType c × ℝ →
      K.BoundaryComponentType c × ℝ := fun zt => (zt.1, -zt.2)
  have hreflect : Continuous reflectTime := continuous_fst.prodMk continuous_snd.neg
  have hmaps : MapsTo reflectTime
      (univ ×ˢ Ioo (-K.boundaryComponentCollarRadius c)
        (K.boundaryComponentCollarRadius c))
      (univ ×ˢ Ioo (-K.boundaryUniformTimeRadius c)
        (K.boundaryUniformTimeRadius c)) := by
    rintro ⟨z, t⟩ ⟨_hz, ht⟩
    refine ⟨mem_univ z, ?_⟩
    have hru := K.boundaryComponentCollarRadius_lt_uniform c
    constructor <;> dsimp only [reflectTime] <;> linarith [ht.1, ht.2, hru]
  have hcomp := (K.boundaryFlow_continuousOn c).comp hreflect.continuousOn hmaps
  change ContinuousOn (fun zt => K.boundaryFlow c (zt.1, -zt.2))
    (univ ×ˢ Ioo (-K.boundaryComponentCollarRadius c)
      (K.boundaryComponentCollarRadius c))
  simpa only [Function.comp_def, reflectTime] using hcomp

theorem reflectedBoundaryFlow_injectiveOn (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    InjOn (K.reflectedBoundaryFlow c)
      (univ ×ˢ Ioo (-K.boundaryComponentCollarRadius c)
        (K.boundaryComponentCollarRadius c)) := by
  rintro ⟨z₁, t₁⟩ ⟨_hz₁, ht₁⟩ ⟨z₂, t₂⟩ ⟨_hz₂, ht₂⟩ heq
  have hneg₁ : -t₁ ∈ Ioo (-K.boundaryComponentCollarRadius c)
      (K.boundaryComponentCollarRadius c) := by
    constructor <;> linarith [ht₁.1, ht₁.2]
  have hneg₂ : -t₂ ∈ Ioo (-K.boundaryComponentCollarRadius c)
      (K.boundaryComponentCollarRadius c) := by
    constructor <;> linarith [ht₂.1, ht₂.2]
  have hp := K.boundaryFlow_injectiveOn c
    ⟨mem_univ z₁, hneg₁⟩ ⟨mem_univ z₂, hneg₂⟩ heq
  have hz : z₁ = z₂ := congrArg Prod.fst hp
  have htneg : -t₁ = -t₂ := congrArg Prod.snd hp
  have ht : t₁ = t₂ := neg_injective htneg
  exact Prod.ext hz ht

@[simp]
theorem reflectedBoundaryFlow_zero (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier))
    (z : K.BoundaryComponentType c) :
    K.reflectedBoundaryFlow c (z, 0) = K.boundaryComponentInclusion c z := by
  simp [reflectedBoundaryFlow]

theorem reflectedBoundaryFlow_mem_interior_of_neg
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier))
    (z : K.BoundaryComponentType c) {t : ℝ}
    (ht : t ∈ Ioo (-K.boundaryComponentCollarRadius c) 0) :
    K.reflectedBoundaryFlow c (z, t) ∈ interior K.carrier := by
  apply K.boundaryFlow_mem_interior_of_pos c z
  constructor
  · exact neg_pos.mpr ht.2
  · simpa only [neg_neg] using neg_lt_neg ht.1

theorem reflectedBoundaryFlow_not_mem_carrier_of_pos
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier))
    (z : K.BoundaryComponentType c) {t : ℝ}
    (ht : t ∈ Ioo 0 (K.boundaryComponentCollarRadius c)) :
    K.reflectedBoundaryFlow c (z, t) ∉ K.carrier := by
  apply K.boundaryFlow_not_mem_carrier_of_neg c z
  constructor
  · simpa only [neg_neg] using neg_lt_neg ht.2
  · exact neg_neg_of_pos ht.1

/-- A final shrink leaves room to realize the open collar as the interior restriction of a
compact closed flow band. -/
noncomputable def globalBoundaryCollarRadius (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) : ℝ :=
  K.boundaryComponentCollarRadius c / 2

theorem globalBoundaryCollarRadius_pos (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    0 < K.globalBoundaryCollarRadius c :=
  half_pos (K.boundaryComponentCollarRadius_pos c)

theorem globalBoundaryCollarRadius_lt_componentRadius
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    K.globalBoundaryCollarRadius c < K.boundaryComponentCollarRadius c :=
  half_lt_self (K.boundaryComponentCollarRadius_pos c)

/-- The compact closed band on which the reflected component flow is embedded. -/
def closedBoundaryCollarSet (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    Set (K.BoundaryComponentType c × ℝ) :=
  univ ×ˢ Icc (-K.globalBoundaryCollarRadius c)
    (K.globalBoundaryCollarRadius c)

/-- The open component collar domain. -/
def openBoundaryCollarSet (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    Set (K.BoundaryComponentType c × ℝ) :=
  univ ×ˢ Ioo (-K.globalBoundaryCollarRadius c)
    (K.globalBoundaryCollarRadius c)

abbrev ClosedBoundaryCollarDomain (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) := K.closedBoundaryCollarSet c

abbrev OpenBoundaryCollarDomain (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) := K.openBoundaryCollarSet c

theorem isCompact_closedBoundaryCollarSet (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    IsCompact (K.closedBoundaryCollarSet c) := by
  exact isCompact_univ.prod isCompact_Icc

theorem closedBoundaryCollarSet_subset_componentFlowBand
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    K.closedBoundaryCollarSet c ⊆
      univ ×ˢ Ioo (-K.boundaryComponentCollarRadius c)
        (K.boundaryComponentCollarRadius c) := by
  rintro ⟨z, t⟩ ⟨_hz, ht⟩
  have hε := K.globalBoundaryCollarRadius_lt_componentRadius c
  exact ⟨mem_univ z, ⟨(neg_lt_neg hε).trans_le ht.1, ht.2.trans_lt hε⟩⟩

theorem openBoundaryCollarSet_subset_closedBoundaryCollarSet
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    K.openBoundaryCollarSet c ⊆ K.closedBoundaryCollarSet c := by
  rintro ⟨z, t⟩ ⟨_hz, ht⟩
  exact ⟨mem_univ z, ⟨ht.1.le, ht.2.le⟩⟩

/-- The reflected flow restricted to the compact closed band. -/
noncomputable def closedBoundaryCollarMap (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    K.ClosedBoundaryCollarDomain c → X := fun q =>
  K.reflectedBoundaryFlow c q.1

theorem closedBoundaryCollarMap_continuous (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    Continuous (K.closedBoundaryCollarMap c) := by
  have hOn := (K.reflectedBoundaryFlow_continuousOn c).mono
    (K.closedBoundaryCollarSet_subset_componentFlowBand c)
  rw [continuousOn_iff_continuous_domRestrict] at hOn
  exact hOn

theorem closedBoundaryCollarMap_injective (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    Injective (K.closedBoundaryCollarMap c) := by
  intro q₁ q₂ heq
  apply Subtype.ext
  exact K.reflectedBoundaryFlow_injectiveOn c
    (K.closedBoundaryCollarSet_subset_componentFlowBand c q₁.2)
    (K.closedBoundaryCollarSet_subset_componentFlowBand c q₂.2) heq

theorem closedBoundaryCollarMap_isClosedEmbedding
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    IsClosedEmbedding (K.closedBoundaryCollarMap c) := by
  let _ : CompactSpace (K.ClosedBoundaryCollarDomain c) :=
    isCompact_iff_compactSpace.mp (K.isCompact_closedBoundaryCollarSet c)
  exact (K.closedBoundaryCollarMap_continuous c).isClosedEmbedding
    (K.closedBoundaryCollarMap_injective c)

/-- The globally embedded open collar of one compact boundary component. -/
noncomputable def boundaryComponentCollarMap (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    K.OpenBoundaryCollarDomain c → X :=
  K.closedBoundaryCollarMap c ∘
    Set.inclusion (K.openBoundaryCollarSet_subset_closedBoundaryCollarSet c)

theorem boundaryComponentCollarMap_isEmbedding
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    IsEmbedding (K.boundaryComponentCollarMap c) := by
  exact (K.closedBoundaryCollarMap_isClosedEmbedding c).isEmbedding.comp
    (Topology.IsEmbedding.inclusion
      (K.openBoundaryCollarSet_subset_closedBoundaryCollarSet c))

theorem boundaryComponentCollarMap_apply
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier))
    (q : K.OpenBoundaryCollarDomain c) :
    K.boundaryComponentCollarMap c q = K.reflectedBoundaryFlow c q.1 :=
  rfl

theorem boundaryComponentCollarMap_zero (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier))
    (z : K.BoundaryComponentType c) :
    K.boundaryComponentCollarMap c
      ⟨(z, 0), ⟨mem_univ z, by
        simpa only [mem_Ioo, neg_lt_zero] using And.intro
          (K.globalBoundaryCollarRadius_pos c)
          (K.globalBoundaryCollarRadius_pos c)⟩⟩ =
      K.boundaryComponentInclusion c z := by
  rw [boundaryComponentCollarMap_apply, reflectedBoundaryFlow_zero]

theorem boundaryComponentCollarMap_mem_interior_of_neg
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier))
    (q : K.OpenBoundaryCollarDomain c) (hq : q.1.2 < 0) :
    K.boundaryComponentCollarMap c q ∈ interior K.carrier := by
  rw [boundaryComponentCollarMap_apply]
  apply K.reflectedBoundaryFlow_mem_interior_of_neg c q.1.1
  exact ⟨(neg_lt_neg (K.globalBoundaryCollarRadius_lt_componentRadius c)).trans q.2.2.1,
    hq⟩

theorem boundaryComponentCollarMap_not_mem_carrier_of_pos
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier))
    (q : K.OpenBoundaryCollarDomain c) (hq : 0 < q.1.2) :
    K.boundaryComponentCollarMap c q ∉ K.carrier := by
  rw [boundaryComponentCollarMap_apply]
  apply K.reflectedBoundaryFlow_not_mem_carrier_of_pos c q.1.1
  exact ⟨hq, q.2.2.2.trans (K.globalBoundaryCollarRadius_lt_componentRadius c)⟩

/-- Reusable topological collar data for one compact frontier component.  The C¹ regularity of
this flow collar is kept as a separate downstream interface, rather than being inferred from the
continuous-dependence theorem used to construct the flow. -/
structure BoundaryComponentTopologicalCollar (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) where
  radius : ℝ
  radius_pos : 0 < radius
  collarSet : Set (K.BoundaryComponentType c × ℝ)
  collarSet_eq : collarSet = univ ×ˢ Ioo (-radius) radius
  toFun : collarSet → X
  isEmbedding_toFun : IsEmbedding toFun
  zero : ∀ z : K.BoundaryComponentType c,
    toFun ⟨(z, 0), collarSet_eq.symm ▸
      ⟨mem_univ z, by
        simpa only [mem_Ioo, neg_lt_zero] using And.intro radius_pos radius_pos⟩⟩ =
      K.boundaryComponentInclusion c z
  inside_of_neg : ∀ q : collarSet, q.1.2 < 0 → toFun q ∈ interior K.carrier
  outside_of_pos : ∀ q : collarSet, 0 < q.1.2 → toFun q ∉ K.carrier

/-- The component flow supplies a genuine globally injective topological collar. -/
noncomputable def boundaryComponentTopologicalCollar
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    BoundaryComponentTopologicalCollar K c where
  radius := K.globalBoundaryCollarRadius c
  radius_pos := K.globalBoundaryCollarRadius_pos c
  collarSet := K.openBoundaryCollarSet c
  collarSet_eq := rfl
  toFun := K.boundaryComponentCollarMap c
  isEmbedding_toFun := K.boundaryComponentCollarMap_isEmbedding c
  zero := K.boundaryComponentCollarMap_zero c
  inside_of_neg := K.boundaryComponentCollarMap_mem_interior_of_neg c
  outside_of_pos := K.boundaryComponentCollarMap_not_mem_carrier_of_pos c

end AmbientC1CompactSurface

end

end Submission
