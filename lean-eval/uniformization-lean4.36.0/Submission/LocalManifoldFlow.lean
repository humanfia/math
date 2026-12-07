import Submission.BoundaryTransverseField
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique

open scoped Manifold ContDiff Topology

namespace Submission

open Set
open Function

noncomputable section

namespace AmbientC1CompactSurface

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [SecondCountableTopology X] [ChartedSpace ℂ X] [IsManifold LeanEval.Geometry.mℂ 1 X]

local notation "realModel" => modelWithCornersSelf ℝ ℂ

local instance localRealC1Manifold : IsManifold realModel 1 X :=
  complex_c1_manifold_is_real_c1

local instance realBoundarylessManifold : BoundarylessManifold realModel X := by
  infer_instance

/-- A jointly continuous local family of integral curves through all initial points in one open
neighborhood.  The time interval is symmetric and independent of the initial point. -/
structure LocalContinuousFlow (v : (x : X) → TangentSpace realModel x) (x₀ : X) where
  source : Set X
  isOpen_source : IsOpen source
  mem_source : x₀ ∈ source
  timeRadius : ℝ
  timeRadius_pos : 0 < timeRadius
  flow : X × ℝ → X
  continuousOn_flow : ContinuousOn flow (source ×ˢ Ioo (-timeRadius) timeRadius)
  flow_zero : ∀ y ∈ source, flow (y, 0) = y
  isMIntegralCurveOn : ∀ y ∈ source,
    IsMIntegralCurveOn (fun t => flow (y, t)) v (Ioo (-timeRadius) timeRadius)

namespace LocalContinuousFlow

variable {v : (x : X) → TangentSpace realModel x} {x₀ : X}

omit [T2Space X] [ConnectedSpace X] [SecondCountableTopology X]
    [IsManifold LeanEval.Geometry.mℂ 1 X] in
theorem source_mem_nhds (F : LocalContinuousFlow v x₀) : F.source ∈ 𝓝 x₀ :=
  F.isOpen_source.mem_nhds F.mem_source

end LocalContinuousFlow

omit [T2Space X] [ConnectedSpace X] [SecondCountableTopology X] in
set_option backward.isDefEq.respectTransparency false in
/-- A `C¹` ambient vector field on the boundaryless realification of the Riemann surface admits a
jointly continuous local flow through a whole neighborhood of every initial point. -/
theorem exists_localContinuousFlow
    (v : (x : X) → TangentSpace realModel x)
    (hv : ContMDiff realModel
      ((modelWithCornersSelf ℝ ℂ).prod (modelWithCornersSelf ℝ ℂ)) 1
      (fun x => (⟨x, v x⟩ : TangentBundle realModel X)))
    (x₀ : X) :
    Nonempty (LocalContinuousFlow v x₀) := by
  let z₀ : ℂ := extChartAt realModel x₀ x₀
  let v' : ℂ → ℂ := fun z =>
    tangentCoordChange realModel ((extChartAt realModel x₀).symm z) x₀
      ((extChartAt realModel x₀).symm z)
      (v ((extChartAt realModel x₀).symm z))
  have hvAt := hv x₀
  rw [contMDiffAt_iff] at hvAt
  obtain ⟨_hvContinuous, hvCoordinate⟩ := hvAt
  have hv' : ContDiffAt ℝ 1 v' z₀ := by
    change ContDiffAt ℝ 1
      (fun z =>
        tangentCoordChange realModel ((extChartAt realModel x₀).symm z) x₀
          ((extChartAt realModel x₀).symm z)
          (v ((extChartAt realModel x₀).symm z)))
      (extChartAt realModel x₀ x₀)
    exact (hvCoordinate.contDiffAt
      (range_mem_nhds_isInteriorPoint
        (BoundarylessManifold.isInteriorPoint (I := realModel) (x := x₀)))).snd
  obtain ⟨ε, hε, a, r, L, C, hr, hPicard⟩ :=
    IsPicardLindelof.of_contDiffAt_one hv'
  obtain ⟨α, hα, hαContinuous⟩ :=
    (hPicard (0 : ℝ)).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  have hz₀r : z₀ ∈ Metric.closedBall z₀ r := Metric.mem_closedBall_self (by positivity)
  have hαz₀ : α (z₀, 0) = z₀ := by
    simpa using (hα z₀ hz₀r).1
  have hSnhds : Metric.closedBall z₀ r ×ˢ Icc (-ε) ε ∈ 𝓝 (z₀, 0) :=
    prod_mem_nhds (Metric.closedBall_mem_nhds z₀ hr)
      (Icc_mem_nhds (by linarith) (by linarith))
  have hαAt : ContinuousAt α (z₀, 0) :=
    (hαContinuous (z₀, 0) ⟨hz₀r, by constructor <;> linarith⟩).continuousAt
      (by simpa only [zero_sub, zero_add] using hSnhds)
  have hz₀Target : z₀ ∈ interior (extChartAt realModel x₀).target :=
    ((modelWithCornersSelf ℝ ℂ).isInteriorPoint_iff).mp
      (BoundarylessManifold.isInteriorPoint (I := realModel) (x := x₀))
  have hstay : α ⁻¹' interior (extChartAt realModel x₀).target ∈ 𝓝 (z₀, 0) := by
    apply hαAt
    rw [hαz₀]
    exact isOpen_interior.mem_nhds hz₀Target
  have hgood :
      (α ⁻¹' interior (extChartAt realModel x₀).target) ∩
          (Metric.closedBall z₀ r ×ˢ Icc (-ε) ε) ∈ 𝓝 (z₀, 0) :=
    Filter.inter_mem hstay hSnhds
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hgood
  let ρ : ℝ := min (δ / 2) (ε / 2)
  have hρ : 0 < ρ := lt_min (half_pos hδ) (half_pos hε)
  have hρδ : ρ < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hρε : ρ < ε := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)
  let U : Set X := (extChartAt realModel x₀).source ∩
    extChartAt realModel x₀ ⁻¹' Metric.ball z₀ ρ
  have hUopen : IsOpen U :=
    isOpen_extChartAt_preimage' (I := realModel) x₀ Metric.isOpen_ball
  have hx₀U : x₀ ∈ U := by
    refine ⟨mem_extChartAt_source (I := realModel) x₀, ?_⟩
    exact Set.mem_preimage.mpr (Metric.mem_ball_self hρ)
  let Φ : X × ℝ → X := fun yt =>
    (extChartAt realModel x₀).symm
      (α (extChartAt realModel x₀ yt.1, yt.2))
  have hcoord_good {y : X} (hy : y ∈ U) {t : ℝ} (ht : t ∈ Ioo (-ρ) ρ) :
      (α (extChartAt realModel x₀ y, t) ∈
          interior (extChartAt realModel x₀).target) ∧
        (extChartAt realModel x₀ y ∈ Metric.closedBall z₀ r ∧ t ∈ Icc (-ε) ε) := by
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    constructor
    · exact lt_trans hy.2 hρδ
    · rw [Real.dist_eq, sub_zero]
      exact lt_trans (abs_lt.mpr ht) hρδ
  have hΦzero (y : X) (hy : y ∈ U) : Φ (y, 0) = y := by
    have hzero : (0 : ℝ) ∈ Ioo (-ρ) ρ := by simpa using hρ
    have hcoord := hcoord_good hy hzero
    change (extChartAt realModel x₀).symm
      (α (extChartAt realModel x₀ y, 0)) = y
    rw [(hα _ hcoord.2.1).1]
    exact (extChartAt realModel x₀).left_inv hy.1
  have hΦcontinuous : ContinuousOn Φ (U ×ˢ Ioo (-ρ) ρ) := by
    intro yt hyt
    have hcoord := hcoord_good hyt.1 hyt.2
    have hcoordSource :
        (extChartAt realModel x₀ yt.1, yt.2) ∈
          Metric.closedBall z₀ r ×ˢ Icc (-ε) ε := hcoord.2
    have hg : ContinuousWithinAt
        (fun zt : X × ℝ => (extChartAt realModel x₀ zt.1, zt.2))
        (U ×ˢ Ioo (-ρ) ρ) yt := by
      exact ((continuousAt_extChartAt' (I := realModel) hyt.1.1).comp_continuousWithinAt
        continuousWithinAt_fst).prodMk continuousWithinAt_snd
    have hαWithin : ContinuousWithinAt
        (α ∘ fun zt : X × ℝ => (extChartAt realModel x₀ zt.1, zt.2))
        (U ×ˢ Ioo (-ρ) ρ) yt := by
      exact (hαContinuous _ (by simpa only [zero_sub, zero_add] using hcoordSource)).comp hg
        (fun z hz => by
          exact ⟨(hcoord_good hz.1 hz.2).2.1,
            by simpa only [zero_sub, zero_add] using (hcoord_good hz.1 hz.2).2.2⟩)
    have hsymm := continuousAt_extChartAt_symm''
      (I := realModel)
      (show α (extChartAt realModel x₀ yt.1, yt.2) ∈
          (extChartAt realModel x₀).target from interior_subset hcoord.1)
    change ContinuousWithinAt
      ((extChartAt realModel x₀).symm ∘
        (α ∘ fun zt : X × ℝ => (extChartAt realModel x₀ zt.1, zt.2)))
      (U ×ˢ Ioo (-ρ) ρ) yt
    exact ContinuousWithinAt.comp (s := U ×ˢ Ioo (-ρ) ρ) (t := univ)
      hsymm.continuousWithinAt hαWithin (mapsTo_univ _ _)
  refine ⟨{
    source := U
    isOpen_source := hUopen
    mem_source := hx₀U
    timeRadius := ρ
    timeRadius_pos := hρ
    flow := Φ
    continuousOn_flow := hΦcontinuous
    flow_zero := hΦzero
    isMIntegralCurveOn := ?_ }⟩
  intro y hy t ht
  have hcoord := hcoord_good hy ht
  let xₜ : X := (extChartAt realModel x₀).symm
    (α (extChartAt realModel x₀ y, t))
  have hderiv : HasDerivWithinAt
      (fun s => α (extChartAt realModel x₀ y, s))
      (v' (α (extChartAt realModel x₀ y, t)))
      (Icc (-ε) ε) t := by
    simpa only [zero_sub, zero_add] using
      (hα _ hcoord.2.1).2 t (by simpa only [zero_sub, zero_add] using hcoord.2.2)
  have hderivAt := hderiv.hasDerivAt
    (Icc_mem_nhds (lt_trans (neg_lt_neg hρε) ht.1)
      (lt_trans ht.2 hρε))
  have hαTarget : α (extChartAt realModel x₀ y, t) ∈
      (extChartAt realModel x₀).target := interior_subset hcoord.1
  have hxSource : xₜ ∈ (extChartAt realModel x₀).source :=
    (extChartAt realModel x₀).mapsTo_symm hαTarget
  have hxChartSource : xₜ ∈ (extChartAt realModel xₜ).source :=
    mem_extChartAt_source (I := realModel) xₜ
  apply HasMFDerivAt.hasMFDerivWithinAt
  refine ⟨(continuousAt_extChartAt_symm'' (I := realModel) hαTarget).comp'
      (f := fun s : ℝ => α (extChartAt realModel x₀ y, s))
      hderivAt.continuousAt, HasDerivWithinAt.hasFDerivWithinAt ?_⟩
  simp only [mfld_simps, hasDerivWithinAt_univ]
  change HasDerivAt
    ((extChartAt realModel xₜ ∘ (extChartAt realModel x₀).symm) ∘
      fun s => α (extChartAt realModel x₀ y, s))
    (v xₜ) t
  rw [← tangentCoordChange_self (I := realModel) (x := xₜ) (z := xₜ)
      (v := v xₜ) hxChartSource,
    ← tangentCoordChange_comp (x := x₀) ⟨⟨hxChartSource, hxSource⟩, hxChartSource⟩]
  apply HasFDerivAt.comp_hasDerivAt _ _ hderivAt
  rw [← (extChartAt realModel x₀).right_inv hαTarget]
  exact (hasFDerivWithinAt_tangentCoordChange ⟨hxSource, hxChartSource⟩).hasFDerivAt
    (by simp)

omit [ConnectedSpace X] in
/-- The fixed smooth inward-transverse field has a jointly continuous local flow at every ambient
point, with one time interval for a whole open neighborhood of that point. -/
theorem exists_localContinuousFlow_smoothInwardTransverseField
    (K : AmbientC1CompactSurface X) (x₀ : X) :
    Nonempty (LocalContinuousFlow K.smoothInwardTransverseField x₀) :=
  exists_localContinuousFlow K.smoothInwardTransverseField
    (K.smoothInwardTransverseField_contMDiff.of_le (by simp)) x₀

end AmbientC1CompactSurface

end

end Submission
