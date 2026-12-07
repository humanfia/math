import Submission.LocalManifoldFlow
import Submission.ODE.InitialCondition

open LeanEval.Geometry
open scoped Manifold ContDiff Topology

namespace Submission

open Set

noncomputable section

namespace AmbientC1CompactSurface

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [SecondCountableTopology X] [ChartedSpace ℂ X] [IsManifold mℂ 1 X]

local notation "realModel" => modelWithCornersSelf ℝ ℂ
local notation "realLine" => modelWithCornersSelf ℝ ℝ

local instance localC1FlowRealManifold : IsManifold realModel 1 X :=
  complex_c1_manifold_is_real_c1

local instance localC1FlowBoundaryless : BoundarylessManifold realModel X := by
  infer_instance

/-- A local family of integral curves which is jointly `C¹` in its initial point and time. -/
structure LocalC1Flow (v : (x : X) → TangentSpace realModel x) (x₀ : X) where
  source : Set X
  isOpen_source : IsOpen source
  mem_source : x₀ ∈ source
  timeRadius : ℝ
  timeRadius_pos : 0 < timeRadius
  flow : X × ℝ → X
  contMDiffOn_flow : ContMDiffOn ((modelWithCornersSelf ℝ ℂ).prod realLine) realModel 1 flow
    (source ×ˢ Ioo (-timeRadius) timeRadius)
  flow_zero : ∀ y ∈ source, flow (y, 0) = y
  isMIntegralCurveOn : ∀ y ∈ source,
    IsMIntegralCurveOn (fun t => flow (y, t)) v (Ioo (-timeRadius) timeRadius)

namespace LocalC1Flow

variable {v : (x : X) → TangentSpace realModel x} {x₀ : X}

omit [T2Space X] [ConnectedSpace X] [SecondCountableTopology X]
    [IsManifold mℂ 1 X] in
theorem source_mem_nhds (F : LocalC1Flow v x₀) : F.source ∈ nhds x₀ :=
  F.isOpen_source.mem_nhds F.mem_source

omit [T2Space X] [ConnectedSpace X] [SecondCountableTopology X]
    [IsManifold mℂ 1 X] in
theorem continuousOn_flow (F : LocalC1Flow v x₀) :
    ContinuousOn F.flow (F.source ×ˢ Ioo (-F.timeRadius) F.timeRadius) :=
  F.contMDiffOn_flow.continuousOn

end LocalC1Flow

omit [T2Space X] [ConnectedSpace X] [SecondCountableTopology X] in
set_option backward.isDefEq.respectTransparency false in
theorem exists_localC1Flow
    (v : (x : X) → TangentSpace realModel x)
    (hv : ContMDiff realModel ((modelWithCornersSelf ℝ ℂ).prod realModel) 1
      (fun x => (⟨x, v x⟩ : TangentBundle realModel X)))
    (x₀ : X) : Nonempty (LocalC1Flow v x₀) := by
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
  obtain ⟨s, hsOpen, hz₀s, hvOn⟩ :=
    ContDiffWithinAt.contDiffOn' (s := (univ : Set ℂ))
      (m := (1 : ℕ∞)) le_rfl (by simp) hv'.contDiffWithinAt
  have hsNhds : insert z₀ univ ∩ s ∈ nhds z₀ := by
    simpa only [insert_eq_of_mem (mem_univ z₀), univ_inter] using
      hsOpen.mem_nhds hz₀s
  obtain ⟨α, hαC1, hαzero, _hαadd, hαderiv⟩ :=
    ODE.exists_contDiffAt_localFlow (n := (0 : ℕ∞)) v'
      (by
        convert hvOn using 1
        norm_num)
      hsNhds
  have hαC1near : ∀ᶠ p in nhds ((z₀, 0) : ℂ × ℝ),
      ContDiffAt ℝ 1 (fun q : ℂ × ℝ => α q.1 q.2) p :=
    hαC1.eventually (by norm_num)
  have hz₀Target : z₀ ∈ interior (extChartAt realModel x₀).target :=
    ((modelWithCornersSelf ℝ ℂ).isInteriorPoint_iff).mp
      (BoundarylessManifold.isInteriorPoint (I := realModel) (x := x₀))
  have hαAt : ContinuousAt (fun q : ℂ × ℝ => α q.1 q.2) (z₀, 0) :=
    hαC1.continuousAt
  have hstay : (fun q : ℂ × ℝ => α q.1 q.2) ⁻¹'
      interior (extChartAt realModel x₀).target ∈ nhds (z₀, 0) := by
    apply hαAt
    simpa only [hαzero] using isOpen_interior.mem_nhds hz₀Target
  have hgood :
      ((fun q : ℂ × ℝ => α q.1 q.2) ⁻¹'
          interior (extChartAt realModel x₀).target) ∩
        {p | ContDiffAt ℝ 1 (fun q : ℂ × ℝ => α q.1 q.2) p} ∩
        {p | HasDerivAt (α p.1) (v' (α p.1 p.2)) p.2} ∈ nhds (z₀, 0) :=
    Filter.inter_mem (Filter.inter_mem hstay hαC1near) hαderiv
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hgood
  let ρ : ℝ := δ / 2
  have hρ : 0 < ρ := half_pos hδ
  have hρδ : ρ < δ := half_lt_self hδ
  let U : Set X := (extChartAt realModel x₀).source ∩
    extChartAt realModel x₀ ⁻¹' Metric.ball z₀ ρ
  have hUopen : IsOpen U :=
    isOpen_extChartAt_preimage' (I := realModel) x₀ Metric.isOpen_ball
  have hx₀U : x₀ ∈ U := by
    exact ⟨mem_extChartAt_source (I := realModel) x₀,
      Set.mem_preimage.mpr (Metric.mem_ball_self hρ)⟩
  let Φ : X × ℝ → X := fun yt =>
    (extChartAt realModel x₀).symm (α (extChartAt realModel x₀ yt.1) yt.2)
  have hcoord_good {y : X} (hy : y ∈ U) {t : ℝ} (ht : t ∈ Ioo (-ρ) ρ) :
      (α (extChartAt realModel x₀ y) t ∈
          interior (extChartAt realModel x₀).target) ∧
        ContDiffAt ℝ 1 (fun q : ℂ × ℝ => α q.1 q.2)
          (extChartAt realModel x₀ y, t) ∧
        HasDerivAt (α (extChartAt realModel x₀ y))
          (v' (α (extChartAt realModel x₀ y) t)) t := by
    have hmem := hball (show
        (extChartAt realModel x₀ y, t) ∈ Metric.ball (z₀, 0) δ by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨lt_trans hy.2 hρδ,
        lt_trans (by simpa only [Real.dist_eq, sub_zero] using abs_lt.mpr ht) hρδ⟩)
    exact ⟨hmem.1.1, hmem.1.2, hmem.2⟩
  have hΦzero (y : X) (hy : y ∈ U) : Φ (y, 0) = y := by
    change (extChartAt realModel x₀).symm
      (α (extChartAt realModel x₀ y) 0) = y
    rw [hαzero]
    exact (extChartAt realModel x₀).left_inv hy.1
  have hΦC1 : ContMDiffOn ((modelWithCornersSelf ℝ ℂ).prod realLine) realModel 1 Φ
      (U ×ˢ Ioo (-ρ) ρ) := by
    intro yt hyt
    have hcoord := hcoord_good hyt.1 hyt.2
    have hchartSource : yt.1 ∈ (chartAt ℂ x₀).source := by
      simpa only [extChartAt_source] using hyt.1.1
    have hchart : ContMDiffAt ((modelWithCornersSelf ℝ ℂ).prod realLine)
        (modelWithCornersSelf ℝ ℂ) 1
        (fun q : X × ℝ => extChartAt realModel x₀ q.1) yt :=
      (contMDiffAt_extChartAt' hchartSource).comp yt
        (contMDiffAt_fst (I := realModel) (J := realLine))
    have hg : ContMDiffAt ((modelWithCornersSelf ℝ ℂ).prod realLine)
        (modelWithCornersSelf ℝ (ℂ × ℝ)) 1
        (fun q : X × ℝ => (extChartAt realModel x₀ q.1, q.2)) yt :=
      hchart.prodMk_space (contMDiffAt_snd (I := realModel) (J := realLine))
    have hαAt' : ContMDiffAt (modelWithCornersSelf ℝ (ℂ × ℝ))
        (modelWithCornersSelf ℝ ℂ) 1
        (fun q : ℂ × ℝ => α q.1 q.2)
        (extChartAt realModel x₀ yt.1, yt.2) := by
      exact hcoord.2.1.contMDiffAt
    have hcomp : ContMDiffAt ((modelWithCornersSelf ℝ ℂ).prod realLine)
        (modelWithCornersSelf ℝ ℂ) 1
        ((fun q : ℂ × ℝ => α q.1 q.2) ∘
          fun q : X × ℝ => (extChartAt realModel x₀ q.1, q.2)) yt :=
      hαAt'.comp yt hg
    have hinv : ContMDiffAt (modelWithCornersSelf ℝ ℂ) realModel 1
        (extChartAt realModel x₀).symm
        (α (extChartAt realModel x₀ yt.1) yt.2) :=
      (contMDiffOn_extChartAt_symm x₀ _ (interior_subset hcoord.1)).contMDiffAt
        (isOpen_extChartAt_target x₀ |>.mem_nhds
          (interior_subset hcoord.1))
    exact (hinv.comp yt hcomp).contMDiffWithinAt
  refine ⟨{
    source := U
    isOpen_source := hUopen
    mem_source := hx₀U
    timeRadius := ρ
    timeRadius_pos := hρ
    flow := Φ
    contMDiffOn_flow := hΦC1
    flow_zero := hΦzero
    isMIntegralCurveOn := ?_ }⟩
  intro y hy t ht
  have hcoord := hcoord_good hy ht
  let xₜ : X := (extChartAt realModel x₀).symm
    (α (extChartAt realModel x₀ y) t)
  have hderivAt := hcoord.2.2
  have hαTarget : α (extChartAt realModel x₀ y) t ∈
      (extChartAt realModel x₀).target := interior_subset hcoord.1
  have hxSource : xₜ ∈ (extChartAt realModel x₀).source :=
    (extChartAt realModel x₀).mapsTo_symm hαTarget
  have hxChartSource : xₜ ∈ (extChartAt realModel xₜ).source :=
    mem_extChartAt_source (I := realModel) xₜ
  apply HasMFDerivAt.hasMFDerivWithinAt
  refine ⟨(continuousAt_extChartAt_symm'' (I := realModel) hαTarget).comp'
      (f := fun s : ℝ => α (extChartAt realModel x₀ y) s)
      hderivAt.continuousAt, HasDerivWithinAt.hasFDerivWithinAt ?_⟩
  simp only [mfld_simps, hasDerivWithinAt_univ]
  change HasDerivAt
    ((extChartAt realModel xₜ ∘ (extChartAt realModel x₀).symm) ∘
      fun s => α (extChartAt realModel x₀ y) s)
    (v xₜ) t
  rw [← tangentCoordChange_self (I := realModel) (x := xₜ) (z := xₜ)
      (v := v xₜ) hxChartSource,
    ← tangentCoordChange_comp (x := x₀) ⟨⟨hxChartSource, hxSource⟩, hxChartSource⟩]
  apply HasFDerivAt.comp_hasDerivAt _ _ hderivAt
  rw [← (extChartAt realModel x₀).right_inv hαTarget]
  exact (hasFDerivWithinAt_tangentCoordChange ⟨hxSource, hxChartSource⟩).hasFDerivAt
    (by simp)

omit [ConnectedSpace X] in
/-- The fixed smooth inward-transverse field has a jointly `C¹` local flow at every ambient
point, on one product neighborhood of that point and time zero. -/
theorem exists_localC1Flow_smoothInwardTransverseField
    (K : AmbientC1CompactSurface X) (x₀ : X) :
    Nonempty (LocalC1Flow K.smoothInwardTransverseField x₀) :=
  exists_localC1Flow K.smoothInwardTransverseField
    (K.smoothInwardTransverseField_contMDiff.of_le (by simp)) x₀

end AmbientC1CompactSurface

end

end Submission
