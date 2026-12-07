import Submission.Port.RealIrreducible
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.PathCoverTopology
import Submission.LeanPool.JacobianDiffgeo.Surface.ChartedSpaceKit
import Submission.LeanPool.JacobianDiffgeo.Surface.InverseFunction
import Submission.LeanPool.Rado.Surface.Assembly
import Mathlib.Analysis.Convex.Contractible

-- v4.36 port: noncomputable section
noncomputable section


open Set Filter Function Topology Metric
open scoped ContDiff Manifold

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

noncomputable section

/-- Complex charts provide the simply connected neighborhoods needed by
the explicit universal path cover. -/
theorem complex_simply_connected_neighborhood {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] (x : X) : ∃ U : PathCoverDomain X, x ∈ U.carrier := by
  let e := chartAt ℂ x
  have hx : x ∈ e.source := mem_chart_source ℂ x
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp e.open_target (e x) (e.map_source hx)
  let B : Set ℂ := ball (e x) r
  have hBo : IsOpen B := isOpen_ball
  have hBc : ContractibleSpace B := (convex_ball (e x) r).contractibleSpace
    ⟨e x, mem_ball_self hr⟩
  letI : ContractibleSpace B := hBc
  let W := e.symm '' B
  have hWo : IsOpen W := e.symm.isOpen_image_of_subset_source hBo hb
  let k : B ≃ₜ W := e.symm.homeomorphOfImageSubsetSource hb rfl
  have hWc : SimplyConnectedSpace W := k.symm.toHomotopyEquiv.simplyConnectedSpace
  exact ⟨⟨W, hWo, hWc⟩, e x, mem_ball_self hr, e.left_inv hx⟩

section ComplexCover

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [ConnectedSpace X]

local instance : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace ℂ X
local instance : PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace

theorem PathCover.complex_covering (a : X) :
    IsCoveringMap (PathCover.proj : PathCover a → X) :=
  PathCover.isCoveringMap a complex_simply_connected_neighborhood

theorem PathCover.complex_proj_surjective (a : X) :
    Surjective (PathCover.proj : PathCover a → X) := PathCover.proj_surjective a

scoped instance instPathCoverComplexSimplyConnected (a : X) : SimplyConnectedSpace (PathCover a) :=
  PathCover.simplyConnectedSpace a complex_simply_connected_neighborhood

scoped instance instPathCoverComplexT2 [T2Space X] (a : X) : T2Space (PathCover a) :=
  PathCover.t2Space a complex_simply_connected_neighborhood

def PathCover.complexChart (a : X) (p : PathCover a) :
    OpenPartialHomeomorph (PathCover a) ℂ :=
  ((complex_covering a).isLocalHomeomorph.localInverseAt p).symm.trans (chartAt ℂ p.proj)

theorem PathCover.mem_complexChart_source (a : X) (p : PathCover a) :
    p ∈ (complexChart a p).source := by
  simp [complexChart, OpenPartialHomeomorph.trans_source, mem_chart_source]

theorem PathCover.complexChart_apply (a : X) (p q : PathCover a) :
    complexChart a p q = chartAt ℂ p.proj q.proj := by
  simp [complexChart, OpenPartialHomeomorph.trans_apply]

theorem PathCover.proj_complexChart_symm (a : X) (p : PathCover a)
    {z : ℂ} (hz : z ∈ (complexChart a p).target) :
    ((complexChart a p).symm z).proj = (chartAt ℂ p.proj).symm z := by
  let h := (complex_covering a).isLocalHomeomorph
  have hs : (chartAt ℂ p.proj).symm z ∈ (h.localInverseAt p).source := hz.2
  change PathCover.proj (h.localInverseAt p ((chartAt ℂ p.proj).symm z)) = _
  exact h.apply_localInverseAt_of_mem hs

theorem PathCover.complexChart_target_subset (a : X) (p : PathCover a) :
    (complexChart a p).target ⊆ (chartAt ℂ p.proj).target := fun _ hz => hz.1

scoped instance instPathCoverComplexChartedSpace (a : X) : ChartedSpace ℂ (PathCover a) where
  atlas := range (PathCover.complexChart a)
  chartAt := PathCover.complexChart a
  mem_chart_source := PathCover.mem_complexChart_source a
  chart_mem_atlas p := mem_range_self p

variable [IsManifold 𝓘(ℂ) ω X]

theorem PathCover.analytic_complexChart_transition (a : X) (p q : PathCover a) :
    AnalyticOnNhd ℂ ((complexChart a p).symm.trans (complexChart a q))
      ((complexChart a p).symm.trans (complexChart a q)).source := by
  let T := (complexChart a p).symm.trans (complexChart a q)
  intro z hz
  have hzP : z ∈ (chartAt ℂ p.proj).target := complexChart_target_subset a p hz.1
  have hzQ : (chartAt ℂ p.proj).symm z ∈ (chartAt ℂ q.proj).source := by
    have h := hz.2.2
    change ((complex_covering a).isLocalHomeomorph.localInverseAt q).symm
      ((complexChart a p).symm z) ∈ (chartAt ℂ q.proj).source at h
    rw [(complex_covering a).isLocalHomeomorph.localInverseAt_symm q,
      proj_complexChart_symm a p hz.1] at h
    exact h
  have hs : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (chartAt ℂ p.proj).symm z :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) hzP
  have ht : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (chartAt ℂ q.proj)
      ((chartAt ℂ p.proj).symm z) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) hzQ
  have ha : AnalyticAt ℂ ((chartAt ℂ q.proj) ∘ (chartAt ℂ p.proj).symm) z :=
    (ht.comp z hs).contDiffAt.analyticAt
  apply ha.congr
  filter_upwards [T.open_source.mem_nhds hz] with w hw
  change chartAt ℂ q.proj ((chartAt ℂ p.proj).symm w) =
    complexChart a q ((complexChart a p).symm w)
  rw [complexChart_apply, proj_complexChart_symm a p hw.1]

scoped instance instPathCoverComplexIsManifold (a : X) : IsManifold 𝓘(ℂ) ω (PathCover a) := by
  apply RS.isManifold_of_analyticOn_transitions
  rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
  exact PathCover.analytic_complexChart_transition a p q

theorem PathCover.written_proj_eventually_id (a : X) (p : PathCover a) :
    writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) p (PathCover.proj : PathCover a → X)
      =ᶠ[𝓝 (extChartAt 𝓘(ℂ) p p)] id := by
  have hp : p ∈ (complexChart a p).source := mem_complexChart_source a p
  have hpt : complexChart a p p ∈ (complexChart a p).target :=
    (complexChart a p).map_source hp
  change ∀ᶠ z in 𝓝 (complexChart a p p),
    chartAt ℂ p.proj (((complexChart a p).symm z).proj) = z
  filter_upwards [(complexChart a p).open_target.mem_nhds hpt] with z hz
  rw [proj_complexChart_symm a p hz]
  exact (chartAt ℂ p.proj).right_inv (complexChart_target_subset a p hz)

theorem PathCover.contMDiff_proj (a : X) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (PathCover.proj : PathCover a → X) := by
  intro p
  apply RS.contMDiffAt_iff_analyticAt_writtenInExtChartAt.mpr
  refine ⟨(continuous_proj a).continuousAt, ?_⟩
  exact analyticAt_id.congr (written_proj_eventually_id a p).symm

theorem PathCover.mfderiv_proj_ne_zero (a : X) (p : PathCover a) :
    mfderiv 𝓘(ℂ) 𝓘(ℂ) (PathCover.proj : PathCover a → X) p ≠ 0 := by
  apply (RS.mfderiv_ne_zero_iff_deriv_ne_zero
    ((contMDiff_proj a p).mdifferentiableAt (by simp))).mpr
  rw [(written_proj_eventually_id a p).deriv_eq, deriv_id]
  exact one_ne_zero

scoped instance instPathCoverComplexSecondCountable [T2Space X] (a : X) :
    SecondCountableTopology (PathCover a) :=
  Rado.secondCountableTopology_of_riemannSurface

end ComplexCover

end

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
