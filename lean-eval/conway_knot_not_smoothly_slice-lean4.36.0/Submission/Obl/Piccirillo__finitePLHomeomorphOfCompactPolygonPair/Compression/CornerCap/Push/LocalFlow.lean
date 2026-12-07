-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Push/LocalFlow.lean.
import Mathlib

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push

open Set Function Filter Manifold Topology
open scoped ContDiff RealInnerProductSpace

-- Adapted from LeanPool.HopfProblem, Recognition/Smale1.lean,
-- Smale.FlowConstruction.exists_localFlow_in_open.
theorem Smale.FlowConstruction.exists_localFlow_in_open {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {v : E → E} {x₀ : E} (hv : ContDiffAt ℝ 1 v x₀)
    {U : Set E} (hU : IsOpen U) (hxU : x₀ ∈ U) :
    ∃ r > (0 : ℝ),
      ∃ ε > (0 : ℝ),
        ∃ α : E × ℝ → E,
          ContinuousOn α (Metric.ball x₀ r ×ˢ Set.Ioo (-ε) ε) ∧
            ∀ x ∈ Metric.ball x₀ r,
              α (x, 0) = x ∧
                ∀ t ∈ Set.Ioo (-ε) ε,
                  α (x, t) ∈ U ∧ HasDerivAt (fun s => α (x, s)) (v (α (x, t))) t := by
  obtain ⟨ε, hε, a, r, L, K, hr, hpl⟩ := IsPicardLindelof.of_contDiffAt_one hv
  obtain ⟨α, hα, hc⟩ := (hpl 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  simp only [zero_sub, zero_add] at hα hc
  have hr' : (0 : ℝ) < r := hr
  have hc₀ : ContinuousAt α (x₀, 0) :=
    hc.continuousAt
      (prod_mem_nhds (Metric.closedBall_mem_nhds x₀ hr') (Icc_mem_nhds (neg_lt_zero.mpr hε) hε))
  have hα₀ : α (x₀, 0) = x₀ := (hα x₀ (Metric.mem_closedBall_self hr'.le)).1
  have hpre : α ⁻¹' U ∈ 𝓝 (x₀, 0) := hc₀.preimage_mem_nhds (hU.mem_nhds (hα₀.symm ▸ hxU))
  have hD : Metric.ball x₀ (r : ℝ) ×ˢ Set.Ioo (-ε) ε ∈ 𝓝 (x₀, 0) :=
    prod_mem_nhds (Metric.ball_mem_nhds x₀ hr') (Ioo_mem_nhds (neg_lt_zero.mpr hε) hε)
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hD hpre)
  have hs :
    Metric.ball x₀ δ ×ˢ Set.Ioo (-δ) δ ⊆ (Metric.ball x₀ (r : ℝ) ×ˢ Set.Ioo (-ε) ε) ∩ α ⁻¹' U := by
    intro q hq
    apply hδsub
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨hq.1, by simpa only [dist_zero_right, Real.norm_eq_abs] using abs_lt.mpr hq.2⟩
  refine ⟨δ, hδ, δ, hδ, α, hc.mono ?_, ?_⟩
  · intro q hq
    exact ⟨Metric.ball_subset_closedBall (hs hq).1.1, Set.Ioo_subset_Icc_self (hs hq).1.2⟩
  · intro x hx
    have hx₀ : (x, (0 : ℝ)) ∈ Metric.ball x₀ δ ×ˢ Set.Ioo (-δ) δ := ⟨hx, neg_lt_zero.mpr hδ, hδ⟩
    have hx' : x ∈ Metric.closedBall x₀ (r : ℝ) := Metric.ball_subset_closedBall (hs hx₀).1.1
    refine ⟨(hα x hx').1, ?_⟩
    intro t ht
    have hq : (x, t) ∈ Metric.ball x₀ δ ×ˢ Set.Ioo (-δ) δ := ⟨hx, ht⟩
    refine ⟨(hs hq).2, ?_⟩
    have ht' := (hs hq).1.2
    exact ((hα x hx').2 t (Set.Ioo_subset_Icc_self ht')).hasDerivAt (Icc_mem_nhds ht'.1 ht'.2)

-- Adapted from LeanPool.HopfProblem, Recognition/Smale1.lean,
-- Smale.FlowConstruction.coordinateField.
def
    Smale.FlowConstruction.coordinateField {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    (v : (x : M) → TangentSpace 𝓘(ℝ, E) x) (p : M) (y : E) : E :=
  tangentCoordChange 𝓘(ℝ, E) ((chartAt E p).symm y) p ((chartAt E p).symm y)
    (v ((chartAt E p).symm y))

-- Adapted from LeanPool.HopfProblem, Recognition/Smale1.lean,
-- Smale.FlowConstruction.contDiffAt_coordinateField.
theorem Smale.FlowConstruction.contDiffAt_coordinateField {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    {v : (x : M) → TangentSpace 𝓘(ℝ, E) x} {p : M}
    (hv :
      ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).tangent) 1 (fun x => (⟨x, v x⟩ : TangentBundle 𝓘(ℝ, E) M)) p) :
    ContDiffAt ℝ 1 (coordinateField v p) (chartAt E p p) := by
  rw [contMDiffAt_iff] at hv
  have h :=
    hv.2.contDiffAt
      (range_mem_nhds_isInteriorPoint (I := 𝓘(ℝ, E))
        (BoundarylessManifold.isInteriorPoint (x := p)))
  convert h.snd using 1 <;> rfl

-- Adapted from LeanPool.HopfProblem, Recognition/Smale1.lean,
-- Smale.FlowConstruction.coordinateField_eq_mfderiv.
theorem Smale.FlowConstruction.coordinateField_eq_mfderiv {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    (v : (x : M) → TangentSpace 𝓘(ℝ, E) x) (p : M) {y : E} (hy : y ∈ (chartAt E p).target) :
    coordinateField v p y =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p) ((chartAt E p).symm y) (v ((chartAt E p).symm y)) := by
  rw [mfderiv_chartAt_eq_tangentCoordChange ((chartAt E p).map_target hy)]
  rfl

-- Adapted from LeanPool.HopfProblem, Recognition/Smale1.lean,
-- Smale.FlowConstruction.mfderiv_symm_coordinateField.
theorem Smale.FlowConstruction.mfderiv_symm_coordinateField {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    (v : (x : M) → TangentSpace 𝓘(ℝ, E) x) (p : M) {y : E} (hy : y ∈ (chartAt E p).target) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p).symm y
        ((NormedSpace.fromTangentSpace y).symm (coordinateField v p y)) =
      v ((chartAt E p).symm y) := by
  let e := chartAt E p
  have he := (mdifferentiable_chart (I := 𝓘(ℝ, E)) p).symm_comp_deriv (e.map_target hy)
  rw [e.right_inv hy] at he
  rw [coordinateField_eq_mfderiv v p hy]
  exact congrArg (fun A : E →L[ℝ] E => A (v (e.symm y))) he

-- Adapted from LeanPool.HopfProblem, Recognition/Smale1.lean,
-- Smale.FlowConstruction.hasMFDerivAt_lift_coordinateCurve.
theorem Smale.FlowConstruction.hasMFDerivAt_lift_coordinateCurve {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) 1 M] {v : (x : M) → TangentSpace 𝓘(ℝ, E) x} {p : M} {α : ℝ → E} {t : ℝ}
    (hα : HasDerivAt α (coordinateField v p (α t)) t) (ht : α t ∈ (chartAt E p).target) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ((chartAt E p).symm ∘ α) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (v ((chartAt E p).symm (α t)))) := by
  have hi := ((mdifferentiable_chart (I := 𝓘(ℝ, E)) p).mdifferentiableAt_symm ht).hasMFDerivAt
  have h := hi.comp t hα.hasFDerivAt.hasMFDerivAt
  apply h.congr_mfderiv
  apply ContinuousLinearMap.ext
  intro a
  change
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p).symm (α t))
        ((NormedSpace.fromTangentSpace t a) •
          (NormedSpace.fromTangentSpace (α t)).symm (coordinateField v p (α t))) =
      (NormedSpace.fromTangentSpace t a) • v ((chartAt E p).symm (α t))
  rw [map_smul, mfderiv_symm_coordinateField v p ht]

-- Adapted from LeanPool.HopfProblem, Recognition/Smale1.lean,
-- Smale.FlowConstruction.exists_manifoldLocalFlow.
theorem Smale.FlowConstruction.exists_manifoldLocalFlow {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) 1 M] {v : (x : M) → TangentSpace 𝓘(ℝ, E) x} (p : M)
    (hv :
      ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).tangent) 1 (fun x => (⟨x, v x⟩ : TangentBundle 𝓘(ℝ, E) M)) p) :
    ∃ U : Set M,
      IsOpen U ∧
        p ∈ U ∧
          ∃ ε > (0 : ℝ),
            ∃ F : M × ℝ → M,
              ContinuousOn F (U ×ˢ Set.Ioo (-ε) ε) ∧
                ∀ x ∈ U,
                  F (x, 0) = x ∧ IsMIntegralCurveOn (fun t => F (x, t)) v (Set.Ioo (-ε) ε) := by
  let e := chartAt E p
  obtain ⟨r, hr, ε, hε, α, hαc, hα⟩ :=
    exists_localFlow_in_open (contDiffAt_coordinateField hv) e.open_target
      (e.map_source (mem_chart_source E p))
  let U : Set M := e.source ∩ e ⁻¹' Metric.ball (e p) r
  have hU : IsOpen U := e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
  have hpU : p ∈ U := ⟨mem_chart_source E p, Metric.mem_ball_self hr⟩
  let F : M × ℝ → M := fun q => e.symm (α (e q.1, q.2))
  have hc : ContinuousOn (fun q : M × ℝ => (e q.1, q.2)) (U ×ˢ Set.Ioo (-ε) ε) :=
    (e.continuousOn.comp (continuous_fst.continuousOn (s := U ×ˢ Set.Ioo (-ε) ε)) (fun _ hq => hq.1.1)).prodMk
      continuous_snd.continuousOn
  have hd :
    Set.MapsTo (fun q : M × ℝ => (e q.1, q.2)) (U ×ˢ Set.Ioo (-ε) ε)
      (Metric.ball (e p) r ×ˢ Set.Ioo (-ε) ε) :=
    fun _ hq => ⟨hq.1.2, hq.2⟩
  have hFc : ContinuousOn F (U ×ˢ Set.Ioo (-ε) ε) :=
    e.symm.continuousOn.comp (hαc.comp hc hd) (fun q hq => ((hα (e q.1) hq.1.2).2 q.2 hq.2).1)
  refine ⟨U, hU, hpU, ε, hε, F, hFc, ?_⟩
  intro x hx
  refine ⟨?_, ?_⟩
  · change e.symm (α (e x, 0)) = x
    rw [(hα (e x) hx.2).1, e.left_inv hx.1]
  · intro t ht
    have hcurve := (hα (e x) hx.2).2 t ht
    exact (hasMFDerivAt_lift_coordinateCurve hcurve.2 hcurve.1).hasMFDerivWithinAt

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push
