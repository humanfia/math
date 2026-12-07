import Submission.Port.RealIrreducible
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.CurveGermLift

open Set Filter Function Topology Metric
open scoped ContDiff Manifold

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

/-- A continuous lift into the normalized germ surface is holomorphic as
soon as both its ambient coordinates are holomorphic. -/
theorem contMDiffAt_curveGerm_of_analytic_eval
    {f : ℂ → PowerCurveGerm} {a : ℂ} (hf : ContinuousAt f a)
    (hp : AnalyticAt ℂ (fun w => (f w).val.1.1) a)
    (hq : AnalyticAt ℂ (fun w => (f w).val.1.2) a) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω f a := by
  let M := (f a).representative.1
  let b := (f a).representative.2
  let e := M.chart b
  have hb : M.germ b = f a := (f a).representative_eq
  have hfa : f a ∈ e.source := by
    rw [M.chart_source]
    exact ⟨b, hb⟩
  have heb : e (f a) = (b : ℂ) :=
    (congrArg (fun g => e g) hb.symm).trans (M.chart_apply b b)
  let χ : ℂ → ℂ := fun w => e (f w)
  have hχ : ContinuousAt χ a := (e.continuousAt hfa).comp hf
  have hχb : χ a = b := heb
  have hsrc : ∀ᶠ w in 𝓝 a, f w ∈ e.source := hf.eventually (e.open_source.mem_nhds hfa)
  have hpair : (fun w => (f w).val.1) =ᶠ[𝓝 a] M.eval ∘ χ := by
    filter_upwards [hsrc] with w hw
    have hm : χ w ∈ M.source := by
      have h := e.map_source hw
      rwa [M.chart_target] at h
    have he : f w = M.germ ⟨χ w, hm⟩ :=
      (e.left_inv hw).symm.trans (M.chart_symm_apply b hm)
    exact congrArg (fun g : PowerCurveGerm => g.val.1) he
  have hfil : Filter.map (fun w => (f w).val.1) (𝓝 a) ≤ Filter.map M.eval (𝓝 (b : ℂ)) := by
    rw [Filter.map_congr hpair, ← Filter.map_map]
    apply Filter.map_mono
    change Tendsto χ (𝓝 a) (𝓝 (b : ℂ))
    simpa only [hχb] using hχ.tendsto
  have hbase : (f a).val.1.1 = M.base + (b : ℂ) ^ M.degree :=
    congrArg (fun g : PowerCurveGerm => g.val.1.1) hb.symm
  obtain ⟨ψ, hψ, hψb, hψeq⟩ := analytic_lift_into_power_chart_of_le
    M.degree_one_or_two M.open_source b.property hp hq M.second_analytic M.injective_pair hbase hfil
  have hψmem : ∀ᶠ w in 𝓝 a, ψ w ∈ M.source :=
    hψ.continuousAt.eventually (hψb ▸ M.open_source.mem_nhds b.property)
  have hfe : f =ᶠ[𝓝 a] e.symm ∘ ψ := by
    filter_upwards [hsrc, hpair, hψmem, hψeq] with w hw hpw hψw hew
    have hχw : χ w ∈ M.source := by
      have h := e.map_source hw
      rwa [M.chart_target] at h
    have heq : χ w = ψ w := M.injective_pair hχw hψw
      (hpw.symm.trans (Prod.ext hew.1 hew.2))
    change f w = e.symm (ψ w)
    rw [← heq]
    exact (e.left_inv hw).symm
  have he : e ∈ atlas ℂ PowerCurveGerm := ⟨⟨M, b⟩, rfl⟩
  have ht : ψ a ∈ e.target := by
    rw [M.chart_target, hψb]
    exact b.property
  have hean : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω e.symm (ψ a) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he) ht
  exact (hean.comp a hψ.contDiffAt.contMDiffAt).congr_of_eventuallyEq hfe

/-- Source-chart invariant form of holomorphic lifting through the ambient
normalization evaluation. -/
theorem contMDiffAt_curveGerm_of_eval
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    {f : X → PowerCurveGerm} {a : X} (hf : ContinuousAt f a)
    (hp : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun w => (f w).val.1.1) a)
    (hq : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun w => (f w).val.1.2) a) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω f a := by
  let e := chartAt ℂ a
  have ha : a ∈ e.source := mem_chart_source ℂ a
  have hat : e a ∈ e.target := e.map_source ha
  have hf' : ContinuousAt (f ∘ e.symm) (e a) :=
    hf.comp_of_eq (e.symm.continuousAt hat) (e.left_inv ha)
  have hp' : AnalyticAt ℂ (fun w => (f (e.symm w)).val.1.1) (e a) :=
    RS.contMDiffAt_iff_analyticAt_comp_chartAt.mp hp
  have hq' : AnalyticAt ℂ (fun w => (f (e.symm w)).val.1.2) (e a) :=
    RS.contMDiffAt_iff_analyticAt_comp_chartAt.mp hq
  have hcomp := contMDiffAt_curveGerm_of_analytic_eval hf' hp' hq'
  have he : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω e a :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas a) ha
  apply (hcomp.comp a he).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds ha] with w hw
  simp only [comp_apply, e.left_inv hw]

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
