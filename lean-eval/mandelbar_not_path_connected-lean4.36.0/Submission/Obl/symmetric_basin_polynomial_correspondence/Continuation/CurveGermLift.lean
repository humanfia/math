import Submission.Port.RealIrreducible
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.CurveGermCenters
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.CurveGermCharts
import Submission.LeanPool.JacobianDiffgeo.Surface.Bridges

open Set Filter Function Topology Metric
open scoped ContDiff Manifold

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

noncomputable def QuadraticPairNormalization.parameter {p q : ℂ → ℂ} {a : ℂ}
    (L : QuadraticPairNormalization p q a) (t : ℂ) : ℂ :=
  L.coordinate t ^ L.ramification

theorem QuadraticPairNormalization.parameter_zero {p q : ℂ → ℂ} {a : ℂ}
    (L : QuadraticPairNormalization p q a) : L.parameter a = 0 := by
  have hn : L.ramification ≠ 0 := by have := L.ramification_one_or_two; omega
  simp only [parameter, L.coordinate_zero, zero_pow hn]

theorem QuadraticPairNormalization.analytic_parameter {p q : ℂ → ℂ} {a : ℂ}
    (L : QuadraticPairNormalization p q a) :
    AnalyticOnNhd ℂ L.parameter L.coordinate.source := by
  intro t ht
  exact (L.coordinate_analytic t ht).pow _

theorem QuadraticPairNormalization.map_parameter_nhds {p q : ℂ → ℂ} {a : ℂ}
    (L : QuadraticPairNormalization p q a) {t : ℂ} (ht : t ∈ L.coordinate.source) :
    Filter.map L.parameter (𝓝 t) = 𝓝 (L.parameter t) := by
  have hn : L.ramification ≠ 0 := by have := L.ramification_one_or_two; omega
  letI : NeZero L.ramification := ⟨hn⟩
  change Filter.map ((fun s : ℂ => s ^ L.ramification) ∘ L.coordinate) (𝓝 t) = _
  rw [← Filter.map_map, L.coordinate.map_nhds_eq ht,
    (Complex.isOpenQuotientMap_pow L.ramification).map_nhds_eq]
  rfl

/-- A normalization gives a chart expression for every sufficiently nearby
image germ, not just for its center. -/
theorem QuadraticPairNormalization.local_germData {p q : ℂ → ℂ} {a : ℂ}
    (L : QuadraticPairNormalization p q a) :
    ∀ᶠ t in 𝓝 a, t ∈ L.coordinate.source ∧ L.parameter t ∈ L.curveModel.source ∧
      ((p t, q t), Filter.map (fun w => (p w, q w)) (𝓝 t)) =
        L.curveModel.germData (L.parameter t) := by
  have he : (fun w => (p w, q w)) =ᶠ[𝓝 a] L.curveModel.eval ∘ L.parameter := by
    filter_upwards [L.parametrizes] with t ht
    rw [L.curveModel_eval]
    exact Prod.ext ht.1 ht.2
  have hpar : Tendsto L.parameter (𝓝 a) (𝓝 0) := by
    simpa only [L.parameter_zero] using (L.analytic_parameter a L.mem_source).continuousAt.tendsto
  have hm : ∀ᶠ t in 𝓝 a, L.parameter t ∈ L.curveModel.source :=
    hpar.eventually (L.curveModel.open_source.mem_nhds L.curveModel_zero_mem)
  filter_upwards [L.coordinate.open_source.mem_nhds L.mem_source, hm, he,
    he.eventually_nhds] with t ht htm hte hnear
  refine ⟨ht, htm, Prod.ext hte ?_⟩
  change Filter.map (fun w => (p w, q w)) (𝓝 t) =
    Filter.map L.curveModel.eval (𝓝 (L.parameter t))
  rw [Filter.map_congr hnear, ← Filter.map_map, L.map_parameter_nhds ht]

/-- A map into the germ space with the expected ambient data is locally
the analytic normalization parameter followed by an inverse chart. -/
theorem germ_lift_local_chart {p q : ℂ → ℂ} {f : ℂ → PowerCurveGerm} {a : ℂ}
    (L : QuadraticPairNormalization p q a)
    (hf : ∀ᶠ t in 𝓝 a,
      (f t).val = ((p t, q t), Filter.map (fun w => (p w, q w)) (𝓝 t))) :
    f =ᶠ[𝓝 a]
      (L.curveModel.chart ⟨0, L.curveModel_zero_mem⟩).symm ∘ L.parameter := by
  filter_upwards [hf, L.local_germData] with t ht hloc
  rw [comp_apply, L.curveModel.chart_symm_apply _ hloc.2.1]
  exact Subtype.ext (ht.trans hloc.2.2)

/-- The lift of an analytic parametrization into the normalized germ space
is holomorphic, including where the original parametrization is ramified. -/
theorem contMDiffAt_germ_lift {p q : ℂ → ℂ} {f : ℂ → PowerCurveGerm} {a : ℂ}
    (hp : AnalyticAt ℂ p a) (hq : AnalyticAt ℂ q a)
    (horder : analyticOrderAt (fun t => p t - p a) a = 1 ∨
      analyticOrderAt (fun t => p t - p a) a = 2)
    (hf : ∀ᶠ t in 𝓝 a,
      (f t).val = ((p t, q t), Filter.map (fun w => (p w, q w)) (𝓝 t))) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω f a := by
  obtain ⟨L⟩ := exists_quadratic_pair_normalization hp hq horder
  let e := L.curveModel.chart ⟨0, L.curveModel_zero_mem⟩
  have he : e ∈ atlas ℂ PowerCurveGerm := ⟨⟨L.curveModel, ⟨0, L.curveModel_zero_mem⟩⟩, rfl⟩
  have ht : L.parameter a ∈ e.target := by
    rw [L.parameter_zero, PowerCurveModel.chart_target]
    exact L.curveModel_zero_mem
  have hs : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω e.symm (L.parameter a) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he) ht
  have hp' : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω L.parameter a :=
    (L.analytic_parameter a L.mem_source).contDiffAt.contMDiffAt
  exact (hs.comp a hp').congr_of_eventuallyEq (germ_lift_local_chart L hf)

/-- Such lifts are open at every point: ramification does not shrink
neighborhoods in the normalized surface. -/
theorem map_nhds_germ_lift {p q : ℂ → ℂ} {f : ℂ → PowerCurveGerm} {a : ℂ}
    (hp : AnalyticAt ℂ p a) (hq : AnalyticAt ℂ q a)
    (horder : analyticOrderAt (fun t => p t - p a) a = 1 ∨
      analyticOrderAt (fun t => p t - p a) a = 2)
    (hf : ∀ᶠ t in 𝓝 a,
      (f t).val = ((p t, q t), Filter.map (fun w => (p w, q w)) (𝓝 t))) :
    Filter.map f (𝓝 a) = 𝓝 (f a) := by
  obtain ⟨L⟩ := exists_quadratic_pair_normalization hp hq horder
  let e := L.curveModel.chart ⟨0, L.curveModel_zero_mem⟩
  have ht : L.parameter a ∈ e.target := by
    rw [L.parameter_zero, PowerCurveModel.chart_target]
    exact L.curveModel_zero_mem
  have he := germ_lift_local_chart L hf
  rw [Filter.map_congr he, ← Filter.map_map, L.map_parameter_nhds L.mem_source,
    e.symm.map_nhds_eq ht]
  exact congrArg nhds he.eq_of_nhds.symm

/-- Evaluation of an inverse normalization chart is its analytic
parametrization in the ambient plane. -/
theorem PowerCurveModel.analytic_eval_chart_symm (M : PowerCurveModel) (t₀ : M.source) :
    AnalyticOnNhd ℂ (fun t => ((M.chart t₀).symm t).val.1) M.source := by
  intro t ht
  apply (M.eval_analytic t ht).congr
  filter_upwards [M.open_source.mem_nhds ht] with w hw
  rw [M.chart_symm_apply t₀ hw]
  rfl

/-- Both ambient coordinate functions on the germ surface are holomorphic. -/
theorem PowerCurveGerm.contMDiff_eval :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ) ω (fun g : PowerCurveGerm => g.val.1) := by
  intro g
  apply RS.contMDiffAt_iff_analyticAt_comp_chartAt.mpr
  let M := g.representative.1
  let t₀ := g.representative.2
  have hg : M.germ t₀ = g := g.representative_eq
  change AnalyticAt ℂ ((fun u : PowerCurveGerm => u.val.1) ∘ (M.chart t₀).symm)
    (M.chart t₀ g)
  rw [← hg, M.chart_apply]
  exact M.analytic_eval_chart_symm t₀ t₀ t₀.property

/-- An analytic pair on an open set whose first coordinate has local degree
one or two. Its lift may itself ramify in the normalized germ surface. -/
structure SimpleAnalyticPair where
  first : ℂ → ℂ
  second : ℂ → ℂ
  domain : Set ℂ
  open_domain : IsOpen domain
  basepoint : ℂ
  base_mem : basepoint ∈ domain
  analytic_first : AnalyticOnNhd ℂ first domain
  analytic_second : AnalyticOnNhd ℂ second domain
  first_order : ∀ t ∈ domain,
    analyticOrderAt (fun w => first w - first t) t = 1 ∨
      analyticOrderAt (fun w => first w - first t) t = 2

noncomputable def SimpleAnalyticPair.germAt (P : SimpleAnalyticPair)
    (t : ℂ) (ht : t ∈ P.domain) : PowerCurveGerm :=
  ⟨((P.first t, P.second t), Filter.map (fun w => (P.first w, P.second w)) (𝓝 t)), by
    obtain ⟨M, hM0, hMe⟩ := exists_power_curve_model (P.analytic_first t ht)
      (P.analytic_second t ht) (P.first_order t ht)
    exact ⟨M, 0, hM0, hMe⟩⟩

/-- Outside its domain the lift is assigned the germ at the marked base point. -/
noncomputable def SimpleAnalyticPair.lift (P : SimpleAnalyticPair) (t : ℂ) : PowerCurveGerm := by
  classical
  exact if ht : t ∈ P.domain then P.germAt t ht else P.germAt P.basepoint P.base_mem

theorem SimpleAnalyticPair.lift_val (P : SimpleAnalyticPair) {t : ℂ} (ht : t ∈ P.domain) :
    (P.lift t).val = ((P.first t, P.second t),
      Filter.map (fun w => (P.first w, P.second w)) (𝓝 t)) := by
  unfold lift
  split
  · rfl
  · contradiction

theorem SimpleAnalyticPair.contMDiffAt_lift (P : SimpleAnalyticPair)
    {t : ℂ} (ht : t ∈ P.domain) : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω P.lift t := by
  apply contMDiffAt_germ_lift (P.analytic_first t ht) (P.analytic_second t ht) (P.first_order t ht)
  filter_upwards [P.open_domain.mem_nhds ht] with w hw
  exact P.lift_val hw

theorem SimpleAnalyticPair.map_nhds_lift (P : SimpleAnalyticPair)
    {t : ℂ} (ht : t ∈ P.domain) : Filter.map P.lift (𝓝 t) = 𝓝 (P.lift t) := by
  apply map_nhds_germ_lift (P.analytic_first t ht) (P.analytic_second t ht) (P.first_order t ht)
  filter_upwards [P.open_domain.mem_nhds ht] with w hw
  exact P.lift_val hw

theorem SimpleAnalyticPair.continuousOn_lift (P : SimpleAnalyticPair) :
    ContinuousOn P.lift P.domain :=
  fun _ ht => (P.contMDiffAt_lift ht).continuousAt.continuousWithinAt

theorem SimpleAnalyticPair.isOpen_image_lift (P : SimpleAnalyticPair) {W : Set ℂ}
    (hW : IsOpen W) (hWP : W ⊆ P.domain) : IsOpen (P.lift '' W) := by
  rw [isOpen_iff_mem_nhds]
  rintro g ⟨t, ht, rfl⟩
  rw [← P.map_nhds_lift (hWP ht)]
  exact Filter.image_mem_map (hW.mem_nhds ht)

theorem SimpleAnalyticPair.isConnected_image_lift (P : SimpleAnalyticPair)
    (hP : IsConnected P.domain) : IsConnected (P.lift '' P.domain) :=
  hP.image P.lift P.continuousOn_lift

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
