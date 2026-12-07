import Submission.P2M.Context_6904501e856948889f652a3c249cb800
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryAnalyticCharts
import Submission.Definitions.Def_Geometry_Equichordal_AxialDynamics
import Submission.Theorems.Thm_Geometry_Equichordal_scalar_realAnalytic_exists_holomorphicExtension
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
                                                                  
                                                         
                                                                                        
                                              
                                                        

open Geometry.Equichordal LeanEval.Geometry.Equichordal
open Topology Filter Metric Set

private theorem frequently_complex_of_eventually_real
    {Q : ℂ → Prop} (hQ : ∀ᶠ t : ℝ in 𝓝 0, Q (t : ℂ)) :
    ∃ᶠ z : ℂ in 𝓝[≠] 0, Q z := by
  let s : ℕ → ℝ := fun n => 1 / (n + 1)
  have hs : Tendsto s atTop (𝓝 0) := by
    simpa only [s] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hsComplex : Tendsto (fun n => (s n : ℂ)) atTop (𝓝 0) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hs
  have hsNe : ∀ n, (s n : ℂ) ≠ 0 := by
    intro n
    exact_mod_cast (by positivity : s n ≠ 0)
  have hsPunctured : Tendsto (fun n => (s n : ℂ)) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hsComplex, Eventually.of_forall fun n => hsNe n⟩
  exact hsPunctured.frequently (hs.eventually hQ).frequently

theorem _root_.P2M_Sol_084fb110adfe49788985a9bd98df9847.solution
    {C : Set Plane} {a μ : ℝ}
    (R : RegularBoundaryGermAt C (axisPoint a)) (hp : axisPoint a ∈ C)
    {U : Plane → Plane} {T : AffinePoint → AffinePoint} {D : Set AffinePoint}
    (hD : D ∈ 𝓝 (complexifyPoint (axisPoint a)))
    (hT : AnalyticAt ℂ T (complexifyPoint (axisPoint a)))
    (hU : ContinuousAt U (axisPoint a)) (hfix : U (axisPoint a) = axisPoint a)
    (hmap : MapsTo U C C)
    (hcompat : ∀ p ∈ C, T (complexifyPoint p) = complexifyPoint (U p))
    (hder : ∀ v : AffinePoint,
      (fderiv ℂ T (complexifyPoint (axisPoint a)) v).2 = (μ : ℂ) * v.2) :
    ∃ r > 0, ∃ f g : ℂ → ℂ,
      AnalyticOnNhd ℂ f (ball 0 r) ∧ f 0 = (a : ℂ) ∧
      AnalyticAt ℂ g 0 ∧ g 0 = 0 ∧ deriv g 0 = (μ : ℂ) ∧
      (∀ z ∈ ball (0 : ℂ) r, (f z, z) ∈ D) ∧
      (∀ t : ℝ, (t : ℂ) ∈ ball (0 : ℂ) r →
        (f t, (t : ℂ)) ∈ complexifyPoint '' C) ∧
      (∀ᶠ t : ℝ in 𝓝 0, (g (t : ℂ)).im = 0) ∧
      (∀ z ∈ ball (0 : ℂ) r, T (f z, z) = (f (g z), g z)) := by
  let xCLM : Plane →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).comp
      (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap
  have hxCLM (p : Plane) : xCLM p = p 0 := rfl
  have hxAnalytic : AnalyticAt ℝ (fun t => R.parametrization t 0) 0 := by
    simpa only [Function.comp_def, hxCLM] using (xCLM.analyticAt _).comp R.analytic
  obtain ⟨rF, hrF, f, hfAnalytic, hfReal⟩ :=
    scalar_realAnalytic_exists_holomorphicExtension hxAnalytic
  let Γ : ℂ → AffinePoint := fun z => (f z, z)
  let g : ℂ → ℂ := fun z => (T (Γ z)).2
  have h0Ball : (0 : ℂ) ∈ ball 0 rF := Metric.mem_ball_self hrF
  have hf0 : f 0 = (a : ℂ) := by
    have h := hfReal 0 h0Ball
    rw [R.center] at h
    simpa [axisPoint] using h
  have hΓ0 : Γ 0 = complexifyPoint (axisPoint a) := by
    ext <;> simp [Γ, hf0, complexifyPoint, axisPoint]
  have hΓAnalytic : AnalyticOnNhd ℂ Γ (ball 0 rF) :=
    hfAnalytic.prod analyticOnNhd_id
  have hΓAt : AnalyticAt ℂ Γ 0 := hΓAnalytic 0 h0Ball
  have hsourceEvent : ∀ᶠ z : ℂ in 𝓝 0, Γ z ∈ D :=
    hΓAt.continuousAt.eventually (by rwa [hΓ0])
  have hmem : ∀ᶠ t : ℝ in 𝓝 0, R.parametrization t ∈ C := by
    change C ∈ Filter.map R.parametrization (𝓝 0)
    rw [R.map_nhds]
    exact self_mem_nhdsWithin
  have hrealF : ∀ᶠ t : ℝ in 𝓝 0, (t : ℂ) ∈ ball 0 rF :=
    Complex.continuous_ofReal.continuousAt.eventually (Metric.ball_mem_nhds 0 hrF)
  let W : Set ℝ := {t | R.parametrization t 1 = t ∧
    R.parametrization t ∈ C ∧ (t : ℂ) ∈ ball 0 rF}
  have hW : W ∈ 𝓝 (0 : ℝ) := R.yCoord_eq.and (hmem.and hrealF)
  have hΓReal (t : ℝ) (ht : (t : ℂ) ∈ ball 0 rF)
      (hy : R.parametrization t 1 = t) :
      Γ (t : ℂ) = complexifyPoint (R.parametrization t) := by
    apply Prod.ext
    · exact hfReal t ht
    · simpa [Γ, complexifyPoint] using congrArg Complex.ofReal hy.symm
  have hγTendsto : Tendsto R.parametrization (𝓝 0) (𝓝 (axisPoint a)) := by
    simpa only [R.center] using R.analytic.continuousAt.tendsto
  have hUTendsto : Tendsto (fun t => U (R.parametrization t))
      (𝓝 0) (𝓝 (axisPoint a)) := by
    simpa only [Function.comp_def, hfix] using hU.tendsto.comp hγTendsto
  have hUmem : ∀ᶠ t : ℝ in 𝓝 0, U (R.parametrization t) ∈ C :=
    hmem.mono fun _ ht => hmap ht
  have hUTendstoWithin : Tendsto (fun t => U (R.parametrization t))
      (𝓝 0) (𝓝[C] (axisPoint a)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hUTendsto, hUmem⟩
  have hImage : R.parametrization '' W ∈ 𝓝[C] (axisPoint a) := by
    rw [← R.map_nhds]
    change R.parametrization ⁻¹' (R.parametrization '' W) ∈ 𝓝 0
    exact mem_of_superset hW (fun t ht => ⟨t, ht, rfl⟩)
  have hRepresented : ∀ᶠ t : ℝ in 𝓝 0,
      U (R.parametrization t) ∈ R.parametrization '' W :=
    hUTendstoWithin.eventually hImage
  have hRealEquation : ∀ᶠ t : ℝ in 𝓝 0,
      T (Γ (t : ℂ)) = Γ (g (t : ℂ)) ∧
      (g (t : ℂ)).im = 0 ∧ Γ (t : ℂ) ∈ complexifyPoint '' C := by
    filter_upwards [hW, hRepresented] with t ht hrep
    obtain ⟨s, hs, hsEq⟩ := hrep
    have hΓt := hΓReal t ht.2.2 ht.1
    have hΓs := hΓReal s hs.2.2 hs.1
    have hTΓ : T (Γ (t : ℂ)) = Γ (s : ℂ) := by
      rw [hΓt, hcompat _ ht.2.1, ← hsEq, hΓs]
    have hg : g (t : ℂ) = (s : ℂ) := by
      change (T (Γ (t : ℂ))).2 = (s : ℂ)
      rw [hTΓ]
    refine ⟨?_, ?_, R.parametrization t, ht.2.1, hΓt.symm⟩
    · rw [hTΓ, hg]
    · rw [hg]
      simp
  have hTAt : AnalyticAt ℂ T (Γ 0) := by rwa [hΓ0]
  have hTΓAt : AnalyticAt ℂ (T ∘ Γ) 0 := hTAt.comp hΓAt
  have hgAt : AnalyticAt ℂ g 0 := (analyticAt_snd (𝕜 := ℂ)).comp hTΓAt
  have hg0 : g 0 = 0 := by
    change (T (Γ 0)).2 = 0
    rw [hΓ0, hcompat _ hp, hfix]
    simp [complexifyPoint, axisPoint]
  have hΓDeriv : HasDerivAt Γ (deriv f 0, 1) 0 :=
    (hfAnalytic 0 h0Ball).differentiableAt.hasDerivAt.prodMk
      (hasDerivAt_id (𝕜 := ℂ) (0 : ℂ))
  have hTΓDeriv : HasDerivAt (T ∘ Γ)
      (fderiv ℂ T (Γ 0) (deriv f 0, 1)) 0 :=
    hTAt.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hΓDeriv
  have hgDeriv : deriv g 0 = (μ : ℂ) := by
    have hsnd : HasFDerivAt (@Prod.snd ℂ ℂ)
        (ContinuousLinearMap.snd ℂ ℂ ℂ) ((T ∘ Γ) 0) := hasFDerivAt_snd
    have hd := (hsnd.comp_hasDerivAt 0 hTΓDeriv).deriv
    change deriv g 0 = (fderiv ℂ T (Γ 0) (deriv f 0, 1)).2 at hd
    simpa only [hΓ0, hder, Prod.snd, mul_one] using hd
  have hrightAt : AnalyticAt ℂ (Γ ∘ g) 0 := hΓAt.comp_of_eq hgAt hg0
  have hFrequently : ∃ᶠ z : ℂ in 𝓝[≠] 0, (T ∘ Γ) z = (Γ ∘ g) z :=
    frequently_complex_of_eventually_real (hRealEquation.mono fun _ ht => ht.1)
  have hEquationEvent : ∀ᶠ z : ℂ in 𝓝 0, (T ∘ Γ) z = (Γ ∘ g) z :=
    (hTΓAt.frequently_eq_iff_eventually_eq hrightAt).mp hFrequently
  obtain ⟨rSource, hrSource, hSourceBall⟩ := Metric.mem_nhds_iff.mp hsourceEvent
  obtain ⟨rEquation, hrEquation, hEquationBall⟩ := Metric.mem_nhds_iff.mp hEquationEvent
  obtain ⟨rReal, hrReal, hRealBall⟩ := Metric.mem_nhds_iff.mp hRealEquation
  let r := min rF (min rSource (min rEquation rReal))
  have hr : 0 < r := lt_min hrF (lt_min hrSource (lt_min hrEquation hrReal))
  have hrF' : r ≤ rF := min_le_left _ _
  have hrS : r ≤ rSource := (min_le_right _ _).trans (min_le_left _ _)
  have hrE : r ≤ rEquation := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have hrR : r ≤ rReal := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨r, hr, f, g, hfAnalytic.mono (Metric.ball_subset_ball hrF'), hf0,
    hgAt, hg0, hgDeriv, ?_, ?_, hRealEquation.mono (fun _ ht => ht.2.1), ?_⟩
  · intro z hz
    exact hSourceBall (Metric.ball_subset_ball hrS hz)
  · intro t ht
    have htReal : t ∈ ball (0 : ℝ) r := by
      simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using ht
    exact (hRealBall (Metric.ball_subset_ball hrR htReal)).2.2
  · intro z hz
    exact hEquationBall (Metric.ball_subset_ball hrE hz)

