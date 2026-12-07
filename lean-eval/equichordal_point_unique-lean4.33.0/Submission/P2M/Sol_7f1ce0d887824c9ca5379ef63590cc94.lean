import Submission.P2M.Context_982b7154e0dc41f4b36704fa444da0fc
import Submission.Theorems.Thm_Geometry_Equichordal_koenigs_coordinate_exists
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Tactic
                                                                  
                                                                
                     

open Topology Filter Metric Set
open Geometry.Equichordal
set_option autoImplicit false

theorem _root_.P2M_Sol_7f1ce0d887824c9ca5379ef63590cc94.solution
    {g : ℂ → ℂ} {μ : ℂ}
    (hg : AnalyticAt ℂ g 0) (hg0 : g 0 = 0)
    (hder : deriv g 0 = μ) (hμ0 : μ ≠ 0) (hμ : ‖μ‖ < 1) :
    ∃ ε > 0, ∃ φ : ℂ → ℂ,
      AnalyticOnNhd ℂ φ (Metric.ball 0 ε) ∧
      φ 0 = 0 ∧ deriv φ 0 = 1 ∧
      Set.InjOn φ (Metric.ball 0 ε) ∧
      Set.MapsTo (fun z : ℂ => μ*z) (Metric.ball 0 ε) (Metric.ball 0 ε) ∧
      Set.EqOn (g ∘ φ) (fun z => φ (μ*z)) (Metric.ball 0 ε) ∧
      (μ.im = 0 →
        (∀ᶠ t : ℝ in nhds 0, (g (t : ℂ)).im = 0) →
          ∀ᶠ t : ℝ in nhds 0, (φ (t : ℂ)).im = 0) := by
  obtain ⟨r, hr, ψ, hψAnalytic, hψ0, hψDeriv, _hmaps, hψ_conj,
    _hψseq_tendsto, hψReal⟩ := koenigs_coordinate_exists hg hg0 hder hμ0 hμ
  have hψAt : AnalyticAt ℂ ψ 0 :=
    hψAnalytic 0 (Metric.mem_ball_self hr)
  have hψnz : deriv ψ 0 ≠ 0 := by simp [hψDeriv]
  let φ : ℂ → ℂ :=
    hψAt.hasStrictDerivAt.localInverse ψ (deriv ψ 0) 0 hψnz
  have hφAt : AnalyticAt ℂ φ 0 := by
    have h := hψAt.analyticAt_localInverse hψnz
    simpa [φ, hψ0] using h
  have hφψ0 : φ (ψ 0) = 0 := by
    have h := hψAt.hasStrictDerivAt.eventually_left_inverse hψnz
    exact h.self_of_nhds
  have hφ0 : φ 0 = 0 := by simpa [hψ0] using hφψ0
  have hφDeriv : deriv φ 0 = 1 := by
    have h := hψAt.hasStrictDerivAt.to_localInverse hψnz
    have hd := h.hasDerivAt.deriv
    simpa [φ, hψ0, hψDeriv] using hd
  have hleftInv : ∀ᶠ w in nhds 0, φ (ψ w) = w := by
    simpa [φ] using hψAt.hasStrictDerivAt.eventually_left_inverse hψnz
  have hrightInv : ∀ᶠ z in nhds 0, ψ (φ z) = z := by
    simpa [φ, hψ0] using hψAt.hasStrictDerivAt.eventually_right_inverse hψnz
  have hφtendsto : Tendsto φ (nhds 0) (nhds 0) := by
    have hc := hφAt.continuousAt
    change Tendsto φ (nhds 0) (nhds (φ 0)) at hc
    rwa [hφ0] at hc
  have hgφtendsto : Tendsto (fun z => g (φ z)) (nhds 0) (nhds 0) := by
    have hc : ContinuousAt (g ∘ φ) 0 :=
      hg.continuousAt.comp_of_eq hφAt.continuousAt hφ0
    change Tendsto (fun z => g (φ z)) (nhds 0) (nhds (g (φ 0))) at hc
    rwa [hφ0, hg0] at hc
  have hconjInv : ∀ᶠ z in nhds 0, g (φ z) = φ (μ * z) := by
    have hφBall : ∀ᶠ z in nhds 0, φ z ∈ Metric.ball (0 : ℂ) r :=
      hφtendsto.eventually (Metric.ball_mem_nhds 0 hr)
    have hleftAt : ∀ᶠ z in nhds 0, φ (ψ (g (φ z))) = g (φ z) :=
      hgφtendsto.eventually hleftInv
    filter_upwards [hφBall, hrightInv, hleftAt] with z hz hrinv hlinv
    have hc := hψ_conj hz
    change ψ (g (φ z)) = μ * ψ (φ z) at hc
    rw [hrinv] at hc
    calc
      g (φ z) = φ (ψ (g (φ z))) := hlinv.symm
      _ = φ (μ * z) := congrArg φ hc
  obtain ⟨rφ, hrφ, hφAnalytic⟩ := hφAt.exists_ball_analyticOnNhd
  obtain ⟨V, hV, hVEq⟩ := eventually_iff_exists_mem.mp hrightInv
  have hφInjV : Set.InjOn φ V := by
    intro a ha b hb hab
    rw [← hVEq a ha, ← hVEq b hb, hab]
  obtain ⟨rI, hrI, hballI⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨rE, hrE, hballE⟩ := Metric.mem_nhds_iff.mp hconjInv
  let ε : ℝ := min rφ (min rI rE)
  have hε : 0 < ε := by
    dsimp [ε]
    exact lt_min hrφ (lt_min hrI hrE)
  have hεφ : ε ≤ rφ := by dsimp [ε]; exact min_le_left _ _
  have hεI : ε ≤ rI := by
    dsimp [ε]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hεE : ε ≤ rE := by
    dsimp [ε]
    exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε, hε, φ, hφAnalytic.mono (Metric.ball_subset_ball hεφ),
    hφ0, hφDeriv, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    exact hφInjV (hballI (Metric.ball_subset_ball hεI ha))
      (hballI (Metric.ball_subset_ball hεI hb)) hab
  · intro z hz
    have hzn : ‖z‖ < ε := by
      simpa [Metric.mem_ball, dist_zero_right] using hz
    have hmul : ‖μ * z‖ ≤ ‖z‖ := by
      rw [norm_mul]
      simpa using mul_le_mul_of_nonneg_right hμ.le (norm_nonneg z)
    have : ‖μ * z‖ < ε := hmul.trans_lt hzn
    simpa [Metric.mem_ball, dist_zero_right] using this
  · intro z hz
    have hzE := hballE (Metric.ball_subset_ball hεE hz)
    simpa [Function.comp_def] using hzE
  · intro hμReal hgReal
    have hψRealEvent := hψReal hμReal hgReal
    let ψR : ℝ → ℝ := fun t => (ψ (t : ℂ)).re
    have hψRStrict : HasStrictDerivAt ψR 1 0 := by
      have h := hψAt.hasStrictDerivAt.real_of_complex
      simpa only [ψR, hψDeriv, Complex.one_re] using h
    have hψR0 : ψR 0 = 0 := by
      dsimp only [ψR]
      simp only [Complex.ofReal_zero, hψ0, Complex.zero_re]
    have hψRMap : Filter.map ψR (nhds 0) = nhds 0 := by
      rw [hψRStrict.map_nhds_eq one_ne_zero, hψR0]
    have hleftReal : ∀ᶠ t : ℝ in nhds 0,
        φ (ψ (t : ℂ)) = (t : ℂ) :=
      Complex.continuous_ofReal.continuousAt.eventually hleftInv
    let S : Set ℝ := {t | (ψ (t : ℂ)).im = 0 ∧
      φ (ψ (t : ℂ)) = (t : ℂ)}
    have hS : S ∈ nhds (0 : ℝ) := hψRealEvent.and hleftReal
    have hImage : ψR '' S ∈ Filter.map ψR (nhds 0) := by
      change ψR ⁻¹' (ψR '' S) ∈ nhds 0
      exact mem_of_superset hS (fun t ht => ⟨t, ht, rfl⟩)
    rw [hψRMap] at hImage
    filter_upwards [hImage] with x hx
    obtain ⟨t, ht, htx⟩ := hx
    have hψEq : ψ (t : ℂ) = (x : ℂ) := by
      apply Complex.ext
      · simpa only [ψR, Complex.ofReal_re] using htx
      · simpa only [Complex.ofReal_im] using ht.1
    rw [← hψEq, ht.2]
    simp


