import Submission.P2M.Context_860f4012d2ee447cb413361ea0af004f
import Submission.Theorems.Thm_Geometry_Equichordal_koenigs_parametrization_exists
import Mathlib.Tactic
                                                                       
                     

open Geometry.Equichordal
open Topology Filter Metric Set

theorem _root_.P2M_Sol_da4d2beba4344996a0c0b4580b525f7f.solution
    {f g : ℂ → ℂ} {T : ℂ × ℂ → ℂ × ℂ}
    {U C : Set (ℂ × ℂ)} {r a b μ : ℝ}
    (hr : 0 < r) (hf : AnalyticOnNhd ℂ f (ball 0 r))
    (hf0 : f 0 = (a : ℂ))
    (hg : AnalyticAt ℂ g 0) (hg0 : g 0 = 0)
    (hder : deriv g 0 = (μ : ℂ)) (hμ : μ ∈ Ioo 0 1) (hab : a ≠ b)
    (hsource : ∀ z ∈ ball (0 : ℂ) r, (f z, z) ∈ U)
    (hreal : ∀ t : ℝ, (t : ℂ) ∈ ball (0 : ℂ) r → (f t, (t : ℂ)) ∈ C)
    (hgReal : ∀ᶠ t : ℝ in nhds 0, (g (t : ℂ)).im = 0)
    (heq : ∀ z ∈ ball (0 : ℂ) r, T (f z, z) = (f (g z), g z)) :
    ∃ ε > 0, ∃ Φ : ℂ → ℂ × ℂ,
      AnalyticOnNhd ℂ Φ (ball 0 ε) ∧
      Φ 0 = ((a : ℂ), 0) ∧ InjOn Φ (ball 0 ε) ∧
      deriv (fun z => (Φ z).2 / ((Φ z).1 - (b : ℂ))) 0 = 1 ∧
      MapsTo Φ (ball 0 ε) U ∧
      (∀ t : ℝ, (t : ℂ) ∈ ball (0 : ℂ) ε → Φ t ∈ C) ∧
      (∀ z ∈ ball (0 : ℂ) ε, T (Φ z) = Φ ((μ : ℂ) * z)) := by
  have hμne : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ.1.ne'
  have hμnorm : ‖(μ : ℂ)‖ < 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hμ.1] using hμ.2
  obtain ⟨rK, hrK, φ, hφAnalytic, hφ0, hφDeriv, hφInj, _hμMaps, hConj,
    hφRealConditional⟩ := koenigs_parametrization_exists hg hg0 hder hμne hμnorm
  have hφReal := hφRealConditional (by simp only [Complex.ofReal_im]) hgReal
  let c : ℝ := a - b
  have hcne : (c : ℂ) ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr hab
  let scale : ℂ → ℂ := fun z => (c : ℂ) * z
  let ψ : ℂ → ℂ := fun z => φ (scale z)
  let Φ : ℂ → ℂ × ℂ := fun z => (f (ψ z), ψ z)
  have hφAt : AnalyticAt ℂ φ 0 := hφAnalytic 0 (mem_ball_self hrK)
  have hscaleAt : AnalyticAt ℂ scale 0 := by
    dsimp only [scale]
    fun_prop
  have hscale0 : scale 0 = 0 := by simp [scale]
  have hψAt : AnalyticAt ℂ ψ 0 := hφAt.comp_of_eq hscaleAt hscale0
  have hψ0 : ψ 0 = 0 := by simp [ψ, scale, hφ0]
  have hfAt : AnalyticAt ℂ f 0 := hf 0 (mem_ball_self hr)
  have hXAt : AnalyticAt ℂ (fun z => f (ψ z)) 0 :=
    hfAt.comp_of_eq hψAt hψ0
  have hΦAt : AnalyticAt ℂ Φ 0 := hXAt.prod hψAt
  have hΦ0 : Φ 0 = ((a : ℂ), 0) := by simp [Φ, hψ0, hf0]
  have hscaleEvent : ∀ᶠ z : ℂ in nhds 0, scale z ∈ ball (0 : ℂ) rK := by
    have ht : Tendsto scale (nhds 0) (nhds 0) := by
      simpa only [hscale0] using hscaleAt.continuousAt.tendsto
    exact ht.eventually (ball_mem_nhds 0 hrK)
  have hψGraphEvent : ∀ᶠ z : ℂ in nhds 0, ψ z ∈ ball (0 : ℂ) r := by
    have ht : Tendsto ψ (nhds 0) (nhds 0) := by
      simpa only [hψ0] using hψAt.continuousAt.tendsto
    exact ht.eventually (ball_mem_nhds 0 hr)
  let scaleR : ℝ → ℝ := fun t => c * t
  have hscaleRTendsto : Tendsto scaleR (nhds 0) (nhds 0) := by
    have h : ContinuousAt scaleR 0 := by
      dsimp only [scaleR]
      fun_prop
    simpa only [scaleR, mul_zero] using h.tendsto
  have hψRealEvent : ∀ᶠ t : ℝ in nhds 0, (ψ (t : ℂ)).im = 0 := by
    filter_upwards [hscaleRTendsto.eventually hφReal] with t ht
    simpa only [ψ, scale, scaleR, Complex.ofReal_mul] using ht
  obtain ⟨rA, hrA, hΦAnalytic⟩ := hΦAt.exists_ball_analyticOnNhd
  obtain ⟨rB, hrB, hControl⟩ :=
    Metric.mem_nhds_iff.mp (hscaleEvent.and hψGraphEvent)
  obtain ⟨rReal, hrReal, hRealBall⟩ := Metric.mem_nhds_iff.mp hψRealEvent
  let ε : ℝ := min rA (min rB rReal)
  have hε : 0 < ε := lt_min hrA (lt_min hrB hrReal)
  have hεA : ε ≤ rA := min_le_left _ _
  have hεB : ε ≤ rB := (min_le_right _ _).trans (min_le_left _ _)
  have hεReal : ε ≤ rReal := (min_le_right _ _).trans (min_le_right _ _)
  have hControlε {z : ℂ} (hz : z ∈ ball (0 : ℂ) ε) :
      scale z ∈ ball (0 : ℂ) rK ∧ ψ z ∈ ball (0 : ℂ) r :=
    hControl (ball_subset_ball hεB hz)
  have hψDeriv : HasDerivAt ψ (c : ℂ) 0 := by
    have hs : HasDerivAt scale (c : ℂ) 0 := by
      simpa only [scale] using hasDerivAt_const_mul (x := (0 : ℂ)) (c : ℂ)
    have hp : HasDerivAt φ 1 0 := by
      simpa only [hφDeriv] using hφAt.differentiableAt.hasDerivAt
    have h := hp.comp_of_eq 0 hs hscale0.symm
    simpa only [ψ, Function.comp_def, one_mul] using h
  have hdenom : f (ψ 0) - (b : ℂ) ≠ 0 := by
    rw [hψ0, hf0, ← Complex.ofReal_sub]
    exact hcne
  have hJet : deriv (fun z => ψ z / (f (ψ z) - (b : ℂ))) 0 = 1 := by
    have h := (hψDeriv.div
      (hXAt.differentiableAt.hasDerivAt.sub_const (b : ℂ)) hdenom).deriv
    rw [hψ0, hf0, ← Complex.ofReal_sub] at h
    change deriv (ψ / fun z => f (ψ z) - (b : ℂ)) 0 = 1
    calc
      deriv (ψ / fun z => f (ψ z) - (b : ℂ)) 0 =
          (c : ℂ) * (c : ℂ) / (c : ℂ) ^ 2 := by
        simpa only [c, zero_mul, sub_zero] using h
      _ = 1 := by field_simp [hcne]
  refine ⟨ε, hε, Φ, hΦAnalytic.mono (ball_subset_ball hεA), hΦ0, ?_,
    hJet, ?_, ?_, ?_⟩
  · intro z₁ hz₁ z₂ hz₂ hequal
    have hψEq : ψ z₁ = ψ z₂ := congrArg Prod.snd hequal
    have hscaleEq := hφInj (hControlε hz₁).1 (hControlε hz₂).1 hψEq
    exact mul_left_cancel₀ hcne hscaleEq
  · intro z hz
    exact hsource (ψ z) (hControlε hz).2
  · intro t ht
    have htReal : t ∈ ball (0 : ℝ) rReal := by
      apply ball_subset_ball hεReal
      simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using ht
    have hψReal : (ψ (t : ℂ)).im = 0 := hRealBall htReal
    have hψEq : (((ψ (t : ℂ)).re : ℝ) : ℂ) = ψ (t : ℂ) := by
      apply Complex.ext
      · simp
      · simpa using hψReal.symm
    have hmem := hreal (ψ (t : ℂ)).re (by
      simpa only [hψEq] using (hControlε ht).2)
    simpa only [Φ, hψEq] using hmem
  · intro z hz
    have hgraph := heq (ψ z) (hControlε hz).2
    have hkoenigs := hConj (hControlε hz).1
    change T (f (ψ z), ψ z) = (f (ψ ((μ : ℂ) * z)), ψ ((μ : ℂ) * z))
    rw [hgraph]
    have harg : g (ψ z) = ψ ((μ : ℂ) * z) := by
      change g (φ (scale z)) = φ (scale ((μ : ℂ) * z))
      change g (φ (scale z)) = φ ((μ : ℂ) * scale z) at hkoenigs
      rw [hkoenigs]
      congr 1
      simp only [scale]
      ring
    rw [harg]

