import Submission.Port.RealIrreducible
import Submission.Obl.basin_graph_saturation_local_equations.AccessRigidity
import Submission.Obl.periodic_escaping_access_fundamental_loop.Lift

/-!
# The upper end of the repelling cylinder is not escaping

If the outgoing coordinate `Ψ` mapped an upper half-strip `{Re ζ < -S, Im ζ > M}` into the
escaping set, a logarithm `μ` of the Böttcher coordinate along `Ψ` (shifted by a constant) would
have positive real part and satisfy `μ (ζ + 1) = 1024 μ ζ`. Then `p = log μ - ζ log 1024` is
periodic, so by Cauchy's theorem on a unit square its horizontal averages do not depend on the
height; but `Im p = arg μ - (Im ζ) log 1024` drops by `log 1024 > π` across the square.
-/

namespace Submission.Obl.basin_graph_saturation_local_equations

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis
open Submission.Obl.root_parabolic_basin_boettcher (Escapes)
open Submission.Obl.periodic_escaping_access_fundamental_loop (Outgoing)
open scoped Interval

lemma pi_lt_log_1024 : Real.pi < Real.log 1024 := by
  have h : Real.log 1024 = 10 * Real.log 2 := by
    rw [show (1024 : ℝ) = 2 ^ 10 by norm_num, Real.log_pow]; norm_num
  rw [h]
  have := Real.log_two_gt_d9
  have := Real.pi_lt_d2
  linarith

/-- **No positive solution of `μ (ζ + 1) = 1024 μ ζ` on a disc containing a unit square.** -/
theorem no_positive_multiplicative {μ : ℂ → ℂ} {x τ : ℝ}
    (hμ : DifferentiableOn ℂ μ (ball (((x + 1 / 2 : ℝ) : ℂ) + ((τ + 1 / 2 : ℝ) : ℂ) * Complex.I) 2))
    (hpos : ∀ ζ ∈ ball (((x + 1 / 2 : ℝ) : ℂ) + ((τ + 1 / 2 : ℝ) : ℂ) * Complex.I) 2,
      0 < (μ ζ).re)
    (hfeq : ∀ ζ ∈ ball (((x + 1 / 2 : ℝ) : ℂ) + ((τ + 1 / 2 : ℝ) : ℂ) * Complex.I) 2,
      ζ + 1 ∈ ball (((x + 1 / 2 : ℝ) : ℂ) + ((τ + 1 / 2 : ℝ) : ℂ) * Complex.I) 2 →
      μ (ζ + 1) = 1024 * μ ζ) : False := by
  set D := ball (((x + 1 / 2 : ℝ) : ℂ) + ((τ + 1 / 2 : ℝ) : ℂ) * Complex.I) 2 with hD
  set L : ℝ := Real.log 1024 with hL
  have hLpi : Real.pi < L := pi_lt_log_1024
  -- points of the closed unit square lie in `D`
  have hsq : ∀ s t : ℝ, s ∈ Icc x (x + 1) → t ∈ Icc τ (τ + 1) →
      (s : ℂ) + (t : ℂ) * Complex.I ∈ D := by
    intro s t hs ht
    rw [hD, mem_ball, dist_eq_norm]
    have e : (s : ℂ) + (t : ℂ) * Complex.I -
        ((((x + 1 / 2 : ℝ) : ℂ) + ((τ + 1 / 2 : ℝ) : ℂ) * Complex.I)) =
        ((s - (x + 1 / 2) : ℝ) : ℂ) + ((t - (τ + 1 / 2) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [e]
    refine lt_of_le_of_lt (norm_add_le _ _) ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 : |s - (x + 1 / 2)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h2 : |t - (τ + 1 / 2)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    linarith
  have hslit : ∀ ζ ∈ D, μ ζ ∈ Complex.slitPlane := fun ζ hζ =>
    Complex.mem_slitPlane_iff.mpr (Or.inl (hpos ζ hζ))
  have hμ0 : ∀ ζ ∈ D, μ ζ ≠ 0 := fun ζ hζ h => by
    have := hpos ζ hζ; rw [h, Complex.zero_re] at this; exact lt_irrefl _ this
  set p : ℂ → ℂ := fun ζ => Complex.log (μ ζ) - ζ * (L : ℂ) with hp
  have hpd : DifferentiableOn ℂ p D := by
    intro ζ hζ
    have h1 : DifferentiableAt ℂ μ ζ := hμ.differentiableAt (isOpen_ball.mem_nhds hζ)
    exact ((h1.clog (hslit ζ hζ)).sub (differentiableAt_id.mul_const _)).differentiableWithinAt
  have hper : ∀ ζ ∈ D, ζ + 1 ∈ D → p (ζ + 1) = p ζ := by
    intro ζ hζ hζ1
    simp only [hp]
    rw [hfeq ζ hζ hζ1]
    have h := Complex.log_ofReal_mul (r := 1024) (by norm_num) (hμ0 ζ hζ)
    push_cast at h
    rw [h, hL]
    push_cast
    ring
  -- the imaginary part of `p` on a horizontal line
  have him : ∀ ζ ∈ D, (p ζ).im = Complex.arg (μ ζ) - ζ.im * L := by
    intro ζ hζ
    simp only [hp, Complex.sub_im, Complex.log_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, add_zero]
    ring
  have harg : ∀ ζ ∈ D, |Complex.arg (μ ζ)| < Real.pi / 2 := fun ζ hζ =>
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hpos ζ hζ))
  -- Cauchy's theorem on the unit square
  set z₁ : ℂ := (x : ℂ) + (τ : ℂ) * Complex.I with hz₁
  set w₁ : ℂ := ((x + 1 : ℝ) : ℂ) + ((τ + 1 : ℝ) : ℂ) * Complex.I with hw₁
  have hz₁re : z₁.re = x := by simp [hz₁]
  have hz₁im : z₁.im = τ := by simp [hz₁]
  have hw₁re : w₁.re = x + 1 := by simp [hw₁]
  have hw₁im : w₁.im = τ + 1 := by simp [hw₁]
  have hrect : [[z₁.re, w₁.re]] ×ℂ [[z₁.im, w₁.im]] ⊆ D := by
    intro ζ hζ
    rw [Complex.mem_reProdIm, hz₁re, hw₁re, hz₁im, hw₁im,
      uIcc_of_le (by linarith : x ≤ x + 1), uIcc_of_le (by linarith : τ ≤ τ + 1)] at hζ
    have := hsq ζ.re ζ.im hζ.1 hζ.2
    rwa [Complex.re_add_im] at this
  have hC := Complex.integral_boundary_rect_eq_zero_of_differentiableOn p z₁ w₁ (hpd.mono hrect)
  rw [hz₁re, hw₁re, hz₁im, hw₁im] at hC
  -- the vertical sides cancel by periodicity
  have hvert : (∫ y : ℝ in τ..τ + 1, p (((x + 1 : ℝ) : ℂ) + y * Complex.I)) =
      ∫ y : ℝ in τ..τ + 1, p ((x : ℂ) + y * Complex.I) := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le (by linarith : τ ≤ τ + 1)] at hy
    have h1 := hsq x y ⟨le_rfl, by linarith⟩ hy
    have h2 := hsq (x + 1) y ⟨by linarith, le_rfl⟩ hy
    have e : ((x + 1 : ℝ) : ℂ) + (y : ℂ) * Complex.I = ((x : ℂ) + (y : ℂ) * Complex.I) + 1 := by
      push_cast; ring
    simp only
    rw [e] at h2 ⊢
    exact hper _ h1 h2
  rw [hvert, add_sub_cancel_right, sub_eq_zero] at hC
  -- compare the imaginary parts of the horizontal integrals
  have hcont : ∀ t : ℝ, t ∈ Icc τ (τ + 1) →
      IntervalIntegrable (fun s : ℝ => p ((s : ℂ) + (t : ℂ) * Complex.I)) MeasureTheory.volume x
        (x + 1) := by
    intro t ht
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by linarith : x ≤ x + 1)]
    refine hpd.continuousOn.comp (by fun_prop) ?_
    intro s hs
    exact hsq s t hs ht
  have hcontIm : ∀ t : ℝ, t ∈ Icc τ (τ + 1) →
      IntervalIntegrable (fun s : ℝ => (p ((s : ℂ) + (t : ℂ) * Complex.I)).im)
        MeasureTheory.volume x (x + 1) := by
    intro t ht
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by linarith : x ≤ x + 1)]
    refine Complex.continuous_im.comp_continuousOn (hpd.continuousOn.comp (by fun_prop) ?_)
    intro s hs
    exact hsq s t hs ht
  have hlow : -(Real.pi / 2) - τ * L ≤
      ∫ s : ℝ in x..x + 1, (p ((s : ℂ) + (τ : ℂ) * Complex.I)).im := by
    have := intervalIntegral.integral_mono_on (by linarith : x ≤ x + 1)
      (intervalIntegrable_const (c := -(Real.pi / 2) - τ * L))
      (hcontIm τ ⟨le_rfl, by linarith⟩)
      (fun s hs => by
        have hmem := hsq s τ hs ⟨le_rfl, by linarith⟩
        rw [him _ hmem]
        have h1 := (abs_lt.mp (harg _ hmem)).1
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add]
        linarith)
    simpa using this
  have hhigh : ∫ s : ℝ in x..x + 1, (p ((s : ℂ) + ((τ + 1 : ℝ) : ℂ) * Complex.I)).im ≤
      Real.pi / 2 - (τ + 1) * L := by
    have := intervalIntegral.integral_mono_on (by linarith : x ≤ x + 1)
      (hcontIm (τ + 1) ⟨by linarith, le_rfl⟩)
      (intervalIntegrable_const (c := Real.pi / 2 - (τ + 1) * L))
      (fun s hs => by
        have hmem := hsq s (τ + 1) hs ⟨by linarith, le_rfl⟩
        rw [him _ hmem]
        have h1 := (abs_lt.mp (harg _ hmem)).2
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add]
        linarith)
    simpa using this
  have hI1 := intervalIntegral.intervalIntegral_im (hcont τ ⟨le_rfl, by linarith⟩)
  have hI2 := intervalIntegral.intervalIntegral_im (hcont (τ + 1) ⟨by linarith, le_rfl⟩)
  simp only [RCLike.im_to_complex] at hI1 hI2
  have hτ : ((τ : ℝ) : ℂ) = (τ : ℂ) := rfl
  rw [hI1] at hlow
  rw [hI2] at hhigh
  rw [hC] at hlow
  push_cast at hlow hhigh
  linarith

variable {c z : ℂ} {b : OpenPartialHomeomorph ℂ ℂ} {Ψ : ℂ → ℂ} {R : ℝ}

/-- **The upper end of the repelling cylinder is not escaping**: no upper half-strip far out
in the half-plane is mapped by the outgoing coordinate into the escaping set. -/
theorem not_escaping_upper_strip (hb : IsBoettcher c b)
    (hΨ : Outgoing ((Tantibar c)^[5]) z Ψ R) (S M : ℝ)
    (hT : ∀ ζ : ℂ, ζ.re < -S → M < ζ.im → Escapes c (Ψ ζ)) : False := by
  set x : ℝ := -(|S| + |R| + 10) with hx
  set τ : ℝ := |M| + 10 with hτ
  set D := ball (((x + 1 / 2 : ℝ) : ℂ) + ((τ + 1 / 2 : ℝ) : ℂ) * Complex.I) 2 with hD
  have hDre : ∀ ζ ∈ D, ζ.re < x + 1 / 2 + 2 := by
    intro ζ hζ
    rw [hD, mem_ball, dist_eq_norm] at hζ
    have := (abs_le.mp (Complex.abs_re_le_norm
      (ζ - (((x + 1 / 2 : ℝ) : ℂ) + ((τ + 1 / 2 : ℝ) : ℂ) * Complex.I)))).2
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_zero,
      add_zero] at this
    linarith
  have hDim : ∀ ζ ∈ D, τ + 1 / 2 - 2 < ζ.im := by
    intro ζ hζ
    rw [hD, mem_ball, dist_eq_norm] at hζ
    have := (abs_le.mp (Complex.abs_im_le_norm
      (ζ - (((x + 1 / 2 : ℝ) : ℂ) + ((τ + 1 / 2 : ℝ) : ℂ) * Complex.I)))).1
    simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, mul_one,
      zero_add] at this
    linarith
  have hSabs := le_abs_self S
  have hRabs := le_abs_self R
  have hMabs := le_abs_self M
  have hDS : ∀ ζ ∈ D, ζ.re < -S := fun ζ hζ => by
    have := hDre ζ hζ; rw [hx] at this; linarith [abs_nonneg R]
  have hDR : ∀ ζ ∈ D, ζ.re < -R - 3 / 2 := fun ζ hζ => by
    have := hDre ζ hζ; rw [hx] at this; linarith [abs_nonneg S]
  have hDM : ∀ ζ ∈ D, M < ζ.im := fun ζ hζ => by
    have := hDim ζ hζ; rw [hτ] at this; linarith
  have hesc : ∀ ζ ∈ D, Escapes c (Ψ ζ) := fun ζ hζ => hT ζ (hDS ζ hζ) (hDM ζ hζ)
  -- the Böttcher coordinate along `Ψ`
  set B : ℂ → ℂ := fun ζ => b (Ψ ζ) with hB
  have hBd : DifferentiableOn ℂ B D := by
    intro ζ hζ
    have hΨd : DifferentiableAt ℂ Ψ ζ :=
      hΨ.diff.differentiableAt ((isOpen_lt Complex.continuous_re continuous_const).mem_nhds
        (show ζ.re < -R by linarith [hDR ζ hζ]))
    have hbd : DifferentiableAt ℂ (fun w => b w) (Ψ ζ) :=
      (hb.analytic _ (hb.mem_source (hesc ζ hζ))).differentiableAt
    exact (hbd.comp ζ hΨd).differentiableWithinAt
  have hB1 : ∀ ζ ∈ D, 1 < ‖B ζ‖ := fun ζ hζ => hb.one_lt_norm (hesc ζ hζ)
  have hB0 : ∀ ζ ∈ D, B ζ ≠ 0 := fun ζ hζ h => by
    have := hB1 ζ hζ; rw [h, norm_zero] at this; linarith
  obtain ⟨lam, hlamd, hlam⟩ := exists_log_on_ball hBd hB0
  have hlamre : ∀ ζ ∈ D, 0 < (lam ζ).re := by
    intro ζ hζ
    have h := hB1 ζ hζ
    rw [← hlam ζ hζ, Complex.norm_exp] at h
    exact Real.one_lt_exp_iff.mp h
  -- the functional equation of `B`
  have hBfeq : ∀ ζ ∈ D, B (ζ + 1) = B ζ ^ 1024 := by
    intro ζ hζ
    simp only [hB]
    rw [← hΨ.feq2 (by linarith [hDR ζ hζ]), ← Function.iterate_add_apply]
    exact hb.apply_ten (hesc ζ hζ)
  -- `λ (ζ + 1) - 1024 λ ζ` is a constant
  set D₁ : Set ℂ := D ∩ (fun ζ => ζ + 1) ⁻¹' D with hD₁
  have hD₁o : IsOpen D₁ := isOpen_ball.inter (isOpen_ball.preimage (by fun_prop))
  have hD₁c : Convex ℝ D₁ := by
    have h1 : Convex ℝ D := convex_ball _ _
    have h2 : Convex ℝ ((fun ζ : ℂ => ζ + 1) ⁻¹' D) := h1.translate_preimage_left (1 : ℂ)
    exact h1.inter h2
  set d : ℂ → ℂ := fun ζ => lam (ζ + 1) - 1024 * lam ζ with hd
  have hdd : DifferentiableOn ℂ d D₁ := by
    intro ζ hζ
    have h1 : DifferentiableAt ℂ lam (ζ + 1) := hlamd.differentiableAt (isOpen_ball.mem_nhds hζ.2)
    have h2 : DifferentiableAt ℂ lam ζ := hlamd.differentiableAt (isOpen_ball.mem_nhds hζ.1)
    exact ((h1.comp ζ (differentiableAt_id.add_const 1)).sub
      (h2.const_mul 1024)).differentiableWithinAt
  have hexpd : ∀ ζ ∈ D₁, Complex.exp (d ζ) = 1 := by
    intro ζ hζ
    simp only [hd]
    rw [Complex.exp_sub, hlam _ hζ.2, show (1024 : ℂ) * lam ζ = ((1024 : ℕ) : ℂ) * lam ζ by norm_num,
      Complex.exp_nat_mul, hlam _ hζ.1, hBfeq ζ hζ.1, div_self (pow_ne_zero _ (hB0 ζ hζ.1))]
  have hd' : D₁.EqOn (deriv d) 0 := by
    intro ζ hζ
    have hdz : DifferentiableAt ℂ d ζ := hdd.differentiableAt (hD₁o.mem_nhds hζ)
    have h1 : HasDerivAt (fun w => Complex.exp (d w)) (Complex.exp (d ζ) * deriv d ζ) ζ :=
      hdz.hasDerivAt.cexp
    have h2 : (fun w => Complex.exp (d w)) =ᶠ[𝓝 ζ] fun _ => (1 : ℂ) := by
      filter_upwards [hD₁o.mem_nhds hζ] with w hw
      exact hexpd w hw
    have h3 : HasDerivAt (fun w => Complex.exp (d w)) 0 ζ :=
      (hasDerivAt_const ζ (1 : ℂ)).congr_of_eventuallyEq h2
    have h4 := h1.unique h3
    rw [hexpd ζ hζ, one_mul] at h4
    exact h4
  set ζ₀ : ℂ := (x : ℂ) + ((τ + 1 / 2 : ℝ) : ℂ) * Complex.I with hζ₀
  have hζ₀D : ζ₀ ∈ D := by
    rw [hD, mem_ball, dist_eq_norm]
    have e : ζ₀ - (((x + 1 / 2 : ℝ) : ℂ) + ((τ + 1 / 2 : ℝ) : ℂ) * Complex.I) = -(1 / 2 : ℂ) := by
      rw [hζ₀]; push_cast; ring
    rw [e]; norm_num
  have hζ₀D' : ζ₀ + 1 ∈ D := by
    rw [hD, mem_ball, dist_eq_norm]
    have e : ζ₀ + 1 - (((x + 1 / 2 : ℝ) : ℂ) + ((τ + 1 / 2 : ℝ) : ℂ) * Complex.I) = (1 / 2 : ℂ) := by
      rw [hζ₀]; push_cast; ring
    rw [e]; norm_num
  have hζ₀D₁ : ζ₀ ∈ D₁ := ⟨hζ₀D, hζ₀D'⟩
  have hdconst : ∀ ζ ∈ D₁, d ζ = d ζ₀ := fun ζ hζ =>
    hD₁o.is_const_of_deriv_eq_zero hD₁c.isPreconnected hdd hd' hζ hζ₀D₁
  have hd₀re : (d ζ₀).re = 0 := by
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (hexpd ζ₀ hζ₀D₁)
    rw [hn]; simp
  -- the normalized logarithm
  set μ : ℂ → ℂ := fun ζ => lam ζ + d ζ₀ / 1023 with hμ
  refine no_positive_multiplicative (μ := μ) (x := x) (τ := τ) ?_ ?_ ?_
  · exact hlamd.add_const _
  · intro ζ hζ
    simp only [hμ, Complex.add_re, Complex.div_re, hd₀re, zero_div, add_zero]
    have : (0 : ℝ) * ((1023 : ℂ).re) / Complex.normSq 1023 = 0 := by simp
    simpa using hlamre ζ hζ
  · intro ζ hζ hζ1
    have h := hdconst ζ ⟨hζ, hζ1⟩
    simp only [hd] at h
    simp only [hμ]
    linear_combination h

end Submission.Obl.basin_graph_saturation_local_equations
