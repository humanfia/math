import Submission.Obl.Root.NDelta
import Submission.Obl.Root.Core

/-!
# The normalised problem (IMO 2026 P2) in the complex plane

This file proves `normalized_main`: the frozen problem with `A = 0`, `B = 1`, `C = τ`
(`τ.im ≠ 0`), `M = 1/2`, `N = τ/2`.  It combines the stage lemmas (`NSetup`, `NParam`,
`NQ2`, `NQ3`, `NDelta`) with the real-coordinate algebraic core `algebraic_core`.
-/

namespace Submission.Obl.Root

open Complex
open scoped ComplexConjugate

set_option maxHeartbeats 1600000

/-- A distance equality to the origin, in real coordinates. -/
lemma circ_real_form (O P : ℂ) (h : dist O 0 = dist O P) :
    O.re ^ 2 + O.im ^ 2 = (O.re - P.re) ^ 2 + (O.im - P.im) ^ 2 := by
  have h2 : ‖O - 0‖ ^ 2 = ‖O - P‖ ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm] at h
    rw [h]
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
    sub_zero] at h2
  simp only [Complex.sub_re, Complex.sub_im] at h2
  nlinarith [h2]

theorem normalized_main (τ K L O : ℂ) (hτ : τ.im ≠ 0)
    (hK : InsideTriangleC 1 (1/2) τ K)
    (hL : InsideTriangleC 1 (τ/2) τ L)
    (hKang : InsideAngleC L 1 0 K)
    (hLang : InsideAngleC 0 τ K L)
    (h1 : angle3 K 1 0 = angle3 0 τ L)
    (h2 : angle3 L 1 K = angle3 L (τ/2) τ)
    (h3 : angle3 L τ K = angle3 1 (1/2) K)
    (hO : IsCircumcentreC 0 K L O) :
    dist O (1/2) = dist O (τ/2) := by
  obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hKrep⟩ := hK
  obtain ⟨α', β', γ', hα', hβ', hγ', hsum', hLrep⟩ := hL
  have hτne : τ ≠ 0 := tau_ne_zero hτ
  -- ## Non-degeneracy
  have hKne1 : K ≠ 1 := K_ne_one hτ hγ hKrep
  have hLne1 : L ≠ 1 := L_ne_one hτ hβ' hγ' hLrep
  have hLneτ : L ≠ τ := L_ne_tau hτ hα' hβ' hsum' hLrep
  have hKneτ : K ≠ τ := K_ne_tau hτ hα hβ hsum hKrep
  have hKne0 : K ≠ 0 := K_ne_zero τ K L α β γ α' β' γ' hτ hβ' hγ' hLrep hKang
  have hLne0 : L ≠ 0 := L_ne_zero τ K L α β γ α' β' γ' hτ hα hβ hsum hKrep hLang
  have hKneL : K ≠ L := K_ne_L τ K L α' β' γ' hτ hβ' hγ' hLrep hLneτ h3
  -- ## The parameterisation
  obtain ⟨r, ρ, z, hr, hρ, hzunit, hKz, hLz, hA1⟩ :=
    param τ K L hτ α β γ α' β' γ' hγ hα' hβ' hsum' hKrep hLrep h1
  have hQ2 := Q2_zero τ K L r ρ z α β γ α' β' γ' hτ hr hγ hα' hβ' hγ' hsum'
    hKrep hLrep hKz hLz hzunit hKang h2
  have hQ3 := Q3_zero τ K L r ρ z α β γ α' β' γ' hτ hρ hα hβ hγ hα' hβ' hγ' hsum hsum'
    hKrep hLrep hKz hLz hzunit hLang h3
  -- ## Real coordinates of `K` and `L`
  have hKre_z : K.re = 1 - r * z.re := by
    rw [hKz]; simp [Complex.mul_re]; try ring
  have hKim_z : K.im = r * z.im := by
    rw [hKz]; simp [Complex.mul_im]; try ring
  have hLre_z : L.re = τ.re * (1 - ρ * z.re) + τ.im * ρ * z.im := by
    rw [hLz]; simp [Complex.mul_re, mul_assoc]; try ring
  have hLim_z : L.im = τ.im * (1 - ρ * z.re) - τ.re * ρ * z.im := by
    rw [hLz]; simp [Complex.mul_im, mul_assoc]; try ring
  -- ## The circumcentre equations in real form
  have hO1' : O.re ^ 2 + O.im ^ 2 = (O.re - K.re) ^ 2 + (O.im - K.im) ^ 2 :=
    circ_real_form O K hO.1
  have hO2' : O.re ^ 2 + O.im ^ 2 = (O.re - L.re) ^ 2 + (O.im - L.im) ^ 2 :=
    circ_real_form O L hO.2
  -- ## Non-collinearity: `δ ≠ 0`
  have hδ : (1 - r * z.re) * (τ.im * (1 - ρ * z.re) - τ.re * ρ * z.im)
      - (r * z.im) * (τ.re * (1 - ρ * z.re) + τ.im * ρ * z.im) ≠ 0 := by
    intro hδ0
    have hdet : K.re * L.im - K.im * L.re = 0 := by
      rw [hKre_z, hKim_z, hLre_z, hLim_z]
      exact hδ0
    have hLnorm : L.re ^ 2 + L.im ^ 2 ≠ 0 := by
      intro h0
      have hre : L.re = 0 := by nlinarith [sq_nonneg L.re, sq_nonneg L.im]
      have him : L.im = 0 := by nlinarith [sq_nonneg L.re, sq_nonneg L.im]
      exact hLne0 (by apply Complex.ext <;> simp [hre, him])
    obtain ⟨lam, hk1, hk2⟩ := real_dependent_of_det_zero K.re K.im L.re L.im hdet hLnorm
    have hc1 : 2 * (O.re * K.re + O.im * K.im) = K.re ^ 2 + K.im ^ 2 :=
      two_dot_of_sq_eq O.re O.im K.re K.im hO1'
    have hc2 : 2 * (O.re * L.re + O.im * L.im) = L.re ^ 2 + L.im ^ 2 :=
      two_dot_of_sq_eq O.re O.im L.re L.im hO2'
    rcases lam_eq_zero_or_one O.re O.im K.re K.im L.re L.im lam hLnorm hk1 hk2 hc1 hc2
      with h0 | h1
    · apply hKne0
      apply Complex.ext <;> simp [hk1, hk2, h0]
    · apply hKneL
      apply Complex.ext <;> simp [hk1, hk2, h1]
  -- ## The algebraic core
  have hO1 : O.re ^ 2 + O.im ^ 2
      = (O.re - (1 - r * z.re)) ^ 2 + (O.im - r * z.im) ^ 2 := by
    rw [← hKre_z, ← hKim_z]
    exact hO1'
  have hO2 : O.re ^ 2 + O.im ^ 2
      = (O.re - (τ.re * (1 - ρ * z.re) + τ.im * ρ * z.im)) ^ 2
        + (O.im - (τ.im * (1 - ρ * z.re) - τ.re * ρ * z.im)) ^ 2 := by
    rw [← hLre_z, ← hLim_z]
    exact hO2'
  have hgoal : (O.re - 1 / 2) ^ 2 + O.im ^ 2
      = (O.re - τ.re / 2) ^ 2 + (O.im - τ.im / 2) ^ 2 :=
    algebraic_core τ.re τ.im z.re z.im r ρ O.re O.im hzunit hA1 hQ3 hQ2 hO1 hO2 hδ
  -- ## Distance equality
  rw [dist_eq_norm, dist_eq_norm]
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
  have hsq : ‖O - 1 / 2‖ ^ 2 = ‖O - τ / 2‖ ^ 2 := by
    have htauhalf : τ / 2 = τ * ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hhalf, htauhalf, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
      Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im, zero_mul, mul_zero,
      sub_zero, add_zero]
    nlinarith [hgoal]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

end Submission.Obl.Root
