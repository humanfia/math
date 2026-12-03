import Submission.Obl.br3_continuous_normal_strip_l2.Kernel
import Submission.Obl.br3_continuous_normal_strip_l2.Cutoff
import Submission.Obl.br3_continuous_normal_strip_l2.StripRows

/-!
# The tangent kernel in physical tangent length

`kernel_bound` of `Kernel.lean` is stated in the tangent variable scaled by `s`. Here it is
rescaled to the physical tangent variable, with the fixed cutoff `tangentBump` of `Cutoff.lean`
and the frame of `StripRows.lean`, in exactly the form of the kernel hypothesis of
`phase_rectangle_l2_of_kernel_bound`.
-/

open MeasureTheory Set
open scoped ContDiff ComplexConjugate

namespace Submission.Obl.br3_continuous_normal_strip_l2

set_option backward.isDefEq.respectTransparency false

/-- The squared tangent cutoff is a smooth compactly supported window. -/
theorem contDiff_tangentBump_sq : ContDiff ℝ ∞ (fun t : ℝ => tangentBump t ^ 2) :=
  tangentBump.contDiff.pow 2

theorem hasCompactSupport_tangentBump_sq :
    HasCompactSupport (fun t : ℝ => tangentBump t ^ 2) :=
  tangentBump.hasCompactSupport.comp_left (g := fun x : ℝ => x ^ 2) (by simp)

/-- **Physical tangent kernel.** The kernel hypothesis of
`phase_rectangle_l2_of_kernel_bound`, uniformly over the phase class. -/
theorem physical_kernel_bound (a₀ : ℝ) (A : ℕ → ℝ) (ha₀ : 0 < a₀) :
    ∃ B : ℝ, 0 < B ∧ ∀ (σ : ℝ) (ζ : Plane → Plane → Plane) (Φ : Plane → Plane → ℝ) (c : ℝ),
      (σ = 1 ∨ σ = -1) → ContDiff ℝ ∞ (Function.uncurry ζ) →
      (∀ v p u, a₀ * ‖u‖ ^ 2 ≤ σ * inner ℝ (fderiv ℝ (ζ v) p u) u) →
      (∀ (k : ℕ) (q : Plane × Plane),
        ‖iteratedFDeriv ℝ k (Function.uncurry fun v => fderiv ℝ (ζ v)) q‖ ≤ A k) →
      (∀ x v, HasGradientAt (Φ x) (ζ v (x - c • v)) v) →
      ∀ (s : ℝ), 0 < s → s ≤ 1 → ∀ (U : Plane →ₗᵢ[ℝ] Plane) (x0 v w : Plane),
      |(U (v - w)) 1| ≤ 2 * s →
      ‖∫ t : ℝ, ((tangentBump (t / s) ^ 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((s ^ (-2 : ℤ) * Φ (x0 + t • frameDirection U 0) v : ℝ) : ℂ)) *
        conj (Complex.exp
          (Complex.I * ((s ^ (-2 : ℤ) * Φ (x0 + t • frameDirection U 0) w : ℝ) : ℂ)))‖ ≤
        B * s * tangentDecay ((U (w - v)) 0 / s) := by
  obtain ⟨C, hC0, hC⟩ := kernel_bound (E := Plane) (fun t : ℝ => tangentBump t ^ 2)
    contDiff_tangentBump_sq hasCompactSupport_tangentBump_sq a₀ A ha₀
  refine ⟨C, hC0, ?_⟩
  intro σ ζ Φ c hσ hζ hdef hA hgrad s hs hs1 U x0 v w hnormal
  set u₀ := frameDirection U 0 with hu₀_def
  have hu₀ : ‖u₀‖ = 1 := norm_frameDirection U 0
  have hD : inner ℝ (v - w) u₀ = (U (v - w)) 0 := inner_frameDirection U (v - w) 0
  have hres : ‖(v - w) - (inner ℝ (v - w) u₀) • u₀‖ ≤ 2 * s := by
    rw [hD, norm_frame_tangent_residual]; exact hnormal
  have hk := hC σ ζ Φ c hσ hζ hdef hA hgrad s hs hs1 x0 u₀ v w hu₀ hres
  -- rescale the tangent variable
  set g : ℝ → ℂ := fun t => ((tangentBump (t / s) ^ 2 : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((s ^ (-2 : ℤ) * Φ (x0 + t • u₀) v : ℝ) : ℂ)) *
    conj (Complex.exp (Complex.I * ((s ^ (-2 : ℤ) * Φ (x0 + t • u₀) w : ℝ) : ℂ))) with hg
  have hscale : (∫ t : ℝ, g t) = (s : ℂ) * ∫ t : ℝ, g (s * t) := by
    rw [Measure.integral_comp_mul_left g s, abs_inv, abs_of_pos hs, ← smul_eq_mul,
      Complex.coe_smul, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hs.ne'), one_smul]
  have hgs : (fun t : ℝ => g (s * t)) = fun t : ℝ => ((tangentBump t ^ 2 : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((s ^ (-2:ℤ) * Φ (x0 + (s * t) • u₀) v : ℝ) : ℂ)) *
      (starRingEnd ℂ)
        (Complex.exp (Complex.I * ((s ^ (-2:ℤ) * Φ (x0 + (s * t) • u₀) w : ℝ) : ℂ))) := by
    funext t
    simp only [hg, mul_div_cancel_left₀ t hs.ne']
  change ‖∫ t : ℝ, g t‖ ≤ C * s * tangentDecay ((U (w - v)) 0 / s)
  rw [hscale, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, hgs]
  have hswap : (U (w - v)) 0 = -(inner ℝ (v - w) u₀) := by
    rw [hD, show w - v = -(v - w) by abel, map_neg, PiLp.neg_apply]
  rw [hswap, neg_div, tangentDecay, neg_sq]
  calc s * ‖∫ t : ℝ, ((tangentBump t ^ 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((s ^ (-2:ℤ) * Φ (x0 + (s * t) • u₀) v : ℝ) : ℂ)) *
        (starRingEnd ℂ)
          (Complex.exp (Complex.I * ((s ^ (-2:ℤ) * Φ (x0 + (s * t) • u₀) w : ℝ) : ℂ)))‖
      ≤ s * (C / (1 + (inner ℝ (v - w) u₀ / s) ^ 2)) :=
        mul_le_mul_of_nonneg_left hk hs.le
    _ = C * s * (1 + (inner ℝ (v - w) u₀ / s) ^ 2)⁻¹ := by
        rw [div_eq_mul_inv]; ring

end Submission.Obl.br3_continuous_normal_strip_l2
