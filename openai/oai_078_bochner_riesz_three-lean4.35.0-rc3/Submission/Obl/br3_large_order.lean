import Mathlib
import ChallengeDeps
import Submission.Obl.br3_disc_slicing
import Submission.Obl.br3_endpoint_expansion
import Submission.Lib.BR3Convolution
import Submission.Obl.br3_young_l1_l3
import Submission.Obl.br3_large_order.Decay
set_option linter.unusedVariables false

/-!
# `Submission.br3_large_order`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.br3_large_order`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/br3_large_order/`
belong to this obligation.
-/

open MeasureTheory

namespace Submission.Obl.br3_large_order

/-- Schwartz inputs admit the convolution representation, by the accepted Fubini library. -/
theorem schwartz_convolution : ∀ δ : ℝ, 0 < δ →
    ∀ (f : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ)
      (x : EuclideanSpace ℝ (Fin 3)),
      bochnerRiesz δ (⇑f) x = ∫ y : EuclideanSpace ℝ (Fin 3),
        (∫ ξ : EuclideanSpace ℝ (Fin 3),
          ((max (1 - ‖ξ‖ ^ 2) 0 ^ δ : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (inner ℝ (x - y) ξ : ℝ))) * f y := by
  intro δ hδ f x
  exact Submission.Lib.BR3Convolution.kernel_representation δ hδ f x

/-- The inverse Fourier kernel, with exactly the integrand of the frozen children. -/
noncomputable def kernel (δ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ∫ ξ : EuclideanSpace ℝ (Fin 3), ((max (1 - ‖ξ‖ ^ 2) 0 ^ δ : ℝ) : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x ξ : ℝ))

/-- The endpoint expansion yields an integrable kernel above the classical threshold. -/
theorem integrable_kernel {δ : ℝ} (hδ : 1 < δ) : Integrable (kernel δ) := by
  have hδpos : 0 < δ := by linarith
  obtain ⟨bp, bm, hbp, hbm, hexpansion, hsymbol⟩ := br3_endpoint_expansion δ hδpos
  have hrepr (x : EuclideanSpace ℝ (Fin 3)) :
      kernel δ x = ((Real.pi / (δ + 1) : ℝ) : ℂ) *
        (Complex.exp (2 * Real.pi * Complex.I * (‖x‖ : ℂ)) * bp ‖x‖ +
          Complex.exp (-(2 * Real.pi * Complex.I * (‖x‖ : ℂ))) * bm ‖x‖) := by
    rw [kernel, br3_disc_slicing δ hδpos x, hexpansion]
  have hcont : Continuous (kernel δ) := by
    have hbpcont : Continuous bp := hbp.continuous
    have hbmcont : Continuous bm := hbm.continuous
    have heq := funext hrepr
    rw [heq]
    fun_prop
  obtain ⟨C, hC⟩ := hsymbol 0
  have hCbound (R : ℝ) (hR : 1 ≤ R) :
      ‖bp R‖ ≤ C * R ^ (-2 - δ) ∧ ‖bm R‖ ≤ C * R ^ (-2 - δ) := by
    simpa using hC R hR
  have hCnonneg : 0 ≤ C :=
    (norm_nonneg (bp 1)).trans (by simpa using (hCbound 1 le_rfl).1)
  refine integrable_of_decay hcont (r := 2 + δ)
    (C := ‖((Real.pi / (δ + 1) : ℝ) : ℂ)‖ * (2 * C)) (by linarith)
    (by positivity) ?_
  intro x hx
  have hplus : ‖Complex.exp (2 * Real.pi * Complex.I * (‖x‖ : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  have hminus : ‖Complex.exp (-(2 * Real.pi * Complex.I * (‖x‖ : ℂ)))‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  rw [hrepr, norm_mul]
  have hsum :
      ‖Complex.exp (2 * Real.pi * Complex.I * (‖x‖ : ℂ)) * bp ‖x‖ +
        Complex.exp (-(2 * Real.pi * Complex.I * (‖x‖ : ℂ))) * bm ‖x‖‖ ≤
      2 * C * ‖x‖ ^ (-(2 + δ)) := by
    calc
      _ ≤ ‖Complex.exp (2 * Real.pi * Complex.I * (‖x‖ : ℂ)) * bp ‖x‖‖ +
          ‖Complex.exp (-(2 * Real.pi * Complex.I * (‖x‖ : ℂ))) * bm ‖x‖‖ := norm_add_le _ _
      _ = ‖bp ‖x‖‖ + ‖bm ‖x‖‖ := by rw [norm_mul, norm_mul, hplus, hminus]; simp
      _ ≤ C * ‖x‖ ^ (-2 - δ) + C * ‖x‖ ^ (-2 - δ) :=
        add_le_add (hCbound ‖x‖ hx).1 (hCbound ‖x‖ hx).2
      _ = 2 * C * ‖x‖ ^ (-(2 + δ)) := by rw [show -2 - δ = -(2 + δ) by ring]; ring
  exact (mul_le_mul_of_nonneg_left hsum (norm_nonneg _)).trans_eq (by ring)

end Submission.Obl.br3_large_order

theorem Submission.br3_large_order : ∀ δ : ℝ, 1 < δ → ∃ C : ℝ, ∀ f : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ, MeasureTheory.eLpNorm (bochnerRiesz δ f) 3 MeasureTheory.volume ≤ ENNReal.ofReal C * MeasureTheory.eLpNorm (⇑f) 3 MeasureTheory.volume := by
  intro δ hδ
  have hK := Submission.Obl.br3_large_order.integrable_kernel hδ
  refine ⟨(eLpNorm (Submission.Obl.br3_large_order.kernel δ) 1 volume).toReal, ?_⟩
  intro f
  have hrepr : bochnerRiesz δ (⇑f) = fun x : EuclideanSpace ℝ (Fin 3) =>
      ∫ y, Submission.Obl.br3_large_order.kernel δ (x - y) * f y := by
    funext x
    exact Submission.Obl.br3_large_order.schwartz_convolution δ (by linarith) f x
  rw [hrepr, ENNReal.ofReal_toReal (memLp_one_iff_integrable.mpr hK).eLpNorm_ne_top]
  exact Submission.br3_young_l1_l3 _ _ hK (f.memLp 3)
