import Mathlib
import ChallengeDeps
import Submission.Seed.BR3.Basic
set_option linter.unusedVariables false

/-!
# `Submission.br3_schwartz_convolution`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.br3_schwartz_convolution`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/br3_schwartz_convolution/`
belong to this obligation.
-/

theorem Submission.br3_schwartz_convolution : ∀ δ : ℝ, 0 < δ → ∀ (f : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ) (x : EuclideanSpace ℝ (Fin 3)), bochnerRiesz δ (⇑f) x = ∫ y : EuclideanSpace ℝ (Fin 3), (∫ ξ : EuclideanSpace ℝ (Fin 3), ((max (1 - ‖ξ‖ ^ 2) 0 ^ δ : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (inner ℝ (x - y) ξ : ℝ))) * f y := by
  intro δ hδ f x
  let m : EuclideanSpace ℝ (Fin 3) → ℂ :=
    fun ξ => (Submission.Seed.BR3.brMult δ ξ : ℂ)
  have hm : MeasureTheory.Integrable m := Submission.Seed.BR3.integrable_brMult hδ
  have hnorm (t : ℝ) :
      ‖Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))‖ = 1 := by
    simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  have hc : Continuous (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      Complex.exp (2 * Real.pi * Complex.I * (inner ℝ (x - p.2) p.1 : ℝ))) := by
    fun_prop
  have hint : MeasureTheory.Integrable
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
        m p.1 * f p.2 *
          Complex.exp (2 * Real.pi * Complex.I * (inner ℝ (x - p.2) p.1 : ℝ)))
      (MeasureTheory.volume.prod MeasureTheory.volume) := by
    apply (hm.mul_prod f.integrable).mul_bdd hc.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun p => (hnorm (inner ℝ (x - p.2) p.1)).le
  have hphase (ξ y : EuclideanSpace ℝ (Fin 3)) :
      Complex.exp (-(2 * Real.pi * Complex.I * (inner ℝ y ξ : ℝ))) *
          Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x ξ : ℝ)) =
        Complex.exp (2 * Real.pi * Complex.I * (inner ℝ (x - y) ξ : ℝ)) := by
    rw [← Complex.exp_add, inner_sub_left]
    congr 1
    push_cast
    ring
  change (∫ ξ, m ξ * fourierHatR3 (⇑f) ξ *
      Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x ξ : ℝ))) = _
  calc
    _ = ∫ ξ, ∫ y, m ξ * f y *
        Complex.exp (2 * Real.pi * Complex.I * (inner ℝ (x - y) ξ : ℝ)) := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards [] with ξ
      rw [fourierHatR3, ← MeasureTheory.integral_const_mul,
        ← MeasureTheory.integral_mul_const]
      apply MeasureTheory.integral_congr_ae
      filter_upwards [] with y
      calc
        _ = m ξ * f y *
            (Complex.exp (-(2 * Real.pi * Complex.I * (inner ℝ y ξ : ℝ))) *
              Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x ξ : ℝ))) := by ring
        _ = _ := by rw [hphase]
    _ = ∫ y, ∫ ξ, m ξ * f y *
        Complex.exp (2 * Real.pi * Complex.I * (inner ℝ (x - y) ξ : ℝ)) :=
      MeasureTheory.integral_integral_swap hint
    _ = _ := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards [] with y
      rw [← MeasureTheory.integral_mul_const]
      apply MeasureTheory.integral_congr_ae
      filter_upwards [] with ξ
      change m ξ * f y * _ = (m ξ * _) * f y
      ring
