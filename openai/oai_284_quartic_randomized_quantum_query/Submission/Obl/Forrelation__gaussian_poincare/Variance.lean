import Mathlib

open MeasureTheory Set

namespace Submission.Obl.Forrelation__gaussian_poincare

/-- The squared difference of two independent copies integrates to twice the centered square. -/
lemma integral_prod_sq_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : Integrable f μ) (hf2 : Integrable (fun x => (f x) ^ 2) μ) :
    (∫ z : Ω × Ω, (f z.1 - f z.2) ^ 2 ∂μ.prod μ) =
      2 * ∫ x, (f x - ∫ y, f y ∂μ) ^ 2 ∂μ := by
  let m := ∫ y, f y ∂μ
  have hcenter : (∫ x, (f x - m) ^ 2 ∂μ) = (∫ x, (f x) ^ 2 ∂μ) - m ^ 2 := by
    calc
      (∫ x, (f x - m) ^ 2 ∂μ) =
          ∫ x, ((f x) ^ 2 - (2 * m) * f x + m ^ 2) ∂μ := by
        congr 1
        funext x
        ring
      _ = _ := by
        rw [integral_add (f := fun x => (f x) ^ 2 - (2 * m) * f x) (g := fun _ => m ^ 2) (hf2.sub (hf.const_mul (2 * m))) (integrable_const (m ^ 2)),
          integral_sub hf2 (hf.const_mul (2 * m)), integral_const_mul, integral_const]
        simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
        dsimp [m]
        ring
  have hprod : Integrable (fun z : Ω × Ω => f z.1 * f z.2) (μ.prod μ) :=
    hf.mul_prod hf
  calc
    (∫ z : Ω × Ω, (f z.1 - f z.2) ^ 2 ∂μ.prod μ) =
        ∫ z : Ω × Ω, ((f z.1) ^ 2 - 2 * (f z.1 * f z.2) + (f z.2) ^ 2)
          ∂μ.prod μ := by
      congr 1
      funext z
      ring
    _ = 2 * ((∫ x, (f x) ^ 2 ∂μ) - m ^ 2) := by
      rw [integral_add (f := fun z : Ω × Ω => (f z.1) ^ 2 - 2 * (f z.1 * f z.2))
        (g := fun z : Ω × Ω => (f z.2) ^ 2) ((hf2.comp_fst μ).sub (hprod.const_mul 2)) (hf2.comp_snd μ),
        integral_sub (hf2.comp_fst μ) (hprod.const_mul 2), integral_const_mul,
        integral_prod_mul, integral_fun_fst (fun x => (f x) ^ 2),
        integral_fun_snd (fun x => (f x) ^ 2)]
      simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
      dsimp [m]
      ring
    _ = _ := by rw [← hcenter]

end Submission.Obl.Forrelation__gaussian_poincare
