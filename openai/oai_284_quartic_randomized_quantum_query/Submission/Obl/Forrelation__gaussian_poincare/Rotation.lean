import Submission.Obl.Forrelation__gaussian_poincare.Gaussian

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Submission.Obl.Forrelation__gaussian_poincare

variable {I : Type} [Fintype I] [DecidableEq I]

noncomputable def rotation (c s : ℝ) :
    ((I → ℝ) × (I → ℝ)) →L[ℝ] ((I → ℝ) × (I → ℝ)) :=
  (c • ContinuousLinearMap.fst ℝ (I → ℝ) (I → ℝ) +
    s • ContinuousLinearMap.snd ℝ (I → ℝ) (I → ℝ)).prod
  ((-s) • ContinuousLinearMap.fst ℝ (I → ℝ) (I → ℝ) +
    c • ContinuousLinearMap.snd ℝ (I → ℝ) (I → ℝ))

theorem rotation_apply (c s : ℝ) (p : (I → ℝ) × (I → ℝ)) :
    rotation c s p = (c • p.1 + s • p.2, (-s) • p.1 + c • p.2) := rfl

theorem charFunDual_gamma_prod (L : ((I → ℝ) × (I → ℝ)) →L[ℝ] ℝ) :
    charFunDual ((gamma I).prod (gamma I)) L =
      Complex.exp (-((∑ i, (L (Pi.single i 1, 0) : ℂ) ^ 2) +
        ∑ i, (L (0, Pi.single i 1) : ℂ) ^ 2) / 2) := by
  rw [charFunDual_prod, charFunDual_gamma, charFunDual_gamma, ← Complex.exp_add]
  congr 1
  change -(∑ i, (L (Pi.single i 1, 0) : ℂ) ^ 2) / 2 +
    -(∑ i, (L (0, Pi.single i 1) : ℂ) ^ 2) / 2 = _
  ring

theorem rotation_measurePreserving {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    MeasurePreserving (rotation (I := I) c s) ((gamma I).prod (gamma I))
      ((gamma I).prod (gamma I)) := by
  refine ⟨by fun_prop, ?_⟩
  apply Measure.ext_of_charFunDual
  ext L
  rw [charFunDual_map, charFunDual_gamma_prod, charFunDual_gamma_prod]
  congr 1
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  have hfst : rotation c s (Pi.single i 1, (0 : I → ℝ)) =
      c • (Pi.single i 1, (0 : I → ℝ)) +
        (-s) • ((0 : I → ℝ), Pi.single i 1) := by
    simp [rotation_apply, Prod.smul_mk, Prod.mk_add_mk]
  have hsnd : rotation c s ((0 : I → ℝ), Pi.single i 1) =
      s • (Pi.single i 1, (0 : I → ℝ)) +
        c • ((0 : I → ℝ), Pi.single i 1) := by
    simp [rotation_apply, Prod.smul_mk, Prod.mk_add_mk]
  simp only [ContinuousLinearMap.comp_apply, hfst, hsnd, map_add, map_smul,
    smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg]
  have hcs' : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  calc
    _ = ((c : ℂ) ^ 2 + (s : ℂ) ^ 2) *
        ((L (Pi.single i 1, 0) : ℂ) ^ 2 + (L (0, Pi.single i 1) : ℂ) ^ 2) := by ring
    _ = _ := by rw [hcs', one_mul]

theorem trig_rotation_measurePreserving (t : ℝ) :
    MeasurePreserving (rotation (I := I) (Real.cos t) (Real.sin t))
      ((gamma I).prod (gamma I)) ((gamma I).prod (gamma I)) :=
  rotation_measurePreserving (Real.cos_sq_add_sin_sq t)

end Submission.Obl.Forrelation__gaussian_poincare
