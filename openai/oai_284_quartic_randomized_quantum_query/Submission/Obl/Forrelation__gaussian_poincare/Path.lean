import Mathlib

namespace Submission.Obl.Forrelation__gaussian_poincare

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma continuous_rotation_fst :
    Continuous (fun z : ℝ × (E × E) => (ContinuousLinearMap.rotation z.1 z.2).1) := by
  change Continuous (fun z : ℝ × (E × E) =>
    Real.cos z.1 • z.2.1 + Real.sin z.1 • z.2.2)
  fun_prop

lemma continuous_rotation_snd :
    Continuous (fun z : ℝ × (E × E) => (ContinuousLinearMap.rotation z.1 z.2).2) := by
  change Continuous (fun z : ℝ × (E × E) =>
    -Real.sin z.1 • z.2.1 + Real.cos z.1 • z.2.2)
  fun_prop

/-- The second rotated component is the velocity of the first component. -/
lemma hasDerivAt_rotation_fst (z : E × E) (t : ℝ) :
    HasDerivAt (fun s => (ContinuousLinearMap.rotation s z).1)
      (ContinuousLinearMap.rotation t z).2 t := by
  change HasDerivAt (fun s => Real.cos s • z.1 + Real.sin s • z.2)
    (-Real.sin t • z.1 + Real.cos t • z.2) t
  exact ((Real.hasDerivAt_cos t).smul_const z.1).add
    ((Real.hasDerivAt_sin t).smul_const z.2)

lemma hasDerivAt_comp_rotation {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    (z : E × E) (t : ℝ) :
    HasDerivAt (fun s => f (ContinuousLinearMap.rotation s z).1)
      (fderiv ℝ f (ContinuousLinearMap.rotation t z).1
        (ContinuousLinearMap.rotation t z).2) t := by
  exact ((hf.differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_rotation_fst z t)

lemma continuous_rotated_derivative {f : E → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (fun z : ℝ × (E × E) =>
      fderiv ℝ f (ContinuousLinearMap.rotation z.1 z.2).1
        (ContinuousLinearMap.rotation z.1 z.2).2) := by
  exact ((hf.continuous_fderiv (by norm_num)).comp continuous_rotation_fst).clm_apply
    continuous_rotation_snd

end Submission.Obl.Forrelation__gaussian_poincare
