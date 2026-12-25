import Submission.Obl.Forrelation__gaussian_promise.Definitions
import Mathlib.Tactic

namespace Submission.Obl.Forrelation__gaussian_promise

/-- The mass of independent sign-valued random variables with prescribed means. -/
noncomputable def roundingDensity {I : Type*} [Fintype I] (b : I → ℝ) (a : I → Bool) : ℝ :=
  ∏ i, (1 + (if a i then (-1 : ℝ) else 1) * b i) / 2

theorem roundingDensity_sum {I : Type*} [Fintype I] [DecidableEq I] (b : I → ℝ) :
    (∑ a, roundingDensity b a) = 1 := by
  classical
  unfold roundingDensity
  rw [← Fintype.prod_sum
    (fun i (v : Bool) => (1 + (if v then (-1 : ℝ) else 1) * b i) / 2)]
  apply Finset.prod_eq_one
  intro i _
  simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
  ring

theorem roundingDensity_mem_Icc {I : Type*} [Fintype I] (b : I → ℝ)
    (hb : ∀ i, |b i| ≤ 1) (a : I → Bool) : roundingDensity b a ∈ Set.Icc (0 : ℝ) 1 := by
  have hf : ∀ i, (1 + (if a i then (-1 : ℝ) else 1) * b i) / 2 ∈ Set.Icc (0 : ℝ) 1 := by
    intro i
    have hi := abs_le.mp (hb i)
    cases a i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      constructor <;> nlinarith
  exact ⟨Finset.prod_nonneg (fun i _ => (hf i).1),
    Finset.prod_le_one₀ (fun i _ => (hf i).1) (fun i _ => (hf i).2)⟩

theorem abs_gaussianCDF_le_half (x : ℝ) : |gaussianCDF x| ≤ 1 / 2 := by
  have h₀ := ProbabilityTheory.cdf_nonneg (ProbabilityTheory.gaussianReal 0 1) x
  have h₁ := ProbabilityTheory.cdf_le_one (ProbabilityTheory.gaussianReal 0 1) x
  rw [abs_le]
  dsimp [gaussianCDF]
  constructor <;> linarith

theorem measurable_gaussianCDF : Measurable gaussianCDF :=
  (ProbabilityTheory.monotone_cdf (ProbabilityTheory.gaussianReal 0 1)).measurable.sub
    measurable_const

theorem abs_gaussianBias_le_one (k t : ℕ)
    (G : Fin (k + 1) × Fin (4 ^ t) → ℝ) (h : Fin (k + 2)) (j : Fin (4 ^ t)) :
    |gaussianBias k t G h j| ≤ 1 := by
  unfold gaussianBias
  rw [abs_mul]
  apply mul_le_one₀ ?_ (abs_nonneg _) ?_
  all_goals split_ifs
  all_goals try norm_num
  all_goals exact (abs_gaussianCDF_le_half _).trans (by norm_num)

theorem measurable_gaussianBias (k t : ℕ) (h : Fin (k + 2)) (j : Fin (4 ^ t)) :
    Measurable (fun G : Fin (k + 1) × Fin (4 ^ t) → ℝ => gaussianBias k t G h j) := by
  have hgauss : Measurable gaussianCDF := measurable_gaussianCDF
  unfold gaussianBias
  by_cases h0 : (h : ℕ) = 0
  · by_cases hk : (h : ℕ) = k + 1
    · try rw [if_pos h0]
      try rw [if_pos hk]
      try rw [decide_eq_true_iff.mpr h0]
      try rw [decide_eq_true_iff.mpr hk]
      first | exact measurable_const | exact measurable_gaussianCDF.comp (measurable_pi_apply _) | fun_prop
    · try rw [if_pos h0]
      try rw [if_neg hk]
      try rw [decide_eq_true_iff.mpr h0]
      try rw [decide_eq_false_iff_not.mpr hk]
      first | exact measurable_const | exact measurable_gaussianCDF.comp (measurable_pi_apply _) | fun_prop
  · by_cases hk : (h : ℕ) = k + 1
    · try rw [if_neg h0]
      try rw [if_pos hk]
      try rw [decide_eq_false_iff_not.mpr h0]
      try rw [decide_eq_true_iff.mpr hk]
      first | exact measurable_const | exact measurable_gaussianCDF.comp (measurable_pi_apply _) | fun_prop
    · try rw [if_neg h0]
      try rw [if_neg hk]
      try rw [decide_eq_false_iff_not.mpr h0]
      try rw [decide_eq_false_iff_not.mpr hk]
      first | exact measurable_const | exact measurable_gaussianCDF.comp (measurable_pi_apply _) | fun_prop

theorem gaussian_density_measurable (k t : ℕ) (a : Input k t) :
    Measurable (fun G : Fin (k + 1) × Fin (4 ^ t) → ℝ =>
      roundingDensity (fun hj : Fin (k + 2) × Fin (4 ^ t) => gaussianBias k t G hj.1 hj.2)
        (fun hj => a (finProdFinEquiv hj))) := by
  unfold roundingDensity
  apply Finset.measurable_prod
  intro hj _
  exact (measurable_const.add (measurable_const.mul (measurable_gaussianBias k t hj.1 hj.2))).div_const 2

theorem gaussian_density_integrable (k t : ℕ) (a : Input k t) :
    MeasureTheory.Integrable
      (fun G : Fin (k + 1) × Fin (4 ^ t) → ℝ =>
        roundingDensity (fun hj : Fin (k + 2) × Fin (4 ^ t) => gaussianBias k t G hj.1 hj.2)
          (fun hj => a (finProdFinEquiv hj)))
      (MeasureTheory.Measure.pi (fun _ : Fin (k + 1) × Fin (4 ^ t) =>
        ProbabilityTheory.gaussianReal 0 1)) := by
  apply MeasureTheory.Integrable.of_bound (gaussian_density_measurable k t a).aestronglyMeasurable 1
  apply Filter.Eventually.of_forall
  intro G
  have hb := roundingDensity_mem_Icc
    (fun hj : Fin (k + 2) × Fin (4 ^ t) => gaussianBias k t G hj.1 hj.2)
    (fun hj => abs_gaussianBias_le_one k t G hj.1 hj.2)
    (fun hj => a (finProdFinEquiv hj))
  simpa only [Real.norm_eq_abs, abs_of_nonneg hb.1] using hb.2

theorem gaussianLaw_nonneg (k t : ℕ) (a : Input k t) : 0 ≤ gaussianLaw k t a := by
  apply MeasureTheory.integral_nonneg
  intro G
  change 0 ≤ roundingDensity
    (fun hj : Fin (k + 2) × Fin (4 ^ t) => gaussianBias k t G hj.1 hj.2)
    (fun hj => a (finProdFinEquiv hj))
  exact (roundingDensity_mem_Icc
    (fun hj : Fin (k + 2) × Fin (4 ^ t) => gaussianBias k t G hj.1 hj.2)
    (fun hj => abs_gaussianBias_le_one k t G hj.1 hj.2)
    (fun hj => a (finProdFinEquiv hj))).1

theorem roundingDensity_sum_equiv {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (e : I ≃ J) (b : I → ℝ) :
    (∑ a : J → Bool, roundingDensity b (fun i => a (e i))) = 1 := by
  let E : (J → Bool) ≃ (I → Bool) := (Equiv.piCongrLeft (fun _ : J => Bool) e).symm
  have hs := Equiv.sum_comp E (roundingDensity b)
  exact hs.trans (roundingDensity_sum _)

theorem gaussian_density_sum (k t : ℕ) (G : Fin (k + 1) × Fin (4 ^ t) → ℝ) :
    (∑ a : Input k t,
      roundingDensity (fun hj : Fin (k + 2) × Fin (4 ^ t) => gaussianBias k t G hj.1 hj.2)
        (fun hj => a (finProdFinEquiv hj))) = 1 :=
  roundingDensity_sum_equiv
    (finProdFinEquiv : Fin (k + 2) × Fin (4 ^ t) ≃ Fin ((k + 2) * 4 ^ t)) _

theorem gaussianLaw_sum (k t : ℕ) : (∑ a, gaussianLaw k t a) = 1 := by
  change (∑ a : Input k t, ∫ G : Fin (k + 1) × Fin (4 ^ t) → ℝ,
    roundingDensity (fun hj : Fin (k + 2) × Fin (4 ^ t) => gaussianBias k t G hj.1 hj.2)
      (fun hj => a (finProdFinEquiv hj))
    ∂MeasureTheory.Measure.pi (fun _ : Fin (k + 1) × Fin (4 ^ t) =>
      ProbabilityTheory.gaussianReal 0 1)) = 1
  rw [← MeasureTheory.integral_finsetSum _ (fun a _ => gaussian_density_integrable k t a)]
  simp only [gaussian_density_sum]
  simp

end Submission.Obl.Forrelation__gaussian_promise
