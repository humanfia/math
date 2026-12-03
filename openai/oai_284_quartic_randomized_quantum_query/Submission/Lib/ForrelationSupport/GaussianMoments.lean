/-
Adapted from: here:o001
Checked workspace proofs by sessions x0011, x0018 and x0021.
-/

import Submission.Lib.ForrelationSupport.GaussianBasics

namespace Submission.Lib.ForrelationSupport

/-- Every sign character under independent rounding has its prescribed product mean. -/
theorem roundingDensity_character_sum {I : Type*} [Fintype I] [DecidableEq I]
    (b : I → ℝ) (S : Finset I) :
    (∑ a : I → Bool, roundingDensity b a *
      (∏ i ∈ S, if a i then (-1 : ℝ) else 1)) = ∏ i ∈ S, b i := by
  classical
  calc
    _ = ∑ a : I → Bool, ∏ i : I,
        ((1 + (if a i then (-1 : ℝ) else 1) * b i) / 2) *
          (if i ∈ S then (if a i then (-1 : ℝ) else 1) else 1) := by
      apply Finset.sum_congr rfl
      intro a _
      have hc : (∏ i : I, if i ∈ S then (if a i then (-1 : ℝ) else 1) else 1) =
          ∏ i ∈ S, if a i then (-1 : ℝ) else 1 := by simp
      rw [roundingDensity, ← hc, ← Finset.prod_mul_distrib]
    _ = ∏ i : I, ∑ v : Bool,
        ((1 + (if v then (-1 : ℝ) else 1) * b i) / 2) *
          (if i ∈ S then (if v then (-1 : ℝ) else 1) else 1) :=
      (Fintype.prod_sum (fun i (v : Bool) =>
        ((1 + (if v then (-1 : ℝ) else 1) * b i) / 2) *
          (if i ∈ S then (if v then (-1 : ℝ) else 1) else 1))).symm
    _ = ∏ i : I, if i ∈ S then b i else 1 := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ S <;> simp only [Fintype.sum_bool, hi, ↓reduceIte, Bool.false_eq_true] <;> ring
    _ = _ := by simp

theorem roundingDensity_character_sum_equiv {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (e : I ≃ J) (b : I → ℝ) (S : Finset I) :
    (∑ a : J → Bool, roundingDensity b (fun i => a (e i)) *
      (∏ i ∈ S, if a (e i) then (-1 : ℝ) else 1)) = ∏ i ∈ S, b i := by
  let E : (J → Bool) ≃ (I → Bool) := (Equiv.piCongrLeft (fun _ : J => Bool) e).symm
  have hs := Equiv.sum_comp E (fun a => roundingDensity b a *
    (∏ i ∈ S, if a i then (-1 : ℝ) else 1))
  exact hs.trans (roundingDensity_character_sum b S)

/-- Exchange a finite Boolean expectation with the latent Gaussian expectation. -/
theorem gaussianLaw_expectation (k t : ℕ) (f : Input k t → ℝ) :
    (∑ a, gaussianLaw k t a * f a) =
      ∫ G : Fin (k + 1) × Fin (4 ^ t) → ℝ,
        ∑ a : Input k t,
          roundingDensity (fun hj : Fin (k + 2) × Fin (4 ^ t) => gaussianBias k t G hj.1 hj.2)
            (fun hj => a (finProdFinEquiv hj)) * f a
      ∂MeasureTheory.Measure.pi (fun _ : Fin (k + 1) × Fin (4 ^ t) =>
        ProbabilityTheory.gaussianReal 0 1) := by
  rw [MeasureTheory.integral_finsetSum _ (fun a _ => (gaussian_density_integrable k t a).mul_const (f a))]
  apply Finset.sum_congr rfl
  intro a _
  exact (MeasureTheory.integral_mul_const (f a) _).symm

/-- Gaussian-law Fourier moments are products of the smooth chain biases. -/
theorem gaussianLaw_character (k t : ℕ) (S : Finset (Fin (k + 2) × Fin (4 ^ t))) :
    (∑ a : Input k t, gaussianLaw k t a *
      (∏ hj ∈ S, if a (finProdFinEquiv hj) then (-1 : ℝ) else 1)) =
      ∫ G : Fin (k + 1) × Fin (4 ^ t) → ℝ,
        ∏ hj ∈ S, gaussianBias k t G hj.1 hj.2
      ∂MeasureTheory.Measure.pi (fun _ : Fin (k + 1) × Fin (4 ^ t) =>
        ProbabilityTheory.gaussianReal 0 1) := by
  rw [gaussianLaw_expectation]
  apply MeasureTheory.integral_congr_ae
  apply Filter.Eventually.of_forall
  intro G
  exact roundingDensity_character_sum_equiv
    (finProdFinEquiv : Fin (k + 2) × Fin (4 ^ t) ≃ Fin ((k + 2) * 4 ^ t)) _ S

end Submission.Lib.ForrelationSupport
