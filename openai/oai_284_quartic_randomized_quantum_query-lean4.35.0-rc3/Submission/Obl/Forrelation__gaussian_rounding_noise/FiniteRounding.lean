import Submission.Obl.Forrelation__gaussian_rounding_noise.FiniteVariance
import Submission.Obl.Quartic__coherent_gap_amplification.Probability

set_option autoImplicit false

namespace Submission.Obl.Forrelation__gaussian_rounding_noise

open Submission.Obl.Quartic__randomized_totalization
open Submission.Obl.Quartic__coherent_gap_amplification

/-- The sign associated to a Boolean coordinate. -/
def roundingSign (a : Bool) : ℝ := if a then -1 else 1

/-- A sign with prescribed mean in the unit interval. -/
noncomputable def meanLaw (m : ℝ) (hm : |m| ≤ 1) : Law Bool where
  weight a := (1 + roundingSign a * m) / 2
  nonneg a := by
    have h := abs_le.mp hm
    cases a <;> dsimp [roundingSign] <;> linarith
  total := by simp [roundingSign]; ring

@[simp] theorem meanLaw_expect_sign (m : ℝ) (hm : |m| ≤ 1) :
    (meanLaw m hm).expect roundingSign = m := by
  simp [Law.expect, meanLaw, roundingSign]
  ring

/-- The exact one-coordinate conditional variance. -/
theorem finiteVariance_meanLaw (m : ℝ) (hm : |m| ≤ 1) (f : Bool → ℝ) :
    finiteVariance (meanLaw m hm) f =
      (1 - m ^ 2) * ((f false - f true) / 2) ^ 2 := by
  rw [finiteVariance_eq]
  simp [Law.expect, meanLaw, roundingSign]
  ring

/-- The conditional sign variance is at most one. -/
theorem finiteVariance_meanLaw_le (m : ℝ) (hm : |m| ≤ 1) (f : Bool → ℝ) :
    finiteVariance (meanLaw m hm) f ≤ ((f false - f true) / 2) ^ 2 := by
  rw [finiteVariance_meanLaw]
  nlinarith [mul_nonneg (sq_nonneg m) (sq_nonneg ((f false - f true) / 2))]

/-- Product-sign variance is bounded by the squared half coordinate differences. -/
theorem rounding_variance_le {I : Type*} [Fintype I] [DecidableEq I]
    (b : I → ℝ) (hb : ∀ i, |b i| ≤ 1) (f : (I → Bool) → ℝ) :
    (Law.pi (fun i => meanLaw (b i) (hb i))).expect
        (fun a => (f a - (Law.pi (fun i => meanLaw (b i) (hb i))).expect f) ^ 2) ≤
      ∑ i : I, (Law.pi (fun i => meanLaw (b i) (hb i))).expect
        (fun a => ((f (Function.update a i false) -
          f (Function.update a i true)) / 2) ^ 2) := by
  calc
    _ ≤ ∑ i : I, (Law.pi (fun i => meanLaw (b i) (hb i))).expect
        (fun a => finiteVariance (meanLaw (b i) (hb i))
          (fun x => f (Function.update a i x))) := finiteVariance_pi _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      apply Law.expect_mono
      intro a
      exact finiteVariance_meanLaw_le _ _ _

/-- An arbitrary block-multilinear path polynomial. -/
def blockPolynomial {H J : Type*} [Fintype H] [Fintype J] [DecidableEq H]
    (c : (H → J) → ℝ) (z : H × J → ℝ) : ℝ :=
  ∑ p : H → J, c p * ∏ h : H, z (h, p h)

/-- A path uses each sign coordinate at most once, so its mean factors. -/
theorem expect_path_sign {H J : Type*} [Fintype H] [Fintype J]
    [DecidableEq H] [DecidableEq J] (b : H × J → ℝ) (hb : ∀ i, |b i| ≤ 1)
    (p : H → J) :
    (Law.pi (fun i => meanLaw (b i) (hb i))).expect
        (fun a => ∏ h : H, roundingSign (a (h, p h))) =
      ∏ h : H, b (h, p h) := by
  classical
  have hprod (a : H × J → Bool) :
      (∏ i : H × J, if i.2 = p i.1 then roundingSign (a i) else 1) =
        ∏ h : H, roundingSign (a (h, p h)) := by
    rw [Fintype.prod_prod_type]
    simp
  simp_rw [← hprod]
  rw [expect_pi_product (fun i => meanLaw (b i) (hb i))
    (fun i a => if i.2 = p i.1 then roundingSign a else 1)]
  have hmean (i : H × J) :
      (meanLaw (b i) (hb i)).expect
        (fun a => if i.2 = p i.1 then roundingSign a else 1) =
        if i.2 = p i.1 then b i else 1 := by
    by_cases hi : i.2 = p i.1 <;> simp [hi]
  simp_rw [hmean]
  rw [Fintype.prod_prod_type]
  simp

/-- Independent rounding preserves the mean of the block-multilinear polynomial. -/
theorem expect_blockPolynomial {H J : Type*} [Fintype H] [Fintype J]
    [DecidableEq H] [DecidableEq J] (c : (H → J) → ℝ)
    (b : H × J → ℝ) (hb : ∀ i, |b i| ≤ 1) :
    (Law.pi (fun i => meanLaw (b i) (hb i))).expect
        (fun a => blockPolynomial c (fun i => roundingSign (a i))) =
      blockPolynomial c b := by
  simp only [blockPolynomial, Law.expect_sum, Law.expect_mul, expect_path_sign]

/-- Conditional rounding error for an arbitrary block-multilinear path polynomial. -/
theorem blockPolynomial_rounding_variance_le {H J : Type*}
    [Fintype H] [Fintype J] [DecidableEq H] [DecidableEq J]
    (c : (H → J) → ℝ) (b : H × J → ℝ) (hb : ∀ i, |b i| ≤ 1) :
    (∑ a : H × J → Bool, (∏ i : H × J, (1 + roundingSign (a i) * b i) / 2) *
      (blockPolynomial c (fun i => roundingSign (a i)) - blockPolynomial c b) ^ 2) ≤
    ∑ i : H × J, ∑ a : H × J → Bool,
      (∏ j : H × J, (1 + roundingSign (a j) * b j) / 2) *
      ((blockPolynomial c (fun j => roundingSign (Function.update a i false j)) -
        blockPolynomial c (fun j => roundingSign (Function.update a i true j))) / 2) ^ 2 := by
  have h := rounding_variance_le b hb
    (fun a => blockPolynomial c (fun i => roundingSign (a i)))
  rw [expect_blockPolynomial] at h
  exact h

/-- Boolean-coordinate updates agree with real sign updates. -/
theorem roundingSign_update {I : Type*} [DecidableEq I] (a : I → Bool) (i : I) (v : Bool) :
    (fun j => roundingSign (Function.update a i v j)) =
      Function.update (fun j => roundingSign (a j)) i (roundingSign v) := by
  funext j
  by_cases hj : j = i <;> simp [hj]

/-- Reindex the finite assignment sum through any coordinate equivalence. -/
theorem sum_rounding_reindex {I K : Type*} [Fintype I] [Fintype K]
    [DecidableEq I] [DecidableEq K]
    (e : I ≃ K) (b : I → ℝ) (f : (I → Bool) → ℝ) :
    (∑ a : K → Bool, (∏ i : I, (1 + roundingSign (a (e i)) * b i) / 2) *
      f (fun i => a (e i))) =
    ∑ a : I → Bool, (∏ i : I, (1 + roundingSign (a i) * b i) / 2) * f a := by
  classical
  symm
  apply Fintype.sum_equiv (e.arrowCongr (Equiv.refl Bool))
  intro a
  simp [Equiv.arrowCongr_apply, Function.comp_def]

/-- The block-polynomial variance estimate with any flattened assignment type. -/
theorem blockPolynomial_rounding_variance_equiv {H J K : Type*}
    [Fintype H] [Fintype J] [Fintype K] [DecidableEq H] [DecidableEq J] [DecidableEq K]
    (e : H × J ≃ K) (c : (H → J) → ℝ)
    (b : H × J → ℝ) (hb : ∀ i, |b i| ≤ 1) :
    (∑ a : K → Bool, (∏ i : H × J, (1 + roundingSign (a (e i)) * b i) / 2) *
      (blockPolynomial c (fun i => roundingSign (a (e i))) - blockPolynomial c b) ^ 2) ≤
    ∑ i : H × J, ∑ a : K → Bool,
      (∏ j : H × J, (1 + roundingSign (a (e j)) * b j) / 2) *
      ((blockPolynomial c (Function.update (fun j => roundingSign (a (e j))) i 1) -
        blockPolynomial c (Function.update (fun j => roundingSign (a (e j))) i (-1))) / 2) ^ 2 := by
  rw [sum_rounding_reindex e b (fun a =>
    (blockPolynomial c (fun i => roundingSign (a i)) - blockPolynomial c b) ^ 2)]
  have hr (i : H × J) := sum_rounding_reindex e b (fun a =>
    ((blockPolynomial c (Function.update (fun j => roundingSign (a j)) i 1) -
      blockPolynomial c (Function.update (fun j => roundingSign (a j)) i (-1))) / 2) ^ 2)
  simp_rw [hr]
  have h := blockPolynomial_rounding_variance_le c b hb
  simp_rw [roundingSign_update] at h
  simpa only [roundingSign, Bool.false_eq_true, if_false, if_true] using h

end Submission.Obl.Forrelation__gaussian_rounding_noise
