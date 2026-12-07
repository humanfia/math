/-
Adapted from: here:o001
Checked workspace proofs by sessions x0011, x0018 and x0021.
-/

import Submission.Lib.ForrelationSupport.Restriction
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace Submission.Lib.ForrelationSupport

/-- The explicit mixed derivative is affine in each coordinate outside its index set. -/
theorem extensionDerivative_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (y : ι → ℝ) (S : Finset ι) (i : ι) (s : ℝ) :
    extensionDerivative f (Function.update y i s) S =
      if i ∈ S then extensionDerivative f y S else
        extensionDerivative f y S + (s - y i) * extensionDerivative f y (insert i S) := by
  classical
  by_cases hi : i ∈ S
  · rw [if_pos hi]
    unfold extensionDerivative
    apply Finset.sum_congr rfl
    intro a _
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    by_cases hji : j = i
    · subst j
      simp only [hi, ↓reduceIte]
    · simp only [Function.update_of_ne hji]
  · rw [if_neg hi]
    have hprod (a : ι → Bool) :
        (∏ j : ι, if j ∈ S then bitSign (a j) / 2 else
          (1 + bitSign (a j) * Function.update y i s j) / 2) =
        (∏ j : ι, if j ∈ S then bitSign (a j) / 2 else (1 + bitSign (a j) * y j) / 2) +
        (s - y i) *
          (∏ j : ι, if j ∈ insert i S then bitSign (a j) / 2 else
            (1 + bitSign (a j) * y j) / 2) := by
      let P : ℝ := ∏ j ∈ (Finset.univ : Finset ι).erase i,
        if j ∈ S then bitSign (a j) / 2 else (1 + bitSign (a j) * y j) / 2
      have hrest :
          (∏ j ∈ (Finset.univ : Finset ι).erase i,
            if j ∈ S then bitSign (a j) / 2 else
              (1 + bitSign (a j) * Function.update y i s j) / 2) = P := by
        apply Finset.prod_congr rfl
        intro j hj
        simp only [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      have hinsrest :
          (∏ j ∈ (Finset.univ : Finset ι).erase i,
            if j ∈ insert i S then bitSign (a j) / 2 else
              (1 + bitSign (a j) * y j) / 2) = P := by
        apply Finset.prod_congr rfl
        intro j hj
        simp only [Finset.mem_insert, (Finset.mem_erase.mp hj).1, false_or]
      have hnew :
          (∏ j : ι, if j ∈ S then bitSign (a j) / 2 else
            (1 + bitSign (a j) * Function.update y i s j) / 2) =
              ((1 + bitSign (a i) * s) / 2) * P := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hrest]
        simp only [hi, ↓reduceIte, Function.update_self]
      have hold :
          (∏ j : ι, if j ∈ S then bitSign (a j) / 2 else
            (1 + bitSign (a j) * y j) / 2) = ((1 + bitSign (a i) * y i) / 2) * P := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        simp only [hi, ↓reduceIte]
        rfl
      have hins :
          (∏ j : ι, if j ∈ insert i S then bitSign (a j) / 2 else
            (1 + bitSign (a j) * y j) / 2) = (bitSign (a i) / 2) * P := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hinsrest]
        simp only [Finset.mem_insert_self, ↓reduceIte]
      rw [hnew, hold, hins]
      ring
    unfold extensionDerivative
    simp_rw [hprod, add_mul, mul_assoc]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]

/-- The product formula is the actual coordinate derivative of the multilinear extension. -/
theorem hasDerivAt_extensionDerivative_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (y : ι → ℝ) (S : Finset ι) (i : ι) :
    HasDerivAt (fun s => extensionDerivative f (Function.update y i s) S)
      (if i ∈ S then 0 else extensionDerivative f y (insert i S)) (y i) := by
  classical
  by_cases hi : i ∈ S
  · simp_rw [extensionDerivative_update, if_pos hi]
    exact hasDerivAt_const _ _
  · simp_rw [extensionDerivative_update, if_neg hi]
    convert! (hasDerivAt_const (y i) (extensionDerivative f y S)).add
      (((hasDerivAt_id (y i)).sub_const (y i)).mul_const (extensionDerivative f y (insert i S))) using 1
    simp only [zero_add, one_mul]

/-- The mixed-derivative formulas depend continuously on the mean vector. -/
theorem continuous_extensionDerivative {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (S : Finset ι) :
    Continuous (fun y : ι → ℝ => extensionDerivative f y S) := by
  unfold extensionDerivative
  apply continuous_finsetSum
  intro a _
  apply Continuous.mul ?_ continuous_const
  apply continuous_finsetProd
  intro i _
  split_ifs
  · exact continuous_const
  · exact (continuous_const.add (continuous_const.mul (continuous_apply i))).div_const 2

end Submission.Lib.ForrelationSupport
