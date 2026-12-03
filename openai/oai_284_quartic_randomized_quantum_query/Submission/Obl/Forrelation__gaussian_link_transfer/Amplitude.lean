/-
Original workspace proof by session x0041 on o012. The multilinear calculus
is adapted from x0077/bd0bc97 and 160bc13; the frozen comparison definitions
are from x0052. Shared accepted Gaussian results are imported directly.
-/

import Submission.Obl.Forrelation__gaussian_link_transfer.Definitions

namespace Submission.Obl.Forrelation__gaussian_link_transfer

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The chain rule for the explicit mixed multilinear derivatives. -/
theorem hasDerivAt_comparisonDerivative {k t : ℕ}
    (f : (Fin ((k + 2) * (4 ^ t)) → Bool) → ℝ)
    (S : Finset (Fin ((k + 2) * (4 ^ t))))
    (y : ℝ → Fin ((k + 2) * (4 ^ t)) → ℝ)
    (dy : Fin ((k + 2) * (4 ^ t)) → ℝ) (x : ℝ)
    (hy : ∀ i, HasDerivAt (fun z => y z i) (dy i) x) :
    HasDerivAt (fun z => comparisonDerivative k t f (y z) S)
      (∑ i ∈ Finset.univ \ S, dy i *
        comparisonDerivative k t f (y x) (insert i S)) x := by
  classical
  have hd := (HasDerivAt.fun_sum (u := Finset.univ) (fun a _ =>
    ((HasDerivAt.fun_finsetProd (u := Finset.univ \ S) (fun i _ =>
      ((hy i).const_mul (if a i then (-1 : ℝ) else 1)).const_add 1)).const_mul
        (f a * ∏ i ∈ S, if a i then (-1 : ℝ) else 1)))).div_const
          ((2 : ℝ) ^ ((k + 2) * (4 ^ t)))
  convert! hd using 1
  simp only [comparisonDerivative, ← mul_div_assoc, ← Finset.sum_div]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro i hi
  have hiS : i ∉ S := (Finset.mem_sdiff.mp hi).2
  rw [Finset.prod_insert hiS, Finset.sdiff_insert]
  simp only [smul_eq_mul]
  ring

theorem continuous_comparisonDerivative {k t : ℕ}
    (f : (Fin ((k + 2) * (4 ^ t)) → Bool) → ℝ)
    (S : Finset (Fin ((k + 2) * (4 ^ t)))) :
    Continuous (fun y => comparisonDerivative k t f y S) := by
  unfold comparisonDerivative
  fun_prop

/-- A finite product of signs has absolute value one. -/
theorem abs_comparison_sign_prod {J : Type*} [DecidableEq J]
    (a : J → Bool) (S : Finset J) :
    |∏ i ∈ S, if a i then (-1 : ℝ) else 1| = 1 := by
  rw [Finset.abs_prod]
  have h (i : J) : |if a i then (-1 : ℝ) else 1| = 1 := by
    cases a i <;> norm_num
  simp only [h, Finset.prod_const_one]

/-- A rough uniform bound, used only to justify differentiation under the Gaussian integral. -/
theorem abs_comparisonDerivative_le {k t : ℕ}
    (f : (Fin ((k + 2) * (4 ^ t)) → Bool) → ℝ)
    (S : Finset (Fin ((k + 2) * (4 ^ t))))
    (y : Fin ((k + 2) * (4 ^ t)) → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hy : ∀ i, |y i| ≤ C) :
    |comparisonDerivative k t f y S| ≤
      (∑ a, |f a|) * (1 + C) ^ ((k + 2) * (4 ^ t)) := by
  classical
  have hpow : 0 ≤ (1 + C) ^ ((k + 2) * (4 ^ t)) := by positivity
  have hterm (a : Fin ((k + 2) * (4 ^ t)) → Bool) :
      |f a * (∏ i ∈ S, if a i then (-1 : ℝ) else 1) *
        (∏ i ∈ Finset.univ \ S, (1 + (if a i then (-1 : ℝ) else 1) * y i))| ≤
        |f a| * (1 + C) ^ ((k + 2) * (4 ^ t)) := by
    rw [abs_mul, abs_mul, abs_comparison_sign_prod, mul_one, Finset.abs_prod]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    calc
      _ ≤ ∏ _i ∈ Finset.univ \ S, (1 + C) := by
        apply Finset.prod_le_prod₀ (fun i _ => abs_nonneg _)
        intro i _
        calc
          |1 + (if a i then (-1 : ℝ) else 1) * y i| ≤
              |(1 : ℝ)| + |(if a i then (-1 : ℝ) else 1) * y i| := abs_add_le _ _
          _ ≤ 1 + C := by cases a i <;> simpa using hy i
      _ = (1 + C) ^ (Finset.univ \ S).card := by simp
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by
        simpa using Finset.card_le_card (Finset.sdiff_subset (s := Finset.univ) (t := S)))
  unfold comparisonDerivative
  rw [abs_div, abs_of_pos (by positivity : 0 < (2 : ℝ) ^ ((k + 2) * (4 ^ t)))]
  apply (div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num))).trans
  calc
    _ ≤ ∑ a, |f a * (∏ i ∈ S, if a i then (-1 : ℝ) else 1) *
        (∏ i ∈ Finset.univ \ S, (1 + (if a i then (-1 : ℝ) else 1) * y i))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, |f a| * (1 + C) ^ ((k + 2) * (4 ^ t)) :=
      Finset.sum_le_sum (fun a _ => hterm a)
    _ = _ := (Finset.sum_mul ..).symm

/-- The velocity of the means when only the first block is scaled. -/
theorem abs_comparisonBias_le (k t : ℕ) (s : ℝ)
    (G : Fin (k + 1) × Fin (4 ^ t) → ℝ)
    (i : Fin ((k + 2) * (4 ^ t))) :
    |comparisonBias k t s G i| ≤ |s| + 1 := by
  change |(if (finProdFinEquiv.symm i).1.val = 0 then s else 1) *
    comparisonBaseBias k t G (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2| ≤ _
  rw [abs_mul]
  apply (mul_le_mul_of_nonneg_left
    (abs_comparisonBaseBias_le_one k t G _ _) (abs_nonneg _)).trans
  split_ifs <;> simp only [mul_one, abs_one] <;> linarith [abs_nonneg s]

theorem measurable_comparisonBias (k t : ℕ) (s : ℝ) :
    Measurable (comparisonBias k t s) := by
  apply measurable_pi_lambda
  intro i
  change Measurable (fun G =>
    (if (finProdFinEquiv.symm i).1.val = 0 then s else 1) *
      comparisonBaseBias k t G (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
  exact (measurable_comparisonBaseBias k t _ _).const_mul _


end
end Submission.Obl.Forrelation__gaussian_link_transfer
