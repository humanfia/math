/-
Adapted from: here:o001
Checked workspace proofs by sessions x0011, x0018 and x0021.
-/

import Submission.Lib.ForrelationSupport.Fourier
import Mathlib.Logic.Equiv.Prod

namespace Submission.Lib.ForrelationSupport

/-- Push forward a finite product of possibly signed weights coordinate by coordinate. -/
theorem sum_product_pushforward {ι α β : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype β] [DecidableEq β]
    (w : ι → α → ℝ) (g : ι → α → β) (f : (ι → β) → ℝ) :
    (∑ a : ι → α, (∏ i, w i (a i)) * f (fun i => g i (a i))) =
      ∑ b : ι → β, (∏ i, ∑ v : α, if g i v = b i then w i v else 0) * f b := by
  classical
  have hprod (a : ι → α) (b : ι → β) :
      (∏ i, if g i (a i) = b i then w i (a i) else 0) =
        if (fun i => g i (a i)) = b then ∏ i, w i (a i) else 0 := by
    split_ifs with hab
    · apply Finset.prod_congr rfl
      intro i _
      rw [if_pos (congrFun hab i)]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [if_neg hi]
  symm
  calc
    _ = ∑ b : ι → β,
        (∑ a : ι → α, ∏ i, if g i (a i) = b i then w i (a i) else 0) * f b := by
      apply Finset.sum_congr rfl
      intro b _
      rw [Fintype.prod_sum]
    _ = ∑ a : ι → α, ∑ b : ι → β,
        (∏ i, if g i (a i) = b i then w i (a i) else 0) * f b := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      simp only [hprod, ite_mul, zero_mul]
      simp

end Submission.Lib.ForrelationSupport
