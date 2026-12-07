import Submission.ChenTheorem.Defs

set_option autoImplicit false

open Finset
open scoped Classical

namespace Chen

/-!
# Bridge to the frozen dyadic weighted sum

The analytic argument is most naturally stated using `Chen.IsP2`.  This
file records, without any asymptotics, that its weighted interval sum is
termwise bounded by the benchmark's `cardFactors` formulation.
-/

theorem cardFactors_le_two_of_isP2 {m : ℕ} (hm : IsP2 m) :
    ArithmeticFunction.cardFactors m ≤ 2 := by
  rcases hm with hp | ⟨p, q, hp, hq, rfl⟩
  · rw [ArithmeticFunction.cardFactors_apply_prime hp]
    omega
  · rw [ArithmeticFunction.cardFactors_mul hp.ne_zero hq.ne_zero,
      ArithmeticFunction.cardFactors_apply_prime hp,
      ArithmeticFunction.cardFactors_apply_prime hq]

noncomputable def isP2WeightedIntervalSum (x : ℕ) : ℝ :=
  ∑ n ∈ Icc ((x + 1) / 2) (x - 2),
    if IsP2 (n + 2) then ArithmeticFunction.vonMangoldt n else 0

theorem isP2WeightedIntervalSum_le_cardFactorsSum (x : ℕ) :
    isP2WeightedIntervalSum x ≤
      ∑ n ∈ Icc ((x + 1) / 2) (x - 2),
        if ArithmeticFunction.cardFactors (n + 2) ≤ 2 then
          ArithmeticFunction.vonMangoldt n
        else 0 := by
  unfold isP2WeightedIntervalSum
  apply sum_le_sum
  intro n _
  by_cases hn : IsP2 (n + 2)
  · rw [ite_eq_left hn, ite_eq_left (cardFactors_le_two_of_isP2 hn)]
  · rw [ite_eq_right hn]
    split_ifs
    · exact ArithmeticFunction.vonMangoldt_nonneg
    · exact le_rfl

end Chen
