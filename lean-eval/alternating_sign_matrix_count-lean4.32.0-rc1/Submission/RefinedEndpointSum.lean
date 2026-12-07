import Submission.RefinedFactorization
import Submission.PolynomialRepresentation

open scoped BigOperators

namespace Submission.Helpers

noncomputable def refinedEndpointAntiderivativeValue
    (n : ℕ) (x : ℤ) : ℚ :=
  ∑ k : Fin (n + 1),
    (topRefinedCount n k : ℚ) *
      Ring.multichoose (((x : ℚ) - n) - 1) (k.1 + 1)

lemma refinedEndpointAntiderivativeValue_step
    (n : ℕ) (x : ℤ) :
    refinedEndpointAntiderivativeValue n (x + 1) -
        refinedEndpointAntiderivativeValue n x =
      (refinedEndpointValue n x : ℚ) := by
  rw [refinedEndpointExpansion n x]
  unfold refinedEndpointAntiderivativeValue
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have harg :
      ((((x + 1 : ℤ) : ℚ) - n) - 1) =
        ((((x : ℚ) - n) - 1) + 1) := by
    push_cast
    ring
  rw [harg, Ring.multichoose_succ_succ]
  ring_nf

lemma refinedEndpointAntiderivativeValue_upper
    (n : ℕ) :
    refinedEndpointAntiderivativeValue n ((n : ℤ) + 1) = 0 := by
  unfold refinedEndpointAntiderivativeValue
  apply Finset.sum_eq_zero
  intro k _
  have harg :
      ((((((n : ℤ) + 1 : ℤ) : ℚ) - n) - 1)) = 0 := by
    push_cast
    ring
  rw [harg, Ring.multichoose_zero_succ, mul_zero]

lemma refinedEndpointAntiderivativeValue_lower
    (n : ℕ) :
    refinedEndpointAntiderivativeValue n (-((n : ℕ) : ℤ)) =
      ∑ k : Fin (n + 1),
        (topRefinedCount n k : ℚ) *
          ((-1 : ℚ) ^ (k.1 + 1) *
            Nat.choose (2 * n + 1) (k.1 + 1)) := by
  unfold refinedEndpointAntiderivativeValue
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  norm_num only [Int.cast_neg, Int.cast_natCast]
  have harg :
      (-(n : ℚ) - n - 1) =
        -(((2 * n + 1 : ℕ) : ℚ)) := by
    push_cast
    ring
  rw [harg, multichoose_neg_natCast_eq_choose]

lemma refinedEndpoint_extendedSum (n : ℕ) :
    (extendedSum (-((n : ℕ) : ℤ)) (n : ℤ)
        (refinedEndpointValue n) : ℚ) =
      ∑ k : Fin (n + 1),
        (topRefinedCount n k : ℚ) *
          ((-1 : ℚ) ^ k.1 *
            Nat.choose (2 * n + 1) (k.1 + 1)) := by
  rw [extendedSum_eq_of_forward_difference
    (refinedEndpointAntiderivativeValue n)
    (refinedEndpointValue n)
    (refinedEndpointAntiderivativeValue_step n)
    (-((n : ℕ) : ℤ)) (n : ℤ),
    refinedEndpointAntiderivativeValue_upper,
    refinedEndpointAntiderivativeValue_lower,
    zero_sub, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [pow_succ]
  ring

end Submission.Helpers
