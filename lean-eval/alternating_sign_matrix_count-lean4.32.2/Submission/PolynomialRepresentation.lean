import Submission.GeneralizedTriangle
import Submission.PolynomialSummation

namespace Submission.Helpers

open Polynomial

lemma extendedSum_eq_of_forward_difference
    (F : ℤ → ℚ) (f : ℤ → ℤ)
    (hstep : ∀ x : ℤ, F (x + 1) - F x = (f x : ℚ))
    (a b : ℤ) :
    (extendedSum a b f : ℚ) = F (b + 1) - F a := by
  let P : ℤ → Prop := fun z =>
    (extendedSum a z f : ℚ) = F (z + 1) - F a
  change P b
  refine Int.inductionOn' b a ?_ ?_ ?_
  · dsimp only [P]
    rw [extendedSum_self, hstep]
  · intro k hak ih
    dsimp only [P] at ih ⊢
    rw [extendedSum_upper_step]
    push_cast
    have hdiff := hstep (k + 1)
    linear_combination ih - hdiff
  · intro k hka ih
    dsimp only [P] at ih ⊢
    have hsum := extendedSum_upper_step a (k - 1) f
    rw [show k - 1 + 1 = k by ring] at hsum
    have hdiff := hstep k
    have hsumQ :
        (extendedSum a k f : ℚ) =
          (extendedSum a (k - 1) f : ℚ) + (f k : ℚ) := by
      exact_mod_cast hsum
    rw [show k - 1 + 1 = k by ring]
    linear_combination ih - hsumQ + hdiff

lemma extendedSum_eq_discreteAntiderivative_sub
    (p : ℚ[X]) (f : ℤ → ℤ)
    (hrepresent : ∀ x : ℤ, p.eval (x : ℚ) = (f x : ℚ))
    (a b : ℤ) :
    (extendedSum a b f : ℚ) =
      (discreteAntiderivative p).eval ((b + 1 : ℤ) : ℚ) -
        (discreteAntiderivative p).eval (a : ℚ) := by
  exact extendedSum_eq_of_forward_difference
    (fun x => (discreteAntiderivative p).eval (x : ℚ)) f
    (fun x => by
      rw [show ((x + 1 : ℤ) : ℚ) = (x : ℚ) + 1 by push_cast; rfl,
        discreteAntiderivative_eval_add_one_sub, hrepresent])
    a b

end Submission.Helpers
