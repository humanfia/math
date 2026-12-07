import Submission.Obl.SphereFlow__PIC__null_second_variation.Variation

/-!
# Coordinates

The form `Hform` evaluated at the standard coordinate frame is the double sum of the frozen
statement.
-/

namespace Submission.Obl.SphereFlow__PIC__null_second_variation

open Finset

variable {n : ℕ}

/-- The standard basis vector at `p`. -/
def std (p : Fin n) : Fin n → ℝ := fun i => if i = p then 1 else 0

lemma Rm_std4 (R : Fin n → Fin n → Fin n → Fin n → ℝ) (p q r t : Fin n) :
    Rm R (std p) (std q) (std r) (std t) = R p q r t := by
  simp [Rm, std]

lemma Rm_std_x_std_y (R : Fin n → Fin n → Fin n → Fin n → ℝ) (p r : Fin n) (x y : Fin n → ℝ) :
    Rm R (std p) x (std r) y = ∑ j, ∑ l, R p j r l * x j * y l := by
  simp [Rm, std]

lemma Rm_std_std_x_y (R : Fin n → Fin n → Fin n → Fin n → ℝ) (p q : Fin n) (x y : Fin n → ℝ) :
    Rm R (std p) (std q) x y = ∑ k, ∑ l, R p q k l * x k * y l := by
  simp [Rm, std]

/-- The summand of the frozen statement, for a coordinate four-frame `r`. -/
def HS (R : Fin n → Fin n → Fin n → Fin n → ℝ) (r : Fin 4 → Fin n) (w : Fin 4 → Fin n → ℝ)
    (p q : Fin n) : ℝ :=
  (R (r 2) p (r 2) q + R (r 3) p (r 3) q) * (w 0 p * w 0 q + w 1 p * w 1 q) +
    (R (r 0) p (r 0) q + R (r 1) p (r 1) q) * (w 2 p * w 2 q + w 3 p * w 3 q) -
    2 * (R (r 2) p (r 0) q + R (r 3) p (r 1) q) * (w 0 p * w 2 q + w 1 p * w 3 q) -
    2 * (R (r 3) p (r 0) q - R (r 2) p (r 1) q) * (w 0 p * w 3 q - w 1 p * w 2 q) -
    2 * R (r 2) (r 3) p q * w 0 p * w 1 q - 2 * R (r 0) (r 1) p q * w 2 p * w 3 q

lemma Hform_std (R : Fin n → Fin n → Fin n → Fin n → ℝ) (r : Fin 4 → Fin n)
    (w : Fin 4 → Fin n → ℝ) :
    Hform R (fun a => std (r a)) w = ∑ p, ∑ q, HS R r w p q := by
  simp only [Hform, Rm_std_x_std_y, Rm_std_std_x_y, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  simp only [HS]
  ring

end Submission.Obl.SphereFlow__PIC__null_second_variation
