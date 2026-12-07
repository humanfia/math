import Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization.LocalEvolution
import Submission.Obl.SphereFlow__PIC__adapted_frame_model.Evaluation

open Finset
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization

open Submission.Obl.SphereFlow__PIC__adapted_frame_model

variable {n : ℕ}

/-- Differentiation of a tensor evaluated on four moving vectors. -/
theorem hasDerivAt_eval₄ (R : ℝ → Tensor n) (R' : Tensor n)
    (x y z w : ℝ → Vec n) (x' y' z' w' : Vec n) (t : ℝ)
    (hR : ∀ i j k l, HasDerivAt (fun s => R s i j k l) (R' i j k l) t)
    (hx : ∀ i, HasDerivAt (fun s => x s i) (x' i) t)
    (hy : ∀ i, HasDerivAt (fun s => y s i) (y' i) t)
    (hz : ∀ i, HasDerivAt (fun s => z s i) (z' i) t)
    (hw : ∀ i, HasDerivAt (fun s => w s i) (w' i) t) :
    HasDerivAt (fun s => eval₄ (R s) (x s) (y s) (z s) (w s))
      (eval₄ R' (x t) (y t) (z t) (w t) +
       eval₄ (R t) x' (y t) (z t) (w t) +
       eval₄ (R t) (x t) y' (z t) (w t) +
       eval₄ (R t) (x t) (y t) z' (w t) +
       eval₄ (R t) (x t) (y t) (z t) w') t := by
  have hd := HasDerivAt.fun_sum (u := univ) fun i _ =>
    HasDerivAt.fun_sum (u := univ) fun j _ =>
      HasDerivAt.fun_sum (u := univ) fun k _ =>
        HasDerivAt.fun_sum (u := univ) fun l _ =>
          ((((hR i j k l).mul (hx i)).mul (hy j)).mul (hz k)).mul (hw l)
  simpa only [eval₄, Pi.mul_apply, add_mul, sum_add_distrib] using hd

/-- Moving a matrix action from a tensor slot to the vector in that slot. -/
theorem eval₄_slot1 (R : Tensor n) (B : Fin n → Fin n → ℝ) (x y z w : Vec n) :
    eval₄ (fun i j k l => ∑ q, B q i * R q j k l) x y z w =
      eval₄ R (fun q => ∑ i, B q i * x i) y z w := by
  simp only [eval₄, sum_mul, mul_sum]
  conv_lhs => rw [sum₄_out]
  conv_rhs => rw [sum₄_out]
  rw [sum_comm]
  apply sum_congr rfl; intro a _
  apply sum_congr rfl; intro b _
  apply sum_congr rfl; intro c _
  apply sum_congr rfl; intro d _
  apply sum_congr rfl; intro e _
  ring

theorem eval₄_slot2 (R : Tensor n) (B : Fin n → Fin n → ℝ) (x y z w : Vec n) :
    eval₄ (fun i j k l => ∑ q, B q j * R i q k l) x y z w =
      eval₄ R x (fun q => ∑ j, B q j * y j) z w := by
  simp only [eval₄, sum_mul, mul_sum]
  conv_lhs => rw [sum₄_out]
  conv_rhs => rw [sum₄_out]
  conv_lhs => rw [sum_comm]
  conv_lhs => arg 2; ext i; rw [sum_comm]
  conv_lhs => rw [sum_comm]
  apply sum_congr rfl; intro a _
  apply sum_congr rfl; intro b _
  apply sum_congr rfl; intro c _
  apply sum_congr rfl; intro d _
  apply sum_congr rfl; intro e _
  ring

theorem eval₄_slot3 (R : Tensor n) (B : Fin n → Fin n → ℝ) (x y z w : Vec n) :
    eval₄ (fun i j k l => ∑ q, B q k * R i j q l) x y z w =
      eval₄ R x y (fun q => ∑ k, B q k * z k) w := by
  simp only [eval₄, sum_mul, mul_sum]
  conv_lhs => rw [sum₄_out]
  conv_rhs => rw [sum₄_out]
  conv_lhs => rw [sum_comm]
  conv_lhs => arg 2; ext i; rw [sum_comm]
  conv_lhs => arg 2; ext i; arg 2; ext j; rw [sum_comm]
  conv_lhs => arg 2; ext i; rw [sum_comm]
  conv_lhs => rw [sum_comm]
  apply sum_congr rfl; intro a _
  apply sum_congr rfl; intro b _
  apply sum_congr rfl; intro c _
  apply sum_congr rfl; intro d _
  apply sum_congr rfl; intro e _
  ring

theorem eval₄_slot4 (R : Tensor n) (B : Fin n → Fin n → ℝ) (x y z w : Vec n) :
    eval₄ (fun i j k l => ∑ q, B q l * R i j k q) x y z w =
      eval₄ R x y z (fun q => ∑ l, B q l * w l) := by
  simp only [eval₄, sum_mul, mul_sum]
  conv_lhs => rw [sum₄_out]
  conv_rhs => rw [sum₄_out]
  conv_lhs => rw [sum_comm]
  conv_lhs => arg 2; ext i; rw [sum_comm]
  conv_lhs => arg 2; ext i; arg 2; ext j; rw [sum_comm]
  conv_lhs => arg 2; ext i; arg 2; ext j; arg 2; ext k; rw [sum_comm]
  conv_lhs => arg 2; ext i; arg 2; ext j; rw [sum_comm]
  conv_lhs => arg 2; ext i; rw [sum_comm]
  conv_lhs => rw [sum_comm]
  apply sum_congr rfl; intro a _
  apply sum_congr rfl; intro b _
  apply sum_congr rfl; intro c _
  apply sum_congr rfl; intro d _
  apply sum_congr rfl; intro e _
  ring

/-- The usual covariant derivative is exactly differentiation in a parallel frame. -/
theorem hasDerivAt_eval₄_parallel
    (R : ℝ → Tensor n) (R' : Tensor n) (B : Fin n → Fin n → ℝ)
    (x y z w : ℝ → Vec n) (t : ℝ)
    (hR : ∀ i j k l, HasDerivAt (fun s => R s i j k l) (R' i j k l) t)
    (hx : ∀ i, HasDerivAt (fun s => x s i) (-∑ q, B i q * x t q) t)
    (hy : ∀ i, HasDerivAt (fun s => y s i) (-∑ q, B i q * y t q) t)
    (hz : ∀ i, HasDerivAt (fun s => z s i) (-∑ q, B i q * z t q) t)
    (hw : ∀ i, HasDerivAt (fun s => w s i) (-∑ q, B i q * w t q) t) :
    HasDerivAt (fun s => eval₄ (R s) (x s) (y s) (z s) (w s))
      (eval₄ (fun i j k l => R' i j k l - ∑ q,
        (B q i * R t q j k l + B q j * R t i q k l +
         B q k * R t i j q l + B q l * R t i j k q)) (x t) (y t) (z t) (w t)) t := by
  have he := hasDerivAt_eval₄ R R' x y z w _ _ _ _ t hR hx hy hz hw
  convert he using 1
  simp only [sum_add_distrib, eval₄_sub, eval₄_add, eval₄_slot1, eval₄_slot2,
    eval₄_slot3, eval₄_slot4]
  simp only [eval₄, mul_neg, neg_mul, sum_neg_distrib]
  ring

end Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
