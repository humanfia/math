import Submission.Obl.SphereFlow__PIC__adapted_frame_model.Tensor

namespace Submission.Obl.SphereFlow__PIC__adapted_frame_model

open scoped BigOperators

/-- Move a summation outside four coordinate summations. -/
theorem sum₄_out {α β γ δ κ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] [Fintype κ] (F : α → β → γ → δ → κ → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ t, F a b c d t) =
      ∑ t, ∑ a, ∑ b, ∑ c, ∑ d, F a b c d t := by
  conv_lhs => arg 2; ext a; arg 2; ext b; arg 2; ext c; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext a; arg 2; ext b; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

theorem eval₄_sum {n : ℕ} {α : Type*} [Fintype α] (R : α → Tensor n)
    (x y z w : Vec n) :
    eval₄ (fun i j k l => ∑ a, R a i j k l) x y z w =
      ∑ a, eval₄ (R a) x y z w := by
  simp only [eval₄, Finset.sum_mul]
  exact sum₄_out _

theorem eval₄_add {n : ℕ} (R S : Tensor n) (x y z w : Vec n) :
    eval₄ (fun i j k l => R i j k l + S i j k l) x y z w =
      eval₄ R x y z w + eval₄ S x y z w := by
  simp [eval₄, add_mul, Finset.sum_add_distrib]

theorem eval₄_sub {n : ℕ} (R S : Tensor n) (x y z w : Vec n) :
    eval₄ (fun i j k l => R i j k l - S i j k l) x y z w =
      eval₄ R x y z w - eval₄ S x y z w := by
  simp [eval₄, sub_mul, Finset.sum_sub_distrib]

theorem eval₄_mul {n : ℕ} (R : Tensor n) (t : ℝ) (x y z w : Vec n) :
    eval₄ (fun i j k l => t * R i j k l) x y z w = t * eval₄ R x y z w := by
  simp [eval₄, mul_assoc, Finset.mul_sum]

/-- Regard a four-tensor as a bilinear form in its last pair. -/
theorem eval₄_front {n : ℕ} (R : Tensor n) (x y z w : Vec n) :
    eval₄ R x y z w =
      eval₂ (fun a b => eval₂ (fun i j => R i j a b) x y) z w := by
  simp only [eval₄, eval₂, Finset.sum_mul]
  exact sum_pair_comm _

theorem eval₄_product {n : ℕ} (B C : Fin n → Fin n → ℝ) (x y z w : Vec n) :
    eval₄ (fun i j k l => B i j * C k l) x y z w = eval₂ B x y * eval₂ C z w := by
  simp only [eval₄, eval₂, Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro l _
  ring

/-- Interchange the middle slots and the corresponding coordinate indices. -/
theorem eval₄_swap₂₃ {n : ℕ} (R : Tensor n) (x y z w : Vec n) :
    eval₄ (fun i j k l => R i k j l) x y z w = eval₄ R x z y w := by
  unfold eval₄
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro l _
  ring

/-- Interchange the last slots and the corresponding coordinate indices. -/
theorem eval₄_swap₃₄ {n : ℕ} (R : Tensor n) (x y z w : Vec n) :
    eval₄ (fun i j k l => R i j l k) x y z w = eval₄ R x y w z := by
  unfold eval₄
  conv_lhs => arg 2; ext i; arg 2; ext j; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro l _
  ring

/-- Equivariance of one of the two-index contractions appearing in Hamilton's tensor. -/
theorem contract_tensor {n : ℕ} (u : Fin n → Vec n)
    (hu : ∀ a b, ∑ p, u p a * u p b = if a = b then 1 else 0)
    (R S : Tensor n) (x y z w : Vec n) :
    (∑ p, ∑ q, eval₄ R x y (u p) (u q) * eval₄ S z w (u p) (u q)) =
      eval₄ (fun i j k l => ∑ p, ∑ q, R i j p q * S k l p q) x y z w := by
  simp_rw [eval₄_sum, eval₄_product]
  simp_rw [eval₄_front]
  exact contract₂ u hu _ _

end Submission.Obl.SphereFlow__PIC__adapted_frame_model
