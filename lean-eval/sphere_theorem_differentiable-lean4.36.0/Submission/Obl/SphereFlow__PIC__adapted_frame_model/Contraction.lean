import Mathlib

namespace Submission.Obl.SphereFlow__PIC__adapted_frame_model

open scoped BigOperators

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Tensor (n : ℕ) := Fin n → Fin n → Fin n → Fin n → ℝ

def eval₂ {n : ℕ} (B : Fin n → Fin n → ℝ) (x y : Vec n) : ℝ :=
  ∑ a, ∑ b, B a b * x a * y b

/-- A complete orthonormal family preserves contractions of linear forms. -/
theorem contract₁ {n : ℕ} (u : Fin n → Vec n)
    (hu : ∀ a b, ∑ p, u p a * u p b = if a = b then 1 else 0)
    (f g : Vec n) :
    (∑ p, (∑ a, f a * u p a) * (∑ b, g b * u p b)) = ∑ a, f a * g a := by
  classical
  calc
    _ = ∑ p, ∑ a, ∑ b, f a * g b * (u p a * u p b) := by
      simp only [Finset.sum_mul]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro p _
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      ring
    _ = ∑ a, ∑ b, f a * g b * (∑ p, u p a * u p b) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by simp [hu]

theorem eval₂_right {n : ℕ} (B : Fin n → Fin n → ℝ) (x y : Vec n) :
    eval₂ B x y = ∑ b, (∑ a, B a b * x a) * y b := by
  simp only [eval₂, Finset.sum_mul]
  exact Finset.sum_comm

/-- Two complete orthonormal contractions preserve the pairing of bilinear forms. -/
theorem contract₂ {n : ℕ} (u : Fin n → Vec n)
    (hu : ∀ a b, ∑ p, u p a * u p b = if a = b then 1 else 0)
    (B C : Fin n → Fin n → ℝ) :
    (∑ p, ∑ q, eval₂ B (u p) (u q) * eval₂ C (u p) (u q)) =
      ∑ a, ∑ b, B a b * C a b := by
  simp_rw [eval₂_right, contract₁ u hu]
  rw [Finset.sum_comm]
  simp_rw [contract₁ u hu]
  exact Finset.sum_comm

end Submission.Obl.SphereFlow__PIC__adapted_frame_model
