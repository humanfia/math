import Submission.Obl.SphereFlow__PIC__adapted_frame_model.Evaluation

namespace Submission.Obl.SphereFlow__PIC__adapted_frame_model

open scoped BigOperators

def Q {n : ℕ} (R : Tensor n) : Tensor n := fun i j k l =>
  ∑ p, ∑ q, (R i j p q * R k l p q +
    2 * R i p k q * R j p l q - 2 * R i p l q * R j p k q)

theorem contract_cross {n : ℕ} (u : Fin n → Vec n)
    (hu : ∀ a b, ∑ p, u p a * u p b = if a = b then 1 else 0)
    (R S : Tensor n) (x y z w : Vec n) :
    (∑ p, ∑ q, eval₄ R x (u p) z (u q) * eval₄ S y (u p) w (u q)) =
      eval₄ (fun i j k l => ∑ p, ∑ q, R i p k q * S j p l q) x y z w := by
  calc
    _ = eval₄ (fun i j k l => ∑ p, ∑ q, R i p j q * S k p l q) x z y w := by
      simpa only [eval₄_swap₂₃ R, eval₄_swap₂₃ S] using
        contract_tensor u hu (fun i j k l => R i k j l)
          (fun i j k l => S i k j l) x z y w
    _ = _ := (eval₄_swap₂₃ _ x y z w).symm

/-- The Hamilton quadratic tensor commutes with orthogonal changes of coordinates. -/
theorem Q_pull {n : ℕ} (R : Tensor n) (u : Fin n → Vec n)
    (hu : ∀ a b, ∑ p, u p a * u p b = if a = b then 1 else 0) :
    Q (pull R u) = pull (Q R) u := by
  funext i j k l
  change (∑ p, ∑ q, (eval₄ R (u i) (u j) (u p) (u q) *
      eval₄ R (u k) (u l) (u p) (u q) +
      2 * eval₄ R (u i) (u p) (u k) (u q) * eval₄ R (u j) (u p) (u l) (u q) -
      2 * eval₄ R (u i) (u p) (u l) (u q) * eval₄ R (u j) (u p) (u k) (u q))) =
    eval₄ (Q R) (u i) (u j) (u k) (u l)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_assoc,
    ← Finset.mul_sum]
  rw [contract_tensor u hu, contract_cross u hu, contract_cross u hu]
  have hlast : eval₄ (fun a b c d => ∑ p, ∑ q, R a p c q * R b p d q)
      (u i) (u j) (u l) (u k) =
      eval₄ (fun a b c d => ∑ p, ∑ q, R a p d q * R b p c q)
      (u i) (u j) (u k) (u l) := (eval₄_swap₃₄ _ _ _ _ _).symm
  rw [hlast]
  unfold Q
  simp only [eval₄_sum, eval₄_sub, eval₄_add, mul_assoc, eval₄_mul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

end Submission.Obl.SphereFlow__PIC__adapted_frame_model
