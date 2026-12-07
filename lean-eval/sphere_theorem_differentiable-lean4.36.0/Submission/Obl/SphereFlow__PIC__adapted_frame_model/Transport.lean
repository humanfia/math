import Submission.Obl.SphereFlow__PIC__adapted_frame_model.Evaluation

namespace Submission.Obl.SphereFlow__PIC__adapted_frame_model

open scoped BigOperators

def push {n : ℕ} (u : Fin n → Vec n) (x : Vec n) : Vec n :=
  fun a => ∑ i, x i * u i a

theorem eval₄_expand1 {n : ℕ} (R : Tensor n) (f : Fin n → Vec n) (c : Vec n)
    (y z w : Vec n) :
    eval₄ R (fun a => ∑ t, c t * f t a) y z w = ∑ t, c t * eval₄ R (f t) y z w := by
  simp only [eval₄, Finset.mul_sum, Finset.sum_mul]
  rw [sum₄_out]
  apply Finset.sum_congr rfl; intro t _
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro l _
  ring

theorem eval₄_expand2 {n : ℕ} (R : Tensor n) (f : Fin n → Vec n) (c : Vec n)
    (x z w : Vec n) :
    eval₄ R x (fun a => ∑ t, c t * f t a) z w = ∑ t, c t * eval₄ R x (f t) z w := by
  simp only [eval₄, Finset.mul_sum, Finset.sum_mul]
  rw [sum₄_out]
  apply Finset.sum_congr rfl; intro t _
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro l _
  ring

theorem eval₄_expand3 {n : ℕ} (R : Tensor n) (f : Fin n → Vec n) (c : Vec n)
    (x y w : Vec n) :
    eval₄ R x y (fun a => ∑ t, c t * f t a) w = ∑ t, c t * eval₄ R x y (f t) w := by
  simp only [eval₄, Finset.mul_sum, Finset.sum_mul]
  rw [sum₄_out]
  apply Finset.sum_congr rfl; intro t _
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro l _
  ring

theorem eval₄_expand4 {n : ℕ} (R : Tensor n) (f : Fin n → Vec n) (c : Vec n)
    (x y z : Vec n) :
    eval₄ R x y z (fun a => ∑ t, c t * f t a) = ∑ t, c t * eval₄ R x y z (f t) := by
  simp only [eval₄, Finset.mul_sum]
  rw [sum₄_out]
  apply Finset.sum_congr rfl; intro t _
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro l _
  ring

/-- Evaluating the transformed tensor equals evaluating on transformed vectors. -/
theorem eval₄_pull {n : ℕ} (R : Tensor n) (u : Fin n → Vec n) (x y z w : Vec n) :
    eval₄ (pull R u) x y z w = eval₄ R (push u x) (push u y) (push u z) (push u w) := by
  symm
  unfold push
  simp_rw [eval₄_expand1, eval₄_expand2, eval₄_expand3, eval₄_expand4]
  simp only [Finset.mul_sum]
  change (∑ i, ∑ j, ∑ k, ∑ l, x i * (y j * (z k * (w l *
    eval₄ R (u i) (u j) (u k) (u l))))) =
    ∑ i, ∑ j, ∑ k, ∑ l, eval₄ R (u i) (u j) (u k) (u l) * x i * y j * z k * w l
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro l _
  ring

theorem push_ortho {n : ℕ} (u : Fin n → Vec n)
    (hu : ∀ i j, ∑ a, u i a * u j a = if i = j then 1 else 0)
    (e : Fin 4 → Vec n) (he : Ortho e) : Ortho (fun c => push u (e c)) := by
  intro c d
  exact (contract₁ (fun a i => u i a) hu (e c) (e d)).trans (he c d)

theorem iso_pull {n : ℕ} (R : Tensor n) (u : Fin n → Vec n) (e : Fin 4 → Vec n) :
    iso (pull R u) e = iso R (fun c => push u (e c)) := by
  simp only [iso, eval₄_pull]

theorem pull_pic {n : ℕ} {R : Tensor n} (hR : PIC R) (u : Fin n → Vec n)
    (hu : ∀ i j, ∑ a, u i a * u j a = if i = j then 1 else 0) : PIC (pull R u) := by
  intro e he
  rw [iso_pull]
  exact hR _ (push_ortho u hu e he)

end Submission.Obl.SphereFlow__PIC__adapted_frame_model
