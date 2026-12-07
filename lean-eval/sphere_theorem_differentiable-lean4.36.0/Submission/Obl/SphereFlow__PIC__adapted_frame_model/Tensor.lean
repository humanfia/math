import Submission.Obl.SphereFlow__PIC__adapted_frame_model.Contraction

namespace Submission.Obl.SphereFlow__PIC__adapted_frame_model

open scoped BigOperators

def eval₄ {n : ℕ} (R : Tensor n) (x y z w : Vec n) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, R i j k l * x i * y j * z k * w l

def pull {n : ℕ} (R : Tensor n) (u : Fin n → Vec n) : Tensor n :=
  fun i j k l => eval₄ R (u i) (u j) (u k) (u l)

def Alg {n : ℕ} (R : Tensor n) : Prop :=
  (∀ i j k l, R i j k l = -R j i k l) ∧
  (∀ i j k l, R i j k l = R k l i j) ∧
  ∀ i j k l, R i j k l + R j k i l + R k i j l = 0

def iso {n : ℕ} (R : Tensor n) (e : Fin 4 → Vec n) : ℝ :=
  eval₄ R (e 0) (e 2) (e 0) (e 2) + eval₄ R (e 0) (e 3) (e 0) (e 3) +
  eval₄ R (e 1) (e 2) (e 1) (e 2) + eval₄ R (e 1) (e 3) (e 1) (e 3) -
  2 * eval₄ R (e 0) (e 1) (e 2) (e 3)

def Ortho {n : ℕ} (e : Fin 4 → Vec n) : Prop :=
  ∀ c d, ∑ i, e c i * e d i = if c = d then 1 else 0

def PIC {n : ℕ} (R : Tensor n) : Prop := ∀ e, Ortho e → 0 ≤ iso R e

/-- Interchange the two pairs of four finite summations. -/
theorem sum_pair_comm {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] (F : α → β → γ → δ → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, F i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, F i j k l := by
  simp_rw [show ∀ i, (∑ j, ∑ k, ∑ l, F i j k l) =
    ∑ k, ∑ l, ∑ j, F i j k l by
      intro i
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro k _
      exact Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _
  exact Finset.sum_comm

theorem eval₄_skew {n : ℕ} {R : Tensor n} (hR : Alg R) (x y z w : Vec n) :
    eval₄ R x y z w = -eval₄ R y x z w := by
  unfold eval₄
  rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro l _
  rw [hR.1 j i k l]
  ring

theorem eval₄_pair {n : ℕ} {R : Tensor n} (hR : Alg R) (x y z w : Vec n) :
    eval₄ R x y z w = eval₄ R z w x y := by
  unfold eval₄
  rw [sum_pair_comm]
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro l _
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [hR.2.1 i j k l]
  ring

theorem eval₄_bianchi {n : ℕ} {R : Tensor n} (hR : Alg R) (x y z w : Vec n) :
    eval₄ R x y z w + eval₄ R y z x w + eval₄ R z x y w = 0 := by
  have h₂ : eval₄ R y z x w = ∑ i, ∑ j, ∑ k, ∑ l,
      R j k i l * x i * y j * z k * w l := by
    unfold eval₄
    conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro k _
    apply Finset.sum_congr rfl; intro l _
    ring
  have h₃ : eval₄ R z x y w = ∑ i, ∑ j, ∑ k, ∑ l,
      R k i j l * x i * y j * z k * w l := by
    unfold eval₄
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro k _
    apply Finset.sum_congr rfl; intro l _
    ring
  rw [h₂, h₃, eval₄]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero; intro i _
  apply Finset.sum_eq_zero; intro j _
  apply Finset.sum_eq_zero; intro k _
  apply Finset.sum_eq_zero; intro l _
  calc
    _ = (R i j k l + R j k i l + R k i j l) * x i * y j * z k * w l := by ring
    _ = 0 := by rw [hR.2.2]; ring

theorem pull_alg {n : ℕ} {R : Tensor n} (hR : Alg R) (u : Fin n → Vec n) :
    Alg (pull R u) :=
  ⟨fun i j k l => eval₄_skew hR (u i) (u j) (u k) (u l),
   fun i j k l => eval₄_pair hR (u i) (u j) (u k) (u l),
   fun i j k l => eval₄_bianchi hR (u i) (u j) (u k) (u l)⟩

end Submission.Obl.SphereFlow__PIC__adapted_frame_model
