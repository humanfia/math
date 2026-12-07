import Mathlib

namespace Submission.Obl.SphereFlow__PIC2__ode_invariant

abbrev Tensor (n : ℕ) := Fin n → Fin n → Fin n → Fin n → ℝ

def Algebraic {n : ℕ} (R : Tensor n) : Prop :=
  (∀ i j k l, R i j k l = -R j i k l) ∧
  (∀ i j k l, R i j k l = R k l i j) ∧
  ∀ i j k l, R i j k l + R j k i l + R k i j l = 0

noncomputable def Q {n : ℕ} (R : Tensor n) : Tensor n :=
  fun i j k l => ∑ p, ∑ q,
    (R i j p q * R k l p q + 2 * R i p k q * R j p l q - 2 * R i p l q * R j p k q)

variable {n : ℕ} {R S : Tensor n}

lemma Algebraic.anti_left (h : Algebraic R) (i j k l : Fin n) :
    R i j k l = -R j i k l := h.1 i j k l

lemma Algebraic.pair (h : Algebraic R) (i j k l : Fin n) :
    R i j k l = R k l i j := h.2.1 i j k l

lemma Algebraic.bianchi (h : Algebraic R) (i j k l : Fin n) :
    R i j k l + R j k i l + R k i j l = 0 := h.2.2 i j k l

lemma Algebraic.anti_right (h : Algebraic R) (i j k l : Fin n) :
    R i j k l = -R i j l k := by
  rw [h.pair i j k l, h.anti_left k l i j, h.pair l k i j]

lemma Algebraic.diag_left (h : Algebraic R) (i k l : Fin n) :
    R i i k l = 0 := by linarith [h.anti_left i i k l]

lemma Algebraic.diag_right (h : Algebraic R) (i j k : Fin n) :
    R i j k k = 0 := by linarith [h.anti_right i j k k]

lemma algebraic_zero : Algebraic (0 : Tensor n) := by
  constructor
  · intros; simp
  constructor
  · intros; simp
  · intros; simp

lemma Algebraic.add (hR : Algebraic R) (hS : Algebraic S) : Algebraic (R + S) := by
  constructor
  · intro i j k l; change R i j k l + S i j k l = -(R j i k l + S j i k l)
    rw [hR.anti_left i j k l, hS.anti_left i j k l]; ring
  constructor
  · intro i j k l; exact congrArg₂ (· + ·) (hR.pair i j k l) (hS.pair i j k l)
  · intro i j k l
    change (R i j k l + S i j k l) + (R j k i l + S j k i l) +
      (R k i j l + S k i j l) = 0
    linarith [hR.bianchi i j k l, hS.bianchi i j k l]

lemma Algebraic.smul (h : Algebraic R) (c : ℝ) : Algebraic (c • R) := by
  constructor
  · intro i j k l; change c * R i j k l = -(c * R j i k l)
    rw [h.anti_left i j k l]; ring
  constructor
  · intro i j k l; exact congrArg (c * ·) (h.pair i j k l)
  · intro i j k l
    change c * R i j k l + c * R j k i l + c * R k i j l = 0
    rw [← mul_add, ← mul_add, h.bianchi i j k l, mul_zero]

lemma Q_anti_left (h : Algebraic R) (i j k l : Fin n) :
    Q R i j k l = -Q R j i k l := by
  unfold Q
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro q _
  rw [h.anti_left i j p q]
  ring

lemma Q_pair (h : Algebraic R) (i j k l : Fin n) :
    Q R i j k l = Q R k l i j := by
  unfold Q
  rw [Finset.sum_comm (f := fun p q =>
    R k l p q * R i j p q + 2 * R k p i q * R l p j q - 2 * R k p j q * R l p i q)]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  rw [h.anti_right k l q p, h.anti_right i j q p,
    h.pair k q i p, h.pair l q j p, h.pair k q j p, h.pair l q i p]
  ring

lemma Algebraic.bianchi_rearranged (h : Algebraic R) (i j k l : Fin n) :
    R i j k l = R i k j l - R i l j k := by
  have hB := h.bianchi i j k l
  rw [h.anti_left k i j l, h.pair j k i l] at hB
  linarith

noncomputable def B (R : Tensor n) (i j k l : Fin n) : ℝ :=
  ∑ p, ∑ q, R i p j q * R k p l q

lemma B_pair (i j k l : Fin n) : B R i j k l = B R k l i j := by
  unfold B
  congr 1; funext p
  congr 1; funext q
  ring

lemma B_reverse (h : Algebraic R) (i j k l : Fin n) :
    B R i j k l = B R j i l k := by
  unfold B
  rw [Finset.sum_comm (f := fun p q => R j p i q * R l p k q)]
  apply Finset.sum_congr rfl; intro p _
  apply Finset.sum_congr rfl; intro q _
  rw [h.pair j q i p, h.pair l q k p]

lemma squareTerm_eq (h : Algebraic R) (i j k l : Fin n) :
    (∑ p, ∑ q, R i j p q * R k l p q) =
      2 * (B R i j k l - B R i j l k) := by
  have hflip : (∑ p, ∑ q, R i q j p * R k l p q) =
      -(∑ p, ∑ q, R i p j q * R k l p q) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro p _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro q _
    rw [h.anti_right k l q p]; ring
  calc
    (∑ p, ∑ q, R i j p q * R k l p q) =
        (∑ p, ∑ q, R i p j q * R k l p q) -
        (∑ p, ∑ q, R i q j p * R k l p q) := by
      simp_rw [h.bianchi_rearranged i j, sub_mul, Finset.sum_sub_distrib]
    _ = 2 * (∑ p, ∑ q, R i p j q * R k l p q) := by rw [hflip]; ring
    _ = 2 * (B R i j k l - B R i j l k) := by
      congr 1
      unfold B
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro p _
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro q _
      rw [h.bianchi_rearranged k l p q, h.pair k q l p]
      ring

lemma Q_eq_B (h : Algebraic R) (i j k l : Fin n) :
    Q R i j k l =
      2 * (B R i j k l - B R i j l k + B R i k j l - B R i l j k) := by
  have he : Q R i j k l = (∑ p, ∑ q, R i j p q * R k l p q) +
      2 * B R i k j l - 2 * B R i l j k := by
    simp only [Q, B, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    simp only [mul_assoc]
  rw [he, squareTerm_eq h]; ring

lemma Q_bianchi (h : Algebraic R) (i j k l : Fin n) :
    Q R i j k l + Q R j k i l + Q R k i j l = 0 := by
  rw [Q_eq_B h, Q_eq_B h, Q_eq_B h]
  rw [B_pair (R := R) k l i j, B_reverse h j i k l,
    B_reverse h k i l j, B_pair (R := R) j k i l,
    B_reverse h k j i l, B_pair (R := R) j l k i]
  ring

lemma Algebraic.quadratic (h : Algebraic R) : Algebraic (Q R) :=
  ⟨Q_anti_left h, Q_pair h, Q_bianchi h⟩

end Submission.Obl.SphereFlow__PIC2__ode_invariant
