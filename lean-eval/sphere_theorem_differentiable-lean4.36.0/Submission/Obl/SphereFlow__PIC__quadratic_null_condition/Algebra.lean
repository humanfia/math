import Mathlib

namespace Submission.Obl.SphereFlow__PIC__quadratic_null_condition

open scoped BigOperators

abbrev Tensor (ι : Type*) := ι → ι → ι → ι → ℝ

def IsAlgebraic {ι : Type*} (R : Tensor ι) : Prop :=
  (∀ i j k l, R i j k l = -R j i k l) ∧
  (∀ i j k l, R i j k l = R k l i j) ∧
  ∀ i j k l, R i j k l + R j k i l + R k i j l = 0

namespace IsAlgebraic

variable {ι : Type*} {R : Tensor ι} (h : IsAlgebraic R)

include h

lemma skew_first (a b c d : ι) : R a b c d = -R b a c d := h.1 a b c d
lemma pair (a b c d : ι) : R a b c d = R c d a b := h.2.1 a b c d
lemma bianchi (a b c d : ι) : R a b c d + R b c a d + R c a b d = 0 :=
  h.2.2 a b c d
lemma skew_last (a b c d : ι) : R a b c d = -R a b d c := by
  rw [h.pair a b c d, h.skew_first c d a b, h.pair d c a b]
lemma reverse (a b c d : ι) : R a b c d = R b a d c := by
  rw [h.skew_first a b c d, h.skew_last b a c d, neg_neg]
lemma diagonal_first (a b c : ι) : R a a b c = 0 := by
  have := h.skew_first a a b c
  linarith
lemma diagonal_last (a b c : ι) : R a b c c = 0 := by
  have := h.skew_last a b c c
  linarith

lemma bianchi_difference (a b c d : ι) : R a b c d - R a d c b = R a c b d := by
  have h₁ := h.bianchi a b c d
  have h₂ := h.skew_first c a b d
  have h₃ : R b c a d = - R a d c b := by
    rw [h.pair b c a d, h.skew_last a d b c]
  linarith

variable [Fintype ι]

lemma contraction_bianchi (a b c d : ι) :
    2 * (∑ p, ∑ q, R a p c q * R b d p q) =
      ∑ p, ∑ q, R a c p q * R b d p q := by
  have hs : (∑ p, ∑ q, R a q c p * R b d p q) =
      -(∑ p, ∑ q, R a p c q * R b d p q) := by
    calc
      _ = ∑ q, ∑ p, R a q c p * R b d p q := Finset.sum_comm
      _ = ∑ q, ∑ p, -(R a q c p * R b d q p) := by
        apply Finset.sum_congr rfl
        intro q _
        apply Finset.sum_congr rfl
        intro p _
        rw [h.skew_last b d p q, mul_neg]
      _ = _ := by simp only [Finset.sum_neg_distrib]
  have hb : (∑ p, ∑ q, R a c p q * R b d p q) =
      (∑ p, ∑ q, R a p c q * R b d p q) -
      (∑ p, ∑ q, R a q c p * R b d p q) := by
    calc
      _ = ∑ p, ∑ q, (R a p c q - R a q c p) * R b d p q := by
        apply Finset.sum_congr rfl
        intro p _
        apply Finset.sum_congr rfl
        intro q _
        rw [h.bianchi_difference]
      _ = _ := by simp only [sub_mul, Finset.sum_sub_distrib]
  rw [hb, hs]
  ring

lemma contraction_pair (a b c d : ι) :
    (∑ p, ∑ q, R a p b q * R c p d q) =
      ∑ p, ∑ q, R d p c q * R b p a q := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  rw [h.pair a q b p, h.pair c q d p]
  ring

end IsAlgebraic

noncomputable def quadratic {ι : Type*} [Fintype ι] (R : Tensor ι) : Tensor ι :=
  fun i j k l => ∑ p, ∑ q,
    (R i j p q * R k l p q + 2 * R i p k q * R j p l q -
      2 * R i p l q * R j p k q)

noncomputable def isotropic {ι : Type*} (R : Tensor ι) (a b c d : ι) : ℝ :=
  R a c a c + R a d a d + R b c b c + R b d b d - 2 * R a b c d

noncomputable def remainder {ι : Type*} (R : Tensor ι) (a b c d p q : ι) : ℝ :=
  (R a p a q + R b p b q) * (R c p c q + R d p d q) -
  R a b p q * R c d p q -
  (R a p c q + R b p d q) * (R c p a q + R d p b q) -
  (R a p d q - R b p c q) * (R d p a q - R c p b q)

lemma quadratic_rearranged {ι : Type*} [Fintype ι] {R : Tensor ι}
    (h : IsAlgebraic R) (a b c d : ι) :
    quadratic R a b c d = ∑ p, ∑ q,
      (R a b p q * R c d p q + R a c p q * R b d p q -
      R a d p q * R b c p q + 2 * R a p c q * R d p b q -
      2 * R a p d q * R c p b q) := by
  have hd (i j p q : ι) : R i p j q = R j p i q + R i j p q := by
    have hb := h.bianchi_difference i p j q
    have hp := h.pair i q j p
    linarith
  have he : quadratic R a b c d =
      (∑ p, ∑ q, (R a b p q * R c d p q + 2 * R a p c q * R d p b q -
        2 * R a p d q * R c p b q)) +
      2 * (∑ p, ∑ q, R a p c q * R b d p q) -
      2 * (∑ p, ∑ q, R a p d q * R b c p q) := by
    simp only [quadratic, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    rw [hd b d p q, hd b c p q]
    ring
  rw [he, h.contraction_bianchi a b c d, h.contraction_bianchi a b d c]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  ring

lemma quadratic_isotropic_decomposition {ι : Type*} [Fintype ι] {R : Tensor ι}
    (h : IsAlgebraic R) (a b c d : ι) :
    isotropic (quadratic R) a b c d =
      ∑ p, ∑ q, ((R a c p q - R b d p q) ^ 2 +
        (R a d p q + R b c p q) ^ 2 + 2 * remainder R a b c d p q) := by
  have he : isotropic (quadratic R) a b c d =
      (∑ p, ∑ q, ((R a c p q - R b d p q) ^ 2 +
        (R a d p q + R b c p q) ^ 2 + 2 * remainder R a b c d p q)) +
      2 * ((∑ p, ∑ q, R b p d q * R c p a q) -
        (∑ p, ∑ q, R a p c q * R d p b q)) +
      2 * ((∑ p, ∑ q, R a p d q * R c p b q) -
        (∑ p, ∑ q, R b p c q * R d p a q)) := by
    unfold isotropic
    rw [quadratic_rearranged h a b c d]
    simp only [quadratic, Finset.mul_sum, mul_sub, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    unfold remainder
    ring
  rw [h.contraction_pair a c d b, h.contraction_pair a d c b,
    sub_self, sub_self, mul_zero, add_zero, add_zero] at he
  exact he

lemma quadratic_isotropic_nonneg_of_remainder {ι : Type*} [Fintype ι] {R : Tensor ι}
    (h : IsAlgebraic R) (a b c d : ι)
    (hr : 0 ≤ ∑ p, ∑ q, remainder R a b c d p q) :
    0 ≤ isotropic (quadratic R) a b c d := by
  rw [quadratic_isotropic_decomposition h]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  positivity

end Submission.Obl.SphereFlow__PIC__quadratic_null_condition
