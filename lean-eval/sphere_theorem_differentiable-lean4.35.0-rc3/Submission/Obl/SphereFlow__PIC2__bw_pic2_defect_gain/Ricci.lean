import Submission.Obl.SphereFlow__PIC2__bw_pic2_defect_gain.Polar

open scoped BigOperators

namespace Submission.Obl.SphereFlow__PIC2__bw_pic2_defect_gain

open Submission.Obl.SphereFlow__PIC2__shifted_cone_step
open Submission.Obl.SphereFlow__PIC2__bw_deformation_inverse

variable {n : ℕ}

lemma quadratic_contraction {R : Tensor n} (hR : Alg R) (i j : Fin n) :
    (∑ p, ∑ k, ∑ q, R i p k q * R j p k q) =
      2 * ∑ p, ∑ k, ∑ q, R i p k q * R k p j q := by
  have hcycle : (∑ p, ∑ k, ∑ q, R i p k q * R j p k q) =
      (∑ p, ∑ k, ∑ q, R i p k q * R k p j q) -
      (∑ p, ∑ k, ∑ q, R i p k q * R k j p q) := by
    simp only [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro q _
    have h := hR.2.2 j p k q
    rw [hR.1 p k j q] at h
    linear_combination R i p k q * h
  have hswap : (∑ p, ∑ k, ∑ q, R i p k q * R k j p q) =
      -(∑ p, ∑ k, ∑ q, R i p k q * R k p j q) := by
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro q _
    rw [last_skew hR i p q k, hR.2.1 q j p k, last_skew hR p k q j,
      hR.1 p k j q]
    ring
  rw [hcycle, hswap]
  ring

lemma ric_Q {R : Tensor n} (hR : Alg R) (i j : Fin n) :
    ric (Q R) i j = 2 * act R (ric R) i j := by
  have hmain : (∑ k, ∑ p, ∑ q, R i p j q * R k p k q) = act R (ric R) i j := by
    unfold act ric
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [hR.1 k p k q, last_skew hR p k k q, neg_neg]
  have hcross : (∑ k, ∑ p, ∑ q, R i p k q * R k p j q) =
      ∑ p, ∑ k, ∑ q, R i p k q * R k p j q := by rw [Finset.sum_comm]
  simp only [ric, Q, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    mul_assoc, ← Finset.mul_sum]
  rw [hmain, hcross, quadratic_contraction hR]
  ring

noncomputable def normSq (H : Fin n → Fin n → ℝ) : ℝ := ∑ i, ∑ j, H i j * H i j

lemma scal_Q {R : Tensor n} (hR : Alg R) : scal (Q R) = 2 * normSq (ric R) := by
  simp only [scal_eq_trace, ric_Q hR, ← Finset.mul_sum, act, normSq]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  rw [← Finset.sum_mul]
  have ht : (∑ i, R i p i q) = ric R p q := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hR.1 i p i q, last_skew hR p i i q, neg_neg]
  rw [ht]

end Submission.Obl.SphereFlow__PIC2__bw_pic2_defect_gain
