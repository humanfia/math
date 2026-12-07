import Submission.Obl.SphereFlow__PIC2__bw_deformation_inverse

namespace Submission.Obl.SphereFlow__PIC2__bw_ricci_boundary_gain

open scoped BigOperators
open Submission.Obl.SphereFlow__PIC2__shifted_cone_step
open Submission.Obl.SphereFlow__PIC2__bw_deformation_inverse

variable {n : ℕ}

lemma skew_last {R : Tensor n} (hR : Alg R) (i j k l : Fin n) :
    R i j k l = -R i j l k := by
  rw [hR.2.1 i j k l, hR.1 k l i j, hR.2.1 l k i j]

lemma sum_curvature_product {R : Tensor n} (hR : Alg R) (i j : Fin n) :
    (∑ k, ∑ p, ∑ q, R i k p q * R j k p q) =
      2 * ∑ k, ∑ p, ∑ q, R i p k q * R k p j q := by
  let A := ∑ k, ∑ p, ∑ q, R i p k q * R j k p q
  have h₁ : (∑ k, ∑ p, ∑ q, R k p i q * R j k p q) = -A := by
    dsimp [A]
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    rw [hR.2.1 k q i p, skew_last hR j k q p]
    ring
  have h₂ : A = ∑ k, ∑ p, ∑ q, R i p k q * R k p j q := by
    dsimp [A]
    conv_lhs =>
      arg 2
      ext k
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2
      ext q
      rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    rw [skew_last hR i p q k, hR.2.1 j q p k, hR.1 p k j q]
    ring
  have h₃ : (∑ k, ∑ p, ∑ q, R i k p q * R j k p q) =
      A - ∑ k, ∑ p, ∑ q, R k p i q * R j k p q := by
    simp only [A, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    rw [hR.rewrite_first i k p q]
    ring
  rw [h₃, h₁, h₂]
  ring

lemma ric_Q {R : Tensor n} (hR : Alg R) (i j : Fin n) :
    ric (Q R) i j = 2 * ∑ p, ∑ q, R i p j q * ric R p q := by
  have hmid : (∑ k, ∑ p, ∑ q, R i p j q * R k p k q) =
      ∑ p, ∑ q, R i p j q * ric R p q := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q _
    simp only [ric, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [hR.1 k p k q, skew_last hR p k k q]
    ring
  simp only [ric, Q, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    mul_assoc, ← Finset.mul_sum]
  rw [sum_curvature_product hR, hmid]
  simp only [ric]
  ring

lemma scal_Q {R : Tensor n} (hR : Alg R) :
    scal (Q R) = 2 * ∑ i, ∑ j, (ric R i j)^2 := by
  simp only [scal_eq_trace, ric_Q hR, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have h : (∑ k, R k i k j) = ric R i j := by
    apply Finset.sum_congr rfl
    intro k _
    rw [hR.1 k i k j, skew_last hR i k k j, neg_neg]
  rw [show (∑ k, 2 * (R k i k j * ric R i j)) =
      2 * ((∑ k, R k i k j) * ric R i j) by simp [Finset.mul_sum, Finset.sum_mul]]
  rw [h]
  ring

end Submission.Obl.SphereFlow__PIC2__bw_ricci_boundary_gain
