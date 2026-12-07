import Submission.Obl.SphereFlow__PIC2__bw_deformation_inverse

open scoped BigOperators

namespace Submission.Obl.SphereFlow__PIC2__bw_pic2_defect_gain

open Submission.Obl.SphereFlow__PIC2__shifted_cone_step
open Submission.Obl.SphereFlow__PIC2__bw_deformation_inverse

variable {n : ℕ}

noncomputable def wedge (H : Fin n → Fin n → ℝ) : Tensor n :=
  fun i j k l => H i k * H j l - H i l * H j k

noncomputable def act (R : Tensor n) (H : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  ∑ p, ∑ q, R i p j q * H p q

noncomputable def mix (R S : Tensor n) (i j k l : Fin n) : ℝ :=
  ∑ p, ∑ q, R i p k q * S j p l q

lemma mix_flip (R S : Tensor n) (i j k l : Fin n) :
    mix S R i j k l = mix R S j i l k := by
  simp only [mix, mul_comm]

lemma contraction_add (R S : Tensor n) (i j k l : Fin n) :
    contraction (R + S) i j k l = contraction R i j k l + contraction S i j k l +
      mix R S i j k l + mix R S j i l k := by
  simp only [contraction, mix, Pi.add_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  ring

lemma mix_kulkarni (R : Tensor n) (H : Fin n → Fin n → ℝ) (i j k l : Fin n) :
    mix R (kulkarni H) i j k l =
      H j l * ric R i k - (∑ q, R i l k q * H j q) -
      (∑ p, R i p k j * H p l) + (if j = l then 1 else 0) * act R H i k := by
  classical
  simp only [mix, kulkarni, act, ric, mul_add, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [mul_ite, mul_one, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [← Finset.sum_mul]
  split_ifs <;> simp only [one_mul, zero_mul] <;> ring

lemma last_skew {R : Tensor n} (hR : Alg R) (i j k l : Fin n) :
    R i j k l = -R i j l k := by
  rw [hR.2.1 i j k l, hR.1 k l i j, hR.2.1 l k i j]

lemma act_symmetric {R : Tensor n} (hR : Alg R) (H : Fin n → Fin n → ℝ)
    (hH : ∀ i j, H i j = H j i) (i j : Fin n) : act R H i j = act R H j i := by
  unfold act
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  rw [hR.2.1 i q j p, hH q p]

noncomputable def partialAct (R : Tensor n) (H : Fin n → Fin n → ℝ)
    (i j k l : Fin n) : ℝ := ∑ t, R i j k t * H l t

lemma partialAct_skew {R : Tensor n} (hR : Alg R) (H : Fin n → Fin n → ℝ)
    (i j k l : Fin n) : partialAct R H i j k l = -partialAct R H j i k l := by
  simp only [partialAct, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro t _
  rw [hR.1 i j k t]
  ring

lemma mix_kulkarni' {R : Tensor n} (hR : Alg R) (H : Fin n → Fin n → ℝ)
    (hH : ∀ i j, H i j = H j i) (i j k l : Fin n) :
    mix R (kulkarni H) i j k l = H j l * ric R i k - partialAct R H i l k j +
      partialAct R H j k i l + (if j = l then 1 else 0) * act R H i k := by
  rw [mix_kulkarni]
  have h : (∑ p, R i p k j * H p l) = -partialAct R H j k i l := by
    simp only [partialAct, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro p _
    rw [hR.2.1 i p k j, hR.1 k j i p, hH p l]
    ring
  rw [h, sub_neg_eq_add]
  rfl

lemma Q_add_kulkarni {R : Tensor n} (hR : Alg R) (H : Fin n → Fin n → ℝ)
    (hH : ∀ i j, H i j = H j i) (i j k l : Fin n) :
    Q (R + kulkarni H) i j k l = Q R i j k l + Q (kulkarni H) i j k l +
      2 * kulkarni (act R H) i j k l +
      2 * (ric R i k * H j l - ric R i l * H j k -
        ric R j k * H i l + ric R j l * H i k) := by
  rw [Q_eq_contraction (hR.add (alg_kulkarni H hH)), Q_eq_contraction hR,
    Q_eq_contraction (alg_kulkarni H hH)]
  simp only [contraction_add, mix_kulkarni' hR H hH, kulkarni]
  rw [hH l k, ric_symmetric hR l k, act_symmetric hR H hH l k]
  have hd : (if l = k then (1 : ℝ) else 0) = (if k = l then 1 else 0) := by
    simp [eq_comm]
  rw [hd, partialAct_skew hR H k j i l, partialAct_skew hR H k j l i,
    partialAct_skew hR H l j i k, partialAct_skew hR H l j k i]
  ring

end Submission.Obl.SphereFlow__PIC2__bw_pic2_defect_gain
