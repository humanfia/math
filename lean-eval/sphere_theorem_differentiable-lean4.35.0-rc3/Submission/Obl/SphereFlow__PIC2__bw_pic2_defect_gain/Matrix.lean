import Submission.Obl.SphereFlow__PIC2__bw_pic2_defect_gain.Ricci

open scoped BigOperators

namespace Submission.Obl.SphereFlow__PIC2__bw_pic2_defect_gain

open Submission.Obl.SphereFlow__PIC2__shifted_cone_step
open Submission.Obl.SphereFlow__PIC2__bw_deformation_inverse

variable {n : ℕ}

noncomputable def square (H : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  ∑ p, H i p * H j p

noncomputable def ident (n : ℕ) (i j : Fin n) : ℝ := if i = j then 1 else 0

lemma kulkarni_add (A B : Fin n → Fin n → ℝ) :
    kulkarni (A + B) = kulkarni A + kulkarni B := by
  ext i j k l
  simp only [kulkarni, Pi.add_apply]
  ring

lemma kulkarni_smul (c : ℝ) (A : Fin n → Fin n → ℝ) :
    kulkarni (c • A) = c • kulkarni A := by
  ext i j k l
  simp only [kulkarni, Pi.smul_apply, smul_eq_mul]
  ring

lemma kulkarni_ident : kulkarni (ident n) = (2 : ℝ) • round n := by
  ext i j k l
  simp only [kulkarni, ident, SphereFlow__PIC2__shifted_cone_step.round, Pi.smul_apply, smul_eq_mul]
  ring

lemma act_smul (R : Tensor n) (c : ℝ) (H : Fin n → Fin n → ℝ) (i j : Fin n) :
    act R (c • H) i j = c * act R H i j := by
  simp only [act, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  ring

lemma act_ident (R : Tensor n) (i j : Fin n) : act R (ident n) i j = ric R i j := by
  classical
  simp [act, ident, ric]

lemma act_kulkarni (H : Fin n → Fin n → ℝ) (hH : ∀ i j, H i j = H j i)
    (i j : Fin n) : act (kulkarni H) H i j =
      (∑ k, H k k) * H i j - 2 * square H i j + normSq H * (if i = j then 1 else 0) := by
  classical
  simp only [act, kulkarni, square, normSq, sub_mul, add_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [ite_mul, mul_ite, zero_mul, mul_one, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [← Finset.mul_sum]
  have h : (∑ x, H x j * H x i) = ∑ x, H i x * H j x := by
    apply Finset.sum_congr rfl
    intro x _
    rw [hH x j, hH x i, mul_comm]
  rw [h]
  split_ifs <;> ring

lemma Q_kulkarni (H : Fin n → Fin n → ℝ) (hH : ∀ i j, H i j = H j i)
    (i j k l : Fin n) : Q (kulkarni H) i j k l =
      2 * (∑ k, H k k) * kulkarni H i j k l - 2 * kulkarni (square H) i j k l +
      2 * normSq H * round n i j k l + 2 * ((n : ℝ) - 2) * wedge H i j k l := by
  have h := Q_add_kulkarni (alg_kulkarni H hH) H hH i j k l
  have htwo : kulkarni H + kulkarni H = (2 : ℝ) • kulkarni H := by
    ext a b c d
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [htwo, Q_smul] at h
  simp only [Pi.smul_apply, smul_eq_mul, kulkarni, act_kulkarni H hH,
    ric_kulkarni] at h
  simp only [kulkarni, SphereFlow__PIC2__shifted_cone_step.round, wedge]
  linear_combination h / 2

lemma Q_round (i j k l : Fin n) : Q (round n) i j k l =
    2 * ((n : ℝ) - 1) * round n i j k l := by
  have hid : ∀ i j : Fin n, ident n i j = ident n j i := by
    intro i j
    simp [ident, eq_comm]
  have h := Q_kulkarni (ident n) hid i j k l
  rw [kulkarni_ident, Q_smul] at h
  have hsq : square (ident n) = ident n := by
    ext a b
    simp [square, ident]
  have hnorm : normSq (ident n) = (n : ℝ) := by
    simp [normSq, ident]
  have hwedge : wedge (ident n) = round n := rfl
  rw [hsq, kulkarni_ident, hnorm, hwedge] at h
  simp only [ident, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Pi.smul_apply, smul_eq_mul] at h
  linear_combination h / 4

lemma Q_add_kn {R : Tensor n} (hR : Alg R) (b : ℝ) :
    Q (R + b • kn R) = Q R + b • kn (Q R) + (4 * b) • wedge (ric R) +
      b ^ 2 • Q (kn R) := by
  ext i j k l
  have hH : ∀ i j, (b • ric R) i j = (b • ric R) j i := by
    intro i j
    simp only [Pi.smul_apply, smul_eq_mul, ric_symmetric hR i j]
  have h := Q_add_kulkarni hR (b • ric R) hH i j k l
  rw [kulkarni_smul, Q_smul] at h
  simp only [kulkarni, act_smul, Pi.smul_apply, smul_eq_mul] at h
  simp only [kn, kulkarni, ric_Q hR, wedge, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination h

lemma Q_add_round {R : Tensor n} (hR : Alg R) (c : ℝ) :
    Q (R + c • round n) = Q R + (2 * c) • kn R +
      (2 * ((n : ℝ) - 1) * c ^ 2) • round n := by
  ext i j k l
  have hH : ∀ i j : Fin n, ((c / 2) • ident n) i j = ((c / 2) • ident n) j i := by
    intro i j
    simp [ident, eq_comm]
  have hK : kulkarni ((c / 2) • ident n) = c • round n := by
    rw [kulkarni_smul, kulkarni_ident, smul_smul]
    congr 1
    ring
  have h := Q_add_kulkarni hR ((c / 2) • ident n) hH i j k l
  rw [hK, Q_smul] at h
  simp only [Q_round, kulkarni, act_smul, act_ident, ident,
    Pi.smul_apply, smul_eq_mul] at h
  simp only [kn, kulkarni, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination h

end Submission.Obl.SphereFlow__PIC2__bw_pic2_defect_gain
