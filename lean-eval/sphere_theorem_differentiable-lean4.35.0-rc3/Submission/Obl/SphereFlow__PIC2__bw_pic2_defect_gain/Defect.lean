import Submission.Obl.SphereFlow__PIC2__bw_pic2_defect_gain.Matrix

open scoped BigOperators

namespace Submission.Obl.SphereFlow__PIC2__bw_pic2_defect_gain

open Submission.Obl.SphereFlow__PIC2__shifted_cone_step
open Submission.Obl.SphereFlow__PIC2__bw_deformation_inverse

variable {n : ℕ}

lemma kulkarni_ric (R : Tensor n) : kulkarni (ric R) = kn R := rfl

lemma trace_square (H : Fin n → Fin n → ℝ) : (∑ i, square H i i) = normSq H := rfl

lemma ric_wedge (H : Fin n → Fin n → ℝ) (hH : ∀ i j, H i j = H j i)
    (i j : Fin n) : ric (wedge H) i j = (∑ k, H k k) * H i j - square H i j := by
  simp only [ric, wedge, square, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [mul_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [hH k j]

lemma kn_wedge (H : Fin n → Fin n → ℝ) (hH : ∀ i j, H i j = H j i) :
    kn (wedge H) = (∑ k, H k k) • kulkarni H - kulkarni (square H) := by
  ext i j k l
  simp only [kn, kulkarni, ric_wedge H hH, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma scal_wedge (H : Fin n → Fin n → ℝ) (hH : ∀ i j, H i j = H j i) :
    scal (wedge H) = (∑ k, H k k) ^ 2 - normSq H := by
  simp only [scal_eq_trace, ric_wedge H hH, square, normSq,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

lemma kn_kulkarni (H : Fin n → Fin n → ℝ) :
    kn (kulkarni H) = ((n : ℝ) - 2) • kulkarni H + (2 * ∑ k, H k k) • round n := by
  ext i j k l
  simp only [kn, kulkarni, ric_kulkarni,
    SphereFlow__PIC2__shifted_cone_step.round, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma scal_kulkarni (H : Fin n → Fin n → ℝ) :
    scal (kulkarni H) = 2 * ((n : ℝ) - 1) * ∑ k, H k k := by
  simp only [scal_eq_trace, ric_kulkarni, ite_true, mul_one, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma Q_deformation {R : Tensor n} (hR : Alg R) (a b : ℝ) :
    Q (deformation a b R) =
      Q R + b • kn (Q R) + (4 * b + 2 * ((n : ℝ) - 2) * b ^ 2) • wedge (ric R) -
      (2 * b ^ 2) • kulkarni (square (ric R)) +
      (2 * b ^ 2 * scal R + 4 * (a - b) * scal R / (n : ℝ) *
        (1 + ((n : ℝ) - 2) * b)) • kn R +
      (2 * b ^ 2 * normSq (ric R) + 8 * b * (a - b) * scal R / (n : ℝ) * scal R +
        2 * ((n : ℝ) - 1) * (2 * (a - b) * scal R / (n : ℝ)) ^ 2) • round n := by
  unfold deformation
  rw [Q_add_round (hR.add ((alg_kn hR).smul b)), Q_add_kn hR]
  ext i j k l
  simp only [kn_add, kn_smul, kn_kn, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [show Q (kn R) i j k l = Q (kulkarni (ric R)) i j k l from rfl,
    Q_kulkarni (ric R) (ric_symmetric hR)]
  simp only [← scal_eq_trace, kulkarni_ric]
  ring

noncomputable def defectCoeff (n : ℕ) (a b : ℝ) : ℝ :=
  (n : ℝ) * b ^ 2 * (1 - 2 * b) - 2 * (a - b) * (1 - 2 * b + (n : ℝ) * b ^ 2)

noncomputable def rawDefect (a b : ℝ) (R : Tensor n) : Tensor n :=
  (4 * b + 2 * ((n : ℝ) - 2) * b ^ 2) • wedge (ric R) +
  (2 * b ^ 2) • kulkarni (square (ric R)) +
  (4 * (a - b) * scal R / (n : ℝ) - 2 * b ^ 2 * scal R) • kn R +
  (((2 * (n : ℝ) * b ^ 2 - 4 * (a - b)) * (scal R / (n : ℝ)) ^ 2) +
    2 * defectCoeff n a b / ((n : ℝ) * (1 + 2 * ((n : ℝ) - 1) * a)) *
      (normSq (ric R) - scal R ^ 2 / (n : ℝ))) • round n

lemma Q_deformation_eq {R : Tensor n} (hR : Alg R) (a b : ℝ)
    (hn : (n : ℝ) ≠ 0) (hk : 1 + 2 * ((n : ℝ) - 1) * a ≠ 0) :
    Q (deformation a b R) = deformation a b (Q R + rawDefect a b R) := by
  rw [Q_deformation hR]
  ext i j k l
  simp only [deformation, rawDefect, kn_add, kn_smul, kn_wedge _ (ric_symmetric hR),
    kn_kulkarni, kn_kn, kn_round, scal_add, scal_smul,
    scal_wedge _ (ric_symmetric hR), scal_kulkarni, scal_kn, scal_round, scal_Q hR,
    ← scal_eq_trace, kulkarni_ric, trace_square,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  simp only [defectCoeff]
  have hk' : 1 + (n : ℝ) * a * 2 - a * 2 ≠ 0 := by
    convert hk using 1 <;> ring
  field_simp [hn, hk, hk']
  ring_nf
  field_simp [hk']
  ring

lemma inverse_Q_deformation {R : Tensor n} (hR : Alg R) (a b : ℝ)
    (hn : (n : ℝ) ≠ 0) (hu : 1 + ((n : ℝ) - 2) * b ≠ 0)
    (hk : 1 + 2 * ((n : ℝ) - 1) * a ≠ 0) :
    inverse a b (Q (deformation a b R)) = Q R + rawDefect a b R := by
  rw [Q_deformation_eq hR a b hn hk, inverse_deformation a b hn hu hk]

end Submission.Obl.SphereFlow__PIC2__bw_pic2_defect_gain
