import Submission.Obl.SphereFlow__PIC2__bw_pic2_defect_gain.Defect

open scoped BigOperators

namespace Submission.Obl.SphereFlow__PIC2__bw_pic2_defect_gain

open Submission.Obl.SphereFlow__PIC2__shifted_cone_step
open Submission.Obl.SphereFlow__PIC2__bw_deformation_inverse

variable {n : ℕ}

noncomputable def shift (H : Fin n → Fin n → ℝ) (c : ℝ) := H - c • ident n

lemma wedge_shift (H : Fin n → Fin n → ℝ) (c : ℝ) :
    wedge (shift H c) = wedge H - c • kulkarni H + c ^ 2 • round n := by
  ext i j k l
  simp only [wedge, shift, kulkarni, ident, SphereFlow__PIC2__shifted_cone_step.round,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma square_shift (H : Fin n → Fin n → ℝ) (hH : ∀ i j, H i j = H j i) (c : ℝ) :
    square (shift H c) = square H - (2 * c) • H + c ^ 2 • ident n := by
  ext i j
  simp only [square, shift, ident, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
  simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [hH j i]
  split_ifs <;> ring

lemma normSq_shift (H : Fin n → Fin n → ℝ) (c : ℝ) :
    normSq (shift H c) = normSq H - 2 * c * (∑ i, H i i) + (n : ℝ) * c ^ 2 := by
  classical
  simp only [normSq, shift, ident, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
  simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma kulkarni_sub (A B : Fin n → Fin n → ℝ) :
    kulkarni (A - B) = kulkarni A - kulkarni B := by
  ext i j k l
  simp only [kulkarni, Pi.sub_apply]
  ring

lemma rawDefect_eq {R : Tensor n} (hR : Alg R) (a b : ℝ) (hn : (n : ℝ) ≠ 0) :
    rawDefect a b R =
      (2 * (((n : ℝ) - 2) * b ^ 2 - 2 * (a - b))) • wedge (shift (ric R) (scal R / n)) +
      (4 * a) • wedge (ric R) +
      (2 * b ^ 2) • kulkarni (square (shift (ric R) (scal R / n))) +
      (2 * defectCoeff n a b / ((n : ℝ) * (1 + 2 * ((n : ℝ) - 1) * a)) *
        normSq (shift (ric R) (scal R / n))) • round n := by
  rw [wedge_shift, square_shift _ (ric_symmetric hR), normSq_shift]
  simp only [kulkarni_add, kulkarni_sub, kulkarni_smul, kulkarni_ident,
    kulkarni_ric, ← scal_eq_trace]
  ext i j k l
  simp only [rawDefect, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have ht : normSq (ric R) - 2 * (scal R / (n : ℝ)) * scal R +
      (n : ℝ) * (scal R / (n : ℝ)) ^ 2 = normSq (ric R) - scal R ^ 2 / (n : ℝ) := by
    field_simp
    ring
  rw [ht]
  field_simp
  ring

lemma kulkarni_shift (H : Fin n → Fin n → ℝ) (c : ℝ) :
    kulkarni (shift H c) = kulkarni H - (2 * c) • round n := by
  rw [shift, kulkarni_sub, kulkarni_smul, kulkarni_ident, smul_smul]
  congr 2
  ring

lemma rawDefect_shifted {R : Tensor n} (hR : Alg R) (a b q : ℝ) (hn : (n : ℝ) ≠ 0) :
    rawDefect a b R =
      (4 * b + 2 * ((n : ℝ) - 2) * b ^ 2) •
        wedge (shift (ric R) ((1 - q) * (scal R / n))) +
      ((4 * a - (4 * b + 2 * ((n : ℝ) - 2) * b ^ 2) * q) * (scal R / n)) •
        kulkarni (shift (ric R) ((1 - q) * (scal R / n))) +
      (2 * b ^ 2) • kulkarni (square (shift (ric R) (scal R / n))) +
      ((4 * a * (1 - 2 * q) + (4 * b + 2 * ((n : ℝ) - 2) * b ^ 2) * q ^ 2) *
          (scal R / n) ^ 2 +
        2 * defectCoeff n a b / ((n : ℝ) * (1 + 2 * ((n : ℝ) - 1) * a)) *
          normSq (shift (ric R) (scal R / n))) • round n := by
  rw [rawDefect_eq hR a b hn]
  simp only [wedge_shift, kulkarni_shift, kulkarni_ric]
  ext i j k l
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

end Submission.Obl.SphereFlow__PIC2__bw_pic2_defect_gain
