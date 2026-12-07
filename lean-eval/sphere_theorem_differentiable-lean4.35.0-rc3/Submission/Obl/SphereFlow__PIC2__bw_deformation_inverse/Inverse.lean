import Submission.Obl.SphereFlow__PIC2__bw_deformation_inverse.Algebra

namespace Submission.Obl.SphereFlow__PIC2__bw_deformation_inverse

open Submission.Obl.SphereFlow__PIC2__shifted_cone_step

variable {n : ℕ}

noncomputable def deformation (a b : ℝ) (R : Tensor n) : Tensor n :=
  R + b • kn R + (2 * (a - b) * scal R / (n : ℝ)) • round n

noncomputable def inverse (a b : ℝ) (R : Tensor n) : Tensor n :=
  R - (b / (1 + ((n : ℝ) - 2) * b)) • kn R +
    (2 * (b / (1 + ((n : ℝ) - 2) * b) - a / (1 + 2 * ((n : ℝ) - 1) * a)) *
      scal R / (n : ℝ)) • round n

lemma alg_deformation (a b : ℝ) {R : Tensor n} (hR : Alg R) :
    Alg (deformation a b R) :=
  (hR.add ((alg_kn hR).smul b)).add (alg_round.smul _)

lemma alg_inverse (a b : ℝ) {R : Tensor n} (hR : Alg R) :
    Alg (inverse a b R) :=
  (hR.sub ((alg_kn hR).smul _)).add (alg_round.smul _)

lemma kn_sub (R S : Tensor n) : kn (R - S) = kn R - kn S := by
  have h : R - S = R + (-1 : ℝ) • S := by simp [sub_eq_add_neg]
  rw [h, kn_add, kn_smul]
  simp [sub_eq_add_neg]

lemma scal_sub (R S : Tensor n) : scal (R - S) = scal R - scal S := by
  simp [scal, Finset.sum_sub_distrib]

lemma inverse_deformation (a b : ℝ) (hn : (n : ℝ) ≠ 0)
    (hu : 1 + ((n : ℝ) - 2) * b ≠ 0)
    (hk : 1 + 2 * ((n : ℝ) - 1) * a ≠ 0) (R : Tensor n) :
    inverse a b (deformation a b R) = R := by
  ext i j k l
  simp only [inverse, deformation, kn_add, kn_smul, kn_kn, kn_round,
    scal_add, scal_smul, scal_kn, scal_round,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp (disch := solve | assumption | norm_num |
    simpa only [mul_comm, mul_left_comm, mul_assoc] using hu |
    simpa only [mul_comm, mul_left_comm, mul_assoc] using hk)
  ring

lemma deformation_inverse (a b : ℝ) (hn : (n : ℝ) ≠ 0)
    (hu : 1 + ((n : ℝ) - 2) * b ≠ 0)
    (hk : 1 + 2 * ((n : ℝ) - 1) * a ≠ 0) (R : Tensor n) :
    deformation a b (inverse a b R) = R := by
  ext i j k l
  simp only [inverse, deformation, kn_add, kn_sub, kn_smul, kn_kn, kn_round,
    scal_add, scal_sub, scal_smul, scal_kn, scal_round,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp (disch := solve | assumption | norm_num |
    simpa only [mul_comm, mul_left_comm, mul_assoc] using hu |
    simpa only [mul_comm, mul_left_comm, mul_assoc] using hk)
  ring

end Submission.Obl.SphereFlow__PIC2__bw_deformation_inverse
