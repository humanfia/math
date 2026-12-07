import Submission.Obl.SphereFlow__PIC2__bw_ricci_boundary_gain.Positivity
import Submission.Obl.SphereFlow__PIC2__bw_ricci_boundary_gain.Parameters

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__PIC2__bw_ricci_boundary_gain

open scoped BigOperators
open Submission.Obl.SphereFlow__PIC2__shifted_cone_step
open Submission.Obl.SphereFlow__PIC2__bw_deformation_inverse
open Submission.Obl.SphereFlow__PIC2__nonneg_sectional_trace_bounds (secMat)

variable {n : ℕ}

noncomputable def shift (R : Tensor n) (b c : ℝ) : Tensor n :=
  R + b • kn R + c • round n

lemma ric_shift (R : Tensor n) (b c : ℝ) (i j : Fin n) :
    ric (shift R b c) i j = (1+((n : ℝ)-2)*b)*ric R i j +
      (b*scal R+((n : ℝ)-1)*c)*(if i=j then 1 else 0) := by
  simp only [shift, ric_add, ric_smul, ric_kn, ric_round]
  ring

lemma secMat_add (R S : Tensor n) (v : Fin n → ℝ) (i j : Fin n) :
    secMat (R+S) v i j = secMat R v i j + secMat S v i j := by
  simp [secMat, add_mul, Finset.sum_add_distrib]

lemma secMat_smul (c : ℝ) (R : Tensor n) (v : Fin n → ℝ) (i j : Fin n) :
    secMat (c • R) v i j = c*secMat R v i j := by
  simp [secMat, Finset.mul_sum, mul_assoc]

lemma secMat_round (v : Fin n → ℝ) (i j : Fin n) :
    secMat (round n) v i j = (∑ k, v k*v k)*(if i=j then 1 else 0)-v i*v j := by
  simp [secMat, SphereFlow__PIC2__shifted_cone_step.round, sub_mul, mul_sub, Finset.sum_ite_irrel, Finset.sum_sub_distrib, mul_ite, ite_mul,
    Finset.sum_mul, mul_comm]

lemma secMat_kn {R : Tensor n} (hR : Alg R) (v : Fin n → ℝ) (i j : Fin n) :
    secMat (kn R) v i j = qform (ric R) v*(if i=j then 1 else 0) -
      (∑ k, ric R j k*v k)*v i - (∑ k, ric R i k*v k)*v j +
      ric R i j*(∑ k, v k*v k) := by
  simp [secMat, kn, kulkarni, qform, add_mul, sub_mul, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, mul_ite, ite_mul, Finset.sum_ite_irrel,
    Finset.sum_mul, Finset.mul_sum, ric_symmetric hR, mul_comm, mul_left_comm,
    mul_assoc]

lemma secMat_shift {R : Tensor n} (hR : Alg R) (b c : ℝ) {v : Fin n → ℝ}
    (hv : ∑ i, v i*v i = 1) {lam : ℝ} (he : qform (ric R) v = lam)
    (hev : ∀ i, (∑ j, ric R i j*v j) = lam*v i) (i j : Fin n) :
    secMat (shift R b c) v i j = secMat R v i j + b*ric R i j +
      (b*lam+c)*(if i=j then 1 else 0) - (2*b*lam+c)*v i*v j := by
  simp only [shift, secMat_add, secMat_smul, secMat_kn hR, secMat_round, hv, he, hev]
  ring

lemma qform_ric_Q {R : Tensor n} (hR : Alg R) (v : Fin n → ℝ) :
    qform (ric (Q R)) v = 2*pairing (secMat R v) (ric R) := by
  simp only [qform, ric_Q hR, pairing, secMat, Finset.mul_sum, Finset.sum_mul]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext p; arg 2; ext i; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma alg_shift {R : Tensor n} (hR : Alg R) (b c : ℝ) : Alg (shift R b c) :=
  (hR.add ((alg_kn hR).smul b)).add (alg_round.smul c)

lemma scalar_Q_shift {R : Tensor n} (hR : Alg R) (b c : ℝ) :
    scal (Q (shift R b c)) = 2*((1+((n : ℝ)-2)*b)^2*(∑ i, ∑ j, (ric R i j)^2)+
      2*(1+((n : ℝ)-2)*b)*(b*scal R+((n : ℝ)-1)*c)*scal R+
      (n : ℝ)*(b*scal R+((n : ℝ)-1)*c)^2) := by
  rw [scal_Q (alg_shift hR b c)]
  simp only [ric_shift]
  rw [squares_affine (ric R)]
  rfl

lemma ricci_Q_shift {R : Tensor n} (hR : Alg R) (b c : ℝ) {v : Fin n → ℝ}
    (hv : ∑ i, v i*v i = 1) {lam : ℝ} (he : qform (ric R) v = lam)
    (hev : ∀ i, (∑ j, ric R i j*v j) = lam*v i) :
    qform (ric (Q (shift R b c))) v =
      2*((1+((n : ℝ)-2)*b)*pairing (secMat R v) (ric R)+
        (b*scal R+((n : ℝ)-1)*c)*lam+
        b*(1+((n : ℝ)-2)*b)*(∑ i, ∑ j, (ric R i j)^2)+
        b*(b*scal R+((n : ℝ)-1)*c)*scal R+
        (b*lam+c)*((1+((n : ℝ)-2)*b)*scal R+
          (n : ℝ)*(b*scal R+((n : ℝ)-1)*c))-
        (2*b*lam+c)*((1+((n : ℝ)-2)*b)*lam+(b*scal R+((n : ℝ)-1)*c))) := by
  rw [qform_ric_Q (alg_shift hR b c)]
  have hM : (secMat (shift R b c) v : Matrix (Fin n) (Fin n) ℝ) = Matrix.of (secMat R v) + b • Matrix.of (ric R) +
      (b*lam+c) • (1 : Matrix (Fin n) (Fin n) ℝ) -
      (2*b*lam+c) • Matrix.of (fun i j => v i*v j) := by
    ext i j
    simpa [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
      Matrix.one_apply, smul_eq_mul, mul_assoc] using secMat_shift hR b c hv he hev i j
  have hH : (ric (shift R b c) : Matrix (Fin n) (Fin n) ℝ) = (1+((n : ℝ)-2)*b) • Matrix.of (ric R) +
      (b*scal R+((n : ℝ)-1)*c) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    exact ric_shift R b c i j
  rw [hM, hH]
  simp only [pairing_add_left, pairing_sub_left, pairing_smul_left]
  simp only [pairing_add_right, pairing_smul_right]
  have hof (f : Fin n → Fin n → ℝ) : Matrix.of f = f := rfl
  simp only [hof]
  simp only [pairing_one_left, pairing_one_right]
  simp only [pairing_outer, pairing_self, secMat_trace, he, hv, ← scal_eq_trace,
    Matrix.one_apply_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  ring

end Submission.Obl.SphereFlow__PIC2__bw_ricci_boundary_gain
