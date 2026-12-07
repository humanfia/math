import Submission.Obl.SphereFlow__PIC2__bw_ricci_boundary_gain.Deformation

namespace Submission.Obl.SphereFlow__PIC2__bw_ricci_boundary_gain

open scoped BigOperators
open Submission.Obl.SphereFlow__PIC2__shifted_cone_step
open Submission.Obl.SphereFlow__PIC2__bw_deformation_inverse
open Submission.Obl.SphereFlow__PIC2__nonneg_sectional_trace_bounds (secMat)

variable {n : ℕ}

lemma inverse_eq_shift (a b : ℝ) (R : Tensor n) :
    inverse a b R = shift R (-b/(1+((n : ℝ)-2)*b))
      (2*(b/(1+((n : ℝ)-2)*b)-a/(1+2*((n : ℝ)-1)*a))*scal R/(n : ℝ)) := by
  ext i j k l
  simp only [inverse, shift, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma ric_inverse (a b : ℝ) (R : Tensor n) (hn : (n : ℝ) ≠ 0)
    (hu : 1+((n : ℝ)-2)*b ≠ 0) (hk : 1+2*((n : ℝ)-1)*a ≠ 0) (i j : Fin n) :
    ric (inverse a b R) i j = 1/(1+((n : ℝ)-2)*b)*ric R i j +
      (1/(1+2*((n : ℝ)-1)*a)-1/(1+((n : ℝ)-2)*b))*scal R/(n : ℝ)*
        (if i=j then 1 else 0) := by
  rw [inverse_eq_shift, ric_shift]
  field_simp
  ring

lemma scalar_inverse (a b : ℝ) (R : Tensor n) (hn : (n : ℝ) ≠ 0)
    (hu : 1+((n : ℝ)-2)*b ≠ 0) (hk : 1+2*((n : ℝ)-1)*a ≠ 0) :
    scal (inverse a b R) = scal R/(1+2*((n : ℝ)-1)*a) := by
  rw [scal_eq_trace]
  simp only [ric_inverse a b R hn hu hk, ite_true, mul_one, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← scal_eq_trace]
  field_simp
  ring

lemma qform_affine (H : Matrix (Fin n) (Fin n) ℝ) (u d : ℝ) (v : Fin n → ℝ) :
    qform (fun i j => u*H i j+d*(if i=j then 1 else 0)) v =
      u*qform H v+d*(∑ i, v i*v i) := by
  simp [qform, add_mul, mul_add, Finset.sum_add_distrib, mul_ite, ite_mul,
    Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]

lemma qform_inverse (a b : ℝ) (R : Tensor n) (hn : (n : ℝ) ≠ 0)
    (hu : 1+((n : ℝ)-2)*b ≠ 0) (hk : 1+2*((n : ℝ)-1)*a ≠ 0)
    {v : Fin n → ℝ} (hv : ∑ i, v i*v i = 1) :
    qform (ric (inverse a b R)) v = 1/(1+((n : ℝ)-2)*b)*qform (ric R) v +
      (1/(1+2*((n : ℝ)-1)*a)-1/(1+((n : ℝ)-2)*b))*scal R/(n : ℝ) := by
  have hr : ric (inverse a b R) = fun i j => 1/(1+((n : ℝ)-2)*b)*ric R i j +
      (1/(1+2*((n : ℝ)-1)*a)-1/(1+((n : ℝ)-2)*b))*scal R/(n : ℝ)*
        (if i=j then 1 else 0) := funext fun i => funext fun j => ric_inverse a b R hn hu hk i j
  rw [hr, qform_affine (ric R), hv, mul_one]

set_option maxHeartbeats 800000 in
/-- Exact boundary identity. Its three terms separate the sectional pairing, the
strict trace-square estimate, and the scalar parameter contribution. -/
lemma boundary_identity {R : Tensor n} (hR : Alg R) (a b p r : ℝ)
    (hn : (n : ℝ) ≠ 0) (hu : 1+((n : ℝ)-2)*b ≠ 0)
    (hk : 1+2*((n : ℝ)-1)*a ≠ 0) (htr : scal R = (n : ℝ)*r)
    {v : Fin n → ℝ} (hv : ∑ i, v i*v i = 1) (he : qform (ric R) v = p*r)
    (hev : ∀ i, (∑ j, ric R i j*v j) = (p*r)*v i) :
    qform (ric (inverse a b (Q (shift R b (2*(a-b)*r))))) v -
        p*scal (inverse a b (Q (shift R b (2*(a-b)*r))))/(n : ℝ) =
      2*((pairing (secMat R v) (ric R)-(p*r)^2)+
        eta n a b p*((∑ i, ∑ j, (ric R i j)^2)-(n : ℝ)*r^2)+
        (1-p)*(2*a-p-2*b*(1-p))*r^2) := by
  rw [qform_inverse a b _ hn hu hk hv, scalar_inverse a b _ hn hu hk,
    ricci_Q_shift hR _ _ hv he hev, scalar_Q_shift hR, htr]
  unfold eta
  field_simp
  ring

end Submission.Obl.SphereFlow__PIC2__bw_ricci_boundary_gain
