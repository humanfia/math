import Submission.Obl.SphereFlow__PIC2__bw_ricci_boundary_gain.Matrix
import Submission.Obl.SphereFlow__PIC2__bw_ricci_boundary_gain.Contraction
import Submission.Obl.SphereFlow__PIC2__strict_pic2_margin.Ricci
import Submission.Obl.SphereFlow__PIC2__nonneg_sectional_trace_bounds
import Submission.Obl.constant_curvature_sphere.AlgebraicCurvature

namespace Submission.Obl.SphereFlow__PIC2__bw_ricci_boundary_gain

open scoped BigOperators
open Submission.Obl.SphereFlow__PIC2__shifted_cone_step
open Submission.Obl.SphereFlow__PIC2__bw_deformation_inverse
open Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder (form form_apply form_first form_last form_cyclic)
open Submission.Obl.SphereFlow__PIC2__strict_pic2_margin (PIC sectional_nonneg ricForm_nonneg)
open Submission.Obl.SphereFlow__PIC2__nonneg_sectional_trace_bounds (secMat)

variable {n : ℕ}

lemma secMat_symmetric {R : Tensor n} (hR : Alg R) (v : Fin n → ℝ) (i j : Fin n) :
    secMat R v i j = secMat R v j i := by
  unfold secMat
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [hR.2.1 b i a j]
  ring

lemma qform_secMat (R : Tensor n) (v w : Fin n → ℝ) :
    qform (secMat R v) w = form R v w v w := by
  rw [form_apply]
  exact (Submission.Obl.SphereFlow__PIC2__nonneg_sectional_trace_bounds.Q_eq_qf_secMat R v w).symm

lemma secMat_psd (hn : 4 ≤ n) {R : Tensor n} (hR : PIC R) (v : Fin n → ℝ) :
    Matrix.PosSemidef (secMat R v) := by
  apply posSemidef_of_qform (secMat_symmetric hR.1 v)
  intro w
  rw [qform_secMat]
  exact sectional_nonneg hn hR v w

lemma secMat_trace (R : Tensor n) (v : Fin n → ℝ) :
    (∑ i, secMat R v i i) = qform (ric R) v :=
  Submission.Obl.SphereFlow__PIC2__nonneg_sectional_trace_bounds.trace_secMat R v

lemma scalar_pos (hn : 4 ≤ n) {R : Tensor n} (hR : PIC R) (hne : R ≠ 0) :
    0 < scal R := by
  have hric : Matrix.PosSemidef (ric R) :=
    posSemidef_of_qform (ric_symmetric hR.1) (ricForm_nonneg hn hR)
  have ht : 0 ≤ scal R := hric.trace_nonneg
  apply lt_of_le_of_ne ht
  intro hzero
  have hric0 : ric R = 0 := hric.trace_eq_zero_iff.mp hzero.symm
  have hsec0 (v w : Fin n → ℝ) : form R v w v w = 0 := by
    have htr : Matrix.trace (secMat R v) = 0 := by
      change (∑ i, secMat R v i i) = 0
      rw [secMat_trace, hric0]
      simp [qform]
    have hM : secMat R v = 0 := (secMat_psd hn hR v).trace_eq_zero_iff.mp htr
    rw [← qform_secMat, hM]
    simp [qform]
  have hform : form R = 0 :=
    Submission.Obl.constant_curvature_sphere.curvature_eq_zero_of_sectional_zero
      (form R) (form_first hR.1) (form_last hR.1) (form_cyclic hR.1)
      (fun v w => by rw [form_last hR.1, hsec0]; ring)
  apply hne
  ext i j k l
  have h := congrArg (fun F => F (Pi.single i 1) (Pi.single j 1)
    (Pi.single k 1) (Pi.single l 1)) hform
  simpa [form_apply, Pi.single_apply, mul_ite, ite_mul] using h

end Submission.Obl.SphereFlow__PIC2__bw_ricci_boundary_gain
