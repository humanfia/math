import Submission.Obl.SphereFlow__PIC2__bw_deform_algebra
import Submission.Obl.SphereFlow__PIC2__strict_pic2_margin
import Submission.Obl.SphereFlow__PIC2__nonneg_sectional_trace_bounds

namespace Submission.Obl.SphereFlow__PIC2__bw_cone_capture

open scoped BigOperators
open Submission.Obl.SphereFlow__PIC2__shifted_cone_step
open Submission.Obl.SphereFlow__PIC2__bw_deformation_inverse
open Submission.Obl.SphereFlow__PIC2__bw_deform_algebra
open Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder
  (Vec form form_apply form_add form_smul form_round dot dot_apply dot_self_nonneg)
open Submission.Obl.SphereFlow__PIC2__strict_pic2_margin
  (Frame IsFrame PIC test test_sub_round round_test_le_four)
open Submission.Obl.SphereFlow__PIC2__nonneg_sectional_trace_bounds
  (qf qf_le_trace trace_nonneg)

variable {n : ℕ}

noncomputable def bil (H : Fin n → Fin n → ℝ) (u v : Vec n) : ℝ :=
  ∑ i, ∑ j, H i j * u i * v j

lemma form_kulkarni (H : Fin n → Fin n → ℝ) (u v w z : Vec n) :
    form (kulkarni H) u v w z =
      bil H u w * dot v z - bil H u z * dot v w -
      bil H v w * dot u z + bil H v z * dot u w := by
  have h1 : (∑ i, ∑ j, ∑ k, ∑ l,
      H i k * (if j = l then (1 : ℝ) else 0) * u i * v j * w k * z l) =
      bil H u w * dot v z := by
    simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    simp only [bil, dot_apply, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have h2 : (∑ i, ∑ j, ∑ k, ∑ l,
      H i l * (if j = k then (1 : ℝ) else 0) * u i * v j * w k * z l) =
      bil H u z * dot v w := by
    simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp only [bil, dot_apply, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have h3 : (∑ i, ∑ j, ∑ k, ∑ l,
      H j k * (if i = l then (1 : ℝ) else 0) * u i * v j * w k * z l) =
      bil H v w * dot u z := by
    simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    simp only [bil, dot_apply]
    rw [mul_comm, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have h4 : (∑ i, ∑ j, ∑ k, ∑ l,
      H j l * (if i = k then (1 : ℝ) else 0) * u i * v j * w k * z l) =
      bil H v z * dot u w := by
    simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp only [bil, dot_apply]
    rw [mul_comm, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    ring
  simp only [form_apply, kulkarni, sub_mul, add_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, h1, h2, h3, h4]

lemma test_kn (R : Tensor n) {e : Frame n} (he : IsFrame e) (a b : ℝ) :
    test (kn R) e a b =
      (qf (ric R) (e 0) + qf (ric R) (e 2)) +
      a^2 * (qf (ric R) (e 0) + qf (ric R) (e 3)) +
      b^2 * (qf (ric R) (e 1) + qf (ric R) (e 2)) +
      a^2*b^2 * (qf (ric R) (e 1) + qf (ric R) (e 3)) := by
  unfold IsFrame at he
  simp only [test, kn, form_kulkarni, he]
  norm_num [bil, qf]

lemma test_kn_bounds (R : Tensor n) (hR : ∀ v, 0 ≤ qf (ric R) v)
    {e : Frame n} (he : IsFrame e) {a b : ℝ}
    (ha : a ∈ Set.Icc (-1 : ℝ) 1) (hb : b ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ test (kn R) e a b ∧ test (kn R) e a b ≤ 8 * scal R := by
  have hq (i : Fin 4) : qf (ric R) (e i) ≤ scal R := by
    have h := qf_le_trace _ hR (e i)
    have hi : (∑ j, e i j * e i j) = 1 := by simpa [dot_apply] using he i i
    simpa only [hi, one_mul, ← scal_eq_trace] using h
  have ha2 : a^2 ≤ 1 := by nlinarith [ha.1, ha.2]
  have hb2 : b^2 ≤ 1 := by nlinarith [hb.1, hb.2]
  have hab : a^2*b^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr ha2) (sq_nonneg b)]
  have hpair (i j : Fin 4) : 0 ≤ qf (ric R) (e i) + qf (ric R) (e j) :=
    add_nonneg (hR _) (hR _)
  rw [test_kn R he]
  constructor
  · exact add_nonneg (add_nonneg (add_nonneg (hpair 0 2)
      (mul_nonneg (sq_nonneg a) (hpair 0 3)))
      (mul_nonneg (sq_nonneg b) (hpair 1 2)))
      (mul_nonneg (mul_nonneg (sq_nonneg a) (sq_nonneg b)) (hpair 1 3))
  · have h1 := mul_le_of_le_one_left (hpair 0 3) ha2
    have h2 := mul_le_of_le_one_left (hpair 1 2) hb2
    have h3 := mul_le_of_le_one_left (hpair 1 3) hab
    linarith [hq 0, hq 1, hq 2, hq 3]

lemma test_deformation (a b : ℝ) (R : Tensor n) {e : Frame n} (he : IsFrame e)
    (x y : ℝ) :
    test (deformation a b R) e x y = test R e x y + b * test (kn R) e x y +
      (2 * (a - b) / (n : ℝ)) * scal R * (1 + x^2 + y^2 + x^2*y^2) := by
  unfold IsFrame at he
  have hf (u v w z : Vec n) : form (round n) u v w z =
      dot u w * dot v z - dot u z * dot v w := form_round u v w z
  simp only [deformation, test, form_add, form_smul, hf, he]
  norm_num
  ring

lemma qf_deformation (a b : ℝ) (R : Tensor n) (v : Vec n) :
    qf (ric (deformation a b R)) v =
      (1 + ((n : ℝ) - 2) * b) * qf (ric R) v +
      (b + 2 * ((n : ℝ) - 1) * (a - b) / (n : ℝ)) * scal R * dot v v := by
  classical
  simp only [qf, ric_deformation, add_mul, Finset.sum_add_distrib,
    mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, dot_apply, Finset.mul_sum]
  simp only [mul_assoc]

end Submission.Obl.SphereFlow__PIC2__bw_cone_capture
