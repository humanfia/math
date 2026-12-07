import Submission.Obl.SphereFlow__PIC2__bw_pic2_defect_gain.Shift
import Submission.Obl.SphereFlow__PIC2__strict_pic2_margin.Basic

open scoped BigOperators

namespace Submission.Obl.SphereFlow__PIC2__bw_pic2_defect_gain

open Submission.Obl.SphereFlow__PIC2__shifted_cone_step
open Submission.Obl.SphereFlow__PIC2__bw_deformation_inverse
open Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder (form form_apply form_first form_last form_cyclic)
open Submission.Obl.SphereFlow__PIC2__strict_pic2_margin (test Frame IsFrame)

variable {n : ℕ}

noncomputable def tpair (R : Tensor n) (A B : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, R i j k l * A i j * B k l

noncomputable def outer (u v : Fin n → ℝ) (i j : Fin n) : ℝ := u i * v j

lemma tpair_outer (R : Tensor n) (u v w z : Fin n → ℝ) :
    tpair R (outer u v) (outer w z) = form R u v w z := by
  simp only [tpair, outer, form_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

lemma tpair_add_left (R : Tensor n) (A B C : Fin n → Fin n → ℝ) :
    tpair R (A + B) C = tpair R A C + tpair R B C := by
  simp [tpair, mul_add, add_mul, Finset.sum_add_distrib]

lemma tpair_add_right (R : Tensor n) (A B C : Fin n → Fin n → ℝ) :
    tpair R A (B + C) = tpair R A B + tpair R A C := by
  simp [tpair, mul_add, Finset.sum_add_distrib]

lemma tpair_smul_left (R : Tensor n) (c : ℝ) (A B : Fin n → Fin n → ℝ) :
    tpair R (c • A) B = c * tpair R A B := by
  simp only [tpair, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

lemma tpair_smul_right (R : Tensor n) (c : ℝ) (A B : Fin n → Fin n → ℝ) :
    tpair R A (c • B) = c * tpair R A B := by
  simp only [tpair, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

lemma form_pair {R : Tensor n} (hR : Alg R) (u v w z : Fin n → ℝ) :
    form R u v w z = form R w z u v := by
  simp only [form_apply]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext k; arg 2; ext i; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hR.2.1 i j k l]
  ring

lemma test_nonneg_of_operator {R : Tensor n} (hR : Alg R)
    (hpos : ∀ A : Fin n → Fin n → ℝ, 0 ≤ tpair R A A)
    (e : Frame n) (x y : ℝ) : 0 ≤ test R e x y := by
  let A := outer (e 0) (e 2) + (-x * y) • outer (e 1) (e 3)
  let B := x • outer (e 0) (e 3) + y • outer (e 1) (e 2)
  have h := add_nonneg (hpos A) (hpos B)
  simp only [A, B, tpair_add_left, tpair_add_right, tpair_smul_left,
    tpair_smul_right, tpair_outer] at h
  rw [form_pair hR (e 1) (e 3) (e 0) (e 2),
    form_pair hR (e 1) (e 2) (e 0) (e 3)] at h
  have hc := form_cyclic hR (e 0) (e 1) (e 2) (e 3)
  rw [form_pair hR (e 1) (e 2) (e 0) (e 3), form_first hR (e 2) (e 0)] at hc
  unfold test
  have hc' := congrArg (fun t : ℝ => x * y * t) hc
  nlinarith only [h, hc']

lemma test_add (R S : Tensor n) (e : Frame n) (x y : ℝ) :
    test (R + S) e x y = test R e x y + test S e x y := by
  simp only [test, SphereFlow__PIC2__shifted_pinching_remainder.form_add]
  ring

lemma test_smul (c : ℝ) (R : Tensor n) (e : Frame n) (x y : ℝ) :
    test (c • R) e x y = c * test R e x y := by
  simp only [test, SphereFlow__PIC2__shifted_pinching_remainder.form_smul]
  ring

lemma test_round_pos {e : Frame n} (he : IsFrame e) (x y : ℝ) :
    0 < test (round n) e x y := by
  unfold IsFrame at he
  change 0 < test (SphereFlow__PIC2__shifted_pinching_remainder.round n) e x y
  simp only [test, SphereFlow__PIC2__shifted_pinching_remainder.form_round, he]
  norm_num
  positivity

end Submission.Obl.SphereFlow__PIC2__bw_pic2_defect_gain
