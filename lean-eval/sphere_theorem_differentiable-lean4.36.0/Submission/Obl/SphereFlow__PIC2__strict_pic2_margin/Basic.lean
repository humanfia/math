import Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder

namespace Submission.Obl.SphereFlow__PIC2__strict_pic2_margin

open Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder
open scoped BigOperators

abbrev Frame (n : ℕ) := Fin 4 → Vec n

def IsFrame {n : ℕ} (e : Frame n) : Prop :=
  ∀ a b, dot (e a) (e b) = if a = b then 1 else 0

noncomputable def test {n : ℕ} (R : Tensor n) (e : Frame n) (a b : ℝ) : ℝ :=
  form R (e 0) (e 2) (e 0) (e 2) +
  a ^ 2 * form R (e 0) (e 3) (e 0) (e 3) +
  b ^ 2 * form R (e 1) (e 2) (e 1) (e 2) +
  a ^ 2 * b ^ 2 * form R (e 1) (e 3) (e 1) (e 3) -
  2 * a * b * form R (e 0) (e 1) (e 2) (e 3)

def PIC {n : ℕ} (R : Tensor n) : Prop := Algebraic R ∧
  ∀ e : Frame n, IsFrame e → ∀ a b : ℝ,
    a ∈ Set.Icc (-1 : ℝ) 1 → b ∈ Set.Icc (-1 : ℝ) 1 → 0 ≤ test R e a b

def StrictPIC {n : ℕ} (R : Tensor n) : Prop := Algebraic R ∧
  ∀ e : Frame n, IsFrame e → ∀ a b : ℝ,
    a ∈ Set.Icc (-1 : ℝ) 1 → b ∈ Set.Icc (-1 : ℝ) 1 → 0 < test R e a b

lemma algebraic_round (n : ℕ) : Algebraic (round n) := by
  classical
  constructor
  · intro i j k l
    simp only [SphereFlow__PIC2__shifted_pinching_remainder.round]
    ring
  constructor
  · intro i j k l
    simp only [SphereFlow__PIC2__shifted_pinching_remainder.round, eq_comm]
    ring
  · intro i j k l
    simp only [SphereFlow__PIC2__shifted_pinching_remainder.round, eq_comm]
    ring

lemma algebraic_sub_round {n : ℕ} {R : Tensor n} (hR : Algebraic R) (μ : ℝ) :
    Algebraic (R - μ • round n) :=
  (space n).sub_mem hR ((space n).smul_mem μ (algebraic_round n))

lemma form_sub {n : ℕ} (R S : Tensor n) (u v w z : Vec n) :
    form (R - S) u v w z = form R u v w z - form S u v w z := by
  simp [form_apply, sub_mul, Finset.sum_sub_distrib]

lemma test_sub_round {n : ℕ} (R : Tensor n) (μ : ℝ) {e : Frame n} (he : IsFrame e)
    (a b : ℝ) :
    test (R - μ • round n) e a b = test R e a b - μ * (1 + a^2 + b^2 + a^2*b^2) := by
  unfold IsFrame at he
  simp only [test, form_sub, form_smul, form_round, he]
  norm_num
  ring

lemma test_zero {n : ℕ} (R : Tensor n) (e : Frame n) :
    test R e 0 0 = form R (e 0) (e 2) (e 0) (e 2) := by simp [test]

lemma round_test_le_four {a b : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1)
    (hb : b ∈ Set.Icc (-1 : ℝ) 1) : 1 + a^2 + b^2 + a^2*b^2 ≤ 4 := by
  have ha2 : a^2 ≤ 1 := by nlinarith [ha.1, ha.2]
  have hb2 : b^2 ≤ 1 := by nlinarith [hb.1, hb.2]
  have hab : a^2*b^2 ≤ 1 := (mul_le_mul ha2 hb2 (sq_nonneg b) (by norm_num)).trans_eq (by norm_num)
  linarith

end Submission.Obl.SphereFlow__PIC2__strict_pic2_margin
