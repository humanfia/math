import Submission.Obl.SphereFlow__PIC2__bw_deformation_inverse.Inverse

namespace Submission.Obl.SphereFlow__PIC2__bw_deformation_inverse

open Submission.Obl.SphereFlow__PIC2__shifted_cone_step

noncomputable def paramB (s : ℝ) : ℝ := if s ≤ 1 / 2 then s else 1 / 2

noncomputable def paramA (n : ℕ) (s : ℝ) : ℝ :=
  if s ≤ 1 / 2 then
    (2 * s + ((n : ℝ) - 2) * s ^ 2) / (2 * (1 + ((n : ℝ) - 2) * s ^ 2))
  else s

lemma paramB_pos {s : ℝ} (hs : 0 < s) : 0 < paramB s := by
  unfold paramB
  split_ifs <;> positivity

lemma paramA_pos {n : ℕ} (hn : 4 ≤ n) {s : ℝ} (hs : 0 < s) :
    0 < paramA n s := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn2 : 0 ≤ (n : ℝ) - 2 := by linarith
  unfold paramA
  split_ifs <;> positivity

lemma denomB_pos {n : ℕ} (hn : 4 ≤ n) {s : ℝ} (hs : 0 < s) :
    0 < 1 + ((n : ℝ) - 2) * paramB s := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hb := paramB_pos hs
  have : 0 ≤ ((n : ℝ) - 2) * paramB s := mul_nonneg (by linarith) hb.le
  linarith

lemma denomA_pos {n : ℕ} (hn : 4 ≤ n) {s : ℝ} (hs : 0 < s) :
    0 < 1 + 2 * ((n : ℝ) - 1) * paramA n s := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have ha := paramA_pos hn hs
  have : 0 ≤ 2 * ((n : ℝ) - 1) * paramA n s :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) ha.le
  linarith

lemma continuous_paramB : Continuous paramB := by
  have h : paramB = fun s : ℝ => min s (1 / 2) := by
    funext s
    exact (min_def s (1 / 2)).symm
  rw [h]
  fun_prop

lemma continuous_paramA {n : ℕ} (hn : 4 ≤ n) : Continuous (paramA n) := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn2 : 0 ≤ (n : ℝ) - 2 := by linarith
  have hd (s : ℝ) : 2 * (1 + ((n : ℝ) - 2) * s ^ 2) ≠ 0 := by positivity
  unfold paramA
  refine Continuous.if_le ?_ continuous_id continuous_id continuous_const ?_
  · fun_prop (disch := exact hd _)
  · intro s hs
    rw [hs]
    apply (div_eq_iff (hd (1 / 2))).2
    ring

end Submission.Obl.SphereFlow__PIC2__bw_deformation_inverse
