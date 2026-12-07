import Mathlib

namespace Submission.Obl.SphereFlow__PIC2__bw_cone_geometry

noncomputable def bwB (s : ℝ) : ℝ := if s ≤ 1 / 2 then s else 1 / 2

noncomputable def bwA (n : ℕ) (s : ℝ) : ℝ :=
  if s ≤ 1 / 2 then (2 * s + (n - 2 : ℝ) * s ^ 2) /
    (2 * (1 + (n - 2 : ℝ) * s ^ 2)) else s

noncomputable def bwP (n : ℕ) (s : ℝ) : ℝ :=
  if s ≤ 1 / 2 then 1 - 1 / (1 + (n - 2 : ℝ) * s ^ 2)
  else 1 - 4 / ((n - 2 : ℝ) + 8 * s)

variable {n : ℕ}

lemma dimension_pos (hn : 4 ≤ n) : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)

lemma dimension_sub_two_pos (hn : 4 ≤ n) : (0 : ℝ) < n - 2 := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

lemma bw_den_pos (hn : 4 ≤ n) (s : ℝ) : 0 < 1 + (n - 2 : ℝ) * s ^ 2 := by
  nlinarith [mul_nonneg (dimension_sub_two_pos hn).le (sq_nonneg s)]

lemma bwB_zero : bwB 0 = 0 := by norm_num [bwB]
lemma bwA_zero (n : ℕ) : bwA n 0 = 0 := by norm_num [bwA]
lemma bwP_zero (n : ℕ) : bwP n 0 = 0 := by norm_num [bwP]

lemma bwB_pos {s : ℝ} (hs : 0 < s) : 0 < bwB s := by
  unfold bwB
  split_ifs <;> positivity

lemma bwA_pos (hn : 4 ≤ n) {s : ℝ} (hs : 0 < s) : 0 < bwA n s := by
  unfold bwA
  split_ifs
  · exact div_pos (add_pos_of_pos_of_nonneg (by positivity)
      (mul_nonneg (dimension_sub_two_pos hn).le (sq_nonneg s)))
      (mul_pos (by norm_num) (bw_den_pos hn s))
  · exact hs

lemma bwB_le_bwA (hn : 4 ≤ n) {s : ℝ} (hs : 0 ≤ s) : bwB s ≤ bwA n s := by
  unfold bwB bwA
  split_ifs with hs'
  · apply (le_div_iff₀ (mul_pos (by norm_num) (bw_den_pos hn s))).2
    have h : 0 ≤ (n - 2 : ℝ) * s ^ 2 * (1 - 2 * s) :=
      mul_nonneg (mul_nonneg (dimension_sub_two_pos hn).le (sq_nonneg s)) (by linarith)
    nlinarith
  · linarith

lemma bwP_nonneg (hn : 4 ≤ n) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ bwP n s := by
  unfold bwP
  split_ifs with hs'
  · have h : 1 ≤ 1 + (n - 2 : ℝ) * s ^ 2 := by
      nlinarith [mul_nonneg (dimension_sub_two_pos hn).le (sq_nonneg s)]
    have h' : 1 / (1 + (n - 2 : ℝ) * s ^ 2) ≤ 1 :=
      (div_le_one (bw_den_pos hn s)).2 h
    linarith
  · have hden : 0 < (n - 2 : ℝ) + 8 * s := by
      have := dimension_sub_two_pos hn
      linarith
    have h' : 4 / ((n - 2 : ℝ) + 8 * s) ≤ 1 :=
      (div_le_one hden).2 (by have := dimension_sub_two_pos hn; linarith)
    linarith

lemma bwP_lt_one (hn : 4 ≤ n) {s : ℝ} (hs : 0 ≤ s) : bwP n s < 1 := by
  unfold bwP
  split_ifs with hs'
  · have := div_pos (show (0 : ℝ) < 1 by norm_num) (bw_den_pos hn s)
    linarith
  · have hden : 0 < (n - 2 : ℝ) + 8 * s := by
      have := dimension_sub_two_pos hn
      linarith
    have := div_pos (show (0 : ℝ) < 4 by norm_num) hden
    linarith

lemma bw_scalar_factor_pos (hn : 4 ≤ n) {s : ℝ} (hs : 0 < s) :
    0 < 1 + 2 * (n - 1 : ℝ) * bwA n s := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have ha := bwA_pos hn hs
  have hn₁ : (0 : ℝ) < n - 1 := by linarith
  positivity

lemma bw_ricci_factor_pos (hn : 4 ≤ n) {s : ℝ} (hs : 0 < s) :
    0 < 1 + (n - 2 : ℝ) * bwB s := by
  have hn' := dimension_sub_two_pos hn
  have hb := bwB_pos hs
  positivity

lemma continuous_bwB : Continuous bwB := by
  have h : bwB = fun s : ℝ => min s (1 / 2) := by
    funext s
    simp only [bwB, min_def]
  rw [h]
  exact continuous_id.min continuous_const

lemma continuous_bwA (hn : 4 ≤ n) : Continuous (bwA n) := by
  unfold bwA
  apply Continuous.if_le
  · apply Continuous.div₀
    · fun_prop
    · fun_prop
    · intro s
      exact ne_of_gt (mul_pos (by norm_num) (bw_den_pos hn s))
  · exact continuous_id
  · exact continuous_id
  · exact continuous_const
  · intro s hs
    change s = 1 / 2 at hs
    subst s
    apply (div_eq_iff (ne_of_gt (mul_pos (by norm_num) (bw_den_pos hn (1 / 2))))).2
    ring

lemma continuous_bwP (hn : 4 ≤ n) : Continuous (bwP n) := by
  unfold bwP
  apply continuous_if_le continuous_id continuous_const
  · apply Continuous.continuousOn
    apply Continuous.fun_sub continuous_const
    apply Continuous.div₀ continuous_const
    · fun_prop
    · intro s
      exact ne_of_gt (bw_den_pos hn s)
  · apply ContinuousOn.fun_sub continuousOn_const
    apply ContinuousOn.div₀ continuousOn_const
    · fun_prop
    · intro s hs
      have hs' : (1 : ℝ) / 2 ≤ s := hs
      have hn' := dimension_sub_two_pos hn
      exact ne_of_gt (by linarith : 0 < (n - 2 : ℝ) + 8 * s)
  · intro s hs
    change s = 1 / 2 at hs
    subst s
    have hd₁ := ne_of_gt (bw_den_pos hn (1 / 2))
    have hd₂ : (n - 2 : ℝ) + 8 * (1 / 2 : ℝ) ≠ 0 := by
      have := dimension_sub_two_pos hn
      linarith
    apply congrArg (fun t : ℝ => 1 - t)
    apply (div_eq_div_iff hd₁ hd₂).2
    ring

end Submission.Obl.SphereFlow__PIC2__bw_cone_geometry
