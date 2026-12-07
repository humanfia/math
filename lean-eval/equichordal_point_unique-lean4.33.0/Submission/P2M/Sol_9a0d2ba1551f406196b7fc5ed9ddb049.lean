import Submission.P2M.Context_c4ff9d362e5d498f862ca90d326952eb
import Mathlib.Tactic
                     

theorem _root_.P2M_Sol_9a0d2ba1551f406196b7fc5ed9ddb049.solution (b : ℝ) (hb : 0 < b) (hb' : b < 1 / 2) :
    let μ := (1 - 2 * b) / (1 + 2 * b)
    let q := μ * ((3 + 2 * b) / (3 - 2 * b))
    0 < q ∧ q < 1 ∧
      ∀ k : ℤ,
        let x : ℝ := -1 / 2 + k
        0 < μ * ((x - b) / (x + b)) ∧
        μ * ((x - b) / (x + b)) ≤ 1 ∧
        (μ * ((x - b) / (x + b)) = 1 ↔ k = 0) ∧
        (k ≠ 0 → μ * ((x - b) / (x + b)) ≤ q) := by
  dsimp only
  let μ := (1 - 2 * b) / (1 + 2 * b)
  let q := μ * ((3 + 2 * b) / (3 - 2 * b))
  change 0 < q ∧ q < 1 ∧ ∀ k : ℤ, _
  have hd : 0 < 1 + 2 * b := by linarith
  have hn : 0 < 1 - 2 * b := by linarith
  have hd3 : 0 < 3 - 2 * b := by linarith
  have hn3 : 0 < 3 + 2 * b := by linarith
  have hμ : 0 < μ := div_pos hn hd
  have hμ1 : μ < 1 := (div_lt_one hd).2 (by linarith)
  have hq : 0 < q := mul_pos hμ (div_pos hn3 hd3)
  have hq1 : q < 1 := by
    dsimp [q, μ]
    rw [← mul_div_assoc, div_lt_one hd3, div_mul_eq_mul_div, div_lt_iff₀ hd]
    nlinarith
  have hμq : μ < q := by
    have hh : 1 < (3 + 2 * b) / (3 - 2 * b) :=
      (one_lt_div hd3).2 (by linarith)
    simpa only [mul_one] using mul_lt_mul_of_pos_left hh hμ
  refine ⟨hq, hq1, ?_⟩
  intro k
  change 0 < μ * _ ∧ μ * _ ≤ 1 ∧ (μ * _ = 1 ↔ k = 0) ∧
    (k ≠ 0 → μ * _ ≤ q)
  by_cases hk : k = 0
  · subst k
    have heq : μ * ((-1 / 2 + (0 : ℤ) - b) / (-1 / 2 + (0 : ℤ) + b)) = 1 := by
      dsimp [μ]
      push_cast
      field_simp [show -1 + 2 * b ≠ 0 by linarith]
      <;> ring
    rw [heq]
    simp
  · let x : ℝ := -1 / 2 + k
    change 0 < μ * ((x - b) / (x + b)) ∧
      μ * ((x - b) / (x + b)) ≤ 1 ∧
      (μ * ((x - b) / (x + b)) = 1 ↔ k = 0) ∧
      (k ≠ 0 → μ * ((x - b) / (x + b)) ≤ q)
    have hbounds : 0 < μ * ((x - b) / (x + b)) ∧
        μ * ((x - b) / (x + b)) ≤ q := by
      by_cases hkpos : 0 < k
      · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
        have hx : 1 / 2 ≤ x := by dsimp [x]; linarith
        have hxb : 0 < x + b := by linarith
        have hxm : 0 < x - b := by linarith
        have hr : (x - b) / (x + b) < 1 := (div_lt_one hxb).2 (by linarith)
        refine ⟨mul_pos hμ (div_pos hxm hxb), ?_⟩
        have ht : μ * ((x - b) / (x + b)) < μ := by
          simpa only [mul_one] using mul_lt_mul_of_pos_left hr hμ
        exact (ht.trans hμq).le
      · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
        have hx : x ≤ -3 / 2 := by dsimp [x]; linarith
        have hxb : x + b < 0 := by linarith
        have hxm : x - b < 0 := by linarith
        have hr : (x - b) / (x + b) ≤ (3 + 2 * b) / (3 - 2 * b) := by
          rw [show (x - b) / (x + b) = (b - x) / (-x - b) by
            apply (div_eq_div_iff hxb.ne (by linarith : -x - b ≠ 0)).2
            ring]
          apply (div_le_div_iff₀ (by linarith : 0 < -x - b) hd3).2
          nlinarith [mul_nonneg hb.le (show 0 ≤ -3 / 2 - x by linarith)]
        exact ⟨mul_pos hμ (div_pos_of_neg_of_neg hxm hxb),
          mul_le_mul_of_nonneg_left hr hμ.le⟩
    have hlt : μ * ((x - b) / (x + b)) < 1 := hbounds.2.trans_lt hq1
    exact ⟨hbounds.1, hlt.le, by simp [hk, hlt.ne], fun _ => hbounds.2⟩

