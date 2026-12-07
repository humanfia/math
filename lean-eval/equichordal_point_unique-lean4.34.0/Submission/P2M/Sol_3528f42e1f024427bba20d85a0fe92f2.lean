import Submission.P2M.Context_7e2d3acb4d4d477299d9e82c12d121da
import Submission.Theorems.Thm_Geometry_Equichordal_half_integer_transverse_factor_bound
import Submission.Definitions.Def_Geometry_Equichordal_FanCharacteristics
import Mathlib.Tactic
                                                                             
                                                              
                     

open Geometry.Equichordal

theorem _root_.P2M_Sol_3528f42e1f024427bba20d85a0fe92f2.solution (b : ℝ) (hb : 0 < b) (hb1 : b < 1 / 2) :
    let μ := (1 - 2 * b) / (1 + 2 * b)
    let ν := μ * ((3 - 2 * b) / (3 + 2 * b))
    0 < μ ∧ μ < 1 ∧ μ ^ 2 < ν ∧ ν < 1 ∧
      (∀ k : ℤ, μ * ‖fanSlopeTransfer (b : ℂ) (fanHalfCenter k)‖ =
        fanAxialMultiplier b k) ∧
      ∀ k : ℤ, Even k → ν ≤ fanAxialMultiplier b k := by
  let μ := (1 - 2 * b) / (1 + 2 * b)
  let ν := μ * ((3 - 2 * b) / (3 + 2 * b))
  change 0 < μ ∧ μ < 1 ∧ μ ^ 2 < ν ∧ ν < 1 ∧ _
  have hd : 0 < 1 + 2 * b := by linarith
  have hd3 : 0 < 3 + 2 * b := by linarith
  have hμ : 0 < μ := div_pos (by linarith) hd
  have hμ1 : μ < 1 := (div_lt_one hd).2 (by linarith)
  have hr : μ < (3 - 2 * b) / (3 + 2 * b) := by
    apply (div_lt_div_iff₀ hd hd3).2
    nlinarith
  have hr1 : (3 - 2 * b) / (3 + 2 * b) < 1 :=
    (div_lt_one hd3).2 (by linarith)
  have hν : μ ^ 2 < ν := by
    simpa only [pow_two] using mul_lt_mul_of_pos_left hr hμ
  have hνμ : ν < μ := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left hr1 hμ
  have hf := (half_integer_transverse_factor_bound b hb hb1).2.2
  refine ⟨hμ, hμ1, hν, hνμ.trans hμ1, ?_, ?_⟩
  · intro k
    have hratio : 0 ≤ (-1 / 2 + (k : ℝ) - b) / (-1 / 2 + (k : ℝ) + b) := by
      have hp := (hf k).1
      exact (pos_of_mul_pos_right hp hμ.le).le
    have heq : fanSlopeTransfer (b : ℂ) (fanHalfCenter k) =
        (((-1 / 2 + (k : ℝ) - b) / (-1 / 2 + (k : ℝ) + b) : ℝ) : ℂ) := by
      simp [fanSlopeTransfer, fanHalfCenter]
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hratio]
    rfl
  · intro k hk
    let x : ℝ := -1 / 2 + k
    change ν ≤ μ * ((x - b) / (x + b))
    by_cases hkpos : 0 < k
    · have hk2 : (2 : ℝ) ≤ k := by
        obtain ⟨j, hj⟩ := hk
        have : 2 ≤ k := by omega
        exact_mod_cast this
      have hx : 3 / 2 ≤ x := by dsimp [x]; linarith
      have hxb : 0 < x + b := by linarith
      apply mul_le_mul_of_nonneg_left _ hμ.le
      apply (div_le_div_iff₀ hd3 hxb).2
      nlinarith [mul_nonneg hb.le (show 0 ≤ x - 3 / 2 by linarith)]
    · have hk0 : (k : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_gt hkpos)
      have hx : x ≤ -1 / 2 := by dsimp [x]; linarith
      have hxb : x + b < 0 := by linarith
      have hrx : 1 ≤ (x - b) / (x + b) :=
        (le_div_iff_of_neg hxb).2 (by linarith)
      exact hνμ.le.trans (by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hrx hμ.le)

