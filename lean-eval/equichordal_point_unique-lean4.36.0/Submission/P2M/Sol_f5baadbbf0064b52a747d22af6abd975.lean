import Submission.P2M.Context_021b3ff2fd604e06a2ab81d894b54e32
import Submission.Definitions.Def_Geometry_Equichordal_FanWords
import Submission.Theorems.Thm_Geometry_Equichordal_half_integer_transverse_factor_bound
import Mathlib.Tactic
                                                    
                                                                             
                     

open Geometry.Equichordal

theorem _root_.P2M_Sol_f5baadbbf0064b52a747d22af6abd975.solution (b : ℝ) (hb : 0 < b) (hb1 : b < 1 / 2) (k : ℤ) :
    let μ := (1 - 2 * b) / (1 + 2 * b)
    0 < μ ∧ μ < 1 ∧
      1 / 2 - b ≤ ‖fanHalfCenter k - (b : ℂ)‖ ∧
      1 / 2 - b ≤ ‖fanHalfCenter k + (b : ℂ)‖ ∧
      μ * ‖fanSlopeTransfer (b : ℂ) (fanHalfCenter k)‖ ≤ 1 ∧
      ∀ s : Bool, fanHalfCenter (fanNextIndex s k) = (if s then 1 else -1) - fanHalfCenter k := by
  let μ := (1 - 2 * b) / (1 + 2 * b)
  let x : ℝ := -1 / 2 + k
  have hμ : 0 < μ := div_pos (by linarith) (by linarith)
  have hμ1 : μ < 1 := (div_lt_one (by linarith : 0 < 1 + 2*b)).mpr (by linarith)
  have hsep : 1 / 2 - b ≤ |x - b| ∧ 1 / 2 - b ≤ |x + b| := by
    by_cases hk : k ≤ 0
    · have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast hk
      have hx : x ≤ -1/2 := by dsimp [x]; linarith
      rw [abs_of_neg (by linarith : x - b < 0), abs_of_neg (by linarith : x + b < 0)]
      constructor <;> linarith
    · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
      have hx : 1/2 ≤ x := by dsimp [x]; linarith
      rw [abs_of_pos (by linarith : 0 < x - b), abs_of_pos (by linarith : 0 < x + b)]
      constructor <;> linarith
  have hnormm : ‖fanHalfCenter k - (b : ℂ)‖ = |x - b| := by
    rw [show fanHalfCenter k - (b : ℂ) = ((x - b : ℝ) : ℂ) by simp [fanHalfCenter, x]]
    exact Complex.norm_real _
  have hnormp : ‖fanHalfCenter k + (b : ℂ)‖ = |x + b| := by
    rw [show fanHalfCenter k + (b : ℂ) = ((x + b : ℝ) : ℂ) by simp [fanHalfCenter, x]]
    exact Complex.norm_real _
  have hf := (half_integer_transverse_factor_bound b hb hb1).2.2 k
  have hratio : 0 < (x - b) / (x + b) := pos_of_mul_pos_right hf.1 hμ.le
  have hfactor : μ * ‖fanSlopeTransfer (b : ℂ) (fanHalfCenter k)‖ ≤ 1 := by
    rw [show fanSlopeTransfer (b : ℂ) (fanHalfCenter k) =
      (((x - b) / (x + b) : ℝ) : ℂ) by simp [fanSlopeTransfer, fanHalfCenter, x]]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hratio]
    exact hf.2.1
  refine ⟨hμ, hμ1, hnormm ▸ hsep.1, hnormp ▸ hsep.2, hfactor, ?_⟩
  intro s
  cases s <;> simp [fanHalfCenter, fanNextIndex] <;> ring

