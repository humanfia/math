-- Adapted from o046 x0120 14384ee, WeightBound/Net.lean and WeightBound/Encoding.lean
import Submission.Obl.Clifford__trialWeight.WeightBound.Tables
import Submission.Obl.Clifford__trialWeight.WeightBound.Transfer

/-! ## Integer inequalities for the control points -/
set_option autoImplicit false
namespace Submission.Obl.Clifford__trialWeight.Bezier

abbrev Controls := ℕ → ℕ → ℤ

noncomputable def control (c : Controls) : Net := fun k i => c k i / 2^48

def good (c : Controls) := (List.range 56).all (fun k => (List.range (k+1)).all (fun i =>
  decide (3*2^48 ≤ 5*c k i ∧ |c k i| ≤ 40*2^48) &&
    (decide (k = 55) || decide (5*|c (k+1) (i+1)-c k i| ≤ 16*2^48 ∧
      5*|c (k+1) i-c k i| ≤ 16*2^48))))

theorem bounds {c : Controls} (h : good c) : Certified (control c) := by
  simp only [good,List.all_eq_true,List.mem_range,Bool.and_eq_true,Bool.or_eq_true,
    decide_eq_true_eq] at h
  constructor
  · intro k hk i hi
    rw [control,div_le_div_iff₀ (by norm_num) (by norm_num),mul_comm _ (5:ℝ)]
    exact_mod_cast (h k (by omega) i (by omega)).1.1
  · intro k hk i hi
    rw [control,abs_div,abs_of_pos (by positivity : (0:ℝ)<2^48),div_le_iff₀ (by positivity)]
    exact_mod_cast (h k (by omega) i (by omega)).1.2
  · intro k hk i hi
    have hh := (h k (by omega) i (by omega)).2.resolve_left hk.ne
    simp only [control,← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ)<2^48),
      div_le_div_iff₀ (by positivity : (0:ℝ)<2^48) (by norm_num : (0:ℝ)<5)]
    constructor
    · rw [mul_comm _ (5:ℝ)]
      exact_mod_cast hh.1
    · rw [mul_comm _ (5:ℝ)]
      exact_mod_cast hh.2

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 65536 in
theorem net_ok : Certified (control controls) := by
  apply bounds
  decide +kernel

end Submission.Obl.Clifford__trialWeight.Bezier
