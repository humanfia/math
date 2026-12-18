import Submission.Obl.Clifford__trialGrowth.Repair.Tube
import Submission.Obl.Clifford__trialGrowth.Repair.Result
import Submission.Obl.Clifford__trialGrowth.Repair.Levels.L190
import Submission.Obl.Clifford__trialGrowth.Repair.Levels.L240

/-! ## Growth of the compatible polynomial on the complex triangle -/
open Submission.Lib.CliffordEllipse.Ellipse
set_option autoImplicit false
namespace Submission.Obl.Clifford__trialGrowth.Repair.High

set_option exponentiation.threshold 1024 in
set_option maxHeartbeats 4000000 in
theorem tube_bound :
    ∃ P, Growth 300 P ∧ Continues P G ∧ ∀ p ∈ tube (7/20), ‖P p‖ ≤ 10 := by
  have h0 := start (L := Rounded.input) Level0.tested
  have h2 := nextLevel (N := 481/100) h0 Level2.estimate (by decide) (by norm_num) (by norm_num)
  have h4 := nextLevel (N := 573/100) h2 Level4.estimate (by decide) (by norm_num) (by norm_num)
  have h7 := nextLevel (N := 651/100) h4 Level7.estimate (by decide) (by norm_num) (by norm_num)
  have h10 := nextLevel (N := 347/50) h7 Level10.estimate (by decide) (by norm_num) (by norm_num)
  have h13 := nextLevel (N := 179/25) h10 Level13.estimate (by decide) (by norm_num) (by norm_num)
  have h19 := nextLevel (N := 371/50) h13 Level19.estimate (by decide) (by norm_num) (by norm_num)
  have h28 := nextLevel (N := 763/100) h19 Level28.estimate (by decide) (by norm_num) (by norm_num)
  have h36 := nextLevel (N := 767/100) h28 Level36.estimate (by decide) (by norm_num) (by norm_num)
  have h48 := nextLevel (N := 193/25) h36 Level48.estimate (by decide) (by norm_num) (by norm_num)
  have h64 := nextLevel (N := 777/100) h48 Level64.estimate (by decide) (by norm_num) (by norm_num)
  have h88 := nextLevel (N := 803/100) h64 Level88.estimate (by decide) (by norm_num) (by norm_num)
  have h116 := nextLevel (N := 821/100) h88 Level116.estimate (by decide) (by norm_num) (by norm_num)
  have h150 := nextLevel (N := 839/100) h116 Level150.estimate (by decide) (by norm_num) (by norm_num)
  have h190 := nextLevel (N := 171/20) h150 Level190.estimate (by decide) (by norm_num) (by norm_num)
  have h240 := nextLevel (N := 223/25) h190 Level240.estimate (by decide) (by norm_num) (by norm_num)
  refine step (δ := 4/10^70) h240 degree_G ?_ (by decide) (by positivity) (by norm_num)
  intro s hs x hx
  have h := change_bound 0 0 s x hs hx
  rw [Nat.add_zero,pow_zero,one_mul] at h
  exact h

end Submission.Obl.Clifford__trialGrowth.Repair.High
