import Submission.Lib.CliffordJetWindow
import Submission.Lib.CliffordTrialSlope.Rows0
import Submission.Lib.CliffordTrialSlope.Rows1
import Submission.Lib.CliffordTrialSlope.Rows2
import Submission.Lib.CliffordTrialSlope.Rows3

open Set
open Submission.Lib.CliffordPacked
open Submission.Lib.CliffordJetWindow
set_option autoImplicit false
namespace Submission.Lib.CliffordTrialSlope.Slope

theorem all_rows (i : ℕ) (hi : i < 16) : test (segment 16 i) := by
  interval_cases i
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15

theorem verified {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    ∃ t : M, ∃ u : Point, t.Has u s ∧ test t := by
  let i := min ⌊16*s⌋₊ 15
  have hi : i < 16 := lt_of_le_of_lt (min_le_right ..) (by decide)
  have h₁ : (i:ℝ) ≤ 16*s :=
    (Nat.cast_le.mpr (min_le_left ..)).trans (Nat.floor_le (mul_nonneg (by norm_num) hs.1))
  have h₂ : 16*s ≤ (i:ℝ)+1 := by
    simp only [i,Nat.cast_min]
    have h := Nat.lt_floor_add_one (16*s)
    have h' : 16*s ≤ (↑(15:ℕ):ℝ)+1 := by norm_num; linarith [hs.2]
    rw [← min_add_add_right]
    exact le_min h.le h'
  let u : Point := ⟨32*s - (2*i+1),0,abs_le.mpr ⟨by linarith,by linarith⟩,by simp⟩
  refine ⟨segment 16 i,u,?_,all_rows i hi⟩
  have h := (Model.frac_has grid u (2*i+1) 0 (by decide : 0 < 32)).add
    ((Model.X_has (g := grid) u (by decide)).mul (Model.frac_has grid u 1 0 (by decide : 0 < 32)))
  dsimp only [u] at h
  push_cast at h
  convert h using 1
  · rfl
  ring

end Submission.Lib.CliffordTrialSlope.Slope
