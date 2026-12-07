-- Adapted from this LOT tree, o154/x0408 at f8aa8bb, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/LevelSamples.lean.
import Mathlib

open Set Metric

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

/-- Within any allowed range choose a whole closed window of true levels
avoiding the prescribed finite set, before approximating the measurement. -/
theorem window_avoiding_finite {a b : ℝ} (hab : a < b) {old : Set ℝ} (ho : old.Finite) :
    ∃ l r : ℝ, l < r ∧ Icc l r ⊆ Ioo a b \ old := by
  obtain ⟨x,hx,hnot⟩ := (Ioo_infinite hab).exists_notMem_finite ho
  have openSet : IsOpen (Ioo a b \ old) := isOpen_Ioo.sdiff ho.isClosed
  obtain ⟨s,hs,sub⟩ := isOpen_iff.mp openSet x ⟨hx,hnot⟩
  refine ⟨x-s/2,x+s/2,by linarith,fun y hy => sub ?_⟩
  apply mem_ball.mpr
  rw [Real.dist_eq,abs_lt]
  exact ⟨by linarith [hy.1],by linarith [hy.2]⟩

/-- The error budget is chosen before the exceptional vertex heights of the
fine mesh are known. The resulting regular levels keep twice this error apart. -/
theorem separated_level_bands {a b : ℝ} (hab : a < b) (n : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (bad : Set ℝ), bad.Finite → ∃ t : Fin n → ℝ,
      (∀ i, a < t i-δ ∧ t i+δ < b ∧ t i ∉ bad) ∧
      ∀ i j, i < j → t i + δ < t j - δ := by
  let δ := (b-a)/(5*((n : ℝ)+1))
  have hd : 0 < δ := div_pos (sub_pos.mpr hab) (by positivity)
  have total : (5*((n : ℝ)+1))*δ = b-a := by
    change _ * ((b-a)/_) = _
    field_simp
  refine ⟨δ,hd,fun bad hb => ?_⟩
  let left (i : Fin n) := a + (4 * (i.val : ℝ)+1)*δ
  let right (i : Fin n) := a + (4 * (i.val : ℝ)+2)*δ
  have pick (i : Fin n) := (Ioo_infinite (show left i < right i by
    dsimp [left,right]; linarith)).exists_notMem_finite hb
  choose t bounds avoid using pick
  refine ⟨t,fun i => ⟨?_,?_,avoid i⟩,?_⟩
  · have lo := (bounds i).1
    dsimp [left] at lo
    nlinarith [mul_nonneg (show 0 ≤ (i.val : ℝ) from Nat.cast_nonneg _) hd.le]
  · have hi := (bounds i).2
    dsimp [right] at hi
    have hn : (i.val : ℝ) ≤ n := by exact_mod_cast i.isLt.le
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) hd.le,mul_nonneg (Nat.cast_nonneg n : 0 ≤ (n : ℝ)) hd.le]
  · intro i j hij
    have hi := (bounds i).2
    have hj := (bounds j).1
    have diff : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from hij)
    dsimp [left,right] at hi hj
    nlinarith [mul_nonneg (sub_nonneg.mpr diff) hd.le]

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
