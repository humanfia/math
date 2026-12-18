import Submission.Obl.Clifford__trialWeight.Finish
import Submission.Obl.Clifford__trialWeight.WeightBound.Swap
import Submission.Obl.Clifford__trialWeight.WeightBound.Interpret

/-! # Comparing the normalized area to the Bernstein net
It suffices to approximate the real polar formula on the square. In
particular we never evaluate the jet with a negative radial coordinate.
-/
open Set
open Submission.Lib.CliffordJetWindow (square)
open Submission.Lib.CliffordAngular.Angular (dr dt Function2)
open Submission.Lib.CliffordJetTable (Fits)

namespace Submission.Obl.Clifford__trialWeight
open Bezier

theorem real_error {F : Function2} (hf : Fits F) {s z : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hz : |z| ≤ 1) :
    ‖((Root.polar s (z^2) (F (s,z^2)) (dr F (s,z^2)) (dt F (s,z^2)) : ℝ) : ℂ) -
      surface 55 (control controls) (s,↑(s*z))‖ ≤ 2/10^5 := by
  have h := Direct.table_bound Direct.admissible Direct.actual Direct.base_eq hf hs (square hz)
  have h' := on_strip hs hz
  rw [norm_sub_rev] at h'
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add ?_ h').trans (by norm_num : (19:ℝ)/10^6 + 1/10^6 ≤ 2/10^5))
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact h

theorem area_test : Root.AreaTest := by
  intro hf Q hd hb he p hp z hz
  refine transfer net_ok hd.differentiableOn hb ?_ (interior_subset hp) hz
  intro s y hy hs
  have h₀ := (abs_nonneg _).trans hy
  obtain ⟨t,ht,rfl⟩ : ∃ t, |t| ≤ 1 ∧ s*t = y := by
    rcases h₀.eq_or_lt with h'|h'
    · exact ⟨0,by norm_num,by rw [mul_zero,abs_nonpos_iff.mp (hy.trans h'.ge)]⟩
    refine ⟨y/s,?_,mul_div_cancel₀ _ h'.ne'⟩
    rw [abs_div,abs_of_pos h',div_le_iff₀ h',one_mul]
    exact hy
  rw [Pi.sub_apply,he s t h₀ hs ht]
  exact real_error hf ⟨h₀,hs⟩ ht

end Submission.Obl.Clifford__trialWeight
