import Submission.Lib.CliffordRanges

/-! # An interior negative radial derivative in the Gaussian window -/

open Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordTriangle.Triangle
open Submission.Lib.CliffordWindow
open Submission.Lib.CliffordRanges

set_option autoImplicit false
namespace Submission.Obl.Clifford__triangleGaussianKernel

private def sample : Box :=
  (enclose ⟨980000000000000,0,0⟩ ⟨500000000000000,0,0⟩).a

set_option maxHeartbeats 2000000 in
private theorem sample_negative : sample.p + sample.e < sample.n := by
  decide +kernel

private theorem below_zero {a : Box} {x : ℝ} (h : a.Has x) (hn : a.p + a.e < a.n) :
    x < 0 := by
  have hi := (abs_le.mp (Box.scaled.mp h)).2
  have hl : (a.p : ℝ) + a.e < a.n := by exact_mod_cast hn
  exact neg_of_mul_neg_left (by linarith : x * K < 0) K_real.le

/-- At t = √(8r/(1+7r)) = 49/50 the entire allowed interval for
the scaled radial derivative at z = 1/2 is strictly negative. -/
theorem negative_slope {A : Function2} (hw : Window A) :
    ∃ r z : ℝ, 0 < r ∧ r < 1 ∧ 0 < z ∧ z < 1 ∧ dr (shape A) (r,z) < 0 := by
  have ht : (⟨980000000000000,0,0⟩ : Box).Has (arg (2401/3193)) := by
    have he : arg (2401/3193) = 49/50 := by
      apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num : (0:ℝ) < 49/50)).mpr
      delta Submission.Lib.CliffordWindowBounds.coord
      norm_num
    norm_num [he,Box.Has,Box.mid,Box.rad,K]
  have hz : (⟨500000000000000,0,0⟩ : Box).Has (1/2) := by
    norm_num [Box.Has,Box.mid,Box.rad,K]
  refine ⟨2401/3193,1/2,by norm_num,by norm_num,by norm_num,by norm_num,?_⟩
  have h := (enclose_has hw (by norm_num) (by norm_num) (by norm_num) ht hz).2.1
  change sample.Has _ at h
  exact neg_of_mul_neg_right (below_zero (a := sample) h sample_negative) (by norm_num)

end Submission.Obl.Clifford__triangleGaussianKernel
