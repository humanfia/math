-- Adapted from o074, x0200 and x0222, 4ee4886, FixedSmooth.lean
import Submission.Lib.CliffordFixed
import Submission.Lib.CliffordTrialChart

/-! # Smoothness of the homogeneous Chebyshev trial -/
open Submission.Lib.CliffordFixed
open Submission.Lib.CliffordTrialChart (pull)
open Submission.Lib.CliffordAngular.Spectral (cheb_smooth)
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordTrialSlope

theorem homogeneous_smooth (n : ℕ) : ContDiff ℝ ∞ (homogeneous n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · exact contDiff_const
    · exact (contDiff_const.mul contDiff_snd).sub (contDiff_fst.pow 2)
    · have he : homogeneous (n+2) = fun p => 2*(2*p.2-p.1^2) * homogeneous (n+1) p -
          p.1^4 * homogeneous n p := by
        funext p
        rw [homogeneous]
      rw [he]
      exact ((contDiff_const.mul ((contDiff_const.mul contDiff_snd).sub
        (contDiff_fst.pow 2))).mul (ih (n+1) (by omega))).sub
        ((contDiff_fst.pow 4).mul (ih n (by omega)))

theorem rest_smooth (i : ℕ) (l : List ℝ) : ContDiff ℝ ∞ (rest i l) := by
  induction l generalizing i with
  | nil => exact contDiff_const
  | cons a l ih =>
    have h : rest i (a::l) = fun t => 2 * Submission.Lib.CliffordAngular.Spectral.cheb
        (i+1) (2*t-1) * a + rest (i+1) l t := by funext t; rw [rest]
    rw [h]
    exact ((contDiff_const.mul ((cheb_smooth _).comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const))).mul contDiff_const).add (ih _)

theorem radial_smooth (l : List ℤ) : ContDiff ℝ ∞ (radial l) :=
  contDiff_const.add (rest_smooth _ _)

theorem assemble_smooth (n : ℕ) (l : List (List ℤ)) : ContDiff ℝ ∞ (assemble n l) := by
  induction l generalizing n with
  | nil => exact contDiff_const
  | cons a l ih =>
    have h : assemble n (a::l) = fun p =>
        (if n = 0 then 1 else 2) * 4^(2*n) * homogeneous n p * radial a p.1 +
          assemble (n+1) l p := by funext p; rw [assemble]
    rw [h]
    exact ((contDiff_const.mul (homogeneous_smooth n)).mul
      ((radial_smooth a).comp contDiff_fst)).add (ih _)

theorem trial_smooth : ContDiff ℝ ∞ U :=
  (assemble_smooth 0 quotients).div_const _

theorem pull_smooth : ContDiff ℝ ∞ (pull U) :=
  trial_smooth.comp (contDiff_fst.prodMk ((contDiff_fst.pow 2).mul contDiff_snd))

end Submission.Lib.CliffordTrialSlope
