-- Adapted from o046, x0120 c95f367, Clifford__stripDescent/Complex/Continuation.lean.
import Submission.Obl.Clifford__trialComplexBound.Value
import Submission.Obl.Clifford__trialGrowth.Repair.Residual
import Submission.Obl.Clifford__trialGrowth.Repair.Tube

/-! ## An entire residual with an explicit bound on the complex triangle -/
open Submission.Lib.CliffordAngular.Angular Submission.Lib.CliffordEllipse.Ellipse
open Submission.Lib.CliffordLaurent.Candidate (polynomial)
open scoped ContDiff
open Submission.Obl.Clifford__trialGrowth
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__trialComplexBound.ExtensionBound
open Repair

structure Residual (n : ℕ) (u : Function2) (P : Space → ℂ) : Prop where
  smooth : ContDiff ℂ ∞ P
  bound : ∀ p ∈ tube (17/50), ‖P p‖ ≤ 2/10^46 * Real.exp ((1700/3)*(17/50))
  real : ∃ r, Deg (9*n+20) r ∧ ∀ s y : ℝ, P (s,y) = ((-y * r (s,y^2) : ℝ):ℂ)
  square : ∀ s z : ℝ, P (s,((s*z:ℝ):ℂ)) =
    ((-z * polynomial s (z^2) (jet (pull u) (s,z^2)) : ℝ):ℂ)

theorem continuation {n : ℕ} {u : Function2} (hu : Deg n u) {G : Space → ℂ}
    (hG : ContDiff ℂ ∞ G) (he : Agrees G (triangle u))
    (hb : ∀ z ∈ tube (7/20), ‖G z‖ ≤ 32) : ∃ P, Residual n u P := by
  obtain ⟨r,hr,eq⟩ := factorization hu
  obtain ⟨R,hR,eR⟩ := hr.extend
  let P : Space → ℂ := fun p => -p.2 * R p
  have hP : ContDiff ℂ ∞ P := contDiff_snd.neg.mul hR.smooth
  have ep (s y : ℝ) : P (s,y) = ((-y * r (s,y^2) : ℝ):ℂ) := by
    unfold P
    rw [eR,Complex.ofReal_mul,Complex.ofReal_neg]
  have ec : (fun p : Space => p.1^2*P p) = fun p => -value G p := by
    apply complex_unique ((differentiable_fst.pow 2).fun_mul (hP.differentiable (by simp)))
      (smooth_value hG).neg
    intro s y
    have eq' : expression s (y^2) (jet u (s,y^2)) = s^2*r (s,y^2) := eq (s,y^2)
    change (s:ℂ)^2 * P (s,y) = -value G (s,y)
    rw [ep,value_real hG hu.smooth he,eq']
    push_cast
    ring
  refine ⟨P,hP,?_,⟨r,hr,ep⟩,?_⟩
  · intro p hp
    refine (cancel_radial hP ?_ hp).trans exponential_room
    intro q hq
    rw [show q.1^2*P q = -value G q from congrFun ec q,norm_neg]
    exact value_le hG hb hq
  · intro s z
    rw [ep,jet_pull hu.smooth]
    by_cases hs : s = 0
    · subst s
      rw [zero_polynomial]
      simp
    have hk : polynomial s (z^2) (lifted s (z^2) (jet u (s,s^2*z^2))) =
        s * r (s,s^2*z^2) := by
      apply mul_left_cancel₀ hs
      rw [clear_polynomial,← mul_assoc,← pow_two]
      exact eq (s,s^2*z^2)
    rw [hk,mul_pow]
    apply congrArg Complex.ofReal
    ring

end Submission.Obl.Clifford__trialComplexBound.ExtensionBound
