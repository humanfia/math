-- Adapted from this LOT tree, o070/x0171 at deb4397, FixedDiagonal.lean.
-- Adapted from this LOT tree, o063/x0159 at 63b79b2, FixedDiagonal.lean.
-- Adapted from this LOT tree, o060/x0158 at 977662d, FixedDiagonal.lean.
import Submission.Obl.Weinstein__fixedBorelOrbitCriticalGroups.FixedDiagonal

/-! Fixed index parity from the signed real and complex coordinates. -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.FixedDiagonal

open Submission.Lib.FiniteMorseApproximation Module Set
open Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.FixedBlocks Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.FixedSignature
open Submission.Obl.Weinstein__fixedBorelOrbitCriticalGroups.FixedDiagonal
open scoped ContDiff

variable {b c : ℕ}
private abbrev R (b : ℕ) := Fin b → ℝ

/-- The spinor part contributes an even number to the index, also when
the Hessian is singular. -/
theorem index_eq_real_add_twice (f : State b c → ℝ) (hf : ContDiff ℝ ∞ f)
    (inv : ∀ z : ℂ, ‖z‖ = 1 → ∀ x, f (rotate z x) = f x) (u : R b) :
    ∃ k : ℕ, index f (u,0) = sigNeg (quadratic (Hess (fun y => f (y,0)) u)) + 2*k := by
  obtain ⟨_,_,_,q,_,_,_,hr,hi⟩ := signed_coordinates f hf inv u
  exact ⟨{i | q i < 0}.ncard, hr.symm ▸ hi⟩

/-- Two fixed endpoints with the same real negative index have the same
ordinary index parity in the convention of `Family.IndexTests.reference`. -/
theorem fixed_parity (f g : State b c → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (invf : ∀ z : ℂ, ‖z‖ = 1 → ∀ x, f (rotate z x) = f x)
    (invg : ∀ z : ℂ, ‖z‖ = 1 → ∀ x, g (rotate z x) = g x) (u v : R b)
    (same : sigNeg (quadratic (Hess (fun y => f (y,0)) u)) = sigNeg (quadratic (Hess (fun y => g (y,0)) v))) :
    ((index f (u,0) : ℤ) - index g (v,0)) % 2 = 0 := by
  obtain ⟨k,hk⟩ := index_eq_real_add_twice f hf invf u
  obtain ⟨j,hj⟩ := index_eq_real_add_twice g hg invg v
  rw [hk,hj,same]
  omega

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.FixedDiagonal
