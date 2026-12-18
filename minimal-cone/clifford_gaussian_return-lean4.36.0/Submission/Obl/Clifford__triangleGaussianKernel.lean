import Mathlib
import ChallengeDeps
import Submission.Lib.CliffordStripTrials
import Submission.Lib.CliffordSupport
import Submission.Lib.CliffordTriangle
import Submission.Lib.CliffordWindow
import Submission.Obl.Clifford__triangleGaussianKernel.Slices
import Submission.Obl.Clifford__triangleSliceMiddle
import Submission.Obl.Clifford__triangleSliceOuter

/-! # Injectivity of the even Gaussian linearization

A null perturbation pulls back to an amplitude in the nullspace of the
strip energy. Use the three slice certificates and the negative plane
to cancel its two cut moments and conclude that it vanishes.
-/

theorem Submission.Clifford.triangleGaussianKernel : ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordTriangle.Triangle.Data A → Submission.Lib.CliffordSupport.Quadratic.Triangle 0 A → Submission.Lib.CliffordWindow.Window A → (∀ V : ℝ × ℝ → ℝ, (ContDiff ℝ ((⊤ : ENat) : WithTop ENat) V ∧ ∀ r q : ℝ, V (r,-q) = V (r,q)) → (∀ z ∈ Submission.Lib.CliffordStripTrials.domain, deriv (fun s : ℝ => Submission.Lib.CliffordSupport.Quadratic.scalar 0 (A + s • V) z) 0 = 0) → ∀ z ∈ Submission.Lib.CliffordStripTrials.domain, V z = 0) := by
  intro A ha he hw
  exact Submission.Obl.Clifford__triangleGaussianKernel.of_slices ha he hw
    (Submission.Clifford.triangleSliceMiddle A ha hw)
    (Submission.Clifford.triangleSliceOuter A ha hw)
