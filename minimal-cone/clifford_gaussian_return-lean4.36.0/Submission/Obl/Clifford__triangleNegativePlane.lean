import Mathlib
import ChallengeDeps
import Submission.Lib.CliffordAngular
import Submission.Lib.CliffordTriangle
import Submission.Lib.CliffordWindow
import Submission.Obl.Clifford__triangleNegativePlane.Cutoff
import Submission.Obl.Clifford__triangleNegativePlane.Dilation

/-! # A negative two-plane for the triangle energy

Radial dilation gives a smooth even amplitude with a signed weak equation.
Truncating on its two sign domains gives two negative directions with
zero mixed second variation.
-/

open Submission.Obl.Clifford__triangleNegativePlane

theorem Submission.Clifford.triangleNegativePlane : ∀ A : Submission.Lib.CliffordAngular.Angular.Function2, Submission.Lib.CliffordTriangle.Triangle.Data A → Submission.Lib.CliffordTriangle.Triangle.Equation 0 A → (∃ r z : ℝ, 0 < r ∧ r < 1 ∧ 0 < z ∧ z < 1 ∧ Submission.Lib.CliffordAngular.Angular.dr (Submission.Lib.CliffordTriangle.Triangle.shape A) (r,z) < 0) → ∃ trial : (Fin 2 → ℝ) →ₗ[ℝ] Submission.Lib.CliffordAngular.Angular.Function2, (∀ e, ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (trial e) ∧ (∀ r z : ℝ, trial e (r,-z) = trial e (r,z))) ∧ ∀ e, e ≠ 0 → Submission.Lib.CliffordWindow.energy A (trial e) < 0 := by
  intro A h he hn
  exact signed_plane h (dilation_smooth h) (dilation_even h) (forcing_cont h)
    (weak_dilation h he) (forcing_nonneg h) (positive_sample h) (negative_sample h hn)
