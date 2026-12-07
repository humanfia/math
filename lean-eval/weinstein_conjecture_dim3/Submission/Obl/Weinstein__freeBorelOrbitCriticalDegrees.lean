import Mathlib
import ChallengeDeps
import Submission.Lib.FiniteBorelFiltration
import Submission.Lib.FiniteMorseApproximation
import Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.FreeGroup

theorem Submission.Weinstein.freeBorelOrbitCriticalDegrees : ∀ (b c N : ℕ) (Y : Type*) [TopologicalSpace Y] (B : Submission.Lib.FiniteBorelFiltration.Presentation b c N Y) (f : Submission.Lib.FiniteMorseApproximation.State b c → ℝ) (x : Submission.Lib.FiniteMorseApproximation.State b c) (n : ℕ), 0 < N → 0 < n → ContDiff ℝ ((⊤ : ENat) : WithTop ENat) f → (∀ z : ℂ, ‖z‖ = 1 → ∀ y, f (Submission.Lib.FiniteMorseApproximation.rotate z y) = f y) → Submission.Lib.FiniteMorseApproximation.critical f x → Submission.Lib.FiniteMorseApproximation.regularOrbit f x → x.2 ≠ 0 → ¬ B.localExact f x n → (n : ℤ) = (Submission.Lib.FiniteMorseApproximation.index f x : ℤ) ∨ (n : ℤ) = (Submission.Lib.FiniteMorseApproximation.index f x : ℤ) + 2*(N : ℤ)-1 := by
  intro b c N Y _ B f x n _ hn hf inv crit reg free
  exact Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.FreePhysicalSlice.degree B f x n hn hf inv crit reg free
