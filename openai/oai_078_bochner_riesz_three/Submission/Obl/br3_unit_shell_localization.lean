import Mathlib
import ChallengeDeps
import Submission.Obl.br3_unit_shell_localization.Angular
import Submission.Obl.br3_unit_shell_localization.Cone
set_option linter.unusedVariables false

/-!
# `Submission.br3_unit_shell_localization`

`Cone.lean` (slicing in the third coordinate and averaging over translated balls) proves the
cone estimate `ConeShell` from the planar hypothesis; `Angular.lean` (six smooth angular cutoffs
and coordinate isometries) proves the unit-shell estimate from `ConeShell`.
-/

theorem Submission.br3_unit_shell_localization : (∀ ν : ℝ, 0 < ν → ∀ M : ℕ → ℝ, ∃ C : ℝ, ∀ lam : ℝ, 2 ≤ lam → ∀ a : EuclideanSpace ℝ (Fin 3) → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a → tsupport a ⊆ {z : EuclideanSpace ℝ (Fin 3) | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 ∧ (1 / 8 : ℝ) ≤ z 2} → (∀ (k : ℕ) (z : EuclideanSpace ℝ (Fin 3)), ‖iteratedFDeriv ℝ k a z‖ ≤ M k) → ∀ g : EuclideanSpace ℝ (Fin 2) → ℂ, MeasureTheory.MemLp g 3 MeasureTheory.volume → (∀ v : EuclideanSpace ℝ (Fin 2), (3 : ℝ) < ‖v‖ → g v = 0) → MeasureTheory.eLpNorm (fun z : EuclideanSpace ℝ (Fin 3) => ∫ y, Complex.exp (2 * Real.pi * Complex.I * ((lam * ‖z - WithLp.toLp 2 ![y 0, y 1, 0]‖ : ℝ) : ℂ)) * a (z - WithLp.toLp 2 ![y 0, y 1, 0]) * g y) 3 MeasureTheory.volume ≤ ENNReal.ofReal (C * lam ^ (-1 + ν)) * MeasureTheory.eLpNorm g 3 MeasureTheory.volume) → ∀ ν : ℝ, 0 < ν → ∀ M : ℕ → ℝ, ∃ C : ℝ, ∀ lam : ℝ, 2 ≤ lam → ∀ a : EuclideanSpace ℝ (Fin 3) → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a → tsupport a ⊆ {z : EuclideanSpace ℝ (Fin 3) | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} → (∀ (k : ℕ) (z : EuclideanSpace ℝ (Fin 3)), ‖iteratedFDeriv ℝ k a z‖ ≤ M k) → ∀ f : EuclideanSpace ℝ (Fin 3) → ℂ, MeasureTheory.MemLp f 3 MeasureTheory.volume → MeasureTheory.eLpNorm (fun z : EuclideanSpace ℝ (Fin 3) => ∫ y, Complex.exp (2 * Real.pi * Complex.I * ((lam * ‖z - y‖ : ℝ) : ℂ)) * a (z - y) * f y) 3 MeasureTheory.volume ≤ ENNReal.ofReal (C * lam ^ (-1 + ν)) * MeasureTheory.eLpNorm f 3 MeasureTheory.volume := by
  intro h
  exact Submission.Obl.br3_unit_shell_localization.unitShell_of_coneShell
    (Submission.Obl.br3_unit_shell_localization.coneShell_of_slicedShell h)
