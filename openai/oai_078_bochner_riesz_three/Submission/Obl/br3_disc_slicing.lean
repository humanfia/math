import Submission.Obl.br3_disc_slicing.Aligned
import Submission.Obl.br3_disc_slicing.Reflection
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.br3_disc_slicing`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.br3_disc_slicing`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/br3_disc_slicing/`
belong to this obligation.
-/

theorem Submission.br3_disc_slicing : ∀ δ : ℝ, 0 < δ → ∀ x : EuclideanSpace ℝ (Fin 3), (∫ ξ : EuclideanSpace ℝ (Fin 3), ((max (1 - ‖ξ‖ ^ 2) 0 ^ δ : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x ξ : ℝ))) = ((Real.pi / (δ + 1) : ℝ) : ℂ) * ∫ z in (-1 : ℝ)..1, (((1 - z ^ 2) ^ (δ + 1) : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((‖x‖ * z : ℝ) : ℂ)) := by
  intro δ hδ x
  exact (Submission.Obl.br3_disc_slicing.radial_phase_reflection x
    (fun r => ((max (1 - r ^ 2) 0 ^ δ : ℝ) : ℂ))
    (fun t => Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)))).trans
      (Submission.Obl.br3_disc_slicing.aligned_slicing hδ ‖x‖)
