import Submission.Obl.br3_isotropic_grid_projections.D2Reduction
import Submission.Obl.br3_isotropic_grid_projections.LoomisWhitney

namespace Submission.Obl.br3_isotropic_grid_projections

/-- The three-slope integer grid projection inequality. -/
theorem d2_bound : ∃ C : ℝ, 0 < C ∧ ∀ v : Fin 3 → Fin 2 → ℝ,
    (∀ j k, |v j k| ≤ 2) → ∀ D : ℝ, 0 < D →
    D ≤ |Matrix.det (fun i j : Fin 3 => Fin.cases (1 : ℝ) (fun k => v j k) i)| →
    ∀ E : Finset (Fin 3 → ℤ), (E.card : ℝ) ^ 2 ≤ C / D ^ 6 *
    ∏ j : Fin 3, ((E.image (fun x => fun k : Fin 2 =>
      ⌊(x k.succ : ℝ) - v j k * (x 0 : ℝ)⌋)).card : ℝ) :=
  d2_bound_of_loomis_whitney loomis_whitney

end Submission.Obl.br3_isotropic_grid_projections
