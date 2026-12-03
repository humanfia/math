import Mathlib
import Submission.Obl.br3_weighted_projection_of_ren_wang.Grid

namespace Submission.Obl.br3_cartesian_projection_chart

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def proj (a : ℝ) (p : Plane) : ℝ := p 1 - a * p 0

noncomputable def bin (δ a : ℝ) (p : Plane) : ℝ :=
  δ * (⌊proj a p / δ⌋ : ℝ)

noncomputable def gridMap (δ a₀ a₁ : ℝ) (p : Plane) : ℝ × ℝ :=
  (bin δ a₀ p, bin δ a₁ p)

end Submission.Obl.br3_cartesian_projection_chart
