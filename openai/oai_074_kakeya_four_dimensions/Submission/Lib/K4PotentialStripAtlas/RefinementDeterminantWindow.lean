/- Adapted from: here:o267
   Session x0945, exact common-factor determinant window proof.
   Source Submission/Obl/k4_original_potential_reference_completion/RefinementDeterminantWindow.lean. -/
import Submission.Lib.K4PotentialStripAtlas.DeterminantWindow
import Submission.Lib.K4PotentialStripAtlas.Narrowing.StripAtlas

namespace Submission.Lib.K4PotentialStripAtlas.Narrowing.StripRefinement

open Submission.Lib.K4VelocityStrips
open scoped RealInnerProductSpace

noncomputable section

/-- ALL strip labels have the same exact normalized determinant factor.
Thus a whole atlas keeps one common beta and the SAME alpha window. -/
theorem determinant_window {α : Type} {W T : ℕ}
    (d : StripRefinement α) (p : α → StripParent W T)
    {N κ nw beta L alpha : ℝ} (hN : 1 < N) (hL : L ≠ 0)
    (hκ : 0 < κ) (hr : 0 < d.radius)
    (he : ∀ b i, ‖d.tangent b i‖ = 1) (hn : ∀ b i, ‖d.normal b i‖ = 1)
    (hen : ∀ b i, inner ℝ (d.tangent b i) (d.normal b i) = 0)
    (hwindow : ∀ b,
      N ^ (-(nw + beta * L + alpha)) ≤ |(p b).frame.det| * (4 : ℝ) ^ T ∧
      |(p b).frame.det| * (4 : ℝ) ^ T ≤ N ^ (-(nw + beta * L))) :
    let betaNew := beta + DeterminantWindow.gain N (κ * (1 + d.normalBudget) * d.radius) / L
    ∀ a : d.Label,
      N ^ (-(nw + betaNew * L + alpha)) ≤ |(d.frame p κ a).det| * (4 : ℝ) ^ T ∧
      |(d.frame p κ a).det| * (4 : ℝ) ^ T ≤ N ^ (-(nw + betaNew * L)) := by
  intro betaNew a
  have hfactor : 0 < κ * (1 + (d.normalBudget : ℝ)) * d.radius := by positivity
  have hdet := strip_composite_determinant (p a.1).frame T hκ
    (show (0 : ℝ) ≤ (d.normalBudget : ℝ) by positivity) hr
    (he a.1 a.2.1) (hn a.1 a.2.1) (hen a.1 a.2.1)
  change |(d.frame p κ a).det| * (4 : ℝ) ^ T =
    (|(p a.1).frame.det| * (4 : ℝ) ^ T) * (κ * (1 + d.normalBudget) * d.radius) at hdet
  rw [hdet]
  exact DeterminantWindow.multiply_atlas_window hN hL hfactor
    (hwindow a.1).1 (hwindow a.1).2

end

end Submission.Lib.K4PotentialStripAtlas.Narrowing.StripRefinement
