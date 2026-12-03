import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CurrentComposition

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.GeometricCutFamily.CurrentWinnerData

open scoped BigOperators Classical

variable {S : PacketSystem} {B B' : ClassBounds}
  {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  {F : GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H}
  {k : ℕ} {D : Fin k → Aperture} {Ω : Type} [Fintype Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {x : ExtendedLaw S D Ω} {R : F.CurrentRefinement x} {q : ℕ}
  {prep : ∀ j : GeometricIndex S r bstar, Fin (F.localSystem j).n → Fin q}
  (W : F.CurrentWinnerData x R prep)
  {γ ξ : ℝ} {nm ng : ℕ}
  (M : ∀ j : GeometricIndex S r bstar,
    FiniteCut.GreedyCoefficientClasses (F.localSystem j).V (F.localSystem j).X
      (F.localSystem j).co Finset.univ S.ε S.ℓ γ ((F.localSystem j).HP / 2) ξ nm ng)
  (tag : (GeometricIndex S r bstar × Fin q) → Fin nm × Fin ng)

set_option backward.isDefEq.respectTransparency false in
/-- The exact whole-population benchmark in physical depth units. -/
theorem composition_benchmark_formula (K : ℝ) :
    (W.composition M tag K).Kstar bstar =
      Submission.Lib.BR3PacketFinite.Information.entropy
        (Submission.Lib.BR3PacketFinite.Information.tableMeasure x.probability)
        (F.jointWinnerTag x W.win) / S.ℓ + bstar +
      ((∑ j, W.currentProb j * Real.log (((M j.1).whole (tag j)).card : ℝ)) / S.ℓ +
        (3 / 2 : ℝ) * ((∑ j, W.currentProb j * Real.log ((M j.1).mass (tag j).1)) / S.ℓ) +
        (1 / 2 : ℝ) * (∑ j, W.currentProb j * (((tag j).2.val : ℝ) * ξ))) := by
  unfold CompositionData.Kstar
  rw [W.composition_Hloc M tag K]
  congr 1
  let e := Fintype.equivFin (GeometricIndex S r bstar × Fin q)
  change (∑ a, W.currentProb (e.symm a) *
    (Real.log (((M (e.symm a).1).whole (tag (e.symm a))).card : ℝ) / S.ℓ +
      (3 / 2 : ℝ) * (Real.log ((M (e.symm a).1).mass (tag (e.symm a)).1) / S.ℓ) +
      (((tag (e.symm a)).2.val : ℝ) * ξ) / 2)) = _
  rw [e.symm.sum_comp (fun j => W.currentProb j *
    (Real.log (((M j.1).whole (tag j)).card : ℝ) / S.ℓ +
      (3 / 2 : ℝ) * (Real.log ((M j.1).mass (tag j).1) / S.ℓ) +
      (((tag j).2.val : ℝ) * ξ) / 2))]
  have hp (j : GeometricIndex S r bstar × Fin q) : W.currentProb j *
      (Real.log (((M j.1).whole (tag j)).card : ℝ) / S.ℓ +
        (3 / 2 : ℝ) * (Real.log ((M j.1).mass (tag j).1) / S.ℓ) +
        (((tag j).2.val : ℝ) * ξ) / 2) =
      W.currentProb j * Real.log (((M j.1).whole (tag j)).card : ℝ) / S.ℓ +
        (3 / 2 : ℝ) * (W.currentProb j * Real.log ((M j.1).mass (tag j).1) / S.ℓ) +
        (1 / 2 : ℝ) * (W.currentProb j * (((tag j).2.val : ℝ) * ξ)) := by ring
  simp_rw [hp]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div,
    ← Finset.mul_sum, ← Finset.sum_div, ← Finset.mul_sum]

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.GeometricCutFamily.CurrentWinnerData
