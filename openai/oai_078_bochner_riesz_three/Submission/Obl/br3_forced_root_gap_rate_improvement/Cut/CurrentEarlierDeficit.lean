import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CurrentAssignedEarlier
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CurrentRelative
import Submission.Obl.br3_forced_root_gap_rate_improvement.Global.Retained

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open scoped BigOperators Classical
open Submission.Lib.BR3PacketFinite.Information

namespace GeometricCutFamily.CurrentWinnerData

variable {S : PacketSystem} {B B' : ClassBounds}
  {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  {F : GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H}
  {k : ℕ} {D : Fin k → Aperture} {Ω : Type*} [Fintype Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {x : ExtendedLaw S D Ω} {R : F.CurrentRefinement x} {q : ℕ}
  {prep : ∀ j : GeometricIndex S r bstar, Fin (F.localSystem j).n → Fin q}
  (W : F.CurrentWinnerData x R prep) {γ β ξ : ℝ} {nm ng : ℕ}
  (M : ∀ j : GeometricIndex S r bstar,
    FiniteCut.GreedyCoefficientClasses (F.localSystem j).V (F.localSystem j).X
      (F.localSystem j).co Finset.univ S.ε S.ℓ γ ((F.localSystem j).HP / 2) ξ nm ng)
  (tag : (GeometricIndex S r bstar × Fin q) → Fin nm × Fin ng) (K : ℝ)

set_option backward.isDefEq.respectTransparency false in
/-- Apply the complete native deficit calculation to the specified
retained earlier law, preserving its assigned frames and exact rows. -/
theorem retained_earlier_deficit_bound (hS : S.InClass B)
    (hsub : ∀ j, W.retained j ⊆ (M j.1).whole (tag j)) {err : ℝ}
    (hbase : (W.composition M tag K).IsBase γ B' (S.t - r) bstar err)
    (hbefore : (W.composition M tag K).Kstar bstar ≤ K + β * r + 2 * err)
    (hlocal : ∀ a, 0 < (W.composition M tag K).p a →
      ((W.composition M tag K).loc a).nscore γ ≤
        ((W.composition M tag K).loc a).rootBound + β * (S.t - r) + err)
    {U : ScoreTest} (hsame : PacketSystem.SameInput S U.system)
    (ht : U.system.t = r) (hK : U.rootBound = K)
    (hraw : entropy (tableMeasure x.probability) (F.jointWinnerTag x W.win) +
      (∑ j, W.currentProb j * W.retainedEarlierValue M tag W.retained j) ≤
        U.score γ + 2 * ξ * S.ℓ + 3 * Real.log C +
          (1 / 2 : ℝ) * Real.log 4 + (3 / 2 : ℝ) * Real.log q)
    (hcost : (2 * ξ * S.ℓ + 3 * Real.log C + (1 / 2 : ℝ) * Real.log 4 +
      (3 / 2 : ℝ) * Real.log q) / S.ℓ ≤ err) :
    U.deficit γ β ≤ (3 / 2 : ℝ) * ((x.toTest K).deficit γ β + 5 * err) - err := by
  have hell : 0 < S.ℓ := PacketSystem.logPrecision_pos hS
  have hlow := W.normalized_earlier_comparison (γ := γ) hS _ hsame
    (W.retained_value_formula M tag K hS hsub) (by linarith only [hraw]) hcost
  apply (W.composition M tag K).retained_test_deficit_le hell hbase
    (by dsimp only [ExtendedLaw.toTest]; convert hbefore using 1 <;> ring) hlocal
    (by dsimp only [ExtendedLaw.toTest]; rw [ht]; ring) hK hlow

end GeometricCutFamily.CurrentWinnerData

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
