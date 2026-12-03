-- Adapted from: here:o018
import Submission.Lib.LayerHalfArcs

/-! Rank tests on the line through a full phase. Starts are measured in real flow
time and cuts in turns of the ambient character. -/

namespace Submission.Lib.LayerTileRanks

open MeasureTheory Set Submission.Lib.RankedDilation
noncomputable section

private local instance (m : Model) (c : Bool) : IsFiniteMeasure (layerRanks m.law c) :=
  ((m.law : Measure Entry).restrict _).isFiniteMeasure_map _

/-- The colour has positive weight and a single conditional rank at this site. -/
def HasRank (m : Model) (c : Bool) (q : ℝ × Phase) (r : ℝ) : Prop :=
  0 < weight m.law m.haar c q ∧ (layerRanks m.law c).condKernel q = Measure.dirac r

/-- On a pure two-colour layer, this is the colour present at the phase origin. -/
def presentColour (m : Model) (p : Phase) (x : ℝ) : Bool :=
  decide (weight m.law m.haar false (x, p) < 1 / 2)

/-- On one layer, tiles of the given colour have a rank on their interiors and
consecutive tiles of that colour have distinct ranks. For the colour at the
origin, tile zero contains the origin and gives its actual rank. -/
def HasTileRanks (m : Model) (u : ℝ →+ Phase) (p : Phase) (x w : ℝ)
    (γ : ℕ →₀ ℤ) (θ : AddCircle (1 : ℝ)) (c : Bool) : Prop :=
  let ε : AddCircle (1 : ℝ) := if c then ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) else 0
  ∃ (a : ℝ) (label : ℤ → ℝ),
    θ = (characterValue γ p - ε) + ↑(a / (2 * w)) ∧
    (∀ k, label k ≠ label (k + 1)) ∧
    (∀ k : ℤ, ∀ᵐ t ∂(volume : Measure ℝ),
      let l := a + (k : ℝ) * (2 * w)
      t ∈ Ioo l (l + w) → HasRank m c (x, p + u t) (label k)) ∧
    (c = presentColour m p x →
      0 ∈ Ioo a (a + w) ∧ HasRank m c (x, p) (label 0))

/-- For almost every pair of positive real layers and independent angular times
on one line, two adjacent references with the same supported rank force that
rank at a supported reflected site of the same colour. -/
def TiesOnLine (m : Model) (u : ℝ →+ Phase) (p : Phase) : Prop :=
  ∀ c : Bool, ∀ᵐ z ∂(volume : Measure ℝ).prod volume,
    0 < z.1 → 0 < z.2 → 0 < 2 * z.2 - z.1 →
    ∀ᵐ t ∂(volume : Measure ℝ).prod volume, ∀ r r' : ℝ,
      HasRank m c (z.1, p + u t.1) r → HasRank m c (z.2, p + u t.2) r →
      HasRank m c (2 * z.2 - z.1, p + u (2 * t.2 - t.1)) r' → r' = r

end
end Submission.Lib.LayerTileRanks
