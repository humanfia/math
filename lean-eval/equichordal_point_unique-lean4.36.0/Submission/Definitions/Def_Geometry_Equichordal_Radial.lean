import ChallengeDeps

namespace Geometry.Equichordal

open LeanEval.Geometry.Equichordal Metric Set

def HasChordLength (K : Set Plane) (P : Plane) (L : ℝ) : Prop :=
  P ∈ interior K ∧ 0 < L ∧
    ∀ u, u ∈ sphere 0 1 → ∃ a b : ℝ,
      0 < a ∧ 0 < b ∧
      P + a • u ∈ frontier K ∧ P - b • u ∈ frontier K ∧
      openSegment ℝ (P - b • u) (P + a • u) ⊆ interior K ∧
      dist (P + a • u) (P - b • u) = L

noncomputable def radialExit (K : Set Plane) (P u : Plane) : ℝ :=
  sSup {r : ℝ | 0 ≤ r ∧ P + r • u ∈ K}

end Geometry.Equichordal
