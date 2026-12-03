import Submission.Obl.br3_rw_interior_pruned_spatial_collision.Degree
import Submission.Lib.BR3TwoSided.Collision

namespace Submission.Obl.br3_rw_interior_pruned_spatial_collision

open scoped BigOperators
open Submission.Lib.BR3TwoSided (Configuration Lower Rate FixedGain incidenceLaw)

noncomputable def slopeCollision (h : ℝ) (P : Finset Plane) (m : ℕ)
    (T : Plane → Finset Plane) : ℝ :=
  ∑ k ∈ (P.biUnion T).image (slopeCell h), (incidenceLaw P m T (slopeCell h) k) ^ 2

noncomputable def spatialCollision (h a : ℝ) (P : Finset Plane) (m : ℕ)
    (T : Plane → Finset Plane) : ℝ :=
  ∑ i ∈ P.image (pointCell a),
    (((P.filter (fun x => pointCell a x = i)).card : ℝ) / P.card) *
      slopeCollision h (P.filter (fun x => pointCell a x = i)) m T

def PrunedCollisionAt (s d t ζ : ℝ) : Prop :=
  ∃ β : ℝ, 0 < β ∧ β ≤ 1 / 2 ∧
    ∀ e η D : ℝ, 0 < e → 0 < η → 0 < D →
      ∃ ρ : ℝ, 0 < ρ ∧ ρ < D ∧ ρ < 1 ∧ ∃ P m T,
        Configuration ρ η s d P m T ∧ Lower ρ η d P ∧
        (∀ x ∈ P, Lower ρ η s (T x)) ∧
        ((P.biUnion T).card : ℝ) < ρ ^ (-(t + e)) * m ∧
        ∃ b : ℝ, β ≤ b ∧ b ≤ 1 / 2 ∧
          ρ ^ (b * (s + ζ)) ≤ spatialCollision (ρ ^ b) (ρ ^ (1 - b)) P m T ∧
          DegreeCap ρ e (ρ ^ (1 - b)) d t P T

def PrunedCollisionFamily (s d t : ℝ) : Prop := ∀ ζ : ℝ, 0 < ζ → PrunedCollisionAt s d t ζ

def EpsilonFamily : Prop :=
  ∀ k : ℝ, 0 < k → ∃ e : ℝ, 0 < e ∧
    ∀ s d : ℝ, k ≤ s → s ≤ 1 - k → s + k ≤ d → d ≤ 2 - s → Rate s d (s + e)

def EndpointFamily : Prop := ∀ s : ℝ, 0 < s → s < 1 → Rate s (2 - s) 1

def WindowRate (κ γ : ℝ) : Prop :=
  ∀ s d : ℝ, κ ≤ s → s ≤ 1 - κ → s + κ ≤ d → d ≤ 2 - s →
    Rate s d ((d + s) / 2 - γ)

/-- A source family may already satisfy a scale-dependent hereditary constraint. -/
def SourceFamilyWith (s d t : ℝ)
    (H : ℝ → Finset Plane → (Plane → Finset Plane) → Prop) : Prop :=
  ∀ e η D : ℝ, 0 < e → 0 < η → 0 < D →
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < D ∧ ρ < 1 ∧ ∃ P m T,
      Configuration ρ η s d P m T ∧ Lower ρ η d P ∧
      (∀ x ∈ P, Lower ρ η s (T x)) ∧
      ((P.biUnion T).card : ℝ) < ρ ^ (-(t + e)) * m ∧ H ρ P T

end Submission.Obl.br3_rw_interior_pruned_spatial_collision
