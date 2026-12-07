-- Adapted from: here:o063
import Mathlib

/-! Inclusion and boundary data for the region between nested solid tori. -/

namespace Submission.Lib.TorusRegions

open Set

variable {X : Type*} [TopologicalSpace X]

/-- The inclusion of the first set into the second is injective on fundamental
groups at every basepoint. -/
def PiOneInjective (S V : Set X) : Prop :=
  ∃ h : S ⊆ V, ∀ x : S, Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion h) x)

/-- A product parametrizing the closed region between the two ambient frontiers.
Its zero face is the inner frontier and its one face is the outer frontier. -/
def HasBoundaryProduct (P N : Set X) : Prop :=
  ∃ H : (unitInterval × ↥(frontier P)) ≃ₜ ↥(N \ interior P),
    range (fun x : frontier P => (H (0, x)).val) = frontier P ∧
    range (fun x : frontier P => (H (1, x)).val) = frontier N

end Submission.Lib.TorusRegions
