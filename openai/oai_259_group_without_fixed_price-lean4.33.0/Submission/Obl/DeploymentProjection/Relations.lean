import ChallengeDeps
import Submission.Lib.DeploymentCore.Relations
import Mathlib.Data.Setoid.Basic

set_option autoImplicit false

namespace Submission.Obl.DeploymentProjection

open MeasureTheory
open Submission.Lib.DeploymentCore

/-- Adjoin all the subgroup steps to a graphing. -/
def relativeSetoid {Γ X : Type*} [Group Γ] [MulAction Γ X]
    [MeasurableSpace X] {μ : Measure X} (H : Subgroup Γ) (F : FixedPrice.Graphing μ) :
    Setoid X :=
  Relation.EqvGen.setoid (fun x y => (∃ h ∈ H, h • x = y) ∨ FixedPrice.Graphing.Step F x y)

/-- All paths in a relative factor graphing stay inside its factor orbit. -/
theorem relative_suborbit {Γ X : Type*} [Group Γ] [MulAction Γ X]
    [MeasurableSpace X] {μ : Measure X} {H K : Subgroup Γ} {F : FixedPrice.Graphing μ}
    (hHK : H ≤ K)
    (hF : ∀ n x, x ∈ (F n).dom → ∃ g ∈ K, g • x = (F n).toFun x) :
    relativeSetoid H F ≤ (⟨SubOrbit K id, SubOrbit.equivalence K id⟩ : Setoid X) := by
  apply Setoid.eqvGen_le
  intro x y hxy
  apply (SubOrbit.iff_forward K id x y).mpr
  rcases hxy with ⟨g, hg, he⟩ | ⟨n, hx, rfl⟩
  · exact ⟨g, hHK hg, he⟩
  · exact hF n x hx

/-- Projecting the edges and replacing supplied steps by subgroup steps
projects the whole generated factor relation. -/
theorem relative_projection_le {Γ X Z : Type*} [Group Γ] [MulAction Γ X]
    [MeasurableSpace X] [MeasurableSpace Z] {μ : Measure X} {ν : Measure Z}
    (H : Subgroup Γ) (P : Z → X) (S Q : Setoid Z)
    (E : FixedPrice.Graphing ν) (F : FixedPrice.Graphing μ)
    (hS : ∀ z w, S.r z w → SubOrbit H P z w)
    (hQ : Q = S ⊔ Relation.EqvGen.setoid (FixedPrice.Graphing.Step E))
    (hEF : ∀ z w, FixedPrice.Graphing.Step E z w → FixedPrice.Graphing.Step F (P z) (P w)) :
    Q ≤ Setoid.comap P (relativeSetoid H F) := by
  rw [hQ]
  apply sup_le
  · intro z w hzw
    exact Relation.EqvGen.rel _ _ (Or.inl ((SubOrbit.iff_forward H P z w).mp (hS z w hzw)))
  · apply Setoid.eqvGen_le
    intro z w hzw
    exact Relation.EqvGen.rel _ _ (Or.inr (hEF z w hzw))

end Submission.Obl.DeploymentProjection
