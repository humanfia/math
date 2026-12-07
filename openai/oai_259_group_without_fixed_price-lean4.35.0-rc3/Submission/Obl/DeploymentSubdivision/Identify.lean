import Submission.Obl.DeploymentSubdivision.FreeLocus
import Submission.Obl.DeploymentSubdivision.Sheets

namespace Submission.Obl.DeploymentSubdivision

open MeasureTheory Set

variable {Γ I X : Type} [Group Γ] [Countable Γ] [Fintype I]
  [MeasurableSpace I] [MeasurableSingletonClass I] [MeasurableSpace X] [MulAction Γ X]

/-- The sheet projection, viewed in the original action space. -/
def originalProjection (a : I → Γ) (z : I × ↥(freeLocus Γ : Set X)) : X :=
  a z.1 • (z.2 : X)

theorem pullback_freeLocus (K : Subgroup Γ) (a : I → Γ)
    (z w : I × ↥(freeLocus Γ : Set X)) :
    letI := freeAction (Γ := Γ) (X := X)
    (pullback K a).r z w ↔
      ∃ g ∈ K, originalProjection a z = g • originalProjection a w := by
  letI := freeAction (Γ := Γ) (X := X)
  constructor
  · rintro ⟨g, hg, he⟩
    exact ⟨g, hg, congrArg Subtype.val he⟩
  · rintro ⟨g, hg, he⟩
    exact ⟨g, hg, Subtype.ext he⟩

theorem pullback_top_freeLocus (a : I → Γ) (z w : I × ↥(freeLocus Γ : Set X)) :
    letI := freeAction (Γ := Γ) (X := X)
    (pullback ⊤ a).r z w ↔
      ∃ g : Γ, originalProjection a z = g • originalProjection a w := by
  rw [pullback_freeLocus]
  simp only [Subgroup.mem_top, exists_prop, true_and]

end Submission.Obl.DeploymentSubdivision
