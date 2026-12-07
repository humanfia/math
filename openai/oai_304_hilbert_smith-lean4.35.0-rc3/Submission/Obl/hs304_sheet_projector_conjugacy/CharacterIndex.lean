import Submission.Lib.HS304CharacterGeometry.Model

set_option autoImplicit false

namespace Submission.Obl.hs304_sheet_projector_conjugacy

open Submission.Lib.HS304SheafCharacters Submission.Lib.HS304CharacterGeometry

noncomputable section

-- Adapted from o004, session x0111, commit 23dc94aa2ee1e09d6e99f52b42eea9a9eb4b5687,
-- Submission/Obl/hs304_local_exclusion/CharacterIndex.lean.
-- The equivalence here is oriented so that its forward map is the pinned complexRoot.

/-- The pinned complex-root map covers exactly the full algebraic root index set. -/
def complexRootEquiv {p : ℕ} [Fact p.Prime] :
    CommGroup.primaryComponent Circle p ≃ PowerRoot ℂ p where
  toFun := Chart.complexRoot
  invFun a :=
    let z : Circle := ⟨a.1, mem_sphere_zero_iff_norm.mpr (by
      obtain ⟨k, hk⟩ := a.2
      exact Complex.norm_eq_one_of_pow_eq_one hk
        (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))⟩
    ⟨z, by
      obtain ⟨k, hk⟩ := a.2
      refine ⟨k, ?_⟩
      apply Circle.coe_injective
      simpa only [Circle.coe_pow, Circle.coe_one] using hk⟩
  left_inv z := Subtype.ext (Circle.ext rfl)
  right_inv a := Subtype.ext rfl

/-- Circle translation acts as a permutation of the complete algebraic
character index set. -/
def rootTranslation {p : ℕ} [Fact p.Prime]
    (δ : CommGroup.primaryComponent Circle p) : PowerRoot ℂ p ≃ PowerRoot ℂ p :=
  complexRootEquiv.symm.trans ((Equiv.mulLeft δ).trans complexRootEquiv)

theorem rootTranslation_coe {p : ℕ} [Fact p.Prime]
    (δ : CommGroup.primaryComponent Circle p) (a : PowerRoot ℂ p) :
    (rootTranslation δ a).1 = ((δ : Circle) : ℂ) * a.1 := rfl

theorem rootTranslation_complexRoot {p : ℕ} [Fact p.Prime]
    (δ z : CommGroup.primaryComponent Circle p) :
    rootTranslation δ (Chart.complexRoot z) = Chart.complexRoot (δ * z) := by
  apply Subtype.ext
  rfl

/-- Reindexing agrees with the exact set image in the frozen sheet law. -/
theorem rootTranslation_image {p : ℕ} [Fact p.Prime]
    (δ : CommGroup.primaryComponent Circle p)
    (E : Set (CommGroup.primaryComponent Circle p)) :
    rootTranslation δ '' (Chart.complexRoot '' E) =
      Chart.complexRoot '' ((fun z => δ * z) '' E) := by
  rw [Set.image_image, Set.image_image]
  congr 1

end
end Submission.Obl.hs304_sheet_projector_conjugacy
