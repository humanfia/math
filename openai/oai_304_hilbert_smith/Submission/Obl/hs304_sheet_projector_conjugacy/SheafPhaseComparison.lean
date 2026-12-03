import Submission.Obl.hs304_sheet_projector_conjugacy.LocalIsometry

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

namespace Submission.Obl.hs304_sheet_projector_conjugacy

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TestTopology

noncomputable section

/-- Two coefficient comparisons produce the same locally constant
operation if they intertwine the same constant operations. This uses
locality of ordinary sheaf maps only. -/
theorem sheaf_phase_conjugates_eq {X : TopCat.{0}} {A B : RealSheaf X}
    {K : Type} (e₁ e₂ : A ≅ B) (m : LocallyConstant X K → (B ⟶ B))
    (hm : ∀ (u : LocallyConstant X K) (z : K) (V : Opens X),
      (∀ x ∈ V, u x = z) →
      (coefficientRestriction ℝ V).map (m u) =
        (coefficientRestriction ℝ V).map (m (LocallyConstant.const X z)))
    (c : K → (A ⟶ A))
    (h₁ : ∀ z, c z ≫ e₁.hom = e₁.hom ≫ m (LocallyConstant.const X z))
    (h₂ : ∀ z, c z ≫ e₂.hom = e₂.hom ≫ m (LocallyConstant.const X z))
    (u : LocallyConstant X K) :
    e₁.hom ≫ m u ≫ e₁.inv = e₂.hom ≫ m u ≫ e₂.inv := by
  have hc (e : A ≅ B)
      (he : ∀ z, c z ≫ e.hom = e.hom ≫ m (LocallyConstant.const X z)) (z : K) :
      e.hom ≫ m (LocallyConstant.const X z) ≫ e.inv = c z := by
    rw [← Category.assoc, ← he z, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply sheaf_hom_ext_of_open_restrictions
  intro x
  obtain ⟨V, hV, hx, hu⟩ := u.isLocallyConstant.exists_open x
  let O : Opens X := ⟨V, hV⟩
  refine ⟨O, hx, ?_⟩
  let R := coefficientRestriction ℝ O
  have hR : R.map (m u) = R.map (m (LocallyConstant.const X (u x))) := hm u (u x) O hu
  calc
    R.map (e₁.hom ≫ m u ≫ e₁.inv) =
        R.map (e₁.hom ≫ m (LocallyConstant.const X (u x)) ≫ e₁.inv) := by
      simp only [CategoryTheory.Functor.map_comp, hR]
    _ = R.map (c (u x)) := congrArg R.map (hc e₁ h₁ (u x))
    _ = R.map (e₂.hom ≫ m (LocallyConstant.const X (u x)) ≫ e₂.inv) :=
      congrArg R.map (hc e₂ h₂ (u x)).symm
    _ = R.map (e₂.hom ≫ m u ≫ e₂.inv) := by
      simp only [CategoryTheory.Functor.map_comp, hR]

end
end Submission.Obl.hs304_sheet_projector_conjugacy
