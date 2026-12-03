import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.FamilyCylinderCharts
import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.CompatibleFamilyRestriction

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generic_simplicial_product

open Set
open Submission.Lib.HS304SimplicialLocalProducts

noncomputable section

/-- A simultaneous model on a region in cylinder coordinates restricts to
an actual simultaneous source-family model, with the same base projection. -/
def compatibleFamilyProduct_of_cylinder_model
    {B J I : Type} [TopologicalSpace B] {n m : ℕ}
    {T : J → Set (B × (Fin n → ℝ))} {W : TopologicalSpace.Opens B}
    (M : CompatibleFamilyProduct T W) (C : Set (Fin n → ℝ))
    (hC : ∀ (w : W) x, (∃ j, (w.val, x) ∈ T j) ↔ x ∈ C)
    (S : I → Set (B × (Fin (n + 1) → ℝ)))
    (htail : ∀ i (z : W × (Fin (n + 1) → ℝ)),
      (z.1.val, z.2) ∈ S i → Fin.tail z.2 ∈ C)
    (U : Set ((W × realization M.complex) × ℝ))
    (hU : ∀ i (z : {z : W × (Fin (n + 1) → ℝ) // Fin.tail z.2 ∈ C}),
      (z.val.1.val, z.val.2) ∈ S i → M.cylinderHomeomorph C hC z ∈ U)
    (L : PreAbstractSimplicialComplex (Fin m))
    (D : I → PreAbstractSimplicialComplex (Fin m))
    (hD : ∀ i, (D i).faces ⊆ L.faces)
    (e : U ≃ₜ (W × realization L)) (he : ∀ y, (e y).1 = y.val.1.1)
    (hmem : ∀ i (y : U),
      (((M.cylinderHomeomorph C hC).symm y.val).val.1.val,
        ((M.cylinderHomeomorph C hC).symm y.val).val.2) ∈ S i ↔
        (e y).2.val ∈ realization (D i)) : CompatibleFamilyProduct S W := by
  let H := M.cylinderHomeomorph C hC
  let A : Set (W × (Fin (n + 1) → ℝ)) :=
    {z | ∃ h : Fin.tail z.2 ∈ C, H ⟨z, h⟩ ∈ U}
  have hfrom (y : U) : (H.symm y.val).val ∈ A := by
    refine ⟨(H.symm y.val).property, ?_⟩
    exact (H.apply_symm_apply y.val).symm ▸ y.property
  let a : A ≃ₜ U :=
    { toFun z := ⟨H ⟨z.val, z.property.choose⟩, z.property.choose_spec⟩
      invFun y := ⟨(H.symm y.val).val, hfrom y⟩
      left_inv z := by
        apply Subtype.ext
        change (H.symm (H ⟨z.val, z.property.choose⟩)).val = z.val
        exact congrArg (Subtype.val : {z : W × (Fin (n + 1) → ℝ) // Fin.tail z.2 ∈ C} → _)
          (H.symm_apply_apply ⟨z.val, z.property.choose⟩)
      right_inv y := by
        apply Subtype.ext
        exact H.apply_symm_apply y.val
      continuous_toFun :=
        (H.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _
      continuous_invFun :=
        (continuous_subtype_val.comp (H.symm.continuous.comp continuous_subtype_val)).subtype_mk _ }
  have hSA (i : I) (z : W × (Fin (n + 1) → ℝ)) (hz : (z.1.val, z.2) ∈ S i) :
      z ∈ A := ⟨htail i z hz, hU i ⟨z, htail i z hz⟩ hz⟩
  apply compatibleFamilyProduct_of_ambient_product L W A S hSA D hD (a.trans e)
  · intro z
    exact (he (a z)).trans (M.cylinderHomeomorph_base C hC ⟨z.val, z.property.choose⟩)
  · intro i z
    have hh := hmem i (a z)
    change (((H.symm (H ⟨z.val, z.property.choose⟩)).val.1.val,
      (H.symm (H ⟨z.val, z.property.choose⟩)).val.2) ∈ S i) ↔ _ at hh
    simpa only [H.symm_apply_apply, Homeomorph.trans_apply] using hh

end

end Submission.Obl.hs304_semialgebraic_generic_simplicial_product
