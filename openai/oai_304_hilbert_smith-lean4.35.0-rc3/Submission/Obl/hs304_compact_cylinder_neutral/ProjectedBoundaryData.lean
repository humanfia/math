import Submission.Obl.hs304_compact_cylinder_neutral.BoundaryData
import Submission.Obl.hs304_compact_cylinder_neutral.ProjectedTrace
import Submission.Obl.hs304_compact_cylinder_neutral.RelativeAdjunction

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compact_cylinder_neutral.AbstractCylinder

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasBinaryBiproducts C]
  {B : Type u₂} [Category.{v₂} B] [Preadditive B] [HasZeroObject B]
  [HasShift B ℤ] [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B]
  [HasBinaryBiproducts B]

noncomputable section

/-- The complete cylinder data follow from an actual boundary triangle,
its endpoint evaluations, and kernel orthogonality of the relative object.
The projected trace and the right-adjoint comparison are constructed here. -/
def CylinderData.ofProjectedBoundary (F₀ F₁ : B ⥤ C) (P : C ⥤ B)
    [P.CommShift ℤ] [P.IsTriangulated]
    (H : B ⥤ C) (a : H ⊣ P) (hu : ∀ A : B, IsIso (a.unit.app A))
    (R : B ⥤ C) (b : P ⊣ R)
    (κ₀ : F₀ ⋙ P ≅ 𝟭 B) (κ₁ : F₁ ⋙ P ≅ 𝟭 B)
    (J : B → C)
    (i : ∀ A : B, H.obj A ⟶ F₀.obj A ⊞ F₁.obj A)
    (w : ∀ A : B, F₀.obj A ⊞ F₁.obj A ⟶ J A)
    (δ : ∀ A : B, J A ⟶ (H.obj A)⟦(1 : ℤ)⟧)
    (h₀ : ∀ A : B, a.unit.app A ≫ P.map (i A ≫ biprod.fst) = (κ₀.app A).inv)
    (h₁ : ∀ A : B, a.unit.app A ≫ P.map (i A ≫ biprod.snd) = (κ₁.app A).inv)
    (hT : ∀ A : B, Triangle.mk (i A) (w A) (δ A) ∈ distTriang C)
    (hJ : ∀ A : B, kernelRightOrthogonal P (J A)) : CylinderData F₀ F₁ P := by
  haveI : IsIso a.unit := (NatTrans.isIso_iff_isIso_app a.unit).mpr hu
  haveI : IsIso b.counit :=
    (Adjunction.Triple.isIso_unit_iff_isIso_counit
      (⟨a, b⟩ : Adjunction.Triple H P R)).mp inferInstance
  have hex (A : B) := exists_unique_projected_trace P A (H.obj A) (F₀.obj A) (F₁.obj A)
    (J A) (asIso (a.unit.app A)) (κ₀.app A) (κ₁.app A)
    (i A) (w A) (δ A) (h₀ A) (h₁ A) (hT A)
  let τ (A : B) := Classical.choose (hex A)
  have hτ (A : B) := Classical.choose_spec (hex A)
  haveI (A : B) : IsIso (τ A) := (hτ A).1
  let e (A : B) : J A ≅ R.obj A := relativeTraceObjectIso b (J A) A (asIso (τ A)) (hJ A)
  have he (A : B) : P.map (e A).hom ≫ b.counit.app A = τ A :=
    relativeTraceObjectIso_counit b (J A) A (asIso (τ A)) (hJ A)
  let v (A : B) := w A ≫ (e A).hom
  have hv (A : B) : P.map (v A) ≫ b.counit.app A =
      biprod.lift (P.map biprod.fst ≫ (κ₀.app A).hom)
        (P.map biprod.snd ≫ (κ₁.app A).hom) ≫ biprod.desc (𝟙 A) (-𝟙 A) := by
    change P.map (w A ≫ (e A).hom) ≫ b.counit.app A = _
    rw [P.map_comp, Category.assoc, he]
    exact (hτ A).2.2.1
  refine CylinderData.ofBoundary F₀ F₁ P H a hu R b κ₀ κ₁ i v
    (fun A => (e A).inv ≫ δ A) ?_ ?_ ?_
  · intro A
    apply (b.homEquiv (F₀.obj A) A).symm.injective
    rw [b.homEquiv_counit, Equiv.symm_apply_apply, P.map_comp, Category.assoc, hv]
    simp only [biprod.desc_eq, Preadditive.comp_add, Preadditive.comp_neg,
      Category.assoc, biprod.lift_fst_assoc, biprod.lift_snd_assoc,
      ← P.map_comp_assoc, biprod.inl_fst, biprod.inl_snd, P.map_id, P.map_zero,
      Category.id_comp, zero_comp, comp_zero, add_zero, neg_zero, Category.comp_id]
    exact Category.comp_id _
  · intro A
    apply (b.homEquiv (F₁.obj A) A).symm.injective
    rw [b.homEquiv_counit, b.homEquiv_counit, P.map_comp, P.map_neg,
      Preadditive.neg_comp, Category.assoc, hv]
    have hc : P.map (b.homEquiv (F₁.obj A) A (κ₁.app A).hom) ≫ b.counit.app A =
        (κ₁.app A).hom :=
      (b.homEquiv_counit (g := b.homEquiv (F₁.obj A) A (κ₁.app A).hom)).symm.trans
        (Equiv.symm_apply_apply _ _)
    rw [hc]
    simp only [biprod.desc_eq, Preadditive.comp_add, Preadditive.comp_neg,
      Category.assoc, biprod.lift_fst_assoc, biprod.lift_snd_assoc,
      ← P.map_comp_assoc, biprod.inr_fst, biprod.inr_snd, P.map_id, P.map_zero,
      Category.id_comp, zero_comp, comp_zero, zero_add, neg_zero, Category.comp_id]
    exact congrArg Neg.neg (Category.comp_id _)
  · intro A
    let T := Triangle.mk (i A) (w A) (δ A)
    let T' := Triangle.mk (i A) (v A) ((e A).inv ≫ δ A)
    refine isomorphic_distinguished T (hT A) T' ?_
    refine (Triangle.isoMk T T' (Iso.refl _) (Iso.refl _) (e A) ?_ ?_ ?_).symm
    · change i A ≫ 𝟙 _ = 𝟙 _ ≫ i A
      simp
    · change w A ≫ (e A).hom = 𝟙 _ ≫ (w A ≫ (e A).hom)
      simp
    · change δ A ≫ (shiftFunctor C (1 : ℤ)).map (𝟙 _) =
        (e A).hom ≫ (e A).inv ≫ δ A
      simp

end
end Submission.Obl.hs304_compact_cylinder_neutral.AbstractCylinder
