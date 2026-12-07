-- Adapted from: here:o004
import Submission.Lib.HS304CategoricalForms.DualityFunctor
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

/-! Involutive dualities are equivalences and restrict to stable full subcategories. -/

namespace Submission.Lib.HS304CategoricalForms

open scoped Submission.Lib.HS304CategoricalForms.Duality

open CategoryTheory Opposite

universe v u

variable {C : Type u} [Category.{v} C]

namespace Duality

variable (D : Duality C)

/-- Inverting the contravariant map by biduality. -/
def preimageMap {X Y : C} (f : D.obj X ⟶ D.obj Y) : Y ⟶ X :=
  (D.eta Y).hom ≫ D.map f ≫ (D.eta X).inv

@[simp] theorem map_preimageMap {X Y : C} (f : D.obj X ⟶ D.obj Y) :
    D.map (D.preimageMap f) = f := by
  apply D.map_injective
  apply (cancel_epi (D.eta Y).hom).mp
  rw [← D.bidual_naturality]
  simp only [preimageMap, Category.assoc, Iso.inv_hom_id, Category.comp_id]

scoped instance functor_faithful : D.functor.Faithful where
  map_injective {X Y} f g h := by
    apply Quiver.Hom.unop_inj
    exact D.map_injective h

scoped instance functor_full : D.functor.Full where
  map_surjective f := ⟨(D.preimageMap f).op, D.map_preimageMap f⟩

scoped instance functor_essSurj : D.functor.EssSurj where
  mem_essImage X := ⟨op (D.obj X), ⟨(D.eta X).symm⟩⟩

scoped instance functor_isEquivalence : D.functor.IsEquivalence where

/-- The equivalence determined by a coherent involutive duality. -/
noncomputable def equivalence : Cᵒᵖ ≌ C := D.functor.asEquivalence

variable (P : ObjectProperty C) (hP : ∀ X : C, P X → P (D.obj X))

/-- The actual restriction of the given dual functor. -/
noncomputable def restrictedFunctor : P.FullSubcategoryᵒᵖ ⥤ P.FullSubcategory :=
  P.lift (P.ι.op ⋙ D.functor) (fun X => hP X.unop.obj X.unop.property)

/-- Biduality is inherited through the fully faithful inclusion. -/
noncomputable def restrictedBidual :
    𝟭 P.FullSubcategory ≅ (D.restrictedFunctor P hP).rightOp ⋙ D.restrictedFunctor P hP :=
  NatIso.ofComponents (fun X => ObjectProperty.isoMk P (D.eta X.obj)) (by
    intro X Y f
    apply P.ι.map_injective
    exact D.bidual_naturality f.hom)

/-- A full subcategory stable under the dual inherits the coherent duality. -/
noncomputable def restrict : Duality P.FullSubcategory where
  functor := D.restrictedFunctor P hP
  bidual := D.restrictedBidual P hP
  coherence := by
    intro X
    apply P.ι.map_injective
    exact D.coherence X.obj

/-- The inclusion preserves the inherited duality, with its actual identity comparison. -/
noncomputable def inclusion : DualityFunctor (D.restrict P hP) D where
  functor := P.ι
  comparison := Iso.refl _
  coherent := by
    intro X
    change (D.eta X.obj).hom ≫ 𝟙 _ = (D.eta X.obj).hom ≫ D.map (𝟙 _)
    rw [D.map_id]

noncomputable scoped instance restrictedFunctor_additive [Preadditive C] [D.functor.Additive] :
    (D.restrictedFunctor P hP).Additive where
  map_add {X Y} f g := by
    apply P.ι.map_injective
    change D.map (f.unop.hom + g.unop.hom) = D.map f.unop.hom + D.map g.unop.hom
    exact Duality.Form.map_add _ _

end Duality
end Submission.Lib.HS304CategoricalForms
