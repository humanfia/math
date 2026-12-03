-- Adapted from: here:o004
import Submission.Lib.HS304CategoricalForms.Duality
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.ObjectProperty.Retract
import Mathlib.CategoryTheory.MorphismProperty.Retract

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

/-! Restrict an ambient biduality operation to its actual reflexive objects.
The ambient biduality map need not be invertible. -/

namespace Submission.Lib.HS304CategoricalForms

open CategoryTheory Opposite

universe v u

variable (C : Type u) [Category.{v} C]

/-- A contravariant operation with a coherent, possibly noninvertible,
natural evaluation into its double dual. -/
structure Biduality where
  functor : Cᵒᵖ ⥤ C
  evaluation : 𝟭 C ⟶ functor.rightOp ⋙ functor
  coherence : ∀ X : C,
    evaluation.app (functor.obj (op X)) ≫ functor.map (evaluation.app X).op = 𝟙 _

variable {C}

namespace Biduality

variable (D : Biduality C)

abbrev obj (X : C) : C := D.functor.obj (op X)
abbrev map {X Y : C} (f : X ⟶ Y) : D.obj Y ⟶ D.obj X := D.functor.map f.op

/-- Reflexivity means invertibility of this specific evaluation map. -/
def reflexive : ObjectProperty C := fun X => IsIso (D.evaluation.app X)

/-- Reflexivity transfers to actual retracts by naturality of evaluation. -/
theorem reflexive_of_retract {X Y : C} (r : Retract X Y) (hY : D.reflexive Y) :
    D.reflexive X :=
  MorphismProperty.of_retract (P := MorphismProperty.isomorphisms C)
    (D.evaluation.retractArrowApp r) hY

scoped instance reflexive_stableUnderRetracts : D.reflexive.IsStableUnderRetracts where
  of_retract := D.reflexive_of_retract

/-- The coherence triangle makes the dual of a reflexive object reflexive. -/
theorem reflexive_dual (X : C) (hX : D.reflexive X) : D.reflexive (D.obj X) := by
  have : IsIso (D.evaluation.app X) := hX
  have : IsIso (D.functor.map (D.evaluation.app X).op) := inferInstance
  have h : D.evaluation.app (D.obj X) = inv (D.functor.map (D.evaluation.app X).op) := by
    apply (cancel_mono (D.functor.map (D.evaluation.app X).op)).mp
    rw [D.coherence, IsIso.inv_hom_id]
  change IsIso (D.evaluation.app (D.obj X))
  rw [h]
  infer_instance

/-- The ambient functor restricted to its reflexive objects. -/
noncomputable def reflexiveFunctor : D.reflexive.FullSubcategoryᵒᵖ ⥤ D.reflexive.FullSubcategory :=
  D.reflexive.lift (D.reflexive.ι.op ⋙ D.functor)
    (fun X => D.reflexive_dual X.unop.obj X.unop.property)

/-- The inherited biduality is the actual ambient evaluation. -/
noncomputable def reflexiveBidual :
    𝟭 D.reflexive.FullSubcategory ≅ D.reflexiveFunctor.rightOp ⋙ D.reflexiveFunctor :=
  NatIso.ofComponents (fun X => by
    let ηX : X.obj ≅ D.obj (D.obj X.obj) :=
      @asIso _ _ _ _ (D.evaluation.app X.obj) X.property
    exact ObjectProperty.isoMk D.reflexive ηX) (by
      intro X Y f
      apply D.reflexive.ι.map_injective
      exact D.evaluation.naturality f.hom)

/-- Coherent duality holds on the full reflexive subcategory, without
asserting reflexivity of any other ambient object. -/
noncomputable def onReflexive : Duality D.reflexive.FullSubcategory where
  functor := D.reflexiveFunctor
  bidual := D.reflexiveBidual
  coherence := by
    intro X
    apply D.reflexive.ι.map_injective
    change D.evaluation.app (D.obj X.obj) ≫ D.functor.map (D.evaluation.app X.obj).op = 𝟙 _
    exact D.coherence X.obj

noncomputable scoped instance reflexiveFunctor_additive [Preadditive C] [D.functor.Additive] :
    D.reflexiveFunctor.Additive where
  map_add {X Y} f g := by
    apply D.reflexive.ι.map_injective
    change D.functor.map (f.unop.hom + g.unop.hom).op =
      D.functor.map f.unop.hom.op + D.functor.map g.unop.hom.op
    simp only [op_add, Functor.map_add]

/-- An actual nonsingular symmetric pairing in the ambient category. -/
structure Form where
  obj : C
  pairing : obj ≅ D.obj obj
  symmetric : pairing.hom = D.evaluation.app obj ≫ D.map pairing.hom

namespace Form

variable {D} (A : D.Form)

/-- A nonsingular symmetric pairing forces its own object to be reflexive. -/
theorem reflexive : D.reflexive A.obj := by
  have : IsIso (D.map A.pairing.hom) := inferInstance
  have h : D.evaluation.app A.obj = A.pairing.hom ≫ inv (D.map A.pairing.hom) := by
    apply (cancel_mono (D.map A.pairing.hom)).mp
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    exact A.symmetric.symm
  change IsIso (D.evaluation.app A.obj)
  rw [h]
  infer_instance

/-- The same actual ambient form, now in the full reflexive category with
its coherent duality. -/
noncomputable def toReflexiveForm : D.onReflexive.Form where
  obj := ⟨A.obj, A.reflexive⟩
  pairing := ObjectProperty.isoMk D.reflexive A.pairing
  symmetric := by
    apply D.reflexive.ι.map_injective
    exact A.symmetric

end Form

end Biduality
end Submission.Lib.HS304CategoricalForms
