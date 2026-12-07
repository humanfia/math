import Submission.Lib.HS304CategoricalForms.ReflexiveDuality
import Submission.Lib.HS304SheafWitt.Forms
import Mathlib.CategoryTheory.Triangulated.Subcategory
import Mathlib.CategoryTheory.MorphismProperty.Retract
import Mathlib.CategoryTheory.Triangulated.Opposite.Functor

/-! The invertibility locus of an exact natural evaluation is thick. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_local_verdier_theory_exists

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CategoryTheory.Pretriangulated.Opposite
open scoped ZeroObject

noncomputable section

universe v u v' u'

variable {C : Type u} [Category.{v} C] {B : Type u'} [Category.{v'} B]
  {F G : C ⥤ B} (η : F ⟶ G)

/-- Invertibility of the specified component, rather than existence of some isomorphism. -/
def isoLocus : ObjectProperty C := fun X => IsIso (η.app X)

/-- The naturality square makes evaluation on a retract a retract of evaluation. -/
theorem isoLocus_retracts : (isoLocus η).IsStableUnderRetracts where
  of_retract r hY :=
    MorphismProperty.of_retract (P := MorphismProperty.isomorphisms B)
      (η.retractArrowApp r) hY

section Triangulated

variable [HasShift C ℤ] [HasShift B ℤ]
  [HasZeroObject C] [HasZeroObject B] [Preadditive C] [Preadditive B]
  [∀ n : ℤ, (shiftFunctor C n).Additive]
  [∀ n : ℤ, (shiftFunctor B n).Additive]
  [Pretriangulated C] [Pretriangulated B]
  [F.CommShift ℤ] [G.CommShift ℤ]
  [F.IsTriangulated] [G.IsTriangulated] [NatTrans.CommShift η ℤ]

/-- Exact natural transformations give actual morphisms of distinguished triangles. -/
def evaluationTriangleMorphism (T : Triangle C) :
    F.mapTriangle.obj T ⟶ G.mapTriangle.obj T where
  hom₁ := η.app T.obj₁
  hom₂ := η.app T.obj₂
  hom₃ := η.app T.obj₃
  comm₁ := η.naturality T.mor₁
  comm₂ := η.naturality T.mor₂
  comm₃ := by
    dsimp
    rw [Category.assoc, NatTrans.shift_app_comm, ← Category.assoc,
      η.naturality, Category.assoc]

/-- The reflexive objects are closed under shifts and distinguished triangles. -/
theorem isoLocus_triangulated : (isoLocus η).IsTriangulated where
  exists_zero := ⟨0, isZero_zero C,
    (F.map_isZero (isZero_zero C)).isIso (G.map_isZero (isZero_zero C)) (η.app 0)⟩
  isStableUnderShiftBy n := ⟨fun X hX => by
    haveI : IsIso (η.app X) := hX
    change IsIso (η.app (X⟦n⟧))
    rw [NatTrans.app_shift]
    infer_instance⟩
  ext₂' T hT h₁ h₃ := by
    refine ⟨T.obj₂, ?_, ⟨Iso.refl _⟩⟩
    exact isIso₂_of_isIso₁₃ (evaluationTriangleMorphism η T)
      (F.map_distinguished T hT) (G.map_distinguished T hT) h₁ h₃

end Triangulated

section Biduality

variable [Preadditive C] [HasShift C ℤ]
  (D : Submission.Lib.HS304CategoricalForms.Biduality C)
  [D.functor.Additive] [D.functor.CommShift ℤ]
  [D.reflexive.IsStableUnderShift ℤ]

open scoped Submission.Lib.HS304CategoricalForms.Biduality

/-- A coherent operation becomes a shift-compatible duality on its reflexive objects. -/
def reflexiveDuality : Submission.Lib.HS304SheafWitt.Duality D.reflexive.FullSubcategory where
  functor := D.reflexiveFunctor
  bidual := D.reflexiveBidual
  coherence := D.onReflexive.coherence
  additive := inferInstance
  commShift := ObjectProperty.commShiftLift D.reflexive (D.reflexive.ι.op ⋙ D.functor) _

variable [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [D.reflexive.IsTriangulated] [D.functor.IsTriangulated]

/-- The same restricted duality preserves distinguished triangles. -/
theorem reflexiveDuality_distinguished (T : Triangle D.reflexive.FullSubcategory)
    (hT : T ∈ distTriang _) :
    (reflexiveDuality D).dualTriangle T ∈ distTriang _ := by
  letI := (reflexiveDuality D).commShift
  haveI : (reflexiveDuality D).functor.IsTriangulated := by
    change (D.reflexive.lift (D.reflexive.ι.op ⋙ D.functor) _).IsTriangulated
    infer_instance
  exact (reflexiveDuality D).functor.map_distinguished _ (op_distinguished T hT)

end Biduality

end

end Submission.Obl.hs304_local_verdier_theory_exists
