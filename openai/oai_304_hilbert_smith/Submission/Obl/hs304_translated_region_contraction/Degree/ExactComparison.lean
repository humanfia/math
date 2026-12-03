-- Adapted from this LOT tree, o242 (hs304_translated_pole_localization_data), branch x1196
-- at e6f20f1f, file ExactComparison.lean; only the namespace and module paths are changed.
-- Credits of that file, if any, follow.
import Submission.Lib.HS304WittBridge
import Submission.Obl.hs304_translated_region_contraction.Degree.ShiftCompatibility

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

namespace Submission.Obl.hs304_translated_region_contraction

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304WittBridge.Witt.SharedBridge
open scoped ZeroObject

noncomputable section

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]
    {B : Type u₂} [Category.{v₂} B] [HasShift B ℤ] [Preadditive B]
    [∀ n : ℤ, (shiftFunctor B n).Additive] [HasZeroObject B] [Pretriangulated B]
    {D : Duality C} {E : Duality B}
    (F : DualityFunctor D E) [F.functor.CommShift ℤ] [F.functor.Additive]

local instance sourceDualShift : D.functor.CommShift ℤ := D.commShift
local instance targetDualShift : E.functor.CommShift ℤ := E.commShift
local instance sourceParentShift : (parentDuality D).functor.CommShift ℤ := D.commShift
local instance targetParentShift : (parentDuality E).functor.CommShift ℤ := E.commShift
local instance parentFunctorShift : (parentFunctor F).functor.CommShift ℤ :=
  inferInstanceAs (F.functor.CommShift ℤ)

variable (hF : (parentFunctor F).Exact)

/-- An exact categorical duality comparison determines a comparison of the
two ordinary mapped opposite triangles before any shift compatibility is used. -/
def comparisonOnOppositeTriangle (T : Triangle C) :
    (D.functor ⋙ F.functor).mapTriangle.obj
        ((triangleOpEquivalence C).functor.obj (op T)) ≅
      (F.functor.op ⋙ E.functor).mapTriangle.obj
        ((triangleOpEquivalence C).functor.obj (op T)) := by
  letI := hF
  let OT := (triangleOpEquivalence C).functor.obj (op T)
  exact (Functor.mapTriangleCompIso D.functor F.functor).app OT ≪≫
    (parentFunctor F).dualTriangleComparison T ≪≫
    E.functor.mapTriangle.mapIso
      (F.functor.mapTriangleOpCompTriangleOpEquivalenceFunctorApp T) ≪≫
    (Functor.mapTriangleCompIso F.functor.op E.functor).symm.app OT

theorem comparisonOnOppositeTriangle_components (T : Triangle C) :
    (comparisonOnOppositeTriangle F hF T).hom.hom₁ = (F.compare T.obj₃).hom ∧
      (comparisonOnOppositeTriangle F hF T).hom.hom₃ = (F.compare T.obj₁).hom := by
  constructor
  · change (𝟙 _ ≫ (F.compare T.obj₃).hom ≫ E.functor.map (𝟙 _) ≫ 𝟙 _) = _
    simp
  · change (𝟙 _ ≫ (F.compare T.obj₁).hom ≫ E.functor.map (𝟙 _) ≫ 𝟙 _) = _
    simp

include hF in
/-- The exact connecting square gives the native comparison's full
integer shift compatibility. The generating square is read from a triangle
whose connecting arrow is invertible. -/
theorem comparison_shift_of_categoricalExact : NatTrans.CommShift F.comparison.hom ℤ := by
  apply shiftCompatibility_of_one
  constructor
  ext X
  let T : Triangle C := Triangle.mk (0 : X.unop⟦(-1 : ℤ)⟧ ⟶ 0)
    (0 : (0 : C) ⟶ X.unop) (shiftNegShift X.unop (1 : ℤ)).inv
  let OT := (triangleOpEquivalence C).functor.obj (op T)
  let e := comparisonOnOppositeTriangle F hF T
  have he := e.hom.comm₃
  rw [(comparisonOnOppositeTriangle_components F hF T).1,
    (comparisonOnOppositeTriangle_components F hF T).2] at he
  haveI : IsIso OT.mor₃ := by
    dsimp [OT, T, triangleOpEquivalence, TriangleOpEquivalence.functor]
    infer_instance
  have hn := F.comparison.hom.naturality OT.mor₃
  simp only [Functor.mapTriangle_obj, Triangle.mk_mor₃, Category.assoc] at he
  change (D.functor ⋙ F.functor).map OT.mor₃ ≫
      ((D.functor ⋙ F.functor).commShiftIso (1 : ℤ)).hom.app X ≫
        (F.comparison.hom.app X)⟦(1 : ℤ)⟧' =
    F.comparison.hom.app OT.obj₃ ≫ (F.functor.op ⋙ E.functor).map OT.mor₃ ≫
      ((F.functor.op ⋙ E.functor).commShiftIso (1 : ℤ)).hom.app X at he
  change (D.functor ⋙ F.functor).map OT.mor₃ ≫
      F.comparison.hom.app (X⟦(1 : ℤ)⟧) =
    F.comparison.hom.app OT.obj₃ ≫ (F.functor.op ⋙ E.functor).map OT.mor₃ at hn
  have hn' : (D.functor ⋙ F.functor).map OT.mor₃ ≫
        F.comparison.hom.app (X⟦(1 : ℤ)⟧) ≫
          ((F.functor.op ⋙ E.functor).commShiftIso (1 : ℤ)).hom.app X =
      F.comparison.hom.app OT.obj₃ ≫ (F.functor.op ⋙ E.functor).map OT.mor₃ ≫
        ((F.functor.op ⋙ E.functor).commShiftIso (1 : ℤ)).hom.app X := by
    simpa only [Category.assoc] using congrArg
      (fun z => z ≫ ((F.functor.op ⋙ E.functor).commShiftIso (1 : ℤ)).hom.app X) hn
  let i := (D.functor ⋙ F.functor).mapIso (asIso OT.mor₃)
  have hi := congrArg (fun z => i.inv ≫ z) (he.trans hn'.symm)
  change i.inv ≫ (i.hom ≫ _) = i.inv ≫ (i.hom ≫ _) at hi
  simp only [← Category.assoc, i.inv_hom_id, Category.id_comp] at hi
  simpa only [OT, T, triangleOpEquivalence, TriangleOpEquivalence.functor,
    Functor.comp_obj, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app] using hi

/-- The categorical and native exact-functor structures carry the same
signed connecting information, also in every translated degree. -/
def nativeExactOfCategoricalExact : ExactDualityFunctor D E where
  functor := F.functor
  comparison := F.comparison
  coherent := F.coherent
  additive := inferInstanceAs F.functor.Additive
  commShift := inferInstanceAs (F.functor.CommShift ℤ)
  distinguished := by
    letI : F.functor.IsTriangulated := hF.triangulated
    exact F.functor.map_distinguished
  comparisonShift := comparison_shift_of_categoricalExact F hF

end

end Submission.Obl.hs304_translated_region_contraction
