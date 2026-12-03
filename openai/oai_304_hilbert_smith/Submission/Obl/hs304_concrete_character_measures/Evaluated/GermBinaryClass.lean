-- Binary-family bridge following internal LOT o004/x1206, c96456a9,
-- GermMeasureRefinement.lean, with the evaluation omitted from this exact calculation.
import Submission.Obl.hs304_concrete_character_measures.Evaluated.GermProjectorTransport
import Submission.Obl.hs304_concrete_character_measures.Evaluated.BinarySpectralProjectors

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Submission.Obl.hs304_concrete_character_measures.Evaluated

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304WittBridge.Witt.SharedBridge
open scoped Submission.Lib.HS304WittBridge.Witt.SharedBridge

noncomputable section

local instance germBinaryDerived (Z : TopCat.{0}) : HasDerivedCategory (RealSheaf Z) := derivedChoice Z
local instance germBinaryTests (Z : TopCat.{0}) : (testObjects Z).IsTriangulated := testObjects_triangulated Z
local instance germBinaryLocal {Z : TestSpace} (M : LocalCategoryData Z) : M.objects.IsTriangulated := M.triangulated
local instance germBinaryElementary {B : Type*} [Category* B] [Preadditive B]
    [HasShift B ℤ] [HasZeroObject B] [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B]
    (D : Submission.Lib.HS304SheafWitt.Duality B) : (elementaryDuality D).functor.Additive := D.additive

/-- The germ transport class of a single exact projector is the native class
of its complementary binary family. -/
theorem germMapClass_eq_binary {j : ℕ} {T : Geometry j} {X : TestSpace} {U : Opens X.top}
    (Q : LocalizedTheory T X U) [(supportIn T X U).IsTriangulated]
    (G : Q.Germs) (b : X.top) (hb : b ∈ U) (A : (T.duality X).Form)
    (e : End (restrictedForm T X b A).obj) (he : e ≫ e = e)
    (hs : (parentForm (T.localTheory.duality (puncture X b)) (restrictedForm T X b A)).SelfAdjoint e) :
    nativeClassMap Q.duality ((germProjectorTransport Q G b hb A).mapClass e he hs) =
      nativeProjectorClass Q.duality (Q.projection.toDualityFunctor.mapForm A)
        (G.mapProjectors Q b hb A (binarySpectralProjectors _ e he hs)) {false} := by
  unfold ProjectorTransport.mapClass
  rw [Submission.Lib.HS304CategoricalForms.projectorClass, map_add,
    nativeClassMap_formClass, nativeClassMap_formClass]
  simp only [sharedForm_parentForm]
  unfold nativeProjectorClass
  simp only [LocalizedTheory.Germs.mapProjectors, binarySpectralProjectors_false]
  rfl

end
end Submission.Obl.hs304_concrete_character_measures.Evaluated
