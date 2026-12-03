import Mathlib
import ChallengeDeps
import Submission.Lib.HS304PoleRowInputs
import Submission.Obl.hs304_native_point_endpoint_recognition.Assembly
set_option linter.unusedVariables false

/-!
# `Submission.hs304_native_point_endpoint_recognition`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_native_point_endpoint_recognition`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_native_point_endpoint_recognition/`
belong to this obligation.
-/

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304PoleRowInputs
open Submission.Obl.hs304_native_point_endpoint_recognition
open scoped ZeroObject

theorem Submission.hs304_native_point_endpoint_recognition : ∀ (j : ℕ) (T : Submission.Lib.HS304SheafWitt.Geometry j) (s : Bool) (n m : ℕ) (Y : Set (Submission.Lib.HS304SheafWitt.TestSpace.sphere n).top) (p : (Submission.Lib.HS304SheafWitt.TestSpace.sphere n).top) (f : ContinuousMap (Submission.Lib.HS304SheafWitt.TestSpace.sphere n).top (Submission.Lib.HS304SheafWitt.TestSpace.sphere n).top), (@id (_ → Prop) (fun [_T : ∀ X : TopCat.{0}, (Submission.Lib.HS304SheafWitt.testObjects X).IsTriangulated] => match (fun A : Submission.Lib.HS304SheafWitt.Ambient (Submission.Lib.HS304SheafWitt.TestSpace.sphere n).top => Submission.Lib.HS304PoleRowInputs.sphereObjects n s A ∧ Submission.Lib.HS304PoleRowInputs.CompactSupportIn Y A) with | N => match (Submission.Lib.HS304PoleRowInputs.degreeDuality T m (Submission.Lib.HS304SheafWitt.TestSpace.sphere n)) with | D => p ∈ Y → (∀ A : Submission.Lib.HS304SheafWitt.Ambient (Submission.Lib.HS304SheafWitt.TestSpace.sphere n).top, N A → (CategoryTheory.Functor.comp (Submission.Lib.HS304SheafWitt.testInclusion Submission.Lib.HS304SheafWitt.TestSpace.point.top) (Submission.Lib.HS304SheafWitt.derivedPush (TopCat.ofHom (ContinuousMap.const Submission.Lib.HS304SheafWitt.TestSpace.point.top p)))).essImage ((Submission.Lib.HS304SheafWitt.derivedPush (TopCat.ofHom f)).obj A)) → (∃ G E : Submission.Lib.HS304SheafWitt.ExactDualityFunctor D D, Nonempty (CategoryTheory.Iso G.functor (CategoryTheory.Functor.id _)) ∧ Nonempty (CategoryTheory.Iso E.functor (Submission.Lib.HS304PoleRowInputs.degreePush T m f).functor) ∧ ∀ A : D.Form, N A.obj.obj → Submission.Lib.HS304PoleRowInputs.NeutralDiffIn D (fun C => N C.obj) (G.toDualityFunctor.mapForm A) (E.toDualityFunctor.mapForm A)) → ∀ A : D.Form, N A.obj.obj → (∃ B : (Submission.Lib.HS304PoleRowInputs.degreeDuality T m Submission.Lib.HS304SheafWitt.TestSpace.point).Form, Submission.Lib.HS304PoleRowInputs.WittEqIn D (fun C => N C.obj) A ((Submission.Lib.HS304PoleRowInputs.degreePush T m (ContinuousMap.const Submission.Lib.HS304SheafWitt.TestSpace.point.top p)).toDualityFunctor.mapForm B)) ∧ ∃ (G : Submission.Lib.HS304SheafWitt.ExactDualityFunctor D D) (B : (Submission.Lib.HS304PoleRowInputs.degreeDuality T m Submission.Lib.HS304SheafWitt.TestSpace.point).Form), Nonempty (CategoryTheory.Iso G.functor (CategoryTheory.Functor.id _)) ∧ Submission.Lib.HS304PoleRowInputs.NeutralDiffIn D (fun C => N C.obj) (G.toDualityFunctor.mapForm A) ((Submission.Lib.HS304PoleRowInputs.degreePush T m (ContinuousMap.const Submission.Lib.HS304SheafWitt.TestSpace.point.top p)).toDualityFunctor.mapForm B) )) (fun X => Submission.Lib.HS304SheafWitt.testObjects_triangulated X) := by
  intro j T s n m Y p f
  dsimp only [id]
  intro hp himage hrel A hA
  obtain ⟨G, E, ⟨eG⟩, ⟨eE⟩, hrel⟩ := hrel
  exact endpoint_recognition T s n m Y p f himage G E eG eE hrel A hA
