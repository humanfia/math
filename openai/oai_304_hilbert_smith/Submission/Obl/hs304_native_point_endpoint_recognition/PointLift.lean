import Submission.Lib.HS304PoleRowInputs
import Submission.Obl.hs304_compact_form_lift.SheafEmbedding
import Submission.Obl.hs304_shift_dense_double_relation_reflection.Functor

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_native_point_endpoint_recognition

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304PoleRowInputs
open Submission.Lib.HS304TranslatedDuality
open Submission.Obl.hs304_shift_dense_double_relation_reflection

noncomputable section

local instance pointLiftDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance pointLiftTestTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance pointLiftPointSubsingleton : Subsingleton TestSpace.point.top :=
  ⟨fun x y => Subtype.ext ((Set.mem_singleton_iff.mp x.property).trans
    (Set.mem_singleton_iff.mp y.property).symm)⟩

/-- Neighboring translation leaves the specified geometric carrier unchanged. -/
theorem degreePush_functor {j : ℕ} (T : Geometry j) (m : ℕ) {X Y : TestSpace}
    (f : C(X.top, Y.top)) :
    (degreePush T m f).functor = (T.push X Y f).functor := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (degreePush T m f).functor = _
    exact ih

/-- The geometric ambient comparison is available in every neighboring degree. -/
def degreeUnderlyingPush {j : ℕ} (T : Geometry j) (m : ℕ) {X Y : TestSpace}
    (f : C(X.top, Y.top)) :
    (degreePush T m f).functor ⋙ testInclusion Y.top ≅
      testInclusion X.top ⋙ derivedPush (TopCat.ofHom f) :=
  eqToIso (congrArg (fun F => F ⋙ testInclusion Y.top) (degreePush_functor T m f)) ≪≫
    T.underlyingPush X Y f

/-- The point embedding is fully faithful also for each specified translated push. -/
def pointPushFullyFaithful {j : ℕ} (T : Geometry j) (m : ℕ)
    {X : TestSpace} (p : X.top) :
    (degreePush T m (ContinuousMap.const TestSpace.point.top p)).functor.FullyFaithful :=
  Submission.Obl.hs304_compact_form_lift.corePushFullyFaithful
    (TopCat.ofHom (ContinuousMap.const TestSpace.point.top p))
    (.of_subsingleton _) _ (degreeUnderlyingPush T m _)

/-- An actual point-image carrier lifts its pairing through the specified point push. -/
theorem point_form_lift {j : ℕ} (T : Geometry j) (m : ℕ) {X : TestSpace}
    (p : X.top) (A : (degreeDuality T m X).Form)
    (hA : (testInclusion TestSpace.point.top ⋙
      derivedPush (TopCat.ofHom (ContinuousMap.const TestSpace.point.top p))).essImage
      A.obj.obj) :
    ∃ B : (degreeDuality T m TestSpace.point).Form,
      Nonempty (((degreePush T m (ContinuousMap.const TestSpace.point.top p)).toDualityFunctor.mapForm
        B).Isometry A) := by
  let F := degreePush T m (ContinuousMap.const TestSpace.point.top p)
  let ff := pointPushFullyFaithful T m p
  let := ff.full
  let := ff.faithful
  obtain ⟨B, ⟨e⟩⟩ := hA
  let e' : F.functor.obj B ≅ A.obj :=
    (testInclusion X.top).preimageIso ((degreeUnderlyingPush T m _).app B ≪≫ e)
  exact ⟨liftForm F.toDualityFunctor A B e',
    ⟨liftFormIsometry F.toDualityFunctor A B e'⟩⟩

/-- A terminal carrier comparison transfers the actual point-image hypothesis to its form. -/
theorem terminal_point_form_lift {j : ℕ} (T : Geometry j) (m : ℕ) {X : TestSpace}
    (p : X.top) (f : C(X.top, X.top))
    (E : ExactDualityFunctor (degreeDuality T m X) (degreeDuality T m X))
    (e : E.functor ≅ (degreePush T m f).functor)
    (A : (degreeDuality T m X).Form)
    (hA : (testInclusion TestSpace.point.top ⋙
      derivedPush (TopCat.ofHom (ContinuousMap.const TestSpace.point.top p))).essImage
      ((derivedPush (TopCat.ofHom f)).obj A.obj.obj)) :
    ∃ B : (degreeDuality T m TestSpace.point).Form,
      Nonempty (((degreePush T m (ContinuousMap.const TestSpace.point.top p)).toDualityFunctor.mapForm
        B).Isometry (E.toDualityFunctor.mapForm A)) := by
  apply point_form_lift T m p (E.toDualityFunctor.mapForm A)
  exact Functor.essImage.ofIso
    ((testInclusion X.top).mapIso (e.app A.obj) ≪≫
      (degreeUnderlyingPush T m f).app A.obj).symm hA

/-- A carrier isomorphism to the identity lets every form lift through the functor. -/
theorem identity_form_lift {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
    {D : Duality C} (F : DualityFunctor D D) (e : F.functor ≅ 𝟭 C) (A : D.Form) :
    ∃ B : D.Form, B.obj = A.obj ∧ Nonempty ((F.mapForm B).Isometry A) := by
  let ff := (Functor.FullyFaithful.ofFullyFaithful (𝟭 C)).ofIso e.symm
  let := ff.full
  let := ff.faithful
  exact ⟨liftForm F A A.obj (e.app A.obj), rfl,
    ⟨liftFormIsometry F A A.obj (e.app A.obj)⟩⟩

end
end Submission.Obl.hs304_native_point_endpoint_recognition
