import Submission.Obl.hs304_native_point_endpoint_recognition.PointLift
import Submission.Obl.hs304_native_point_endpoint_recognition.Relations
import Submission.Obl.hs304_native_point_endpoint_recognition.Support

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_native_point_endpoint_recognition

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304PoleRowInputs
open Submission.Obl.hs304_shift_dense_double_relation_reflection

noncomputable section

local instance assemblyDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance assemblyTestTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X

/-- Uniform endpoint neutrality gives both point-generation statements once the
supported neutral relation is transported and stabilized. -/
theorem endpoint_recognition {j : ℕ} (T : Geometry j) (s : Bool)
    (n m : ℕ) (Y : Set (TestSpace.sphere n).top) (p : (TestSpace.sphere n).top)
    (f : C((TestSpace.sphere n).top, (TestSpace.sphere n).top))
    (himage : ∀ A : Ambient (TestSpace.sphere n).top,
      sphereObjects n s A ∧ CompactSupportIn Y A →
      (testInclusion TestSpace.point.top ⋙
        derivedPush (TopCat.ofHom (ContinuousMap.const TestSpace.point.top p))).essImage
        ((derivedPush (TopCat.ofHom f)).obj A))
    (G E : ExactDualityFunctor (degreeDuality T m (TestSpace.sphere n))
      (degreeDuality T m (TestSpace.sphere n)))
    (eG : G.functor ≅ 𝟭 _) (eE : E.functor ≅ (degreePush T m f).functor)
    (hrel : ∀ A : (degreeDuality T m (TestSpace.sphere n)).Form,
      sphereObjects n s A.obj.obj ∧ CompactSupportIn Y A.obj.obj →
      NeutralDiffIn (degreeDuality T m (TestSpace.sphere n))
        (fun C => sphereObjects n s C.obj ∧ CompactSupportIn Y C.obj)
        (G.toDualityFunctor.mapForm A) (E.toDualityFunctor.mapForm A))
    (A : (degreeDuality T m (TestSpace.sphere n)).Form)
    (hA : sphereObjects n s A.obj.obj ∧ CompactSupportIn Y A.obj.obj) :
    (∃ B : (degreeDuality T m TestSpace.point).Form,
      WittEqIn (degreeDuality T m (TestSpace.sphere n))
        (fun C => sphereObjects n s C.obj ∧ CompactSupportIn Y C.obj) A
        ((degreePush T m (ContinuousMap.const TestSpace.point.top p)).toDualityFunctor.mapForm B)) ∧
    ∃ (G' : ExactDualityFunctor (degreeDuality T m (TestSpace.sphere n))
        (degreeDuality T m (TestSpace.sphere n)))
      (B : (degreeDuality T m TestSpace.point).Form),
      Nonempty (G'.functor ≅ 𝟭 _) ∧
      NeutralDiffIn (degreeDuality T m (TestSpace.sphere n))
        (fun C => sphereObjects n s C.obj ∧ CompactSupportIn Y C.obj)
        (G'.toDualityFunctor.mapForm A)
        ((degreePush T m (ContinuousMap.const TestSpace.point.top p)).toDualityFunctor.mapForm B) := by
  have endpoint (Q : (degreeDuality T m (TestSpace.sphere n)).Form)
      (hQ : sphereObjects n s Q.obj.obj ∧ CompactSupportIn Y Q.obj.obj) :=
    terminal_point_form_lift T m p f E eE Q (himage Q.obj.obj hQ)
  have hzero := sphere_supported_of_isZero n s Y
    (0 : TestCategory (TestSpace.sphere n).top) (isZero_zero _)
  constructor
  · obtain ⟨A₀, hobj, ⟨a⟩⟩ := identity_form_lift G.toDualityFunctor eG A
    have hA₀ : sphereObjects n s A₀.obj.obj ∧ CompactSupportIn Y A₀.obj.obj := by
      simpa only [hobj] using hA
    obtain ⟨B, ⟨b⟩⟩ := endpoint A₀ hA₀
    exact ⟨B, neutralDiffIn_wittEqIn hzero (neutralDiffIn_transport a (Form.Isometry.symm b) (hrel A₀ hA₀))⟩
  · obtain ⟨B, ⟨b⟩⟩ := endpoint A hA
    exact ⟨G, B, ⟨eG⟩, neutralDiffIn_transport (Form.Isometry.refl _) (Form.Isometry.symm b) (hrel A hA)⟩

end
end Submission.Obl.hs304_native_point_endpoint_recognition
