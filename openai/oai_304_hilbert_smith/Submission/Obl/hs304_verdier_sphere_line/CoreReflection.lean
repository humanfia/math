import Submission.Obl.hs304_verdier_sphere_line.FormReflection
import Submission.Obl.hs304_verdier_sphere_line.SphereObject

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_verdier_sphere_line

open CategoryTheory
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance coreReflectionDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance coreReflectionTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance coreReflectionLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated :=
  L.triangulated

local instance coreToLocal_full {X : TestSpace} (L : LocalCategoryData X) :
    (coreToLocal L).Full where
  map_surjective f := ⟨ObjectProperty.homMk f.hom, rfl⟩

local instance coreToLocal_faithful {X : TestSpace} (L : LocalCategoryData X) :
    (coreToLocal L).Faithful where
  map_injective h := ObjectProperty.hom_ext _ (congrArg (fun f => f.hom) h)

/-- Any local sphere form on the actual constant object lifts through the given core comparison. -/
theorem coreSphereForm_of_local (n : ℕ) (L : LocalCategoryData (TestSpace.sphere n))
    (D : Duality (TestCategory (TestSpace.sphere n).top))
    (E : Duality (LocalCategory L)) (F : DualityFunctor D E)
    (u : F.functor ≅ coreToLocal L) (A : E.Form)
    (a : (localInclusion L).obj A.obj ≅ realConstantComplex (TestSpace.sphere n).top) :
    Nonempty (Σ' o : D.Form,
      (testInclusion (TestSpace.sphere n).top).obj o.obj ≅
        realConstantComplex (TestSpace.sphere n).top) := by
  haveI : F.functor.Full := Functor.Full.of_iso u.symm
  haveI : F.functor.Faithful := Functor.Faithful.of_iso u.symm
  let b : F.functor.obj (sphereConstant n) ≅ A.obj :=
    u.app (sphereConstant n) ≪≫ (localInclusion L).preimageIso a.symm
  exact ⟨reflectForm F (sphereConstant n) A b, Iso.refl _⟩

end

end Submission.Obl.hs304_verdier_sphere_line
