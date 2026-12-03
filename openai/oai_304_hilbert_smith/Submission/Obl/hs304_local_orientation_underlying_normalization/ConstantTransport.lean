import Submission.Obl.hs304_local_orientation_underlying_normalization.Rescale

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_local_orientation_underlying_normalization

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance transportDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance transportAmbientLinear (X : TopCat.{0}) : Linear ℝ (Ambient X) := ambientLinear X
local instance transportLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated :=
  L.triangulated

variable {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)

/-- The canonical constant identification for arbitrary local presentations
of the actual real constant complexes. -/
def constantTransport {X Y : TestSpace} (f : C(X.top, Y.top)) (hf : IsProperMap f)
    (hconst : IsIso (canonicalConstantPush (TopCat.ofHom f)))
    (A : LocalCategory (L X)) (B : LocalCategory (L Y))
    (eA : (localInclusion (L X)).obj A ≅ realConstantComplex X.top)
    (eB : (localInclusion (L Y)).obj B ≅ realConstantComplex Y.top) :
    (M.proper X Y f hf).functor.obj A ≅ B := by
  letI := hconst
  exact (localInclusion (L Y)).preimageIso
    ((M.properUnderlying X Y f hf).app A ≪≫
      (derivedPush (TopCat.ofHom f)).mapIso eA ≪≫
      (asIso (canonicalConstantPush (TopCat.ofHom f))).symm ≪≫ eB.symm)

/-- The underlying map of the general constant transport. -/
theorem constantTransport_underlying {X Y : TestSpace} (f : C(X.top, Y.top))
    (hf : IsProperMap f) (hconst : IsIso (canonicalConstantPush (TopCat.ofHom f)))
    (A : LocalCategory (L X)) (B : LocalCategory (L Y))
    (eA : (localInclusion (L X)).obj A ≅ realConstantComplex X.top)
    (eB : (localInclusion (L Y)).obj B ≅ realConstantComplex Y.top) :
    (localInclusion (L Y)).map (constantTransport M f hf hconst A B eA eB).hom =
      ((M.properUnderlying X Y f hf).app A).hom ≫
        (derivedPush (TopCat.ofHom f)).map eA.hom ≫
          inv (canonicalConstantPush (TopCat.ofHom f)) ≫ eB.inv := by
  let _ := hconst
  simp only [constantTransport, Functor.preimageIso_hom, Functor.map_preimage,
    Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, asIso_inv]

/-- At finite real constants the general transport is the specified one. -/
theorem canonicalHomeoIso_eq_constantTransport
    (U V : Opens (EuclideanSpace ℝ (Fin (2 * j + 3)))) (g : U ≃ₜ V)
    (hg : IsProperMap (g : C(U, V))) :
    canonicalHomeoIso M U V g hg =
      constantTransport M
        (X := TestSpace.euclideanOpen (2 * j + 3) U)
        (Y := TestSpace.euclideanOpen (2 * j + 3) V) (g : C(U, V)) hg
        (M.homeoConstantIso (TestSpace.euclideanOpen (2 * j + 3) U)
          (TestSpace.euclideanOpen (2 * j + 3) V) g)
        ((M.finiteConstants U).obj realLine) ((M.finiteConstants V).obj realLine)
        (finiteRealIso M U) (finiteRealIso M V) := rfl

/-- A change between two actual constant presentations. -/
def constantChangeIso {X : TestSpace} (A B : LocalCategory (L X))
    (eA : (localInclusion (L X)).obj A ≅ realConstantComplex X.top)
    (eB : (localInclusion (L X)).obj B ≅ realConstantComplex X.top) : A ≅ B :=
  (localInclusion (L X)).preimageIso (eA ≪≫ eB.symm)

/-- Constant transport is natural in changes of the local presentation. -/
theorem constantTransport_naturality {X : TestSpace} (f : C(X.top, X.top))
    (hf : IsProperMap f) (hconst : IsIso (canonicalConstantPush (TopCat.ofHom f)))
    (A B : LocalCategory (L X))
    (eA : (localInclusion (L X)).obj A ≅ realConstantComplex X.top)
    (eB : (localInclusion (L X)).obj B ≅ realConstantComplex X.top) :
    (M.proper X X f hf).functor.map (constantChangeIso A B eA eB).hom ≫
        (constantTransport M f hf hconst B B eB eB).hom =
      (constantTransport M f hf hconst A A eA eA).hom ≫
        (constantChangeIso A B eA eB).hom := by
  let v := constantChangeIso A B eA eB
  let P := (M.proper X X f hf).functor
  let J := localInclusion (L X)
  let R := derivedPush (TopCat.ofHom f)
  have hv : J.map v.hom = eA.hom ≫ eB.inv := by
    simp only [v, J, constantChangeIso, Functor.preimageIso_hom, Functor.map_preimage,
      Iso.trans_hom, Iso.symm_hom]
  have hn := (M.properUnderlying X X f hf).hom.naturality v.hom
  change J.map (P.map v.hom) ≫ ((M.properUnderlying X X f hf).app B).hom =
    ((M.properUnderlying X X f hf).app A).hom ≫ R.map (J.map v.hom) at hn
  apply J.map_injective
  dsimp only [J]
  simp only [CategoryTheory.Functor.map_comp, constantTransport_underlying]
  change J.map (P.map v.hom) ≫
      (((M.properUnderlying X X f hf).app B).hom ≫ R.map eB.hom ≫
        inv (canonicalConstantPush (TopCat.ofHom f)) ≫ eB.inv) =
    (((M.properUnderlying X X f hf).app A).hom ≫ R.map eA.hom ≫
        inv (canonicalConstantPush (TopCat.ofHom f)) ≫ eA.inv) ≫ J.map v.hom
  rw [← Category.assoc, hn, hv]
  simp only [hv, Category.assoc, ← R.map_comp, ← R.map_comp_assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id]

end
end Submission.Obl.hs304_local_orientation_underlying_normalization
