-- Adapted from: here:o028
import Submission.Lib.HS304SheafWitt.Local

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Lib.HS304SheafWitt

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

noncomputable section

local instance (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance (X : TopCat.{0}) : Linear ℝ (Ambient X) := ambientLinear X
local instance {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated := L.triangulated

abbrev realLine : FGModuleCat.{0} ℝ := FGModuleCat.of ℝ ℝ

/-- The actual positive real pairing x*y, as a map to the linear dual. -/
def realLinePairing : realLine ⟶ finiteVectorDual.obj (op realLine) :=
  FGModuleCat.ofHom (LinearMap.mul ℝ ℝ)

variable {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)

/-- The actual finite real constant object is canonically the real constant sheaf. -/
def finiteRealIso (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3)))) :
    (localInclusion (L (TestSpace.euclideanOpen (2 * j + 3) U))).obj
      ((M.finiteConstants U).obj realLine) ≅
    realConstantComplex (TestSpace.euclideanOpen (2 * j + 3) U).top :=
  (M.finiteConstantsUnderlying U).app realLine

/-- The orientation line has its actual positive evaluation pairing. -/
structure LocalLineForm (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3)))) where
  pairing : (M.finiteConstants U).obj realLine ≅
    (M.duality (TestSpace.euclideanOpen (2 * j + 3) U)).obj ((M.finiteConstants U).obj realLine)
  symmetric : pairing.hom =
    ((M.duality (TestSpace.euclideanOpen (2 * j + 3) U)).eta
      ((M.finiteConstants U).obj realLine)).hom ≫
    (M.duality (TestSpace.euclideanOpen (2 * j + 3) U)).map pairing.hom
  positive : pairing.hom = (M.finiteConstants U).map realLinePairing ≫
    ((M.finiteDualComparison U).app (op realLine)).hom

def LocalLineForm.toForm {U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3)))}
    (A : LocalLineForm M U) : (M.duality (TestSpace.euclideanOpen (2 * j + 3) U)).Form where
  obj := (M.finiteConstants U).obj realLine
  pairing := A.pairing
  symmetric := A.symmetric

/-- The underlying isomorphism is forced by the actual constant-coefficient
map and the actual derived-functor unit. It cannot rescale the coefficient one. -/
def canonicalHomeoIso
    (U V : Opens (EuclideanSpace ℝ (Fin (2 * j + 3)))) (g : U ≃ₜ V)
    (hg : IsProperMap (g : C(U, V))) :
    (M.proper (TestSpace.euclideanOpen (2 * j + 3) U)
      (TestSpace.euclideanOpen (2 * j + 3) V) (g : C(U, V)) hg).functor.obj
      ((M.finiteConstants U).obj realLine) ≅ (M.finiteConstants V).obj realLine := by
  let f : (TestSpace.euclideanOpen (2 * j + 3) U).top ⟶
      (TestSpace.euclideanOpen (2 * j + 3) V).top := TopCat.ofHom (g : C(U, V))
  letI : IsIso (canonicalConstantPush f) :=
    M.homeoConstantIso (TestSpace.euclideanOpen (2 * j + 3) U)
      (TestSpace.euclideanOpen (2 * j + 3) V) g
  exact (localInclusion (L (TestSpace.euclideanOpen (2 * j + 3) V))).preimageIso
    ((M.properUnderlying (TestSpace.euclideanOpen (2 * j + 3) U)
      (TestSpace.euclideanOpen (2 * j + 3) V) (g : C(U, V)) hg).app ((M.finiteConstants U).obj realLine) ≪≫
      (derivedPush f).mapIso (finiteRealIso M U) ≪≫
      (asIso (canonicalConstantPush f)).symm ≪≫
      (finiteRealIso M V).symm)

/-- The sheaf orientation consequence of the square-homeomorphism hypothesis.
Its isometry uses the canonical coefficient identification above, not an
arbitrary positive rescaling. No p-adic group or character partition occurs. -/
structure OrientationTransport (j : ℕ) (L : ∀ X : TestSpace, LocalCategoryData X)
    (M : LocalTheory j L) where
  line : ∀ U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))), LocalLineForm M U
  square : ∀ (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3)))), _root_.IsConnected (U : Set (EuclideanSpace ℝ (Fin (2 * j + 3)))) →
    ∀ (r : U ≃ₜ U) (hr : IsProperMap ((r.trans r) : C(U, U))),
    (canonicalHomeoIso M U U (r.trans r) hr).hom ≫ (line U).pairing.hom ≫
      (M.duality (TestSpace.euclideanOpen (2 * j + 3) U)).map
        (canonicalHomeoIso M U U (r.trans r) hr).hom =
    ((M.proper (TestSpace.euclideanOpen (2 * j + 3) U)
      (TestSpace.euclideanOpen (2 * j + 3) U) ((r.trans r) : C(U, U)) hr).toDualityFunctor.mapForm
        (line U).toForm).pairing.hom

end
end Submission.Lib.HS304SheafWitt
