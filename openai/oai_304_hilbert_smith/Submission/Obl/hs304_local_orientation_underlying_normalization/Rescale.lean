import Submission.Lib.HS304FiniteConstantForms
import Submission.Lib.HS304CategoricalForms.ScalarForms

set_option autoImplicit false
set_option linter.unusedVariables false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_local_orientation_underlying_normalization

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance rescaleDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance rescaleAmbientLinear (X : TopCat.{0}) : Linear ℝ (Ambient X) := ambientLinear X
local instance rescaleLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated :=
  L.triangulated

/-- A uniform nonzero scalar preserves natural invertibility. -/
def rescaleIso {C : Type*} [Category* C] [Preadditive C] [Linear ℝ C]
    {A B : C} (c : ℝ) (hc : c ≠ 0) (e : A ≅ B) : A ≅ B :=
  Submission.Lib.HS304CategoricalForms.Duality.scalarIso c hc A ≪≫ e

variable {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)

/-- Replacing only the underlying proper comparisons leaves every geometric
operation and duality comparison literally fixed. -/
def rescaledTheory
    (c : ∀ (X Y : TestSpace) (f : C(X.top, Y.top)) (hf : IsProperMap f), ℝ)
    (hc : ∀ (X Y : TestSpace) (f : C(X.top, Y.top)) (hf : IsProperMap f), c X Y f hf ≠ 0) :
    LocalTheory j L :=
  { M with properUnderlying := fun X Y f hf =>
      rescaleIso (c X Y f hf) (hc X Y f hf) (M.properUnderlying X Y f hf) }

/-- The canonical homeomorphism identification acquires exactly the scalar
used on the proper underlying natural isomorphism. -/
theorem canonicalHomeoIso_rescaled
    (c : ∀ (X Y : TestSpace) (f : C(X.top, Y.top)) (hf : IsProperMap f), ℝ)
    (hc : ∀ (X Y : TestSpace) (f : C(X.top, Y.top)) (hf : IsProperMap f), c X Y f hf ≠ 0)
    (U V : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    (g : U ≃ₜ V) (hg : IsProperMap (g : C(U, V))) :
    (canonicalHomeoIso (rescaledTheory M c hc) U V g hg).hom =
      c (TestSpace.euclideanOpen (2 * j + 3) U)
        (TestSpace.euclideanOpen (2 * j + 3) V) (g : C(U, V)) hg •
      (canonicalHomeoIso M U V g hg).hom := by
  apply (localInclusion (L (TestSpace.euclideanOpen (2 * j + 3) V))).map_injective
  rw [Functor.map_smul]
  simp only [canonicalHomeoIso, Functor.preimageIso_hom, Functor.map_preimage,
    rescaledTheory, rescaleIso,
    Submission.Lib.HS304CategoricalForms.Duality.scalarIso,
    Iso.trans_hom, Iso.app_hom, NatTrans.app_smul, finiteRealIso,
    Linear.smul_comp, Category.id_comp]

end
end Submission.Obl.hs304_local_orientation_underlying_normalization
