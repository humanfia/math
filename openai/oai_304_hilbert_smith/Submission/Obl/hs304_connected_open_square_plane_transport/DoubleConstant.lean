-- Adapted from this LOT tree, o247/x1187, commit 2a791557,
-- Submission/Obl/hs304_punctured_square_deck_isometry/DoubleConstant.lean.
-- Adapted from this LOT tree, o239/x1000, 0237a98d,
-- Submission/Obl/hs304_native_orbit_generator_isometry/DoubleConstant.lean.
import Submission.Obl.hs304_connected_open_square_plane_transport.SquareLine
import Submission.Lib.HS304OpenCoefficientTransport.CanonicalCoefficientNaturality
import Submission.Obl.hs304_native_character_projectors_of_generator.PlaneCoefficient
import Submission.Obl.hs304_shift_dense_double_relation_reflection.Functor

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_connected_open_square_plane_transport

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Submission.Lib
open Submission.Obl.hs304_native_character_projectors_of_generator
  (twoAxisCoefficientMap twoAxisCoefficientMap_isIso constantComplexFunctor_additive
    spherePlaneCoefficientMap_isIso planeRealAxis planeImaginaryAxis)
open Submission.Lib.HS304OpenCoefficientTransport
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Obl.hs304_local_orientation_underlying_normalization
open Submission.Obl.hs304_shift_dense_double_relation_reflection
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance doubleDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance doubleAmbientLinear (X : TopCat.{0}) : Linear ℝ (Ambient X) := ambientLinear X
local instance doubleLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated :=
  L.triangulated

variable {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)

/-- The fixed two-axis presentation of the orthogonal double of a local
constant real line. It uses the same real and imaginary axes as
`planeCoefficientMap`. -/
def localPlaneCoefficientMap {X : TestSpace} (L : LocalCategoryData X)
    (A : LocalCategory L)
    (e : (localInclusion L).obj A ≅ realConstantComplex X.top) :
    (localInclusion L).obj (A ⊞ A) ⟶
      (constantComplexFunctor X.top).obj HS304SheafCharacters.realComplexPlaneModule :=
  (localInclusion L).map biprod.fst ≫ e.hom ≫
      (constantComplexFunctor X.top).map realAxis +
    (localInclusion L).map biprod.snd ≫ e.hom ≫
      (constantComplexFunctor X.top).map imaginaryAxis

/-- The two actual coefficient axes give an invertible plane presentation. -/
theorem localPlaneCoefficientMap_isIso {X : TestSpace} (L : LocalCategoryData X)
    (A : LocalCategory L)
    (e : (localInclusion L).obj A ≅ realConstantComplex X.top) :
    IsIso (localPlaneCoefficientMap L A e) := by
  let _ := constantComplexFunctor_additive X.top
  exact twoAxisCoefficientMap_isIso (localInclusion L) (constantComplexFunctor X.top) A e

/-- The coefficient-plane isomorphism retains the literal two-axis map. -/
def localPlaneCoefficientIso {X : TestSpace} (L : LocalCategoryData X)
    (A : LocalCategory L)
    (e : (localInclusion L).obj A ≅ realConstantComplex X.top) :
    (localInclusion L).obj (A ⊞ A) ≅
      (constantComplexFunctor X.top).obj HS304SheafCharacters.realComplexPlaneModule := by
  letI := localPlaneCoefficientMap_isIso L A e
  exact asIso (localPlaneCoefficientMap L A e)

/-- Double the actual coefficient-one line comparison through the
specified biproduct comparison of the proper functor. -/
def doubleConstantTransport {X : TestSpace} (g : X.top ≃ₜ X.top)
    (A : LocalCategory (L X))
    (e : (localInclusion (L X)).obj A ≅ realConstantComplex X.top) :
    (M.proper X X (g : C(X.top, X.top)) g.isProperMap).functor.obj (A ⊞ A) ≅
      A ⊞ A := by
  let P := M.proper X X (g : C(X.top, X.top)) g.isProperMap
  letI := P.additive
  let k := constantTransport M (g : C(X.top, X.top)) g.isProperMap
    (M.homeoConstantIso X X g) A A e e
  exact mapBiprodIso P.toDualityFunctor A A ≪≫ biprod.mapIso k k

/-- The doubled comparison preserves the orthogonal-double pairing whenever
the coefficient-one line comparison preserves the line pairing. -/
theorem doubleConstantTransport_preserves {X : TestSpace} (g : X.top ≃ₜ X.top)
    (A : (M.duality X).Form)
    (e : (localInclusion (L X)).obj A.obj ≅ realConstantComplex X.top)
    (h :
      let k := constantTransport M (g : C(X.top, X.top)) g.isProperMap
        (M.homeoConstantIso X X g) A.obj A.obj e e
      k.hom ≫ A.pairing.hom ≫ (M.duality X).map k.hom =
        ((M.proper X X (g : C(X.top, X.top)) g.isProperMap).toDualityFunctor.mapForm A).pairing.hom) :
    (doubleConstantTransport M g A.obj e).hom ≫ (Form.orthSum A A).pairing.hom ≫
        (M.duality X).map (doubleConstantTransport M g A.obj e).hom =
      ((M.proper X X (g : C(X.top, X.top)) g.isProperMap).toDualityFunctor.mapForm
        (Form.orthSum A A)).pairing.hom := by
  let P := M.proper X X (g : C(X.top, X.top)) g.isProperMap
  let _ := P.additive
  let k := constantTransport M (g : C(X.top, X.top)) g.isProperMap
    (M.homeoConstantIso X X g) A.obj A.obj e e
  let k' : (P.toDualityFunctor.mapForm A).Isometry A := ⟨k, h⟩
  exact (Form.Isometry.trans (mapOrthSumIsometry P.toDualityFunctor A A)
    (Form.Isometry.sum k' k')).preserves

/-- The underlying doubled comparison is the canonical complex coefficient
comparison: the real and imaginary axes commute with the literal derived
coefficient-one unit. -/
theorem doubleConstantTransport_underlying {X : TestSpace} (g : X.top ≃ₜ X.top)
    (A : LocalCategory (L X))
    (e : (localInclusion (L X)).obj A ≅ realConstantComplex X.top) :
    (localInclusion (L X)).map (doubleConstantTransport M g A e).hom ≫
        localPlaneCoefficientMap (L X) A e ≫
        HS304TestTopology.canonicalConstantDerivedPush ℝ
          HS304SheafCharacters.realComplexPlaneModule (TopCat.ofHom (g : C(X.top, X.top))) =
      ((M.properUnderlying X X (g : C(X.top, X.top)) g.isProperMap).app (A ⊞ A)).hom ≫
        (derivedPush (TopCat.ofHom (g : C(X.top, X.top)))).map
          (localPlaneCoefficientMap (L X) A e) := by
  let f := (g : C(X.top, X.top))
  let P := M.proper X X f g.isProperMap
  let J := localInclusion (L X)
  let R := derivedPush (TopCat.ofHom f)
  let _ : R.Additive :=
    HS304DerivedSheaves.derivedPushforward_additive (R := ℝ) (TopCat.ofHom f)
  let K := constantComplexFunctor X.top
  let η := M.properUnderlying X X f g.isProperMap
  let c := canonicalConstantPush (TopCat.ofHom f)
  let z := HS304TestTopology.canonicalConstantDerivedPush ℝ
    HS304SheafCharacters.realComplexPlaneModule (TopCat.ofHom f)
  let _ := M.homeoConstantIso X X g
  let k := constantTransport M f g.isProperMap (M.homeoConstantIso X X g) A A e e
  let d := doubleConstantTransport M g A e
  have hk : J.map k.hom ≫ e.hom = (η.app A).hom ≫ R.map e.hom ≫ inv c := by
    rw [constantTransport_underlying]
    simp only [J, η, R, c, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hf : d.hom ≫ biprod.fst = P.functor.map biprod.fst ≫ k.hom := by
    simp only [d, doubleConstantTransport, Iso.trans_hom, mapBiprodIso,
      biprod.mapIso_hom, Category.assoc, biprod.map_fst, biprod.lift_fst_assoc]
    rfl
  have hs : d.hom ≫ biprod.snd = P.functor.map biprod.snd ≫ k.hom := by
    simp only [d, doubleConstantTransport, Iso.trans_hom, mapBiprodIso,
      biprod.mapIso_hom, Category.assoc, biprod.map_snd, biprod.lift_snd_assoc]
    rfl
  have hc (a : ModuleCat.of ℝ ℝ ⟶ HS304SheafCharacters.realComplexPlaneModule) :
      inv c ≫ K.map a ≫ z = R.map (K.map a) := by
    have hn := canonicalConstantDerivedPush_naturality ℝ (TopCat.ofHom f) a
    change K.map a ≫ z = c ≫ R.map (K.map a) at hn
    rw [hn, IsIso.inv_hom_id_assoc]
  have haxis (s : A ⊞ A ⟶ A) (hs : d.hom ≫ s = P.functor.map s ≫ k.hom)
      (a : ModuleCat.of ℝ ℝ ⟶ HS304SheafCharacters.realComplexPlaneModule) :
      J.map d.hom ≫ J.map s ≫ e.hom ≫ K.map a ≫ z =
        (η.app (A ⊞ A)).hom ≫ R.map (J.map s ≫ e.hom ≫ K.map a) := by
    have hn := η.hom.naturality s
    change J.map (P.functor.map s) ≫ (η.app A).hom =
      (η.app (A ⊞ A)).hom ≫ R.map (J.map s) at hn
    calc
      _ = J.map (P.functor.map s) ≫ (J.map k.hom ≫ e.hom) ≫ K.map a ≫ z := by
        rw [← J.map_comp_assoc, hs, J.map_comp]
        simp only [Category.assoc]
      _ = (J.map (P.functor.map s) ≫ (η.app A).hom) ≫ R.map e.hom ≫
          (inv c ≫ K.map a ≫ z) := by rw [hk]; simp only [Category.assoc]
      _ = _ := by rw [hn, hc]; simp only [R.map_comp, Category.assoc]
  change J.map d.hom ≫ localPlaneCoefficientMap (L X) A e ≫ z =
    (η.app (A ⊞ A)).hom ≫ R.map (localPlaneCoefficientMap (L X) A e)
  simp only [localPlaneCoefficientMap, Preadditive.comp_add, Preadditive.add_comp,
    Category.assoc, R.map_add, R.map_comp]
  simpa only [R.map_comp, Category.assoc, J, K] using
    congrArg₂ (· + ·) (haxis biprod.fst hf realAxis) (haxis biprod.snd hs imaginaryAxis)

end
end Submission.Obl.hs304_connected_open_square_plane_transport
