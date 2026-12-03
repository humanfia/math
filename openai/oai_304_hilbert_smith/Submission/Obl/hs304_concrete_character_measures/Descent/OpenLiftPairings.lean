-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/OpenLiftPairings.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Obl.hs304_concrete_character_measures.Descent.SupportedSourceLift
import Submission.Obl.hs304_open_core_image_duality.ProperImage

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory TopologicalSpace Topology
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterRefinement
open Submission.Obl.hs304_open_core_image_duality
open Submission.Obl.hs304_regular_ball_global_form_normalization

noncomputable section

local instance openLiftPairingDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance openLiftPairingCore (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance openLiftPairingLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

/-- Pulling an arbitrary local pairing back along two core maps gives an
actual core pairing block. The local form itself need not be a core object. -/
theorem exists_core_pairing_block {j : ℕ} (T : Geometry j) (U : TestSpace)
    (A : (T.localTheory.duality U).Form) (C B : TestCategory U.top)
    (a : (T.inclusionDuality U).functor.obj C ⟶ A.obj)
    (b : (T.inclusionDuality U).functor.obj B ⟶ A.obj) :
    ∃ z : C ⟶ (T.duality U).obj B,
      (T.inclusionDuality U).functor.map z ≫
        ((T.inclusionDuality U).toDualityFunctor.compare B).hom =
          a ≫ A.pairing.hom ≫ (T.localTheory.duality U).map b := by
  let I := (T.inclusionDuality U).toDualityFunctor
  let ff := systemComparisonFullyFaithful T.localTheory (D := T.duality) T.inclusionDuality
    T.inclusionUnderlying U
  let w := a ≫ A.pairing.hom ≫ (T.localTheory.duality U).map b ≫ (I.compare B).inv
  refine ⟨ff.preimage w, ?_⟩
  rw [ff.map_preimage]
  change w ≫ (I.compare B).hom = _
  dsimp only [w]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Pairing blocks of the unique global lifts are precisely the native
open push of their local core block. This is an exact derived-category
equation using the supplied compatible open adjunction. -/
theorem nativeOpen_lifts_pairing_block {j : ℕ} (T : Geometry j) (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : IsOpenEmbedding i)
    (A : (T.duality X).Form) (C B : TestCategory U.top)
    (a : (T.inclusionDuality U).functor.obj C ⟶
      (nativeCoreOpenRestriction T X U i hi).obj A.obj)
    (b : (T.inclusionDuality U).functor.obj B ⟶
      (nativeCoreOpenRestriction T X U i hi).obj A.obj)
    (z : C ⟶ (T.duality U).obj B)
    (hz : (T.inclusionDuality U).functor.map z ≫
        ((T.inclusionDuality U).toDualityFunctor.compare B).hom =
      a ≫ (((T.inclusionDuality X).toDualityFunctor.comp
        (T.localTheory.restrict X U i hi).toDualityFunctor).mapForm A).pairing.hom ≫
          (T.localTheory.duality U).map b) :
    (nativeOpenSourceClassEquiv T X U i hi C A.obj).symm a ≫ A.pairing.hom ≫
        (T.duality X).map ((nativeOpenSourceClassEquiv T X U i hi B A.obj).symm b) =
      (T.push U X i).functor.map z ≫ ((T.push U X i).compare B).hom := by
  let P := T.push U X i
  let R := (T.inclusionDuality X).toDualityFunctor.comp
    (T.localTheory.restrict X U i hi).toDualityFunctor
  let I := (T.inclusionDuality U).toDualityFunctor
  let E := T.localTheory.duality U
  let c := nativeOpenAdjunctionComparison T X U i hi
  let p := (nativeOpenSourceClassEquiv T X U i hi C A.obj).symm a
  let q := (nativeOpenSourceClassEquiv T X U i hi B A.obj).symm b
  have hp : R.functor.map p = (c.iso.app C).hom ≫ a :=
    nativeOpenSourceClassEquiv_symm_restrict T X U i hi C A.obj a
  have hq : R.functor.map q = (c.iso.app B).hom ≫ b :=
    nativeOpenSourceClassEquiv_symm_restrict T X U i hi B A.obj b
  have hleft : R.functor.map (p ≫ A.pairing.hom ≫ (T.duality X).map q) ≫
      (R.compare (P.functor.obj B)).hom =
        (c.iso.app C).hom ≫
          (a ≫ (R.mapForm A).pairing.hom ≫ E.map b) ≫ E.map (c.iso.app B).hom := by
    rw [← map_pairing_block R A p q, hp, hq, E.map_comp]
    simp only [Category.assoc]
  have hright : R.functor.map (P.functor.map z ≫ (P.compare B).hom) ≫
      (R.compare (P.functor.obj B)).hom =
        (c.iso.app C).hom ≫
          (a ≫ (R.mapForm A).pairing.hom ≫ E.map b) ≫ E.map (c.iso.app B).hom := by
    simp only [R.functor.map_comp, Category.assoc]
    change (P.comp R).functor.map z ≫ ((P.comp R).compare B).hom = _
    rw [← c.coherent B]
    have hn : (P.comp R).functor.map z ≫ (c.iso.app ((T.duality U).obj B)).hom =
        (c.iso.app C).hom ≫ I.functor.map z := c.iso.hom.naturality z
    calc
      _ = ((P.comp R).functor.map z ≫ (c.iso.app ((T.duality U).obj B)).hom) ≫
          (I.compare B).hom ≫ E.map (c.iso.app B).hom := by
        simp only [Category.assoc]
        rfl
      _ = ((c.iso.app C).hom ≫ I.functor.map z) ≫
          (I.compare B).hom ≫ E.map (c.iso.app B).hom :=
        congrArg (fun w => w ≫ (I.compare B).hom ≫ E.map (c.iso.app B).hom) hn
      _ = _ := by
        simpa only [Category.assoc] using congrArg
          (fun w => (c.iso.app C).hom ≫ w ≫ E.map (c.iso.app B).hom) hz
  apply (nativeCoreOpenRestriction_map_bijective_on_openPush T X U i hi C
    ((T.duality X).obj (P.functor.obj B))).1
  exact (cancel_mono (R.compare (P.functor.obj B)).hom).mp (hleft.trans hright.symm)

end
end Submission.hs304_concrete_character_measures.Descent
