-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/CanonicalOpenSourceLift.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Obl.hs304_concrete_character_measures.Descent.OpenAdjunctionDefect

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option maxHeartbeats 600000

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory CategoryTheory.Functor TopologicalSpace Topology
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterRefinement

noncomputable section

local instance canonicalLiftDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance canonicalLiftCore (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance canonicalLiftLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

/-- The source-class equivalence using the actual ambient open counit,
rather than a compatible witness. It asserts no compatibility of that counit. -/
def canonicalOpenSourceClassEquiv {j : ℕ} (T : Geometry j) (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : IsOpenEmbedding i)
    (B : TestCategory U.top) (A : TestCategory X.top) :
    ((T.push U X i).functor.obj B ⟶ A) ≃
      ((T.inclusionDuality U).functor.obj B ⟶
        (nativeCoreOpenRestriction T X U i hi).obj A) :=
  (Equiv.ofBijective _ (nativeCoreOpenRestriction_map_bijective_on_openPush T X U i hi B A)).trans
    (Iso.homCongr ((canonicalOpenAdjunctionIso T X U i hi).app B) (Iso.refl _))

/-- A canonically normalized lift has exactly the supplied local source class. -/
theorem canonicalOpenSourceClassEquiv_symm_restrict {j : ℕ} (T : Geometry j)
    (X U : TestSpace) (i : C(U.top, X.top)) (hi : IsOpenEmbedding i)
    (B : TestCategory U.top) (A : TestCategory X.top)
    (a : (T.inclusionDuality U).functor.obj B ⟶
      (nativeCoreOpenRestriction T X U i hi).obj A) :
    (nativeCoreOpenRestriction T X U i hi).map
        ((canonicalOpenSourceClassEquiv T X U i hi B A).symm a) =
      ((canonicalOpenAdjunctionIso T X U i hi).app B).hom ≫ a := by
  have h := (canonicalOpenSourceClassEquiv T X U i hi B A).apply_symm_apply a
  change ((canonicalOpenAdjunctionIso T X U i hi).app B).inv ≫
    (nativeCoreOpenRestriction T X U i hi).map
      ((canonicalOpenSourceClassEquiv T X U i hi B A).symm a) ≫ 𝟙 _ = a at h
  rw [Category.comp_id] at h
  have h' := congrArg
    (fun z => ((canonicalOpenAdjunctionIso T X U i hi).app B).hom ≫ z) h
  simpa only [← Category.assoc, Iso.hom_inv_id, Category.id_comp] using h'

/-- The same unique global lift can be computed through a compatible
adjunction after retaining the inverse whole-source defect on the local class. -/
theorem canonicalOpenSourceClassEquiv_symm_eq {j : ℕ} (T : Geometry j)
    (X U : TestSpace) (i : C(U.top, X.top)) (hi : IsOpenEmbedding i)
    (B : TestCategory U.top) (A : TestCategory X.top)
    (a : (T.inclusionDuality U).functor.obj B ⟶
      (nativeCoreOpenRestriction T X U i hi).obj A) :
    (canonicalOpenSourceClassEquiv T X U i hi B A).symm a =
      (nativeOpenSourceClassEquiv T X U i hi B A).symm
        ((T.inclusionDuality U).functor.map
          ((openAdjunctionDefect T X U i hi).app B).inv ≫ a) := by
  apply (canonicalOpenSourceClassEquiv T X U i hi B A).injective
  rw [Equiv.apply_symm_apply]
  change a = ((canonicalOpenAdjunctionIso T X U i hi).app B).inv ≫
    (nativeCoreOpenRestriction T X U i hi).map
      ((nativeOpenSourceClassEquiv T X U i hi B A).symm _) ≫ 𝟙 _
  rw [Category.comp_id, canonicalOpenSourceClass_defect]
  simp only [← Category.assoc, ← Functor.map_comp, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

/-- Pulling a core block back by an identity-functor defect keeps its
actual source-duality action, rather than replacing it by a scalar norm. -/
theorem core_pairing_block_inverse_defect {j : ℕ} (T : Geometry j) (U : TestSpace)
    (A : (T.localTheory.duality U).Form) (C B : TestCategory U.top)
    (a : (T.inclusionDuality U).functor.obj C ⟶ A.obj)
    (b : (T.inclusionDuality U).functor.obj B ⟶ A.obj)
    (z : C ⟶ (T.duality U).obj B)
    (hz : (T.inclusionDuality U).functor.map z ≫
      ((T.inclusionDuality U).toDualityFunctor.compare B).hom =
      a ≫ A.pairing.hom ≫ (T.localTheory.duality U).map b)
    (δ : 𝟭 (TestCategory U.top) ≅ 𝟭 (TestCategory U.top)) :
    (T.inclusionDuality U).functor.map
        ((δ.app C).inv ≫ z ≫ (T.duality U).map (δ.app B).inv) ≫
        ((T.inclusionDuality U).toDualityFunctor.compare B).hom =
      ((T.inclusionDuality U).functor.map (δ.app C).inv ≫ a) ≫ A.pairing.hom ≫
        (T.localTheory.duality U).map
          ((T.inclusionDuality U).functor.map (δ.app B).inv ≫ b) := by
  let I := (T.inclusionDuality U).toDualityFunctor
  change I.functor.map ((δ.app C).inv ≫ z ≫ (T.duality U).map (δ.app B).inv) ≫
    (I.compare B).hom =
      (I.functor.map (δ.app C).inv ≫ a) ≫ A.pairing.hom ≫
        (T.localTheory.duality U).map (I.functor.map (δ.app B).inv ≫ b)
  simp only [I.functor.map_comp, Category.assoc, (T.localTheory.duality U).map_comp]
  have hn : I.functor.map ((T.duality U).map (δ.app B).inv) ≫ (I.compare B).hom =
      (I.compare B).hom ≫ (T.localTheory.duality U).map
        (I.functor.map (δ.app B).inv) := by
    simpa only [CategoryTheory.Functor.id_obj] using I.naturality (δ.app B).inv
  rw [hn, reassoc_of% hz]

/-- Canonically lifted classes have this exact global pairing block.
Both inverse open-adjunction factors, including their actual dual, remain. -/
theorem canonicalOpen_lifts_pairing_block {j : ℕ} (T : Geometry j) (X U : TestSpace)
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
    (canonicalOpenSourceClassEquiv T X U i hi C A.obj).symm a ≫ A.pairing.hom ≫
        (T.duality X).map ((canonicalOpenSourceClassEquiv T X U i hi B A.obj).symm b) =
      (T.push U X i).functor.map
        (((openAdjunctionDefect T X U i hi).app C).inv ≫ z ≫
          (T.duality U).map ((openAdjunctionDefect T X U i hi).app B).inv) ≫
        ((T.push U X i).compare B).hom := by
  rw [canonicalOpenSourceClassEquiv_symm_eq, canonicalOpenSourceClassEquiv_symm_eq]
  apply nativeOpen_lifts_pairing_block T X U i hi A C B
  exact core_pairing_block_inverse_defect T U
    (((T.inclusionDuality X).toDualityFunctor.comp
      (T.localTheory.restrict X U i hi).toDualityFunctor).mapForm A)
    C B a b z hz (openAdjunctionDefect T X U i hi)

end
end Submission.hs304_concrete_character_measures.Descent
