-- Reused from LOT o166, session x0614, commit e93eb20, Submission/Obl/hs304_concrete_character_measures/DualSupport.lean.
import Submission.Lib.HS304SheafWitt
import Submission.Lib.HS304TestTopology.OpenExtension
import Submission.Obl.hs304_concrete_character_measures.SupportTriangulated
import Submission.Lib.HS304SphereWittInputs
import Submission.Obl.hs304_concrete_character_measures.OpenTests

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

/-!
# The duality of a geometric theory preserves supports

If a test object has all cohomology-sheaf stalks zero off a closed set `K`, so does its
dual. The geometric theory's local duality commutes with open restriction, and the
restriction of the object to the complement of `K` is zero.
-/

namespace Submission.Obl.hs304_concrete_character_measures

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance dualSupportLocal1 (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance dualSupportLocal2 (X : TopCat.{0}) : (testObjects X).IsTriangulated := testObjects_triangulated X
local instance dualSupportLocal3 {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated :=
  L.triangulated

/-- The stalk of an actual open restriction is the stalk at the image point. -/
def restrictionStalkIso {X U : TestSpace} (i : C(U.top, X.top))
    (hi : Topology.IsOpenEmbedding i) (F : RealSheaf X.top) (u : U.top) :
    sheafStalk U.top ((openSheafRestriction i hi).obj F) u ≅ sheafStalk X.top F (i u) :=
  (TopCat.Presheaf.stalkFunctor (ModuleCat ℝ) u).mapIso
      ((hi.isOpenMap.pullbackIso (C := ModuleCat ℝ)).app F.obj).symm ≪≫
    (TopCat.Presheaf.stalkPullbackIso (ModuleCat ℝ) (TopCat.ofHom i) F.obj u).symm

local instance restrictionAdditive {X U : TestSpace} (i : C(U.top, X.top))
    (hi : Topology.IsOpenEmbedding i) : (openSheafRestriction i hi).Additive :=
  openRestrictionAdditive i hi

local instance restrictionPreservesHomology {X U : TestSpace} (i : C(U.top, X.top))
    (hi : Topology.IsOpenEmbedding i) : (openSheafRestriction i hi).PreservesHomology :=
  Submission.Lib.HS304TestTopology.openRestriction_exact ℝ (TopCat.ofHom i) hi

/-- Cohomology sheaves of an actual open restriction of a complex. -/
def restrictionCohomologyIso {X U : TestSpace} (i : C(U.top, X.top))
    (hi : Topology.IsOpenEmbedding i) (R : OpenRestriction X U i hi)
    (K : CochainComplex.Plus (RealSheaf X.top)) (r : ℤ) :
    cohomologySheaf U.top (R.functor.obj (DerivedCategory.Plus.Q.obj K)) r ≅
      (openSheafRestriction i hi).obj
        (cohomologySheaf X.top (DerivedCategory.Plus.Q.obj K) r) :=
  (DerivedCategory.Plus.homologyFunctor (RealSheaf U.top) r).mapIso (R.comparison.app K).symm ≪≫
    (DerivedCategory.homologyFunctorFactors (RealSheaf U.top) r).app _ ≪≫
    (K.obj.sc r).mapHomologyIso (openSheafRestriction i hi) ≪≫
    (openSheafRestriction i hi).mapIso
      ((DerivedCategory.homologyFunctorFactors (RealSheaf X.top) r).app K.obj).symm

theorem stalkZero_restriction_iff {X U : TestSpace} (i : C(U.top, X.top))
    (hi : Topology.IsOpenEmbedding i) (R : OpenRestriction X U i hi)
    (A : Ambient X.top) (u : U.top) (r : ℤ) :
    StalkZero U.top (R.functor.obj A) u r ↔ StalkZero X.top A (i u) r := by
  have : DerivedCategory.Plus.Q.EssSurj :=
    Localization.essSurj DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso (RealSheaf X.top))
  let e : DerivedCategory.Plus.Q.obj (DerivedCategory.Plus.Q.objPreimage A) ≅ A :=
    DerivedCategory.Plus.Q.objObjPreimageIso A
  have h₁ : StalkZero U.top (R.functor.obj A) u r ↔
      StalkZero U.top (R.functor.obj (DerivedCategory.Plus.Q.obj
        (DerivedCategory.Plus.Q.objPreimage A))) u r :=
    ⟨StalkZero.of_iso (R.functor.mapIso e.symm), StalkZero.of_iso (R.functor.mapIso e)⟩
  have h₂ : StalkZero X.top A (i u) r ↔
      StalkZero X.top (DerivedCategory.Plus.Q.obj (DerivedCategory.Plus.Q.objPreimage A))
        (i u) r :=
    ⟨StalkZero.of_iso e.symm, StalkZero.of_iso e⟩
  rw [h₁, h₂]
  exact Iso.isZero_iff ((TopCat.Presheaf.stalkFunctor (ModuleCat ℝ) u).mapIso
    ((TopCat.Sheaf.forget (ModuleCat ℝ) U.top).mapIso
      (restrictionCohomologyIso i hi R _ r)) ≪≫ restrictionStalkIso i hi _ u)

/-- An ambient object whose cohomology sheaves have all stalks zero is zero. -/
theorem isZero_of_forall_stalkZero {Y : TopCat.{0}} (A : Ambient Y)
    (h : ∀ (r : ℤ) (y : Y), StalkZero Y A y r) : IsZero A := by
  have hH : ∀ r, IsZero (cohomologySheaf Y A r) := fun r =>
    (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero _).2 (fun y => h r y)
  have hiso : IsIso ((isZero_zero (Ambient Y)).from_ A) := by
    rw [DerivedCategory.Plus.isIso_iff]
    intro n
    exact isIso_of_source_target_iso_zero _ (hH n).isoZero
      ((DerivedCategory.Plus.homologyFunctor (RealSheaf Y) n).map_isZero (isZero_zero _)).isoZero
  exact (isZero_zero (Ambient Y)).of_iso (asIso ((isZero_zero (Ambient Y)).from_ A))

-- The actual open TestSpace and inclusion are imported from OpenTests.

/-- **The duality preserves supports.** If all cohomology-sheaf stalks of a test object
vanish off a closed set, so do those of its dual. -/
theorem dual_stalkZero {j : ℕ} (T : Geometry j) (X : TestSpace) (K : Set X.top)
    (hK : IsClosed K) (A : TestCategory X.top)
    (hA : ∀ x : X.top, x ∉ K → ∀ r : ℤ, StalkZero X.top A.obj x r) :
    ∀ x : X.top, x ∉ K → ∀ r : ℤ, StalkZero X.top ((T.duality X).obj A).obj x r := by
  intro x hx r
  let V : Opens X.top := ⟨Kᶜ, hK.isOpen_compl⟩
  let Y := openTestSpace X V
  let i := openTestInclusion X V
  have hi : Topology.IsOpenEmbedding i := openTestInclusion_isOpenEmbedding X V
  let F := (T.inclusionDuality X).toDualityFunctor.comp
    (T.localTheory.restrict X Y i hi).toDualityFunctor
  let Ramb := (T.localTheory.ambientRestriction X Y i hi).functor
  have under : ∀ B : TestCategory X.top,
      (localInclusion (T.localData Y)).obj (F.functor.obj B) ≅ Ramb.obj B.obj := fun B =>
    (T.localTheory.restrictionUnderlying X Y i hi).app _ ≪≫
      Ramb.mapIso ((localInclusion (T.localData X)).mapIso ((T.inclusionUnderlying X).app B))
  have hzero : IsZero (F.functor.obj A) := by
    refine IsZero.of_full_of_faithful_of_isZero (localInclusion (T.localData Y)) _ ?_
    refine IsZero.of_iso ?_ (under A)
    exact isZero_of_forall_stalkZero _ fun r' u =>
      (stalkZero_restriction_iff i hi _ A.obj u r').2 (hA _ u.property r')
  have hdual : IsZero (F.functor.obj ((T.duality X).obj A)) := by
    have := (T.localTheory.duality Y).additive
    exact IsZero.of_iso ((T.localTheory.duality Y).functor.map_isZero hzero.op) (F.compare A)
  have hamb : IsZero (Ramb.obj ((T.duality X).obj A).obj) :=
    IsZero.of_iso ((localInclusion (T.localData Y)).map_isZero hdual) (under _).symm
  have := (stalkZero_restriction_iff i hi _ ((T.duality X).obj A).obj ⟨x, hx⟩ r).1
    (stalkZero_of_isZero hamb _ r)
  exact this

/-- The two-sided support condition reduces to the one-sided one. -/
theorem supportIn_iff {j : ℕ} (T : Geometry j) (X : TestSpace) (U : Opens X.top)
    (A : TestCategory X.top) :
    supportIn T X U A ↔ ∃ K : Set X.top, IsCompact K ∧ K ⊆ U ∧
      ∀ x : X.top, x ∉ K → ∀ r : ℤ, StalkZero X.top A.obj x r := by
  have := testSpace_t2 X
  constructor
  · rintro ⟨K, hK, hKU, h⟩
    exact ⟨K, hK, hKU, fun x hx r => (h x hx r).1⟩
  · rintro ⟨K, hK, hKU, h⟩
    exact ⟨K, hK, hKU, fun x hx r =>
      ⟨h x hx r, dual_stalkZero T X K hK.isClosed A h x hx r⟩⟩

/-- `supportIn` agrees with the accepted one-sided `openSupport` of the open subspace. -/
theorem supportIn_eq_openSupport {j : ℕ} (T : Geometry j) (X : TestSpace) (U : Opens X.top) :
    supportIn T X U =
      Submission.Lib.HS304SphereWittInputs.openSupport X (openTestSpace X U)
        (openTestInclusion X U) := by
  ext A
  rw [supportIn_iff]
  constructor
  · rintro ⟨K, hK, hKU, h⟩
    refine ⟨(Subtype.val : U → X.top) ⁻¹' K, ?_, fun x hx r => h x (fun hxK => hx ?_) r⟩
    · exact (Topology.IsEmbedding.subtypeVal.isCompact_preimage_iff
        (by rw [Subtype.range_coe]; exact hKU)).2 hK
    · exact ⟨⟨x, hKU hxK⟩, hxK, rfl⟩
  · rintro ⟨K, hK, h⟩
    refine ⟨Subtype.val '' K, hK.image continuous_subtype_val, ?_, h⟩
    rintro _ ⟨y, -, rfl⟩
    exact y.property

/-- Consequently both supports give the same class of quotient denominators. -/
theorem supportIn_trW_eq {j : ℕ} (T : Geometry j) (X : TestSpace) (U : Opens X.top) :
    (supportIn T X U).trW =
      (Submission.Lib.HS304SphereWittInputs.openSupport X (openTestSpace X U)
        (openTestInclusion X U)).trW := by
  rw [supportIn_eq_openSupport]

end

end Submission.Obl.hs304_concrete_character_measures
