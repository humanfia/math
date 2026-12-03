import Submission.Obl.hs304_sheet_projector_conjugacy.LocalIsometry
import Submission.Obl.hs304_sheet_projector_conjugacy.LabelCutoffs

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Submission.Obl.hs304_sheet_projector_conjugacy

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304TestTopology

noncomputable section

local instance nativeOpenPushDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance nativeOpenPushCoreTriangulated (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance nativeOpenPushLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated
local instance nativeOpenPushRestrictionAdditive {X : TopCat.{0}} (O : Opens X) :
    (topologicalRestriction ℝ O).Additive := ⟨by intros; rfl⟩

/-- The native pushforward followed by inclusion and actual open restriction. -/
def nativeOpenPush {j : ℕ} (T : Geometry j) (X Y : TestSpace)
    (f : C(X.top, Y.top)) (O : Opens Y.top) :
    TestCategory X.top ⥤ LocalCategory (T.localData (openSpace Y O)) :=
  (T.push X Y f).functor ⋙ (T.inclusionDuality Y).functor ⋙
    (T.localTheory.restrict Y (openSpace Y O) (localOpenInclusion Y O)
      (localOpenInclusion_open Y O)).functor

/-- Every map of the native restricted pushforward is pinned to its actual
derived direct image and cochain-defined open restriction. -/
def nativeOpenPushAmbientIso {j : ℕ} (T : Geometry j) (X Y : TestSpace)
    (f : C(X.top, Y.top)) (O : Opens Y.top) :
    nativeOpenPush T X Y f O ⋙ localInclusion (T.localData (openSpace Y O)) ≅
      testInclusion X.top ⋙ derivedPush (TopCat.ofHom f) ⋙
        (topologicalRestriction ℝ O).rightDerivedFunctorPlus := by
  let P := (T.push X Y f).functor
  let I := (T.inclusionDuality Y).functor
  let J := localInclusion (T.localData Y)
  let V := openSpace Y O
  let i := localOpenInclusion Y O
  let hi := localOpenInclusion_open Y O
  let R := T.localTheory.ambientRestriction Y V i hi
  let η := T.localTheory.restrictionUnderlying Y V i hi
  let θ := T.inclusionUnderlying Y
  let π := T.underlyingPush X Y f
  let δ := Submission.Obl.hs304_open_core_image_duality.openRestrictionCanonicalIso i hi R
  exact isoWhiskerLeft (P ⋙ I) η ≪≫
    isoWhiskerRight (isoWhiskerLeft P (isoWhiskerRight θ J)) R.functor ≪≫
    isoWhiskerRight π R.functor ≪≫
    isoWhiskerLeft (testInclusion X.top ⋙ derivedPush (TopCat.ofHom f)) δ

/-- The actual ambient open pushforward detects invertibility of the same
native map, through the full native inclusion. -/
theorem nativeOpenPush_map_isIso {j : ℕ} (T : Geometry j) (X Y : TestSpace)
    (f : C(X.top, Y.top)) (O : Opens Y.top) {A B : TestCategory X.top} (s : A ⟶ B)
    [IsIso ((topologicalRestriction ℝ O).rightDerivedFunctorPlus.map
      ((derivedPush (TopCat.ofHom f)).map ((testInclusion X.top).map s)))] :
    IsIso ((nativeOpenPush T X Y f O).map s) := by
  let J := localInclusion (T.localData (openSpace Y O))
  let e := nativeOpenPushAmbientIso T X Y f O
  have he := e.hom.naturality s
  change J.map ((nativeOpenPush T X Y f O).map s) ≫ e.hom.app B =
    e.hom.app A ≫
      (topologicalRestriction ℝ O).rightDerivedFunctorPlus.map
        ((derivedPush (TopCat.ofHom f)).map ((testInclusion X.top).map s)) at he
  haveI : IsIso (J.map ((nativeOpenPush T X Y f O).map s) ≫ e.hom.app B) := by
    rw [he]
    infer_instance
  haveI : IsIso (J.map ((nativeOpenPush T X Y f O).map s)) :=
    IsIso.of_isIso_comp_right _ (e.hom.app B)
  exact isIso_of_reflects_iso _ J

namespace NativeLabelCutoff

open Submission.Obl.hs304_compact_source_germ_calculus

variable {X : TestSpace} {ι : Type} [Fintype ι]
    (A : TestCategory X.top) (hA : HasCutoffs A.obj)
    (U : Opens X.top) (β : LocallyConstant U ι)
    (K : Set X.top) (hK : IsCompact K) (hKU : K ⊆ U)

/-- The global finite cutoff sum, retained in the actual core category. -/
def testObj : TestCategory X.top :=
  ⟨LabelCutoff.sumObj A.obj hA U β K hK hKU,
    LabelCutoff.sumObj_mem A.obj hA U β K hK hKU⟩

/-- The actual core morphism of the finite cutoff sum. -/
def hom : testObj A hA U β K hK hKU ⟶ A :=
  ObjectProperty.homMk (LabelCutoff.sumMap A.obj hA U β K hK hKU)

/-- The native objects of the individual label cutoffs. -/
def family (i : ι) : TestCategory X.top :=
  ⟨(LabelCutoff.data A.obj hA U β K hK hKU i).obj,
    (LabelCutoff.data A.obj hA U β K hK hKU i).mem⟩

/-- The same sum, taken using the native category's chosen biproduct. -/
def nativeSum : TestCategory X.top := ⨁ (family A hA U β K hK hKU)

/-- Native biproduct transport to the actual ambient cutoff-sum object. -/
def nativeSumIso : nativeSum A hA U β K hK hKU ≅ testObj A hA U β K hK hKU :=
  (testInclusion X.top).preimageIso
    ((testInclusion X.top).mapBiproduct (family A hA U β K hK hKU))

/-- The row of cutoff maps from the chosen native biproduct. -/
def nativeSumHom : nativeSum A hA U β K hK hKU ⟶ A :=
  biproduct.desc (fun i : ι =>
    (ObjectProperty.homMk (LabelCutoff.data A.obj hA U β K hK hKU i).hom :
      family A hA U β K hK hKU i ⟶ A))

theorem nativeSumHom_eq : nativeSumHom A hA U β K hK hKU =
    (nativeSumIso A hA U β K hK hKU).hom ≫ hom A hA U β K hK hKU := by
  apply (testInclusion X.top).map_injective
  simp only [CategoryTheory.Functor.map_comp, nativeSumIso, Functor.preimageIso_hom,
    Functor.map_preimage]
  exact (biproduct.mapBiproduct_hom_desc (testInclusion X.top)
    (family A hA U β K hK hKU)
    (fun i : ι => (ObjectProperty.homMk (LabelCutoff.data A.obj hA U β K hK hKU i).hom :
      family A hA U β K hK hKU i ⟶ A))).symm

/-- The same cutoff sum is inverted by the exact native push/restriction
functor on a target neighborhood of the compact fiber. -/
theorem exists_native_map_isIso {j : ℕ} (T : Geometry j) (Y : TestSpace)
    (f : C(X.top, Y.top)) (hf : IsClosedMap f) (y : Y.top) (hy : f ⁻¹' {y} ⊆ K) :
    ∃ O : Opens Y.top, y ∈ O ∧
      IsIso ((nativeOpenPush T X Y f O).map (hom A hA U β K hK hKU)) := by
  obtain ⟨O, hyO, hiso⟩ := LabelCutoff.exists_target_sumMap_isIso A.obj hA U β K hK hKU
    (TopCat.ofHom f) hf y hy
  refine ⟨O, hyO, ?_⟩
  letI : IsIso ((topologicalRestriction ℝ O).rightDerivedFunctorPlus.map
      ((derivedPush (TopCat.ofHom f)).map
        ((testInclusion X.top).map (hom A hA U β K hK hKU)))) := hiso
  exact nativeOpenPush_map_isIso T X Y f O (hom A hA U β K hK hKU)

/-- A source-envelope retraction converts the cutoff denominator to a
split epimorphism onto the required source object after native pushforward. -/
theorem exists_native_retraction_splitEpi {j : ℕ} (T : Geometry j) (Y : TestSpace)
    (f : C(X.top, Y.top)) (hf : IsClosedMap f) (y : Y.top) (hy : f ⁻¹' {y} ⊆ K)
    {P : TestCategory X.top} (i : P ⟶ A) (p : A ⟶ P) (hp : i ≫ p = 𝟙 P) :
    ∃ O : Opens Y.top, y ∈ O ∧
      IsSplitEpi ((nativeOpenPush T X Y f O).map (hom A hA U β K hK hKU ≫ p)) := by
  obtain ⟨O, hyO, hiso⟩ := exists_native_map_isIso A hA U β K hK hKU T Y f hf y hy
  refine ⟨O, hyO, ?_⟩
  letI := hiso
  exact ⟨⟨mapCutoffRetractionSplitEpi (nativeOpenPush T X Y f O)
    (hom A hA U β K hK hKU) i p hp⟩⟩

/-- The native chosen biproduct gives the same split epimorphic cutoff
denominator, so its component inclusions can be used directly. -/
theorem exists_native_sum_retraction_splitEpi {j : ℕ} (T : Geometry j) (Y : TestSpace)
    (f : C(X.top, Y.top)) (hf : IsClosedMap f) (y : Y.top) (hy : f ⁻¹' {y} ⊆ K)
    {P : TestCategory X.top} (i : P ⟶ A) (p : A ⟶ P) (hp : i ≫ p = 𝟙 P) :
    ∃ O : Opens Y.top, y ∈ O ∧
      IsSplitEpi ((nativeOpenPush T X Y f O).map
        (nativeSumHom A hA U β K hK hKU ≫ p)) := by
  obtain ⟨O, hyO, hiso⟩ := exists_native_map_isIso A hA U β K hK hKU T Y f hf y hy
  refine ⟨O, hyO, ?_⟩
  letI := hiso
  haveI : IsIso ((nativeOpenPush T X Y f O).map (nativeSumHom A hA U β K hK hKU)) := by
    rw [nativeSumHom_eq, CategoryTheory.Functor.map_comp]
    infer_instance
  exact ⟨⟨mapCutoffRetractionSplitEpi (nativeOpenPush T X Y f O)
    (nativeSumHom A hA U β K hK hKU) i p hp⟩⟩

end NativeLabelCutoff

end
end Submission.Obl.hs304_sheet_projector_conjugacy
