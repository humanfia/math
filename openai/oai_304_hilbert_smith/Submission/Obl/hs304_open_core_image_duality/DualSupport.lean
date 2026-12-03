-- Adapted from this LOT tree, obligation o169, session x0622, commit 0da4e964171f6b588d2d6abfda488f2485bcc19b;
-- Original source: Submission/Obl/hs304_compact_support_image_duality/DualSupport.lean. Earlier source credits are retained below.
import Submission.Obl.hs304_open_core_image_duality.Ambient
import Submission.Obl.hs304_open_core_image_duality.ProperImage
import Submission.Obl.hs304_open_core_image_duality.TestSubspaces

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_open_core_image_duality

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CategoryTheory.Functor TopologicalSpace
open Submission.Lib.HS304SheafWitt
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance dualSupportChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance dualSupportModules : HasDerivedCategory (ModuleCat.{0} ℝ) :=
  HasDerivedCategory.standard _
local instance (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated :=
  L.triangulated

private theorem zero_of_faithful {C B : Type*} [Category* C] [Category* B]
    [HasZeroMorphisms C] [HasZeroMorphisms B] (F : C ⥤ B)
    [F.Faithful] [F.PreservesZeroMorphisms] {A : C} (h : IsZero (F.obj A)) : IsZero A := by
  rw [IsZero.iff_id_eq_zero] at h ⊢
  apply F.map_injective
  simpa only [F.map_id, F.map_zero] using h

variable {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)
  (D : ∀ X : TestSpace, Duality (TestCategory X.top))
  (e : ∀ X : TestSpace, ExactDualityFunctor (D X) (M.duality X))
  (ce : ∀ X : TestSpace, (e X).functor ≅ coreToLocal (L X))

/-- The local restriction of a core object has the prescribed actual restriction. -/
def coreRestrictionUnderlying (X U : TestSpace) (i : C(U.top, X.top))
    (hi : Topology.IsOpenEmbedding i) :
    ((e X).functor ⋙ (M.restrict X U i hi).functor) ⋙ localInclusion (L U) ≅
      testInclusion X.top ⋙ (M.ambientRestriction X U i hi).functor :=
  Functor.associator _ _ _ ≪≫
    isoWhiskerLeft _ (M.restrictionUnderlying X U i hi) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight (isoWhiskerRight (ce X) (localInclusion (L X))) _

include e ce in
/-- Vanishing on an open part passes to the dual for the given system. -/
theorem coreRestriction_isZero_dual (X U : TestSpace) (i : C(U.top, X.top))
    (hi : Topology.IsOpenEmbedding i) (A : TestCategory X.top)
    (hA : IsZero ((M.ambientRestriction X U i hi).functor.obj A.obj)) :
    IsZero ((M.ambientRestriction X U i hi).functor.obj ((D X).obj A).obj) := by
  let R := M.restrict X U i hi
  let c := coreRestrictionUnderlying M D e ce X U i hi
  have hR : IsZero (R.functor.obj ((e X).functor.obj A)) :=
    zero_of_faithful (localInclusion (L U)) (hA.of_iso (c.app A))
  letI := (M.duality U).additive
  have hD := (M.duality U).functor.map_isZero hR.op
  let b : R.functor.obj ((e X).functor.obj ((D X).obj A)) ≅
      (M.duality U).obj (R.functor.obj ((e X).functor.obj A)) :=
    R.functor.mapIso ((e X).compare A) ≪≫ R.compare ((e X).functor.obj A)
  exact ((localInclusion (L U)).map_isZero (hD.of_iso b)).of_iso (c.app ((D X).obj A)).symm

include M e ce in
/-- In particular, duality preserves every closed stalk-support bound. -/
theorem dual_cohomology_supported (X : TestSpace) (A : TestCategory X.top)
    (S : Set X.top) (hS : IsClosed S)
    (hA : ∀ x : X.top, x ∉ S → ∀ n : ℤ,
      IsZero (sheafStalk X.top (cohomologySheaf X.top A.obj n) x)) :
    ∀ x : X.top, x ∉ S → ∀ n : ℤ,
      IsZero (sheafStalk X.top (cohomologySheaf X.top ((D X).obj A).obj n) x) := by
  let V : Opens X.top := ⟨Sᶜ, hS.isOpen_compl⟩
  let U := testOpenSubspace X V
  let i : C(U.top, X.top) := ⟨Subtype.val, continuous_subtype_val⟩
  have hi : Topology.IsOpenEmbedding i := V.isOpen.isOpenEmbedding_subtypeVal
  let R := M.ambientRestriction X U i hi
  let c := openRestrictionPullbackComparison i hi R
  have hactual := pullback_isZero_of_support (K := ℝ) (TopCat.ofHom i) A.obj S
    (fun u => u.property) hA
  have hR : IsZero (R.functor.obj A.obj) := hactual.of_iso (c.app A.obj)
  have hRD := coreRestriction_isZero_dual M D e ce X U i hi A hR
  have hactualD := hRD.of_iso (c.app ((D X).obj A).obj).symm
  intro x hx n
  have hxD := (AmbientSupport.ClosedSupport.derivedPullback_isZero_iff_stalks
    (K := ℝ) (TopCat.ofHom i) ((D X).obj A).obj).mp hactualD ⟨x, hx⟩
  exact AmbientSupport.exact_image_homology_isZero_of_derived_isZero
    (Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) x) _ hxD n

end
end Submission.Obl.hs304_open_core_image_duality
