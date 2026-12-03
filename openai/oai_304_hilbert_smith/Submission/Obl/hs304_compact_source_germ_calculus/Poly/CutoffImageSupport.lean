-- Adapted from LOT tree oai_304_hilbert_smith, obligation o165 (hs304_concrete_sphere_lattice),
-- session x0610, commit 231100d, file Submission/Obl/hs304_concrete_sphere_lattice/CutoffImageSupport.lean;
-- only the namespace was moved to Submission.Obl.hs304_compact_source_germ_calculus.Poly.
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.OpenRestrictionZero
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.CutoffPushRestriction
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.CutoffSupport

set_option autoImplicit false

namespace Submission.Obl.hs304_compact_source_germ_calculus.Poly

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TestTopology

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

local instance cutoffImageSupportDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance cutoffImageSupportRestrictionAdditive {X : TopCat.{0}} (U : Opens X) :
    (topologicalRestriction ℝ U).Additive where
  map_add := by intros; rfl
local instance cutoffImageSupportPushAdditive {X Y : TopCat.{0}} (q : X ⟶ Y) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) q).Additive where
  map_add := by intros; rfl
local instance cutoffImageSupportSourceAdditive {X Y : TopCat.{0}} (q : X ⟶ Y) (U : Opens Y) :
    (sourcePreimageRestriction ℝ q U).Additive where
  map_add := by intros; rfl

/-- Subspace coefficients restrict to zero on an open set disjoint from
the subspace. This is an equality of actual sheaf objects up to zero. -/
theorem subsetCoefficientSheaf_restriction_isZero (X : TopCat.{0}) (C : Set X)
    (W : Opens X) (hCW : Disjoint C (W : Set X)) :
    IsZero ((topologicalRestriction ℝ W).obj (subsetCoefficientSheaf ℝ X C)) := by
  rw [IsZero.iff_id_eq_zero]
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  apply LocallyConstant.ext
  intro x
  have hxW : (x.1.1 : X) ∈ W := by
    obtain ⟨y, hy, he⟩ := x.2
    change (y.1 : X) = x.1.1 at he
    exact he ▸ y.2
  exact False.elim (Set.disjoint_left.mp hCW x.1.2 hxW)

theorem cutoffCoefficientSheaf_restriction_isZero (X : TopCat.{0}) (C U : Set X)
    (W : Opens X) (hCW : Disjoint C (W : Set X)) :
    IsZero ((topologicalRestriction ℝ W).obj (cutoffCoefficientSheaf X C U)) := by
  let R := topologicalRestriction ℝ W
  let r := subsetCoefficientRestriction ℝ X C (C \ U) Set.sdiff_subset
  have : R.PreservesHomology := openRestriction_exact ℝ (openInclusion W)
    (openInclusion_isOpenEmbedding W)
  have : PreservesFiniteLimits R := R.preservesFiniteLimits_of_preservesHomology
  have : Mono (R.map (kernel.ι r)) := inferInstance
  exact IsZero.of_mono (R.map (kernel.ι r)) (subsetCoefficientSheaf_restriction_isZero X C W hCW)

theorem cutoffCoefficientComplex_restriction_isZero (X : TopCat.{0}) (C U : Set X)
    (W : Opens X) (hCW : Disjoint C (W : Set X)) :
    IsZero ((topologicalRestriction ℝ W).rightDerivedFunctorPlus.obj
      (cutoffCoefficientComplex X C U)) := by
  let R := topologicalRestriction ℝ W
  have : R.PreservesHomology := openRestriction_exact ℝ (openInclusion W)
    (openInclusion_isOpenEmbedding W)
  let e := Submission.Lib.HS304DerivedSheaves.exactDerivedSingleIso R 0 (cutoffCoefficientSheaf X C U)
  exact ((DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of W)) 0).map_isZero
    (cutoffCoefficientSheaf_restriction_isZero X C U W hCW)).of_iso e

/-- Direct image of a compact cutoff has every cohomology stalk supported
in the explicit compact image of its source support. -/
theorem derivedPush_cutoff_stalk_isZero {X Y : TopCat.{0}} [T2Space Y]
    (q : X ⟶ Y) (C U : Set X) (hC : IsCompact C) (y : Y) (hy : y ∉ q '' C) (r : ℤ) :
    IsZero (sheafStalk Y
      (cohomologySheaf Y ((derivedPush q).obj (cutoffCoefficientComplex X C U)) r) y) := by
  let N : Opens Y := ⟨(q '' C)ᶜ, (hC.image q.hom.continuous).isClosed.isOpen_compl⟩
  let V : Opens X := (Opens.map q).obj N
  have hCV : Disjoint C (V : Set X) := by
    apply Set.disjoint_left.mpr
    intro x hxC hxV
    exact hxV ⟨x, hxC, rfl⟩
  have hsource : IsZero ((sourcePreimageRestriction ℝ q N).rightDerivedFunctorPlus.obj
      (cutoffCoefficientComplex X C U)) := cutoffCoefficientComplex_restriction_isZero X C U V hCV
  have : (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) (restrictedProjection q N)).Additive :=
    ⟨by intros; rfl⟩
  have : (derivedPush (restrictedProjection q N)).Additive := by
    dsimp [derivedPush]
    infer_instance
  have htarget : IsZero ((topologicalRestriction ℝ N).rightDerivedFunctorPlus.obj
      ((derivedPush q).obj (cutoffCoefficientComplex X C U))) :=
    ((derivedPush (restrictedProjection q N)).map_isZero hsource).of_iso
      ((derivedPushforwardOpenRestrictionIso ℝ q N).app (cutoffCoefficientComplex X C U))
  exact cohomologyStalk_isZero_of_derivedRestriction Y N
    ((derivedPush q).obj (cutoffCoefficientComplex X C U)) htarget y hy r

end

end Submission.Obl.hs304_compact_source_germ_calculus.Poly
