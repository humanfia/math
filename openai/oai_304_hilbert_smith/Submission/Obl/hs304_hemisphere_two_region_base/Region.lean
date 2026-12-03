-- Copied for o258 from this LOT tree, obligation o252 (hs304_reduced_stage_chain),
-- branch x1223 (sessions x1223/x1298 and, for the files it merged, x1218), file
-- Submission/Obl/hs304_reduced_stage_chain/Region.lean; only the namespace is renamed.
import Submission.Obl.hs304_hemisphere_two_region_base.PointSection
import Submission.Obl.hs304_hemisphere_two_region_base.WittMaps

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-!
# Consequences of centered region contraction

For a centered positive region `Y` and a point `p ∈ Y`, `RegionContraction` says that
every native class of `Y` is the class of a pushed point form. Hence the native
augmentation of `Y` is bijective in every degree, and the native Witt group of `Y` is
reached from any smaller native category containing `p`. The nested inclusions commute
with the augmentations and the point sections.
-/

namespace Submission.Obl.hs304_hemisphere_two_region_base

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Lib.HS304PoleRowInputs Submission.Lib.HS304SemialgebraicWitt
open Submission.Lib.HS304SignatureAlgebra
open Submission.Obl.hs304_open_core_image_duality

noncomputable section


variable {j : ℕ} (T : Geometry j) (hT : SemialgebraicDuality T)

/-- Native forms with isometric inclusions have the same class. -/
theorem nativeClass_eq_of_isometry (s : Bool) (W : Set (TestSpace.sphere (2 * j + 3)).top)
    (m : ℕ) {X Y : (nativeDuality T hT s W m).Form}
    (e : ((nativeInclusion T hT s W m).toDualityFunctor.mapForm X).Isometry
      ((nativeInclusion T hT s W m).toDualityFunctor.mapForm Y)) :
    wittClass _ X = wittClass _ Y :=
  wittClass_eq_of_isometry_after (nativeInclusion T hT s W m) e

/-- A nested inclusion followed by the larger inclusion is the smaller inclusion. -/
def nativeNestedIsometry {s s' : Bool} {W W' : Set (TestSpace.sphere (2 * j + 3)).top}
    (h : nativeProp (2 * j + 3) s W ≤ nativeProp (2 * j + 3) s' W') (m : ℕ)
    (X : (nativeDuality T hT s W m).Form) :
    ((nativeInclusion T hT s' W' m).toDualityFunctor.mapForm
      ((nativeNested T hT h m).toDualityFunctor.mapForm X)).Isometry
      ((nativeInclusion T hT s W m).toDualityFunctor.mapForm X) :=
  isometryTrans (mapFormCompIsometry _ _ X)
    (Submission.Obl.hs304_compact_witt_homotopy.Descent.compatibleIsometry
      (reflectDualityFunctorComparison (nativeInclusion T hT s' W' m).toDualityFunctor
        (nativeProp (2 * j + 3) s' W').fullyFaithfulι
        ((nativeProp (2 * j + 3) s' W').lift (nativeProp (2 * j + 3) s W).ι
          (fun A => h _ A.property))
        (nativeInclusion T hT s W m).toDualityFunctor
        ((nativeProp (2 * j + 3) s' W').liftCompιIso _ _)) X)

/-- The nested inclusions commute with the augmentations. -/
theorem augmentation_nested {s s' : Bool} {W W' : Set (TestSpace.sphere (2 * j + 3)).top}
    (h : nativeProp (2 * j + 3) s W ≤ nativeProp (2 * j + 3) s' W') (m : ℕ)
    (x : nativeWitt T hT s W m) :
    nativeMapWittGroup (nativeAugmentation T hT s' W' m)
        (nativeMapWittGroup (nativeNested T hT h m) x) =
      nativeMapWittGroup (nativeAugmentation T hT s W m) x :=
  nativeMap_comp_eq_of_isometry (nativeNested T hT h m) (nativeAugmentation T hT s' W' m)
    (nativeAugmentation T hT s W m) (fun X =>
      isometryTrans (isometrySymm (mapFormCompIsometry _ _ _))
        (isometryTrans
          (nativeMapIsometry (degreePush T m (toPoint (2 * j + 3))).toDualityFunctor
            (nativeNestedIsometry T hT h m X))
          (mapFormCompIsometry _ _ _))) x

/-- The nested inclusions commute with the point sections. -/
theorem nested_pointSection {s s' : Bool} {W W' : Set (TestSpace.sphere (2 * j + 3)).top}
    (h : nativeProp (2 * j + 3) s W ≤ nativeProp (2 * j + 3) s' W') (m : ℕ)
    (p : (TestSpace.sphere (2 * j + 3)).top) (hp : p ∈ W) (hp' : p ∈ W')
    (y : WittGroup (degreeDuality T m TestSpace.point)) :
    nativeMapWittGroup (nativeNested T hT h m)
        (nativeMapWittGroup (nativePointSection T hT s W p hp m) y) =
      nativeMapWittGroup (nativePointSection T hT s' W' p hp' m) y :=
  nativeMap_comp_eq_of_isometry_after (nativePointSection T hT s W p hp m)
    (nativeNested T hT h m) (nativePointSection T hT s' W' p hp' m)
    (nativeInclusion T hT s' W' m) (fun B =>
      isometryTrans (nativeNestedIsometry T hT h m _)
        (isometryTrans (nativePointSectionIsometry T hT s W p hp m B)
          (isometrySymm (nativePointSectionIsometry T hT s' W' p hp' m B)))) y

section Region

variable (hRC : RegionContraction T) (s : Bool) {k : ℕ}
  (l : Fin k → EuclideanSpace ℝ (Fin (2 * j + 3 + 1)) →L[ℝ] ℝ)
  (F : Finset (Finset (Fin k))) (c p : (TestSpace.sphere (2 * j + 3)).top)
  (hF : ∀ t ∈ F, t.Nonempty) (hc : ∀ t ∈ F, ∀ i ∈ t, 0 < l i c.val)
  (hp : p ∈ positiveRegion (2 * j + 3) l F) (m : ℕ)

include hRC hF hc in
/-- Every native form of a centered positive region has the class of a pushed point form. -/
theorem region_form_eq_section (A : (nativeDuality T hT s (positiveRegion (2 * j + 3) l F) m).Form) :
    ∃ y : WittGroup (degreeDuality T m TestSpace.point),
      wittClass _ A = nativeMapWittGroup (nativePointSection T hT s _ p hp m) y := by
  have hRA := hRC s (2 * j + 3) m k l F c p hF hc hp
    ((nativeInclusion T hT s (positiveRegion (2 * j + 3) l F) m).toDualityFunctor.mapForm A)
    A.obj.property.1 A.obj.property.2
  have hB := hRA.1.choose_spec
  have hP := nativeProp_dual T hT s (positiveRegion (2 * j + 3) l F) m
  have h1 := wittEqIn_class (P := nativeProp (2 * j + 3) s (positiveRegion (2 * j + 3) l F))
    (hP := hP) hB A.obj.property (pointPush_native T s _ p hp m hRA.1.choose.obj)
  have h2 := supportedForm_mapForm (hP := hP) A
  have h3 := supportedForm_class_eq (hP := hP) (pointPush_native T s _ p hp m hRA.1.choose.obj)
    ((nativePointSection T hT s _ p hp m).toDualityFunctor.mapForm hRA.1.choose).obj.property
    (isometrySymm (nativePointSectionIsometry T hT s _ p hp m hRA.1.choose))
  have h4 := supportedForm_mapForm (hP := hP)
    ((nativePointSection T hT s _ p hp m).toDualityFunctor.mapForm hRA.1.choose)
  exact ⟨wittClass _ hRA.1.choose,
    h2.symm.trans (h1.trans (h3.trans (h4.trans (nativeMapWittGroup_class _ _).symm)))⟩

include hRC hF hc in
/-- Every native class of a centered positive region is the section of a point class. -/
theorem region_class_eq_section (x : nativeWitt T hT s (positiveRegion (2 * j + 3) l F) m) :
    ∃ y : WittGroup (degreeDuality T m TestSpace.point),
      x = nativeMapWittGroup (nativePointSection T hT s _ p hp m) y := by
  have h := Submission.Lib.HS304WittKernel.wittClass_surjective
    (nativeDuality T hT s (positiveRegion (2 * j + 3) l F) m) x
  have hA := h.choose_spec
  have hy := region_form_eq_section T hT hRC s l F c p hF hc hp m h.choose
  exact ⟨hy.choose, hA.symm.trans hy.choose_spec⟩

include hRC hF hc hp in
/-- The native augmentation of a centered positive region is bijective. -/
theorem region_augmentation_bijective :
    Function.Bijective (nativeMapWittGroup
      (nativeAugmentation T hT s (positiveRegion (2 * j + 3) l F) m)) :=
  bijective_of_section _ _ (augmentation_pointSection_bijective T hT s _ p hp m)
    (region_class_eq_section T hT hRC s l F c p hF hc hp m)

include hRC hF hc hp in
/-- Every native class of a centered positive region comes from any native
category of a smaller set containing the point. -/
theorem region_nested_surjective {s' : Bool} {W : Set (TestSpace.sphere (2 * j + 3)).top}
    (h : nativeProp (2 * j + 3) s' W ≤ nativeProp (2 * j + 3) s (positiveRegion (2 * j + 3) l F))
    (hpW : p ∈ W) :
    Function.Surjective (nativeMapWittGroup (nativeNested T hT h m)) :=
  surjective_of_sections _ (nativeMapWittGroup (nativePointSection T hT s' W p hpW m)) _
    (nested_pointSection T hT h m p hpW hp) (region_class_eq_section T hT hRC s l F c p hF hc hp m)

end Region

end
end Submission.Obl.hs304_hemisphere_two_region_base
