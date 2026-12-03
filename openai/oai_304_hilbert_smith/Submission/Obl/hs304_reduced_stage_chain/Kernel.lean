import Submission.Obl.hs304_reduced_stage_chain.Region
import Submission.Obl.hs304_reduced_stage_chain.NativeRestriction
import Submission.Obl.hs304_reduced_stage_chain.NeutralImageRange

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-!
# The kernel position of a stage boundary

Let `Y` be a centered positive region, `W ⊆ Y` a set containing the point `p`, and
`i` the native inclusion of `W` into `Y` in degree `m`. The second clause of
`RegionContraction` gives, for every native form `A` over `W`, an exact self-functor
`G` of the test category whose underlying functor is isomorphic to the identity, and a
point form `B` such that `G(A)` minus the pushed point form is actually neutral over
`Y`. Restricting `G` to `W` and to `Y` gives exact equivalences commuting with `i`, and
the difference is a form over `W` with actually neutral image over `Y`. These are the
`twist` and `point_injective` inputs of `exact_of_native_pointwise_twists`, so every
boundary whose range is the actual-neutral image of `i` is exact at `W`.
-/

namespace Submission.Obl.hs304_reduced_stage_chain

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Lib.HS304PoleRowInputs Submission.Lib.HS304SemialgebraicWitt
open Submission.Lib.HS304SignatureAlgebra
open Submission.Obl.hs304_open_core_image_duality

noncomputable section

variable {j : ℕ} (T : Geometry j) (hT : SemialgebraicDuality T) (m : ℕ)
  (G : ExactDualityFunctor (degreeDuality T m (TestSpace.sphere (2 * j + 3)))
    (degreeDuality T m (TestSpace.sphere (2 * j + 3))))
  (eG : G.functor ≅ 𝟭 _)

include eG in
/-- A self-functor isomorphic to the identity keeps every native property. -/
theorem nativeProp_twist (s : Bool) (W : Set (TestSpace.sphere (2 * j + 3)).top)
    (X : TestCategory (TestSpace.sphere (2 * j + 3)).top) (hX : nativeProp (2 * j + 3) s W X) :
    nativeProp (2 * j + 3) s W (G.functor.obj X) :=
  (nativeProp (2 * j + 3) s W).prop_of_iso (eG.app X).symm hX

/-- The restriction of such a self-functor to a native category. -/
def nativeTwist (s : Bool) (W : Set (TestSpace.sphere (2 * j + 3)).top) :
    ExactDualityFunctor (nativeDuality T hT s W m) (nativeDuality T hT s W m) :=
  restrictedExactFunctor (nativeProp (2 * j + 3) s W) (nativeProp (2 * j + 3) s W)
    (degreeDuality T m (TestSpace.sphere (2 * j + 3))) (nativeProp_dual T hT s W m)
    (degreeDuality T m (TestSpace.sphere (2 * j + 3))) (nativeProp_dual T hT s W m) G
    (nativeProp_twist T m G eG s W)

/-- The restricted self-functor is isomorphic to the identity. -/
def nativeTwistIso (s : Bool) (W : Set (TestSpace.sphere (2 * j + 3)).top) :
    (nativeTwist T hT m G eG s W).functor ≅ 𝟭 _ :=
  NatIso.ofComponents (fun X => (nativeProp (2 * j + 3) s W).isoMk (eG.app X.obj)) (by
    intro X Y f
    apply (nativeProp (2 * j + 3) s W).ι.map_injective
    exact eG.hom.naturality f.hom)

theorem nativeTwist_isEquivalence (s : Bool) (W : Set (TestSpace.sphere (2 * j + 3)).top) :
    (nativeTwist T hT m G eG s W).functor.IsEquivalence :=
  Functor.isEquivalence_of_iso (nativeTwistIso T hT m G eG s W).symm

/-- The included restricted twist is the twist of the included form. -/
def nativeTwistIsometry (s : Bool) (W : Set (TestSpace.sphere (2 * j + 3)).top)
    (A : (nativeDuality T hT s W m).Form) :
    ((nativeInclusion T hT s W m).toDualityFunctor.mapForm
      ((nativeTwist T hT m G eG s W).toDualityFunctor.mapForm A)).Isometry
      (G.toDualityFunctor.mapForm ((nativeInclusion T hT s W m).toDualityFunctor.mapForm A)) :=
  isometryTrans (mapFormCompIsometry _ _ A)
    (isometryTrans
      (Submission.Obl.hs304_compact_witt_homotopy.Descent.compatibleIsometry
        (restrictedExactFunctorComparison (nativeProp (2 * j + 3) s W) (nativeProp (2 * j + 3) s W)
          (degreeDuality T m (TestSpace.sphere (2 * j + 3))) (nativeProp_dual T hT s W m)
          (degreeDuality T m (TestSpace.sphere (2 * j + 3))) (nativeProp_dual T hT s W m) G
          (nativeProp_twist T m G eG s W)) A)
      (isometrySymm (mapFormCompIsometry _ _ A)))

/-- The twists over `W` and over `Y` commute with the native inclusion. -/
def nativeTwistSquare {s : Bool} {W Y : Set (TestSpace.sphere (2 * j + 3)).top}
    (h : nativeProp (2 * j + 3) s W ≤ nativeProp (2 * j + 3) s Y)
    (A : (nativeDuality T hT s W m).Form) :
    ((nativeNested T hT h m).toDualityFunctor.mapForm
      ((nativeTwist T hT m G eG s W).toDualityFunctor.mapForm A)).Isometry
      ((nativeTwist T hT m G eG s Y).toDualityFunctor.mapForm
        ((nativeNested T hT h m).toDualityFunctor.mapForm A)) :=
  nativeReflectIsometry (nativeInclusion T hT s Y m).toDualityFunctor
    (isometryTrans (nativeNestedIsometry T hT h m _)
      (isometryTrans (nativeTwistIsometry T hT m G eG s W A)
        (isometryTrans
          (nativeMapIsometry G.toDualityFunctor (isometrySymm (nativeNestedIsometry T hT h m A)))
          (isometrySymm (nativeTwistIsometry T hT m G eG s Y _)))))

section Difference

variable (s : Bool) (W Y : Set (TestSpace.sphere (2 * j + 3)).top) (hWY : W ⊆ Y)
  (p : (TestSpace.sphere (2 * j + 3)).top) (hpW : p ∈ W)

include hpW in
/-- An actually neutral difference over `Y` of a twisted form over `W` and a pushed
point form is a class over `W` with actually neutral image over `Y`. -/
theorem twist_difference_mem (A : (nativeDuality T hT s W m).Form) (x : nativeWitt T hT s W m)
    (hA : wittClass _ A = x) (B : (degreeDuality T m TestSpace.point).Form)
    (hND : NeutralDiffIn (degreeDuality T m (TestSpace.sphere (2 * j + 3))) (nativeProp (2 * j + 3) s Y)
      (G.toDualityFunctor.mapForm ((nativeInclusion T hT s W m).toDualityFunctor.mapForm A))
      ((degreePush T m (atPoint (2 * j + 3) p)).toDualityFunctor.mapForm B)) :
    nativeMapWittGroup (nativeTwist T hT m G eG s W) x -
        nativeMapWittGroup (nativePointSection T hT s W p hpW m) (wittClass _ B) ∈
      neutralImageClasses (nativeNested T hT (nativeProp_mono (s := s) (s' := s) le_rfl hWY) m) := by
  have hP := nativeProp_dual T hT s W m
  have hopp := hND.choose_spec.choose_spec.1
  have hsum := hND.choose_spec.choose_spec.2.1
  have hNY := hND.choose_spec.choose_spec.2.2
  have hGA : nativeProp (2 * j + 3) s W
      (G.toDualityFunctor.mapForm ((nativeInclusion T hT s W m).toDualityFunctor.mapForm A)).obj :=
    nativeProp_twist T m G eG s W _ A.obj.property
  have hpush : nativeProp (2 * j + 3) s W
      ((degreePush T m (atPoint (2 * j + 3) p)).toDualityFunctor.mapForm B).obj :=
    pointPush_native T s W p hpW m B.obj
  have hB' := prop_of_isOpposite hopp hpush
  have hE := prop_of_isOrthogonalSum hsum hGA hB'
  have hGAc : wittClass _ (supportedForm _ _ hP _ hGA) =
      nativeMapWittGroup (nativeTwist T hT m G eG s W) x :=
    (supportedForm_class_eq hGA ((nativeTwist T hT m G eG s W).toDualityFunctor.mapForm A).obj.property
      (isometrySymm (nativeTwistIsometry T hT m G eG s W A))).trans
      ((supportedForm_mapForm _).trans
        ((nativeMapWittGroup_class _ A).symm.trans (congrArg _ hA)))
  have hsec : wittClass _ (supportedForm _ _ hP _ hpush) =
      nativeMapWittGroup (nativePointSection T hT s W p hpW m) (wittClass _ B) :=
    (supportedForm_class_eq hpush ((nativePointSection T hT s W p hpW m).toDualityFunctor.mapForm B).obj.property
      (isometrySymm (nativePointSectionIsometry T hT s W p hpW m B))).trans
      ((supportedForm_mapForm _).trans (nativeMapWittGroup_class _ B).symm)
  have hclass := eq_sub_of_add_eq _ _ _ _
    ((supportedForm_class_orthogonal hGA hB' hE hsum).trans (congrArg (· + _) hGAc))
    ((congrArg (· + _) hsec).symm.trans (supportedForm_class_opposite hpush hB' hopp))
  have hPY := nativeProp_dual T hT s Y m
  have hn := supportedForm_isNeutral (hP := hPY) hNY.1 hNY.2.choose hNY.2.choose_spec
  have iso := nativeReflectIsometry (nativeInclusion T hT s Y m).toDualityFunctor
    (isometryTrans (nativeNestedIsometry T hT (nativeProp_mono (s := s) (s' := s) le_rfl hWY) m _)
      (isometryTrans (supportedFormIsometry _ _ hP _ hE)
        (isometrySymm (supportedFormIsometry _ _ hPY _ hNY.1))))
  exact ⟨supportedForm _ _ hP _ hE, hclass, ⟨lagrangianOfIsometry (isometrySymm iso) hn.some⟩⟩

end Difference

section Region

variable (hRC : RegionContraction T) (s : Bool) {k : ℕ}
  (l : Fin k → EuclideanSpace ℝ (Fin (2 * j + 3 + 1)) →L[ℝ] ℝ)
  (F : Finset (Finset (Fin k))) (c p : (TestSpace.sphere (2 * j + 3)).top)
  (hF : ∀ t ∈ F, t.Nonempty) (hc : ∀ t ∈ F, ∀ i ∈ t, 0 < l i c.val)
  (W : Set (TestSpace.sphere (2 * j + 3)).top) (hpW : p ∈ W)
  (hWY : W ⊆ positiveRegion (2 * j + 3) l F)

/-- The native inclusion of `W` into the centered region. -/
abbrev regionIncl : ExactDualityFunctor (nativeDuality T hT s W m)
    (nativeDuality T hT s (positiveRegion (2 * j + 3) l F) m) :=
  nativeNested T hT (nativeProp_mono le_rfl hWY) m

include hRC hF hc hpW in
/-- Every native class over `W` has a twist whose difference with a pushed point
class is the class of a form with actually neutral image over the region. -/
theorem region_twist (x : nativeWitt T hT s W m) :
    ∃ (Fw : ExactDualityFunctor (nativeDuality T hT s W m) (nativeDuality T hT s W m))
      (Gy : ExactDualityFunctor (nativeDuality T hT s (positiveRegion (2 * j + 3) l F) m)
        (nativeDuality T hT s (positiveRegion (2 * j + 3) l F) m)),
      Fw.functor.IsEquivalence ∧ Gy.functor.IsEquivalence ∧
      Nonempty (∀ A : (nativeDuality T hT s W m).Form,
        ((regionIncl T hT m s l F W hWY).toDualityFunctor.mapForm
          (Fw.toDualityFunctor.mapForm A)).Isometry
        (Gy.toDualityFunctor.mapForm
          ((regionIncl T hT m s l F W hWY).toDualityFunctor.mapForm A))) ∧
      ∃ b : WittGroup (degreeDuality T m TestSpace.point),
        nativeMapWittGroup Fw x -
          nativeMapWittGroup (nativePointSection T hT s W p hpW m) b ∈
          neutralImageClasses (regionIncl T hT m s l F W hWY) := by
  have hA := (Submission.Lib.HS304WittKernel.wittClass_surjective
    (nativeDuality T hT s W m) x).choose_spec
  have hY := nativeProp_mono (s := s) (s' := s) le_rfl hWY
  have hRA := hRC s (2 * j + 3) m k l F c p hF hc (hWY hpW)
    ((nativeInclusion T hT s W m).toDualityFunctor.mapForm
      (Submission.Lib.HS304WittKernel.wittClass_surjective (nativeDuality T hT s W m) x).choose)
    (hY _ (Submission.Lib.HS304WittKernel.wittClass_surjective
      (nativeDuality T hT s W m) x).choose.obj.property).1
    (hY _ (Submission.Lib.HS304WittKernel.wittClass_surjective
      (nativeDuality T hT s W m) x).choose.obj.property).2
  have h2 := hRA.2
  have eG := h2.choose_spec.choose_spec.1.some
  exact ⟨nativeTwist T hT m h2.choose eG s W,
    nativeTwist T hT m h2.choose eG s (positiveRegion (2 * j + 3) l F),
    nativeTwist_isEquivalence T hT m h2.choose eG s W,
    nativeTwist_isEquivalence T hT m h2.choose eG s (positiveRegion (2 * j + 3) l F),
    ⟨nativeTwistSquare T hT m h2.choose eG (nativeProp_mono le_rfl hWY)⟩,
    wittClass _ h2.choose_spec.choose,
    twist_difference_mem T hT m h2.choose eG s W (positiveRegion (2 * j + 3) l F) hWY p hpW
      _ x hA _ h2.choose_spec.choose_spec.2⟩

include hRC hF hc hpW in
/-- Every boundary into the native Witt group over `W` whose range is the actual-neutral
image of the inclusion into the centered region is exact at `W`. -/
theorem region_kernel_exact {Q : Type*} [AddCommGroup Q] (δ : Q →+ nativeWitt T hT s W m)
    (range : ∀ x, x ∈ δ.range ↔ x ∈ neutralImageClasses (regionIncl T hT m s l F W hWY)) :
    Function.Exact δ (nativeMapWittGroup (regionIncl T hT m s l F W hWY)) :=
  exact_of_native_pointwise_twists (regionIncl T hT m s l F W hWY) δ
    (nativeMapWittGroup (nativePointSection T hT s W p hpW m)) range
    (injective_of_comp_eq _
      (nativeMapWittGroup (nativeAugmentation T hT s (positiveRegion (2 * j + 3) l F) m))
      ((nativeMapWittGroup (nativeAugmentation T hT s (positiveRegion (2 * j + 3) l F) m)).comp
        (nativeMapWittGroup (nativePointSection T hT s _ p (hWY hpW) m)))
      (fun y => congrArg (nativeMapWittGroup
          (nativeAugmentation T hT s (positiveRegion (2 * j + 3) l F) m))
        (nested_pointSection T hT (nativeProp_mono le_rfl hWY) m p hpW (hWY hpW) y))
      (augmentation_pointSection_bijective T hT s _ p (hWY hpW) m).1)
    (fun x _ => region_twist T hT m hRC s l F c p hF hc W hpW hWY x)

end Region

end

end Submission.Obl.hs304_reduced_stage_chain
