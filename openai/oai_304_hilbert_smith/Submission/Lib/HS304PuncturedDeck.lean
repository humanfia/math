-- Adapted from: here:o239
import Submission.Lib.HS304SheetGeometry.Multiplier
import Submission.Lib.HS304CompactSourceFunctors.OpenComparisons
import Submission.Lib.HS304DerivedSheaves.SheafComposition

/-!
Concrete data and fixed maps for a square deck homeomorphism above a
punctured sphere pushforward. This module asserts no pairing-preservation
or comparison-rigidity theorem.
-/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Lib.HS304PuncturedDeck

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry

noncomputable section

local instance deckDerived (Z : TopCat.{0}) : HasDerivedCategory (RealSheaf Z) :=
  derivedChoice Z
local instance deckCoreTriangulated (Z : TopCat.{0}) :
    (testObjects Z).IsTriangulated := testObjects_triangulated Z
local instance deckLocalTriangulated {Z : TestSpace} (L : LocalCategoryData Z) :
    L.objects.IsTriangulated := L.triangulated
local instance deckRestrictionAdditive {X U : TestSpace} (i : C(U.top, X.top))
    (hi : IsOpenEmbedding i) : (openSheafRestriction i hi).Additive :=
  openRestrictionAdditive i hi
local instance deckRestrictionExact {X U : TestSpace} (i : C(U.top, X.top))
    (hi : IsOpenEmbedding i) : (openSheafRestriction i hi).PreservesHomology :=
  Submission.Lib.HS304TestTopology.openRestriction_exact ℝ (TopCat.ofHom i) hi

/-- A connected chart, a square homeomorphism, and a sphere map invariant
on that chart. The entire preimage of the punctured target lies in it. -/
structure Data (j : ℕ) where
  target : TestSpace
  map : C((TestSpace.sphere (2 * j + 3)).top, target.top)
  omitted : target.top
  chart : Opens (EuclideanSpace ℝ (Fin (2 * j + 3)))
  connected : IsConnected (chart : Set (EuclideanSpace ℝ (Fin (2 * j + 3))))
  inclusion : C(chart, (TestSpace.sphere (2 * j + 3)).top)
  inclusion_open : IsOpenEmbedding inclusion
  translation : chart ≃ₜ chart
  square : ∃ r : chart ≃ₜ chart, r.trans r = translation
  invariant : ∀ w : chart, map (inclusion (translation w)) = map (inclusion w)
  covers : ∀ s : (TestSpace.sphere (2 * j + 3)).top,
    map s ≠ omitted → ∃ w : chart, inclusion w = s

namespace Data

variable {j : ℕ} (D : Data j)

def regionOpen : Opens D.chart :=
  (Opens.map (TopCat.ofHom (D.map.comp D.inclusion))).obj
    (puncturedOpen D.target D.omitted)

def region : TestSpace :=
  openSpace (TestSpace.euclideanOpen (2 * j + 3) D.chart) D.regionOpen

def projection : C(D.region.top, (puncture D.target D.omitted).top) :=
  ⟨fun w => ⟨D.map (D.inclusion w.val), w.property⟩,
    (D.map.continuous.comp (D.inclusion.continuous.comp continuous_subtype_val)).subtype_mk _⟩

def regionInclusion : C(D.region.top, (TestSpace.sphere (2 * j + 3)).top) :=
  ⟨fun w => D.inclusion w.val, D.inclusion.continuous.comp continuous_subtype_val⟩

theorem regionInclusion_open : IsOpenEmbedding D.regionInclusion :=
  D.inclusion_open.comp D.regionOpen.isOpen.isOpenEmbedding_subtypeVal

-- Adapted from this LOT tree (originally o166/x0611),
-- Submission/Obl/hs304_test_map_compactifications/Pullback.lean.
private theorem pullback_of_embedding {P X Y Z : Type} [TopologicalSpace P]
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (a : C(P, X)) (b : C(P, Y)) (f : C(X, Z)) (g : C(Y, Z))
    (comm : f.comp a = g.comp b) (ha : IsEmbedding a) (hg : Function.Injective g)
    (cover : f ⁻¹' Set.range g ⊆ Set.range a) :
    IsPullback (TopCat.ofHom a) (TopCat.ofHom b) (TopCat.ofHom f) (TopCat.ofHom g) := by
  have w : CommSq (TopCat.ofHom a) (TopCat.ofHom b) (TopCat.ofHom f) (TopCat.ofHom g) :=
    ⟨by ext x; exact DFunLike.congr_fun comm x⟩
  refine IsPullback.of_isLimit' w ?_
  have mem : ∀ (s : PullbackCone (TopCat.ofHom f) (TopCat.ofHom g)) (t : s.pt),
      s.fst t ∈ Set.range a := fun s t =>
    cover ⟨s.snd t, (ConcreteCategory.congr_hom s.condition t).symm⟩
  let lift : ∀ s : PullbackCone (TopCat.ofHom f) (TopCat.ofHom g), s.pt ⟶ TopCat.of P :=
    fun s => TopCat.ofHom
      { toFun := fun t => ha.toHomeomorph.symm ⟨s.fst t, mem s t⟩
        continuous_toFun := ha.toHomeomorph.symm.continuous.comp
          (s.fst.hom.continuous.subtype_mk _) }
  have lift_a : ∀ (s : PullbackCone (TopCat.ofHom f) (TopCat.ofHom g)) (t : s.pt),
      a (lift s t) = s.fst t := fun s t =>
    congrArg Subtype.val (ha.toHomeomorph.apply_symm_apply ⟨s.fst t, mem s t⟩)
  refine PullbackCone.IsLimit.mk w.w lift ?_ ?_ ?_
  · intro s
    ext t
    exact lift_a s t
  · intro s
    ext t
    apply hg
    have h₁ := DFunLike.congr_fun comm (lift s t)
    simp only [ContinuousMap.comp_apply] at h₁
    change g (b (lift s t)) = g (s.snd t)
    rw [← h₁, lift_a s t]
    exact ConcreteCategory.congr_hom s.condition t
  · intro s m hm _
    ext t
    apply ha.injective
    rw [lift_a s t]
    exact ConcreteCategory.congr_hom hm t

theorem isPullback :
    IsPullback (TopCat.ofHom D.regionInclusion) (TopCat.ofHom D.projection)
      (TopCat.ofHom D.map) (TopCat.ofHom (punctureInclusion D.target D.omitted)) := by
  apply pullback_of_embedding D.regionInclusion D.projection D.map
    (punctureInclusion D.target D.omitted)
  · rfl
  · exact D.regionInclusion_open.isEmbedding
  · exact Subtype.val_injective
  · rintro s ⟨v, hv⟩
    have hs : D.map s ≠ D.omitted := by
      rw [← hv]
      exact v.property
    obtain ⟨w, hw⟩ := D.covers s hs
    refine ⟨⟨w, ?_⟩, hw⟩
    change D.map (D.inclusion w) ≠ D.omitted
    rw [hw]
    exact hs

def regionTranslation : D.region.top ≃ₜ D.region.top :=
  D.translation.subtype (fun w => by
    change D.map (D.inclusion w) ≠ D.omitted ↔
      D.map (D.inclusion (D.translation w)) ≠ D.omitted
    rw [D.invariant w])

theorem translation_over :
    TopCat.ofHom (D.regionTranslation : C(D.region.top, D.region.top)) ≫
      TopCat.ofHom D.projection = TopCat.ofHom D.projection := by
  ext w
  apply Subtype.ext
  exact D.invariant w.val

/-- Only the actual underlying maps occur in this coefficient comparison. -/
def restrictedCoefficientIso :
    (openSheafRestriction D.regionInclusion D.regionInclusion_open).rightDerivedFunctorPlus.obj
        (Chart.coefficient (TestSpace.sphere (2 * j + 3)).top) ≅
      Chart.coefficient D.region.top :=
  Submission.Lib.HS304DerivedSheaves.exactDerivedSingleIso
      (openSheafRestriction D.regionInclusion D.regionInclusion_open) 0
      ((constantSheaf (Opens.grothendieckTopology (TestSpace.sphere (2 * j + 3)).top)
        (ModuleCat.{0} ℝ)).obj Submission.Lib.HS304SheafCharacters.realComplexPlaneModule) ≪≫
    (DerivedCategory.Plus.singleFunctor (RealSheaf D.region.top) 0).mapIso
      ((Submission.Lib.HS304SheetGeometry.openConstantIso ℝ
        (TopCat.ofHom D.regionInclusion) D.regionInclusion_open).app
          Submission.Lib.HS304SheafCharacters.realComplexPlaneModule)

/-- The exact restricted push of the given sphere plane. -/
def form (T : Geometry j) :
    (T.localTheory.duality (puncture D.target D.omitted)).Form :=
  restrictedForm T D.target D.omitted
    ((T.push (TestSpace.sphere (2 * j + 3)) D.target D.map).mapForm (spherePlane T))

/-- The fixed ambient comparison, ending before open base change. -/
def ambientIso (T : Geometry j) [IsIso (planeCoefficientMap T)] :
    (localInclusion (T.localData (puncture D.target D.omitted))).obj (D.form T).obj ≅
      (restriction T D.target D.omitted).obj
        ((derivedPush (TopCat.ofHom D.map)).obj
          (Chart.coefficient (TestSpace.sphere (2 * j + 3)).top)) :=
  restrictedAmbientIso T D.target D.omitted
      ((T.push (TestSpace.sphere (2 * j + 3)) D.target D.map).mapForm (spherePlane T)) ≪≫
    (restriction T D.target D.omitted).mapIso
      ((T.underlyingPush (TestSpace.sphere (2 * j + 3)) D.target D.map).app
        (spherePlane T).obj) ≪≫
    (restriction T D.target D.omitted).mapIso
      ((derivedPush (TopCat.ofHom D.map)).mapIso (asIso (planeCoefficientMap T)))

/-- Canonical open base change and coefficient-one restriction identify
the native object with the actual finite-source direct image. -/
def comparison (T : Geometry j) [IsIso (planeCoefficientMap T)] :
    (localInclusion (T.localData (puncture D.target D.omitted))).obj (D.form T).obj ≅
      (derivedPush (TopCat.ofHom D.projection)).obj (Chart.coefficient D.region.top) :=
  D.ambientIso T ≪≫
    (Submission.Lib.HS304SheetGeometry.restrictionDerivedIso
      (punctureInclusion D.target D.omitted) (punctureInclusion_open D.target D.omitted)
      (T.localTheory.ambientRestriction D.target (puncture D.target D.omitted)
        (punctureInclusion D.target D.omitted)
        (punctureInclusion_open D.target D.omitted))).app
      ((derivedPush (TopCat.ofHom D.map)).obj
        (Chart.coefficient (TestSpace.sphere (2 * j + 3)).top)) ≪≫
    (Submission.Lib.HS304CompactSourceFunctors.ambientOpenBaseChange
      (TestSpace.sphere (2 * j + 3)) D.target D.region (puncture D.target D.omitted)
      D.map D.projection D.regionInclusion (punctureInclusion D.target D.omitted)
      D.regionInclusion_open (punctureInclusion_open D.target D.omitted)
      D.isPullback).app (Chart.coefficient (TestSpace.sphere (2 * j + 3)).top) ≪≫
    (derivedPush (TopCat.ofHom D.projection)).mapIso D.restrictedCoefficientIso

-- Adapted from this LOT tree, o239/x0994, 83c9761,
-- Submission/Obl/hs304_native_orbit_generator_isometry/DerivedInvariantPush.lean.
/-- The derived action uses the canonical composition comparison and the
actual coefficient-one map, followed by equality transport of the base. -/
def regionEnd : End ((derivedPush (TopCat.ofHom D.projection)).obj
    (Chart.coefficient D.region.top)) :=
  (derivedPush (TopCat.ofHom D.projection)).map
      (Submission.Lib.HS304TestTopology.canonicalConstantDerivedPush ℝ
        Submission.Lib.HS304SheafCharacters.realComplexPlaneModule
        (TopCat.ofHom (D.regionTranslation : C(D.region.top, D.region.top)))) ≫
    (Submission.Lib.HS304DerivedSheaves.derivedPushforwardCompIso ℝ
      (TopCat.ofHom (D.regionTranslation : C(D.region.top, D.region.top)))
      (TopCat.ofHom D.projection)).inv.app (Chart.coefficient D.region.top) ≫
    (eqToIso (congrArg (fun f => derivedPush f) D.translation_over)).hom.app
      (Chart.coefficient D.region.top)

/-- A concrete native endomorphism; its definition includes no isometry
or duality-compatible choice. -/
def nativeEnd (T : Geometry j) [IsIso (planeCoefficientMap T)] : End (D.form T).obj :=
  (localInclusion (T.localData (puncture D.target D.omitted))).preimage
    ((D.comparison T).hom ≫ D.regionEnd ≫ (D.comparison T).inv)

end Data

-- The chart adapter follows the literal topology in this LOT tree,
-- o239/x0976, 82ca64b, ChartTopology.lean and 85fa8c5, RestrictedLine.lean.
def sphereInclusion {j : ℕ} (W : Opens (EuclideanSpace ℝ (Fin (2 * j + 3)))) :
    C(W, (TestSpace.sphere (2 * j + 3)).top) :=
  ⟨fun w => Submission.Seed.HSPort.hs_newman.onePointSphereHomeomorph (2 * j + 2)
      (OnePoint.some w.val),
    (Submission.Seed.HSPort.hs_newman.onePointSphereHomeomorph (2 * j + 2)).continuous.comp
      (OnePoint.continuous_coe.comp continuous_subtype_val)⟩

theorem sphereInclusion_open {j : ℕ}
    (W : Opens (EuclideanSpace ℝ (Fin (2 * j + 3)))) : IsOpenEmbedding (sphereInclusion W) :=
  (Submission.Seed.HSPort.hs_newman.onePointSphereHomeomorph (2 * j + 2)).isOpenEmbedding.comp
    (OnePoint.isOpenEmbedding_coe.comp W.isOpen.isOpenEmbedding_subtypeVal)

private theorem collapse_fiber {j p : ℕ} [Fact p.Prime] (C : Chart j p)
    (s : (TestSpace.sphere (2 * j + 3)).top) (w : C.W)
    (h : C.collapse s = OnePoint.some w) : s = sphereInclusion C.W w := by
  obtain ⟨x, rfl⟩ :=
    (Submission.Seed.HSPort.hs_newman.onePointSphereHomeomorph (2 * j + 2)).surjective s
  induction x using OnePoint.rec with
  | infty =>
    rw [C.collapse_infinity] at h
    exact (OnePoint.infty_ne_coe w h).elim
  | coe x =>
    by_cases hx : x ∈ C.W
    · rw [C.collapse_some ⟨x, hx⟩] at h
      have hw : (⟨x, hx⟩ : C.W) = w := OnePoint.coe_injective h
      cases hw
      rfl
    · rw [C.collapse_outside x hx] at h
      exact (OnePoint.infty_ne_coe w h).elim

/-- The inverse generator gives concrete square-deck data, without using
the orbit coefficient sheaf or its generator morphism. -/
def ofChart {j p : ℕ} [Fact p.Prime] (C : Chart j p)
    (X : TestSpace) (t : C(C.Orbit, X.top)) : Data j := by
  letI := C.action
  letI := C.continuousAction
  refine
    { target := X
      map := C.testMap X t
      omitted := t C.infinity
      chart := C.W
      connected := C.connected
      inclusion := sphereInclusion C.W
      inclusion_open := sphereInclusion_open C.W
      translation := Homeomorph.vadd (α := C.W) (-1 : PadicInt p)
      square := ?_
      invariant := ?_
      covers := ?_ }
  · obtain ⟨r, hr⟩ := C.square (-1)
    refine ⟨r, ?_⟩
    apply Homeomorph.ext
    intro w
    exact hr w
  · intro w
    change t (C.orbitMap (C.collapse (sphereInclusion C.W (C.action.vadd (-1) w)))) =
      t (C.orbitMap (C.collapse (sphereInclusion C.W w)))
    have hc (v : C.W) : C.collapse (sphereInclusion C.W v) = OnePoint.some v :=
      C.collapse_some v
    rw [hc, hc, ← C.action_some]
    exact congrArg t
      (Submission.Lib.HS304SheetGeometry.chart_orbitMap_vadd C (-1) (OnePoint.some w))
  · intro s hs
    have hc : C.collapse s ≠ OnePoint.infty := by
      intro h
      change t (C.orbitMap (C.collapse s)) ≠ t C.infinity at hs
      rw [h] at hs
      exact hs rfl
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.mp hc
    exact ⟨w, (collapse_fiber C s w hw.symm).symm⟩

end
end Submission.Lib.HS304PuncturedDeck
