-- Adapted from this LOT tree, o239 `hs304_native_orbit_generator_isometry`,
-- session x1000, commit ed9f597c (branch x1000 at 207751e7),
-- Submission/Obl/hs304_native_orbit_generator_isometry/ChartTopology.lean.
-- Only the namespace was renamed into this obligation's namespace.
import Submission.Obl.hs304_orbit_generator_eq_punctured_deck.RestrictedLine
import Submission.Lib.HS304SheetGeometry.Multiplier
import Submission.Lib.HS304TestTopology.FiniteRegion
import Submission.Obl.hs304_test_map_compactifications.Pullback

/-! The actual finite chart above a punctured target and its deck translations. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_orbit_generator_eq_punctured_deck

open CategoryTheory TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry

noncomputable section

variable {j p : ℕ} [Fact p.Prime] (C : Chart j p)

local instance chartTopologyAction : AddAction (PadicInt p) C.W := C.action
local instance chartTopologyContinuous : ContinuousVAdd (PadicInt p) C.W := C.continuousAction
local instance chartTopologyCompactAction : AddAction (PadicInt p) (OnePoint C.W) := C.compactAction
local instance chartTopologyCompactContinuous : ContinuousVAdd (PadicInt p) (OnePoint C.W) := C.continuousCompactAction
local instance chartTopologyT2 (X : TestSpace) : T2Space X.top := testT2 X

/-- The collapse equation on the literal chart inclusion. -/
theorem collapse_chartSphereInclusion (w : C.W) :
    C.collapse (chartSphereInclusion C.W w) = OnePoint.some w :=
  C.collapse_some w

/-- Every finite fiber of the collapse consists of the specified chart point. -/
theorem collapse_fiber_chart (s : (TestSpace.sphere (2 * j + 3)).top) (w : C.W) :
    C.collapse s = OnePoint.some w ↔ s = chartSphereInclusion C.W w := by
  constructor
  · intro hs
    obtain ⟨x, rfl⟩ :=
      (Submission.Seed.HSPort.hs_newman.onePointSphereHomeomorph (2 * j + 2)).surjective s
    induction x using OnePoint.rec with
    | infty =>
      rw [C.collapse_infinity] at hs
      exact (OnePoint.infty_ne_coe w hs).elim
    | coe x =>
      by_cases hx : x ∈ C.W
      · rw [C.collapse_some ⟨x, hx⟩] at hs
        have hw : (⟨x, hx⟩ : C.W) = w := OnePoint.coe_injective hs
        cases hw
        rfl
      · rw [C.collapse_outside x hx] at hs
        exact (OnePoint.infty_ne_coe w hs).elim
  · rintro rfl
    exact collapse_chartSphereInclusion C w

/-- The finite chart map to the actual compact target. -/
def finiteTestMap (X : TestSpace) (t : C(C.Orbit, X.top)) : C(C.W, X.top) :=
  (C.testMap X t).comp (chartSphereInclusion C.W)

theorem finiteTestMap_apply (X : TestSpace) (t : C(C.Orbit, X.top)) (w : C.W) :
    finiteTestMap C X t w = t (C.orbitMap (OnePoint.some w)) := by
  change t (C.orbitMap (C.collapse (chartSphereInclusion C.W w))) = _
  rw [collapse_chartSphereInclusion C]

theorem testMap_chartSphereInclusion (X : TestSpace) (t : C(C.Orbit, X.top)) (w : C.W) :
    C.testMap X t (chartSphereInclusion C.W w) = finiteTestMap C X t w := rfl

theorem finiteTestMap_vadd (X : TestSpace) (t : C(C.Orbit, X.top))
    (b : PadicInt p) (w : C.W) :
    finiteTestMap C X t (b +ᵥ w) = finiteTestMap C X t w := by
  rw [finiteTestMap_apply, finiteTestMap_apply]
  change t (C.orbitMap (OnePoint.some (C.action.vadd b w))) = _
  rw [← C.action_some]
  exact congrArg t (Submission.Lib.HS304SheetGeometry.chart_orbitMap_vadd C b (OnePoint.some w))

/-- The open part of the finite chart lying above the punctured target. -/
def finiteSourceOpen (X : TestSpace) (t : C(C.Orbit, X.top)) : Opens C.W :=
  (Opens.map (TopCat.ofHom (finiteTestMap C X t))).obj (puncturedOpen X (t C.infinity))

/-- The proper-source region in the specified Euclidean test model. -/
def finiteSourceTest (X : TestSpace) (t : C(C.Orbit, X.top)) : TestSpace :=
  openSpace (TestSpace.euclideanOpen (2 * j + 3) C.W) (finiteSourceOpen C X t)

/-- The actual projection from the finite source region to the punctured target. -/
def finiteSourceProjection (X : TestSpace) (t : C(C.Orbit, X.top)) :
    C((finiteSourceTest C X t).top, (puncture X (t C.infinity)).top) :=
  ⟨fun w => ⟨finiteTestMap C X t w.val, w.property⟩,
    ((finiteTestMap C X t).continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- Every actual chart translation restricts to a homeomorphism of this source. -/
def finiteSourceTranslation (X : TestSpace) (t : C(C.Orbit, X.top)) (b : PadicInt p) :
    (finiteSourceTest C X t).top ≃ₜ (finiteSourceTest C X t).top :=
  (Homeomorph.vadd (α := C.W) b).subtype (fun w => by
    change finiteTestMap C X t w ≠ t C.infinity ↔
      finiteTestMap C X t (b +ᵥ w) ≠ t C.infinity
    rw [finiteTestMap_vadd C X t])

theorem finiteSourceProjection_translation (X : TestSpace) (t : C(C.Orbit, X.top))
    (b : PadicInt p) (w : (finiteSourceTest C X t).top) :
    finiteSourceProjection C X t (finiteSourceTranslation C X t b w) =
      finiteSourceProjection C X t w := by
  apply Subtype.ext
  exact finiteTestMap_vadd C X t b w.val

/-- The actual source open in the sphere above the punctured target. -/
def sphereSourceOpen (X : TestSpace) (t : C(C.Orbit, X.top)) :
    Opens (TestSpace.sphere (2 * j + 3)).top :=
  (Opens.map (TopCat.ofHom (C.testMap X t))).obj (puncturedOpen X (t C.infinity))

def sphereSourceTest (X : TestSpace) (t : C(C.Orbit, X.top)) : TestSpace :=
  openSpace (TestSpace.sphere (2 * j + 3)) (sphereSourceOpen C X t)

def sphereSourceProjection (X : TestSpace) (t : C(C.Orbit, X.top)) :
    C((sphereSourceTest C X t).top, (puncture X (t C.infinity)).top) :=
  ⟨fun s => ⟨C.testMap X t s.val, s.property⟩,
    ((C.testMap X t).continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- The collapse equations identify the entire punctured source with the
finite chart region, including its actual inclusion in the sphere. -/
def finiteSourceSphereHomeomorph (X : TestSpace) (t : C(C.Orbit, X.top)) :
    (finiteSourceTest C X t).top ≃ₜ (sphereSourceTest C X t).top := by
  let V := puncturedOpen X (t C.infinity)
  let eh : (finiteSourceTest C X t).top ≃ₜ
      {w : C.W | (t.comp C.orbitMap) (OnePoint.some w) ∈ V} :=
    Homeomorph.setCongr (by
      ext w
      change finiteTestMap C X t w ∈ V ↔ (t.comp C.orbitMap) (OnePoint.some w) ∈ V
      rw [finiteTestMap_apply]
      rfl)
  let ef := eh.trans (Submission.Lib.HS304TestTopology.finitePartRegionHomeomorph
    (t.comp C.orbitMap) (V : Set X.top) (by
      change ¬ t (C.orbitMap OnePoint.infty) ≠ t C.infinity
      exact not_not.mpr rfl))
  let toSphere (w : (finiteSourceTest C X t).top) : (sphereSourceTest C X t).top :=
    ⟨chartSphereInclusion C.W w.val, by
      change C.testMap X t (chartSphereInclusion C.W w.val) ≠ t C.infinity
      rw [testMap_chartSphereInclusion C X t]
      exact w.property⟩
  let toCompact (s : (sphereSourceTest C X t).top) :
      {x : OnePoint C.W | t (C.orbitMap x) ∈ V} :=
    ⟨C.collapse s.val, s.property⟩
  refine
    { toFun := toSphere
      invFun := fun s => ef.symm (toCompact s)
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · intro w
    have he : toCompact (toSphere w) = ef w := by
      apply Subtype.ext
      exact collapse_chartSphereInclusion C w.val
    change ef.symm (toCompact (toSphere w)) = w
    rw [he]
    exact ef.symm_apply_apply w
  · intro s
    apply Subtype.ext
    have he : OnePoint.some (ef.symm (toCompact s)).val = C.collapse s.val :=
      congrArg Subtype.val (ef.apply_symm_apply (toCompact s))
    exact ((collapse_fiber_chart C s.val _).mp he.symm).symm
  · exact ((chartSphereInclusion C.W).continuous.comp continuous_subtype_val).subtype_mk _
  · exact ef.symm.continuous.comp
      ((C.collapse.continuous.comp continuous_subtype_val).subtype_mk _)

theorem finiteSourceSphereHomeomorph_projection (X : TestSpace) (t : C(C.Orbit, X.top))
    (w : (finiteSourceTest C X t).top) :
    sphereSourceProjection C X t (finiteSourceSphereHomeomorph C X t w) =
      finiteSourceProjection C X t w := by
  apply Subtype.ext
  exact testMap_chartSphereInclusion C X t w.val

/-- The finite source projection is proper by its literal identification
with the restriction of the compact sphere map. -/
theorem finiteSourceProjection_proper (X : TestSpace) (t : C(C.Orbit, X.top)) :
    IsProperMap (finiteSourceProjection C X t) := by
  have : CompactSpace (TestSpace.sphere (2 * j + 3)).top := by
    change CompactSpace ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * j + 3 + 1))) 1)
    infer_instance
  have hp : IsProperMap (sphereSourceProjection C X t) :=
    (C.testMap X t).continuous.isProperMap.restrictPreimage (puncturedOpen X (t C.infinity))
  have he : (finiteSourceProjection C X t : _ → _) =
      (sphereSourceProjection C X t) ∘ (finiteSourceSphereHomeomorph C X t) := by
    funext w
    exact (finiteSourceSphereHomeomorph_projection C X t w).symm
  rw [he]
  exact hp.comp (finiteSourceSphereHomeomorph C X t).isProperMap

def finiteSourceInclusion (X : TestSpace) (t : C(C.Orbit, X.top)) :
    C((finiteSourceTest C X t).top, (TestSpace.sphere (2 * j + 3)).top) :=
  ⟨fun w => chartSphereInclusion C.W w.val,
    (chartSphereInclusion C.W).continuous.comp continuous_subtype_val⟩

theorem finiteSourceInclusion_open (X : TestSpace) (t : C(C.Orbit, X.top)) :
    Topology.IsOpenEmbedding (finiteSourceInclusion C X t) :=
  (chartSphereInclusion_open C.W).comp
    (finiteSourceOpen C X t).isOpen.isOpenEmbedding_subtypeVal

/-- The finite chart region and the punctured target give the actual
cartesian square needed by the local theory's proper/open base change. -/
theorem finiteSource_isPullback (X : TestSpace) (t : C(C.Orbit, X.top)) :
    IsPullback (TopCat.ofHom (finiteSourceInclusion C X t))
      (TopCat.ofHom (finiteSourceProjection C X t)) (TopCat.ofHom (C.testMap X t))
      (TopCat.ofHom (punctureInclusion X (t C.infinity))) := by
  apply Submission.Obl.hs304_test_map_compactifications.isPullback_of_isEmbedding
    (finiteSourceInclusion C X t) (finiteSourceProjection C X t) (C.testMap X t)
    (punctureInclusion X (t C.infinity))
  · apply ContinuousMap.ext
    intro w
    exact testMap_chartSphereInclusion C X t w.val
  · exact (finiteSourceInclusion_open C X t).isEmbedding
  · exact Subtype.val_injective
  · rintro s ⟨v, hv⟩
    have hs : C.testMap X t s ≠ t C.infinity := by
      rw [← hv]
      exact v.property
    have hc : C.collapse s ≠ OnePoint.infty := by
      intro hc
      change t (C.orbitMap (C.collapse s)) ≠ t C.infinity at hs
      rw [hc] at hs
      exact hs rfl
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.mp hc
    have hsw : s = chartSphereInclusion C.W w := (collapse_fiber_chart C s w).mp hw.symm
    have hwV : w ∈ finiteSourceOpen C X t := by
      change finiteTestMap C X t w ≠ t C.infinity
      rw [← testMap_chartSphereInclusion C X t w, ← hsw]
      exact hs
    exact ⟨⟨w, hwV⟩, hsw.symm⟩

end
end Submission.Obl.hs304_orbit_generator_eq_punctured_deck
