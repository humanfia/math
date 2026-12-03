-- Adapted from this LOT tree, o239 `hs304_native_orbit_generator_isometry`,
-- session x1000, commit 85dcfd95 (branch x1000 at 207751e7),
-- Submission/Obl/hs304_native_orbit_generator_isometry/CompactSourceTopology.lean.
-- Only the namespace was renamed into this obligation's namespace.
import Submission.Obl.hs304_orbit_generator_eq_punctured_deck.ChartTopology

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_orbit_generator_eq_punctured_deck

open CategoryTheory TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry

noncomputable section

variable {j p : ℕ} [Fact p.Prime] (C : Chart j p) (X : TestSpace) (t : C(C.Orbit, X.top))

local instance compactSourceChartAction : AddAction (PadicInt p) C.W := C.action
local instance compactSourceChartContinuous : ContinuousVAdd (PadicInt p) C.W := C.continuousAction
local instance compactSourceAction : AddAction (PadicInt p) (OnePoint C.W) := C.compactAction
local instance compactSourceContinuous : ContinuousVAdd (PadicInt p) (OnePoint C.W) :=
  C.continuousCompactAction

/-- The same finite source region included in the compactified chart. -/
def finiteSourceCompactInclusion : C((finiteSourceTest C X t).top, OnePoint C.W) :=
  ⟨fun w => OnePoint.some w.val, OnePoint.continuous_coe.comp continuous_subtype_val⟩

theorem finiteSourceCompactInclusion_open :
    Topology.IsOpenEmbedding (finiteSourceCompactInclusion C X t) :=
  OnePoint.isOpenEmbedding_coe.comp
    (finiteSourceOpen C X t).isOpen.isOpenEmbedding_subtypeVal

theorem collapse_finiteSourceInclusion :
    C.collapse.comp (finiteSourceInclusion C X t) = finiteSourceCompactInclusion C X t := by
  apply ContinuousMap.ext
  intro w
  exact collapse_chartSphereInclusion C w.val

theorem compactTestMap_finiteSourceInclusion :
    (t.comp C.orbitMap).comp (finiteSourceCompactInclusion C X t) =
      (punctureInclusion X (t C.infinity)).comp (finiteSourceProjection C X t) := by
  apply ContinuousMap.ext
  intro w
  exact (finiteTestMap_apply C X t w.val).symm

/-- The collapse restricts to the identity on this literal finite region;
both source inclusions are retained in the cartesian square. -/
theorem collapse_finiteSource_isPullback :
    IsPullback (TopCat.ofHom (finiteSourceInclusion C X t))
      (TopCat.ofHom (ContinuousMap.id (finiteSourceTest C X t).top))
      (TopCat.ofHom C.collapse) (TopCat.ofHom (finiteSourceCompactInclusion C X t)) := by
  apply Submission.Obl.hs304_test_map_compactifications.isPullback_of_isEmbedding
    (finiteSourceInclusion C X t) (ContinuousMap.id (finiteSourceTest C X t).top)
    C.collapse (finiteSourceCompactInclusion C X t)
  · exact collapse_finiteSourceInclusion C X t
  · exact (finiteSourceInclusion_open C X t).isEmbedding
  · exact (finiteSourceCompactInclusion_open C X t).injective
  · rintro s ⟨w, hw⟩
    exact ⟨w, ((collapse_fiber_chart C s w.val).mp hw.symm).symm⟩

/-- The actual compactified test map has the same finite-source pullback
as the sphere map, without passing through a differently modeled region. -/
theorem compactTestMap_finiteSource_isPullback :
    IsPullback (TopCat.ofHom (finiteSourceCompactInclusion C X t))
      (TopCat.ofHom (finiteSourceProjection C X t))
      (TopCat.ofHom (t.comp C.orbitMap))
      (TopCat.ofHom (punctureInclusion X (t C.infinity))) := by
  apply Submission.Obl.hs304_test_map_compactifications.isPullback_of_isEmbedding
    (finiteSourceCompactInclusion C X t) (finiteSourceProjection C X t)
    (t.comp C.orbitMap) (punctureInclusion X (t C.infinity))
  · exact compactTestMap_finiteSourceInclusion C X t
  · exact (finiteSourceCompactInclusion_open C X t).isEmbedding
  · exact Subtype.val_injective
  · rintro z ⟨v, hv⟩
    have hz : (t.comp C.orbitMap) z ≠ t C.infinity := by
      rw [← hv]
      exact v.property
    have hn : z ≠ OnePoint.infty := by
      intro h
      subst z
      exact hz rfl
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.mp hn
    refine ⟨⟨w, ?_⟩, hw⟩
    change finiteTestMap C X t w ≠ t C.infinity
    rw [finiteTestMap_apply]
    exact fun h => hz (by simpa only [← hw, ContinuousMap.comp_apply] using h)

/-- Restriction of the actual compactified translation to the finite
source is also the literal cartesian translation square. -/
theorem compactTranslation_finiteSource_isPullback (b : PadicInt p) :
    IsPullback (TopCat.ofHom (finiteSourceCompactInclusion C X t))
      (TopCat.ofHom (finiteSourceTranslation C X t b : C(_, _)))
      (TopCat.ofHom (Homeomorph.vadd (α := OnePoint C.W) b : C(_, _)))
      (TopCat.ofHom (finiteSourceCompactInclusion C X t)) := by
  apply Submission.Obl.hs304_test_map_compactifications.isPullback_of_isEmbedding
    (finiteSourceCompactInclusion C X t) (finiteSourceTranslation C X t b : C(_, _))
    (Homeomorph.vadd (α := OnePoint C.W) b : C(_, _)) (finiteSourceCompactInclusion C X t)
  · apply ContinuousMap.ext
    intro w
    exact C.action_some b w.val
  · exact (finiteSourceCompactInclusion_open C X t).isEmbedding
  · exact (finiteSourceCompactInclusion_open C X t).injective
  · rintro z ⟨v, hv⟩
    have hn : z ≠ OnePoint.infty := by
      intro h
      subst z
      exact OnePoint.coe_ne_infty v.val (hv.trans (C.fixesInfinity b))
    obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hn
    have he : v.val = b +ᵥ w := by
      change OnePoint.some v.val = C.compactAction.vadd b (OnePoint.some w) at hv
      rw [C.action_some] at hv
      exact OnePoint.coe_injective hv
    refine ⟨⟨w, ?_⟩, rfl⟩
    change finiteTestMap C X t w ≠ t C.infinity
    intro h
    apply v.property
    exact (congrArg (finiteTestMap C X t) he).trans
      ((finiteTestMap_vadd C X t b w).trans h)

end
end Submission.Obl.hs304_orbit_generator_eq_punctured_deck
