-- Adapted from this LOT tree, o239 `hs304_native_orbit_generator_isometry`,
-- session x1000 (uncommitted work filed by lot as x1000 stopped), commit 207751e7 (branch x1000 at 207751e7),
-- Submission/Obl/hs304_native_orbit_generator_isometry/ChartCanonicalTranslation.lean.
-- The namespace was renamed into this obligation's namespace. x1000's final
-- `simpa ... using h` did not check (kernel timeout on the equality transports);
-- x1212 replaced it by the explicit chain through EqToHomNormalForms.
import Submission.Obl.hs304_orbit_generator_eq_punctured_deck.ChartCanonicalModels
import Submission.Obl.hs304_orbit_generator_eq_punctured_deck.DerivedOpenConstantActions
import Submission.Obl.hs304_orbit_generator_eq_punctured_deck.NativeGeneratorComparison
import Submission.Obl.hs304_orbit_generator_eq_punctured_deck.EqToHomNormalForms

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Submission.Obl.hs304_orbit_generator_eq_punctured_deck

open CategoryTheory Topology
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304DerivedSheaves Submission.Lib.HS304TestTopology
open Submission.Lib.HS304PuncturedDeck
open Submission.Lib.HS304SheafCharacters
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance chartCanonicalTranslationDerived (Z : TopCat.{0}) :
    HasDerivedCategory (RealSheaf Z) := derivedChoice Z
local instance chartCanonicalTranslationRestrictionAdditive {U Z : TopCat.{0}}
    (i : U ⟶ Z) (hi : IsOpenEmbedding i) :
    (openModuleRestriction ℝ i hi).Additive where
  map_add := by intros; rfl

variable {j p : ℕ} [Fact p.Prime] (C : Chart j p) (X : TestSpace) (t : C(C.Orbit, X.top))

local instance chartCanonicalTranslationCompactAction : AddAction (PadicInt p) (OnePoint C.W) :=
  C.compactAction
local instance chartCanonicalTranslationCompactContinuous :
    ContinuousVAdd (PadicInt p) (OnePoint C.W) := C.continuousCompactAction

theorem canonicalCompactFiniteIso_translation :
    (canonicalPunctureRestriction C X t).map (testOrbitTranslation C X t) ≫
        (canonicalCompactFiniteIso C X t).hom =
      (canonicalCompactFiniteIso C X t).hom ≫ (ofChart C X t).regionEnd := by
  let D := ofChart C X t
  have sg : IsPullback (TopCat.ofHom (finiteSourceCompactInclusion C X t))
      (TopCat.ofHom (D.regionTranslation : C(D.region.top, D.region.top)))
      (TopCat.ofHom (orbitInverseTranslation (p := p) (X := OnePoint C.W)))
      (TopCat.ofHom (finiteSourceCompactInclusion C X t)) := by
    have hs := compactTranslation_finiteSource_isPullback C X t (-1)
    have he : TopCat.ofHom (Homeomorph.vadd (α := OnePoint C.W) (-1 : PadicInt p) :
        C(OnePoint C.W, OnePoint C.W)) =
        TopCat.ofHom (orbitInverseTranslation (p := p) (X := OnePoint C.W)) := by
      ext z
      rfl
    have ht : TopCat.ofHom (finiteSourceTranslation C X t (-1) :
        C((finiteSourceTest C X t).top, (finiteSourceTest C X t).top)) =
        TopCat.ofHom (D.regionTranslation : C(D.region.top, D.region.top)) := by
      ext z
      rfl
    rw [he, ht] at hs
    exact hs
  have h := canonicalConstantInvariantPushEnd_openBaseChange ℝ realComplexPlaneModule
    (X := TopCat.of (OnePoint C.W)) (Y := X.top)
    (U := D.region.top) (V := (puncture X (t C.infinity)).top)
    (TopCat.ofHom (t.comp C.orbitMap)) (TopCat.ofHom D.projection)
    (TopCat.ofHom (orbitInverseTranslation (p := p) (X := OnePoint C.W)))
    (TopCat.ofHom (D.regionTranslation : C(D.region.top, D.region.top)))
    (orbitInverseTranslation_testMap_over C X t) D.translation_over
    (TopCat.ofHom (finiteSourceCompactInclusion C X t))
    (TopCat.ofHom (punctureInclusion X (t C.infinity)))
    (finiteSourceCompactInclusion_open C X t) (punctureInclusion_open X (t C.infinity))
    (compactTestMap_finiteSource_isPullback C X t) sg
  -- Every equality transport is first taken between objects; then the
  -- remaining comparison is a definitional unfolding the kernel checks quickly.
  have h1 := derivedInvariantPushEnd_eqToHom ℝ (TopCat.ofHom (t.comp C.orbitMap))
    (TopCat.ofHom (orbitInverseTranslation (p := p) (X := OnePoint C.W)))
    (orbitInverseTranslation_testMap_over C X t)
    (canonicalConstantDerivedPush ℝ realComplexPlaneModule
      (TopCat.ofHom (orbitInverseTranslation (p := p) (X := OnePoint C.W))))
  have h2 := derivedInvariantPushEnd_eqToHom ℝ (TopCat.ofHom D.projection)
    (TopCat.ofHom (D.regionTranslation : C(D.region.top, D.region.top)))
    D.translation_over
    (canonicalConstantDerivedPush ℝ realComplexPlaneModule
      (TopCat.ofHom (D.regionTranslation : C(D.region.top, D.region.top))))
  have hT : testOrbitTranslation C X t = _ := derivedInvariantPushEnd_eqToHom ℝ
    (TopCat.ofHom (t.comp C.orbitMap))
    (TopCat.ofHom (orbitInverseTranslation (p := p) (X := OnePoint C.W)))
    (orbitInverseTranslation_testMap_over C X t)
    (canonicalConstantDerivedPush ℝ realComplexPlaneModule
      (TopCat.ofHom (orbitInverseTranslation (p := p) (X := OnePoint C.W))))
  have hR := regionEnd_eqToHom (ofChart C X t)
  have h' := ((congrArg (fun z => (openModuleRestriction ℝ
      (TopCat.ofHom (punctureInclusion X (t C.infinity)))
      (punctureInclusion_open X (t C.infinity))).rightDerivedFunctorPlus.map z ≫ _) h1).symm.trans
    (h.trans (congrArg (fun z => _ ≫ z) h2)))
  exact (congrArg (fun z => (canonicalPunctureRestriction C X t).map z ≫
      (canonicalCompactFiniteIso C X t).hom) hT).trans
    (h'.trans (congrArg (fun z => (canonicalCompactFiniteIso C X t).hom ≫ z) hR).symm)

end
end Submission.Obl.hs304_orbit_generator_eq_punctured_deck
