-- Adapted from LOT o004, session x0111, 3874ddf,
-- Submission/Obl/hs304_local_exclusion/CharacterModelPostcomposition.lean. Only the owned module/namespace prefix was changed.
import Submission.Lib.HS304CharacterGeometry.Model
import Submission.Obl.hs304_compact_character_class_covariance.Canonical.DerivedComparisonPostcomposition

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

/-! Canonical orbit/collapse comparisons under postcomposition of test
maps, before passing to punctured neighborhoods or Witt quotients. -/

namespace Submission.Obl.hs304_compact_character_class_covariance.Canonical.CharacterModels

open CategoryTheory
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304DerivedSheaves
open Submission.Obl.hs304_compact_character_class_covariance.Canonical.Sheaves
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance (Z : TopCat.{0}) : HasDerivedCategory (RealSheaf Z) := derivedChoice Z

variable {j p : ℕ} [Fact p.Prime] (C : Chart j p)

/-- The literal orbit comparison respects postcomposition of its test
map, through the actual direct-image comparison on both endpoints. -/
theorem orbitComparison_postcompose (X Y : TestSpace)
    (t : C(C.Orbit, X.top)) (g : C(X.top, Y.top)) :
    (derivedPush (TopCat.ofHom g)).map (C.orbitComparison X t) ≫
        (derivedPushforwardCompIso ℝ (TopCat.ofHom (t.comp C.orbitMap))
          (TopCat.ofHom g)).inv.app (Chart.coefficient (TopCat.of (OnePoint C.W))) =
      (derivedPushforwardCompIso ℝ (TopCat.ofHom t) (TopCat.ofHom g)).inv.app
          ((DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of C.Orbit)) 0).obj
            C.orbitCoefficient) ≫ C.orbitComparison Y (g.comp t) := by
  exact pushforwardComparison_postcompose ℝ (TopCat.ofHom C.orbitMap)
    (TopCat.ofHom t) (TopCat.ofHom g)
    ((DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of C.Orbit)) 0).obj C.orbitCoefficient)
    (Chart.coefficient (TopCat.of (OnePoint C.W))) C.orbitUnit

/-- The canonical coefficient collapse map obeys the same actual
postcomposition law; no comparison is replaced by an arbitrary isomorphism. -/
theorem collapseComparison_postcompose (X Y : TestSpace)
    (t : C(C.Orbit, X.top)) (g : C(X.top, Y.top)) :
    (derivedPush (TopCat.ofHom g)).map (C.collapseComparison X t) ≫
        (derivedPushforwardCompIso ℝ (TopCat.ofHom (C.testMap X t))
          (TopCat.ofHom g)).inv.app (Chart.coefficient (TestSpace.sphere (2 * j + 3)).top) =
      (derivedPushforwardCompIso ℝ (TopCat.ofHom (t.comp C.orbitMap))
          (TopCat.ofHom g)).inv.app (Chart.coefficient (TopCat.of (OnePoint C.W))) ≫
        C.collapseComparison Y (g.comp t) := by
  exact pushforwardComparison_postcompose ℝ (TopCat.ofHom C.collapse)
    (TopCat.ofHom (t.comp C.orbitMap)) (TopCat.ofHom g)
    (Chart.coefficient (TopCat.of (OnePoint C.W)))
    (Chart.coefficient (TestSpace.sphere (2 * j + 3)).top)
    (Submission.Lib.HS304TestTopology.canonicalConstantDerivedPush ℝ
      Submission.Lib.HS304SheafCharacters.realComplexPlaneModule (TopCat.ofHom C.collapse))

/-- The entire canonical orbit-to-collapsed comparison commutes with
postcomposition, before restricting to the appropriate open neighborhoods. -/
theorem orbitCollapseComparison_postcompose (X Y : TestSpace)
    (t : C(C.Orbit, X.top)) (g : C(X.top, Y.top)) :
    (derivedPush (TopCat.ofHom g)).map
        (C.orbitComparison X t ≫ C.collapseComparison X t) ≫
        (derivedPushforwardCompIso ℝ (TopCat.ofHom (C.testMap X t))
          (TopCat.ofHom g)).inv.app (Chart.coefficient (TestSpace.sphere (2 * j + 3)).top) =
      (derivedPushforwardCompIso ℝ (TopCat.ofHom t) (TopCat.ofHom g)).inv.app
          ((DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of C.Orbit)) 0).obj
            C.orbitCoefficient) ≫
        (C.orbitComparison Y (g.comp t) ≫ C.collapseComparison Y (g.comp t)) := by
  let G := derivedPush (TopCat.ofHom g)
  let c := (derivedPushforwardCompIso ℝ (TopCat.ofHom (C.testMap X t))
    (TopCat.ofHom g)).app (Chart.coefficient (TestSpace.sphere (2 * j + 3)).top)
  let d := (derivedPushforwardCompIso ℝ (TopCat.ofHom (t.comp C.orbitMap))
    (TopCat.ofHom g)).app (Chart.coefficient (TopCat.of (OnePoint C.W)))
  let e := (derivedPushforwardCompIso ℝ (TopCat.ofHom t) (TopCat.ofHom g)).app
    ((DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of C.Orbit)) 0).obj C.orbitCoefficient)
  have ho : G.map (C.orbitComparison X t) ≫ d.inv =
      e.inv ≫ C.orbitComparison Y (g.comp t) := orbitComparison_postcompose C X Y t g
  have hc : G.map (C.collapseComparison X t) ≫ c.inv =
      d.inv ≫ C.collapseComparison Y (g.comp t) := collapseComparison_postcompose C X Y t g
  change G.map (C.orbitComparison X t ≫ C.collapseComparison X t) ≫ c.inv =
    e.inv ≫ (C.orbitComparison Y (g.comp t) ≫ C.collapseComparison Y (g.comp t))
  calc
    _ = (G.map (C.orbitComparison X t) ≫ G.map (C.collapseComparison X t)) ≫ c.inv :=
      congrArg (fun v => v ≫ c.inv) (G.map_comp _ _)
    _ = G.map (C.orbitComparison X t) ≫ (G.map (C.collapseComparison X t) ≫ c.inv) := by
      simp only [Category.assoc]
    _ = G.map (C.orbitComparison X t) ≫ (d.inv ≫ C.collapseComparison Y (g.comp t)) :=
      congrArg (fun v => G.map (C.orbitComparison X t) ≫ v) hc
    _ = (G.map (C.orbitComparison X t) ≫ d.inv) ≫ C.collapseComparison Y (g.comp t) := by
      simp only [Category.assoc]
    _ = (e.inv ≫ C.orbitComparison Y (g.comp t)) ≫ C.collapseComparison Y (g.comp t) :=
      congrArg (fun v => v ≫ C.collapseComparison Y (g.comp t)) ho
    _ = _ := by simp only [Category.assoc]

end
end Submission.Obl.hs304_compact_character_class_covariance.Canonical.CharacterModels
