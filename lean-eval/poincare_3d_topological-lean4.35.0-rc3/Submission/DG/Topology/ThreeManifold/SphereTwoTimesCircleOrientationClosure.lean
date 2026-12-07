-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/ThreeManifold/PoincareStandardFactorOrientation.lean, DifferentialGeometry/Topology/ThreeManifold/SphereTwoTimesCircleOrientationClosure.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.ThreeManifold.PoincareStandardOrientationRefinement
import Submission.DG.Topology.ThreeManifold.ConnectedSum.FiniteLaws
import Submission.DG.Topology.ThreeManifold.StandardFactors
import Submission.DG.Topology.Manifold.ProductOrientationCongruence
import Submission.DG.Topology.Manifold.StereographicAntipodal

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/PoincareStandardFactorOrientation.lean ======
section


set_option autoImplicit false
noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

universe u

def sphericalSpaceFormOrientationClosure : Prop :=
  ∀ G : SphericalSpaceFormGroup, ∃ G' : SphericalSpaceFormGroup,
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      G.manifold.opposite.toClosedOrientedManifold G'.manifold.toClosedOrientedManifold)

def sphereTwoTimesCircleOrientationClosure : Prop :=
  ∃ ρ : Diffeomorph ((𝓡 2).prod (𝓡 1)) ((𝓡 2).prod (𝓡 1))
      SphereTwoTimesCircle SphereTwoTimesCircle ∞,
    ρ.preservesOrientation sphereTwoTimesCircleOrientation.opposite
      sphereTwoTimesCircleOrientation

def factorOrientationClosure : Prop :=
  ∀ X : ConnectedClosedOrientedManifold.{u} 3, isStandardFactor X → isStandardFactor X.opposite

theorem factorOrientationClosure_of_sphereTwoTimesCircle_and_sphericalSpaceForm
    (hcirc : sphereTwoTimesCircleOrientationClosure)
    (hform : sphericalSpaceFormOrientationClosure) :
    factorOrientationClosure.{u} := by
  intro X hX
  rcases hX with ⟨G, he⟩ | ⟨f, hf⟩
  · obtain ⟨e⟩ := he
    have heo : ClosedOrientedManifold.OrientedDiffeomorph X.opposite.toClosedOrientedManifold
        G.manifold.opposite.toClosedOrientedManifold :=
      ⟨e.1, Diffeomorph.preservesOrientation_opposite e.2⟩
    obtain ⟨G', he'⟩ := hform G
    obtain ⟨e'⟩ := he'
    exact Or.inl ⟨G', ⟨heo.trans e'⟩⟩
  · obtain ⟨ρ, hρ⟩ := hcirc
    refine Or.inr ⟨f.trans ρ, ?_⟩
    exact Diffeomorph.preservesOrientation_trans
      (Diffeomorph.preservesOrientation_opposite hf) hρ

theorem poincareStandardOrientationRefinement_of_connectedSumOpposite_and_factorOrientationClosure
    (hopp : connectedSumOpposite.{u}) (hstd : factorOrientationClosure.{u}) :
    poincareStandardOrientationRefinement.{u} := by
  intro F hF
  classical
  obtain ⟨P⟩ := hF
  have hlaws : connectedSumLaws.{u} :=
    connectedSumLaws_of_unit_commutative_associative sphereUnitLaws_holds
      connectedSumCommutative_holds connectedSumAssociative_holds
  have hlist : Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (finiteConnectedSum P.factors).toClosedOrientedManifold.opposite
      (finiteConnectedSum
        (P.factors.map ConnectedClosedOrientedManifold.opposite)).toClosedOrientedManifold) :=
    finiteConnectedSum_opposite_of_connectedSumLaws hlaws hopp
      standardThreeSphereLift_orientationReversing_diffeomorph P.factors
  rcases Diffeomorph.preservesOrientation_or_preservesOrientation_opposite P.diffeomorph
    F.orientation (finiteConnectedSum P.factors).orientation with hφ | hφ
  · exact ⟨⟨P.factors, P.standard, ⟨P.diffeomorph, hφ⟩⟩⟩
  · obtain ⟨e⟩ := hlist
    have g : ClosedOrientedManifold.OrientedDiffeomorph F.toClosedOrientedManifold
        (finiteConnectedSum P.factors).toClosedOrientedManifold.opposite :=
      ⟨P.diffeomorph, hφ⟩
    refine ⟨⟨P.factors.map ConnectedClosedOrientedManifold.opposite, ?_, g.trans e⟩⟩
    intro X hX
    obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
    exact hstd Y (P.standard Y hY)

theorem poincareStandardSumClosed_of_connectedSumOpposite_and_factorOrientationClosure
    (hopp : connectedSumOpposite.{u}) (hstd : factorOrientationClosure.{u}) :
    poincareStandardSumClosed.{u} :=
  poincareStandardSumClosed_of_orientationRefinement
    (poincareStandardOrientationRefinement_of_connectedSumOpposite_and_factorOrientationClosure
      hopp hstd)

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/PoincareStandardFactorOrientation.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/SphereTwoTimesCircleOrientationClosure.lean ======
section


set_option autoImplicit false
noncomputable section

open Manifold Metric
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

theorem sphereTwoTimesCircleOrientationClosure_holds : sphereTwoTimesCircleOrientationClosure := by
  let A := Manifold.sphereAntipodalDiffeomorph (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
  let B := Diffeomorph.refl (𝓡 1) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∞
  have hA : A.preservesOrientation (sphereOrientation 2 (by decide)).opposite
      (sphereOrientation 2 (by decide)) := by
    simpa only [ManifoldOrientation.opposite_opposite] using
      Diffeomorph.preservesOrientation_opposite
        sphereAntipodalDiffeomorph_preservesOrientation_opposite
  have hB : B.preservesOrientation (sphereOrientation 1 (by decide))
      (sphereOrientation 1 (by decide)) := Diffeomorph.preservesOrientation_refl _
  have hρ := Diffeomorph.prodCongr_preservesOrientation (I := 𝓡 2) (J := 𝓡 1)
    (I' := 𝓡 2) (J' := 𝓡 1) (m := 2) (n := 1)
    (oM := (sphereOrientation 2 (by decide)).opposite) (oN := sphereOrientation 1 (by decide))
    (oM' := sphereOrientation 2 (by decide)) (oN' := sphereOrientation 1 (by decide))
    (by decide) (by decide) A B hA hB
  rw [← productOrientation_opposite (I := 𝓡 2) (J := 𝓡 1) (by decide) (by decide)
    (sphereOrientation 2 (by decide)) (sphereOrientation 1 (by decide))] at hρ
  exact ⟨A.prodCongr B, hρ⟩

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/SphereTwoTimesCircleOrientationClosure.lean ======
