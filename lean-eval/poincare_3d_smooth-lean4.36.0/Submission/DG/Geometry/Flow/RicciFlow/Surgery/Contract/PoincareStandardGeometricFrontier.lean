-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Curvature/Metric/ConstantSectional.lean, DifferentialGeometry/Geometry/Metric/Sphere/Quotient/SpaceFormCovering.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/PoincareStandardDiscarded.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/PoincareStandardControl.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/PoincareStandardGeometricFrontier.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Curvature.Metric.Conditions
import Submission.DG.Geometry.Curvature.Algebraic.TensorMetric
import Submission.DG.Geometry.Curvature.Riemann.SectionalCurvature
import Submission.DG.Geometry.Metric.Sphere.Quotient.SpaceForm
import Submission.DG.Geometry.Metric.Sphere.Quotient.SpaceFormGroup
import Submission.DG.Topology.ThreeManifold.ConnectedSum.OppositeInvarianceObstruction
import Submission.DG.Topology.ThreeManifold.SphericalSpaceFormOrientationClosure
import Submission.DG.Topology.ThreeManifold.PoincareStandardDiscardedModels
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.ControlledExtinction
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCorePresentation
import Submission.DG.Topology.ThreeManifold.PoincareStandardDiscarded
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Contract.Terminal
import Submission.DG.Topology.ThreeManifold.PoincareStandardComponentwise
import Submission.DG.Geometry.Curvature.Sphere.ConstCurvature
import Submission.DG.Geometry.Metric.Pullback.Basic
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornGeometry

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Curvature/Metric/ConstantSectional.lean ======
section


set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M]

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem sectionalCurvatureDenominator_eq_zero_of_not_linearIndependent
    (g : SmoothRiemannianMetric I M) (x : M)
    (v w : TangentSpace I x) (hdep : ¬ LinearIndependent ℝ ![v, w]) :
    g.inner x v v * g.inner x w w - (g.inner x v w) ^ 2 = 0 := by
  have hnonneg : 0 ≤ g.inner x v v * g.inner x w w - (g.inner x v w) ^ 2 := by
    simpa only [Riemannian.sectionalCurvatureDenominator_def]
      using Riemannian.sectionalCurvatureDenominator_nonneg g x v w
  have hnotpos : ¬ 0 < g.inner x v v * g.inner x w w - (g.inner x v w) ^ 2 := by
    intro hpos
    exact hdep (Riemannian.linearIndependent_pair_of_sectionalCurvatureDenominator_pos
      g x v w (by
        simpa only [Riemannian.sectionalCurvatureDenominator_def] using hpos))
  exact le_antisymm (le_of_not_gt hnotpos) hnonneg

theorem constantPositiveSectionalCurvatureMetric_iff [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) :
    constantPositiveSectionalCurvatureMetric g ↔
      ∃ c : ℝ, 0 < c ∧ ∀ x (v w : TangentSpace I x),
        LinearIndependent ℝ ![v, w] → Riemannian.sectionalCurvature g x v w = c := by
  constructor
  · rintro ⟨c, hc, hsec⟩
    refine ⟨c, hc, fun x v w hLI => ?_⟩
    have hden : 0 < g.inner x v v * g.inner x w w - (g.inner x v w) ^ 2 := by
      simpa only [Riemannian.sectionalCurvatureDenominator_def]
        using Riemannian.sectionalCurvatureDenominator_pos_of_linearIndependent g x v w hLI
    rw [Riemannian.sectionalCurvature_eq_metricRm04StandardAt_div, hsec x v w]
    field_simp [ne_of_gt hden]
  · rintro ⟨c, hc, hsec⟩
    refine ⟨c, hc, fun x v w => ?_⟩
    by_cases hLI : LinearIndependent ℝ ![v, w]
    · have hden : 0 < g.inner x v v * g.inner x w w - (g.inner x v w) ^ 2 := by
        simpa only [Riemannian.sectionalCurvatureDenominator_def]
          using Riemannian.sectionalCurvatureDenominator_pos_of_linearIndependent g x v w hLI
      have hcurv := hsec x v w hLI
      rw [Riemannian.sectionalCurvature_eq_metricRm04StandardAt_div] at hcurv
      field_simp [ne_of_gt hden] at hcurv
      linarith
    · rw [Geometry.metricRm04StandardAt_eq_zero_of_not_linearIndependent g x v w hLI]
      have hden := sectionalCurvatureDenominator_eq_zero_of_not_linearIndependent g x v w hLI
      have hden' : g.inner x v v * g.inner x w w -
          g.inner x v w * g.inner x v w = 0 := by
        simpa only [pow_two] using hden
      rw [hden', mul_zero]

end DifferentialGeometry.Geometry.Curvature
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/Metric/ConstantSectional.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/Sphere/Quotient/SpaceFormCovering.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Metric
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

noncomputable def roundSphereQuotientOfSphericalSpaceFormGroup
    (G : DifferentialGeometry.Topology.SphericalSpaceFormGroup) :
    RoundSphereQuotient (EuclideanSpace ℝ (Fin 4)) 3 := by
  exact {
    Q := G.Orbit
    Γ := G.group
    ρ := G.group.subtype
    action_free := by
      intro γ q hq
      exact G.free γ q hq
    proj := G.projection
    proj_smooth := G.projection_isLocalDiffeomorph.contMDiff
    proj_smul := by
      intro γ q
      exact G.projection_invariant γ q
    proj_eq_imp := by
      intro q1 q2 h
      exact (G.projection_eq_iff q1 q2).mp h
    sectionAt := fun x =>
      LocalSmoothSection.ofLocal (proj := G.projection) G.projection_surjective
        G.projection_isLocalDiffeomorph x }


open DifferentialGeometry.Topology
open Curvature

universe u

theorem exists_orientedDiffeomorph_sphericalSpaceForm_of_roundSphereQuotient
    (M : ConnectedClosedOrientedManifold.{u} 3)
    (D : RoundSphereQuotient.{0, u} (EuclideanSpace ℝ (Fin 4)) 3)
    (he : Nonempty (M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ D.Q)) :
    ∃ G : SphericalSpaceFormGroup,
      Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
        M.toClosedOrientedManifold G.manifold.toClosedOrientedManifold) := by
  obtain ⟨e⟩ := he
  let G := sphericalSpaceFormGroupOfRoundSphereQuotient D
  let F : Diffeomorph (𝓡 3) (𝓡 3) M.Carrier G.Orbit ∞ :=
    e.trans (sphericalSpaceFormOrbitDiffeomorph D).symm
  rcases Diffeomorph.preservesOrientation_or_preservesOrientation_opposite F
      M.orientation G.manifold.orientation with hF | hF
  · exact ⟨G, ⟨⟨F, hF⟩⟩⟩
  · obtain ⟨G', ⟨f⟩⟩ := sphericalSpaceFormOrientationClosure_holds G
    let Fop : ClosedOrientedManifold.OrientedDiffeomorph
        M.toClosedOrientedManifold G.manifold.opposite.toClosedOrientedManifold := ⟨F, hF⟩
    exact ⟨G', ⟨Fop.trans f⟩⟩

theorem exists_orientedDiffeomorph_sphericalSpaceForm_of_constantPositiveSectionalCurvature
    (M : ConnectedClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (hg : constantPositiveSectionalCurvatureMetric g) :
    ∃ G : SphericalSpaceFormGroup,
      Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
        M.toClosedOrientedManifold G.manifold.toClosedOrientedManifold) := by
  have hclosed : ThreeManifold.isClosedThreeManifold (I := 𝓡 3) (M := M.Carrier) :=
    ⟨inferInstance, inferInstance, inferInstance, by rw [finrank_euclideanSpace_fin]⟩
  obtain ⟨S⟩ := constant_positive_sectional_curvature_implies_spherical_space_form
    (I := 𝓡 3) (M := M.Carrier) hclosed ⟨g, hg⟩
  exact exists_orientedDiffeomorph_sphericalSpaceForm_of_roundSphereQuotient M S.quotient
    ⟨S.equiv⟩

noncomputable def sphericalSpaceFormQuotientModelOfSphericalSpaceFormGroup
    (G : SphericalSpaceFormGroup) :
    SphericalSpaceFormQuotientModel (𝓡 3) G.manifold.Carrier where
  quotient := roundSphereQuotientOfSphericalSpaceFormGroup G
  equiv := Diffeomorph.refl (𝓡 3) G.manifold.Carrier ∞

theorem admitsConstantPositiveSectionalCurvature_antipodal :
    admitsConstantPositiveSectionalCurvature
      (I := 𝓡 3) (M := SphericalSpaceFormGroup.antipodal.manifold.Carrier) :=
  spherical_space_form_admits_constant_positive_sectional_curvature
    ⟨sphericalSpaceFormQuotientModelOfSphericalSpaceFormGroup SphericalSpaceFormGroup.antipodal⟩

theorem exists_admitsConstantPositiveSectionalCurvature_not_simplyConnected :
    ∃ M : ConnectedClosedOrientedManifold.{0} 3,
      admitsConstantPositiveSectionalCurvature (I := 𝓡 3) (M := M.Carrier) ∧
        ∀ p : M.Carrier, ¬ Subsingleton (FundamentalGroup M.Carrier p) :=
  ⟨SphericalSpaceFormGroup.antipodal.manifold,
    admitsConstantPositiveSectionalCurvature_antipodal,
    SphericalSpaceFormGroup.not_subsingleton_fundamentalGroup_antipodal⟩

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Sphere/Quotient/SpaceFormCovering.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/PoincareStandardDiscarded.lean ======
section


set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

universe u

namespace FiniteCutCapTrace

theorem poincareControlled_of_componentwiseConnectedSumStandardFactor (T : FiniteCutCapTrace.{u})
    (h : ∀ i : Fin T.eventCount,
      (T.transition i).discarded.componentwiseConnectedSumStandardFactor) :
    T.poincareControlled :=
  fun i => (T.transition i).poincareControlled_of_componentwiseConnectedSumStandardFactor (h i)

theorem poincareControlled_of_componentwiseStandardFactor (T : FiniteCutCapTrace.{u})
    (h : ∀ i : Fin T.eventCount, (T.transition i).discarded.componentwiseStandardFactor) :
    T.poincareControlled :=
  poincareControlled_of_componentwiseConnectedSumStandardFactor T
    (fun i => componentwiseConnectedSumStandardFactor_of_componentwiseStandardFactor
      (T.transition i).discarded (h i))

end FiniteCutCapTrace

end DifferentialGeometry.Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

namespace MetricCutCapEvent

variable {P Q : OrientedThreeStage.{u}} {a s : ℝ}

theorem poincareStandardDiscarded_of_componentwiseConnectedSumStandardFactor
    (E : MetricCutCapEvent P Q a s)
    (h : E.discarded.toClosedOrientedManifold.componentwiseConnectedSumStandardFactor) :
    E.poincareStandardDiscarded :=
  fun q => Topology.componentwise_isPoincareStandard_of_componentwiseConnectedSumStandardFactor
    E.discarded.toClosedOrientedManifold h q

theorem poincareStandardDiscarded_of_componentwiseStandardFactor
    (E : MetricCutCapEvent P Q a s)
    (h : E.discarded.toClosedOrientedManifold.componentwiseStandardFactor) :
    E.poincareStandardDiscarded :=
  poincareStandardDiscarded_of_componentwiseConnectedSumStandardFactor E
    (Topology.componentwiseConnectedSumStandardFactor_of_componentwiseStandardFactor
      E.discarded.toClosedOrientedManifold h)

theorem poincareStandardDiscarded_of_isEmpty_discarded (E : MetricCutCapEvent P Q a s)
    [IsEmpty E.discarded.Carrier] : E.poincareStandardDiscarded := by
  have hC : IsEmpty (ConnectedComponents E.discarded.Carrier) :=
    ConnectedComponents.isEmpty_iff_isEmpty.mpr inferInstance
  exact fun q => (hC.false q).elim

theorem poincareStandardDiscarded_iff_transition_poincareControlled
    (E : MetricCutCapEvent P Q a s) (hc : SmoothCutCapCompletion E.transition) :
    E.poincareStandardDiscarded ↔
      (Topology.SphericalCutCapTransition.ofSmoothCutCapTransition
        E.transition hc).poincareControlled :=
  Iff.rfl

end MetricCutCapEvent

namespace RetainedCoreObservationTower

variable {P : OrientedThreeStage.{u}} {g : P.Metric}

theorem hasPoincareStandardDiscarded_of_componentwiseConnectedSumStandardFactor
    (T : RetainedCoreObservationTower P g)
    (h : ∀ (n : ℕ) (j : Fin (T.history n).eventCount),
      ((T.history n).coreEvent j).toMetricCutCapEvent.discarded.toClosedOrientedManifold
        |>.componentwiseConnectedSumStandardFactor) :
    T.hasPoincareStandardDiscarded :=
  fun n j => MetricCutCapEvent.poincareStandardDiscarded_of_componentwiseConnectedSumStandardFactor
    ((T.history n).coreEvent j).toMetricCutCapEvent (h n j)

theorem hasPoincareStandardDiscarded_of_componentwiseStandardFactor
    (T : RetainedCoreObservationTower P g)
    (h : ∀ (n : ℕ) (j : Fin (T.history n).eventCount),
      ((T.history n).coreEvent j).toMetricCutCapEvent.discarded.toClosedOrientedManifold
        |>.componentwiseStandardFactor) :
    T.hasPoincareStandardDiscarded :=
  hasPoincareStandardDiscarded_of_componentwiseConnectedSumStandardFactor T
    (fun n j => Topology.componentwiseConnectedSumStandardFactor_of_componentwiseStandardFactor
      ((T.history n).coreEvent j).toMetricCutCapEvent.discarded.toClosedOrientedManifold (h n j))

end RetainedCoreObservationTower

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery

universe u

open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

namespace FiniteSurgeryHistory

theorem poincareControlled_of_componentwiseConnectedSumStandardFactor
    (H : FiniteSurgeryHistory.{u})
    (h : ∀ i : Fin H.eventCount,
      (H.event i).transition.discarded.componentwiseConnectedSumStandardFactor) :
    H.poincareControlled :=
  fun i C => DifferentialGeometry.Topology.componentwise_isPoincareStandard_of_componentwiseConnectedSumStandardFactor
    (H.event i).transition.discarded (h i) C

theorem poincareControlled_of_componentwiseStandardFactor (H : FiniteSurgeryHistory.{u})
    (h : ∀ i : Fin H.eventCount,
      (H.event i).transition.discarded.componentwiseStandardFactor) :
    H.poincareControlled :=
  poincareControlled_of_componentwiseConnectedSumStandardFactor H
    (fun i => DifferentialGeometry.Topology.componentwiseConnectedSumStandardFactor_of_componentwiseStandardFactor
      (H.event i).transition.discarded (h i))

end FiniteSurgeryHistory

end DifferentialGeometry.PDE.RicciFlow.Surgery
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/PoincareStandardDiscarded.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/PoincareStandardControl.lean ======
section


set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff
open DifferentialGeometry.Geometry.Curvature (admitsConstantPositiveSectionalCurvature)
open DifferentialGeometry.Topology (ClosedOrientedManifold ConnectedClosedOrientedManifold
  finiteConnectedSum isSphereTwoTimesCircleFactor isStandardFactor
  isStandardFactor_of_isSphereTwoTimesCircleFactor)

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.Geometry in
theorem isStandardFactor_of_admitsConstantPositiveSectionalCurvature
    {M : ConnectedClosedOrientedManifold.{u} 3}
    (hM : admitsConstantPositiveSectionalCurvature (I := ThreeModel) (M := M.Carrier)) :
    isStandardFactor M :=
  hM.elim fun g hg => Or.inl
    (exists_orientedDiffeomorph_sphericalSpaceForm_of_constantPositiveSectionalCurvature
      M g hg)

def componentwisePositiveCurvatureOrSphereProduct (D : ClosedOrientedManifold.{u} 3) : Prop :=
  ∀ C : ConnectedComponents D.Carrier, ∃ L : List (ConnectedClosedOrientedManifold.{u} 3),
    (∀ F ∈ L, admitsConstantPositiveSectionalCurvature (I := ThreeModel) (M := F.Carrier) ∨
      isSphereTwoTimesCircleFactor F) ∧
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph (D.component C).toClosedOrientedManifold
      (finiteConnectedSum L).toClosedOrientedManifold)

theorem componentwiseConnectedSumStandardFactor_of_componentwisePositiveCurvatureOrSphereProduct
    {D : ClosedOrientedManifold.{u} 3}
    (h : componentwisePositiveCurvatureOrSphereProduct D) :
    D.componentwiseConnectedSumStandardFactor := by
  intro C
  obtain ⟨L, hL, hdiff⟩ := h C
  exact ⟨L, fun F hF => (hL F hF).elim
    (fun hp => isStandardFactor_of_admitsConstantPositiveSectionalCurvature (M := F) hp)
    (fun hs => isStandardFactor_of_isSphereTwoTimesCircleFactor hs), hdiff⟩

theorem MetricCutCapEvent.poincareStandardDiscarded_of_componentwisePositiveCurvatureOrSphereProduct
    {P Q : OrientedThreeStage.{u}} {a s : ℝ} (E : MetricCutCapEvent P Q a s)
    (h : componentwisePositiveCurvatureOrSphereProduct E.discarded.toClosedOrientedManifold) :
    E.poincareStandardDiscarded :=
  MetricCutCapEvent.poincareStandardDiscarded_of_componentwiseConnectedSumStandardFactor E
    (componentwiseConnectedSumStandardFactor_of_componentwisePositiveCurvatureOrSphereProduct h)

namespace RetainedCoreObservationTower

theorem hasPoincareStandardDiscarded_of_componentwisePositiveCurvatureOrSphereProduct
    {P : OrientedThreeStage.{u}} {g : P.Metric} (T : RetainedCoreObservationTower P g)
    (h : ∀ (n : ℕ) (j : Fin (T.history n).eventCount),
      componentwisePositiveCurvatureOrSphereProduct
        ((T.history n).coreEvent j).toMetricCutCapEvent.discarded.toClosedOrientedManifold) :
    T.hasPoincareStandardDiscarded :=
  hasPoincareStandardDiscarded_of_componentwiseConnectedSumStandardFactor T
    fun n j =>
      componentwiseConnectedSumStandardFactor_of_componentwisePositiveCurvatureOrSphereProduct
        (h n j)

end RetainedCoreObservationTower

theorem
  exists_retainedCoreObservationTower_boundaryFrameReversing_hasPoincareStandardDiscarded_extinct
    (P : OrientedThreeStage.{u}) [IsEmpty P.Carrier] (g : P.Metric) :
    ∃ T : RetainedCoreObservationTower P g, T.hasBoundaryFrameReversing ∧
      T.hasPoincareStandardDiscarded ∧ towerExtinct T.toObservationTower := by
  refine ⟨RetainedCoreObservationTower.empty P g, ?_, ?_,
    RetainedCoreObservationTower.towerExtinct_empty P g⟩
  · intro n j
    exact Fin.elim0 (Fin.cast (RetainedCoreObservationTower.empty_eventCount P g n) j)
  · intro n j
    exact Fin.elim0 (Fin.cast (RetainedCoreObservationTower.empty_eventCount P g n) j)

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery

universe u

open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

theorem hasCoreCompatibleObservationTower_of_retainedCoreTower_positiveCurvature
    (M : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (T : RetainedCoreObservationTower (OrientedThreeStage.ofClosedOrientedManifold
      M.toClosedOrientedManifold) g)
    (hbfr : T.hasBoundaryFrameReversing)
    (h : ∀ (n : ℕ) (j : Fin (T.history n).eventCount),
      componentwisePositiveCurvatureOrSphereProduct
        ((T.history n).coreEvent j).toMetricCutCapEvent.discarded.toClosedOrientedManifold)
    (hextinct : towerExtinct T.toObservationTower) :
    hasCoreCompatibleObservationTower M g :=
  hasCoreCompatibleObservationTower_of_retainedCoreTower_cutCap M g T hbfr
    (T.hasPoincareStandardDiscarded_of_componentwisePositiveCurvatureOrSphereProduct h) hextinct

theorem exists_poincare_controlled_extinction_of_retainedCoreTower_positiveCurvature
    (M : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (T : RetainedCoreObservationTower (OrientedThreeStage.ofClosedOrientedManifold
      M.toClosedOrientedManifold) g)
    (hbfr : T.hasBoundaryFrameReversing)
    (h : ∀ (n : ℕ) (j : Fin (T.history n).eventCount),
      componentwisePositiveCurvatureOrSphereProduct
        ((T.history n).coreEvent j).toMetricCutCapEvent.discarded.toClosedOrientedManifold)
    (hextinct : towerExtinct T.toObservationTower) :
    Nonempty (PoincareControlledExtinction M.toClosedOrientedManifold g) :=
  exists_poincare_controlled_extinction_of_retainedCoreTower_cutCap M g T hbfr
    (T.hasPoincareStandardDiscarded_of_componentwisePositiveCurvatureOrSphereProduct h) hextinct

end DifferentialGeometry.PDE.RicciFlow.Surgery
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/PoincareStandardControl.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/PoincareStandardGeometricFrontier.lean ======
section


set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn (RoundComponent)

universe u v

private instance roundSphereFourFact :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨by norm_num [finrank_euclideanSpace_fin]⟩

theorem constantPositiveSectionalCurvatureMetric_roundMetric_sphereThree :
    constantPositiveSectionalCurvatureMetric
      (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (roundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3)) := by
  apply (constantPositiveSectionalCurvatureMetric_iff _).2
  refine ⟨1, one_pos, fun x v w hLI => ?_⟩
  have hden : 0 < (roundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3)).inner x v v *
      (roundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3)).inner x w w -
      ((roundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3)).inner x v w) ^ 2 := by
    simpa only [DifferentialGeometry.Geometry.Riemannian.sectionalCurvatureDenominator_def]
      using Riemannian.sectionalCurvatureDenominator_pos_of_linearIndependent
        (I := ThreeModel) (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (roundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3)) x v w hLI
  rw [DifferentialGeometry.Geometry.Riemannian.sectionalCurvature_eq_metricRm04StandardAt_div,
    DifferentialGeometry.Geometry.roundMetric_sec_value]
  field_simp [ne_of_gt hden]

theorem constantPositiveSectionalCurvatureMetric_pullback
    {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [T2Space M]
    {N : Type v} [TopologicalSpace N] [ChartedSpace ThreeSpace N] [IsManifold ThreeModel ∞ N]
    [T2Space N]
    (g : SmoothRiemannianMetric ThreeModel N)
    (hg : constantPositiveSectionalCurvatureMetric g)
    (Φ : Diffeomorph ThreeModel ThreeModel M N ∞) :
    constantPositiveSectionalCurvatureMetric (Diffeomorph.pullbackMetric g Φ) := by
  obtain ⟨κ, hκ, hsec⟩ := (constantPositiveSectionalCurvatureMetric_iff g).1 hg
  apply (constantPositiveSectionalCurvatureMetric_iff _).2
  refine ⟨κ, hκ, fun x v w hLI => ?_⟩
  rw [DifferentialGeometry.Geometry.Riemannian.sectionalCurvature_pullback
    (I := ThreeModel) (g := g) (Φ := Φ) (x := x) (v := v) (w := w)]
  refine hsec (Φ x) _ _ ?_
  let e := Φ.mfderivToContinuousLinearEquiv (by decide : (∞ : WithTop ℕ∞) ≠ 0) x
  have hcle : (e : TangentSpace ThreeModel x →L[ℝ] TangentSpace ThreeModel (Φ x)) =
      mfderiv ThreeModel ThreeModel (Φ : M → N) x :=
    Diffeomorph.mfderivToContinuousLinearEquiv_coe (Φ := Φ) _
  have hA : LinearIndependent ℝ ![e v, e w] := by
    have h := hLI.map' e.toLinearMap (by
      rw [LinearMap.ker_eq_bot]
      exact e.injective)
    have hfun : (fun i : Fin 2 =>
        (e : TangentSpace ThreeModel x → TangentSpace ThreeModel (Φ x)) (![v, w] i)) =
        ![e v, e w] := by
      funext i
      fin_cases i <;> rfl
    have h' : LinearIndependent ℝ (fun i : Fin 2 =>
        (e : TangentSpace ThreeModel x → TangentSpace ThreeModel (Φ x)) (![v, w] i)) := h
    rwa [hfun] at h'
  have hv : e v = mfderiv ThreeModel ThreeModel (Φ : M → N) x v :=
    congrArg (fun f : TangentSpace ThreeModel x →L[ℝ] TangentSpace ThreeModel (Φ x) => f v) hcle
  have hw : e w = mfderiv ThreeModel ThreeModel (Φ : M → N) x w :=
    congrArg (fun f : TangentSpace ThreeModel x →L[ℝ] TangentSpace ThreeModel (Φ x) => f w) hcle
  rwa [show ![e v, e w] = ![(mfderiv ThreeModel ThreeModel (Φ : M → N) x) v,
      (mfderiv ThreeModel ThreeModel (Φ : M → N) x) w] by rw [hv, hw]] at hA

theorem admitsConstantPositiveSectionalCurvature_of_diffeomorph_sphereThree
    (M : ConnectedClosedOrientedManifold.{u} 3)
    (e : Diffeomorph ThreeModel ThreeModel M.Carrier
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞) :
    admitsConstantPositiveSectionalCurvature (I := ThreeModel) (M := M.Carrier) :=
  ⟨Diffeomorph.pullbackMetric
      (roundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3)) e,
    constantPositiveSectionalCurvatureMetric_pullback
      (roundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3))
      constantPositiveSectionalCurvatureMetric_roundMetric_sphereThree e⟩

private noncomputable def diffeomorphOfPartialDiffeomorphUniv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    (Φ : PartialDiffeomorph I I M N ∞)
    (hs : Φ.source = Set.univ) (ht : Φ.target = Set.univ) :
    Diffeomorph I I M N ∞ where
  toEquiv :=
    { toFun := Φ
      invFun := Φ.symm
      left_inv := fun x => Φ.left_inv' (by rw [hs]; exact Set.mem_univ x)
      right_inv := fun y => Φ.right_inv' (by rw [ht]; exact Set.mem_univ y) }
  contMDiff_toFun := by
    have h : ContMDiff I I ∞ (⇑Φ) := by
      rw [← contMDiffOn_univ, ← hs]
      exact Φ.contMDiffOn_toFun
    simpa using h
  contMDiff_invFun := by
    have h : ContMDiff I I ∞ (⇑Φ.symm) := by
      rw [← contMDiffOn_univ, ← ht]
      exact Φ.contMDiffOn_invFun
    simpa using h

theorem admitsConstantPositiveSectionalCurvature_of_roundComponent
    (M : ConnectedClosedOrientedManifold.{u} 3)
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {S : SolutionOn (I := ThreeModel) (M := M.Carrier) D}
    {eps : ℝ} {x : M.Carrier} {t : ℝ}
    (R : RoundComponent
      S eps x t Set.univ) :
    admitsConstantPositiveSectionalCurvature (I := ThreeModel) (M := M.Carrier) := by
  let _ : TopologicalSpace R.Z := R.topology
  let _ : ChartedSpace ThreeSpace R.Z := R.charted
  let _ : IsManifold ThreeModel ∞ R.Z := R.smooth
  let _ : T2Space R.Z := R.t2
  let _ : CompactSpace R.Z := R.compact
  let _ : ConnectedSpace R.Z := R.connected
  have hZ : constantPositiveSectionalCurvatureMetric R.metric := by
    apply (constantPositiveSectionalCurvatureMetric_iff _).2
    refine ⟨1 / 6, by norm_num, fun z v w hLI => ?_⟩
    have hvec : (fun i : Fin 4 => ![v, w, w, v] i) = vec4 v w w v := by
      funext i
      fin_cases i <;> rfl
    rw [DifferentialGeometry.Geometry.Riemannian.sectionalCurvature_eq_metricRm04StandardAt_div,
      DifferentialGeometry.Geometry.Curvature.metricRm04StandardAt_apply, ← hvec,
      R.constant_curvature z v w]
    have hden : 0 < R.metric.inner z v v * R.metric.inner z w w - (R.metric.inner z v w) ^ 2 := by
      simpa only [DifferentialGeometry.Geometry.Riemannian.sectionalCurvatureDenominator_def]
        using Riemannian.sectionalCurvatureDenominator_pos_of_linearIndependent
          (I := ThreeModel) (M := R.Z) R.metric z v w hLI
    field_simp [ne_of_gt hden]
  exact ⟨Diffeomorph.pullbackMetric R.metric
      (diffeomorphOfPartialDiffeomorphUniv R.map R.source_eq R.target_eq).symm,
    constantPositiveSectionalCurvatureMetric_pullback R.metric hZ
      (diffeomorphOfPartialDiffeomorphUniv R.map R.source_eq R.target_eq).symm⟩

theorem admitsConstantPositiveSectionalCurvature_of_positiveComponent_sphere
    (M : ConnectedClosedOrientedManifold.{u} 3)
    {F : PartialDiffeomorph (𝓡 3) ThreeModel
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) M.Carrier ∞}
    (source_eq : F.source = Set.univ) (target_eq : F.target = Set.univ) :
    admitsConstantPositiveSectionalCurvature (I := ThreeModel) (M := M.Carrier) :=
  admitsConstantPositiveSectionalCurvature_of_diffeomorph_sphereThree M
    (diffeomorphOfPartialDiffeomorphUniv F source_eq target_eq).symm

theorem componentwisePositiveCurvatureOrSphereProduct_of_componentwiseRoundOrSphereProduct
    (D : ClosedOrientedManifold.{u} 3)
    (h : ∀ C : ConnectedComponents D.Carrier,
      (∃ (D' : DifferentialGeometry.Geometry.Curvature.RealTimeInterval)
          (S : SolutionOn (I := ThreeModel) (M := (D.component C).Carrier) D')
          (eps : ℝ) (x : (D.component C).Carrier) (t : ℝ),
        Nonempty (RoundComponent S eps x t Set.univ)) ∨
      isSphereTwoTimesCircleFactor (D.component C)) :
    componentwisePositiveCurvatureOrSphereProduct D := by
  intro C
  refine ⟨[D.component C], ?_, ⟨ClosedOrientedManifold.OrientedDiffeomorph.refl _⟩⟩
  intro F hF
  rw [List.mem_singleton] at hF
  subst hF
  rcases h C with ⟨D', S, eps, x, t, ⟨R⟩⟩ | hs
  · exact Or.inl (admitsConstantPositiveSectionalCurvature_of_roundComponent (D.component C) R)
  · exact Or.inr hs

theorem
    componentwiseStandardFactorOrProjectiveThreeSpaceSum_of_positive_space_form_or_product_or_sum
    (D : ClosedOrientedManifold.{u} 3)
    (h : ∀ C : ConnectedComponents D.Carrier,
      admitsConstantPositiveSectionalCurvature (I := ThreeModel) (M := (D.component C).Carrier) ∨
        isSphereTwoTimesCircleFactor (D.component C) ∨
        isProjectiveThreeSpaceConnectedSum (D.component C)) :
    D.componentwiseStandardFactorOrProjectiveThreeSpaceSum := by
  intro C
  rcases h C with hp | hs | hproj
  · exact Or.inl (isStandardFactor_of_admitsConstantPositiveSectionalCurvature
    (M := D.component C) hp)
  · exact Or.inl (isStandardFactor_of_isSphereTwoTimesCircleFactor hs)
  · exact Or.inr hproj

theorem MetricCutCapEvent.poincareStandardDiscarded_of_componentwiseRoundOrSphereProduct
    {P Q : OrientedThreeStage.{u}} {a s : ℝ} (E : MetricCutCapEvent P Q a s)
    (h : ∀ C : ConnectedComponents E.discarded.Carrier,
      (∃ (D' : DifferentialGeometry.Geometry.Curvature.RealTimeInterval)
          (S : SolutionOn (I := ThreeModel)
            (M := (E.discarded.toClosedOrientedManifold.component C).Carrier) D')
          (eps : ℝ) (x : (E.discarded.toClosedOrientedManifold.component C).Carrier) (t : ℝ),
        Nonempty (RoundComponent S eps x t Set.univ)) ∨
      isSphereTwoTimesCircleFactor (E.discarded.toClosedOrientedManifold.component C)) :
    E.poincareStandardDiscarded :=
  MetricCutCapEvent.poincareStandardDiscarded_of_componentwisePositiveCurvatureOrSphereProduct
    E
    (componentwisePositiveCurvatureOrSphereProduct_of_componentwiseRoundOrSphereProduct
      E.discarded.toClosedOrientedManifold h)

theorem admitsConstantPositiveSectionalCurvature_of_diffeomorph
    {M N : ConnectedClosedOrientedManifold.{u} 3}
    (e : Diffeomorph ThreeModel ThreeModel M.Carrier N.Carrier ∞)
    (h : admitsConstantPositiveSectionalCurvature (I := ThreeModel) (M := N.Carrier)) :
    admitsConstantPositiveSectionalCurvature (I := ThreeModel) (M := M.Carrier) :=
  h.elim fun g hg =>
    ⟨Diffeomorph.pullbackMetric g e,
      constantPositiveSectionalCurvatureMetric_pullback g hg e⟩

theorem admitsConstantPositiveSectionalCurvature_standardThreeSphereLift :
    admitsConstantPositiveSectionalCurvature (I := ThreeModel)
      (M := standardThreeSphereLift.{u}.Carrier) :=
  admitsConstantPositiveSectionalCurvature_of_diffeomorph_sphereThree standardThreeSphereLift.{u}
    ((standardThreeSphereLiftDiffeomorph.{u}).symm)

theorem isProjectiveThreeSpaceConnectedSum_of_orientedDiffeomorph
    {M N : ConnectedClosedOrientedManifold.{u} 3}
    (e : ClosedOrientedManifold.OrientedDiffeomorph M.toClosedOrientedManifold
      N.toClosedOrientedManifold)
    (h : isProjectiveThreeSpaceConnectedSum N) : isProjectiveThreeSpaceConnectedSum M :=
  h.elim fun ρ => ⟨e.trans ρ⟩

theorem componentwisePositiveCurvatureOrSphereProduct_standardThreeSphereLift :
    componentwisePositiveCurvatureOrSphereProduct
      standardThreeSphereLift.{u}.toClosedOrientedManifold :=
  fun C => ⟨[standardThreeSphereLift.{u}.toClosedOrientedManifold.component C], by
    intro F hF
    rw [List.mem_singleton] at hF
    subst hF
    exact Or.inl (admitsConstantPositiveSectionalCurvature_of_diffeomorph
      (M := standardThreeSphereLift.toClosedOrientedManifold.component C)
      (N := standardThreeSphereLift)
      ((standardThreeSphereLift.toClosedOrientedManifold.componentOrientedDiffeomorph C).1)
      admitsConstantPositiveSectionalCurvature_standardThreeSphereLift),
    ⟨ClosedOrientedManifold.OrientedDiffeomorph.refl _⟩⟩

theorem componentwisePositiveCurvatureOrSphereProduct_sphereTwoTimesCircleLift :
    componentwisePositiveCurvatureOrSphereProduct
      sphereTwoTimesCircleLift.toClosedOrientedManifold :=
  fun C => ⟨[sphereTwoTimesCircleLift.toClosedOrientedManifold.component C], by
    intro F hF
    rw [List.mem_singleton] at hF
    subst hF
    exact Or.inr (isSphereTwoTimesCircleFactor_of_orientedDiffeomorph
      ⟨sphereTwoTimesCircleLift.toClosedOrientedManifold.componentOrientedDiffeomorph C⟩
      isSphereTwoTimesCircleFactor_sphereTwoTimesCircleLift),
    ⟨ClosedOrientedManifold.OrientedDiffeomorph.refl _⟩⟩

theorem componentwiseStandardFactorOrProjectiveThreeSpaceSum_projectiveThreeSpaceSum :
    ClosedOrientedManifold.componentwiseStandardFactorOrProjectiveThreeSpaceSum
      (connectedSum projectiveThreeSpaceLift.{u}
        projectiveThreeSpaceLift.{u}).toClosedOrientedManifold :=
  fun C => Or.inr (isProjectiveThreeSpaceConnectedSum_of_orientedDiffeomorph
    (ClosedOrientedManifold.componentOrientedDiffeomorph
      (connectedSum projectiveThreeSpaceLift.{u}
        projectiveThreeSpaceLift.{u}).toClosedOrientedManifold C)
    isProjectiveThreeSpaceConnectedSum_self)

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/PoincareStandardGeometricFrontier.lean ======
