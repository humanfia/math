-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/RegularityHypotheses.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Connection/MetricCovariantDerivative.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Ricci.Derivation.ChristoffelCoordinates
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Ricci.Derivation.Bianchi
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Ricci.Derivation.Commutator
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Ricci.Derivation.CoordinateRegularity
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Ricci.Derivation.CoordinateIdentities
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Ricci.Equation.Lichnerowicz
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Ricci.Estimate.QuadraticForm
import Submission.DG.Geometry.Coordinates.Calculus.FixedBaseDerivative
import Submission.DG.Geometry.Connection.TensorNabla.Differentiability.Cotangent

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/RegularityHypotheses.lean ======
section

open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

local instance : IsManifold I ((∞ : WithTop ℕ∞) + 1) M := by
  simpa using (inferInstance : IsManifold I (∞ : WithTop ℕ∞) M)

section Components

variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
variable {u : Set M}

structure InverseMetricTimeRegularityDataInFrameOn
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx) where
  gInvDt : Real -> M -> Idx -> Idx -> Real
  inverseMetricDerivative :
    InverseMetricDerivativeComponentsOn (D := D) gInv gInvDt
  uniqueTimeDerivatives :
    forall t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D,
      UniqueDiffWithinAt Real D.carrier (t : Real)

omit [SigmaCompactSpace M] in
theorem inverse_metric_evolution_of_time_regularity_data
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hinv : InvMetricLocal (I := I) S gInv frame Set.univ)
    (hdata : InverseMetricTimeRegularityDataInFrameOn (M := M) (Idx := Idx)
      (D := D) gInv) :
    InverseMetricEvolutionEquationInFrame (I := I) S gInv frame Set.univ :=
  inverseMetricEvolutionEquationInFrame_of_inverse_components
    (I := I) (u := Set.univ) S hS gInv hdata.gInvDt frame
    (hdata.inverseMetricDerivative.toLocal Set.univ) hinv hdata.uniqueTimeDerivatives

structure ConnectionVariationDataInFrameOn
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (u : Set M)
    (nablaRic : Real -> M -> Idx -> Idx -> Idx -> Real) where
  metricCovDerivDt : Real -> M -> Idx -> Idx -> Idx -> Real
  metricCovDerivDerivative :
    MetricCovDerivDerivativeComponentsInFrameOnLocal
      (I := I) S frame u metricCovDerivDt
  metricCovDerivRicciFlow :
    MetricCovDerivDerivativeIsRicciFlowInFrame metricCovDerivDt nablaRic

omit [Fintype Idx] [DecidableEq Idx] in
omit [SigmaCompactSpace M] [T2Space M] in
theorem variable_metric_connection_difference_derivative_of_variation_data
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (hu : IsOpen u)
    (nablaRic : Real -> M -> Idx -> Idx -> Idx -> Real)
    (hdata : ConnectionVariationDataInFrameOn (I := I) S frame u nablaRic) :
    VariableMetricConnectionDiffDerivativeInFrameOnLocal
      (I := I) S frame u (christoffelVariationLoweredRHSInFrame nablaRic) :=
  variableMetricConnectionDiffDerivative_of_metricCovDeriv
    (I := I) S frame hframe hu hdata.metricCovDerivDt nablaRic
    hdata.metricCovDerivDerivative hdata.metricCovDerivRicciFlow

omit [SigmaCompactSpace M] [T2Space M] in
theorem christoffel_evolution_of_connection_variation_data
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (gInvDt : Real -> M -> Idx -> Idx -> Real)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (hu : IsOpen u)
    (nablaRic : Real -> M -> Idx -> Idx -> Idx -> Real)
    (hmetricFrame :
      MetricFrameTimeRegularityInFrameOnLocal
        (I := I) S gInv gInvDt frame u)
    (hdata : ConnectionVariationDataInFrameOn (I := I) S frame u nablaRic) :
    ChristoffelEvolutionEquationInFrameOn
      (I := I) S gInv frame hframe nablaRic :=
  christoffelEvolution_of_metricFrameTimeRegularity
    (I := I) S gInv gInvDt frame hframe hu
    hdata.metricCovDerivDt nablaRic hmetricFrame
    hdata.metricCovDerivDerivative hdata.metricCovDerivRicciFlow

structure RicciEvolutionDataInFrameOn
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x) where
  nabla2Ric : Real -> M -> Idx -> Idx -> Idx -> Idx -> Real
  ricciVariation :
    RicciVariationFormulaInFrameOn (I := I) S frame
      (nablaGammaDtFromNabla2RicInFrame (M := M) gInv nabla2Ric)
  contractedCommutators :
    RicciContractedCommutatorsInFrame
      (I := I) S Rm04 gInv frame nabla2Ric

omit [DecidableEq Idx] in
omit [SigmaCompactSpace M] [T2Space M] in
theorem ricci_evolution_of_variation_data
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hdata : RicciEvolutionDataInFrameOn
      (I := I) S Rm04 gInv frame) :
    RicciEvolutionEquationInFrame (I := I) S Rm04 gInv frame
      (roughLapRicInFrame (M := M) gInv hdata.nabla2Ric) :=
  ricciEvolution_of_variation_commutators
    (I := I) S Rm04 gInv frame hdata.nabla2Ric
    hdata.ricciVariation hdata.contractedCommutators

end Components

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/RegularityHypotheses.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Connection/MetricCovariantDerivative.lean ======
section

open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle Filter
open scoped Manifold ContDiff BigOperators Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

variable {Idx : Type} [Fintype Idx] [DecidableEq Idx]
variable {u : Set M}

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem metricInner_mdiffAt
    (g : SmoothRiemannianMetric I M)
    {Y Z : Π b : M, TangentSpace I b}
    (hY : ContMDiff I (I.prod 𝓘(Real, E)) ∞
      (fun b : M => TotalSpace.mk' E (E := fun x : M => TangentSpace I x) b (Y b)))
    (hZ : ContMDiff I (I.prod 𝓘(Real, E)) ∞
      (fun b : M => TotalSpace.mk' E (E := fun x : M => TangentSpace I x) b (Z b)))
    (x : M) :
    MDifferentiableAt I 𝓘(Real, Real) (fun b : M => g.inner b (Y b) (Z b)) x := by
  have hg : ContMDiff I (I.prod 𝓘(Real, E →L[Real] E →L[Real] Real)) ∞
      (fun b : M => TotalSpace.mk' (E →L[Real] E →L[Real] Real)
        (E := fun x : M => TangentSpace I x →L[Real] TangentSpace I x →L[Real] Real) b
        (g.inner b)) := g.contMDiff
  have hgY : ContMDiff I (I.prod 𝓘(Real, E →L[Real] Real)) ∞
      (fun b : M => TotalSpace.mk' (E →L[Real] Real)
        (E := fun x : M => TangentSpace I x →L[Real] Real) b (g.inner b (Y b))) :=
    ContMDiff.clm_bundle_apply
      (E₁ := fun x : M => TangentSpace I x)
      (E₂ := fun x : M => TangentSpace I x →L[Real] Real)
      (b := fun b : M => b)
      (ϕ := fun b => g.inner b) (v := fun b => Y b) hg hY
  exact ((DifferentialGeometry.Geometry.Connection.cotangentCov_pairing_contMDiff hgY hZ)
    x).mdifferentiableAt (by simp)

omit [NeZero (Module.finrank ℝ E)] [Fintype Idx] [DecidableEq Idx] in
omit [SigmaCompactSpace M] in
theorem metricFrameComp_fixedBaseSwap_of_solution
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (a b : Idx)
    (hSmooth : ∀ t, t ∈ D.regular -> ∀ x : M, x ∈ u ->
      ContMDiffAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) 2
        (fun p : Real × M => (S.family.metric p.1).inner p.2 (frame a p.2) (frame b p.2))
        (t, x))
    (hFdiff : ∀ s, s ∈ D.carrier -> ∀ x : M, x ∈ u ->
      MDifferentiableAt I 𝓘(Real, Real)
        (fun y : M => (S.family.metric s).inner y (frame a y) (frame b y)) x)
    (hFtdiff : ∀ t, t ∈ D.regular -> ∀ x : M, x ∈ u ->
      MDifferentiableAt I 𝓘(Real, Real)
        (fun y : M => (-2 : Real) * ricciCompInFrame (I := I) S frame t y a b) x) :
    FixedBaseExtDerivTimeDerivativeOnRegular (I := I) D.carrier D.regular u
      (fun s y => (S.family.metric s).inner y (frame a y) (frame b y))
      (fun t y => (-2 : Real) * ricciCompInFrame (I := I) S frame t y a b) := by
  refine fixedBaseOnRegularity_of_timeDerivWithin (I := I)
    (D.regular_subset) (fun {t} ht => D.regular_mem_nhds ht)
    hSmooth hFdiff hFtdiff ?hTime
  intro t ht x
  have heq := hS.equation ⟨t, ht⟩ x (frame a x) (frame b x)
  simpa [ricciCompInFrame] using heq

omit [NeZero (Module.finrank ℝ E)] [Fintype Idx] [DecidableEq Idx] in
omit [SigmaCompactSpace M] in
theorem metricCovDerivDeriv_of_solution
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hSmooth : ∀ a b : Idx, ∀ t, t ∈ D.regular -> ∀ x : M, x ∈ u ->
      ContMDiffAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) 2
        (fun p : Real × M => (S.family.metric p.1).inner p.2 (frame a p.2) (frame b p.2))
        (t, x))
    (hFdiff : ∀ a b : Idx, ∀ s, s ∈ D.carrier -> ∀ x : M, x ∈ u ->
      MDifferentiableAt I 𝓘(Real, Real)
        (fun y : M => (S.family.metric s).inner y (frame a y) (frame b y)) x)
    (hFtdiff : ∀ a b : Idx, ∀ t, t ∈ D.regular -> ∀ x : M, x ∈ u ->
      MDifferentiableAt I 𝓘(Real, Real)
        (fun y : M => ricciCompInFrame (I := I) S frame t y a b) x) :
    MetricCovDerivDerivativeComponentsInFrameOnLocal (I := I) S frame u
      (fun t x d a b => (-2 : Real) * ricciCovDerivCompInFrame (I := I) S frame t x d a b) := by
  intro t x hx d a b
  have h1 := (metricFrameComp_fixedBaseSwap_of_solution (I := I) S hS frame a b
    (hSmooth a b) (hFdiff a b)
    (fun t' ht' x' hx' => (mdifferentiableAt_const (c := (-2 : Real))).mul
      (hFtdiff a b t' ht' x' hx'))) (t : Real) t.2 x hx (frame d x)
  have h2 := hS.equation t x
    ((S.family.connection (t : Real) (frame a) x) (frame d x)) (frame b x)
  have h3 := hS.equation t x
    (frame a x) ((S.family.connection (t : Real) (frame b) x) (frame d x))
  have hcomb := (h1.sub h2).sub h3
  have hval :
      mvfderiv (I := I)
            (fun y : M => -2 * ricciCompInFrame (I := I) S frame (t : Real) y a b) x (frame d x) -
          (-2 : Real) * RicciAtFamily.toTensorField (I := I) S.ricciAt (t : Real) x
            ((S.family.connection (t : Real) (frame a) x) (frame d x)) (frame b x) -
          (-2 : Real) * RicciAtFamily.toTensorField (I := I) S.ricciAt (t : Real) x
            (frame a x) ((S.family.connection (t : Real) (frame b) x) (frame d x)) =
        (-2 : Real) * ricciCovDerivCompInFrame (I := I) S frame (t : Real) x d a b := by
    rw [mvfderiv_const_mul (I := I) (-2 : Real)
      (hFtdiff a b (t : Real) t.2 x hx)]
    simp only [ricciCovDerivCompInFrame, RicciAtFamily.toTensorField_apply,
      smul_apply, smul_eq_mul]
    ring
  change HasDerivWithinAt
      (fun s : Real => metricCovDerivCompInFrameAtBase (I := I) S frame (t : Real) s x d a b)
      ((-2 : Real) * ricciCovDerivCompInFrame (I := I) S frame (t : Real) x d a b)
      D.carrier (t : Real)
  exact hval ▸ hcomb

def connectionVariationDataOfSolution
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hSmooth : ∀ a b : Idx, ∀ t, t ∈ D.regular -> ∀ x : M, x ∈ u ->
      ContMDiffAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) 2
        (fun p : Real × M => (S.family.metric p.1).inner p.2 (frame a p.2) (frame b p.2)) (t, x))
    (hFdiff : ∀ a b : Idx, ∀ s, s ∈ D.carrier -> ∀ x : M, x ∈ u ->
      MDifferentiableAt I 𝓘(Real, Real)
        (fun y : M => (S.family.metric s).inner y (frame a y) (frame b y)) x)
    (hFtdiff : ∀ a b : Idx, ∀ t, t ∈ D.regular -> ∀ x : M, x ∈ u ->
      MDifferentiableAt I 𝓘(Real, Real)
        (fun y : M => ricciCompInFrame (I := I) S frame t y a b) x) :
    ConnectionVariationDataInFrameOn (I := I) S frame u
      (fun t x d a b => ricciCovDerivCompInFrame (I := I) S frame t x d a b) where
  metricCovDerivDt := fun t x d a b => (-2 : Real) * ricciCovDerivCompInFrame (I := I) S frame t x d
                                         a b
  metricCovDerivDerivative :=
    metricCovDerivDeriv_of_solution (I := I) S hS frame hSmooth hFdiff hFtdiff
  metricCovDerivRicciFlow := fun _ _ _ _ _ => rfl

omit [DecidableEq Idx] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem christoffelEvolution_of_solution
    [DecidableEq Idx]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (gInvDt : Real -> M -> Idx -> Idx -> Real)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u) (hu : IsOpen u)
    (hmetricFrame : MetricFrameTimeRegularityInFrameOnLocal (I := I) S gInv gInvDt frame u)
    (hSmooth : ∀ a b : Idx, ∀ t, t ∈ D.regular -> ∀ x : M, x ∈ u ->
      ContMDiffAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) 2
        (fun p : Real × M => (S.family.metric p.1).inner p.2 (frame a p.2) (frame b p.2)) (t, x))
    (hFdiff : ∀ a b : Idx, ∀ s, s ∈ D.carrier -> ∀ x : M, x ∈ u ->
      MDifferentiableAt I 𝓘(Real, Real)
        (fun y : M => (S.family.metric s).inner y (frame a y) (frame b y)) x)
    (hFtdiff : ∀ a b : Idx, ∀ t, t ∈ D.regular -> ∀ x : M, x ∈ u ->
      MDifferentiableAt I 𝓘(Real, Real)
        (fun y : M => ricciCompInFrame (I := I) S frame t y a b) x) :
    ChristoffelEvolutionEquationInFrameOn (I := I) S gInv frame hframe
      (fun t x d a b => ricciCovDerivCompInFrame (I := I) S frame t x d a b) :=
  christoffel_evolution_of_connection_variation_data
    (I := I) S gInv gInvDt frame hframe hu
    (fun t x d a b => ricciCovDerivCompInFrame (I := I) S frame t x d a b)
    hmetricFrame
    (connectionVariationDataOfSolution (I := I) S hS frame hSmooth hFdiff hFtdiff)

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Connection/MetricCovariantDerivative.lean ======
