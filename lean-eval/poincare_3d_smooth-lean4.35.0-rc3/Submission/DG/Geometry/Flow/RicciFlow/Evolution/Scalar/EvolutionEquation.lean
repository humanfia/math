-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Scalar/Basic.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Scalar/TraceAlgebra.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Scalar/RmTrace.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Scalar/EvolutionEquation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Algebra.Order.Chebyshev
import Submission.DG.Geometry.Curvature.Riemann.Contractions
import Submission.DG.Geometry.Operator.Hessian.Trace.Realization
import Submission.DG.Geometry.Operator.Family.Basic
import Submission.DG.Geometry.Flow.RicciFlow.Solution.RicciNorm
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Metric.Basic
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Metric.InverseSmooth
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Connection.Christoffel
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Ricci.Derivation.ChristoffelCoordinates
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Ricci.Derivation.Bianchi
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Ricci.Derivation.Commutator
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Ricci.Derivation.CoordinateRegularity
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Ricci.Derivation.CoordinateIdentities
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Ricci.Equation.Lichnerowicz
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Ricci.Estimate.QuadraticForm

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Scalar/Basic.lean ======
section

open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

def ScalarPreBianchiEvolutionEquationOn
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (scalar scalarLap contractedRicciHessian ricciNormSq : Real -> M -> Real) : Prop :=
  ∀ (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M),
    HasDerivWithinAt
      (fun s : Real => scalar s x)
      (2 * scalarLap (t : Real) x -
        2 * contractedRicciHessian (t : Real) x +
        2 * ricciNormSq (t : Real) x)
      D.carrier
      (t : Real)

def ScalarContractedBianchiReductionOn
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (scalarLap contractedRicciHessian : Real -> M -> Real) : Prop :=
  ∀ (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M),
    2 * scalarLap (t : Real) x -
        2 * contractedRicciHessian (t : Real) x =
      scalarLap (t : Real) x

def ScalarSecondDerivativeContractedBianchiOn
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (scalarLap contractedRicciHessian : Real -> M -> Real) : Prop :=
  ∀ (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M),
    contractedRicciHessian (t : Real) x =
      (1 / 2 : Real) * scalarLap (t : Real) x

omit [TopologicalSpace M] [SigmaCompactSpace M] [T2Space M] in
theorem scalarContractedBianchiReductionOn_of_secondDerivativeContractedBianchi
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (scalarLap contractedRicciHessian : Real -> M -> Real)
    (hbianchi : ScalarSecondDerivativeContractedBianchiOn (D := D)
      scalarLap contractedRicciHessian) :
    ScalarContractedBianchiReductionOn (D := D)
      scalarLap contractedRicciHessian := by
  intro t x
  rw [hbianchi t x]
  ring

omit [TopologicalSpace M] [SigmaCompactSpace M] [T2Space M] in
theorem scalarEvolutionEquationOn_of_contractedBianchi
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (scalar scalarLap contractedRicciHessian ricciNormSq : Real -> M -> Real)
    (hpre : ScalarPreBianchiEvolutionEquationOn (D := D)
      scalar scalarLap contractedRicciHessian ricciNormSq)
    (hbianchi : ScalarContractedBianchiReductionOn (D := D)
      scalarLap contractedRicciHessian) :
    ScalarEvolutionEquationOn (D := D) scalar scalarLap ricciNormSq := by
  intro t x
  exact (hpre t x).congr_deriv (by
    rw [hbianchi t x])

omit [SigmaCompactSpace M] in
theorem scalar_evolution_of_smooth_solution
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSmoothSolutionOn (I := I) (M := M) S)
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real)
    (hmetric : ∀ t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D,
      G.metric (t : Real) = S.family.metric (t : Real))
    (hconnection : ∀ t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D,
      G.connection (t : Real) = S.family.connection (t : Real)) :
    ScalarEvolutionEquationOn (D := D)
      S.scalar
      (fun t x => DifferentialGeometry.Geometry.Curvature.laplacianAt (I := I) G t (S.scalar t) x)
      (fun t x =>
        normSq0S (I := I) (S.family.metric t) x 2 (S.ricci t x)) := by
  intro t x
  exact hS.scalarEvolution G hmetric hconnection t x

def ScalarLaplacianRealizesHeatOperatorOn
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real)
    (T : Real) (scalar scalarLap : Real -> M -> Real) : Prop :=
  forall t : Real, t ∈ Set.Icc 0 T -> forall x : M,
    scalarLap t x =
      DifferentialGeometry.Geometry.Curvature.heatOperator (I := I) G t (scalar t) x

namespace ScalarLaplacianRealizesHeatOperatorOn

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem zero_drift
    {G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real}
    {T : Real} {scalar scalarLap : Real -> M -> Real}
    (h : ScalarLaplacianRealizesHeatOperatorOn (I := I) G T scalar scalarLap) :
    forall t : Real, t ∈ Set.Icc 0 T -> forall x : M,
      scalarLap t x =
        DifferentialGeometry.Geometry.Curvature.heatOperatorWithDrift (I := I) G t
          (fun y : M => (0 : TangentSpace I y)) (scalar t) x := by
  intro t ht x
  calc
    scalarLap t x = DifferentialGeometry.Geometry.Curvature.heatOperator (I := I) G t (scalar t) x
      := h t ht x
    _ = DifferentialGeometry.Geometry.Curvature.heatOperatorWithDrift (I := I) G t
          (fun y : M => (0 : TangentSpace I y)) (scalar t) x := by
        rw [DifferentialGeometry.Geometry.Curvature.heatOperatorWithDrift_zero_drift]

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem of_laplacianAt
    {G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real}
    {T : Real} {scalar scalarLap : Real -> M -> Real}
    (h : forall t : Real, t ∈ Set.Icc 0 T -> forall x : M,
      scalarLap t x = DifferentialGeometry.Geometry.Curvature.laplacianAt (I := I) G t (scalar t)
        x) :
    ScalarLaplacianRealizesHeatOperatorOn (I := I) G T scalar scalarLap := by
  intro t ht x
  simpa [DifferentialGeometry.Geometry.Curvature.heatOperator] using h t ht x

end ScalarLaplacianRealizesHeatOperatorOn

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Scalar/Basic.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Scalar/TraceAlgebra.lean ======
section

open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

section TraceRoute

variable {Idx : Type*} [Fintype Idx]

def scalarTraceInFrame
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x) :
    Real -> M -> Real :=
  fun t x =>
    ∑ i : Idx, ∑ j : Idx,
      gInv t x i j * ricciCompInFrame (I := I) S frame t x i j

omit [SigmaCompactSpace M] [T2Space M] in
@[simp] theorem scalarTraceInFrame_apply
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (t : Real) (x : M) :
    scalarTraceInFrame (I := I) S gInv frame t x =
      ∑ i : Idx, ∑ j : Idx,
        gInv t x i j * ricciCompInFrame (I := I) S frame t x i j := by
  rfl

theorem trace_sq_le_card_mul_sum_sq_two
    (A : Idx -> Idx -> Real) :
    (∑ i : Idx, A i i) ^ 2 <=
      (Fintype.card Idx : Real) * (∑ i : Idx, ∑ j : Idx, A i j ^ 2) := by
  classical
  have hcs :
      (∑ i : Idx, A i i) ^ 2 <=
        (Fintype.card Idx : Real) * (∑ i : Idx, A i i ^ 2) := by
    simpa using
      (sq_sum_le_card_mul_sum_sq
        (s := (Finset.univ : Finset Idx)) (f := fun i => A i i))
  have hdiag :
      (∑ i : Idx, A i i ^ 2) <=
        (∑ i : Idx, ∑ j : Idx, A i j ^ 2) := by
    refine Finset.sum_le_sum ?_
    intro i _hi
    exact Finset.single_le_sum
      (fun j _hj => sq_nonneg (A i j)) (Finset.mem_univ i)
  exact hcs.trans (mul_le_mul_of_nonneg_left hdiag (Nat.cast_nonneg _))

theorem trace_sq_div_rank_le_sum_sq_two
    [Nonempty Idx] (A : Idx -> Idx -> Real) :
    (1 / (Fintype.card Idx : Real)) * (∑ i : Idx, A i i) ^ 2 <=
      ∑ i : Idx, ∑ j : Idx, A i j ^ 2 := by
  classical
  have hcard : 0 < (Fintype.card Idx : Real) := by
    exact Nat.cast_pos.mpr Fintype.card_pos
  have h :=
    trace_sq_le_card_mul_sum_sq_two (Idx := Idx) A
  have hdiv :
      (∑ i : Idx, A i i) ^ 2 / (Fintype.card Idx : Real) <=
        ∑ i : Idx, ∑ j : Idx, A i j ^ 2 := by
    rw [div_le_iff₀ hcard]
    simpa [mul_comm, mul_left_comm, mul_assoc] using h
  simpa [div_eq_mul_inv, one_div, mul_comm, mul_left_comm, mul_assoc] using hdiv

def scalarTraceDerivRHSInFrame
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (roughLapRic : Real -> M -> Idx -> Idx -> Real)
    (t : Real) (x : M) : Real :=
  ∑ i : Idx, ∑ j : Idx,
    (inverseMetricEvolutionRHSInFrame (I := I) S gInv frame t x i j *
        ricciCompInFrame (I := I) S frame t x i j +
      gInv t x i j *
        ricciEvolutionRHSInFrame (I := I) S Rm04 gInv frame roughLapRic t x i j)

def ScalarLaplacianTraceInFrame
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (roughLapRic : Real -> M -> Idx -> Idx -> Real)
    (scalarLap : Real -> M -> Real) : Prop :=
  ∀ t x,
    scalarLap t x =
      ∑ i : Idx, ∑ j : Idx, gInv t x i j * roughLapRic t x i j

def scalarLaplacianTraceInFrame
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (roughLapRic : Real -> M -> Idx -> Idx -> Real) :
    Real -> M -> Real :=
  fun t x => ∑ i : Idx, ∑ j : Idx, gInv t x i j * roughLapRic t x i j

omit [TopologicalSpace M] [SigmaCompactSpace M] [T2Space M] in
@[simp] theorem scalarLaplacianTraceInFrame_apply
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (roughLapRic : Real -> M -> Idx -> Idx -> Real)
    (t : Real) (x : M) :
    scalarLaplacianTraceInFrame (M := M) gInv roughLapRic t x =
      ∑ i : Idx, ∑ j : Idx, gInv t x i j * roughLapRic t x i j := by
  rfl

omit [TopologicalSpace M] [SigmaCompactSpace M] [T2Space M] in
theorem scalarLaplacianTraceInFrame_realizes
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (roughLapRic : Real -> M -> Idx -> Idx -> Real) :
    ScalarLaplacianTraceInFrame (M := M) gInv roughLapRic
      (scalarLaplacianTraceInFrame (M := M) gInv roughLapRic) := by
  intro t x
  rfl

omit [SigmaCompactSpace M] [T2Space M] in
theorem scalarLaplacianTraceInFrame_realizes_heatOperator_of_laplacianAt
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real)
    (T : Real)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (roughLapRic : Real -> M -> Idx -> Idx -> Real)
    (h : forall t : Real, t ∈ Set.Icc 0 T -> forall x : M,
      scalarLaplacianTraceInFrame (M := M) gInv roughLapRic t x =
        DifferentialGeometry.Geometry.Curvature.laplacianAt (I := I) G t
          (scalarTraceInFrame (I := I) S gInv frame t) x) :
    ScalarLaplacianRealizesHeatOperatorOn (I := I) G T
      (scalarTraceInFrame (I := I) S gInv frame)
      (scalarLaplacianTraceInFrame (M := M) gInv roughLapRic) :=
  ScalarLaplacianRealizesHeatOperatorOn.of_laplacianAt
    (I := I) (G := G) (T := T)
    (scalar := scalarTraceInFrame (I := I) S gInv frame)
    (scalarLap := scalarLaplacianTraceInFrame (M := M) gInv roughLapRic) h

omit [SigmaCompactSpace M] [T2Space M] in
theorem scalarLaplacianTraceInFrame_realizes_heatOperator_of_hessianTrace
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {u : Set M}
    (S : SolutionOn (I := I) (M := M) D)
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real)
    (T : Real)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (hcover : forall x : M, x ∈ u)
    (roughLapRic : Real -> M -> Idx -> Idx -> Real)
    (scalarHess : Real -> (x : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (htrace : forall t : Real, t ∈ Set.Icc 0 T -> forall x : M,
      DifferentialGeometry.Geometry.Operator.ScalarLaplacianRealizesTraceAtInBasis (I := I)
        (G.connection t) (G.metric t)
        (hframe.toBasisAt (hcover x))
        (gInv t x) (scalarTraceInFrame (I := I) S gInv frame t)
        (scalarHess t x))
    (hcomp : forall t : Real, t ∈ Set.Icc 0 T -> forall x : M,
      forall i j : Idx,
        scalarHess t x (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (frame i x)
          (frame j x)) =
          roughLapRic t x i j) :
    ScalarLaplacianRealizesHeatOperatorOn (I := I) G T
      (scalarTraceInFrame (I := I) S gInv frame)
      (scalarLaplacianTraceInFrame (M := M) gInv roughLapRic) := by
  refine scalarLaplacianTraceInFrame_realizes_heatOperator_of_laplacianAt
    (I := I) S G T gInv frame roughLapRic ?_
  intro t ht x
  let basis := hframe.toBasisAt (hcover x)
  have hmetric :
      DifferentialGeometry.Geometry.Operator.metricTrace0S2InBasis (I := I) basis (gInv t x)
          (scalarHess t x) Fin.elim0 =
        scalarLaplacianTraceInFrame (M := M) gInv roughLapRic t x := by
    unfold DifferentialGeometry.Geometry.Operator.metricTrace0S2InBasis
      scalarLaplacianTraceInFrame
    refine Finset.sum_congr rfl fun i _hi => ?_
    refine Finset.sum_congr rfl fun j _hj => ?_
    congr 1
    have hinput :
        DifferentialGeometry.Geometry.Operator.metricTraceInput (I := I) (basis i) (basis j)
          Fin.elim0 =
          DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (frame i x) (frame j x) := by
      have hbi : basis i = frame i x := by
        simp [basis, IsLocalFrameOn.toBasisAt_coe]
      have hbj : basis j = frame j x := by
        simp [basis, IsLocalFrameOn.toBasisAt_coe]
      rw [hbi, hbj]
      funext q
      fin_cases q
      · simp [DifferentialGeometry.Geometry.Operator.metricTraceInput,
        DifferentialGeometry.Geometry.Curvature.vec2,
        DifferentialGeometry.Geometry.Curvature.vec2]
      · rfl
    rw [hinput, hcomp t ht x i j]
  have htrace_tx := htrace t ht x
  unfold DifferentialGeometry.Geometry.Operator.ScalarLaplacianRealizesTraceAtInBasis at htrace_tx
  calc
    scalarLaplacianTraceInFrame (M := M) gInv roughLapRic t x =
        DifferentialGeometry.Geometry.Operator.metricTrace0S2InBasis (I := I) basis (gInv t x)
          (scalarHess t x) Fin.elim0 := hmetric.symm
    _ = DifferentialGeometry.Geometry.Curvature.laplacianAt (I := I) G t
          (scalarTraceInFrame (I := I) S gInv frame t) x := by
        unfold DifferentialGeometry.Geometry.Curvature.laplacianAt
        exact htrace_tx.symm

def RicciTraceNormCauchySchwarzInFrame
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (n : Real) : Prop :=
  forall t : Real, forall x : M,
    (1 / n) * (scalarTraceInFrame (I := I) S gInv frame t x) ^ 2 <=
      ricciNormSqInFrame (I := I) S gInv frame t x

omit [SigmaCompactSpace M] [T2Space M] in
theorem scalar_metricInverseInBasis_of_solution_frame
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {u : Set M}
    [DecidableEq Idx]
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (hinv : InvMetricLocal (I := I) S gInv frame u)
    (t : Real) {x : M} (hx : x ∈ u) :
    MetricInverseInBasis
      (I := I) (M := M) (S.family.metric t) x
      (hframe.toBasisAt hx) (fun i j : Idx => gInv t x i j) := by
  intro i j
  constructor
  · simpa [metricCompInFrame, IsLocalFrameOn.toBasisAt_coe] using
      (hinv t x hx i j).1
  · simpa [metricCompInFrame, IsLocalFrameOn.toBasisAt_coe] using
      (hinv t x hx i j).2

omit [SigmaCompactSpace M] in
theorem scalarTraceInFrame_eq_metricTracePair
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {u : Set M}
    [DecidableEq Idx]
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (hinv : InvMetricLocal (I := I) S gInv frame u)
    (t : Real) {x : M} (hx : x ∈ u) :
    scalarTraceInFrame (I := I) S gInv frame t x =
      DifferentialGeometry.Geometry.Operator.metricTracePair0SAt (I := I) (S.family.metric t)
        (S.ricci t x) := by
  classical
  let basis := hframe.toBasisAt hx
  have hinvAt :
      MetricInverseInBasis
        (I := I) (M := M) (S.family.metric t) x
        basis (fun i j : Idx => gInv t x i j) :=
    scalar_metricInverseInBasis_of_solution_frame
      (I := I) S gInv frame hframe hinv t hx
  rw [DifferentialGeometry.Geometry.Operator.metricTracePair0SAt_eq_sum_basis
    (I := I) (S.family.metric t) basis (fun i j : Idx => gInv t x i j) hinvAt]
  simp [scalarTraceInFrame, ricciCompInFrame, basis, IsLocalFrameOn.toBasisAt_coe]

omit [SigmaCompactSpace M] in
theorem ricciNormSqInFrame_eq_normSq0S
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {u : Set M}
    [DecidableEq Idx]
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (hinv : InvMetricLocal (I := I) S gInv frame u)
    (t : Real) {x : M} (hx : x ∈ u) :
    ricciNormSqInFrame (I := I) S gInv frame t x =
      normSq0S (I := I) (S.family.metric t) x 2 (S.ricci t x) := by
  classical
  let basis := hframe.toBasisAt hx
  have hinvAt :
      MetricInverseInBasis
        (I := I) (M := M) (S.family.metric t) x
        basis (fun i j : Idx => gInv t x i j) :=
    scalar_metricInverseInBasis_of_solution_frame
      (I := I) S gInv frame hframe hinv t hx
  exact ricciNormSq_basis (I := I) S gInv frame basis hinvAt
    (by intro i; simp [basis, IsLocalFrameOn.toBasisAt_coe])

omit [SigmaCompactSpace M] [T2Space M] in
theorem raisedRicciCompInFrame_eq_of_orthonormal_inv
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [DecidableEq Idx]
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hInvDelta : forall t x i j,
      gInv t x i j = if i = j then 1 else 0)
    (t : Real) (x : M) (i j : Idx) :
    raisedRicciCompInFrame (I := I) S gInv frame t x i j =
      ricciCompInFrame (I := I) S frame t x i j := by
  classical
  unfold raisedRicciCompInFrame
    DifferentialGeometry.Geometry.Curvature.raisedRicciComponentsInFrame
    ricciTwoTensorField
  simp [hInvDelta]

omit [SigmaCompactSpace M] [T2Space M] in
theorem scalarTraceInFrame_eq_trace_of_orthonormal_inv
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [DecidableEq Idx]
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hInvDelta : forall t x i j,
      gInv t x i j = if i = j then 1 else 0)
    (t : Real) (x : M) :
    scalarTraceInFrame (I := I) S gInv frame t x =
      ∑ i : Idx, ricciCompInFrame (I := I) S frame t x i i := by
  classical
  unfold scalarTraceInFrame
  simp [hInvDelta]

omit [SigmaCompactSpace M] [T2Space M] in
theorem ricciNormSqInFrame_eq_sum_sq_of_orthonormal_inv
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [DecidableEq Idx]
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hInvDelta : forall t x i j,
      gInv t x i j = if i = j then 1 else 0)
    (t : Real) (x : M) :
    ricciNormSqInFrame (I := I) S gInv frame t x =
      ∑ i : Idx, ∑ j : Idx,
        ricciCompInFrame (I := I) S frame t x i j ^ 2 := by
  classical
  unfold ricciNormSqInFrame DifferentialGeometry.Geometry.Curvature.ricciNormSqInFrame
  refine Finset.sum_congr rfl fun i _hi => ?_
  refine Finset.sum_congr rfl fun j _hj => ?_
  change
    ricciTwoTensorField (I := I) S t x (frame i x) (frame j x) *
        raisedRicciCompInFrame (I := I) S gInv frame t x i j =
      ricciCompInFrame (I := I) S frame t x i j ^ 2
  rw [raisedRicciCompInFrame_eq_of_orthonormal_inv
    (I := I) S gInv frame hInvDelta t x i j]
  simp [ricciTwoTensorField, ricciCompInFrame]
  ring

omit [SigmaCompactSpace M] [T2Space M] in
theorem ricciNormSqInFrame_ge_scalarTrace_sq_div_rank_of_orthonormal_inv
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [DecidableEq Idx] [Nonempty Idx]
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hInvDelta : forall t x i j,
      gInv t x i j = if i = j then 1 else 0)
    (t : Real) (x : M) :
    (1 / (Fintype.card Idx : Real)) *
        (scalarTraceInFrame (I := I) S gInv frame t x) ^ 2 <=
      ricciNormSqInFrame (I := I) S gInv frame t x := by
  classical
  rw [scalarTraceInFrame_eq_trace_of_orthonormal_inv
      (I := I) S gInv frame hInvDelta t x,
    ricciNormSqInFrame_eq_sum_sq_of_orthonormal_inv
      (I := I) S gInv frame hInvDelta t x]
  exact trace_sq_div_rank_le_sum_sq_two
    (Idx := Idx) (fun i j => ricciCompInFrame (I := I) S frame t x i j)

namespace RicciTraceNormCauchySchwarzInFrame

omit [SigmaCompactSpace M] [T2Space M] in
theorem of_orthonormal_inv
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [DecidableEq Idx] [Nonempty Idx]
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (n : Real)
    (hInvDelta : forall t x i j,
      gInv t x i j = if i = j then 1 else 0)
    (hn : n = (Fintype.card Idx : Real)) :
    RicciTraceNormCauchySchwarzInFrame (I := I) S gInv frame n := by
  subst n
  intro t x
  exact ricciNormSqInFrame_ge_scalarTrace_sq_div_rank_of_orthonormal_inv
    (I := I) S gInv frame hInvDelta t x

omit [SigmaCompactSpace M] in
theorem of_metric_inverse_frame
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {u : Set M}
    [DecidableEq Idx] [Nonempty Idx]
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (hcover : forall x : M, x ∈ u)
    (hinv : InvMetricLocal (I := I) S gInv frame u)
    (n : Real)
    (hn : n = (Fintype.card Idx : Real)) :
    RicciTraceNormCauchySchwarzInFrame (I := I) S gInv frame n := by
  subst n
  intro t x
  have hx : x ∈ u := hcover x
  let basis := hframe.toBasisAt hx
  have hinvAt :
      MetricInverseInBasis
        (I := I) (M := M) (S.family.metric t) x
        basis (fun i j : Idx => gInv t x i j) :=
    scalar_metricInverseInBasis_of_solution_frame
      (I := I) S gInv frame hframe hinv t hx
  rw [scalarTraceInFrame_eq_metricTracePair
      (I := I) S gInv frame hframe hinv t hx,
    ricciNormSqInFrame_eq_normSq0S
      (I := I) S gInv frame hframe hinv t hx]
  exact DifferentialGeometry.Geometry.Operator.metricTracePair0SAt_sq_div_rank_le_normSq0S
    (I := I) (S.family.metric t) basis (fun i j : Idx => gInv t x i j)
    hinvAt (S.ricci t x)

end RicciTraceNormCauchySchwarzInFrame

end TraceRoute

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Scalar/TraceAlgebra.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Scalar/RmTrace.lean ======
section

open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

section TraceRoute

variable {Idx : Type*} [Fintype Idx]

def ScalarRmRicciTraceInFrame
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x) : Prop :=
  ∀ (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M),
    (∑ i : Idx, ∑ j : Idx,
      gInv (t : Real) x i j *
        rmRicciContractionCompInFrame (I := I) S Rm04 gInv frame
          (t : Real) x i j) =
      -ricciNormSqInFrame (I := I) S gInv frame (t : Real) x

omit [SigmaCompactSpace M] in
theorem scalarRmRicciTraceInFrame_of_rm04_first_trace
    [DecidableEq Idx]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {u : Set M}
    (S : SolutionOn (I := I) (M := M) D)
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (hcover : forall x : M, x ∈ u)
    (hTrace : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      (x : M),
      DifferentialGeometry.Geometry.Curvature.RicciRealizesRm04FirstTraceAt (I := I)
        (S.ricci (t : Real) x) (Rm04 (t : Real) x)
        (gInv (t : Real) x)
        (hframe.toBasisAt (hcover x)))
    (hOutput : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      (x : M),
      DifferentialGeometry.Geometry.Curvature.Rm04OutputSkewAt (I := I) (Rm04 (t : Real) x))
    (hinv : InvMetricLocal (I := I) S gInv frame u)
    (hRicSym : forall t x i j,
      ricciCompInFrame (I := I) S frame t x i j =
        ricciCompInFrame (I := I) S frame t x j i) :
    ScalarRmRicciTraceInFrame (I := I) S Rm04 gInv frame := by
  classical
  intro t x
  let basis := hframe.toBasisAt (hcover x)
  have hRicAt : forall i j : Idx,
      (S.ricci (t : Real) x) (DifferentialGeometry.Geometry.Curvature.vec2 (basis i) (basis j)) =
        (S.ricci (t : Real) x) (DifferentialGeometry.Geometry.Curvature.vec2 (basis j)
          (basis i)) := by
    intro i j
    simpa [basis, ricciCompInFrame, DifferentialGeometry.Geometry.Curvature.ricciComp,
      DifferentialGeometry.Geometry.Curvature.ricciComp, IsLocalFrameOn.toBasisAt_coe] using
      hRicSym (t : Real) x i j
  have hinvAt :
      MetricInverseInBasis
        (I := I) (M := M) (S.family.metric (t : Real)) x
        basis (fun i j : Idx => gInv (t : Real) x i j) :=
    scalar_metricInverseInBasis_of_solution_frame
      (I := I) S gInv frame hframe hinv (t : Real)
      (hcover x)
  have hmain :=
    DifferentialGeometry.Geometry.Curvature.metricTrace_rm04RicciContractionAt_eq_neg_inner
      (I := I) basis (Rm04 (t : Real) x) (gInv (t : Real) x)
      (S.ricci (t : Real) x) (hTrace t x) (hOutput t x)
  simpa [basis, DifferentialGeometry.Geometry.Curvature.rm04RicciContractionAt,
    DifferentialGeometry.Geometry.Curvature.raised02CompAt,
    rmRicciContractionCompInFrame, raisedRicciCompInFrame,
    ricciNormSqInFrame, DifferentialGeometry.Geometry.Curvature.rm04Comp,
      DifferentialGeometry.Geometry.Curvature.rm04Comp,
    ricciCompInFrame, DifferentialGeometry.Geometry.Curvature.ricciComp,
      DifferentialGeometry.Geometry.Curvature.ricciComp,
    IsLocalFrameOn.toBasisAt_coe] using hmain

omit [SigmaCompactSpace M] in
theorem scalarRmRicciTraceInFrame_of_rm04_first_trace_regular
    [DecidableEq Idx]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {u : Set M}
    (S : SolutionOn (I := I) (M := M) D)
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (hcover : forall x : M, x ∈ u)
    (hTrace : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      (x : M),
      DifferentialGeometry.Geometry.Curvature.RicciRealizesRm04FirstTraceAt (I := I)
        (S.ricci (t : Real) x) (Rm04 (t : Real) x)
        (gInv (t : Real) x)
        (hframe.toBasisAt (hcover x)))
    (hOutput : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      (x : M),
      DifferentialGeometry.Geometry.Curvature.Rm04OutputSkewAt (I := I) (Rm04 (t : Real) x))
    (hinv : InvMetricLocal (I := I) S gInv frame u)
    (hRicSym : RicciSymmetricInFrameOnRegular (I := I) S frame) :
    ScalarRmRicciTraceInFrame (I := I) S Rm04 gInv frame := by
  classical
  intro t x
  let basis := hframe.toBasisAt (hcover x)
  have hRicAt : forall i j : Idx,
      (S.ricci (t : Real) x) (DifferentialGeometry.Geometry.Curvature.vec2 (basis i) (basis j)) =
        (S.ricci (t : Real) x) (DifferentialGeometry.Geometry.Curvature.vec2 (basis j)
          (basis i)) := by
    intro i j
    simpa [basis, ricciCompInFrame, DifferentialGeometry.Geometry.Curvature.ricciComp,
      DifferentialGeometry.Geometry.Curvature.ricciComp, IsLocalFrameOn.toBasisAt_coe] using
      hRicSym t x i j
  have hinvAt :
      MetricInverseInBasis
        (I := I) (M := M) (S.family.metric (t : Real)) x
        basis (fun i j : Idx => gInv (t : Real) x i j) :=
    scalar_metricInverseInBasis_of_solution_frame
      (I := I) S gInv frame hframe hinv (t : Real)
      (hcover x)
  have hmain :=
    DifferentialGeometry.Geometry.Curvature.metricTrace_rm04RicciContractionAt_eq_neg_inner
      (I := I) basis (Rm04 (t : Real) x) (gInv (t : Real) x)
      (S.ricci (t : Real) x) (hTrace t x) (hOutput t x)
  simpa [basis, DifferentialGeometry.Geometry.Curvature.rm04RicciContractionAt,
    DifferentialGeometry.Geometry.Curvature.raised02CompAt,
    rmRicciContractionCompInFrame, raisedRicciCompInFrame,
    ricciNormSqInFrame, DifferentialGeometry.Geometry.Curvature.rm04Comp,
      DifferentialGeometry.Geometry.Curvature.rm04Comp,
    ricciCompInFrame, DifferentialGeometry.Geometry.Curvature.ricciComp,
      DifferentialGeometry.Geometry.Curvature.ricciComp,
    IsLocalFrameOn.toBasisAt_coe] using hmain

omit [SigmaCompactSpace M] [T2Space M] in
theorem scalarTrace_inverseMetricEvolutionTerm_eq_two_ricciNormSq
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (t : Real) (x : M) :
    (∑ i : Idx, ∑ j : Idx,
      inverseMetricEvolutionRHSInFrame (I := I) S gInv frame t x i j *
        ricciCompInFrame (I := I) S frame t x i j) =
      2 * ricciNormSqInFrame (I := I) S gInv frame t x := by
  unfold inverseMetricEvolutionRHSInFrame ricciNormSqInFrame
  calc
    (∑ i : Idx, ∑ j : Idx,
      2 * raisedRicciCompInFrame (I := I) S gInv frame t x i j *
        ricciCompInFrame (I := I) S frame t x i j)
        =
      ∑ i : Idx, ∑ j : Idx,
        2 * (ricciCompInFrame (I := I) S frame t x i j *
          raisedRicciCompInFrame (I := I) S gInv frame t x i j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
    _ =
      2 * (∑ i : Idx, ∑ j : Idx,
        ricciCompInFrame (I := I) S frame t x i j *
          raisedRicciCompInFrame (I := I) S gInv frame t x i j) := by
          simp [Finset.mul_sum]

omit [SigmaCompactSpace M] [T2Space M] in
theorem scalarTrace_ricciQuadraticTerm_eq_ricciNormSq_of_symm
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hInvSym : forall t x i j, gInv t x i j = gInv t x j i)
    (hRicSym : ∀ t x i j,
      ricciCompInFrame (I := I) S frame t x i j =
        ricciCompInFrame (I := I) S frame t x j i)
    (t : Real) (x : M) :
    (∑ i : Idx, ∑ j : Idx,
      gInv t x i j *
        ricciQuadraticCompInFrame (I := I) S gInv frame t x i j) =
      ricciNormSqInFrame (I := I) S gInv frame t x := by
  classical
  unfold ricciQuadraticCompInFrame ricciOneUpCompInFrame
    ricciNormSqInFrame DifferentialGeometry.Geometry.Curvature.ricciNormSqInFrame
    DifferentialGeometry.Geometry.Curvature.raisedRicciComponentsInFrame ricciTwoTensorField
  calc
    (∑ i : Idx, ∑ j : Idx,
      gInv t x i j *
        (∑ k : Idx,
          (∑ a : Idx,
            gInv t x k a * ricciCompInFrame (I := I) S frame t x i a) *
          ricciCompInFrame (I := I) S frame t x k j))
        =
      ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ a : Idx,
        gInv t x i j * gInv t x k a *
          ricciCompInFrame (I := I) S frame t x i a *
          ricciCompInFrame (I := I) S frame t x k j := by
          simp [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ =
      ∑ i : Idx, ∑ a : Idx, ∑ j : Idx, ∑ k : Idx,
        gInv t x i j * gInv t x k a *
          ricciCompInFrame (I := I) S frame t x i a *
          ricciCompInFrame (I := I) S frame t x k j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          calc
            (∑ j : Idx, ∑ k : Idx, ∑ a : Idx,
              gInv t x i j * gInv t x k a *
                ricciCompInFrame (I := I) S frame t x i a *
                ricciCompInFrame (I := I) S frame t x k j)
                =
              ∑ j : Idx, ∑ a : Idx, ∑ k : Idx,
                gInv t x i j * gInv t x k a *
                  ricciCompInFrame (I := I) S frame t x i a *
                  ricciCompInFrame (I := I) S frame t x k j := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [Finset.sum_comm]
            _ =
              ∑ a : Idx, ∑ j : Idx, ∑ k : Idx,
                gInv t x i j * gInv t x k a *
                  ricciCompInFrame (I := I) S frame t x i a *
                  ricciCompInFrame (I := I) S frame t x k j := by
                  rw [Finset.sum_comm]
    _ =
      ∑ i : Idx, ∑ a : Idx, ∑ j : Idx, ∑ k : Idx,
        ricciCompInFrame (I := I) S frame t x i a *
          gInv t x i j * gInv t x a k *
          ricciCompInFrame (I := I) S frame t x j k := by
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_congr rfl fun a _ => ?_
          refine Finset.sum_congr rfl fun j _ => ?_
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hInvSym t x k a, hRicSym t x k j]
          ring
    _ =
      ∑ i : Idx, ∑ a : Idx,
        ricciCompInFrame (I := I) S frame t x i a *
          (∑ j : Idx, ∑ k : Idx,
            gInv t x i j * gInv t x a k *
              ricciCompInFrame (I := I) S frame t x j k) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_congr rfl fun a _ => ?_
          simp [Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]

omit [SigmaCompactSpace M] [T2Space M] in
theorem scalarTrace_ricciQuadraticTerm_eq_ricciNormSq_at
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (t : Real) (x : M)
    (hInvSym : forall i j, gInv t x i j = gInv t x j i)
    (hRicSym : ∀ i j,
      ricciCompInFrame (I := I) S frame t x i j =
        ricciCompInFrame (I := I) S frame t x j i) :
    (∑ i : Idx, ∑ j : Idx,
      gInv t x i j *
        ricciQuadraticCompInFrame (I := I) S gInv frame t x i j) =
      ricciNormSqInFrame (I := I) S gInv frame t x := by
  classical
  unfold ricciQuadraticCompInFrame ricciOneUpCompInFrame
    ricciNormSqInFrame DifferentialGeometry.Geometry.Curvature.ricciNormSqInFrame
    DifferentialGeometry.Geometry.Curvature.raisedRicciComponentsInFrame ricciTwoTensorField
  calc
    (∑ i : Idx, ∑ j : Idx,
      gInv t x i j *
        (∑ k : Idx,
          (∑ a : Idx,
            gInv t x k a * ricciCompInFrame (I := I) S frame t x i a) *
          ricciCompInFrame (I := I) S frame t x k j))
        =
      ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ a : Idx,
        gInv t x i j * gInv t x k a *
          ricciCompInFrame (I := I) S frame t x i a *
          ricciCompInFrame (I := I) S frame t x k j := by
          simp [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ =
      ∑ i : Idx, ∑ a : Idx, ∑ j : Idx, ∑ k : Idx,
        gInv t x i j * gInv t x k a *
          ricciCompInFrame (I := I) S frame t x i a *
          ricciCompInFrame (I := I) S frame t x k j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          calc
            (∑ j : Idx, ∑ k : Idx, ∑ a : Idx,
              gInv t x i j * gInv t x k a *
                ricciCompInFrame (I := I) S frame t x i a *
                ricciCompInFrame (I := I) S frame t x k j)
                =
              ∑ j : Idx, ∑ a : Idx, ∑ k : Idx,
                gInv t x i j * gInv t x k a *
                  ricciCompInFrame (I := I) S frame t x i a *
                  ricciCompInFrame (I := I) S frame t x k j := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [Finset.sum_comm]
            _ =
              ∑ a : Idx, ∑ j : Idx, ∑ k : Idx,
                gInv t x i j * gInv t x k a *
                  ricciCompInFrame (I := I) S frame t x i a *
                  ricciCompInFrame (I := I) S frame t x k j := by
                  rw [Finset.sum_comm]
    _ =
      ∑ i : Idx, ∑ a : Idx, ∑ j : Idx, ∑ k : Idx,
        ricciCompInFrame (I := I) S frame t x i a *
          gInv t x i j * gInv t x a k *
          ricciCompInFrame (I := I) S frame t x j k := by
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_congr rfl fun a _ => ?_
          refine Finset.sum_congr rfl fun j _ => ?_
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hInvSym k a, hRicSym k j]
          ring
    _ =
      ∑ i : Idx, ∑ a : Idx,
        ricciCompInFrame (I := I) S frame t x i a *
          (∑ j : Idx, ∑ k : Idx,
            gInv t x i j * gInv t x a k *
              ricciCompInFrame (I := I) S frame t x j k) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_congr rfl fun a _ => ?_
          simp [Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]

omit [SigmaCompactSpace M] [T2Space M] in
theorem scalarTraceDerivRHSInFrame_eq_scalarEvolutionRHS
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (roughLapRic : Real -> M -> Idx -> Idx -> Real)
    (scalarLap : Real -> M -> Real)
    (h_lap : ScalarLaplacianTraceInFrame (M := M) gInv roughLapRic scalarLap)
    (hInvSym : forall t x i j, gInv t x i j = gInv t x j i)
    (hRicSym : ∀ t x i j,
      ricciCompInFrame (I := I) S frame t x i j =
        ricciCompInFrame (I := I) S frame t x j i)
    (hRmTrace : ScalarRmRicciTraceInFrame (I := I) S Rm04 gInv frame)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M) :
    scalarTraceDerivRHSInFrame (I := I) S Rm04 gInv frame roughLapRic
        (t : Real) x =
      scalarLap (t : Real) x +
        2 * ricciNormSqInFrame (I := I) S gInv frame (t : Real) x := by
  have hdt :=
    scalarTrace_inverseMetricEvolutionTerm_eq_two_ricciNormSq
      (I := I) S gInv frame (t : Real) x
  have hrm := hRmTrace t x
  have hquad :=
    scalarTrace_ricciQuadraticTerm_eq_ricciNormSq_of_symm
      (I := I) S gInv frame hInvSym hRicSym (t : Real) x
  unfold scalarTraceDerivRHSInFrame
  rw [h_lap (t : Real) x]
  have hsplit :
      (∑ i : Idx, ∑ j : Idx,
        (inverseMetricEvolutionRHSInFrame (I := I) S gInv frame (t : Real) x i j *
            ricciCompInFrame (I := I) S frame (t : Real) x i j +
          gInv (t : Real) x i j *
            ricciEvolutionRHSInFrame (I := I) S Rm04 gInv frame roughLapRic
              (t : Real) x i j)) =
        (∑ i : Idx, ∑ j : Idx,
          inverseMetricEvolutionRHSInFrame (I := I) S gInv frame (t : Real) x i j *
            ricciCompInFrame (I := I) S frame (t : Real) x i j) +
        (∑ i : Idx, ∑ j : Idx,
          gInv (t : Real) x i j * roughLapRic (t : Real) x i j) -
        2 * (∑ i : Idx, ∑ j : Idx,
          gInv (t : Real) x i j *
            rmRicciContractionCompInFrame (I := I) S Rm04 gInv frame
              (t : Real) x i j) -
        2 * (∑ i : Idx, ∑ j : Idx,
          gInv (t : Real) x i j *
            ricciQuadraticCompInFrame (I := I) S gInv frame (t : Real) x i j) := by
    simp [ricciEvolutionRHSInFrame, sub_eq_add_neg, mul_add,
      Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.mul_sum,
      Finset.sum_mul]
    ring_nf
  rw [hsplit, hdt, hrm, hquad]
  ring

omit [SigmaCompactSpace M] [T2Space M] in
theorem scalarTraceDerivRHSInFrame_eq_scalarEvolutionRHS_regular
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (roughLapRic : Real -> M -> Idx -> Idx -> Real)
    (scalarLap : Real -> M -> Real)
    (h_lap : ScalarLaplacianTraceInFrame (M := M) gInv roughLapRic scalarLap)
    (hInvSym : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      x i j,
      gInv (t : Real) x i j = gInv (t : Real) x j i)
    (hRicSym : RicciSymmetricInFrameOnRegular (I := I) S frame)
    (hRmTrace : ScalarRmRicciTraceInFrame (I := I) S Rm04 gInv frame)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M) :
    scalarTraceDerivRHSInFrame (I := I) S Rm04 gInv frame roughLapRic
        (t : Real) x =
      scalarLap (t : Real) x +
        2 * ricciNormSqInFrame (I := I) S gInv frame (t : Real) x := by
  have hdt :=
    scalarTrace_inverseMetricEvolutionTerm_eq_two_ricciNormSq
      (I := I) S gInv frame (t : Real) x
  have hrm := hRmTrace t x
  have hquad :=
    scalarTrace_ricciQuadraticTerm_eq_ricciNormSq_at
      (I := I) S gInv frame (t : Real) x (hInvSym t x) (hRicSym t x)
  unfold scalarTraceDerivRHSInFrame
  rw [h_lap (t : Real) x]
  have hsplit :
      (∑ i : Idx, ∑ j : Idx,
        (inverseMetricEvolutionRHSInFrame (I := I) S gInv frame (t : Real) x i j *
            ricciCompInFrame (I := I) S frame (t : Real) x i j +
          gInv (t : Real) x i j *
            ricciEvolutionRHSInFrame (I := I) S Rm04 gInv frame roughLapRic
              (t : Real) x i j)) =
        (∑ i : Idx, ∑ j : Idx,
          inverseMetricEvolutionRHSInFrame (I := I) S gInv frame (t : Real) x i j *
            ricciCompInFrame (I := I) S frame (t : Real) x i j) +
        (∑ i : Idx, ∑ j : Idx,
          gInv (t : Real) x i j * roughLapRic (t : Real) x i j) -
        2 * (∑ i : Idx, ∑ j : Idx,
          gInv (t : Real) x i j *
            rmRicciContractionCompInFrame (I := I) S Rm04 gInv frame
              (t : Real) x i j) -
        2 * (∑ i : Idx, ∑ j : Idx,
          gInv (t : Real) x i j *
            ricciQuadraticCompInFrame (I := I) S gInv frame (t : Real) x i j) := by
    simp [ricciEvolutionRHSInFrame, sub_eq_add_neg, mul_add,
      Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.mul_sum,
      Finset.sum_mul]
    ring_nf
  rw [hsplit, hdt, hrm, hquad]
  ring

end TraceRoute

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Scalar/RmTrace.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Scalar/EvolutionEquation.lean ======
section

open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

section TraceRoute

variable {Idx : Type*} [Fintype Idx]

omit [SigmaCompactSpace M] [T2Space M] in
theorem scalarTraceInFrame_hasDerivWithinAt
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (roughLapRic : Real -> M -> Idx -> Idx -> Real)
    (h_inv : InverseMetricEvolutionEquationInFrame (I := I) S gInv frame Set.univ)
    (h_ricci : RicciEvolutionEquationInFrame (I := I) S Rm04 gInv frame roughLapRic)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x : M) :
    HasDerivWithinAt
      (fun s : Real => scalarTraceInFrame (I := I) S gInv frame s x)
      (scalarTraceDerivRHSInFrame (I := I) S Rm04 gInv frame roughLapRic
        (t : Real) x)
      D.carrier
      (t : Real) := by
  simpa [scalarTraceInFrame, scalarTraceDerivRHSInFrame, Finset.sum_apply] using
    (HasDerivWithinAt.fun_sum
      (u := (Finset.univ : Finset Idx))
      (A := fun i s =>
        ∑ j : Idx,
          gInv s x i j * ricciCompInFrame (I := I) S frame s x i j)
      (A' := fun i =>
        ∑ j : Idx,
          (inverseMetricEvolutionRHSInFrame (I := I) S gInv frame
                (t : Real) x i j *
              ricciCompInFrame (I := I) S frame (t : Real) x i j +
            gInv (t : Real) x i j *
              ricciEvolutionRHSInFrame
                (I := I) S Rm04 gInv frame roughLapRic (t : Real) x i j))
      (s := D.carrier) (x := (t : Real))
      (fun i _hi =>
        by
          simpa [Finset.sum_apply] using
            (HasDerivWithinAt.fun_sum
              (u := (Finset.univ : Finset Idx))
              (A := fun j s =>
                gInv s x i j * ricciCompInFrame (I := I) S frame s x i j)
              (A' := fun j =>
                (inverseMetricEvolutionRHSInFrame (I := I) S gInv frame
                      (t : Real) x i j *
                    ricciCompInFrame (I := I) S frame (t : Real) x i j +
                  gInv (t : Real) x i j *
                    ricciEvolutionRHSInFrame
                      (I := I) S Rm04 gInv frame roughLapRic (t : Real) x i j))
              (s := D.carrier) (x := (t : Real))
              (fun j _hj =>
                by
                  have hInv := h_inv t x (by simp) i j
                  have hRic := h_ricci t x i j
                  exact hInv.mul hRic))))


omit [SigmaCompactSpace M] in
theorem scalarEvolutionEquationOn_of_ricciEvolution
    [DecidableEq Idx]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {u : Set M}
    (S : SolutionOn (I := I) (M := M) D)
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (roughLapRic : Real -> M -> Idx -> Idx -> Real)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (hcover : forall x : M, x ∈ u)
    (hTrace : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      (x : M),
      DifferentialGeometry.Geometry.Curvature.RicciRealizesRm04FirstTraceAt (I := I)
        (S.ricci (t : Real) x) (Rm04 (t : Real) x)
        (gInv (t : Real) x)
        (hframe.toBasisAt (hcover x)))
    (hOutput : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      (x : M),
      DifferentialGeometry.Geometry.Curvature.Rm04OutputSkewAt (I := I) (Rm04 (t : Real) x))
    (h_inv : InverseMetricEvolutionEquationInFrame (I := I) S gInv frame Set.univ)
    (h_ricci : RicciEvolutionEquationInFrame (I := I) S Rm04 gInv frame roughLapRic)
    (hinv : InvMetricLocal (I := I) S gInv frame u)
    (hRicSym : ∀ t x i j,
      ricciCompInFrame (I := I) S frame t x i j =
        ricciCompInFrame (I := I) S frame t x j i) :
    ScalarEvolutionEquationOn (D := D)
      (scalarTraceInFrame (I := I) S gInv frame)
      (scalarLaplacianTraceInFrame (M := M) gInv roughLapRic)
      (ricciNormSqInFrame (I := I) S gInv frame) := by
  intro t x
  have htrace :=
    scalarTraceInFrame_hasDerivWithinAt
      (I := I) S Rm04 gInv frame roughLapRic h_inv h_ricci t x
  have hRmTrace : ScalarRmRicciTraceInFrame (I := I) S Rm04 gInv frame :=
    scalarRmRicciTraceInFrame_of_rm04_first_trace
      (I := I) S Rm04 gInv frame hframe hcover hTrace hOutput hinv hRicSym
  have hInvSym : forall s y i j, gInv s y i j = gInv s y j i := by
    intro s y i j
    have hy : y ∈ u := hcover y
    have hinvAt :=
      scalar_metricInverseInBasis_of_solution_frame
        (I := I) S gInv frame hframe hinv s hy
    simpa using
      MetricInverseInBasis.symmetric (I := I) (M := M) (S.family.metric s) y
        (hframe.toBasisAt hy) (fun i j : Idx => gInv s y i j) hinvAt i j
  exact htrace.congr_deriv
    (scalarTraceDerivRHSInFrame_eq_scalarEvolutionRHS
      (I := I) S Rm04 gInv frame roughLapRic
      (scalarLaplacianTraceInFrame (M := M) gInv roughLapRic)
      (scalarLaplacianTraceInFrame_realizes (M := M) gInv roughLapRic)
      hInvSym hRicSym hRmTrace t x)

omit [SigmaCompactSpace M] in
theorem scalarEvolutionEquationOn_of_ricciEvolution_regular
    [DecidableEq Idx]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {u : Set M}
    (S : SolutionOn (I := I) (M := M) D)
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (roughLapRic : Real -> M -> Idx -> Idx -> Real)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (hcover : forall x : M, x ∈ u)
    (hTrace : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      (x : M),
      DifferentialGeometry.Geometry.Curvature.RicciRealizesRm04FirstTraceAt (I := I)
        (S.ricci (t : Real) x) (Rm04 (t : Real) x)
        (gInv (t : Real) x)
        (hframe.toBasisAt (hcover x)))
    (hOutput : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      (x : M),
      DifferentialGeometry.Geometry.Curvature.Rm04OutputSkewAt (I := I) (Rm04 (t : Real) x))
    (h_inv : InverseMetricEvolutionEquationInFrame (I := I) S gInv frame Set.univ)
    (h_ricci : RicciEvolutionEquationInFrame (I := I) S Rm04 gInv frame roughLapRic)
    (hinv : InvMetricLocal (I := I) S gInv frame u)
    (hRicSym : RicciSymmetricInFrameOnRegular (I := I) S frame) :
    ScalarEvolutionEquationOn (D := D)
      (scalarTraceInFrame (I := I) S gInv frame)
      (scalarLaplacianTraceInFrame (M := M) gInv roughLapRic)
      (ricciNormSqInFrame (I := I) S gInv frame) := by
  intro t x
  have htrace :=
    scalarTraceInFrame_hasDerivWithinAt
      (I := I) S Rm04 gInv frame roughLapRic h_inv h_ricci t x
  have hRmTrace : ScalarRmRicciTraceInFrame (I := I) S Rm04 gInv frame :=
    scalarRmRicciTraceInFrame_of_rm04_first_trace_regular
      (I := I) S Rm04 gInv frame hframe hcover hTrace hOutput hinv hRicSym
  have hInvSym : forall (τ : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime
    D) y i j,
      gInv (τ : Real) y i j = gInv (τ : Real) y j i := by
    intro τ y i j
    have hy : y ∈ u := hcover y
    have hinvAt :=
      scalar_metricInverseInBasis_of_solution_frame
        (I := I) S gInv frame hframe hinv (τ : Real) hy
    simpa using
      MetricInverseInBasis.symmetric (I := I) (M := M) (S.family.metric (τ : Real)) y
        (hframe.toBasisAt hy) (fun i j : Idx => gInv (τ : Real) y i j) hinvAt i j
  exact htrace.congr_deriv
    (scalarTraceDerivRHSInFrame_eq_scalarEvolutionRHS_regular
      (I := I) S Rm04 gInv frame roughLapRic
      (scalarLaplacianTraceInFrame (M := M) gInv roughLapRic)
      (scalarLaplacianTraceInFrame_realizes (M := M) gInv roughLapRic)
      hInvSym hRicSym hRmTrace t x)

omit [SigmaCompactSpace M] in
theorem scalarEvolutionEquationOn_of_ricciEvolution_lc
    [DecidableEq Idx]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {u : Set M}
    (S : SolutionOn (I := I) (M := M) D)
    (Rm13 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor13Section (I := I) (M := M))
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (roughLapRic : Real -> M -> Idx -> Idx -> Real)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (hcover : forall x : M, x ∈ u)
    (hTrace : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      (x : M),
      DifferentialGeometry.Geometry.Curvature.RicciRealizesRm04FirstTraceAt (I := I)
        (S.ricci (t : Real) x) (Rm04 (t : Real) x)
        (gInv (t : Real) x)
        (hframe.toBasisAt (hcover x)))
    (hRm13 : forall t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D,
      DifferentialGeometry.Geometry.Curvature.rm13RealizesConnection (I := I)
        (S.family.connection (t : Real)) (Rm13 (t : Real)))
    (hLower : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      (x : M),
      DifferentialGeometry.Geometry.Curvature.Rm04LowersRm13At (I := I)
        (S.family.metric (t : Real)) x
        (Rm13 (t : Real) x) (Rm04 (t : Real) x))
    (h_inv : InverseMetricEvolutionEquationInFrame (I := I) S gInv frame Set.univ)
    (h_ricci : RicciEvolutionEquationInFrame (I := I) S Rm04 gInv frame roughLapRic)
    (hinv : InvMetricLocal (I := I) S gInv frame u) :
    ScalarEvolutionEquationOn (D := D)
      (scalarTraceInFrame (I := I) S gInv frame)
      (scalarLaplacianTraceInFrame (M := M) gInv roughLapRic)
      (ricciNormSqInFrame (I := I) S gInv frame) := by
  have hOutput :=
    rm04OutputSkew_regular (I := I) S Rm13 Rm04 hRm13 hLower
  have hPair :=
    rm04PairSymm_regular (I := I) S Rm13 Rm04 hRm13 hLower
  have hInput :=
    rm04InputSkew_regular (I := I) S Rm13 Rm04 hRm13 hLower
  have hRicSym : RicciSymmetricInFrameOnRegular (I := I) S frame :=
    ricciSymm_regular (I := I) S Rm04 gInv frame hframe hcover hinv
      hTrace hPair hOutput hInput
  exact scalarEvolutionEquationOn_of_ricciEvolution_regular
    (I := I) S Rm04 gInv frame roughLapRic hframe hcover hTrace hOutput
    h_inv h_ricci hinv hRicSym


end TraceRoute

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Scalar/EvolutionEquation.lean ======
