-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Connection/Evolution.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Ricci/Derivation/Trace.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Ricci/Derivation/ChristoffelAlgebra.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Ricci/Derivation/ChristoffelCoordinates.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Connection.Christoffel
import Mathlib.Tactic.Ring
import Submission.DG.Geometry.Coordinates.Frame.Coordinate
import Submission.DG.Bundle.PartialMfderiv.Basic
import Submission.DG.Geometry.Coordinates.Calculus.FixedBaseDerivative
import Submission.DG.Geometry.Curvature.Riemann.Contractions
import Submission.DG.Geometry.Connection.LeviCivita.Curvature.Sections
import Submission.DG.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Connection/Evolution.lean ======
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
variable [IsManifold I 1 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

section Components

variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
variable {u : Set M}

omit [SigmaCompactSpace M] [T2Space M] in
theorem christoffelMetricVariationEquationInFrameOn_of_metricVariation
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (hu : IsOpen u)
    (pairDt metricCovDerivDt : Real -> M -> Idx -> Idx -> Idx -> Real)
    (hinv : InvMetricLocal (I := I) S gInv frame u)
    (hpair :
      ConnectionPairingDerivativeInFrameOnLocal
        (I := I) S frame u pairDt)
    (hvarDiff :
      VariableMetricConnectionDiffDerivativeInFrameOnLocal
        (I := I) S frame u pairDt)
    (hmetric :
      MetricCovDerivDerivativeComponentsInFrameOnLocal
        (I := I) S frame u metricCovDerivDt)
    (hunique : forall t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D,
      UniqueDiffWithinAt Real D.carrier (t : Real)) :
    ChristoffelMetricVariationEquationInFrameOn
      (I := I) S gInv frame hframe metricCovDerivDt :=
  christoffelVariationEquationInFrameOn_of_pairing_local
    (I := I) S gInv frame hframe
    (connectionVariationLoweredRHSFromMetricVariationInFrame metricCovDerivDt)
    hinv
    (connectionVariationPairing_of_metricVariation
      (I := I) S frame hframe hu pairDt metricCovDerivDt
      hpair hvarDiff hmetric hunique)

omit [SigmaCompactSpace M] [T2Space M] in
theorem christoffelEvolution_of_metricFrameTimeRegularity
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (gInvDt : Real -> M -> Idx -> Idx -> Real)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (hu : IsOpen u)
    (metricCovDerivDt nablaRic :
      Real -> M -> Idx -> Idx -> Idx -> Real)
    (hmetricFrame :
      MetricFrameTimeRegularityInFrameOnLocal
        (I := I) S gInv gInvDt frame u)
    (hmetric :
      MetricCovDerivDerivativeComponentsInFrameOnLocal
        (I := I) S frame u metricCovDerivDt)
    (hmetricRicci :
      MetricCovDerivDerivativeIsRicciFlowInFrame metricCovDerivDt nablaRic) :
    ChristoffelEvolutionEquationInFrameOn
      (I := I) S gInv frame hframe nablaRic := by
  intro t x hx i j k
  let gamma : Real -> Real := fun s =>
    DifferentialGeometry.Tensor.Coordinates.christoffelSymbolInFrame
      (S.family.connection s) frame hframe x i j k
  let gamma0 : Real := gamma (t : Real)
  let rhs : Real -> Real := fun s =>
    ∑ l : Idx, gInv s x k l *
      connectionDiffLoweredInFrame (I := I) S frame s (t : Real) s x i j l
  let target : Real :=
    ∑ l : Idx, gInv (t : Real) x k l *
      christoffelVariationLoweredRHSInFrame nablaRic (t : Real) x i j l
  have hDiff :
      VariableMetricConnectionDiffDerivativeInFrameOnLocal
        (I := I) S frame u (christoffelVariationLoweredRHSInFrame nablaRic) :=
    variableMetricConnectionDiffDerivative_of_metricCovDeriv
      (I := I) S frame hframe hu metricCovDerivDt nablaRic
      hmetric hmetricRicci
  have hRhs :
      HasDerivWithinAt rhs target D.carrier (t : Real) := by
    dsimp [rhs, target]
    simpa [Finset.sum_apply] using
      (HasDerivWithinAt.fun_sum
        (u := (Finset.univ : Finset Idx))
        (A := fun l s =>
          gInv s x k l *
            connectionDiffLoweredInFrame (I := I) S frame s (t : Real) s x i j l)
        (A' := fun l =>
          gInv (t : Real) x k l *
            christoffelVariationLoweredRHSInFrame nablaRic (t : Real) x i j l)
        (s := D.carrier) (x := (t : Real))
        (fun l _hl =>
          by
            have hprod :=
              (hmetricFrame.inverseMetricDerivative t x hx k l).mul
                (hDiff t x hx i j l)
            refine hprod.congr_deriv ?_
            simp))
  have hSub :
      HasDerivWithinAt
        (fun s : Real => gamma s - gamma0)
        target
        D.carrier
        (t : Real) := by
    refine hRhs.congr ?_ ?_
    · intro s _hs
      exact gammaSubLocal
        (I := I) S gInv frame hframe hmetricFrame.nondegenerateGram
        (t : Real) s hx i j k
    · exact gammaSubLocal
        (I := I) S gInv frame hframe hmetricFrame.nondegenerateGram
        (t : Real) (t : Real) hx i j k
  have hGammaPlus :
      HasDerivWithinAt
        (fun s : Real => (gamma s - gamma0) + gamma0)
        target
        D.carrier
        (t : Real) := by
    simpa using hSub.add_const gamma0
  have hGamma :
      HasDerivWithinAt gamma target D.carrier (t : Real) := by
    refine hGammaPlus.congr ?_ ?_
    · intro s _hs
      ring
    · ring
  simpa [gamma, target, christoffelEvolutionRHSInFrame] using hGamma

omit [SigmaCompactSpace M] [T2Space M] in
theorem gammaEvolutionOfInv
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (hu : IsOpen u)
    (metricCovDerivDt nablaRic :
      Real -> M -> Idx -> Idx -> Idx -> Real)
    (hinv : InvMetricLocal (I := I) S gInv frame u)
    (hinvEvolution : InverseMetricEvolutionEquationInFrame
      (I := I) S gInv frame u)
    (hmetric :
      MetricCovDerivDerivativeComponentsInFrameOnLocal
        (I := I) S frame u metricCovDerivDt)
    (hmetricRicci :
      MetricCovDerivDerivativeIsRicciFlowInFrame metricCovDerivDt nablaRic) :
    ChristoffelEvolutionEquationInFrameOn
      (I := I) S gInv frame hframe nablaRic := by
  intro t x hx i j k
  let gamma : Real -> Real := fun s =>
    DifferentialGeometry.Tensor.Coordinates.christoffelSymbolInFrame
      (S.family.connection s) frame hframe x i j k
  let gamma0 : Real := gamma (t : Real)
  let rhs : Real -> Real := fun s =>
    ∑ l : Idx, gInv s x k l *
      connectionDiffLoweredInFrame (I := I) S frame s (t : Real) s x i j l
  let target : Real :=
    ∑ l : Idx, gInv (t : Real) x k l *
      christoffelVariationLoweredRHSInFrame nablaRic (t : Real) x i j l
  have hDiff :
      VariableMetricConnectionDiffDerivativeInFrameOnLocal
        (I := I) S frame u (christoffelVariationLoweredRHSInFrame nablaRic) :=
    variableMetricConnectionDiffDerivative_of_metricCovDeriv
      (I := I) S frame hframe hu metricCovDerivDt nablaRic
      hmetric hmetricRicci
  have hRhs :
      HasDerivWithinAt rhs target D.carrier (t : Real) := by
    dsimp [rhs, target]
    simpa [Finset.sum_apply] using
      (HasDerivWithinAt.fun_sum
        (u := (Finset.univ : Finset Idx))
        (A := fun l s =>
          gInv s x k l *
            connectionDiffLoweredInFrame (I := I) S frame s (t : Real) s x i j l)
        (A' := fun l =>
          gInv (t : Real) x k l *
            christoffelVariationLoweredRHSInFrame nablaRic (t : Real) x i j l)
        (s := D.carrier) (x := (t : Real))
        (fun l _hl =>
          by
            have hprod :=
              (hinvEvolution t x hx k l).mul (hDiff t x hx i j l)
            refine hprod.congr_deriv ?_
            simp))
  have hSub :
      HasDerivWithinAt
        (fun s : Real => gamma s - gamma0)
        target
        D.carrier
        (t : Real) := by
    refine hRhs.congr ?_ ?_
    · intro s _hs
      exact gammaSubLocal
        (I := I) S gInv frame hframe hinv
        (t : Real) s hx i j k
    · exact gammaSubLocal
        (I := I) S gInv frame hframe hinv
        (t : Real) (t : Real) hx i j k
  have hGammaPlus :
      HasDerivWithinAt
        (fun s : Real => (gamma s - gamma0) + gamma0)
        target
        D.carrier
        (t : Real) := by
    simpa using hSub.add_const gamma0
  have hGamma :
      HasDerivWithinAt gamma target D.carrier (t : Real) := by
    refine hGammaPlus.congr ?_ ?_
    · intro s _hs
      ring
    · ring
  simpa [gamma, target, christoffelEvolutionRHSInFrame] using hGamma

omit [SigmaCompactSpace M] [T2Space M] in
theorem gammaEvolutionLocal
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (hu : IsOpen u)
    (metricCovDerivDt nablaRic :
      Real -> M -> Idx -> Idx -> Idx -> Real)
    (hinv : InvMetricLocal (I := I) S gInv frame u)
    (hinvEvolution : InverseMetricEvolutionEquationInFrame
      (I := I) S gInv frame u)
    (hmetric :
      MetricCovDerivDerivativeComponentsInFrameOnLocal
        (I := I) S frame u metricCovDerivDt)
    (hmetricRicci :
      MetricCovDerivDerivativeIsRicciFlowInFrame metricCovDerivDt nablaRic) :
    ChristoffelEvolutionEquationInFrameOn
      (I := I) S gInv frame hframe nablaRic := by
  intro t x hx i j k
  let gamma : Real -> Real := fun s =>
    DifferentialGeometry.Tensor.Coordinates.christoffelSymbolInFrame
      (S.family.connection s) frame hframe x i j k
  let gamma0 : Real := gamma (t : Real)
  let rhs : Real -> Real := fun s =>
    ∑ l : Idx, gInv s x k l *
      connectionDiffLoweredInFrame (I := I) S frame s (t : Real) s x i j l
  let target : Real :=
    ∑ l : Idx, gInv (t : Real) x k l *
      christoffelVariationLoweredRHSInFrame nablaRic (t : Real) x i j l
  have hDiff :
      VariableMetricConnectionDiffDerivativeInFrameOnLocal
        (I := I) S frame u (christoffelVariationLoweredRHSInFrame nablaRic) :=
    variableMetricConnectionDiffDerivative_of_metricCovDeriv
      (I := I) S frame hframe hu metricCovDerivDt nablaRic
      hmetric hmetricRicci
  have hRhs :
      HasDerivWithinAt rhs target D.carrier (t : Real) := by
    dsimp [rhs, target]
    simpa [Finset.sum_apply] using
      (HasDerivWithinAt.fun_sum
        (u := (Finset.univ : Finset Idx))
        (A := fun l s =>
          gInv s x k l *
            connectionDiffLoweredInFrame (I := I) S frame s (t : Real) s x i j l)
        (A' := fun l =>
          gInv (t : Real) x k l *
            christoffelVariationLoweredRHSInFrame nablaRic (t : Real) x i j l)
        (s := D.carrier) (x := (t : Real))
        (fun l _hl =>
          by
            have hprod :=
              (hinvEvolution t x hx k l).mul (hDiff t x hx i j l)
            refine hprod.congr_deriv ?_
            simp))
  have hSub :
      HasDerivWithinAt
        (fun s : Real => gamma s - gamma0)
        target
        D.carrier
        (t : Real) := by
    refine hRhs.congr ?_ ?_
    · intro s _hs
      exact gammaSubLocal
        (I := I) S gInv frame hframe hinv
        (t : Real) s hx i j k
    · exact gammaSubLocal
        (I := I) S gInv frame hframe hinv
        (t : Real) (t : Real) hx i j k
  have hGammaPlus :
      HasDerivWithinAt
        (fun s : Real => (gamma s - gamma0) + gamma0)
        target
        D.carrier
        (t : Real) := by
    simpa using hSub.add_const gamma0
  have hGamma :
      HasDerivWithinAt gamma target D.carrier (t : Real) := by
    refine hGammaPlus.congr ?_ ?_
    · intro s _hs
      ring
    · ring
  simpa [gamma, target, christoffelEvolutionRHSInFrame] using hGamma

omit [SigmaCompactSpace M] in
theorem christoffelEvolution_of_spacetimeSmoothMetric
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (gInvDt : Real -> M -> Idx -> Idx -> Real)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (hu : IsOpen u)
    (nablaRic : Real -> M -> Idx -> Idx -> Idx -> Real)
    (hreg :
      MetricFrameSpacetimeRegularityInFrameOnLocal
        (I := I) S gInv gInvDt frame u)
    (hnabla :
      NablaRicciComponentsByConnectionInFrameOn
        (I := I) S frame u nablaRic) :
    ChristoffelEvolutionEquationInFrameOn
      (I := I) S gInv frame hframe nablaRic :=
  christoffelEvolution_of_metricFrameTimeRegularity
    (I := I) S gInv gInvDt frame hframe hu
    (fun t x d a b => (-2 : Real) * nablaRic t x d a b)
    nablaRic
    hreg.toMetricFrameTimeRegularityInFrameOnLocal
    (metricCovDerivDerivativeComponents_of_ricciFlow
      (I := I) S hS gInv gInvDt frame hreg nablaRic hnabla)
    (metricCovDerivDerivativeIsRicciFlowInFrame_neg_two
      (M := M) (Idx := Idx) nablaRic)

omit [SigmaCompactSpace M] in
theorem evolution_christoffel_inFrame
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (gInvDt : Real -> M -> Idx -> Idx -> Real)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (hu : IsOpen u)
    (nablaRic : Real -> M -> Idx -> Idx -> Idx -> Real)
    (hreg :
      MetricFrameSpacetimeRegularityInFrameOnLocal
        (I := I) S gInv gInvDt frame u)
    (hnabla :
      NablaRicciComponentsByConnectionInFrameOn
        (I := I) S frame u nablaRic)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M)
      (hx : x ∈ u)
    (i j k : Idx) :
    HasDerivWithinAt
      (fun s : Real =>
        DifferentialGeometry.Tensor.Coordinates.christoffelSymbolInFrame
          (S.family.connection s) frame hframe x i j k)
      (DifferentialGeometry.Tensor.Coordinates.ricciFlowChristoffelEvolutionRHSInFrame
        (nablaRicLastRaisedInFrame (M := M) gInv nablaRic)
        (nablaRicDirectionRaisedInFrame (M := M) gInv nablaRic)
        (t : Real) x i j k)
      D.carrier
      (t : Real) := by
  have hEvolution :
      ChristoffelEvolutionEquationInFrameOn
        (I := I) S gInv frame hframe nablaRic :=
    christoffelEvolution_of_spacetimeSmoothMetric
      (I := I) S hS gInv gInvDt frame hframe hu nablaRic hreg hnabla
  exact (hEvolution t x hx i j k).congr_deriv
    (christoffelEvolutionRHSInFrame_eq_coordinates_rhs
      (M := M) gInv nablaRic (t : Real) x i j k)

omit [SigmaCompactSpace M] [T2Space M] in
theorem christoffelEvolution_of_ricciFlowMetricVariation
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (hu : IsOpen u)
    (pairDt metricCovDerivDt nablaRic :
      Real -> M -> Idx -> Idx -> Idx -> Real)
    (hinv : InvMetricLocal (I := I) S gInv frame u)
    (hpair :
      ConnectionPairingDerivativeInFrameOnLocal
        (I := I) S frame u pairDt)
    (hvarDiff :
      VariableMetricConnectionDiffDerivativeInFrameOnLocal
        (I := I) S frame u pairDt)
    (hmetric :
      MetricCovDerivDerivativeComponentsInFrameOnLocal
        (I := I) S frame u metricCovDerivDt)
    (hmetricRicci :
      MetricCovDerivDerivativeIsRicciFlowInFrame metricCovDerivDt nablaRic)
    (hunique : forall t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D,
      UniqueDiffWithinAt Real D.carrier (t : Real)) :
    ChristoffelEvolutionEquationInFrameOn
      (I := I) S gInv frame hframe nablaRic :=
  christoffelEvolutionEquationInFrameOn_of_pairing_local
    (I := I) S gInv frame hframe nablaRic hinv
    (connectionVariationPairing_of_ricciFlow
      (I := I) S frame hframe hu pairDt metricCovDerivDt nablaRic
      hpair hvarDiff hmetric hmetricRicci hunique)

omit [SigmaCompactSpace M] [T2Space M] in
theorem christoffelEvolution_of_koszul
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (pairDt nablaRic : Real -> M -> Idx -> Idx -> Idx -> Real)
    (hinv : InvMetricLocal (I := I) S gInv frame u)
    (hdt : ConnectionPairingDerivativeInFrameOn (I := I) S frame pairDt)
    (hkoszul : KoszulConnectionVariationInFrame (M := M) pairDt nablaRic) :
    ChristoffelEvolutionEquationInFrameOn
      (I := I) S gInv frame hframe nablaRic :=
  christoffelEvolutionEquationInFrameOn_of_pairing
    (I := I) S gInv frame hframe nablaRic hinv
    (connectionVariationPairing_of_koszul
      (I := I) S frame pairDt nablaRic hdt hkoszul)

end Components

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Connection/Evolution.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Ricci/Derivation/Trace.lean ======
section


open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

section Components

variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
variable {u : Set M}

def RicciTensorRealizesRm04TraceInFrameOn
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x) : Prop :=
  forall t : Real,
    DifferentialGeometry.Geometry.Curvature.ricciTensorRealizesRm04TraceInFrame
      (I := I) (S.ricci t) (Rm04 t) (gInv t) frame

def RicciTensorRealizesRm04FirstTraceInFrameOn
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x) : Prop :=
  forall t : Real,
    DifferentialGeometry.Geometry.Curvature.RicciTensorRealizesRm04FirstTraceInFrame
      (I := I) (S.ricci t) (Rm04 t) (gInv t) frame

def RicciTensorRealizesRm04FirstTraceInFrameOnRegular
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x) : Prop :=
  forall t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D,
    DifferentialGeometry.Geometry.Curvature.RicciTensorRealizesRm04FirstTraceInFrame
      (I := I) (S.ricci (t : Real)) (Rm04 (t : Real)) (gInv (t : Real)) frame

omit [DecidableEq Idx] in
omit [SigmaCompactSpace M] in
theorem ricciCompInFrame_eq_rm04_trace
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (htrace : RicciTensorRealizesRm04TraceInFrameOn
      (I := I) S Rm04 gInv frame)
    (t : Real) (x : M) (i j : Idx) :
    ricciCompInFrame (I := I) S frame t x i j =
      ∑ k : Idx, ∑ l : Idx,
        gInv t x k l *
          DifferentialGeometry.Geometry.Curvature.rm04Comp (I := I) (Rm04 t) frame x k i j l := by
  unfold ricciCompInFrame
  change (S.base.ricciAt t x)
    (DifferentialGeometry.Geometry.Curvature.vec2 (frame i x) (frame j x)) = _
  rw [← S.base.ricci_apply t x]
  exact DifferentialGeometry.Geometry.Curvature.ricciComp_eq_trace (I := I)
    (S.ricci t) (Rm04 t) (gInv t) frame (htrace t) x i j

omit [SigmaCompactSpace M] [T2Space M] in
private theorem metricInverseInBasis_of_solution_frame
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (hinv : InvMetricLocal (I := I) S gInv frame u)
    (t : Real) {x : M} (hx : x ∈ u) :
    Tensor0SBundle.MetricInverseInBasis
      (I := I) (M := M) (S.family.metric t) x
      (hframe.toBasisAt hx) (fun i j : Idx => gInv t x i j) := by
  intro i j
  constructor
  · simpa [metricCompInFrame, IsLocalFrameOn.toBasisAt_coe] using
      (hinv t x hx i j).1
  · simpa [metricCompInFrame, IsLocalFrameOn.toBasisAt_coe] using
      (hinv t x hx i j).2

omit [SigmaCompactSpace M] [T2Space M] in
theorem metricInverseInBasis_of_local
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (hinv : InvMetricLocal (I := I) S gInv frame u)
    (t : Real) {x : M} (hx : x ∈ u) :
    Tensor0SBundle.MetricInverseInBasis
      (I := I) (M := M) (S.family.metric t) x
      (hframe.toBasisAt hx) (fun i j : Idx => gInv t x i j) := by
  intro i j
  constructor
  · simpa [metricCompInFrame, IsLocalFrameOn.toBasisAt_coe] using
      (hinv t x hx i j).1
  · simpa [metricCompInFrame, IsLocalFrameOn.toBasisAt_coe] using
      (hinv t x hx i j).2

omit [SigmaCompactSpace M] in
theorem ricciTensorRealizesRm04FirstTraceInFrameOnRegular_of_rm13Trace
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {u : Set M}
    (S : SolutionOn (I := I) (M := M) D)
    (Rm13 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor13Section (I := I) (M := M))
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (hcover : forall x : M, x ∈ u)
    (hinv : InvMetricLocal (I := I) S gInv frame u)
    (hRicTrace13 : forall t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime
      D,
      DifferentialGeometry.Geometry.Curvature.ricciTensorRealizesRm13Trace (I := I)
        (S.ricci (t : Real)) (Rm13 (t : Real)))
    (hLower : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      (x : M),
      DifferentialGeometry.Geometry.Curvature.Rm04LowersRm13At (I := I)
        (S.family.metric (t : Real)) x
        (Rm13 (t : Real) x) (Rm04 (t : Real) x))
    :
    RicciTensorRealizesRm04FirstTraceInFrameOnRegular
      (I := I) S Rm04 gInv frame := by
  intro t x i j
  have hx : x ∈ u := hcover x
  have hinvAt :
      Tensor0SBundle.MetricInverseInBasis
        (I := I) (M := M) (S.family.metric (t : Real)) x
        (hframe.toBasisAt hx)
        (fun a b : Idx => gInv (t : Real) x a b) :=
    metricInverseInBasis_of_local
      (I := I) S gInv frame hframe hinv (t : Real) hx
  have hAt :=
    DifferentialGeometry.Geometry.Curvature.ricciFirstTraceAt_of_rm13_section
      (I := I) (S.family.metric (t : Real)) (hframe.toBasisAt hx)
      (fun a b : Idx => gInv (t : Real) x a b) hinvAt
      (S.ricci (t : Real)) (Rm13 (t : Real)) (Rm04 (t : Real))
      (hRicTrace13 t) (hLower t x)
  simpa [DifferentialGeometry.Geometry.Curvature.RicciTensorRealizesRm04FirstTraceInFrame,
    IsLocalFrameOn.toBasisAt_coe] using hAt i j

def ConnectionLocallySmoothOn
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  forall t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D,
    CovariantDerivative.ContMDiffCovariantDerivativeLocally
      (S.family.connection (t : Real)) (1 : WithTop ℕ∞)

omit [SigmaCompactSpace M] [T2Space M] in
theorem connSmoothOfSolution
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (s : Real) :
    CovariantDerivative.ContMDiffCovariantDerivativeLocally
      (S.family.connection s) (1 : WithTop ℕ∞) := by
  simpa [SolutionFamily.connection, metricCov] using
    DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally_one
      (I := I) (M := M) (S.base.metric s)

omit [SigmaCompactSpace M] [T2Space M] in
theorem connCurvOfSolution
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (x₀ : M) (s : Real) :
    DifferentialGeometry.Geometry.Curvature.ConnectionCurvatureCoordAt (I := I)
      (S.family.connection s) x₀ := by
  have htop :
      CovariantDerivative.ContMDiffCovariantDerivativeLocally
        (I := I) (E := E) (M := M) (S.family.connection s) ∞ := by
    simpa [SolutionFamily.connection, metricCov] using
      metricCov_smooth (I := I) (M := M) (S.base.metric s)
  exact DifferentialGeometry.Geometry.Curvature.connection_curvature_coord_of_christoffel
    (I := I) (S.family.connection s) htop x₀

omit [SigmaCompactSpace M] in
theorem rm13OfSolution
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (s : Real) :
    DifferentialGeometry.Geometry.Curvature.rm13RealizesConnection (I := I)
      (S.family.connection s) (S.base.rm13 s) := by
  have h := (metricCurvatureSections (I := I) (M := M) (S.base.metric s)).rm13Realizes
  change DifferentialGeometry.Geometry.Curvature.rm13RealizesConnection (I := I)
    (metricCov (I := I) (M := M) (S.base.metric s))
    (metricRm13 (I := I) (M := M) (S.base.metric s)) at h
  change DifferentialGeometry.Geometry.Curvature.rm13RealizesConnection (I := I)
    (metricCov (I := I) (M := M) (S.base.metric s))
    (metricRm13 (I := I) (M := M) (S.base.metric s))
  exact h

omit [SigmaCompactSpace M] in
theorem ricciTraceOfSolution
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (s : Real) :
    DifferentialGeometry.Geometry.Curvature.ricciTensorRealizesRm13Trace (I := I)
      (S.ricci s) (S.base.rm13 s) := by
  have h := (metricCurvatureSections (I := I) (M := M) (S.base.metric s)).ricciRealizes
  change DifferentialGeometry.Geometry.Curvature.ricciTensorRealizesRm13Trace (I := I)
    (metricRicci (I := I) (M := M) (S.base.metric s))
    (metricRm13 (I := I) (M := M) (S.base.metric s)) at h
  simpa only [SolutionOn.ricci_eq, SolutionFamily.ricci, SolutionFamily.rm13] using h

def RicciSymmetricInFrameOnRegular
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (frame : Idx -> (x : M) -> TangentSpace I x) : Prop :=
  forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) x i j,
    ricciCompInFrame (I := I) S frame (t : Real) x i j =
      ricciCompInFrame (I := I) S frame (t : Real) x j i

omit [SigmaCompactSpace M] [T2Space M] in
theorem lcAt_regular
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) :
    DifferentialGeometry.Geometry.Connection.IsLeviCivita (I := I)
      (S.family.connection (t : Real)) (S.family.metric (t : Real)) := by
  simpa [DifferentialGeometry.Geometry.Curvature.MetricConnectionFamilyOn.connectionAt,
    DifferentialGeometry.Geometry.Curvature.MetricConnectionFamilyOn.metricAt] using
    SolutionOn.leviCivita (I := I) S
      (DifferentialGeometry.Geometry.Curvature.RealTimeInterval.regularToFlow t)

omit [SigmaCompactSpace M] [T2Space M] in
private theorem rm04Realizes_regular
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (Rm13 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor13Section (I := I) (M := M))
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (hRm13 : forall t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D,
      DifferentialGeometry.Geometry.Curvature.rm13RealizesConnection (I := I)
        (S.family.connection (t : Real)) (Rm13 (t : Real)))
    (hLower : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      (x : M),
      DifferentialGeometry.Geometry.Curvature.Rm04LowersRm13At (I := I)
        (S.family.metric (t : Real)) x
        (Rm13 (t : Real) x) (Rm04 (t : Real) x))
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) :
    DifferentialGeometry.Geometry.Curvature.rm04RealizesConnection (I := I)
      (S.family.metric (t : Real))
      (S.family.connection (t : Real)) (Rm04 (t : Real)) :=
  DifferentialGeometry.Geometry.Curvature.rm04RealizesLower (I := I) (S.family.metric (t : Real))
    (S.family.connection (t : Real)) (Rm13 (t : Real)) (Rm04 (t : Real))
    (hRm13 t) (hLower t)

omit [SigmaCompactSpace M] in
theorem rm04OutputSkew_regular
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (Rm13 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor13Section (I := I) (M := M))
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (hRm13 : forall t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D,
      DifferentialGeometry.Geometry.Curvature.rm13RealizesConnection (I := I)
        (S.family.connection (t : Real)) (Rm13 (t : Real)))
    (hLower : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      (x : M),
      DifferentialGeometry.Geometry.Curvature.Rm04LowersRm13At (I := I)
        (S.family.metric (t : Real)) x
        (Rm13 (t : Real) x) (Rm04 (t : Real) x)) :
    forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M),
      DifferentialGeometry.Geometry.Curvature.Rm04OutputSkewAt (I := I) (Rm04 (t : Real) x) := by
  intro t x
  exact DifferentialGeometry.Geometry.Connection.rm04OutputSkew_ofMC
    (I := I) (S.family.metric (t : Real)) (S.family.connection (t : Real))
    (connSmoothOfSolution (I := I) S (t : Real))
    (DifferentialGeometry.Geometry.Connection.metricCompatible_of_isLeviCivita
      (I := I) (lcAt_regular (I := I) S t))
    (Rm04 (t : Real))
    (rm04Realizes_regular (I := I) S Rm13 Rm04 hRm13 hLower t)

omit [SigmaCompactSpace M] in
theorem rm04FirstBianchi_regular
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (Rm13 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor13Section (I := I) (M := M))
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (hRm13 : forall t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D,
      DifferentialGeometry.Geometry.Curvature.rm13RealizesConnection (I := I)
        (S.family.connection (t : Real)) (Rm13 (t : Real)))
    (hLower : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      (x : M),
      DifferentialGeometry.Geometry.Curvature.Rm04LowersRm13At (I := I)
        (S.family.metric (t : Real)) x
        (Rm13 (t : Real) x) (Rm04 (t : Real) x)) :
    forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M),
      DifferentialGeometry.Geometry.Curvature.FirstBianchiAt (I := I) (Rm04 (t : Real) x) := by
  intro t x
  exact DifferentialGeometry.Geometry.Connection.firstBianchi_ofTF
    (I := I) (S.family.metric (t : Real)) (S.family.connection (t : Real))
    (connSmoothOfSolution (I := I) S (t : Real))
    (DifferentialGeometry.Geometry.Connection.torsionFree_of_isLeviCivita
      (I := I) (lcAt_regular (I := I) S t))
    (Rm04 (t : Real))
    (rm04Realizes_regular (I := I) S Rm13 Rm04 hRm13 hLower t)

omit [SigmaCompactSpace M] in
theorem rm04PairSymm_regular
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (Rm13 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor13Section (I := I) (M := M))
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (hRm13 : forall t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D,
      DifferentialGeometry.Geometry.Curvature.rm13RealizesConnection (I := I)
        (S.family.connection (t : Real)) (Rm13 (t : Real)))
    (hLower : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      (x : M),
      DifferentialGeometry.Geometry.Curvature.Rm04LowersRm13At (I := I)
        (S.family.metric (t : Real)) x
        (Rm13 (t : Real) x) (Rm04 (t : Real) x)) :
    forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M),
      forall W X Y Z : TangentSpace I x,
        Rm04 (t : Real) x (DifferentialGeometry.Geometry.Curvature.vec4 W X Y Z) =
          Rm04 (t : Real) x (DifferentialGeometry.Geometry.Curvature.vec4 Y Z W X) := by
  intro t x
  exact DifferentialGeometry.Geometry.Connection.rm04PairSymm_ofLC
    (I := I) (S.family.metric (t : Real)) (S.family.connection (t : Real))
    (connSmoothOfSolution (I := I) S (t : Real))
    (lcAt_regular (I := I) S t) (Rm04 (t : Real))
    (rm04Realizes_regular (I := I) S Rm13 Rm04 hRm13 hLower t)

omit [SigmaCompactSpace M] in
theorem rm04InputSkew_regular_first_two
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (Rm13 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor13Section (I := I) (M := M))
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (hRm13 : forall t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D,
      DifferentialGeometry.Geometry.Curvature.rm13RealizesConnection (I := I)
        (S.family.connection (t : Real)) (Rm13 (t : Real)))
    (hLower : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      (x : M),
      DifferentialGeometry.Geometry.Curvature.Rm04LowersRm13At (I := I)
        (S.family.metric (t : Real)) x
        (Rm13 (t : Real) x) (Rm04 (t : Real) x)) :
    forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M),
      forall X Y Z W : TangentSpace I x,
        Rm04 (t : Real) x (DifferentialGeometry.Geometry.Curvature.vec4 Y X Z W) =
          -Rm04 (t : Real) x (DifferentialGeometry.Geometry.Curvature.vec4 X Y Z W) := by
  intro t x
  exact DifferentialGeometry.Geometry.Connection.rm04InputSkew_ofRealizes
    (I := I) (S.family.metric (t : Real)) (S.family.connection (t : Real))
    (Rm04 (t : Real))
    (rm04Realizes_regular (I := I) S Rm13 Rm04 hRm13 hLower t)

omit [SigmaCompactSpace M] in
theorem rm04InputSkew_regular
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (Rm13 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor13Section (I := I) (M := M))
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (hRm13 : forall t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D,
      DifferentialGeometry.Geometry.Curvature.rm13RealizesConnection (I := I)
        (S.family.connection (t : Real)) (Rm13 (t : Real)))
    (hLower : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      (x : M),
      DifferentialGeometry.Geometry.Curvature.Rm04LowersRm13At (I := I)
        (S.family.metric (t : Real)) x
        (Rm13 (t : Real) x) (Rm04 (t : Real) x)) :
    forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M),
      forall X Y Z W : TangentSpace I x,
        Rm04 (t : Real) x (DifferentialGeometry.Geometry.Curvature.vec4 Y X Z W) =
          -Rm04 (t : Real) x (DifferentialGeometry.Geometry.Curvature.vec4 X Y Z W) :=
  rm04InputSkew_regular_first_two
    (I := I) S Rm13 Rm04 hRm13 hLower

omit [SigmaCompactSpace M] in
theorem ricciSymm_regular
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {u : Set M}
    (S : SolutionOn (I := I) (M := M) D)
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (hcover : forall x : M, x ∈ u)
    (hinv : InvMetricLocal (I := I) S gInv frame u)
    (hTrace : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      (x : M),
      DifferentialGeometry.Geometry.Curvature.RicciRealizesRm04FirstTraceAt (I := I)
        (S.ricci (t : Real) x) (Rm04 (t : Real) x)
        (gInv (t : Real) x)
        (hframe.toBasisAt (hcover x)))
    (hPair : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      (x : M),
      forall W X Y Z : TangentSpace I x,
        Rm04 (t : Real) x (DifferentialGeometry.Geometry.Curvature.vec4 W X Y Z) =
          Rm04 (t : Real) x (DifferentialGeometry.Geometry.Curvature.vec4 Y Z W X))
    (hOutput : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      (x : M),
      DifferentialGeometry.Geometry.Curvature.Rm04OutputSkewAt (I := I) (Rm04 (t : Real) x))
    (hInput : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      (x : M),
      forall X Y Z W : TangentSpace I x,
        Rm04 (t : Real) x (DifferentialGeometry.Geometry.Curvature.vec4 Y X Z W) =
          -Rm04 (t : Real) x (DifferentialGeometry.Geometry.Curvature.vec4 X Y Z W)) :
    RicciSymmetricInFrameOnRegular (I := I) S frame := by
  intro t x i j
  let basis := hframe.toBasisAt (hcover x)
  have hinvAt :
      Tensor0SBundle.MetricInverseInBasis
        (I := I) (M := M) (S.family.metric (t : Real)) x
        basis (fun a b : Idx => gInv (t : Real) x a b) :=
    metricInverseInBasis_of_local
      (I := I) S gInv frame hframe hinv (t : Real)
      (hcover x)
  have hsym :=
    DifferentialGeometry.Geometry.Curvature.ricciSymm_of_rm04 (I := I) basis
      (fun a b : Idx => gInv (t : Real) x a b)
      (S.ricci (t : Real) x) (Rm04 (t : Real) x)
      (hTrace t x) (hPair t x) (hOutput t x) (hInput t x)
      (Tensor0SBundle.MetricInverseInBasis.symmetric
        (I := I) (M := M) (S.family.metric (t : Real)) x basis
        (fun a b : Idx => gInv (t : Real) x a b) hinvAt)
      i j
  simpa [basis, ricciCompInFrame, DifferentialGeometry.Geometry.Curvature.ricciComp,
    DifferentialGeometry.Geometry.Curvature.ricciComp, IsLocalFrameOn.toBasisAt_coe] using hsym

def RiemannEvolutionEquationInFrameOn
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (rm04Dt : Real -> M -> Idx -> Idx -> Idx -> Idx -> Real) : Prop :=
  forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M)
    (a i j l : Idx),
    HasDerivWithinAt
      (fun s : Real => DifferentialGeometry.Geometry.Curvature.rm04Comp (I := I) (Rm04 s) frame x a
        i j l)
      (rm04Dt (t : Real) x a i j l)
      D.carrier
      (t : Real)

end Components

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Ricci/Derivation/Trace.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Ricci/Derivation/ChristoffelAlgebra.lean ======
section


open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

section Components

variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
variable {u : Set M}

def ricciVariationFromConnectionRHSInFrame
    (nablaGammaDt : Real -> M -> Idx -> Idx -> Idx -> Idx -> Real)
    (t : Real) (x : M) (i j : Idx) : Real :=
  (∑ k : Idx, nablaGammaDt t x k k i j) -
    (∑ k : Idx, nablaGammaDt t x i k k j)

def RicciVariationFormulaInFrameOn
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (nablaGammaDt : Real -> M -> Idx -> Idx -> Idx -> Idx -> Real) : Prop :=
  forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M)
    (i j : Idx),
    HasDerivWithinAt
      (fun s : Real => ricciCompInFrame (I := I) S frame s x i j)
      (ricciVariationFromConnectionRHSInFrame (M := M) nablaGammaDt
        (t : Real) x i j)
      D.carrier
      (t : Real)

def RicciVariationFormulaInFrameOnLocal
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (u : Set M)
    (nablaGammaDt : Real -> M -> Idx -> Idx -> Idx -> Idx -> Real) : Prop :=
  forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M), x ∈
    u ->
    forall i j : Idx,
      HasDerivWithinAt
        (fun s : Real => ricciCompInFrame (I := I) S frame s x i j)
        (ricciVariationFromConnectionRHSInFrame (M := M) nablaGammaDt
          (t : Real) x i j)
        D.carrier
        (t : Real)

def RicciEvolutionEquationInFrameOnLocal
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (u : Set M)
    (roughLapRic : Real -> M -> Idx -> Idx -> Real) : Prop :=
  forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M), x ∈
    u ->
    forall i j : Idx,
      HasDerivWithinAt
        (fun s : Real => ricciCompInFrame (I := I) S frame s x i j)
        (ricciEvolutionRHSInFrame (I := I) S Rm04 gInv frame roughLapRic
          (t : Real) x i j)
        D.carrier
        (t : Real)

omit [DecidableEq Idx] in
omit [SigmaCompactSpace M] [T2Space M] in
theorem ricciVariationFormulaInFrameOn_of_local_cover
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {u : Set M}
    (S : SolutionOn (I := I) (M := M) D)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (nablaGammaDt : Real -> M -> Idx -> Idx -> Idx -> Idx -> Real)
    (hcover : forall x : M, x ∈ u)
    (hlocal : RicciVariationFormulaInFrameOnLocal
      (I := I) S frame u nablaGammaDt) :
    RicciVariationFormulaInFrameOn (I := I) S frame nablaGammaDt := by
  intro t x i j
  exact hlocal t x (hcover x) i j

def nablaGammaDtFromNabla2RicInFrame
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (nabla2Ric : Real -> M -> Idx -> Idx -> Idx -> Idx -> Real)
    (t : Real) (x : M) (d k i j : Idx) : Real :=
  ∑ l : Idx,
    gInv t x k l *
      (-nabla2Ric t x d i j l -
        nabla2Ric t x d j i l +
        nabla2Ric t x d l i j)

section CoordinateConnectionVariation


section RaisedContractAlgebra

variable {ι : Type*} [Fintype ι]

def lowerRHS
    (N : ι -> ι -> ι -> Real) (i j l : ι) : Real :=
  -N i j l - N j i l + N l i j

def covD3
    (Γ : ι -> ι -> Real) (B dB : ι -> ι -> ι -> Real)
    (i j l : ι) : Real :=
  dB i j l -
    (∑ p : ι, Γ p i * B p j l) -
    (∑ p : ι, Γ p j * B i p l) -
    (∑ p : ι, Γ p l * B i j p)

def covDInv
    (Γ G dG : ι -> ι -> Real) (k l : ι) : Real :=
  dG k l +
    (∑ a : ι, Γ k a * G a l) +
    (∑ a : ι, Γ l a * G k a)

def covDChristoffelVariation
    (Γ : ι -> ι -> ι -> Real) (A : ι -> ι -> ι -> Real)
    (dA : ι -> ι -> ι -> ι -> Real)
    (dir k i j : ι) : Real :=
  dA dir i j k +
    (∑ a : ι, Γ dir a k * A i j a) -
    (∑ a : ι, Γ dir i a * A a j k) -
    (∑ a : ι, Γ dir j a * A i a k)

theorem christoffel_curv_variation_algebra
    (Γ : ι -> ι -> ι -> Real) (A : ι -> ι -> ι -> Real)
    (dA : ι -> ι -> ι -> ι -> Real)
    (hΓsymm : ∀ a b c : ι, Γ a b c = Γ b a c)
    (i k j m : ι) :
    dA i k j m - dA k i j m +
        (∑ a : ι, (A k j a * Γ i a m + Γ k j a * A i a m)) -
        (∑ a : ι, (A i j a * Γ k a m + Γ i j a * A k a m)) =
      covDChristoffelVariation Γ A dA i m k j -
        covDChristoffelVariation Γ A dA k m i j := by
  classical
  unfold covDChristoffelVariation
  have hmid :
      (∑ a : ι, Γ i k a * A a j m) =
        ∑ a : ι, Γ k i a * A a j m := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hΓsymm i k a]
  have hleft :
      (∑ a : ι, A k j a * Γ i a m) =
        ∑ a : ι, Γ i a m * A k j a := by
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  have hright :
      (∑ a : ι, A i j a * Γ k a m) =
        ∑ a : ι, Γ k a m * A i j a := by
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hleft, hright, hmid]
  ring

private theorem sum_swap_inverse_metric_third_slot
    (Γ G : ι -> ι -> Real) (B : ι -> ι -> ι -> Real)
    (k i j : ι) :
    (∑ l : ι, (∑ a : ι, Γ l a * G k a) * B i j l) =
      ∑ l : ι, G k l * (∑ a : ι, Γ a l * B i j a) := by
  classical
  calc
    (∑ l : ι, (∑ a : ι, Γ l a * G k a) * B i j l)
        = ∑ l : ι, ∑ a : ι, (Γ l a * G k a) * B i j l := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.sum_mul]
    _ = ∑ a : ι, ∑ l : ι, (Γ l a * G k a) * B i j l := by
            rw [Finset.sum_comm]
    _ = ∑ l : ι, ∑ a : ι, (Γ a l * G k l) * B i j a := by
            rfl
    _ = ∑ l : ι, G k l * (∑ a : ι, Γ a l * B i j a) := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            ring

private theorem sum_upper_contract
    (Γ G : ι -> ι -> Real) (B : ι -> ι -> ι -> Real)
    (k i j : ι) :
    (∑ l : ι, (∑ a : ι, Γ k a * G a l) * B i j l) =
      ∑ a : ι, Γ k a * (∑ l : ι, G a l * B i j l) := by
  classical
  calc
    (∑ l : ι, (∑ a : ι, Γ k a * G a l) * B i j l)
        = ∑ l : ι, ∑ a : ι, (Γ k a * G a l) * B i j l := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.sum_mul]
    _ = ∑ a : ι, ∑ l : ι, (Γ k a * G a l) * B i j l := by
            rw [Finset.sum_comm]
    _ = ∑ a : ι, Γ k a * (∑ l : ι, G a l * B i j l) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => ?_
            ring

private theorem sum_lower_contract
    (Γ G : ι -> ι -> Real) (B : ι -> ι -> ι -> Real)
    (k j q : ι) :
    (∑ l : ι, G k l * (∑ a : ι, Γ a q * B a j l)) =
      ∑ a : ι, Γ a q * (∑ l : ι, G k l * B a j l) := by
  classical
  calc
    (∑ l : ι, G k l * (∑ a : ι, Γ a q * B a j l))
        = ∑ l : ι, ∑ a : ι, G k l * (Γ a q * B a j l) := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.mul_sum]
    _ = ∑ a : ι, ∑ l : ι, G k l * (Γ a q * B a j l) := by
            rw [Finset.sum_comm]
    _ = ∑ a : ι, Γ a q * (∑ l : ι, G k l * B a j l) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => ?_
            ring

private theorem raised_contract_covD_algebra
    (Γ G dG : ι -> ι -> Real) (B dB : ι -> ι -> ι -> Real)
    (k i j : ι) :
    (∑ l : ι, (dG k l * B i j l + G k l * dB i j l)) +
        (∑ a : ι, Γ k a * (∑ l : ι, G a l * B i j l)) -
        (∑ a : ι, Γ a i * (∑ l : ι, G k l * B a j l)) -
        (∑ a : ι, Γ a j * (∑ l : ι, G k l * B i a l)) =
      (∑ l : ι, covDInv Γ G dG k l * B i j l) +
        ∑ l : ι, G k l * covD3 Γ B dB i j l := by
  classical
  symm
  unfold covDInv covD3
  have hfirst :
      (∑ l : ι,
          (dG k l + (∑ a : ι, Γ k a * G a l) +
            (∑ a : ι, Γ l a * G k a)) * B i j l) =
        (∑ l : ι, dG k l * B i j l) +
          (∑ a : ι, Γ k a * (∑ l : ι, G a l * B i j l)) +
          (∑ l : ι, G k l * (∑ a : ι, Γ a l * B i j a)) := by
    calc
      (∑ l : ι,
          (dG k l + (∑ a : ι, Γ k a * G a l) +
            (∑ a : ι, Γ l a * G k a)) * B i j l)
          =
        (∑ l : ι, dG k l * B i j l) +
          (∑ l : ι, (∑ a : ι, Γ k a * G a l) * B i j l) +
          (∑ l : ι, (∑ a : ι, Γ l a * G k a) * B i j l) := by
            simp [add_mul, Finset.sum_add_distrib, add_assoc]
      _ =
        (∑ l : ι, dG k l * B i j l) +
          (∑ a : ι, Γ k a * (∑ l : ι, G a l * B i j l)) +
          (∑ l : ι, G k l * (∑ a : ι, Γ a l * B i j a)) := by
            rw [sum_upper_contract (Γ := Γ) (G := G) (B := B)
              (k := k) (i := i) (j := j)]
            rw [sum_swap_inverse_metric_third_slot (Γ := Γ) (G := G) (B := B)
              (k := k) (i := i) (j := j)]
  have hsecond :
      (∑ l : ι,
          G k l *
            (dB i j l - (∑ p : ι, Γ p i * B p j l) -
              (∑ p : ι, Γ p j * B i p l) -
              (∑ p : ι, Γ p l * B i j p))) =
        (∑ l : ι, G k l * dB i j l) -
          (∑ a : ι, Γ a i * (∑ l : ι, G k l * B a j l)) -
          (∑ a : ι, Γ a j * (∑ l : ι, G k l * B i a l)) -
          (∑ l : ι, G k l * (∑ a : ι, Γ a l * B i j a)) := by
    calc
      (∑ l : ι,
          G k l *
            (dB i j l - (∑ p : ι, Γ p i * B p j l) -
              (∑ p : ι, Γ p j * B i p l) -
              (∑ p : ι, Γ p l * B i j p)))
          =
        (∑ l : ι, G k l * dB i j l) -
          (∑ l : ι, G k l * (∑ p : ι, Γ p i * B p j l)) -
          (∑ l : ι, G k l * (∑ p : ι, Γ p j * B i p l)) -
          (∑ l : ι, G k l * (∑ p : ι, Γ p l * B i j p)) := by
            simp only [mul_sub]
            rw [Finset.sum_sub_distrib]
            rw [Finset.sum_sub_distrib]
            rw [Finset.sum_sub_distrib]
      _ =
        (∑ l : ι, G k l * dB i j l) -
          (∑ a : ι, Γ a i * (∑ l : ι, G k l * B a j l)) -
          (∑ a : ι, Γ a j * (∑ l : ι, G k l * B i a l)) -
          (∑ l : ι, G k l * (∑ a : ι, Γ a l * B i j a)) := by
            rw [sum_lower_contract (Γ := Γ) (G := G) (B := B)
              (k := k) (j := j) (q := i)]
            rw [sum_lower_contract (Γ := Γ) (G := G)
              (B := fun a q l => B q a l) (k := k) (j := i) (q := j)]
  rw [hfirst, hsecond]
  rw [Finset.sum_add_distrib]
  ring

theorem raised_contract_covD_of_inv_zero
    (Γ G dG : ι -> ι -> Real) (B dB : ι -> ι -> ι -> Real)
    (k i j : ι) (hzero : ∀ l : ι, covDInv Γ G dG k l = 0) :
    (∑ l : ι, (dG k l * B i j l + G k l * dB i j l)) +
        (∑ a : ι, Γ k a * (∑ l : ι, G a l * B i j l)) -
        (∑ a : ι, Γ a i * (∑ l : ι, G k l * B a j l)) -
        (∑ a : ι, Γ a j * (∑ l : ι, G k l * B i a l)) =
      ∑ l : ι, G k l * covD3 Γ B dB i j l := by
  rw [raised_contract_covD_algebra (Γ := Γ) (G := G) (dG := dG)
    (B := B) (dB := dB) (k := k) (i := i) (j := j)]
  simp [hzero]

theorem covD3_lowerRHS
    (Γ : ι -> ι -> Real) (N dN : ι -> ι -> ι -> Real)
    (i j l : ι) :
    covD3 Γ (lowerRHS N) (lowerRHS dN) i j l =
      -covD3 Γ N dN i j l -
        covD3 Γ N dN j i l +
        covD3 Γ N dN l i j := by
  classical
  unfold covD3 lowerRHS
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    mul_add, mul_sub, mul_neg]
  ring

private theorem trace13_connection_terms_cancel
    (Γ G : ι -> ι -> Real) (B : ι -> ι -> ι -> Real) (j : ι) :
    (∑ k : ι, ∑ a : ι, Γ k a * (∑ l : ι, G a l * B k j l)) =
      ∑ k : ι, ∑ a : ι, Γ a k * (∑ l : ι, G k l * B a j l) := by
  classical
  calc
    (∑ k : ι, ∑ a : ι, Γ k a * (∑ l : ι, G a l * B k j l))
        = ∑ a : ι, ∑ k : ι, Γ k a * (∑ l : ι, G a l * B k j l) := by
            rw [Finset.sum_comm]
    _ = ∑ k : ι, ∑ a : ι, Γ a k * (∑ l : ι, G k l * B a j l) := by
            rfl

private theorem trace23_connection_terms_cancel
    (Γ G : ι -> ι -> Real) (B : ι -> ι -> ι -> Real) (j : ι) :
    (∑ k : ι, ∑ a : ι, Γ k a * (∑ l : ι, G a l * B j k l)) =
      ∑ k : ι, ∑ a : ι, Γ a k * (∑ l : ι, G k l * B j a l) := by
  classical
  calc
    (∑ k : ι, ∑ a : ι, Γ k a * (∑ l : ι, G a l * B j k l))
        = ∑ a : ι, ∑ k : ι, Γ k a * (∑ l : ι, G a l * B j k l) := by
            rw [Finset.sum_comm]
    _ = ∑ k : ι, ∑ a : ι, Γ a k * (∑ l : ι, G k l * B j a l) := by
            rfl

private theorem trace13_lower_slot_sum
    (Γ G : ι -> ι -> Real) (B : ι -> ι -> ι -> Real) (j : ι) :
    (∑ a : ι, Γ a j * (∑ k : ι, ∑ l : ι, G k l * B k a l)) =
      ∑ k : ι, ∑ a : ι, Γ a j * (∑ l : ι, G k l * B k a l) := by
  classical
  calc
    (∑ a : ι, Γ a j * (∑ k : ι, ∑ l : ι, G k l * B k a l))
        = ∑ a : ι, ∑ k : ι, Γ a j * (∑ l : ι, G k l * B k a l) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
    _ = ∑ k : ι, ∑ a : ι, Γ a j * (∑ l : ι, G k l * B k a l) := by
            rw [Finset.sum_comm]

private theorem trace23_lower_slot_sum
    (Γ G : ι -> ι -> Real) (B : ι -> ι -> ι -> Real) (j : ι) :
    (∑ a : ι, Γ a j * (∑ k : ι, ∑ l : ι, G k l * B a k l)) =
      ∑ k : ι, ∑ a : ι, Γ a j * (∑ l : ι, G k l * B a k l) := by
  classical
  calc
    (∑ a : ι, Γ a j * (∑ k : ι, ∑ l : ι, G k l * B a k l))
        = ∑ a : ι, ∑ k : ι, Γ a j * (∑ l : ι, G k l * B a k l) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
    _ = ∑ k : ι, ∑ a : ι, Γ a j * (∑ l : ι, G k l * B a k l) := by
            rw [Finset.sum_comm]

private theorem trace13_contract_covD_of_inv_zero
    (Γ G dG : ι -> ι -> Real) (B dB : ι -> ι -> ι -> Real)
    (j : ι) (hzero : ∀ k l : ι, covDInv Γ G dG k l = 0) :
    (∑ k : ι, ∑ l : ι, (dG k l * B k j l + G k l * dB k j l)) -
        (∑ a : ι, Γ a j * (∑ k : ι, ∑ l : ι, G k l * B k a l)) =
      ∑ k : ι, ∑ l : ι, G k l * covD3 Γ B dB k j l := by
  classical
  have hsum :
      (∑ k : ι,
        ((∑ l : ι, (dG k l * B k j l + G k l * dB k j l)) +
          (∑ a : ι, Γ k a * (∑ l : ι, G a l * B k j l)) -
          (∑ a : ι, Γ a k * (∑ l : ι, G k l * B a j l)) -
          (∑ a : ι, Γ a j * (∑ l : ι, G k l * B k a l)))) =
        ∑ k : ι, ∑ l : ι, G k l * covD3 Γ B dB k j l := by
    refine Finset.sum_congr rfl fun k _ => ?_
    exact raised_contract_covD_of_inv_zero
      (Γ := Γ) (G := G) (dG := dG) (B := B) (dB := dB)
      (k := k) (i := k) (j := j) (hzero k)
  have hcancel := trace13_connection_terms_cancel (Γ := Γ) (G := G) (B := B) (j := j)
  rw [← hsum]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hcancel]
  rw [trace13_lower_slot_sum (Γ := Γ) (G := G) (B := B) (j := j)]
  ring

private theorem trace23_contract_covD_of_inv_zero
    (Γ G dG : ι -> ι -> Real) (B dB : ι -> ι -> ι -> Real)
    (j : ι) (hzero : ∀ k l : ι, covDInv Γ G dG k l = 0) :
    (∑ k : ι, ∑ l : ι, (dG k l * B j k l + G k l * dB j k l)) -
        (∑ a : ι, Γ a j * (∑ k : ι, ∑ l : ι, G k l * B a k l)) =
      ∑ k : ι, ∑ l : ι, G k l * covD3 Γ B dB j k l := by
  classical
  have hsum :
      (∑ k : ι,
        ((∑ l : ι, (dG k l * B j k l + G k l * dB j k l)) +
          (∑ a : ι, Γ k a * (∑ l : ι, G a l * B j k l)) -
          (∑ a : ι, Γ a j * (∑ l : ι, G k l * B a k l)) -
          (∑ a : ι, Γ a k * (∑ l : ι, G k l * B j a l)))) =
        ∑ k : ι, ∑ l : ι, G k l * covD3 Γ B dB j k l := by
    refine Finset.sum_congr rfl fun k _ => ?_
    exact raised_contract_covD_of_inv_zero
      (Γ := Γ) (G := G) (dG := dG) (B := B) (dB := dB)
      (k := k) (i := j) (j := k) (hzero k)
  have hcancel := trace23_connection_terms_cancel (Γ := Γ) (G := G) (B := B) (j := j)
  rw [← hsum]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hcancel]
  rw [trace23_lower_slot_sum (Γ := Γ) (G := G) (B := B) (j := j)]
  ring

end RaisedContractAlgebra

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold I 1 M] [CompleteSpace E]
    [SigmaCompactSpace M] [T2Space M] in
private theorem ricci_mdiffAt_finset_sum
    {ι : Type*} (t : Finset ι) (f : ι -> M -> Real) {x : M}
    (hf : ∀ i ∈ t, MDifferentiableAt I 𝓘(Real, Real) (f i) x) :
    MDifferentiableAt I 𝓘(Real, Real) (t.sum f) x := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      change MDifferentiableAt I 𝓘(Real, Real) (fun _ : M => (0 : Real)) x
      exact mdifferentiableAt_const
  | insert i t hit ih =>
      have hfi : MDifferentiableAt I 𝓘(Real, Real) (f i) x := hf i (by simp [hit])
      have hft : ∀ j ∈ t, MDifferentiableAt I 𝓘(Real, Real) (f j) x := by
        intro j hj
        exact hf j (by simp [hj])
      have hsum : MDifferentiableAt I 𝓘(Real, Real) (t.sum f) x := ih hft
      have hadd : MDifferentiableAt I 𝓘(Real, Real) (f i + t.sum f) x := hfi.add hsum
      simpa [Finset.sum_insert, hit] using hadd

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold I 1 M] [CompleteSpace E]
    [SigmaCompactSpace M] [T2Space M] in
theorem ricci_mvfderiv_finset_sum
    {ι : Type*} (t : Finset ι) (f : ι -> M -> Real)
    {x : M} (v : TangentSpace I x)
    (hf : ∀ i ∈ t, MDifferentiableAt I 𝓘(Real, Real) (f i) x) :
    mvfderiv (I := I) (t.sum f) x v =
      t.sum (fun i => mvfderiv (I := I) (f i) x v) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      simp
  | insert i t hit ih =>
      have hfi : MDifferentiableAt I 𝓘(Real, Real) (f i) x := hf i (by simp [hit])
      have hft : ∀ j ∈ t, MDifferentiableAt I 𝓘(Real, Real) (f j) x := by
        intro j hj
        exact hf j (by simp [hj])
      have hsum : MDifferentiableAt I 𝓘(Real, Real) (t.sum f) x := by
        exact ricci_mdiffAt_finset_sum (I := I) t f hft
      calc
        mvfderiv (I := I) ((insert i t).sum f) x v
            = mvfderiv (I := I) (f i + t.sum f) x v := by
              simp [Finset.sum_insert, hit]
        _ = mvfderiv (I := I) (f i) x v +
              mvfderiv (I := I) (t.sum f) x v := by
              have hadd := congr($(mvfderiv_add
                (I := I) (g := f i) (g' := t.sum f)
                (x := x) hfi hsum) v)
              simpa [Pi.add_apply] using hadd
        _ = (insert i t).sum (fun j => mvfderiv (I := I) (f j) x v) := by
              rw [ih hft]
              simp [Finset.sum_insert, hit]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold I 1 M] [CompleteSpace E]
    [SigmaCompactSpace M] [T2Space M] in
theorem ricci_mvfderiv_mul
    {f g : M -> Real} {x : M} (v : TangentSpace I x)
    (hf : MDifferentiableAt I 𝓘(Real, Real) f x)
    (hg : MDifferentiableAt I 𝓘(Real, Real) g x) :
    mvfderiv (I := I) (fun y : M => f y * g y) x v =
      f x * mvfderiv (I := I) g x v +
        mvfderiv (I := I) f x v * g x := by
  change mvfderiv (I := I) (f * g) x v =
      f x * mvfderiv (I := I) g x v +
        mvfderiv (I := I) f x v * g x
  have hprod := congrArg (fun L => L v) (mvfderiv_mul (I := I) hf hg)
  simpa only [add_apply, smul_apply, smul_eq_mul, mul_comm] using hprod

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold I 1 M] [CompleteSpace E]
    [SigmaCompactSpace M] [T2Space M] in
theorem ricci_mvfderiv_add
    {f g : M -> Real} {x : M} (v : TangentSpace I x)
    (hf : MDifferentiableAt I 𝓘(Real, Real) f x)
    (hg : MDifferentiableAt I 𝓘(Real, Real) g x) :
    mvfderiv (I := I) (fun y : M => f y + g y) x v =
      mvfderiv (I := I) f x v + mvfderiv (I := I) g x v := by
  change mvfderiv (I := I) (f + g) x v = _
  have hadd := congr($(mvfderiv_add
    (I := I) (g := f) (g' := g) (x := x) hf hg) v)
  exact hadd

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold I 1 M] [CompleteSpace E]
    [SigmaCompactSpace M] [T2Space M] in
theorem ricci_mvfderiv_neg
    {f : M -> Real} {x : M} (v : TangentSpace I x) :
    mvfderiv (I := I) (fun y : M => -f y) x v =
      -mvfderiv (I := I) f x v := by
  change mvfderiv (I := I) (-f) x v = _
  have hneg := congrArg (fun L => L v) (mvfderiv_neg (I := I) (g := f) (x := x))
  exact hneg

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold I 1 M] [CompleteSpace E]
    [SigmaCompactSpace M] [T2Space M] in
theorem ricci_mvfderiv_sub
    {f g : M -> Real} {x : M} (v : TangentSpace I x)
    (hf : MDifferentiableAt I 𝓘(Real, Real) f x)
    (hg : MDifferentiableAt I 𝓘(Real, Real) g x) :
    mvfderiv (I := I) (fun y : M => f y - g y) x v =
      mvfderiv (I := I) f x v - mvfderiv (I := I) g x v := by
  change mvfderiv (I := I) (f - g) x v = _
  have hsub := congrArg (fun L => L v) (mvfderiv_sub (I := I) hf hg)
  exact hsub

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold I 1 M] [CompleteSpace E]
    [SigmaCompactSpace M] [T2Space M] in
theorem ricci_mvfderiv_congr_eventually
    {f g : M -> Real} {x : M} (v : TangentSpace I x)
    (h : f =ᶠ[nhds x] g) :
    mvfderiv (I := I) f x v = mvfderiv (I := I) g x v := by
  have hmf := Filter.EventuallyEq.mfderiv_eq (I := I) (I' := 𝓘(Real, Real)) h
  have hx : f x = g x := h.eq_of_nhds
  unfold mvfderiv
  rw [hmf, hx]
  rfl

omit [DecidableEq Idx] in
omit [SigmaCompactSpace M] [T2Space M] in
theorem contractedTrace13CovDeriv_eq_nabla2RicTrace
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (nablaRic : Real -> M -> Idx -> Idx -> Idx -> Real)
    (t : Real) (x : M) (d j : Idx)
    (hginv_mdiff : ∀ a b : Idx,
      MDifferentiableAt I 𝓘(Real, Real) (fun y : M => gInv t y a b) x)
    (hN_mdiff : ∀ a b c : Idx,
      MDifferentiableAt I 𝓘(Real, Real) (fun y : M => nablaRic t y a b c) x)
    (hginv_zero : ∀ k l : Idx,
      inverseMetricCovDerivCompInFrame (I := I) gInv
        (S.family.connection t) frame hframe t x d k l = 0) :
    mvfderiv (I := I)
        (fun y : M => ∑ k : Idx, ∑ l : Idx,
          gInv t y k l * nablaRic t y k j l)
        x (frame d x) -
      (∑ a : Idx,
        DifferentialGeometry.Tensor.Coordinates.christoffelSymbolInFrame
            (S.family.connection t) frame hframe x d j a *
          (∑ k : Idx, ∑ l : Idx, gInv t x k l * nablaRic t x k a l)) =
      ∑ k : Idx, ∑ l : Idx,
        gInv t x k l *
          ricciSecondCovDerivCompInFrame
            (I := I) S frame hframe nablaRic t x d k j l := by
  classical
  let Γ : Idx -> Idx -> Real := fun up low =>
    DifferentialGeometry.Tensor.Coordinates.christoffelSymbolInFrame
      (S.family.connection t) frame hframe x d low up
  let G : Idx -> Idx -> Real := fun k l => gInv t x k l
  let dG : Idx -> Idx -> Real := fun k l =>
    mvfderiv (I := I) (fun y : M => gInv t y k l) x (frame d x)
  let N : Idx -> Idx -> Idx -> Real := fun a b c => nablaRic t x a b c
  let dN : Idx -> Idx -> Idx -> Real := fun a b c =>
    mvfderiv (I := I) (fun y : M => nablaRic t y a b c) x (frame d x)
  have hderiv :
      mvfderiv (I := I)
          (fun y : M => ∑ k : Idx, ∑ l : Idx,
            gInv t y k l * nablaRic t y k j l)
          x (frame d x) =
        ∑ k : Idx, ∑ l : Idx,
          (dG k l * N k j l + G k l * dN k j l) := by
    have hsumfun :
        (fun y : M => ∑ k : Idx, ∑ l : Idx,
          gInv t y k l * nablaRic t y k j l) =
          ((Finset.univ : Finset Idx).sum
            (fun k y => ∑ l : Idx, gInv t y k l * nablaRic t y k j l)) := by
      ext y
      simp
    rw [hsumfun]
    rw [ricci_mvfderiv_finset_sum (I := I)
      (t := (Finset.univ : Finset Idx))
      (f := fun k y => ∑ l : Idx, gInv t y k l * nablaRic t y k j l)
      (x := x) (v := frame d x)]
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hsumfun_l :
          (fun y : M => ∑ l : Idx, gInv t y k l * nablaRic t y k j l) =
            ((Finset.univ : Finset Idx).sum
              (fun l y => gInv t y k l * nablaRic t y k j l)) := by
        ext y
        simp
      rw [hsumfun_l]
      rw [ricci_mvfderiv_finset_sum (I := I)
        (t := (Finset.univ : Finset Idx))
        (f := fun l y => gInv t y k l * nablaRic t y k j l)
        (x := x) (v := frame d x)]
      · refine Finset.sum_congr rfl fun l _ => ?_
        rw [ricci_mvfderiv_mul (I := I) (v := frame d x)
          (f := fun y : M => gInv t y k l)
          (g := fun y : M => nablaRic t y k j l)
          (hginv_mdiff k l) (hN_mdiff k j l)]
        simp [G, dG, N, dN]
        ring
      · intro l _hl
        exact (hginv_mdiff k l).mul (hN_mdiff k j l)
    · intro k _hk
      have hsumfun_l :
          (fun y : M => ∑ l : Idx, gInv t y k l * nablaRic t y k j l) =
            ((Finset.univ : Finset Idx).sum
              (fun l y => gInv t y k l * nablaRic t y k j l)) := by
        ext y
        simp
      rw [hsumfun_l]
      exact ricci_mdiffAt_finset_sum (I := I)
        (t := (Finset.univ : Finset Idx))
        (f := fun l y => gInv t y k l * nablaRic t y k j l)
        (fun l _hl => (hginv_mdiff k l).mul (hN_mdiff k j l))
  have hInv : ∀ k l : Idx, covDInv Γ G dG k l = 0 := by
    intro k l
    have hz := hginv_zero k l
    simpa [covDInv, Γ, G, dG, inverseMetricCovDerivCompInFrame] using hz
  calc
    mvfderiv (I := I)
        (fun y : M => ∑ k : Idx, ∑ l : Idx,
          gInv t y k l * nablaRic t y k j l)
        x (frame d x) -
      (∑ a : Idx,
        DifferentialGeometry.Tensor.Coordinates.christoffelSymbolInFrame
            (S.family.connection t) frame hframe x d j a *
          (∑ k : Idx, ∑ l : Idx, gInv t x k l * nablaRic t x k a l))
        =
      (∑ k : Idx, ∑ l : Idx, (dG k l * N k j l + G k l * dN k j l)) -
        (∑ a : Idx, Γ a j * (∑ k : Idx, ∑ l : Idx, G k l * N k a l)) := by
          rw [hderiv]
    _ = ∑ k : Idx, ∑ l : Idx, G k l * covD3 Γ N dN k j l := by
          exact trace13_contract_covD_of_inv_zero
            (Γ := Γ) (G := G) (dG := dG) (B := N) (dB := dN)
            (j := j) hInv
    _ = ∑ k : Idx, ∑ l : Idx,
        gInv t x k l *
          ricciSecondCovDerivCompInFrame
            (I := I) S frame hframe nablaRic t x d k j l := by
          refine Finset.sum_congr rfl fun k _ => ?_
          refine Finset.sum_congr rfl fun l _ => ?_
          dsimp [covD3, Γ, G, N, dN, ricciSecondCovDerivCompInFrame]

omit [DecidableEq Idx] in
omit [SigmaCompactSpace M] [T2Space M] in
theorem contractedTrace23CovDeriv_eq_nabla2RicTrace
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (nablaRic : Real -> M -> Idx -> Idx -> Idx -> Real)
    (t : Real) (x : M) (d j : Idx)
    (hginv_mdiff : ∀ a b : Idx,
      MDifferentiableAt I 𝓘(Real, Real) (fun y : M => gInv t y a b) x)
    (hN_mdiff : ∀ a b c : Idx,
      MDifferentiableAt I 𝓘(Real, Real) (fun y : M => nablaRic t y a b c) x)
    (hginv_zero : ∀ k l : Idx,
      inverseMetricCovDerivCompInFrame (I := I) gInv
        (S.family.connection t) frame hframe t x d k l = 0) :
    mvfderiv (I := I)
        (fun y : M => ∑ k : Idx, ∑ l : Idx,
          gInv t y k l * nablaRic t y j k l)
        x (frame d x) -
      (∑ a : Idx,
        DifferentialGeometry.Tensor.Coordinates.christoffelSymbolInFrame
            (S.family.connection t) frame hframe x d j a *
          (∑ k : Idx, ∑ l : Idx, gInv t x k l * nablaRic t x a k l)) =
      ∑ k : Idx, ∑ l : Idx,
        gInv t x k l *
          ricciSecondCovDerivCompInFrame
            (I := I) S frame hframe nablaRic t x d j k l := by
  classical
  let Γ : Idx -> Idx -> Real := fun up low =>
    DifferentialGeometry.Tensor.Coordinates.christoffelSymbolInFrame
      (S.family.connection t) frame hframe x d low up
  let G : Idx -> Idx -> Real := fun k l => gInv t x k l
  let dG : Idx -> Idx -> Real := fun k l =>
    mvfderiv (I := I) (fun y : M => gInv t y k l) x (frame d x)
  let N : Idx -> Idx -> Idx -> Real := fun a b c => nablaRic t x a b c
  let dN : Idx -> Idx -> Idx -> Real := fun a b c =>
    mvfderiv (I := I) (fun y : M => nablaRic t y a b c) x (frame d x)
  have hderiv :
      mvfderiv (I := I)
          (fun y : M => ∑ k : Idx, ∑ l : Idx,
            gInv t y k l * nablaRic t y j k l)
          x (frame d x) =
        ∑ k : Idx, ∑ l : Idx,
          (dG k l * N j k l + G k l * dN j k l) := by
    have hsumfun :
        (fun y : M => ∑ k : Idx, ∑ l : Idx,
          gInv t y k l * nablaRic t y j k l) =
          ((Finset.univ : Finset Idx).sum
            (fun k y => ∑ l : Idx, gInv t y k l * nablaRic t y j k l)) := by
      ext y
      simp
    rw [hsumfun]
    rw [ricci_mvfderiv_finset_sum (I := I)
      (t := (Finset.univ : Finset Idx))
      (f := fun k y => ∑ l : Idx, gInv t y k l * nablaRic t y j k l)
      (x := x) (v := frame d x)]
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hsumfun_l :
          (fun y : M => ∑ l : Idx, gInv t y k l * nablaRic t y j k l) =
            ((Finset.univ : Finset Idx).sum
              (fun l y => gInv t y k l * nablaRic t y j k l)) := by
        ext y
        simp
      rw [hsumfun_l]
      rw [ricci_mvfderiv_finset_sum (I := I)
        (t := (Finset.univ : Finset Idx))
        (f := fun l y => gInv t y k l * nablaRic t y j k l)
        (x := x) (v := frame d x)]
      · refine Finset.sum_congr rfl fun l _ => ?_
        rw [ricci_mvfderiv_mul (I := I) (v := frame d x)
          (f := fun y : M => gInv t y k l)
          (g := fun y : M => nablaRic t y j k l)
          (hginv_mdiff k l) (hN_mdiff j k l)]
        simp [G, dG, N, dN]
        ring
      · intro l _hl
        exact (hginv_mdiff k l).mul (hN_mdiff j k l)
    · intro k _hk
      have hsumfun_l :
          (fun y : M => ∑ l : Idx, gInv t y k l * nablaRic t y j k l) =
            ((Finset.univ : Finset Idx).sum
              (fun l y => gInv t y k l * nablaRic t y j k l)) := by
        ext y
        simp
      rw [hsumfun_l]
      exact ricci_mdiffAt_finset_sum (I := I)
        (t := (Finset.univ : Finset Idx))
        (f := fun l y => gInv t y k l * nablaRic t y j k l)
        (fun l _hl => (hginv_mdiff k l).mul (hN_mdiff j k l))
  have hInv : ∀ k l : Idx, covDInv Γ G dG k l = 0 := by
    intro k l
    have hz := hginv_zero k l
    simpa [covDInv, Γ, G, dG, inverseMetricCovDerivCompInFrame] using hz
  calc
    mvfderiv (I := I)
        (fun y : M => ∑ k : Idx, ∑ l : Idx,
          gInv t y k l * nablaRic t y j k l)
        x (frame d x) -
      (∑ a : Idx,
        DifferentialGeometry.Tensor.Coordinates.christoffelSymbolInFrame
            (S.family.connection t) frame hframe x d j a *
          (∑ k : Idx, ∑ l : Idx, gInv t x k l * nablaRic t x a k l))
        =
      (∑ k : Idx, ∑ l : Idx, (dG k l * N j k l + G k l * dN j k l)) -
        (∑ a : Idx, Γ a j * (∑ k : Idx, ∑ l : Idx, G k l * N a k l)) := by
          rw [hderiv]
    _ = ∑ k : Idx, ∑ l : Idx, G k l * covD3 Γ N dN j k l := by
          exact trace23_contract_covD_of_inv_zero
            (Γ := Γ) (G := G) (dG := dG) (B := N) (dB := dN)
            (j := j) hInv
    _ = ∑ k : Idx, ∑ l : Idx,
        gInv t x k l *
          ricciSecondCovDerivCompInFrame
            (I := I) S frame hframe nablaRic t x d j k l := by
          refine Finset.sum_congr rfl fun k _ => ?_
          refine Finset.sum_congr rfl fun l _ => ?_
          dsimp [covD3, Γ, G, N, dN, ricciSecondCovDerivCompInFrame]

omit [DecidableEq Idx] in
omit [SigmaCompactSpace M] [T2Space M] in
theorem contractedTraceBianchiCovDeriv_eq_nabla2RicTrace
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (nablaRic : Real -> M -> Idx -> Idx -> Idx -> Real)
    (t : Real) (x : M) (d j : Idx)
    (hginv_mdiff : ∀ a b : Idx,
      MDifferentiableAt I 𝓘(Real, Real) (fun y : M => gInv t y a b) x)
    (hN_mdiff : ∀ a b c : Idx,
      MDifferentiableAt I 𝓘(Real, Real) (fun y : M => nablaRic t y a b c) x)
    (hginv_zero : ∀ k l : Idx,
      inverseMetricCovDerivCompInFrame (I := I) gInv
        (S.family.connection t) frame hframe t x d k l = 0) :
    mvfderiv (I := I)
        (fun y : M => ∑ k : Idx, ∑ l : Idx,
          gInv t y k l * nablaRic t y l k j)
        x (frame d x) -
      (∑ a : Idx,
        DifferentialGeometry.Tensor.Coordinates.christoffelSymbolInFrame
            (S.family.connection t) frame hframe x d j a *
          (∑ k : Idx, ∑ l : Idx, gInv t x k l * nablaRic t x l k a)) =
      ∑ k : Idx, ∑ l : Idx,
        gInv t x k l *
          ricciSecondCovDerivCompInFrame
            (I := I) S frame hframe nablaRic t x d l k j := by
  classical
  let Γ : Idx -> Idx -> Real := fun up low =>
    DifferentialGeometry.Tensor.Coordinates.christoffelSymbolInFrame
      (S.family.connection t) frame hframe x d low up
  let G : Idx -> Idx -> Real := fun k l => gInv t x k l
  let dG : Idx -> Idx -> Real := fun k l =>
    mvfderiv (I := I) (fun y : M => gInv t y k l) x (frame d x)
  let N : Idx -> Idx -> Idx -> Real := fun a b c => nablaRic t x a b c
  let dN : Idx -> Idx -> Idx -> Real := fun a b c =>
    mvfderiv (I := I) (fun y : M => nablaRic t y a b c) x (frame d x)
  let B : Idx -> Idx -> Idx -> Real := fun a b c => N c b a
  let dB : Idx -> Idx -> Idx -> Real := fun a b c => dN c b a
  have hderiv :
      mvfderiv (I := I)
          (fun y : M => ∑ k : Idx, ∑ l : Idx,
            gInv t y k l * nablaRic t y l k j)
          x (frame d x) =
        ∑ k : Idx, ∑ l : Idx,
          (dG k l * B j k l + G k l * dB j k l) := by
    have hsumfun :
        (fun y : M => ∑ k : Idx, ∑ l : Idx,
          gInv t y k l * nablaRic t y l k j) =
          ((Finset.univ : Finset Idx).sum
            (fun k y => ∑ l : Idx, gInv t y k l * nablaRic t y l k j)) := by
      ext y
      simp
    rw [hsumfun]
    rw [ricci_mvfderiv_finset_sum (I := I)
      (t := (Finset.univ : Finset Idx))
      (f := fun k y => ∑ l : Idx, gInv t y k l * nablaRic t y l k j)
      (x := x) (v := frame d x)]
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hsumfun_l :
          (fun y : M => ∑ l : Idx, gInv t y k l * nablaRic t y l k j) =
            ((Finset.univ : Finset Idx).sum
              (fun l y => gInv t y k l * nablaRic t y l k j)) := by
        ext y
        simp
      rw [hsumfun_l]
      rw [ricci_mvfderiv_finset_sum (I := I)
        (t := (Finset.univ : Finset Idx))
        (f := fun l y => gInv t y k l * nablaRic t y l k j)
        (x := x) (v := frame d x)]
      · refine Finset.sum_congr rfl fun l _ => ?_
        rw [ricci_mvfderiv_mul (I := I) (v := frame d x)
          (f := fun y : M => gInv t y k l)
          (g := fun y : M => nablaRic t y l k j)
          (hginv_mdiff k l) (hN_mdiff l k j)]
        simp [G, dG, N, dN, B, dB]
        ring
      · intro l _hl
        exact (hginv_mdiff k l).mul (hN_mdiff l k j)
    · intro k _hk
      have hsumfun_l :
          (fun y : M => ∑ l : Idx, gInv t y k l * nablaRic t y l k j) =
            ((Finset.univ : Finset Idx).sum
              (fun l y => gInv t y k l * nablaRic t y l k j)) := by
        ext y
        simp
      rw [hsumfun_l]
      exact ricci_mdiffAt_finset_sum (I := I)
        (t := (Finset.univ : Finset Idx))
        (f := fun l y => gInv t y k l * nablaRic t y l k j)
        (fun l _hl => (hginv_mdiff k l).mul (hN_mdiff l k j))
  have hInv : ∀ k l : Idx, covDInv Γ G dG k l = 0 := by
    intro k l
    have hz := hginv_zero k l
    simpa [covDInv, Γ, G, dG, inverseMetricCovDerivCompInFrame] using hz
  calc
    mvfderiv (I := I)
        (fun y : M => ∑ k : Idx, ∑ l : Idx,
          gInv t y k l * nablaRic t y l k j)
        x (frame d x) -
      (∑ a : Idx,
        DifferentialGeometry.Tensor.Coordinates.christoffelSymbolInFrame
            (S.family.connection t) frame hframe x d j a *
          (∑ k : Idx, ∑ l : Idx, gInv t x k l * nablaRic t x l k a))
        =
      (∑ k : Idx, ∑ l : Idx, (dG k l * B j k l + G k l * dB j k l)) -
        (∑ a : Idx, Γ a j * (∑ k : Idx, ∑ l : Idx, G k l * B a k l)) := by
          rw [hderiv]
    _ = ∑ k : Idx, ∑ l : Idx, G k l * covD3 Γ B dB j k l := by
          exact trace23_contract_covD_of_inv_zero
            (Γ := Γ) (G := G) (dG := dG) (B := B) (dB := dB)
            (j := j) hInv
    _ = ∑ k : Idx, ∑ l : Idx,
        gInv t x k l *
          ricciSecondCovDerivCompInFrame
            (I := I) S frame hframe nablaRic t x d l k j := by
          refine Finset.sum_congr rfl fun k _ => ?_
          refine Finset.sum_congr rfl fun l _ => ?_
          dsimp [covD3, Γ, G, N, dN, B, dB, ricciSecondCovDerivCompInFrame]
          ring

omit [DecidableEq Idx] in
omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold I 1 M] [CompleteSpace E]
    [SigmaCompactSpace M] [T2Space M] in
theorem contractedTrace23_mdiffAt
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (nablaRic : Real -> M -> Idx -> Idx -> Idx -> Real)
    (t : Real) {x : M} (j : Idx)
    (hginv_mdiff : ∀ a b : Idx,
      MDifferentiableAt I 𝓘(Real, Real) (fun y : M => gInv t y a b) x)
    (hN_mdiff : ∀ a b c : Idx,
      MDifferentiableAt I 𝓘(Real, Real) (fun y : M => nablaRic t y a b c) x) :
    MDifferentiableAt I 𝓘(Real, Real)
      (fun y : M => ∑ k : Idx, ∑ l : Idx,
        gInv t y k l * nablaRic t y j k l) x := by
  classical
  have hsumfun :
      (fun y : M => ∑ k : Idx, ∑ l : Idx,
        gInv t y k l * nablaRic t y j k l) =
        ((Finset.univ : Finset Idx).sum
          (fun k y => ∑ l : Idx, gInv t y k l * nablaRic t y j k l)) := by
    ext y
    simp
  rw [hsumfun]
  refine ricci_mdiffAt_finset_sum (I := I)
    (t := (Finset.univ : Finset Idx))
    (f := fun k y => ∑ l : Idx, gInv t y k l * nablaRic t y j k l) ?_
  intro k _hk
  have hsumfun_l :
      (fun y : M => ∑ l : Idx, gInv t y k l * nablaRic t y j k l) =
        ((Finset.univ : Finset Idx).sum
          (fun l y => gInv t y k l * nablaRic t y j k l)) := by
    ext y
    simp
  rw [hsumfun_l]
  exact ricci_mdiffAt_finset_sum (I := I)
    (t := (Finset.univ : Finset Idx))
    (f := fun l y => gInv t y k l * nablaRic t y j k l)
    (fun l _hl => (hginv_mdiff k l).mul (hN_mdiff j k l))

end CoordinateConnectionVariation

end Components

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Ricci/Derivation/ChristoffelAlgebra.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Ricci/Derivation/ChristoffelCoordinates.lean ======
section

open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

section Components

variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
variable {u : Set M}

section CoordinateConnectionVariation

def christoffelVariationCovDerivCoordAt
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (gammaDt :
      Real -> M -> CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E ->
        CoordinateIdx (𝕜 := Real) E -> Real)
    (t : Real) (x₀ : M)
    (dir k i j : CoordinateIdx (𝕜 := Real) E) : Real :=
  mvfderiv (I := I) (fun x : M => gammaDt t x i j k) x₀
      (coordinateFrameAt (I := I) x₀ dir x₀) +
    (∑ a : CoordinateIdx (𝕜 := Real) E,
      DifferentialGeometry.Geometry.Curvature.christoffelCoordAt (I := I) cov x₀ dir a k *
        gammaDt t x₀ i j a) -
    (∑ a : CoordinateIdx (𝕜 := Real) E,
      DifferentialGeometry.Geometry.Curvature.christoffelCoordAt (I := I) cov x₀ dir i a *
        gammaDt t x₀ a j k) -
    (∑ a : CoordinateIdx (𝕜 := Real) E,
      DifferentialGeometry.Geometry.Curvature.christoffelCoordAt (I := I) cov x₀ dir j a *
        gammaDt t x₀ i a k)

omit [SigmaCompactSpace M] [T2Space M] in
private theorem christoffelCoordAt_symm_of_isSolutionOn
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x₀ : M)
    (i j k : CoordinateIdx (𝕜 := Real) E) :
    DifferentialGeometry.Geometry.Curvature.christoffelCoordAt (I := I)
      (S.family.connection (t : Real)) x₀ i j k =
      DifferentialGeometry.Geometry.Curvature.christoffelCoordAt (I := I)
        (S.family.connection (t : Real)) x₀ j i k := by
  have htf : DifferentialGeometry.Geometry.Connection.IsTorsionFree (I := I)
      (S.family.connection (t : Real)) := by
    simpa [DifferentialGeometry.Geometry.Curvature.MetricConnectionFamilyOn.connectionAt] using
      (SolutionOn.leviCivita (I := I) S
        (DifferentialGeometry.Geometry.Curvature.RealTimeInterval.regularToFlow t)).2
  have hzero :
      (coordinateFrameAt_isLocalFrame_one (I := I) x₀).coeff k x₀
          ((S.family.connection (t : Real)).torsion x₀
            (coordinateFrameAt (I := I) x₀ i x₀)
            (coordinateFrameAt (I := I) x₀ j x₀)) = 0 := by
    rw [htf x₀]
    simp
  have hskew :=
    DifferentialGeometry.Geometry.Connection.coordinate_torsion_coeff_eq_christoffel_skew
    (I := I) (S.family.connection (t : Real)) x₀ i j k
  rw [hzero] at hskew
  exact sub_eq_zero.mp hskew.symm

omit [SigmaCompactSpace M] [T2Space M] in
private theorem christoffelCoordDerivAt_hasDerivWithinAt_of_christoffelVariation
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (rhs :
      Real -> M -> CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E ->
        CoordinateIdx (𝕜 := Real) E -> Real)
    (x₀ : M)
    (hmix : ChristoffelVariationMixedDerivativeInFrameOnRegular (I := I) S
      (coordinateFrameAt (I := I) x₀)
      (coordinateFrameAt_isLocalFrame_one (I := I) x₀) rhs)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (dir i j k : CoordinateIdx (𝕜 := Real) E) :
    HasDerivWithinAt
      (fun s : Real =>
        DifferentialGeometry.Geometry.Curvature.christoffelCoordDerivAt (I := I)
          (S.family.connection s)
          x₀ dir i j k)
      (mvfderiv (I := I) (fun y : M => rhs (t : Real) y i j k) x₀
        (coordinateFrameAt (I := I) x₀ dir x₀))
      D.carrier
      (t : Real) := by
  have hx₀ : x₀ ∈ coordinateFrameSet (I := I) x₀ :=
    coordinateFrameAt_mem (I := I) x₀
  have h := fixedBaseExtDerivTimeDerivativeOnRegular_apply (I := I) (h := hmix i j k)
      (t := (t : Real)) t.2 (x := x₀) hx₀
      (coordinateFrameAt (I := I) x₀ dir x₀)
  change HasDerivWithinAt
    (fun s : Real =>
      DifferentialGeometry.Geometry.Curvature.christoffelCoordDerivAt (I := I)
        (S.family.connection s) x₀ dir i j k)
    (mvfderiv (I := I) (fun y : M => rhs (t : Real) y i j k) x₀
      (coordinateFrameAt (I := I) x₀ dir x₀)) D.carrier (t : Real) at h
  exact h

omit [SigmaCompactSpace M] [T2Space M] in
private theorem christoffelCoordAt_hasDerivWithinAt_of_christoffelVariation
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (rhs :
      Real -> M -> CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E ->
        CoordinateIdx (𝕜 := Real) E -> Real)
    (x₀ : M)
    (hvar : ChristoffelVariationEquationInFrameOn (I := I) S
      (coordinateFrameAt (I := I) x₀)
      (coordinateFrameAt_isLocalFrame_one (I := I) x₀) rhs)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (i j k : CoordinateIdx (𝕜 := Real) E) :
    HasDerivWithinAt
      (fun s : Real =>
        DifferentialGeometry.Geometry.Curvature.christoffelCoordAt (I := I) (S.family.connection s)
          x₀ i j k)
      (rhs (t : Real) x₀ i j k)
      D.carrier
      (t : Real) := by
  have hx₀ : x₀ ∈ coordinateFrameSet (I := I) x₀ :=
    coordinateFrameAt_mem (I := I) x₀
  simpa [DifferentialGeometry.Geometry.Curvature.christoffelCoordAt] using hvar t x₀ hx₀ i j k

omit [SigmaCompactSpace M] [T2Space M] in
theorem christoffelCurvCoeffAt_hasDerivWithinAt_of_christoffelVariation
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (rhs :
      Real -> M -> CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E ->
        CoordinateIdx (𝕜 := Real) E -> Real)
    (x₀ : M)
    (hvar : ChristoffelVariationEquationInFrameOn (I := I) S
      (coordinateFrameAt (I := I) x₀)
      (coordinateFrameAt_isLocalFrame_one (I := I) x₀) rhs)
    (hmix : ChristoffelVariationMixedDerivativeInFrameOnRegular (I := I) S
      (coordinateFrameAt (I := I) x₀)
      (coordinateFrameAt_isLocalFrame_one (I := I) x₀) rhs)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (i k j m : CoordinateIdx (𝕜 := Real) E) :
    HasDerivWithinAt
      (fun s : Real =>
        DifferentialGeometry.Geometry.Curvature.christoffelCurvCoeffAt (I := I)
          (S.family.connection s)
          x₀ i k j m)
      (christoffelVariationCovDerivCoordAt (I := I)
          (S.family.connection (t : Real)) rhs (t : Real) x₀ i m k j -
        christoffelVariationCovDerivCoordAt (I := I)
          (S.family.connection (t : Real)) rhs (t : Real) x₀ k m i j)
      D.carrier
      (t : Real) := by
  classical
  have hD_i := christoffelCoordDerivAt_hasDerivWithinAt_of_christoffelVariation
    (I := I) S rhs x₀ hmix t i k j m
  have hD_k := christoffelCoordDerivAt_hasDerivWithinAt_of_christoffelVariation
    (I := I) S rhs x₀ hmix t k i j m
  have hΓ :
      ∀ a b c : CoordinateIdx (𝕜 := Real) E,
        HasDerivWithinAt
          (fun s : Real =>
            DifferentialGeometry.Geometry.Curvature.christoffelCoordAt (I := I)
              (S.family.connection s)
              x₀ a b c)
          (rhs (t : Real) x₀ a b c) D.carrier (t : Real) := by
    intro a b c
    exact christoffelCoordAt_hasDerivWithinAt_of_christoffelVariation
      (I := I) S rhs x₀ hvar t a b c
  have hprod_left :
      HasDerivWithinAt
        (fun s : Real =>
          ∑ a : CoordinateIdx (𝕜 := Real) E,
            DifferentialGeometry.Geometry.Curvature.christoffelCoordAt (I := I)
              (S.family.connection s)
              x₀ k j a *
            DifferentialGeometry.Geometry.Curvature.christoffelCoordAt (I := I)
              (S.family.connection s)
              x₀ i a m)
        (∑ a : CoordinateIdx (𝕜 := Real) E,
          (rhs (t : Real) x₀ k j a *
            DifferentialGeometry.Geometry.Curvature.christoffelCoordAt (I := I)
              (S.family.connection (t : Real))
              x₀ i a m +
          DifferentialGeometry.Geometry.Curvature.christoffelCoordAt (I := I)
            (S.family.connection (t : Real))
              x₀ k j a *
            rhs (t : Real) x₀ i a m))
        D.carrier
        (t : Real) := by
    simpa [Finset.sum_add_distrib] using
      (HasDerivWithinAt.fun_sum
        (fun a _ => (hΓ k j a).mul (hΓ i a m)))
  have hprod_right :
      HasDerivWithinAt
        (fun s : Real =>
          ∑ a : CoordinateIdx (𝕜 := Real) E,
            DifferentialGeometry.Geometry.Curvature.christoffelCoordAt (I := I)
              (S.family.connection s)
              x₀ i j a *
            DifferentialGeometry.Geometry.Curvature.christoffelCoordAt (I := I)
              (S.family.connection s)
              x₀ k a m)
        (∑ a : CoordinateIdx (𝕜 := Real) E,
          (rhs (t : Real) x₀ i j a *
            DifferentialGeometry.Geometry.Curvature.christoffelCoordAt (I := I)
              (S.family.connection (t : Real))
              x₀ k a m +
          DifferentialGeometry.Geometry.Curvature.christoffelCoordAt (I := I)
            (S.family.connection (t : Real))
              x₀ i j a *
            rhs (t : Real) x₀ k a m))
        D.carrier
        (t : Real) := by
    simpa [Finset.sum_add_distrib] using
      (HasDerivWithinAt.fun_sum
        (fun a _ => (hΓ i j a).mul (hΓ k a m)))
  have hraw :
      HasDerivWithinAt
        (fun s : Real =>
          DifferentialGeometry.Geometry.Curvature.christoffelCurvCoeffAt (I := I)
            (S.family.connection s)
            x₀ i k j m)
        ((mvfderiv (I := I) (fun y : M => rhs (t : Real) y k j m) x₀
            (coordinateFrameAt (I := I) x₀ i x₀) -
          mvfderiv (I := I) (fun y : M => rhs (t : Real) y i j m) x₀
            (coordinateFrameAt (I := I) x₀ k x₀)) +
          (∑ a : CoordinateIdx (𝕜 := Real) E,
            (rhs (t : Real) x₀ k j a *
              DifferentialGeometry.Geometry.Curvature.christoffelCoordAt (I := I)
                (S.family.connection (t : Real)) x₀ i a m +
            DifferentialGeometry.Geometry.Curvature.christoffelCoordAt (I := I)
                (S.family.connection (t : Real)) x₀ k j a *
              rhs (t : Real) x₀ i a m)) -
          (∑ a : CoordinateIdx (𝕜 := Real) E,
            (rhs (t : Real) x₀ i j a *
              DifferentialGeometry.Geometry.Curvature.christoffelCoordAt (I := I)
                (S.family.connection (t : Real)) x₀ k a m +
            DifferentialGeometry.Geometry.Curvature.christoffelCoordAt (I := I)
                (S.family.connection (t : Real)) x₀ i j a *
              rhs (t : Real) x₀ k a m)))
        D.carrier
        (t : Real) := by
    have h := ((hD_i.sub hD_k).add hprod_left).sub hprod_right
    change HasDerivWithinAt
      (fun s : Real =>
        DifferentialGeometry.Geometry.Curvature.christoffelCurvCoeffAt (I := I)
          (S.family.connection s) x₀ i k j m) _ D.carrier (t : Real) at h
    exact h.congr_deriv (by simp only [Finset.sum_add_distrib])
  refine hraw.congr_deriv ?_
  have hsymm :
      ∀ a b c : CoordinateIdx (𝕜 := Real) E,
        DifferentialGeometry.Geometry.Curvature.christoffelCoordAt (I := I)
          (S.family.connection (t : Real)) x₀ a b c =
          DifferentialGeometry.Geometry.Curvature.christoffelCoordAt (I := I)
            (S.family.connection (t : Real)) x₀ b a c := by
    intro a b c
    exact christoffelCoordAt_symm_of_isSolutionOn (I := I) S t x₀ a b c
  let Γ : CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E ->
      CoordinateIdx (𝕜 := Real) E -> Real :=
    fun a b c =>
      DifferentialGeometry.Geometry.Curvature.christoffelCoordAt (I := I)
        (S.family.connection (t : Real)) x₀ a b c
  let A : CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E ->
      CoordinateIdx (𝕜 := Real) E -> Real :=
    fun a b c => rhs (t : Real) x₀ a b c
  let dA : CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E ->
      CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E -> Real :=
    fun dir a b c =>
      mvfderiv (I := I) (fun y : M => rhs (t : Real) y a b c) x₀
        (coordinateFrameAt (I := I) x₀ dir x₀)
  have hΓsymm : ∀ a b c : CoordinateIdx (𝕜 := Real) E, Γ a b c = Γ b a c := by
    intro a b c
    exact hsymm a b c
  simpa [Γ, A, dA, christoffelVariationCovDerivCoordAt,
    covDChristoffelVariation] using
    (christoffel_curv_variation_algebra Γ A dA hΓsymm i k j m)

omit [SigmaCompactSpace M] [T2Space M] in
theorem christoffelRicciCoeffAt_hasDerivWithinAt_of_christoffelVariation
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (rhs :
      Real -> M -> CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E ->
        CoordinateIdx (𝕜 := Real) E -> Real)
    (x₀ : M)
    (hvar : ChristoffelVariationEquationInFrameOn (I := I) S
      (coordinateFrameAt (I := I) x₀)
      (coordinateFrameAt_isLocalFrame_one (I := I) x₀) rhs)
    (hmix : ChristoffelVariationMixedDerivativeInFrameOnRegular (I := I) S
      (coordinateFrameAt (I := I) x₀)
      (coordinateFrameAt_isLocalFrame_one (I := I) x₀) rhs)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (i j : CoordinateIdx (𝕜 := Real) E) :
    HasDerivWithinAt
      (fun s : Real =>
        DifferentialGeometry.Geometry.Curvature.christoffelRicciCoeffAt (I := I)
          (S.family.connection s)
          x₀ i j)
      (ricciVariationFromConnectionRHSInFrame (M := M)
        (fun τ x d k i j =>
          christoffelVariationCovDerivCoordAt (I := I)
            (S.family.connection τ) rhs τ x d k i j)
        (t : Real) x₀ i j)
      D.carrier
      (t : Real) := by
  classical
  have hsum :
      HasDerivWithinAt
        (fun s : Real =>
          ∑ k : CoordinateIdx (𝕜 := Real) E,
            DifferentialGeometry.Geometry.Curvature.christoffelCurvCoeffAt (I := I)
              (S.family.connection s) x₀ k i j k)
        (∑ k : CoordinateIdx (𝕜 := Real) E,
          (christoffelVariationCovDerivCoordAt (I := I)
              (S.family.connection (t : Real)) rhs (t : Real) x₀ k k i j -
            christoffelVariationCovDerivCoordAt (I := I)
              (S.family.connection (t : Real)) rhs (t : Real) x₀ i k k j))
        D.carrier
        (t : Real) := by
    exact HasDerivWithinAt.fun_sum fun k _ =>
      christoffelCurvCoeffAt_hasDerivWithinAt_of_christoffelVariation
        (I := I) S rhs x₀ hvar hmix t k i j k
  refine hsum.congr_deriv ?_
  simp [ricciVariationFromConnectionRHSInFrame, Finset.sum_sub_distrib]

omit [SigmaCompactSpace M] in
theorem ricciVariationFormulaInCoordFrameAt_of_christoffelVariation
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (rhs :
      Real -> M -> CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E ->
        CoordinateIdx (𝕜 := Real) E -> Real)
    (Rm13 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor13Section (I := I) (M := M))
    (x₀ : M)
    (hRicTrace : ∀ s : Real, s ∈ D.carrier ->
      DifferentialGeometry.Geometry.Curvature.ricciTensorRealizesRm13Trace (I := I) (S.ricci s)
        (Rm13 s))
    (hRm : ∀ s : Real, s ∈ D.carrier ->
      DifferentialGeometry.Geometry.Curvature.rm13RealizesConnection (I := I)
        (S.family.connection s) (Rm13 s))
    (hcurv : ∀ s : Real, s ∈ D.carrier ->
      DifferentialGeometry.Geometry.Curvature.ConnectionCurvatureCoordAt (I := I)
        (S.family.connection s) x₀)
    (hvar : ChristoffelVariationEquationInFrameOn (I := I) S
      (coordinateFrameAt (I := I) x₀)
      (coordinateFrameAt_isLocalFrame_one (I := I) x₀) rhs)
    (hmix : ChristoffelVariationMixedDerivativeInFrameOnRegular (I := I) S
      (coordinateFrameAt (I := I) x₀)
      (coordinateFrameAt_isLocalFrame_one (I := I) x₀) rhs) :
    RicciVariationFormulaInFrameOnLocal (I := I) S
      (coordinateFrameAt (I := I) x₀) ({x₀} : Set M)
      (fun τ x d k i j =>
        christoffelVariationCovDerivCoordAt (I := I)
          (S.family.connection τ) rhs τ x d k i j) := by
  intro t x hx i j
  have hx_eq : x = x₀ := by
    simpa using hx
  subst x
  have hderiv :=
    christoffelRicciCoeffAt_hasDerivWithinAt_of_christoffelVariation
      (I := I) S rhs x₀ hvar hmix t i j
  have hricci :
      ∀ s : Real, s ∈ D.carrier ->
        ricciCompInFrame (I := I) S (coordinateFrameAt (I := I) x₀) s x₀ i j =
          DifferentialGeometry.Geometry.Curvature.christoffelRicciCoeffAt (I := I)
            (S.family.connection s) x₀ i j := by
    intro s hs
    unfold ricciCompInFrame
    change (S.ricci s x₀)
        (DifferentialGeometry.Geometry.Curvature.vec2 (coordinateFrameAt (I := I) x₀ i x₀)
          (coordinateFrameAt (I := I) x₀ j x₀)) =
        DifferentialGeometry.Geometry.Curvature.christoffelRicciCoeffAt (I := I)
          (S.family.connection s) x₀ i j
    rw [hRicTrace s hs x₀]
    exact
      DifferentialGeometry.Geometry.Curvature.ricciFromRm13At_coordFrame_eq_christoffelRicciCoeffAt
      (I := I) (S.family.connection s) (connSmoothOfSolution (I := I) S s) (Rm13 s) x₀
      (hRm s hs) (hcurv s hs) i j
  exact hderiv.congr
    (fun s hs => hricci s hs)
    (hricci (t : Real) (D.regular_subset t.2))

omit [SigmaCompactSpace M] [T2Space M] in
theorem christoffelVariationCovDerivCoordAt_eq_nablaGammaDtFromNabla2RicInFrame_of_coordinate_identities
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (gInv :
      Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M
        (CoordinateIdx (𝕜 := Real) E))
    (nablaRic :
      Real -> M -> CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E ->
        CoordinateIdx (𝕜 := Real) E -> Real)
    (nabla2Ric :
      Real -> M -> CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E ->
        CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E -> Real)
    (x₀ : M)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (d k i j : CoordinateIdx (𝕜 := Real) E)
    (hginv_mdiff :
      ∀ a b : CoordinateIdx (𝕜 := Real) E,
        MDifferentiableAt I 𝓘(Real, Real)
          (fun y : M => gInv (t : Real) y a b) x₀)
    (hN_mdiff :
      ∀ a b c : CoordinateIdx (𝕜 := Real) E,
        MDifferentiableAt I 𝓘(Real, Real)
          (fun y : M => nablaRic (t : Real) y a b c) x₀)
    (hginv_zero :
      ∀ k l : CoordinateIdx (𝕜 := Real) E,
        inverseMetricCovDerivCompInFrame (I := I) gInv
          (S.family.connection (t : Real)) (coordinateFrameAt (I := I) x₀)
          (coordinateFrameAt_isLocalFrame_one (I := I) x₀)
          (t : Real) x₀ d k l = 0)
    (hnabla2_at :
      ∀ a b c e : CoordinateIdx (𝕜 := Real) E,
        nabla2Ric (t : Real) x₀ a b c e =
          ricciSecondCovDerivCompInFrame
            (I := I) S (coordinateFrameAt (I := I) x₀)
            (coordinateFrameAt_isLocalFrame_one (I := I) x₀) nablaRic
            (t : Real) x₀ a b c e) :
    christoffelVariationCovDerivCoordAt (I := I)
        (S.family.connection (t : Real))
        (christoffelEvolutionRHSInFrame (M := M) gInv nablaRic)
        (t : Real) x₀ d k i j =
      nablaGammaDtFromNabla2RicInFrame (M := M) gInv nabla2Ric
        (t : Real) x₀ d k i j := by
  classical
  let frame := coordinateFrameAt (I := I) x₀
  let hframe := coordinateFrameAt_isLocalFrame_one (I := I) x₀
  have hcalc :
      christoffelVariationCovDerivCoordAt (I := I)
          (S.family.connection (t : Real))
          (christoffelEvolutionRHSInFrame (M := M) gInv nablaRic)
          (t : Real) x₀ d k i j =
        ∑ l : CoordinateIdx (𝕜 := Real) E,
          gInv (t : Real) x₀ k l *
            (-ricciSecondCovDerivCompInFrame
                (I := I) S frame hframe nablaRic (t : Real) x₀ d i j l -
              ricciSecondCovDerivCompInFrame
                (I := I) S frame hframe nablaRic (t : Real) x₀ d j i l +
              ricciSecondCovDerivCompInFrame
                (I := I) S frame hframe nablaRic (t : Real) x₀ d l i j) := by
    let Γ : CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E -> Real :=
      fun up low => DifferentialGeometry.Geometry.Curvature.christoffelCoordAt (I := I)
        (S.family.connection (t : Real)) x₀ d low up
    let G : CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E -> Real :=
      fun a l => gInv (t : Real) x₀ a l
    let dG : CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E -> Real :=
      fun a l => mvfderiv (I := I) (fun y : M => gInv (t : Real) y a l)
        x₀ (frame d x₀)
    let N :
        CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E ->
          CoordinateIdx (𝕜 := Real) E -> Real :=
      fun a b c => nablaRic (t : Real) x₀ a b c
    let dN :
        CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E ->
          CoordinateIdx (𝕜 := Real) E -> Real :=
      fun a b c => mvfderiv (I := I)
        (fun y : M => nablaRic (t : Real) y a b c) x₀ (frame d x₀)
    have hlower_mdiff :
        ∀ a b c : CoordinateIdx (𝕜 := Real) E,
          MDifferentiableAt I 𝓘(Real, Real)
            (fun y : M =>
              christoffelVariationLoweredRHSInFrame nablaRic
                (t : Real) y a b c) x₀ := by
      intro a b c
      have h := ((hN_mdiff a b c).neg.sub (hN_mdiff b a c)).add (hN_mdiff c a b)
      change MDifferentiableAt I 𝓘(Real, Real)
        (fun y : M => christoffelVariationLoweredRHSInFrame nablaRic
          (t : Real) y a b c) x₀ at h
      exact h
    have hlower_deriv :
        ∀ a b c : CoordinateIdx (𝕜 := Real) E,
          mvfderiv (I := I)
              (fun y : M =>
                christoffelVariationLoweredRHSInFrame nablaRic
                  (t : Real) y a b c) x₀ (frame d x₀) =
            lowerRHS dN a b c := by
      intro a b c
      unfold christoffelVariationLoweredRHSInFrame lowerRHS dN
      rw [ricci_mvfderiv_add (I := I) (v := frame d x₀)
        (f := fun y : M => -nablaRic (t : Real) y a b c -
          nablaRic (t : Real) y b a c)
        (g := fun y : M => nablaRic (t : Real) y c a b)
        ((hN_mdiff a b c).neg.sub (hN_mdiff b a c)) (hN_mdiff c a b)]
      rw [ricci_mvfderiv_sub (I := I) (v := frame d x₀)
        (f := fun y : M => -nablaRic (t : Real) y a b c)
        (g := fun y : M => nablaRic (t : Real) y b a c)
        (hN_mdiff a b c).neg (hN_mdiff b a c)]
      rw [ricci_mvfderiv_neg (I := I) (v := frame d x₀)
        (f := fun y : M => nablaRic (t : Real) y a b c)]
    have hgamma_eval :
        ∀ a b c : CoordinateIdx (𝕜 := Real) E,
          christoffelEvolutionRHSInFrame (M := M) gInv nablaRic
              (t : Real) x₀ a b c =
            ∑ l : CoordinateIdx (𝕜 := Real) E,
              G c l * lowerRHS N a b l := by
      intro a b c
      simp [christoffelEvolutionRHSInFrame,
        christoffelVariationLoweredRHSInFrame, lowerRHS, G, N]
    have hgamma_deriv :
        mvfderiv (I := I)
            (fun y : M =>
              christoffelEvolutionRHSInFrame (M := M) gInv nablaRic
                (t : Real) y i j k) x₀ (frame d x₀) =
          ∑ l : CoordinateIdx (𝕜 := Real) E,
            (dG k l * lowerRHS N i j l + G k l * lowerRHS dN i j l) := by
      unfold christoffelEvolutionRHSInFrame
      have hsumfun :
          (fun y : M =>
              ∑ l : CoordinateIdx (𝕜 := Real) E,
                gInv (t : Real) y k l *
                  christoffelVariationLoweredRHSInFrame nablaRic (t : Real) y i j l) =
            ((Finset.univ : Finset (CoordinateIdx (𝕜 := Real) E)).sum
              (fun l y =>
                gInv (t : Real) y k l *
                  christoffelVariationLoweredRHSInFrame nablaRic (t : Real) y i j l)) := by
        ext y
        simp
      rw [hsumfun]
      rw [ricci_mvfderiv_finset_sum (I := I)
        (t := (Finset.univ : Finset (CoordinateIdx (𝕜 := Real) E)))
        (f := fun l y =>
          gInv (t : Real) y k l *
            christoffelVariationLoweredRHSInFrame nablaRic (t : Real) y i j l)
        (x := x₀) (v := frame d x₀)]
      · refine Finset.sum_congr rfl fun l _ => ?_
        rw [ricci_mvfderiv_mul (I := I) (v := frame d x₀)
          (f := fun y : M => gInv (t : Real) y k l)
          (g := fun y : M =>
            christoffelVariationLoweredRHSInFrame nablaRic (t : Real) y i j l)
          (hginv_mdiff k l) (hlower_mdiff i j l)]
        rw [hlower_deriv i j l]
        simp [G, dG, N, lowerRHS, christoffelVariationLoweredRHSInFrame]
        ring
      · intro l _hl
        exact (hginv_mdiff k l).mul (hlower_mdiff i j l)
    have hInv :
        ∀ l : CoordinateIdx (𝕜 := Real) E, covDInv Γ G dG k l = 0 := by
      intro l
      have hz := hginv_zero k l
      simpa [covDInv, Γ, G, dG, inverseMetricCovDerivCompInFrame,
        DifferentialGeometry.Geometry.Curvature.christoffelCoordAt, frame, hframe] using hz
    calc
      christoffelVariationCovDerivCoordAt (I := I)
          (S.family.connection (t : Real))
          (christoffelEvolutionRHSInFrame (M := M) gInv nablaRic)
          (t : Real) x₀ d k i j
          =
        (∑ l : CoordinateIdx (𝕜 := Real) E,
          (dG k l * lowerRHS N i j l + G k l * lowerRHS dN i j l)) +
          (∑ a : CoordinateIdx (𝕜 := Real) E,
            Γ k a * (∑ l : CoordinateIdx (𝕜 := Real) E,
              G a l * lowerRHS N i j l)) -
          (∑ a : CoordinateIdx (𝕜 := Real) E,
            Γ a i * (∑ l : CoordinateIdx (𝕜 := Real) E,
              G k l * lowerRHS N a j l)) -
          (∑ a : CoordinateIdx (𝕜 := Real) E,
            Γ a j * (∑ l : CoordinateIdx (𝕜 := Real) E,
              G k l * lowerRHS N i a l)) := by
            unfold christoffelVariationCovDerivCoordAt
            rw [hgamma_deriv]
            simp [hgamma_eval, Γ, G]
      _ = ∑ l : CoordinateIdx (𝕜 := Real) E,
            G k l * covD3 Γ (lowerRHS N) (lowerRHS dN) i j l := by
            exact raised_contract_covD_of_inv_zero
              (Γ := Γ) (G := G) (dG := dG)
              (B := lowerRHS N) (dB := lowerRHS dN)
              (k := k) (i := i) (j := j) hInv
      _ = ∑ l : CoordinateIdx (𝕜 := Real) E,
          gInv (t : Real) x₀ k l *
            (-ricciSecondCovDerivCompInFrame
                (I := I) S frame hframe nablaRic (t : Real) x₀ d i j l -
              ricciSecondCovDerivCompInFrame
                (I := I) S frame hframe nablaRic (t : Real) x₀ d j i l +
              ricciSecondCovDerivCompInFrame
                (I := I) S frame hframe nablaRic (t : Real) x₀ d l i j) := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [covD3_lowerRHS (Γ := Γ) (N := N) (dN := dN)
              (i := i) (j := j) (l := l)]
            unfold covD3 Γ G N dN ricciSecondCovDerivCompInFrame
            simp [DifferentialGeometry.Geometry.Curvature.christoffelCoordAt, frame]
  rw [hcalc]
  unfold nablaGammaDtFromNabla2RicInFrame
  refine Finset.sum_congr rfl fun l _hl => ?_
  rw [hnabla2_at d i j l, hnabla2_at d j i l, hnabla2_at d l i j]

omit [SigmaCompactSpace M] [T2Space M] in
theorem christoffelVariationCovDerivCoordAt_eq_nablaGammaDtFromNabla2RicInFrame
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (gInv :
      Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M
        (CoordinateIdx (𝕜 := Real) E))
    (nablaRic :
      Real -> M -> CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E ->
        CoordinateIdx (𝕜 := Real) E -> Real)
    (nabla2Ric :
      Real -> M -> CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E ->
        CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E -> Real)
    (x₀ : M)
    (gInvDt :
      Real -> M -> CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E -> Real)
    (hmetricRegularity :
      MetricFrameSpacetimeRegularityInFrameOnLocal
        (I := I) S gInv gInvDt (coordinateFrameAt (I := I) x₀)
        (coordinateFrameSet (I := I) x₀))
    (hnablaRegularity :
      Nabla2RicciComponentsRegularInFrameOnLocal
        (I := I) S (coordinateFrameAt (I := I) x₀)
        (coordinateFrameSet (I := I) x₀)
        (coordinateFrameAt_isLocalFrame_one (I := I) x₀) nablaRic nabla2Ric)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (d k i j : CoordinateIdx (𝕜 := Real) E) :
    christoffelVariationCovDerivCoordAt (I := I)
        (S.family.connection (t : Real))
        (christoffelEvolutionRHSInFrame (M := M) gInv nablaRic)
        (t : Real) x₀ d k i j =
      nablaGammaDtFromNabla2RicInFrame (M := M) gInv nabla2Ric
        (t : Real) x₀ d k i j := by
  classical
  let frame := coordinateFrameAt (I := I) x₀
  let hframe := coordinateFrameAt_isLocalFrame_one (I := I) x₀
  have hx₀ : x₀ ∈ coordinateFrameSet (I := I) x₀ :=
    coordinateFrameAt_mem (I := I) x₀
  have hu : IsOpen (coordinateFrameSet (I := I) x₀) :=
    coordinateFrameSet_open (I := I) x₀
  have hmc : DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I)
      (S.family.connection (t : Real)) (S.family.metric (t : Real)) :=
    DifferentialGeometry.Geometry.Curvature.MetricConnectionFamilyOn.metricCompatibleAt_regular
      (I := I) S.family t
  have hginv_mdiff :
      ∀ a b : CoordinateIdx (𝕜 := Real) E,
        MDifferentiableAt I 𝓘(Real, Real)
          (fun y : M => gInv (t : Real) y a b) x₀ := by
    intro a b
    exact hmetricRegularity.gInv_mdiffAt
      (I := I) S gInv gInvDt frame t hu hx₀ a b
  have hmetric_mdiff :
      ∀ a b : CoordinateIdx (𝕜 := Real) E,
        MDifferentiableAt I 𝓘(Real, Real)
          (fun y : M => metricCompInFrame (I := I) S frame (t : Real) y a b) x₀ := by
    intro a b
    exact hmetricRegularity.metricComp_mdiffAt
      (I := I) S gInv gInvDt frame t hu hx₀ a b
  have hginv_zero :
      ∀ k l : CoordinateIdx (𝕜 := Real) E,
        inverseMetricCovDerivCompInFrame (I := I) gInv
          (S.family.connection (t : Real)) (coordinateFrameAt (I := I) x₀)
          (coordinateFrameAt_isLocalFrame_one (I := I) x₀)
          (t : Real) x₀ d k l = 0 := by
    intro k l
    exact invCovZeroLocal
      (I := I) S gInv (S.family.connection (t : Real)) frame hframe
      hmetricRegularity.nondegenerateGram (t : Real)
      hmc hu hx₀ hginv_mdiff hmetric_mdiff d k l
  have hN_mdiff :
      ∀ a b c : CoordinateIdx (𝕜 := Real) E,
        MDifferentiableAt I 𝓘(Real, Real)
          (fun y : M => nablaRic (t : Real) y a b c) x₀ := by
    intro a b c
    exact hnablaRegularity.first.mdiffAt (t : Real) x₀ hx₀ a b c
  have hnabla2_at :
      ∀ a b c e : CoordinateIdx (𝕜 := Real) E,
        nabla2Ric (t : Real) x₀ a b c e =
          ricciSecondCovDerivCompInFrame
            (I := I) S (coordinateFrameAt (I := I) x₀)
            (coordinateFrameAt_isLocalFrame_one (I := I) x₀) nablaRic
            (t : Real) x₀ a b c e :=
    hnablaRegularity.second (t : Real) x₀ hx₀
  exact christoffelVariationCovDerivCoordAt_eq_nablaGammaDtFromNabla2RicInFrame_of_coordinate_identities
    (I := I) S gInv nablaRic nabla2Ric x₀ t d k i j
    hginv_mdiff hN_mdiff hginv_zero hnabla2_at

omit [SigmaCompactSpace M] in
theorem ricciVariationFormulaInFrameOnLocal_of_coordinate_identities
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (gInv :
      Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M
        (CoordinateIdx (𝕜 := Real) E))
    (nablaRic :
      Real -> M -> CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E ->
        CoordinateIdx (𝕜 := Real) E -> Real)
    (nabla2Ric :
      Real -> M -> CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E ->
        CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E -> Real)
    (Rm13 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor13Section (I := I) (M := M))
    (x₀ : M)
    (hGamma :
      ChristoffelEvolutionEquationInFrameOn (I := I) S gInv
        (coordinateFrameAt (I := I) x₀)
        (coordinateFrameAt_isLocalFrame_one (I := I) x₀) nablaRic)
    (hginv_mdiff :
      ∀ t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D,
        ∀ a b : CoordinateIdx (𝕜 := Real) E,
          MDifferentiableAt I 𝓘(Real, Real)
            (fun y : M => gInv (t : Real) y a b) x₀)
    (hN_mdiff :
      ∀ t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D,
        ∀ a b c : CoordinateIdx (𝕜 := Real) E,
          MDifferentiableAt I 𝓘(Real, Real)
            (fun y : M => nablaRic (t : Real) y a b c) x₀)
    (hginv_zero :
      ∀ t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D,
        ∀ d k l : CoordinateIdx (𝕜 := Real) E,
          inverseMetricCovDerivCompInFrame (I := I) gInv
            (S.family.connection (t : Real)) (coordinateFrameAt (I := I) x₀)
            (coordinateFrameAt_isLocalFrame_one (I := I) x₀)
            (t : Real) x₀ d k l = 0)
    (hnabla2_at :
      ∀ t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D,
        ∀ a b c e : CoordinateIdx (𝕜 := Real) E,
          nabla2Ric (t : Real) x₀ a b c e =
            ricciSecondCovDerivCompInFrame
              (I := I) S (coordinateFrameAt (I := I) x₀)
              (coordinateFrameAt_isLocalFrame_one (I := I) x₀) nablaRic
              (t : Real) x₀ a b c e)
    (hRicTrace : ∀ s : Real, s ∈ D.carrier ->
      DifferentialGeometry.Geometry.Curvature.ricciTensorRealizesRm13Trace (I := I) (S.ricci s)
        (Rm13 s))
    (hRm : ∀ s : Real, s ∈ D.carrier ->
      DifferentialGeometry.Geometry.Curvature.rm13RealizesConnection (I := I)
        (S.family.connection s) (Rm13 s))
    (hcurv : ∀ s : Real, s ∈ D.carrier ->
      DifferentialGeometry.Geometry.Curvature.ConnectionCurvatureCoordAt (I := I)
        (S.family.connection s) x₀)
    (hmix :
      ChristoffelVariationMixedDerivativeInFrameOnRegular (I := I) S
        (coordinateFrameAt (I := I) x₀)
        (coordinateFrameAt_isLocalFrame_one (I := I) x₀)
        (christoffelEvolutionRHSInFrame (M := M) gInv nablaRic)) :
    RicciVariationFormulaInFrameOnLocal (I := I) S
      (coordinateFrameAt (I := I) x₀) ({x₀} : Set M)
      (nablaGammaDtFromNabla2RicInFrame (M := M) gInv nabla2Ric) := by
  classical
  have hvar :
      ChristoffelVariationEquationInFrameOn (I := I) S
        (coordinateFrameAt (I := I) x₀)
        (coordinateFrameAt_isLocalFrame_one (I := I) x₀)
        (christoffelEvolutionRHSInFrame (M := M) gInv nablaRic) := by
    simpa [ChristoffelVariationEquationInFrameOn,
      ChristoffelEvolutionEquationInFrameOn] using hGamma
  have hlocal :=
    ricciVariationFormulaInCoordFrameAt_of_christoffelVariation
      (I := I) S (christoffelEvolutionRHSInFrame (M := M) gInv nablaRic)
      Rm13 x₀ hRicTrace hRm hcurv hvar hmix
  intro t x hx i j
  have hx_eq : x = x₀ := by
    simpa using hx
  subst x
  have hbase := hlocal t x₀ (by simp) i j
  have hsum₁ :
      (∑ a : CoordinateIdx (𝕜 := Real) E,
        christoffelVariationCovDerivCoordAt (I := I)
          (S.family.connection (t : Real))
          (christoffelEvolutionRHSInFrame (M := M) gInv nablaRic)
          (t : Real) x₀ a a i j) =
      ∑ a : CoordinateIdx (𝕜 := Real) E,
        nablaGammaDtFromNabla2RicInFrame (M := M) gInv nabla2Ric
          (t : Real) x₀ a a i j := by
    refine Finset.sum_congr rfl fun a _ha => ?_
    exact christoffelVariationCovDerivCoordAt_eq_nablaGammaDtFromNabla2RicInFrame_of_coordinate_identities
      (I := I) S gInv nablaRic nabla2Ric x₀ t a a i j
      (hginv_mdiff t) (hN_mdiff t) (fun k l => hginv_zero t a k l)
      (hnabla2_at t)
  have hsum₂ :
      (∑ a : CoordinateIdx (𝕜 := Real) E,
        christoffelVariationCovDerivCoordAt (I := I)
          (S.family.connection (t : Real))
          (christoffelEvolutionRHSInFrame (M := M) gInv nablaRic)
          (t : Real) x₀ i a a j) =
      ∑ a : CoordinateIdx (𝕜 := Real) E,
        nablaGammaDtFromNabla2RicInFrame (M := M) gInv nabla2Ric
          (t : Real) x₀ i a a j := by
    refine Finset.sum_congr rfl fun a _ha => ?_
    exact christoffelVariationCovDerivCoordAt_eq_nablaGammaDtFromNabla2RicInFrame_of_coordinate_identities
      (I := I) S gInv nablaRic nabla2Ric x₀ t i a a j
      (hginv_mdiff t) (hN_mdiff t) (fun k l => hginv_zero t i k l)
      (hnabla2_at t)
  have hEq :
      ricciVariationFromConnectionRHSInFrame (M := M)
          (fun τ x d k i j =>
            christoffelVariationCovDerivCoordAt (I := I)
              (S.family.connection τ)
              (christoffelEvolutionRHSInFrame (M := M) gInv nablaRic)
              τ x d k i j)
          (t : Real) x₀ i j =
        ricciVariationFromConnectionRHSInFrame (M := M)
          (nablaGammaDtFromNabla2RicInFrame (M := M) gInv nabla2Ric)
          (t : Real) x₀ i j := by
    unfold ricciVariationFromConnectionRHSInFrame
    change
      (∑ a : CoordinateIdx (𝕜 := Real) E,
        christoffelVariationCovDerivCoordAt (I := I)
          (S.family.connection (t : Real))
          (christoffelEvolutionRHSInFrame (M := M) gInv nablaRic)
          (t : Real) x₀ a a i j) -
        (∑ a : CoordinateIdx (𝕜 := Real) E,
          christoffelVariationCovDerivCoordAt (I := I)
            (S.family.connection (t : Real))
            (christoffelEvolutionRHSInFrame (M := M) gInv nablaRic)
            (t : Real) x₀ i a a j) =
      (∑ a : CoordinateIdx (𝕜 := Real) E,
        nablaGammaDtFromNabla2RicInFrame (M := M) gInv nabla2Ric
          (t : Real) x₀ a a i j) -
        (∑ a : CoordinateIdx (𝕜 := Real) E,
          nablaGammaDtFromNabla2RicInFrame (M := M) gInv nabla2Ric
            (t : Real) x₀ i a a j)
    rw [hsum₁, hsum₂]
  exact hbase.congr_deriv hEq

omit [SigmaCompactSpace M] in
theorem ricciVariationFormulaInCoordFrameAt_of_christoffelEvolution_nabla2
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (gInv :
      Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M
        (CoordinateIdx (𝕜 := Real) E))
    (gInvDt :
      Real -> M -> CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E -> Real)
    (nablaRic :
      Real -> M -> CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E ->
        CoordinateIdx (𝕜 := Real) E -> Real)
    (nabla2Ric :
      Real -> M -> CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E ->
        CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E -> Real)
    (Rm13 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor13Section (I := I) (M := M))
    (x₀ : M)
    (hmetricRegularity :
      MetricFrameSpacetimeRegularityInFrameOnLocal
        (I := I) S gInv gInvDt (coordinateFrameAt (I := I) x₀)
        (coordinateFrameSet (I := I) x₀))
    (hnablaRegularity :
      Nabla2RicciComponentsRegularInFrameOnLocal
        (I := I) S (coordinateFrameAt (I := I) x₀)
        (coordinateFrameSet (I := I) x₀)
        (coordinateFrameAt_isLocalFrame_one (I := I) x₀) nablaRic nabla2Ric)
    (hRicTrace : ∀ s : Real, s ∈ D.carrier ->
      DifferentialGeometry.Geometry.Curvature.ricciTensorRealizesRm13Trace (I := I) (S.ricci s)
        (Rm13 s))
    (hRm : ∀ s : Real, s ∈ D.carrier ->
      DifferentialGeometry.Geometry.Curvature.rm13RealizesConnection (I := I)
        (S.family.connection s) (Rm13 s))
    (hcurv : ∀ s : Real, s ∈ D.carrier ->
      DifferentialGeometry.Geometry.Curvature.ConnectionCurvatureCoordAt (I := I)
        (S.family.connection s) x₀)
    (hmix :
      ChristoffelVariationMixedDerivativeInFrameOnRegular (I := I) S
        (coordinateFrameAt (I := I) x₀)
        (coordinateFrameAt_isLocalFrame_one (I := I) x₀)
        (christoffelEvolutionRHSInFrame (M := M) gInv nablaRic)) :
    RicciVariationFormulaInFrameOnLocal (I := I) S
      (coordinateFrameAt (I := I) x₀) ({x₀} : Set M)
      (nablaGammaDtFromNabla2RicInFrame (M := M) gInv nabla2Ric) := by
  classical
  let frame := coordinateFrameAt (I := I) x₀
  let hframe := coordinateFrameAt_isLocalFrame_one (I := I) x₀
  have hx₀ : x₀ ∈ coordinateFrameSet (I := I) x₀ :=
    coordinateFrameAt_mem (I := I) x₀
  have hu : IsOpen (coordinateFrameSet (I := I) x₀) :=
    coordinateFrameSet_open (I := I) x₀
  have hGamma :
      ChristoffelEvolutionEquationInFrameOn (I := I) S gInv
        (coordinateFrameAt (I := I) x₀)
        (coordinateFrameAt_isLocalFrame_one (I := I) x₀) nablaRic :=
    christoffelEvolution_of_spacetimeSmoothMetric
      (I := I) S hS gInv gInvDt (coordinateFrameAt (I := I) x₀)
      (coordinateFrameAt_isLocalFrame_one (I := I) x₀)
      (coordinateFrameSet_open (I := I) x₀) nablaRic hmetricRegularity
      hnablaRegularity.first.realizes
  have hginv_mdiff :
      ∀ t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D,
        ∀ a b : CoordinateIdx (𝕜 := Real) E,
          MDifferentiableAt I 𝓘(Real, Real)
            (fun y : M => gInv (t : Real) y a b) x₀ := by
    intro t a b
    exact hmetricRegularity.gInv_mdiffAt
      (I := I) S gInv gInvDt frame t hu hx₀ a b
  have hmetric_mdiff :
      ∀ t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D,
        ∀ a b : CoordinateIdx (𝕜 := Real) E,
          MDifferentiableAt I 𝓘(Real, Real)
            (fun y : M => metricCompInFrame (I := I) S frame (t : Real) y a b) x₀ := by
    intro t a b
    exact hmetricRegularity.metricComp_mdiffAt
      (I := I) S gInv gInvDt frame t hu hx₀ a b
  have hginv_zero :
      ∀ t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D,
        ∀ d k l : CoordinateIdx (𝕜 := Real) E,
          inverseMetricCovDerivCompInFrame (I := I) gInv
            (S.family.connection (t : Real)) (coordinateFrameAt (I := I) x₀)
            (coordinateFrameAt_isLocalFrame_one (I := I) x₀)
            (t : Real) x₀ d k l = 0 := by
    intro t d k l
    have hmc : DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I)
        (S.family.connection (t : Real)) (S.family.metric (t : Real)) :=
      DifferentialGeometry.Geometry.Curvature.MetricConnectionFamilyOn.metricCompatibleAt_regular
        (I := I) S.family t
    exact invCovZeroLocal
      (I := I) S gInv (S.family.connection (t : Real)) frame hframe
      hmetricRegularity.nondegenerateGram (t : Real)
      hmc hu hx₀ (hginv_mdiff t) (hmetric_mdiff t) d k l
  have hN_mdiff :
      ∀ t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D,
        ∀ a b c : CoordinateIdx (𝕜 := Real) E,
          MDifferentiableAt I 𝓘(Real, Real)
            (fun y : M => nablaRic (t : Real) y a b c) x₀ := by
    intro t a b c
    exact hnablaRegularity.first.mdiffAt (t : Real) x₀ hx₀ a b c
  have hnabla2_at :
      ∀ t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D,
        ∀ a b c e : CoordinateIdx (𝕜 := Real) E,
          nabla2Ric (t : Real) x₀ a b c e =
            ricciSecondCovDerivCompInFrame
              (I := I) S (coordinateFrameAt (I := I) x₀)
              (coordinateFrameAt_isLocalFrame_one (I := I) x₀) nablaRic
              (t : Real) x₀ a b c e := by
    intro t
    exact hnablaRegularity.second (t : Real) x₀ hx₀
  exact ricciVariationFormulaInFrameOnLocal_of_coordinate_identities
    (I := I) S gInv nablaRic nabla2Ric Rm13 x₀ hGamma
    hginv_mdiff hN_mdiff hginv_zero hnabla2_at
    hRicTrace hRm hcurv hmix

end CoordinateConnectionVariation

end Components

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Ricci/Derivation/ChristoffelCoordinates.lean ======
