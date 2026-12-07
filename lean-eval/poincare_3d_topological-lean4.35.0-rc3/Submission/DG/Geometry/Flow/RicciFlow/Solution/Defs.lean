-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Connection/Smoothness.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Solution/Defs.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Metric.Family.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Submission.DG.Geometry.Connection.LeviCivita.Basic

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Connection/Smoothness.lean ======
section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

namespace DifferentialGeometry.Geometry.Connection

open Bundle
open CovariantDerivative
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {Time : Type*}

section Smoothness

variable [VectorBundle Real E (TangentSpace I : M -> Type _)]

def ConnectionFamilySmooth
    (G : MetricConnectionFamily (I := I) (M := M) Time) : Prop :=
  forall t : Time, ContMDiffCovariantDerivative (G.connection t) ∞


theorem connection_smooth_at_of_connectionFamilySmooth
    (G : MetricConnectionFamily (I := I) (M := M) Time)
    (hG : ConnectionFamilySmooth G) (t : Time) :
    ContMDiffCovariantDerivative (G.connection t) ∞ :=
  hG t


def ConnectionFamilySmoothOn
    {D : RealTimeInterval}
    (G : MetricConnectionFamilyOn (I := I) (M := M) D) : Prop :=
  forall t : RealTimeInterval.FlowTime D, ContMDiffCovariantDerivative (G.connectionAt t) ∞


theorem connection_smooth_at_of_connectionFamilySmoothOn
    {D : RealTimeInterval}
    (G : MetricConnectionFamilyOn (I := I) (M := M) D)
    (hG : ConnectionFamilySmoothOn (I := I) (M := M) G)
    (t : RealTimeInterval.FlowTime D) :
    ContMDiffCovariantDerivative (G.connectionAt t) ∞ :=
  hG t

end Smoothness

end DifferentialGeometry.Geometry.Connection
end
-- ====== end DifferentialGeometry/Geometry/Connection/Smoothness.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Solution/Defs.lean ======
section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

abbrev RicciTensorField (Time : Type*) :=
  Time -> (x : M) -> TangentSpace I x -> TangentSpace I x -> Real

def MetricVariationEquationDerivAt
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    (Ric : RicciTensorField (I := I) (M := M) Real) (t : Real) : Prop :=
  forall (x : M) (X Y : TangentSpace I x),
    HasDerivAt
      (fun s : Real => (G.metric s).inner x X Y)
      ((-2 : Real) * Ric t x X Y)
      t

theorem metric_deriv_eq_neg_two_ricci_of_metricVariationEquationDerivAt
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    (Ric : RicciTensorField (I := I) (M := M) Real) {t : Real}
    (hEq : MetricVariationEquationDerivAt (I := I) G Ric t)
    (x : M) (X Y : TangentSpace I x) :
    deriv (fun s : Real => (G.metric s).inner x X Y) t =
      (-2 : Real) * Ric t x X Y :=
  (hEq x X Y).deriv

section Interval

variable [FiniteDimensional Real E] [CompleteSpace E]
variable [SigmaCompactSpace M] [T2Space M]
variable [IsManifold I 1 M]

def MetricConnectionFamilyVariationEquationOn
    {D : RealTimeInterval}
    (G : MetricConnectionFamilyOn (I := I) (M := M) D)
    (Ric : RicciTensorField (I := I) (M := M) Real) : Prop :=
  forall (t : RealTimeInterval.RegularTime D) (x : M) (X Y : TangentSpace I x),
    HasDerivWithinAt
      (fun s : Real => (G.metric s).inner x X Y)
      ((-2 : Real) * Ric (t : Real) x X Y)
      D.carrier
      (t : Real)

structure MetricEvolutionDataOn (D : RealTimeInterval) where
  family : MetricConnectionFamilyOn (I := I) (M := M) D
  drivingTensor : RicciTensorField (I := I) (M := M) Real

structure IsMetricEvolutionOn
    {D : RealTimeInterval}
    (S : MetricEvolutionDataOn (I := I) (M := M) D) : Prop where
  smoothMetric : MetricFamilySmoothOn (I := I) (M := M) D S.family.metric
  smoothConnection : DifferentialGeometry.Geometry.Connection.ConnectionFamilySmoothOn (I := I)
    (M := M) S.family
  leviCivita : DifferentialGeometry.Geometry.Connection.IsLeviCivitaFamilyOn (I := I) S.family
  equation : MetricConnectionFamilyVariationEquationOn (I := I) S.family S.drivingTensor

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]
    [IsManifold I 1 M] in
theorem metric_derivWithin_eq_neg_two_ricci_of_metricVariationEquationOn
    {D : RealTimeInterval}
    (G : MetricConnectionFamilyOn (I := I) (M := M) D)
    (Ric : RicciTensorField (I := I) (M := M) Real)
    (hEq : MetricConnectionFamilyVariationEquationOn (I := I) G Ric)
    (t : RealTimeInterval.RegularTime D) (x : M) (X Y : TangentSpace I x) :
    HasDerivWithinAt
      (fun s : Real => (G.metric s).inner x X Y)
      ((-2 : Real) * Ric (t : Real) x X Y)
      D.carrier
      (t : Real) :=
  hEq t x X Y

omit [SigmaCompactSpace M] [T2Space M] [IsManifold I 1 M] in
theorem metric_derivWithin_eq_neg_two_drivingTensor_of_isMetricEvolutionOn
    {D : RealTimeInterval}
    (S : MetricEvolutionDataOn (I := I) (M := M) D)
    (hS : IsMetricEvolutionOn (I := I) S)
    (t : RealTimeInterval.RegularTime D) (x : M) (X Y : TangentSpace I x) :
    HasDerivWithinAt
      (fun s : Real => (S.family.metric s).inner x X Y)
      ((-2 : Real) * S.drivingTensor (t : Real) x X Y)
      D.carrier
      (t : Real) :=
  hS.equation t x X Y

end Interval

end DifferentialGeometry.PDE.RicciFlow
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Solution/Defs.lean ======
