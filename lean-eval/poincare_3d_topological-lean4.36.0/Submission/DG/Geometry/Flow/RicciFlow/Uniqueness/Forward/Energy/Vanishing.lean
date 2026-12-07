-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Energy/Basic.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Energy/IntegrationByParts.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Energy/Inequality.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Energy/Vanishing.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Uniqueness.Forward.Data.DifferenceFields
import Submission.DG.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricDeriv
import Submission.DG.Analysis.Integration.Measure.Family.LocalVariation
import Submission.DG.Geometry.Flow.RicciFlow.Uniqueness.Forward.Curvature.Difference
import Submission.DG.Analysis.Elliptic.ConnectionLaplacian.IntegrationByParts.Divergence
import Submission.DG.Geometry.Connection.ChartTensorNabla.Agreement.Tensor0SRSCovariantDerivativeAgreement
import Submission.DG.Geometry.Connection.ChartTensorNabla.Agreement.Nabla0SFunAgreement
import Submission.DG.Geometry.Curvature.RoughLaplacian.Commutator.GradientField
import Submission.DG.Geometry.Curvature.Components.RicciIdentity
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.Linearization
import Submission.DG.Analysis.Spectral.Tensor.Variational.PreHilbert
import Submission.DG.Geometry.Connection.MetricCompatibility.Commutation.ParallelNaturality
import Submission.DG.Geometry.Flow.RicciFlow.Uniqueness.Forward.Curvature.Bounds
import Submission.DG.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricIneq
import Submission.DG.Geometry.Metric.TensorInner.FiberNorm.Inner
import Submission.DG.Geometry.Connection.MetricCompatibility.Tensor.Lowering
import Submission.DG.Geometry.Curvature.Bounds.RicciOperatorNorm
import Submission.DG.Geometry.Metric.PointwiseInner.Algebra
import Submission.DG.Analysis.Integration.Measure.Riemannian.Properties
import Submission.DG.Analysis.ODE.Gronwall.ClosedEdge

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Energy/Basic.lean ======
section



set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open DifferentialGeometry.TensorMetric
  (metricDiffAt metricDiffAt_apply metricDiffSq)

open Bundle Manifold MeasureTheory Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [T2Space M]

section MovingNorm

def movingReact0S (g : SmoothRiemannianMetric I M) (x : M) (s : Nat)
    (Q : Tensor0SSpace 2 I x) (W : Tensor0SSpace s I x) : Real :=
  metricVariationContract
    (basisInvMetric (I := I) g x (Module.finBasis Real (TangentSpace I x)))
    (fun i j =>
      Q (fun a : Fin 2 =>
        if a = 0 then Module.finBasis Real (TangentSpace I x) i
        else Module.finBasis Real (TangentSpace I x) j))
    (fun I0 =>
      tensor0SComponent (I := I) W
        (fun i => Module.finBasis Real (TangentSpace I x) i) I0)
    (fun J0 =>
      tensor0SComponent (I := I) W
        (fun i => Module.finBasis Real (TangentSpace I x) i) J0)

omit [T2Space M] in
theorem normSq0S_moving_deriv {s : Nat} {x : M} {t : Real}
    (g : Real → SmoothRiemannianMetric I M)
    (Q : Tensor0SSpace 2 I x)
    (T : Real → Tensor0SSpace s I x) (Tdot : Tensor0SSpace s I x)
    (hg : ∀ X Y : TangentSpace I x,
      HasDerivAt (fun r : Real => (g r).inner x X Y)
        ((-2 : Real) * Q (fun a : Fin 2 => if a = 0 then X else Y)) t)
    (hT : ∀ v : Fin s → TangentSpace I x,
      HasDerivAt (fun r : Real => T r v) (Tdot v) t) :
    HasDerivAt (fun r : Real => normSq0S (I := I) (g r) x s (T r))
      (movingReact0S (I := I) (g t) x s Q (T t) +
        2 * inner0S (I := I) (g t) x s Tdot (T t)) t := by
  classical
  let basis : Module.Basis
      (Fin (Module.finrank Real (TangentSpace I x))) Real (TangentSpace I x) :=
    Module.finBasis Real (TangentSpace I x)
  let gInv : Real →
      Fin (Module.finrank Real (TangentSpace I x)) →
      Fin (Module.finrank Real (TangentSpace I x)) → Real := fun r =>
    basisInvMetric (I := I) (g r) x basis
  let ric :
      Fin (Module.finrank Real (TangentSpace I x)) →
      Fin (Module.finrank Real (TangentSpace I x)) → Real := fun i j =>
    Q (fun a : Fin 2 => if a = 0 then basis i else basis j)
  let gInvDt :
      Fin (Module.finrank Real (TangentSpace I x)) →
      Fin (Module.finrank Real (TangentSpace I x)) → Real := fun i j =>
    -(∑ p, ∑ q, gInv t i p * ((-2 : Real) * ric p q) * gInv t q j)
  let Tdt : (Fin s → Fin (Module.finrank Real (TangentSpace I x))) → Real := fun I0 =>
    tensor0SComponent (I := I) Tdot (fun i => basis i) I0
  have hinvAll (r : Real) :
      MetricInverseInBasis (I := I) (g r) x basis (gInv r) := by
    simpa [gInv] using basisInvMetric_isInverse (I := I) (g r) x basis
  have hgInv (i j : Fin (Module.finrank Real (TangentSpace I x))) :
      HasDerivWithinAt (fun r : Real => gInv r i j) (gInvDt i j) Set.univ t := by
    simpa [gInv, gInvDt, ric] using
      (hasDerivAt_basisInvMetric (I := I) g
        (fun p q => (-2 : Real) * ric p q) basis
        (fun p q => by simpa [ric] using hg (basis p) (basis q)) i j)
  have hTcomp (I0 : Fin s → Fin (Module.finrank Real (TangentSpace I x))) :
      HasDerivWithinAt
        (fun r : Real => tensor0SComponent (I := I) (T r) (fun i => basis i) I0)
        (Tdt I0) Set.univ t :=
    (hT fun a => basis (I0 a)).hasDerivWithinAt
  have hTdot (I0 : Fin s → Fin (Module.finrank Real (TangentSpace I x))) :
      tensor0SComponent (I := I) Tdot (fun i => basis i) I0 = Tdt I0 := rfl
  have hflow (i j : Fin (Module.finrank Real (TangentSpace I x))) :
      gInvDt i j = 2 * (∑ p, ∑ q, gInv t i p * gInv t j q * ric p q) := by
    have hterm :
        (∑ p, ∑ q, gInv t i p * ((-2 : Real) * ric p q) * gInv t q j) =
          ∑ p, ∑ q, (-2 : Real) * (gInv t i p * gInv t j q * ric p q) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [gInv]
      rw [basisInvMetric_symm (I := I) (g t) x basis q j]
      ring
    have hfactor :
        (∑ p, ∑ q, (-2 : Real) * (gInv t i p * gInv t j q * ric p q)) =
          (-2 : Real) * (∑ p, ∑ q, gInv t i p * gInv t j q * ric p q) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
    simp only [gInvDt]
    rw [hterm, hfactor]
    ring
  have hbase :=
    hasDerivWithinAt_normSq0S_of_metric_variation (I := I) (s := s) (u := Set.univ) (t := t)
      g gInv gInvDt ric T Tdt Tdot basis hinvAll hgInv hTcomp hTdot hflow
  exact hbase.hasDerivAt (by simp)

end MovingNorm

section Carriers

def metricDiffDot (g₁ g₂ : Real → SmoothRiemannianMetric I M) (t : Real) (x : M) :
    Tensor0SSpace 2 I x :=
  (-2 : Real) •
    (metricRicciAt (I := I) (g₁ t) x - metricRicciAt (I := I) (g₂ t) x)

omit [T2Space M] in
theorem metricDifference_hasDerivAt
    (g₁ g₂ : Real → SmoothRiemannianMetric I M) {x : M} {t : Real}
    (hPDE₁ : ∀ X Y : TangentSpace I x,
      HasDerivAt (fun r : Real => (g₁ r).inner x X Y)
        ((-2 : Real) * metricRicciAt (I := I) (g₁ t) x
          (fun a : Fin 2 => if a = 0 then X else Y)) t)
    (hPDE₂ : ∀ X Y : TangentSpace I x,
      HasDerivAt (fun r : Real => (g₂ r).inner x X Y)
        ((-2 : Real) * metricRicciAt (I := I) (g₂ t) x
          (fun a : Fin 2 => if a = 0 then X else Y)) t)
    (v : Fin 2 → TangentSpace I x) :
    HasDerivAt (fun r : Real => metricDiffAt (I := I) (g₁ r) (g₂ r) x v)
      (metricDiffDot (I := I) g₁ g₂ t x v) t := by
  classical
  have hslots :
      (fun a : Fin 2 => if a = 0 then v 0 else v 1) = v := by
    funext a
    fin_cases a <;> simp
  have hsub := (hPDE₁ (v 0) (v 1)).sub (hPDE₂ (v 0) (v 1))
  have hfun :
      (fun r : Real => metricDiffAt (I := I) (g₁ r) (g₂ r) x v) =
        fun r : Real => (g₁ r).inner x (v 0) (v 1) - (g₂ r).inner x (v 0) (v 1) := by
    funext r
    exact metricDiffAt_apply (I := I) (g₁ r) (g₂ r) x v
  have hval :
      metricDiffDot (I := I) g₁ g₂ t x v =
        (-2 : Real) * metricRicciAt (I := I) (g₁ t) x
            (fun a : Fin 2 => if a = 0 then v 0 else v 1) -
          (-2 : Real) * metricRicciAt (I := I) (g₂ t) x
            (fun a : Fin 2 => if a = 0 then v 0 else v 1) := by
    have hsmul :
        metricDiffDot (I := I) g₁ g₂ t x v =
          (-2 : Real) •
            ((metricRicciAt (I := I) (g₁ t) x -
                metricRicciAt (I := I) (g₂ t) x) v) :=
      Tensor0SSpace.smul_apply (I := I) 2 x (-2 : Real)
        (metricRicciAt (I := I) (g₁ t) x - metricRicciAt (I := I) (g₂ t) x) v
    have hdiff :
        (metricRicciAt (I := I) (g₁ t) x - metricRicciAt (I := I) (g₂ t) x) v =
          metricRicciAt (I := I) (g₁ t) x v - metricRicciAt (I := I) (g₂ t) x v :=
      Tensor0SSpace.sub_apply (I := I) 2 x
        (metricRicciAt (I := I) (g₁ t) x) (metricRicciAt (I := I) (g₂ t) x) v
    rw [hsmul, hdiff, hslots]
    simp only [smul_eq_mul]
    ring
  rw [hfun, hval]
  exact hsub

end Carriers

section EnergyDefinitions

variable [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

def forwardUniqueDensity (g₁ g₂ : Real → SmoothRiemannianMetric I M) (t : Real) (x : M) :
    Real :=
  metricDiffSq (I := I) (g₁ t) (g₂ t) x + connectionDifferenceSq (I := I) (g₁ t) (g₂ t) x +
    rmDiffSq (I := I) (g₁ t) (g₂ t) x

def forwardUniqueEnergy (g₁ g₂ : Real → SmoothRiemannianMetric I M) (t : Real) : Real :=
  ∫ x, forwardUniqueDensity (I := I) g₁ g₂ t x
    ∂(riemannianMeasureFamily (I := I) (M := M) g₁ t)

def forwardUniqueDensityDot
    (g₁ g₂ : Real → SmoothRiemannianMetric I M)
    (Adot : Real → (x : M) → Tensor0SSpace 3 I x)
    (Sdot : Real → (x : M) → Tensor0SSpace 4 I x)
    (t : Real) (x : M) : Real :=
  (movingReact0S (I := I) (g₁ t) x 2 (metricRicciAt (I := I) (g₁ t) x)
      (metricDiffAt (I := I) (g₁ t) (g₂ t) x) +
    2 * inner0S (I := I) (g₁ t) x 2 (metricDiffDot (I := I) g₁ g₂ t x)
      (metricDiffAt (I := I) (g₁ t) (g₂ t) x)) +
  (movingReact0S (I := I) (g₁ t) x 3 (metricRicciAt (I := I) (g₁ t) x)
      (connectionDifferenceLowAt (I := I) (g₁ t) (g₂ t) x) +
    2 * inner0S (I := I) (g₁ t) x 3 (Adot t x)
      (connectionDifferenceLowAt (I := I) (g₁ t) (g₂ t) x)) +
  (movingReact0S (I := I) (g₁ t) x 4 (metricRicciAt (I := I) (g₁ t) x)
      (rmDiffLowAt (I := I) (g₁ t) (g₂ t) x) +
    2 * inner0S (I := I) (g₁ t) x 4 (Sdot t x)
      (rmDiffLowAt (I := I) (g₁ t) (g₂ t) x))

def forwardUniqueRate
    (g₁ g₂ : Real → SmoothRiemannianMetric I M)
    (Adot : Real → (x : M) → Tensor0SSpace 3 I x)
    (Sdot : Real → (x : M) → Tensor0SSpace 4 I x)
    (t : Real) : Real :=
  ∫ x, forwardUniqueDensityDot (I := I) g₁ g₂ Adot Sdot t x +
      (1 / 2 : Real) * traceTimeDerivMetric (I := I) g₁ t x *
        forwardUniqueDensity (I := I) g₁ g₂ t x
    ∂(riemannianMeasureFamily (I := I) (M := M) g₁ t)

end EnergyDefinitions

section Energy

variable [CompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [CompactSpace M] [T2Space M] in
theorem density_hasDerivAt
    (g₁ g₂ : Real → SmoothRiemannianMetric I M)
    (Adot : Real → (x : M) → Tensor0SSpace 3 I x)
    (Sdot : Real → (x : M) → Tensor0SSpace 4 I x)
    {x : M} {t : Real}
    (hPDE₁ : ∀ X Y : TangentSpace I x,
      HasDerivAt (fun r : Real => (g₁ r).inner x X Y)
        ((-2 : Real) * metricRicciAt (I := I) (g₁ t) x
          (fun a : Fin 2 => if a = 0 then X else Y)) t)
    (hPDE₂ : ∀ X Y : TangentSpace I x,
      HasDerivAt (fun r : Real => (g₂ r).inner x X Y)
        ((-2 : Real) * metricRicciAt (I := I) (g₂ t) x
          (fun a : Fin 2 => if a = 0 then X else Y)) t)
    (hA : ∀ v : Fin 3 → TangentSpace I x,
      HasDerivAt (fun r : Real => connectionDifferenceLowAt (I := I) (g₁ r) (g₂ r) x v)
        (Adot t x v) t)
    (hS : ∀ v : Fin 4 → TangentSpace I x,
      HasDerivAt (fun r : Real => rmDiffLowAt (I := I) (g₁ r) (g₂ r) x v)
        (Sdot t x v) t) :
    HasDerivAt (fun r : Real => forwardUniqueDensity (I := I) g₁ g₂ r x)
      (forwardUniqueDensityDot (I := I) g₁ g₂ Adot Sdot t x) t := by
  have hh :
      HasDerivAt (fun r : Real => metricDiffSq (I := I) (g₁ r) (g₂ r) x)
        (movingReact0S (I := I) (g₁ t) x 2 (metricRicciAt (I := I) (g₁ t) x)
            (metricDiffAt (I := I) (g₁ t) (g₂ t) x) +
          2 * inner0S (I := I) (g₁ t) x 2 (metricDiffDot (I := I) g₁ g₂ t x)
            (metricDiffAt (I := I) (g₁ t) (g₂ t) x)) t :=
    normSq0S_moving_deriv (I := I) g₁ (metricRicciAt (I := I) (g₁ t) x)
      (fun r => metricDiffAt (I := I) (g₁ r) (g₂ r) x)
      (metricDiffDot (I := I) g₁ g₂ t x) hPDE₁
      (metricDifference_hasDerivAt (I := I) g₁ g₂ hPDE₁ hPDE₂)
  have hA' :
      HasDerivAt (fun r : Real => connectionDifferenceSq (I := I) (g₁ r) (g₂ r) x)
        (movingReact0S (I := I) (g₁ t) x 3 (metricRicciAt (I := I) (g₁ t) x)
            (connectionDifferenceLowAt (I := I) (g₁ t) (g₂ t) x) +
          2 * inner0S (I := I) (g₁ t) x 3 (Adot t x)
            (connectionDifferenceLowAt (I := I) (g₁ t) (g₂ t) x)) t :=
    normSq0S_moving_deriv (I := I) g₁ (metricRicciAt (I := I) (g₁ t) x)
      (fun r => connectionDifferenceLowAt (I := I) (g₁ r) (g₂ r) x) (Adot t x) hPDE₁ hA
  have hS' :
      HasDerivAt (fun r : Real => rmDiffSq (I := I) (g₁ r) (g₂ r) x)
        (movingReact0S (I := I) (g₁ t) x 4 (metricRicciAt (I := I) (g₁ t) x)
            (rmDiffLowAt (I := I) (g₁ t) (g₂ t) x) +
          2 * inner0S (I := I) (g₁ t) x 4 (Sdot t x)
            (rmDiffLowAt (I := I) (g₁ t) (g₂ t) x)) t :=
    normSq0S_moving_deriv (I := I) g₁ (metricRicciAt (I := I) (g₁ t) x)
      (fun r => rmDiffLowAt (I := I) (g₁ r) (g₂ r) x) (Sdot t x) hPDE₁ hS
  exact (hh.add hA').add hS'

theorem forwardUniqueEnergy_hasDerivAt
    (g₁ g₂ : Real → SmoothRiemannianMetric I M)
    (Adot : Real → (x : M) → Tensor0SSpace 3 I x)
    (Sdot : Real → (x : M) → Tensor0SSpace 4 I x)
    {U : Set Real} {t : Real} (hU : IsOpen U) (ht : t ∈ U)
    (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank Real E)),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g₁ p.1) x₀ p.2 i j)
        (U ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hdens : ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
      (fun p : Real × M => forwardUniqueDensity (I := I) g₁ g₂ p.1 p.2)
      (U ×ˢ (Set.univ : Set M)))
    (hPDE₁ : ∀ (x : M) (X Y : TangentSpace I x),
      HasDerivAt (fun r : Real => (g₁ r).inner x X Y)
        ((-2 : Real) * metricRicciAt (I := I) (g₁ t) x
          (fun a : Fin 2 => if a = 0 then X else Y)) t)
    (hPDE₂ : ∀ (x : M) (X Y : TangentSpace I x),
      HasDerivAt (fun r : Real => (g₂ r).inner x X Y)
        ((-2 : Real) * metricRicciAt (I := I) (g₂ t) x
          (fun a : Fin 2 => if a = 0 then X else Y)) t)
    (hA : ∀ (x : M) (v : Fin 3 → TangentSpace I x),
      HasDerivAt (fun r : Real => connectionDifferenceLowAt (I := I) (g₁ r) (g₂ r) x v)
        (Adot t x v) t)
    (hS : ∀ (x : M) (v : Fin 4 → TangentSpace I x),
      HasDerivAt (fun r : Real => rmDiffLowAt (I := I) (g₁ r) (g₂ r) x v)
        (Sdot t x v) t) :
    HasDerivAt (forwardUniqueEnergy (I := I) (M := M) g₁ g₂)
      (forwardUniqueRate (I := I) (M := M) g₁ g₂ Adot Sdot t) t := by
  have hbase := first_var_joint (I := I) (M := M) hU ht hgram hdens
  have hval :
      (∫ x, (deriv (fun s : Real => forwardUniqueDensity (I := I) g₁ g₂ s x) t +
            (1 / 2 : Real) * traceTimeDerivMetric (I := I) g₁ t x *
              forwardUniqueDensity (I := I) g₁ g₂ t x)
          ∂(riemannianMeasureFamily (I := I) (M := M) g₁ t)) =
        forwardUniqueRate (I := I) (M := M) g₁ g₂ Adot Sdot t := by
    simp only [forwardUniqueRate]
    refine integral_congr_ae ?_
    filter_upwards with x
    rw [(density_hasDerivAt (I := I) g₁ g₂ Adot Sdot
      (hPDE₁ x) (hPDE₂ x) (hA x) (hS x)).deriv]
  exact hbase.congr_deriv hval

end Energy

end DifferentialGeometry.PDE.RicciFlow

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Energy/Basic.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Energy/IntegrationByParts.lean ======
section


noncomputable section

set_option autoImplicit false

open Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [T2Space M]
variable [CompactSpace M] [I.Boundaryless]

section Lift

variable {s : ℕ}

def ccLift0S (g : SmoothRiemannianMetric I M)
    (T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s) :
    SmoothCcTensor g 0 s where
  toSection := unitScalarRSLiftCₛ (I := I) (M := M) T
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
@[simp] theorem ccLift0S_toSection (g : SmoothRiemannianMetric I M)
    (T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s) (x : M) :
    (ccLift0S (I := I) g T).toSection x =
      unitScalarRSLiftSection (I := I) (M := M) (fun y : M => T y) x := rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem ccLift0S_unit (g : SmoothRiemannianMetric I M)
    (T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s) (x : M) :
    (show Tensor0SSpace 0 I x →L[Real] Tensor0SSpace s I x from
        (ccLift0S (I := I) g T).toSection x)
        (unitZeroSec (I := I) (M := M) x) = T x :=
  unitScalarRSLiftSection_apply_unit (I := I) (M := M) (fun y : M => T y) x

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
@[simp] theorem ccLift0S_unitModel (g : SmoothRiemannianMetric I M)
    (T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s) (x : M) :
    unitModel (I := I) (M := M) g s (ccLift0S (I := I) g T) x =
      Tensor0SSpace.toModel (T x) := by
  change Tensor0SSpace.toModel
      ((show Tensor0SSpace 0 I x →L[Real] Tensor0SSpace s I x from
        (ccLift0S (I := I) g T).toSection x)
        (unitZeroSec (I := I) (M := M) x)) = Tensor0SSpace.toModel (T x)
  rw [ccLift0S_unit]

end Lift

section Identification

variable {s : ℕ}

omit [NeZero (Module.finrank ℝ E)] in
theorem covDerivLift_unit (g : SmoothRiemannianMetric I M)
    (T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (x : M) (v : TangentSpace I x) (slots : Fin s → TangentSpace I x) :
    (show Tensor0SSpace 0 I x →L[Real] Tensor0SSpace s I x from
        TensorRSNabla.tensorRSCovariantDerivative I M 0 s (LeviCivita (I := I) g)
          (fun y : M => (ccLift0S (I := I) g T).toSection y) x v)
        (unitZeroSec (I := I) (M := M) x) slots =
      metricNabla0S (I := I) g T x (Fin.cons v slots) := by
  classical
  obtain ⟨X, hX⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
    (F := E) (V := (TangentSpace I : M → Type _)) x v
  subst hX
  have hsec : (fun y : M =>
      (show Tensor0SSpace 0 I y →L[Real] Tensor0SSpace s I y from
        (ccLift0S (I := I) g T).toSection y) (unitZeroSec (I := I) (M := M) y)) =
      (fun y : M => T y) := by
    funext y
    exact ccLift0S_unit (I := I) g T y
  have key :
      (show Tensor0SSpace 0 I x →L[Real] Tensor0SSpace s I x from
        TensorRSNabla.tensorRSCovariantDerivative I M 0 s (LeviCivita (I := I) g)
          (fun y : M => (ccLift0S (I := I) g T).toSection y) x (X x))
        (unitZeroSec (I := I) (M := M) x) =
      nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s
        (LeviCivita (I := I) g) X T x := by
    rw [covDeriv_unit_eval_eq (I := I) (M := M) g s
      (ccLift0S (I := I) g T).toSection x (X x)]
    rw [hsec]
    exact (nabla0SFun_eq_tensor0SCovariantDerivative (I := I) g s X T x).symm
  have hslot :
      nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s
          (LeviCivita (I := I) g) X T x slots =
        metricNabla0S (I := I) g T x (Fin.cons (X x) slots) :=
    (totalNabla0SFun_apply_section (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s
      (LeviCivita (I := I) g) X T x slots).symm
  exact (congrArg (fun A : Tensor0SSpace s I x => A slots) key).trans hslot

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] [I.Boundaryless] in
private theorem tensor0SSum_apply {x : M} {s : ℕ} {ι : Type*} (t : Finset ι)
    (F : ι → Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x)
    (m : Fin s → TangentSpace I x) :
    (∑ i ∈ t, F i) m = ∑ i ∈ t, F i m := by
  classical
  refine Finset.cons_induction_on t ?_ ?_
  · rfl
  · intro a u ha ih
    rw [Finset.sum_cons, Finset.sum_cons, ← ih]
    rfl

omit [T2Space M] [CompactSpace M] [I.Boundaryless] in
private theorem orthoBasisAt (g : SmoothRiemannianMetric I M) (x : M) :
    ∃ frame : Module.Basis (Fin (Module.finrank Real E)) Real (TangentSpace I x),
      (∀ i, frame i = smoothOrthoFrame (I := I) g x i x) ∧
      (∀ i j, g.inner x (frame i) (frame j) = if i = j then (1 : Real) else 0) := by
  classical
  have hON : ∀ i j, g.inner x
      (smoothOrthoFrame (I := I) g x i x) (smoothOrthoFrame (I := I) g x j x) =
      if i = j then (1 : Real) else 0 :=
    fun i j => smoothOrthoFrame_orthonormal_at_center (I := I) g x i j
  have hli : LinearIndependent Real
      (fun i : Fin (Module.finrank Real E) => smoothOrthoFrame (I := I) g x i x) := by
    rw [linearIndependent_iff']
    intro fs c hsum k hk
    have hzero : g.inner x (smoothOrthoFrame (I := I) g x k x)
        (∑ j ∈ fs, c j • smoothOrthoFrame (I := I) g x j x) = 0 := by
      rw [hsum]; simp
    rw [map_sum] at hzero
    have hpull : ∀ j ∈ fs,
        g.inner x (smoothOrthoFrame (I := I) g x k x)
          (c j • smoothOrthoFrame (I := I) g x j x) =
        c j * (if k = j then (1 : Real) else 0) := by
      intro j _
      rw [(g.inner x (smoothOrthoFrame (I := I) g x k x)).map_smul
        (c j) (smoothOrthoFrame (I := I) g x j x), smul_eq_mul, hON k j]
    rw [Finset.sum_congr rfl hpull] at hzero
    rw [Finset.sum_eq_single_of_mem k hk] at hzero
    · rw [ite_eq_left rfl, mul_one] at hzero
      exact hzero
    · intro j _ hjk
      rw [ite_eq_right (fun h => hjk h.symm), mul_zero]
  have hcard : Fintype.card (Fin (Module.finrank Real E)) =
      Module.finrank Real (TangentSpace I x) := by
    change Fintype.card (Fin (Module.finrank Real E)) = Module.finrank Real E
    exact Fintype.card_fin _
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hli hcard, ?_, ?_⟩
  · intro i
    change (basisOfLinearIndependentOfCardEqFinrank hli hcard :
      Fin (Module.finrank Real E) → TangentSpace I x) i =
        smoothOrthoFrame (I := I) g x i x
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  · intro i j
    rw [show (basisOfLinearIndependentOfCardEqFinrank hli hcard :
          Fin (Module.finrank Real E) → TangentSpace I x) i =
            smoothOrthoFrame (I := I) g x i x from by
          rw [coe_basisOfLinearIndependentOfCardEqFinrank],
      show (basisOfLinearIndependentOfCardEqFinrank hli hcard :
          Fin (Module.finrank Real E) → TangentSpace I x) j =
            smoothOrthoFrame (I := I) g x j x from by
          rw [coe_basisOfLinearIndependentOfCardEqFinrank]]
    exact hON i j

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] [I.Boundaryless] in
private theorem traceFirstTwo_eq_frame_sum (g : SmoothRiemannianMetric I M) {x : M}
    (frame : Module.Basis (Fin (Module.finrank Real E)) Real (TangentSpace I x))
    (hON : ∀ i j, g.inner x (frame i) (frame j) = if i = j then (1 : Real) else 0)
    (A : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) (s + 2) x)
    (slots : Fin s → TangentSpace I x) :
    metricTraceFirstTwo0SAt (I := I) g A slots =
      ∑ i : Fin (Module.finrank Real E), A (Fin.cons (frame i) (Fin.cons (frame i) slots)) := by
  classical
  rw [metricTraceFirstTwo0SAt_eq_sum_basis (I := I) g frame
    (fun a k => if a = k then (1 : Real) else 0)
    (DifferentialGeometry.Tensor0SBundle.metricInverseInBasis_of_orthonormal (I := I) g frame hON) A slots]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · change (if i = i then (1 : Real) else 0) *
        A (metricTraceInput (I := I) (frame i) (frame i) slots) = _
    rw [ite_eq_left rfl, one_mul]
    rfl
  · intro j _ hji
    change (if i = j then (1 : Real) else 0) *
        A (metricTraceInput (I := I) (frame i) (frame j) slots) = 0
    rw [ite_eq_right (fun h => hji h.symm), zero_mul]

theorem covDivLift_unit (g : SmoothRiemannianMetric I M)
    (V : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 1)) (x : M) :
    (show Tensor0SSpace 0 I x →L[Real] Tensor0SSpace s I x from
        (covDivergence (I := I) (M := M) g s (ccLift0S (I := I) g V)).toSection x)
        (unitZeroSec (I := I) (M := M) x) =
      covDiv0SField (I := I) g V x := by
  classical
  obtain ⟨frame, hfr, hON⟩ := orthoBasisAt (I := I) g x
  have hraw : (covDivergence (I := I) (M := M) g s (ccLift0S (I := I) g V)).toSection x =
      ∑ i : Fin (Module.finrank Real E),
        (show Tensor0SSpace 0 I x →L[Real] Tensor0SSpace s I x from
          covDivergenceBilinear (I := I) (M := M) g s (ccLift0S (I := I) g V) x
            (smoothOrthoFrame (I := I) g x i x) (smoothOrthoFrame (I := I) g x i x)) := rfl
  rw [hraw, sum_apply]
  refine DFunLike.ext _ _ fun slots => ?_
  have hterm : ∀ i : Fin (Module.finrank Real E),
      (show Tensor0SSpace 0 I x →L[Real] Tensor0SSpace s I x from
        covDivergenceBilinear (I := I) (M := M) g s (ccLift0S (I := I) g V) x
          (smoothOrthoFrame (I := I) g x i x) (smoothOrthoFrame (I := I) g x i x))
        (unitZeroSec (I := I) (M := M) x) slots =
      metricNabla0S (I := I) g V x
        (Fin.cons (frame i) (Fin.cons (frame i) slots)) := by
    intro i
    have hsmooth : MDifferentiableAt I (I.prod 𝓘(Real, E))
        (fun z : M => TotalSpace.mk' E (E := fun w : M => TangentSpace I w) z
          (smoothOrthoFrame (I := I) g x i z)) x :=
      (smoothOrthoFrame_smooth (I := I) g x i).contMDiffAt.mdifferentiableAt (by simp)
    rw [codiffPsi_apply (I := I) (M := M) g s (ccLift0S (I := I) g V) x hsmooth hsmooth]
    have hcontract :
        (show Tensor0SSpace 0 I x →L[Real] Tensor0SSpace s I x from
          contractCovariant 0 s x (smoothOrthoFrame (I := I) g x i x)
            (TensorRSNabla.tensorRSCovariantDerivative I M 0 (s + 1) (LeviCivita (I := I) g)
              (fun z : M => (ccLift0S (I := I) g V).toSection z) x
              (smoothOrthoFrame (I := I) g x i x)))
          (unitZeroSec (I := I) (M := M) x) slots =
        (show Tensor0SSpace 0 I x →L[Real] Tensor0SSpace (s + 1) I x from
          TensorRSNabla.tensorRSCovariantDerivative I M 0 (s + 1) (LeviCivita (I := I) g)
            (fun z : M => (ccLift0S (I := I) g V).toSection z) x
            (smoothOrthoFrame (I := I) g x i x))
          (unitZeroSec (I := I) (M := M) x)
          (Fin.cons (smoothOrthoFrame (I := I) g x i x) slots) := rfl
    rw [hcontract, hfr i]
    exact covDerivLift_unit (I := I) g V x (smoothOrthoFrame (I := I) g x i x)
      (Fin.cons (smoothOrthoFrame (I := I) g x i x) slots)
  rw [tensor0SSum_apply (I := I) (M := M) Finset.univ
    (fun i : Fin (Module.finrank Real E) =>
      (show Tensor0SSpace 0 I x →L[Real] Tensor0SSpace s I x from
        covDivergenceBilinear (I := I) (M := M) g s (ccLift0S (I := I) g V) x
          (smoothOrthoFrame (I := I) g x i x) (smoothOrthoFrame (I := I) g x i x))
        (unitZeroSec (I := I) (M := M) x)) slots]
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  rw [covDiv0SField, metricTraceFirstTwoField_apply, metricTraceFirstTwo0STensor_apply]
  exact (traceFirstTwo_eq_frame_sum (I := I) g frame hON
    (metricNabla0S (I := I) g V x) slots).symm

theorem covDivLift_eq (g : SmoothRiemannianMetric I M)
    (V : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 1)) :
    covDivergence (I := I) (M := M) g s (ccLift0S (I := I) g V) =
      ccLift0S (I := I) g (covDiv0SField (I := I) g V) := by
  refine smoothCcTensor_ext_of_unitModel (I := I) (M := M) g fun x => ?_
  rw [ccLift0S_unitModel]
  change Tensor0SSpace.toModel
      ((show Tensor0SSpace 0 I x →L[Real] Tensor0SSpace s I x from
        (covDivergence (I := I) (M := M) g s (ccLift0S (I := I) g V)).toSection x)
        (unitZeroSec (I := I) (M := M) x)) =
    Tensor0SSpace.toModel (covDiv0SField (I := I) g V x)
  rw [covDivLift_unit]

omit [NeZero (Module.finrank ℝ E)] in
theorem covGradLift_eq (g : SmoothRiemannianMetric I M)
    (T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s) :
    covGrad (I := I) (M := M) g 0 s (ccLift0S (I := I) g T) =
      ccLift0S (I := I) g (metricNabla0S (I := I) g T) := by
  classical
  refine smoothCcTensor_ext_of_unitModel (I := I) (M := M) g fun x => ?_
  rw [ccLift0S_unitModel]
  refine ContinuousMultilinearMap.ext fun v => ?_
  let vt : Fin (s + 1) → TangentSpace I x :=
    fun i => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v i)
  have hcons : vt = Fin.cons (vt 0) (Matrix.vecTail vt) := by
    funext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro k
      simp [Matrix.vecTail]
  change Tensor0SSpace.eval
      ((show Tensor0SSpace 0 I x →L[Real] Tensor0SSpace (s + 1) I x from
        (covGrad (I := I) (M := M) g 0 s (ccLift0S (I := I) g T)).toSection x)
        (unitZeroSec (I := I) (M := M) x)) vt =
    Tensor0SSpace.eval (metricNabla0S (I := I) g T x) vt
  rw [covGrad_apply_unit_eval (I := I) (M := M) g s
    (ccLift0S (I := I) g T) x vt]
  rw [tensorCovDerivAt_def (I := I) (M := M) g 0 s (ccLift0S (I := I) g T) x
    (tangentSpaceModelContinuousLinearEquiv (I := I) x (vt 0)),
    ContinuousLinearEquiv.symm_apply_apply]
  have hval := covDerivLift_unit (I := I) g T x (vt 0) (Matrix.vecTail vt)
  refine hval.trans ?_
  conv_rhs => rw [hcons]
  rfl

end Identification

section Payoff

variable {s : ℕ}

theorem l2Inner_nabla_eq_neg_div (g : SmoothRiemannianMetric I M)
    (T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (V : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 1)) :
    tensorL2Inner (I := I) (M := M) g 0 (s + 1)
        (ccLift0S (I := I) g (metricNabla0S (I := I) g T)).toFun
        (ccLift0S (I := I) g V).toFun =
      - tensorL2Inner (I := I) (M := M) g 0 s
          (ccLift0S (I := I) g T).toFun
          (ccLift0S (I := I) g (covDiv0SField (I := I) g V)).toFun := by
  rw [← covGradLift_eq (I := I) g T, ← covDivLift_eq (I := I) g V]
  exact tensorL2Inner_covGrad_eq_neg_tensorL2Inner_covDivergence (I := I) (M := M) g s
    (ccLift0S (I := I) g T) (ccLift0S (I := I) g V)

theorem l2Inner_nabla_self_eq_neg_lap (g : SmoothRiemannianMetric I M)
    (T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s) :
    tensorL2Inner (I := I) (M := M) g 0 (s + 1)
        (ccLift0S (I := I) g (metricNabla0S (I := I) g T)).toFun
        (ccLift0S (I := I) g (metricNabla0S (I := I) g T)).toFun =
      - tensorL2Inner (I := I) (M := M) g 0 s
          (ccLift0S (I := I) g T).toFun
          (ccLift0S (I := I) g (roughLap0SField (I := I) g T)).toFun :=
  l2Inner_nabla_eq_neg_div (I := I) g T (metricNabla0S (I := I) g T)

end Payoff

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Energy/IntegrationByParts.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Energy/Inequality.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open DifferentialGeometry.TensorMetric
  (metricDiffAt metricDiffSq metricDiffSq_def tensorInnerPointwise
    tensorInnerPointwise_eq_inner0S traceNormSq_le)

open Bundle Manifold MeasureTheory Set
open _root_.DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M]
variable [CompactSpace M] [I.Boundaryless]

section Young

variable {s : Nat}

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] [I.Boundaryless] in
theorem two_inner0S_le_eps (g : SmoothRiemannianMetric I M) (x : M) (s : Nat)
    (A B : Tensor0SSpace s I x) {ε : Real} (hε : 0 < ε) :
    2 * inner0S (I := I) g x s A B ≤
      ε * normSq0S (I := I) g x s A + ε⁻¹ * normSq0S (I := I) g x s B := by
  set p := Real.sqrt (normSq0S (I := I) g x s A) with hp
  set q := Real.sqrt (normSq0S (I := I) g x s B) with hq
  have hpnn : 0 ≤ p := Real.sqrt_nonneg _
  have hqnn : 0 ≤ q := Real.sqrt_nonneg _
  have hp2 : p ^ 2 = normSq0S (I := I) g x s A :=
    Real.sq_sqrt (normSq0S_nonneg (I := I) g x s A)
  have hq2 : q ^ 2 = normSq0S (I := I) g x s B :=
    Real.sq_sqrt (normSq0S_nonneg (I := I) g x s B)
  have hcs : inner0S (I := I) g x s A B ≤ p * q :=
    le_trans (le_abs_self _) (abs_inner0S_le (I := I) g x s A B)
  have hkey : 0 ≤ ε⁻¹ * (ε * p - q) ^ 2 := by positivity
  have hexp : ε * p ^ 2 + ε⁻¹ * q ^ 2 - 2 * (p * q) = ε⁻¹ * (ε * p - q) ^ 2 := by
    field_simp
    ring
  rw [← hp2, ← hq2]
  linarith [hcs, hkey, hexp]

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] [I.Boundaryless] in
theorem neg_two_inner0S_le_eps (g : SmoothRiemannianMetric I M) (x : M) (s : Nat)
    (A B : Tensor0SSpace s I x) {ε : Real} (hε : 0 < ε) :
    -(2 * inner0S (I := I) g x s A B) ≤
      ε * normSq0S (I := I) g x s A + ε⁻¹ * normSq0S (I := I) g x s B := by
  set p := Real.sqrt (normSq0S (I := I) g x s A) with hp
  set q := Real.sqrt (normSq0S (I := I) g x s B) with hq
  have hpnn : 0 ≤ p := Real.sqrt_nonneg _
  have hqnn : 0 ≤ q := Real.sqrt_nonneg _
  have hp2 : p ^ 2 = normSq0S (I := I) g x s A :=
    Real.sq_sqrt (normSq0S_nonneg (I := I) g x s A)
  have hq2 : q ^ 2 = normSq0S (I := I) g x s B :=
    Real.sq_sqrt (normSq0S_nonneg (I := I) g x s B)
  have hcs : -inner0S (I := I) g x s A B ≤ p * q :=
    le_trans (neg_le_abs _) (abs_inner0S_le (I := I) g x s A B)
  have hkey : 0 ≤ ε⁻¹ * (ε * p - q) ^ 2 := by positivity
  have hexp : ε * p ^ 2 + ε⁻¹ * q ^ 2 - 2 * (p * q) = ε⁻¹ * (ε * p - q) ^ 2 := by
    field_simp
    ring
  rw [← hp2, ← hq2]
  linarith [hcs, hkey, hexp]

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] [I.Boundaryless] in
theorem normSq0S_smul (g : SmoothRiemannianMetric I M) (x : M) (s : Nat)
    (c : Real) (A : Tensor0SSpace s I x) :
    normSq0S (I := I) g x s (c • A) = c ^ 2 * normSq0S (I := I) g x s A := by
  rw [normSq0S_eq_inner, inner0S_smul_left, inner0S_smul_right, ← normSq0S_eq_inner]
  ring

end Young

section Density

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] [I.Boundaryless] in
theorem density_nonneg (g₁ g₂ : Real → SmoothRiemannianMetric I M) (t : Real) (x : M) :
    0 ≤ forwardUniqueDensity (I := I) g₁ g₂ t x := by
  have h₁ : (0 : Real) ≤ metricDiffSq (I := I) (g₁ t) (g₂ t) x := by
    rw [metricDiffSq_def]; exact normSq0S_nonneg (I := I) (g₁ t) x 2 _
  have h₂ : (0 : Real) ≤ connectionDifferenceSq (I := I) (g₁ t) (g₂ t) x := by
    rw [connectionDifferenceSq_def]; exact normSq0S_nonneg (I := I) (g₁ t) x 3 _
  have h₃ : (0 : Real) ≤ rmDiffSq (I := I) (g₁ t) (g₂ t) x := by
    rw [rmDiffSq_def]; exact normSq0S_nonneg (I := I) (g₁ t) x 4 _
  rw [forwardUniqueDensity]
  linarith

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] [I.Boundaryless] in
theorem metricDiffSq_le_dens (g₁ g₂ : Real → SmoothRiemannianMetric I M) (t : Real) (x : M) :
    metricDiffSq (I := I) (g₁ t) (g₂ t) x ≤ forwardUniqueDensity (I := I) g₁ g₂ t x := by
  have h₂ : (0 : Real) ≤ connectionDifferenceSq (I := I) (g₁ t) (g₂ t) x := by
    rw [connectionDifferenceSq_def]; exact normSq0S_nonneg (I := I) (g₁ t) x 3 _
  have h₃ : (0 : Real) ≤ rmDiffSq (I := I) (g₁ t) (g₂ t) x := by
    rw [rmDiffSq_def]; exact normSq0S_nonneg (I := I) (g₁ t) x 4 _
  rw [forwardUniqueDensity]
  linarith

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] [I.Boundaryless] in
theorem connectionDifferenceSq_le_dens (g₁ g₂ : Real → SmoothRiemannianMetric I M) (t : Real) (x : M) :
    connectionDifferenceSq (I := I) (g₁ t) (g₂ t) x ≤ forwardUniqueDensity (I := I) g₁ g₂ t x := by
  have h₁ : (0 : Real) ≤ metricDiffSq (I := I) (g₁ t) (g₂ t) x := by
    rw [metricDiffSq_def]; exact normSq0S_nonneg (I := I) (g₁ t) x 2 _
  have h₃ : (0 : Real) ≤ rmDiffSq (I := I) (g₁ t) (g₂ t) x := by
    rw [rmDiffSq_def]; exact normSq0S_nonneg (I := I) (g₁ t) x 4 _
  rw [forwardUniqueDensity]
  linarith

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] [I.Boundaryless] in
theorem rmDiffSq_le_dens (g₁ g₂ : Real → SmoothRiemannianMetric I M) (t : Real) (x : M) :
    rmDiffSq (I := I) (g₁ t) (g₂ t) x ≤ forwardUniqueDensity (I := I) g₁ g₂ t x := by
  have h₁ : (0 : Real) ≤ metricDiffSq (I := I) (g₁ t) (g₂ t) x := by
    rw [metricDiffSq_def]; exact normSq0S_nonneg (I := I) (g₁ t) x 2 _
  have h₂ : (0 : Real) ≤ connectionDifferenceSq (I := I) (g₁ t) (g₂ t) x := by
    rw [connectionDifferenceSq_def]; exact normSq0S_nonneg (I := I) (g₁ t) x 3 _
  rw [forwardUniqueDensity]
  linarith

end Density

section Dissipation


def forwardUniqueDissipation (g₁ : Real → SmoothRiemannianMetric I M)
    (Sfield : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4)
    (t : Real) : Real :=
  ∫ x, normSq0S (I := I) (g₁ t) x 5 (metricNabla0S (I := I) (g₁ t) Sfield x)
    ∂(riemannianMeasureFamily (I := I) (M := M) g₁ t)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem dissipation_nonneg (g₁ : Real → SmoothRiemannianMetric I M)
    (Sfield : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4)
    (t : Real) :
    0 ≤ forwardUniqueDissipation (I := I) (M := M) g₁ Sfield t :=
  integral_nonneg fun x => normSq0S_nonneg (I := I) (g₁ t) x 5 _

end Dissipation

section Pairing

variable {s : Nat}

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem l2Inner_eq_integral (g : SmoothRiemannianMetric I M)
    (T T' : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s) :
    tensorL2Inner (I := I) (M := M) g 0 s
        (ccLift0S (I := I) g T).toFun (ccLift0S (I := I) g T').toFun =
      ∫ x, inner0S (I := I) g x s (T x) (T' x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  rw [tensorL2Inner]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change tensorInnerPointwise (I := I) (M := M) g 0 s x
      ((ccLift0S (I := I) g T).toFun x) ((ccLift0S (I := I) g T').toFun x) =
    inner0S (I := I) g x s (T x) (T' x)
  rw [show (ccLift0S (I := I) g T).toFun x =
      TensorRSSpace.toModel ((ccLift0S (I := I) g T).toSection x) from rfl,
    show (ccLift0S (I := I) g T').toFun x =
      TensorRSSpace.toModel ((ccLift0S (I := I) g T').toSection x) from rfl,
    tensorInnerPointwise_eq_inner0S (I := I) g s x, ccLift0S_unit, ccLift0S_unit]

end Pairing

section RicciDiff

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] [I.Boundaryless] in
theorem ricciDiffSq_le (g₁ g₂ : SmoothRiemannianMetric I M) (x : M)
    (V : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 4 x) {B : Real}
    (htr : metricRicciAt (I := I) g₁ x - metricRicciAt (I := I) g₂ x =
      metricTraceFirstTwo0STensor (I := I) g₁ V)
    (hV : normSq0S (I := I) g₁ x 4 V ≤
      rmDiffSq (I := I) g₁ g₂ x + B * metricDiffSq (I := I) g₁ g₂ x) :
    normSq0S (I := I) g₁ x 2
        (metricRicciAt (I := I) g₁ x - metricRicciAt (I := I) g₂ x) ≤
      (Module.finrank Real E : Real) ^ 4 *
        (rmDiffSq (I := I) g₁ g₂ x + B * metricDiffSq (I := I) g₁ g₂ x) := by
  rw [htr]
  refine (traceNormSq_le (I := I) (s := 2) g₁ x V).trans ?_
  exact mul_le_mul_of_nonneg_left hV (by positivity)

end RicciDiff

section RateSplit


def rateRest (g₁ g₂ : Real → SmoothRiemannianMetric I M)
    (Adot : Real → (x : M) → Tensor0SSpace 3 I x) (t : Real) (x : M) : Real :=
  (movingReact0S (I := I) (g₁ t) x 2 (metricRicciAt (I := I) (g₁ t) x)
      (metricDiffAt (I := I) (g₁ t) (g₂ t) x) +
    2 * inner0S (I := I) (g₁ t) x 2 (metricDiffDot (I := I) g₁ g₂ t x)
      (metricDiffAt (I := I) (g₁ t) (g₂ t) x)) +
  (movingReact0S (I := I) (g₁ t) x 3 (metricRicciAt (I := I) (g₁ t) x)
      (connectionDifferenceLowAt (I := I) (g₁ t) (g₂ t) x) +
    2 * inner0S (I := I) (g₁ t) x 3 (Adot t x)
      (connectionDifferenceLowAt (I := I) (g₁ t) (g₂ t) x)) +
  movingReact0S (I := I) (g₁ t) x 4 (metricRicciAt (I := I) (g₁ t) x)
      (rmDiffLowAt (I := I) (g₁ t) (g₂ t) x) +
  (1 / 2 : Real) * traceTimeDerivMetric (I := I) g₁ t x *
    forwardUniqueDensity (I := I) g₁ g₂ t x

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] [I.Boundaryless] in
theorem rateIntegrand_eq (g₁ g₂ : Real → SmoothRiemannianMetric I M)
    (Adot : Real → (x : M) → Tensor0SSpace 3 I x)
    (Sdot : Real → (x : M) → Tensor0SSpace 4 I x) (t : Real) (x : M) :
    forwardUniqueDensityDot (I := I) g₁ g₂ Adot Sdot t x +
        (1 / 2 : Real) * traceTimeDerivMetric (I := I) g₁ t x *
          forwardUniqueDensity (I := I) g₁ g₂ t x =
      rateRest (I := I) g₁ g₂ Adot t x +
        2 * inner0S (I := I) (g₁ t) x 4 (Sdot t x)
          (rmDiffLowAt (I := I) (g₁ t) (g₂ t) x) := by
  rw [forwardUniqueDensityDot, rateRest]
  ring

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem rate_eq_add (g₁ g₂ : Real → SmoothRiemannianMetric I M)
    (Adot : Real → (x : M) → Tensor0SSpace 3 I x)
    (Sdot : Real → (x : M) → Tensor0SSpace 4 I x) (t : Real)
    (hrest : Integrable (fun x => rateRest (I := I) g₁ g₂ Adot t x)
      (riemannianMeasureFamily (I := I) (M := M) g₁ t))
    (hpair : Integrable
      (fun x => 2 * inner0S (I := I) (g₁ t) x 4 (Sdot t x)
        (rmDiffLowAt (I := I) (g₁ t) (g₂ t) x))
      (riemannianMeasureFamily (I := I) (M := M) g₁ t)) :
    forwardUniqueRate (I := I) (M := M) g₁ g₂ Adot Sdot t =
      (∫ x, rateRest (I := I) g₁ g₂ Adot t x
        ∂(riemannianMeasureFamily (I := I) (M := M) g₁ t)) +
      ∫ x, 2 * inner0S (I := I) (g₁ t) x 4 (Sdot t x)
          (rmDiffLowAt (I := I) (g₁ t) (g₂ t) x)
        ∂(riemannianMeasureFamily (I := I) (M := M) g₁ t) := by
  rw [forwardUniqueRate, ← integral_add hrest hpair]
  refine integral_congr_ae ?_
  filter_upwards with x
  exact rateIntegrand_eq (I := I) g₁ g₂ Adot Sdot t x

end RateSplit

section IBPCurrency

variable {s : Nat}

theorem intInner_lap_eq_neg (g : SmoothRiemannianMetric I M)
    (T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s) :
    (∫ x, inner0S (I := I) g x s (roughLap0SField (I := I) g T x) (T x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
      -∫ x, normSq0S (I := I) g x (s + 1) (metricNabla0S (I := I) g T x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  have h := l2Inner_nabla_self_eq_neg_lap (I := I) g T
  rw [l2Inner_eq_integral (I := I) g (metricNabla0S (I := I) g T)
      (metricNabla0S (I := I) g T),
    l2Inner_eq_integral (I := I) g T (roughLap0SField (I := I) g T)] at h
  rw [show (∫ x, inner0S (I := I) g x s (roughLap0SField (I := I) g T x) (T x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
      ∫ x, inner0S (I := I) g x s (T x) (roughLap0SField (I := I) g T x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) from
    integral_congr_ae (Filter.Eventually.of_forall fun x =>
      inner0S_comm (I := I) g x s _ _)]
  rw [show (∫ x, normSq0S (I := I) g x (s + 1) (metricNabla0S (I := I) g T x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
      ∫ x, inner0S (I := I) g x (s + 1) (metricNabla0S (I := I) g T x)
        (metricNabla0S (I := I) g T x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) from rfl]
  linarith [h]

theorem intInner_div_eq_neg (g : SmoothRiemannianMetric I M)
    (T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (V : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 1)) :
    (∫ x, inner0S (I := I) g x s (covDiv0SField (I := I) g V x) (T x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
      -∫ x, inner0S (I := I) g x (s + 1) (metricNabla0S (I := I) g T x) (V x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  have h := l2Inner_nabla_eq_neg_div (I := I) g T V
  rw [l2Inner_eq_integral (I := I) g (metricNabla0S (I := I) g T) V,
    l2Inner_eq_integral (I := I) g T (covDiv0SField (I := I) g V)] at h
  rw [show (∫ x, inner0S (I := I) g x s (covDiv0SField (I := I) g V x) (T x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
      ∫ x, inner0S (I := I) g x s (T x) (covDiv0SField (I := I) g V x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) from
    integral_congr_ae (Filter.Eventually.of_forall fun x =>
      inner0S_comm (I := I) g x s _ _)]
  linarith [h]

end IBPCurrency

section SPart


theorem sPart_le
    (g₁ g₂ : Real → SmoothRiemannianMetric I M)
    (Sdot : Real → (x : M) → Tensor0SSpace 4 I x)
    (Sfield : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4)
    (U : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 5)
    (rem : (x : M) → Tensor0SSpace 4 I x)
    {t ε C_U C_rem : Real} (hε : 0 < ε)
    (hcar : ∀ x, Sfield x = rmDiffLowAt (I := I) (g₁ t) (g₂ t) x)
    (hSdec : ∀ x, Sdot t x =
      roughLap0SField (I := I) (g₁ t) Sfield x +
        covDiv0SField (I := I) (g₁ t) U x + rem x)
    (hU : ∀ x, normSq0S (I := I) (g₁ t) x 5 (U x) ≤
      C_U * forwardUniqueDensity (I := I) g₁ g₂ t x)
    (hrem : ∀ x, normSq0S (I := I) (g₁ t) x 4 (rem x) ≤
      C_rem * forwardUniqueDensity (I := I) g₁ g₂ t x)
    (hilap : Integrable (fun x => inner0S (I := I) (g₁ t) x 4
        (roughLap0SField (I := I) (g₁ t) Sfield x) (Sfield x))
      (riemannianVolumeMeasure (I := I) (M := M) (g₁ t)))
    (hidiv : Integrable (fun x => inner0S (I := I) (g₁ t) x 4
        (covDiv0SField (I := I) (g₁ t) U x) (Sfield x))
      (riemannianVolumeMeasure (I := I) (M := M) (g₁ t)))
    (hirem : Integrable (fun x => inner0S (I := I) (g₁ t) x 4 (rem x) (Sfield x))
      (riemannianVolumeMeasure (I := I) (M := M) (g₁ t)))
    (hinab : Integrable (fun x => inner0S (I := I) (g₁ t) x 5
        (metricNabla0S (I := I) (g₁ t) Sfield x) (U x))
      (riemannianVolumeMeasure (I := I) (M := M) (g₁ t)))
    (hidis : Integrable (fun x => normSq0S (I := I) (g₁ t) x 5
        (metricNabla0S (I := I) (g₁ t) Sfield x))
      (riemannianVolumeMeasure (I := I) (M := M) (g₁ t)))
    (hidens : Integrable (fun x => forwardUniqueDensity (I := I) g₁ g₂ t x)
      (riemannianVolumeMeasure (I := I) (M := M) (g₁ t))) :
    (∫ x, 2 * inner0S (I := I) (g₁ t) x 4 (Sdot t x)
        (rmDiffLowAt (I := I) (g₁ t) (g₂ t) x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) (g₁ t))) ≤
      (ε - 2) * forwardUniqueDissipation (I := I) (M := M) g₁ Sfield t +
        (ε⁻¹ * C_U + C_rem + 1) * forwardUniqueEnergy (I := I) (M := M) g₁ g₂ t := by
  classical
  rw [forwardUniqueDissipation, forwardUniqueEnergy, riemannianMeasureFamily_def]
  set μ := riemannianVolumeMeasure (I := I) (M := M) (g₁ t) with hμ
  have hsplitPt : ∀ x, 2 * inner0S (I := I) (g₁ t) x 4 (Sdot t x)
        (rmDiffLowAt (I := I) (g₁ t) (g₂ t) x) =
      2 * inner0S (I := I) (g₁ t) x 4
          (roughLap0SField (I := I) (g₁ t) Sfield x) (Sfield x) +
        (2 * inner0S (I := I) (g₁ t) x 4 (covDiv0SField (I := I) (g₁ t) U x) (Sfield x) +
          2 * inner0S (I := I) (g₁ t) x 4 (rem x) (Sfield x)) := by
    intro x
    rw [← hcar x, hSdec x, inner0S_add_left, inner0S_add_left]
    ring
  have hsplit :
      (∫ x, 2 * inner0S (I := I) (g₁ t) x 4 (Sdot t x)
          (rmDiffLowAt (I := I) (g₁ t) (g₂ t) x) ∂μ) =
        (∫ x, 2 * inner0S (I := I) (g₁ t) x 4
            (roughLap0SField (I := I) (g₁ t) Sfield x) (Sfield x) ∂μ) +
          ((∫ x, 2 * inner0S (I := I) (g₁ t) x 4
              (covDiv0SField (I := I) (g₁ t) U x) (Sfield x) ∂μ) +
            ∫ x, 2 * inner0S (I := I) (g₁ t) x 4 (rem x) (Sfield x) ∂μ) := by
    have hIBC : Integrable (fun x =>
        2 * inner0S (I := I) (g₁ t) x 4
            (covDiv0SField (I := I) (g₁ t) U x) (Sfield x) +
          2 * inner0S (I := I) (g₁ t) x 4 (rem x) (Sfield x)) μ :=
      (hidiv.const_mul 2).add (hirem.const_mul 2)
    have h1 :
        (∫ x, 2 * inner0S (I := I) (g₁ t) x 4 (Sdot t x)
            (rmDiffLowAt (I := I) (g₁ t) (g₂ t) x) ∂μ) =
          ∫ x, (2 * inner0S (I := I) (g₁ t) x 4
              (roughLap0SField (I := I) (g₁ t) Sfield x) (Sfield x) +
            (2 * inner0S (I := I) (g₁ t) x 4
                (covDiv0SField (I := I) (g₁ t) U x) (Sfield x) +
              2 * inner0S (I := I) (g₁ t) x 4 (rem x) (Sfield x))) ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall hsplitPt)
    rw [h1, integral_add (hilap.const_mul 2) hIBC,
      integral_add (hidiv.const_mul 2) (hirem.const_mul 2)]
  have hprin :
      (∫ x, 2 * inner0S (I := I) (g₁ t) x 4
          (roughLap0SField (I := I) (g₁ t) Sfield x) (Sfield x) ∂μ) =
        -2 * ∫ x, normSq0S (I := I) (g₁ t) x 5
            (metricNabla0S (I := I) (g₁ t) Sfield x) ∂μ := by
    rw [integral_const_mul, intInner_lap_eq_neg (I := I) (g₁ t) Sfield]
    ring
  have hflux :
      (∫ x, 2 * inner0S (I := I) (g₁ t) x 4
          (covDiv0SField (I := I) (g₁ t) U x) (Sfield x) ∂μ) ≤
        ε * (∫ x, normSq0S (I := I) (g₁ t) x 5
            (metricNabla0S (I := I) (g₁ t) Sfield x) ∂μ) +
          ε⁻¹ * C_U * ∫ x, forwardUniqueDensity (I := I) g₁ g₂ t x ∂μ := by
    have hrewrite :
        (∫ x, 2 * inner0S (I := I) (g₁ t) x 4
            (covDiv0SField (I := I) (g₁ t) U x) (Sfield x) ∂μ) =
          ∫ x, -(2 * inner0S (I := I) (g₁ t) x 5
              (metricNabla0S (I := I) (g₁ t) Sfield x) (U x)) ∂μ := by
      rw [integral_const_mul, intInner_div_eq_neg (I := I) (g₁ t) Sfield U,
        show (∫ x, -(2 * inner0S (I := I) (g₁ t) x 5
              (metricNabla0S (I := I) (g₁ t) Sfield x) (U x)) ∂μ) =
            -∫ x, 2 * inner0S (I := I) (g₁ t) x 5
              (metricNabla0S (I := I) (g₁ t) Sfield x) (U x) ∂μ from
          integral_neg _]
      rw [integral_const_mul]
      ring
    have hptwise : ∀ x, -(2 * inner0S (I := I) (g₁ t) x 5
          (metricNabla0S (I := I) (g₁ t) Sfield x) (U x)) ≤
        ε * normSq0S (I := I) (g₁ t) x 5 (metricNabla0S (I := I) (g₁ t) Sfield x) +
          ε⁻¹ * C_U * forwardUniqueDensity (I := I) g₁ g₂ t x := by
      intro x
      refine le_trans (neg_two_inner0S_le_eps (I := I) (g₁ t) x 5 _ _ hε) ?_
      have hmul : ε⁻¹ * normSq0S (I := I) (g₁ t) x 5 (U x) ≤
          ε⁻¹ * (C_U * forwardUniqueDensity (I := I) g₁ g₂ t x) :=
        mul_le_mul_of_nonneg_left (hU x) (by positivity)
      have hassoc : ε⁻¹ * (C_U * forwardUniqueDensity (I := I) g₁ g₂ t x) =
          ε⁻¹ * C_U * forwardUniqueDensity (I := I) g₁ g₂ t x := by ring
      linarith [hmul, hassoc]
    have hIrhs : Integrable (fun x =>
        ε * normSq0S (I := I) (g₁ t) x 5 (metricNabla0S (I := I) (g₁ t) Sfield x) +
          ε⁻¹ * C_U * forwardUniqueDensity (I := I) g₁ g₂ t x) μ :=
      (hidis.const_mul ε).add (hidens.const_mul (ε⁻¹ * C_U))
    have hIlhs : Integrable (fun x =>
        -(2 * inner0S (I := I) (g₁ t) x 5
          (metricNabla0S (I := I) (g₁ t) Sfield x) (U x))) μ :=
      (hinab.const_mul 2).neg
    have hval :
        (∫ x, (ε * normSq0S (I := I) (g₁ t) x 5
              (metricNabla0S (I := I) (g₁ t) Sfield x) +
            ε⁻¹ * C_U * forwardUniqueDensity (I := I) g₁ g₂ t x) ∂μ) =
          ε * (∫ x, normSq0S (I := I) (g₁ t) x 5
              (metricNabla0S (I := I) (g₁ t) Sfield x) ∂μ) +
            ε⁻¹ * C_U * ∫ x, forwardUniqueDensity (I := I) g₁ g₂ t x ∂μ := by
      rw [integral_add (hidis.const_mul ε) (hidens.const_mul (ε⁻¹ * C_U)),
        integral_const_mul, integral_const_mul]
    rw [hrewrite]
    exact le_trans (integral_mono hIlhs hIrhs hptwise) (le_of_eq hval)
  have hremInt :
      (∫ x, 2 * inner0S (I := I) (g₁ t) x 4 (rem x) (Sfield x) ∂μ) ≤
        (C_rem + 1) * ∫ x, forwardUniqueDensity (I := I) g₁ g₂ t x ∂μ := by
    have hptwise : ∀ x, 2 * inner0S (I := I) (g₁ t) x 4 (rem x) (Sfield x) ≤
        (C_rem + 1) * forwardUniqueDensity (I := I) g₁ g₂ t x := by
      intro x
      refine le_trans (two_inner0S_le (I := I) (g₁ t) x 4 (rem x) (Sfield x)) ?_
      have hSsq : normSq0S (I := I) (g₁ t) x 4 (Sfield x) =
          rmDiffSq (I := I) (g₁ t) (g₂ t) x := by
        rw [hcar x, rmDiffSq_def]
      have hSle := rmDiffSq_le_dens (I := I) g₁ g₂ t x
      have hr := hrem x
      have hexp : (C_rem + 1) * forwardUniqueDensity (I := I) g₁ g₂ t x =
          C_rem * forwardUniqueDensity (I := I) g₁ g₂ t x +
            forwardUniqueDensity (I := I) g₁ g₂ t x := by ring
      rw [hSsq]
      linarith
    exact le_trans (integral_mono (hirem.const_mul 2)
      (hidens.const_mul (C_rem + 1)) hptwise)
      (le_of_eq (integral_const_mul (C_rem + 1) _))
  set D := ∫ x, normSq0S (I := I) (g₁ t) x 5
    (metricNabla0S (I := I) (g₁ t) Sfield x) ∂μ with hDdef
  set En := ∫ x, forwardUniqueDensity (I := I) g₁ g₂ t x ∂μ with hEndef
  rw [hsplit, hprin]
  have hring : (ε - 2) * D + (ε⁻¹ * C_U + C_rem + 1) * En =
      -2 * D + ((ε * D + ε⁻¹ * C_U * En) + (C_rem + 1) * En) := by ring
  linarith [hflux, hremInt, hring]

end SPart

section RestPart


omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
theorem rateRest_le (g₁ g₂ : Real → SmoothRiemannianMetric I M)
    (Adot : Real → (x : M) → Tensor0SSpace 3 I x)
    (Sfield : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4)
    {t δ C_A C_R C_Ric C_V : Real} (hδ : 0 < δ)
    (hreact : ∀ x,
      movingReact0S (I := I) (g₁ t) x 2 (metricRicciAt (I := I) (g₁ t) x)
          (metricDiffAt (I := I) (g₁ t) (g₂ t) x) +
        movingReact0S (I := I) (g₁ t) x 3 (metricRicciAt (I := I) (g₁ t) x)
          (connectionDifferenceLowAt (I := I) (g₁ t) (g₂ t) x) +
        movingReact0S (I := I) (g₁ t) x 4 (metricRicciAt (I := I) (g₁ t) x)
          (rmDiffLowAt (I := I) (g₁ t) (g₂ t) x) ≤
      C_R * forwardUniqueDensity (I := I) g₁ g₂ t x)
    (hRic : ∀ x, normSq0S (I := I) (g₁ t) x 2
        (metricRicciAt (I := I) (g₁ t) x - metricRicciAt (I := I) (g₂ t) x) ≤
      C_Ric * forwardUniqueDensity (I := I) g₁ g₂ t x)
    (hAdot : ∀ x, normSq0S (I := I) (g₁ t) x 3 (Adot t x) ≤
      C_A * (forwardUniqueDensity (I := I) g₁ g₂ t x +
        normSq0S (I := I) (g₁ t) x 5 (metricNabla0S (I := I) (g₁ t) Sfield x)))
    (hvol : ∀ x, (1 / 2 : Real) * traceTimeDerivMetric (I := I) g₁ t x ≤ C_V)
    (x : M) :
    rateRest (I := I) g₁ g₂ Adot t x ≤
      (C_R + 4 * C_Ric + 1 + δ * C_A + δ⁻¹ + C_V) *
          forwardUniqueDensity (I := I) g₁ g₂ t x +
        δ * C_A * normSq0S (I := I) (g₁ t) x 5
          (metricNabla0S (I := I) (g₁ t) Sfield x) := by
  have hdens := density_nonneg (I := I) g₁ g₂ t x
  have hhdot : normSq0S (I := I) (g₁ t) x 2 (metricDiffDot (I := I) g₁ g₂ t x) =
      4 * normSq0S (I := I) (g₁ t) x 2
        (metricRicciAt (I := I) (g₁ t) x - metricRicciAt (I := I) (g₂ t) x) := by
    rw [metricDiffDot, normSq0S_smul]
    ring
  have hh : 2 * inner0S (I := I) (g₁ t) x 2 (metricDiffDot (I := I) g₁ g₂ t x)
        (metricDiffAt (I := I) (g₁ t) (g₂ t) x) ≤
      (4 * C_Ric + 1) * forwardUniqueDensity (I := I) g₁ g₂ t x := by
    refine le_trans (two_inner0S_le (I := I) (g₁ t) x 2 _ _) ?_
    have hm : normSq0S (I := I) (g₁ t) x 2 (metricDiffAt (I := I) (g₁ t) (g₂ t) x) =
        metricDiffSq (I := I) (g₁ t) (g₂ t) x := (metricDiffSq_def (I := I) _ _ x).symm
    have hmle := metricDiffSq_le_dens (I := I) g₁ g₂ t x
    have hR := hRic x
    have hexp : (4 * C_Ric + 1) * forwardUniqueDensity (I := I) g₁ g₂ t x =
        4 * (C_Ric * forwardUniqueDensity (I := I) g₁ g₂ t x) +
          forwardUniqueDensity (I := I) g₁ g₂ t x := by ring
    rw [hhdot, hm]
    linarith
  have hA : 2 * inner0S (I := I) (g₁ t) x 3 (Adot t x)
        (connectionDifferenceLowAt (I := I) (g₁ t) (g₂ t) x) ≤
      (δ * C_A + δ⁻¹) * forwardUniqueDensity (I := I) g₁ g₂ t x +
        δ * C_A * normSq0S (I := I) (g₁ t) x 5
          (metricNabla0S (I := I) (g₁ t) Sfield x) := by
    refine le_trans (two_inner0S_le_eps (I := I) (g₁ t) x 3 _ _ hδ) ?_
    have hc : normSq0S (I := I) (g₁ t) x 3 (connectionDifferenceLowAt (I := I) (g₁ t) (g₂ t) x) =
        connectionDifferenceSq (I := I) (g₁ t) (g₂ t) x := (connectionDifferenceSq_def (I := I) _ _ x).symm
    have hcle := connectionDifferenceSq_le_dens (I := I) g₁ g₂ t x
    have hAd : δ * normSq0S (I := I) (g₁ t) x 3 (Adot t x) ≤
        δ * (C_A * (forwardUniqueDensity (I := I) g₁ g₂ t x +
          normSq0S (I := I) (g₁ t) x 5
            (metricNabla0S (I := I) (g₁ t) Sfield x))) :=
      mul_le_mul_of_nonneg_left (hAdot x) hδ.le
    have hexp : δ * (C_A * (forwardUniqueDensity (I := I) g₁ g₂ t x +
          normSq0S (I := I) (g₁ t) x 5
            (metricNabla0S (I := I) (g₁ t) Sfield x))) =
        δ * C_A * forwardUniqueDensity (I := I) g₁ g₂ t x +
          δ * C_A * normSq0S (I := I) (g₁ t) x 5
            (metricNabla0S (I := I) (g₁ t) Sfield x) := by ring
    have hcmul : δ⁻¹ * connectionDifferenceSq (I := I) (g₁ t) (g₂ t) x ≤
        δ⁻¹ * forwardUniqueDensity (I := I) g₁ g₂ t x :=
      mul_le_mul_of_nonneg_left hcle (by positivity)
    have hexp2 : (δ * C_A + δ⁻¹) * forwardUniqueDensity (I := I) g₁ g₂ t x =
        δ * C_A * forwardUniqueDensity (I := I) g₁ g₂ t x +
          δ⁻¹ * forwardUniqueDensity (I := I) g₁ g₂ t x := by ring
    rw [hc]
    linarith
  have hv : (1 / 2 : Real) * traceTimeDerivMetric (I := I) g₁ t x *
        forwardUniqueDensity (I := I) g₁ g₂ t x ≤
      C_V * forwardUniqueDensity (I := I) g₁ g₂ t x :=
    mul_le_mul_of_nonneg_right (hvol x) hdens
  have hr := hreact x
  have hfinal : (C_R + 4 * C_Ric + 1 + δ * C_A + δ⁻¹ + C_V) *
        forwardUniqueDensity (I := I) g₁ g₂ t x =
      C_R * forwardUniqueDensity (I := I) g₁ g₂ t x +
        ((4 * C_Ric + 1) * forwardUniqueDensity (I := I) g₁ g₂ t x +
          ((δ * C_A + δ⁻¹) * forwardUniqueDensity (I := I) g₁ g₂ t x +
            C_V * forwardUniqueDensity (I := I) g₁ g₂ t x)) := by ring
  rw [rateRest]
  linarith

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem intRateRest_le (g₁ g₂ : Real → SmoothRiemannianMetric I M)
    (Adot : Real → (x : M) → Tensor0SSpace 3 I x)
    (Sfield : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4)
    {t δ C_A C_R C_Ric C_V : Real} (hδ : 0 < δ)
    (hreact : ∀ x,
      movingReact0S (I := I) (g₁ t) x 2 (metricRicciAt (I := I) (g₁ t) x)
          (metricDiffAt (I := I) (g₁ t) (g₂ t) x) +
        movingReact0S (I := I) (g₁ t) x 3 (metricRicciAt (I := I) (g₁ t) x)
          (connectionDifferenceLowAt (I := I) (g₁ t) (g₂ t) x) +
        movingReact0S (I := I) (g₁ t) x 4 (metricRicciAt (I := I) (g₁ t) x)
          (rmDiffLowAt (I := I) (g₁ t) (g₂ t) x) ≤
      C_R * forwardUniqueDensity (I := I) g₁ g₂ t x)
    (hRic : ∀ x, normSq0S (I := I) (g₁ t) x 2
        (metricRicciAt (I := I) (g₁ t) x - metricRicciAt (I := I) (g₂ t) x) ≤
      C_Ric * forwardUniqueDensity (I := I) g₁ g₂ t x)
    (hAdot : ∀ x, normSq0S (I := I) (g₁ t) x 3 (Adot t x) ≤
      C_A * (forwardUniqueDensity (I := I) g₁ g₂ t x +
        normSq0S (I := I) (g₁ t) x 5 (metricNabla0S (I := I) (g₁ t) Sfield x)))
    (hvol : ∀ x, (1 / 2 : Real) * traceTimeDerivMetric (I := I) g₁ t x ≤ C_V)
    (hirest : Integrable (fun x => rateRest (I := I) g₁ g₂ Adot t x)
      (riemannianVolumeMeasure (I := I) (M := M) (g₁ t)))
    (hidis : Integrable (fun x => normSq0S (I := I) (g₁ t) x 5
        (metricNabla0S (I := I) (g₁ t) Sfield x))
      (riemannianVolumeMeasure (I := I) (M := M) (g₁ t)))
    (hidens : Integrable (fun x => forwardUniqueDensity (I := I) g₁ g₂ t x)
      (riemannianVolumeMeasure (I := I) (M := M) (g₁ t))) :
    (∫ x, rateRest (I := I) g₁ g₂ Adot t x
        ∂(riemannianVolumeMeasure (I := I) (M := M) (g₁ t))) ≤
      (C_R + 4 * C_Ric + 1 + δ * C_A + δ⁻¹ + C_V) *
          forwardUniqueEnergy (I := I) (M := M) g₁ g₂ t +
        δ * C_A * forwardUniqueDissipation (I := I) (M := M) g₁ Sfield t := by
  rw [forwardUniqueEnergy, forwardUniqueDissipation, riemannianMeasureFamily_def]
  set μ := riemannianVolumeMeasure (I := I) (M := M) (g₁ t) with hμ
  have hI : Integrable (fun x =>
      (C_R + 4 * C_Ric + 1 + δ * C_A + δ⁻¹ + C_V) *
          forwardUniqueDensity (I := I) g₁ g₂ t x +
        δ * C_A * normSq0S (I := I) (g₁ t) x 5
          (metricNabla0S (I := I) (g₁ t) Sfield x)) μ :=
    (hidens.const_mul _).add (hidis.const_mul _)
  refine le_trans (integral_mono hirest hI
    (rateRest_le (I := I) g₁ g₂ Adot Sfield hδ hreact hRic hAdot hvol)) ?_
  rw [integral_add (hidens.const_mul _) (hidis.const_mul _),
    integral_const_mul, integral_const_mul]

end RestPart

section Capstone


theorem forwardUniqueRate_le
    (g₁ g₂ : Real → SmoothRiemannianMetric I M)
    (Adot : Real → (x : M) → Tensor0SSpace 3 I x)
    (Sdot : Real → (x : M) → Tensor0SSpace 4 I x)
    (Sfield : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4)
    (U : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 5)
    (rem : (x : M) → Tensor0SSpace 4 I x)
    {t ε δ C_A C_R C_Ric C_V C_U C_rem : Real}
    (hε : 0 < ε) (hδ : 0 < δ) (habs : δ * C_A + ε ≤ 1)
    (hcar : ∀ x, Sfield x = rmDiffLowAt (I := I) (g₁ t) (g₂ t) x)
    (hSdec : ∀ x, Sdot t x =
      roughLap0SField (I := I) (g₁ t) Sfield x +
        covDiv0SField (I := I) (g₁ t) U x + rem x)
    (hU : ∀ x, normSq0S (I := I) (g₁ t) x 5 (U x) ≤
      C_U * forwardUniqueDensity (I := I) g₁ g₂ t x)
    (hrem : ∀ x, normSq0S (I := I) (g₁ t) x 4 (rem x) ≤
      C_rem * forwardUniqueDensity (I := I) g₁ g₂ t x)
    (hreact : ∀ x,
      movingReact0S (I := I) (g₁ t) x 2 (metricRicciAt (I := I) (g₁ t) x)
          (metricDiffAt (I := I) (g₁ t) (g₂ t) x) +
        movingReact0S (I := I) (g₁ t) x 3 (metricRicciAt (I := I) (g₁ t) x)
          (connectionDifferenceLowAt (I := I) (g₁ t) (g₂ t) x) +
        movingReact0S (I := I) (g₁ t) x 4 (metricRicciAt (I := I) (g₁ t) x)
          (rmDiffLowAt (I := I) (g₁ t) (g₂ t) x) ≤
      C_R * forwardUniqueDensity (I := I) g₁ g₂ t x)
    (hRic : ∀ x, normSq0S (I := I) (g₁ t) x 2
        (metricRicciAt (I := I) (g₁ t) x - metricRicciAt (I := I) (g₂ t) x) ≤
      C_Ric * forwardUniqueDensity (I := I) g₁ g₂ t x)
    (hAdot : ∀ x, normSq0S (I := I) (g₁ t) x 3 (Adot t x) ≤
      C_A * (forwardUniqueDensity (I := I) g₁ g₂ t x +
        normSq0S (I := I) (g₁ t) x 5 (metricNabla0S (I := I) (g₁ t) Sfield x)))
    (hvol : ∀ x, (1 / 2 : Real) * traceTimeDerivMetric (I := I) g₁ t x ≤ C_V)
    (hirest : Integrable (fun x => rateRest (I := I) g₁ g₂ Adot t x)
      (riemannianMeasureFamily (I := I) (M := M) g₁ t))
    (hipair : Integrable
      (fun x => 2 * inner0S (I := I) (g₁ t) x 4 (Sdot t x)
        (rmDiffLowAt (I := I) (g₁ t) (g₂ t) x))
      (riemannianMeasureFamily (I := I) (M := M) g₁ t))
    (hilap : Integrable (fun x => inner0S (I := I) (g₁ t) x 4
        (roughLap0SField (I := I) (g₁ t) Sfield x) (Sfield x))
      (riemannianMeasureFamily (I := I) (M := M) g₁ t))
    (hidiv : Integrable (fun x => inner0S (I := I) (g₁ t) x 4
        (covDiv0SField (I := I) (g₁ t) U x) (Sfield x))
      (riemannianMeasureFamily (I := I) (M := M) g₁ t))
    (hirem : Integrable (fun x => inner0S (I := I) (g₁ t) x 4 (rem x) (Sfield x))
      (riemannianMeasureFamily (I := I) (M := M) g₁ t))
    (hinab : Integrable (fun x => inner0S (I := I) (g₁ t) x 5
        (metricNabla0S (I := I) (g₁ t) Sfield x) (U x))
      (riemannianMeasureFamily (I := I) (M := M) g₁ t))
    (hidis : Integrable (fun x => normSq0S (I := I) (g₁ t) x 5
        (metricNabla0S (I := I) (g₁ t) Sfield x))
      (riemannianMeasureFamily (I := I) (M := M) g₁ t))
    (hidens : Integrable (fun x => forwardUniqueDensity (I := I) g₁ g₂ t x)
      (riemannianMeasureFamily (I := I) (M := M) g₁ t)) :
    forwardUniqueRate (I := I) (M := M) g₁ g₂ Adot Sdot t ≤
      (C_R + 4 * C_Ric + 2 + δ * C_A + δ⁻¹ + C_V + ε⁻¹ * C_U + C_rem) *
          forwardUniqueEnergy (I := I) (M := M) g₁ g₂ t -
        forwardUniqueDissipation (I := I) (M := M) g₁ Sfield t := by
  rw [riemannianMeasureFamily_def] at hirest hipair hilap hidiv hirem hinab hidis hidens
  rw [rate_eq_add (I := I) g₁ g₂ Adot Sdot t
    (by rw [riemannianMeasureFamily_def]; exact hirest)
    (by rw [riemannianMeasureFamily_def]; exact hipair),
    riemannianMeasureFamily_def]
  have h1 := intRateRest_le (I := I) g₁ g₂ Adot Sfield hδ hreact hRic hAdot hvol
    hirest hidis hidens
  have h2 := sPart_le (I := I) g₁ g₂ Sdot Sfield U rem hε hcar hSdec hU hrem
    hilap hidiv hirem hinab hidis hidens
  have hD := dissipation_nonneg (I := I) (M := M) g₁ Sfield t
  have hkey : (δ * C_A + ε - 1) * forwardUniqueDissipation (I := I) (M := M) g₁ Sfield t ≤ 0 := by
    have h := mul_le_mul_of_nonneg_right (show δ * C_A + ε - 1 ≤ 0 by linarith) hD
    simpa using h
  have hring : (C_R + 4 * C_Ric + 2 + δ * C_A + δ⁻¹ + C_V + ε⁻¹ * C_U + C_rem) *
        forwardUniqueEnergy (I := I) (M := M) g₁ g₂ t -
      forwardUniqueDissipation (I := I) (M := M) g₁ Sfield t =
    ((C_R + 4 * C_Ric + 1 + δ * C_A + δ⁻¹ + C_V) *
          forwardUniqueEnergy (I := I) (M := M) g₁ g₂ t +
        δ * C_A * forwardUniqueDissipation (I := I) (M := M) g₁ Sfield t) +
      ((ε - 2) * forwardUniqueDissipation (I := I) (M := M) g₁ Sfield t +
        (ε⁻¹ * C_U + C_rem + 1) * forwardUniqueEnergy (I := I) (M := M) g₁ g₂ t) -
      (δ * C_A + ε - 1) * forwardUniqueDissipation (I := I) (M := M) g₁ Sfield t := by
    ring
  linarith [h1, h2, hkey, hring]

end Capstone

end DifferentialGeometry.PDE.RicciFlow

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Energy/Inequality.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Energy/Vanishing.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open DifferentialGeometry.TensorMetric
  (metricDiffAt metricDiffAt_apply metricDiffAt_self metricDiffSq metricDiffSq_def)

open Bundle Manifold MeasureTheory Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [T2Space M]
variable [CompactSpace M] [I.Boundaryless]

section EdgeValue

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] [I.Boundaryless] in
private theorem normSq0S_zero (g : SmoothRiemannianMetric I M) (x : M) (s : ℕ) :
    normSq0S (I := I) g x s 0 = 0 :=
  ((tensor0SMetricData (I := I) g x s).inner_self_eq_zero_iff 0).2 rfl

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] [I.Boundaryless] in
private theorem eq_zero_of_normSq0S (g : SmoothRiemannianMetric I M) (x : M) (s : ℕ)
    {A : Tensor0SSpace s I x} (h : normSq0S (I := I) g x s A = 0) : A = 0 :=
  ((tensor0SMetricData (I := I) g x s).inner_self_eq_zero_iff A).1 h

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem energy_nonneg (g₁ g₂ : ℝ → SmoothRiemannianMetric I M) (t : ℝ) :
    0 ≤ forwardUniqueEnergy (I := I) (M := M) g₁ g₂ t :=
  integral_nonneg fun x => density_nonneg (I := I) g₁ g₂ t x

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
theorem density_eq_zero_of_eq (g₁ g₂ : ℝ → SmoothRiemannianMetric I M) {t : ℝ}
    (h : g₁ t = g₂ t) (x : M) :
    forwardUniqueDensity (I := I) g₁ g₂ t x = 0 := by
  rw [forwardUniqueDensity, metricDiffSq_def, connectionDifferenceSq_def, rmDiffSq_def, h]
  rw [metricDiffAt_self, connectionDifferenceLowAt_self, rmDiffLowAt_self,
    normSq0S_zero, normSq0S_zero, normSq0S_zero]
  ring

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem energy_eq_zero_of_eq (g₁ g₂ : ℝ → SmoothRiemannianMetric I M) {t : ℝ}
    (h : g₁ t = g₂ t) :
    forwardUniqueEnergy (I := I) (M := M) g₁ g₂ t = 0 := by
  simp only [forwardUniqueEnergy, density_eq_zero_of_eq (I := I) g₁ g₂ h, integral_zero]

end EdgeValue

section EnergyZero

theorem energy_zero_on
    (g₁ g₂ : ℝ → SmoothRiemannianMetric I M)
    (Adot : ℝ → (x : M) → Tensor0SSpace 3 I x)
    (Sdot : ℝ → (x : M) → Tensor0SSpace 4 I x)
    (Sfield : ℝ → Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4)
    (Uflux : ℝ → Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 5)
    (rem : ℝ → (x : M) → Tensor0SSpace 4 I x)
    {a c ε δ C_A C_R C_Ric C_V C_U C_rem : ℝ}
    (hac : a < c)
    (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g₁ p.1) x₀ p.2 i j)
        (Ioo a c ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hdens : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => forwardUniqueDensity (I := I) g₁ g₂ p.1 p.2)
      (Ioo a c ×ˢ (Set.univ : Set M)))
    (hPDE₁ : ∀ t ∈ Ioo a c, ∀ (x : M) (X Y : TangentSpace I x),
      HasDerivAt (fun r : ℝ => (g₁ r).inner x X Y)
        ((-2 : ℝ) * metricRicciAt (I := I) (g₁ t) x
          (fun i : Fin 2 => if i = 0 then X else Y)) t)
    (hPDE₂ : ∀ t ∈ Ioo a c, ∀ (x : M) (X Y : TangentSpace I x),
      HasDerivAt (fun r : ℝ => (g₂ r).inner x X Y)
        ((-2 : ℝ) * metricRicciAt (I := I) (g₂ t) x
          (fun i : Fin 2 => if i = 0 then X else Y)) t)
    (hA : ∀ t ∈ Ioo a c, ∀ (x : M) (v : Fin 3 → TangentSpace I x),
      HasDerivAt (fun r : ℝ => connectionDifferenceLowAt (I := I) (g₁ r) (g₂ r) x v) (Adot t x v) t)
    (hS : ∀ t ∈ Ioo a c, ∀ (x : M) (v : Fin 4 → TangentSpace I x),
      HasDerivAt (fun r : ℝ => rmDiffLowAt (I := I) (g₁ r) (g₂ r) x v) (Sdot t x v) t)
    (hε : 0 < ε) (hδ : 0 < δ) (habs : δ * C_A + ε ≤ 1)
    (hcar : ∀ t ∈ Ioo a c, ∀ x, Sfield t x = rmDiffLowAt (I := I) (g₁ t) (g₂ t) x)
    (hSdec : ∀ t ∈ Ioo a c, ∀ x, Sdot t x =
      roughLap0SField (I := I) (g₁ t) (Sfield t) x +
        covDiv0SField (I := I) (g₁ t) (Uflux t) x + rem t x)
    (hUb : ∀ t ∈ Ioo a c, ∀ x, normSq0S (I := I) (g₁ t) x 5 (Uflux t x) ≤
      C_U * forwardUniqueDensity (I := I) g₁ g₂ t x)
    (hrem : ∀ t ∈ Ioo a c, ∀ x, normSq0S (I := I) (g₁ t) x 4 (rem t x) ≤
      C_rem * forwardUniqueDensity (I := I) g₁ g₂ t x)
    (hreact : ∀ t ∈ Ioo a c, ∀ x,
      movingReact0S (I := I) (g₁ t) x 2 (metricRicciAt (I := I) (g₁ t) x)
          (metricDiffAt (I := I) (g₁ t) (g₂ t) x) +
        movingReact0S (I := I) (g₁ t) x 3 (metricRicciAt (I := I) (g₁ t) x)
          (connectionDifferenceLowAt (I := I) (g₁ t) (g₂ t) x) +
        movingReact0S (I := I) (g₁ t) x 4 (metricRicciAt (I := I) (g₁ t) x)
          (rmDiffLowAt (I := I) (g₁ t) (g₂ t) x) ≤
      C_R * forwardUniqueDensity (I := I) g₁ g₂ t x)
    (hRic : ∀ t ∈ Ioo a c, ∀ x, normSq0S (I := I) (g₁ t) x 2
        (metricRicciAt (I := I) (g₁ t) x - metricRicciAt (I := I) (g₂ t) x) ≤
      C_Ric * forwardUniqueDensity (I := I) g₁ g₂ t x)
    (hAdot : ∀ t ∈ Ioo a c, ∀ x, normSq0S (I := I) (g₁ t) x 3 (Adot t x) ≤
      C_A * (forwardUniqueDensity (I := I) g₁ g₂ t x +
        normSq0S (I := I) (g₁ t) x 5 (metricNabla0S (I := I) (g₁ t) (Sfield t) x)))
    (hvol : ∀ t ∈ Ioo a c, ∀ x, (1 / 2 : ℝ) * traceTimeDerivMetric (I := I) g₁ t x ≤ C_V)
    (hirest : ∀ t ∈ Ioo a c, Integrable (fun x => rateRest (I := I) g₁ g₂ Adot t x)
      (riemannianMeasureFamily (I := I) (M := M) g₁ t))
    (hipair : ∀ t ∈ Ioo a c, Integrable
      (fun x => 2 * inner0S (I := I) (g₁ t) x 4 (Sdot t x)
        (rmDiffLowAt (I := I) (g₁ t) (g₂ t) x))
      (riemannianMeasureFamily (I := I) (M := M) g₁ t))
    (hilap : ∀ t ∈ Ioo a c, Integrable (fun x => inner0S (I := I) (g₁ t) x 4
        (roughLap0SField (I := I) (g₁ t) (Sfield t) x) (Sfield t x))
      (riemannianMeasureFamily (I := I) (M := M) g₁ t))
    (hidiv : ∀ t ∈ Ioo a c, Integrable (fun x => inner0S (I := I) (g₁ t) x 4
        (covDiv0SField (I := I) (g₁ t) (Uflux t) x) (Sfield t x))
      (riemannianMeasureFamily (I := I) (M := M) g₁ t))
    (hirem : ∀ t ∈ Ioo a c, Integrable
      (fun x => inner0S (I := I) (g₁ t) x 4 (rem t x) (Sfield t x))
      (riemannianMeasureFamily (I := I) (M := M) g₁ t))
    (hinab : ∀ t ∈ Ioo a c, Integrable (fun x => inner0S (I := I) (g₁ t) x 5
        (metricNabla0S (I := I) (g₁ t) (Sfield t) x) (Uflux t x))
      (riemannianMeasureFamily (I := I) (M := M) g₁ t))
    (hidis : ∀ t ∈ Ioo a c, Integrable (fun x => normSq0S (I := I) (g₁ t) x 5
        (metricNabla0S (I := I) (g₁ t) (Sfield t) x))
      (riemannianMeasureFamily (I := I) (M := M) g₁ t))
    (hidens : ∀ t ∈ Ioo a c, Integrable (fun x => forwardUniqueDensity (I := I) g₁ g₂ t x)
      (riemannianMeasureFamily (I := I) (M := M) g₁ t))
    (hinit : g₁ a = g₂ a)
    (hcont : ContinuousOn (forwardUniqueEnergy (I := I) (M := M) g₁ g₂) (Icc a c)) :
    ∀ t ∈ Icc a c, forwardUniqueEnergy (I := I) (M := M) g₁ g₂ t = 0 := by
  refine DifferentialGeometry.Analysis.ODE.gronwall_zero_on
    (K := C_R + 4 * C_Ric + 2 + δ * C_A + δ⁻¹ + C_V + ε⁻¹ * C_U + C_rem) hac
    (forwardUniqueEnergy (I := I) (M := M) g₁ g₂)
    (forwardUniqueRate (I := I) (M := M) g₁ g₂ Adot Sdot)
    hcont (energy_eq_zero_of_eq (I := I) g₁ g₂ hinit)
    (fun t _ => energy_nonneg (I := I) g₁ g₂ t)
    (fun t ht => forwardUniqueEnergy_hasDerivAt (I := I) g₁ g₂ Adot Sdot isOpen_Ioo ht
      hgram hdens (hPDE₁ t ht) (hPDE₂ t ht) (hA t ht) (hS t ht))
    (fun t ht => ?_)
  have hle := forwardUniqueRate_le (I := I) g₁ g₂ Adot Sdot (Sfield t) (Uflux t) (rem t)
    hε hδ habs (hcar t ht) (hSdec t ht) (hUb t ht) (hrem t ht) (hreact t ht) (hRic t ht)
    (hAdot t ht) (hvol t ht) (hirest t ht) (hipair t ht) (hilap t ht) (hidiv t ht)
    (hirem t ht) (hinab t ht) (hidis t ht) (hidens t ht)
  have hD := dissipation_nonneg (I := I) (M := M) g₁ (Sfield t) t
  linarith

end EnergyZero

section IntegralZero

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] [I.Boundaryless] in
private theorem metricExtInner {g g' : SmoothRiemannianMetric I M}
    (h : ∀ (x : M) (v w : TangentSpace I x), g.inner x v w = g'.inner x v w) : g = g' := by
  obtain ⟨i₁, s₁, p₁, b₁, c₁⟩ := g
  obtain ⟨i₂, s₂, p₂, b₂, c₂⟩ := g'
  have hi : i₁ = i₂ :=
    funext fun x => ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => h x v w
  subst hi
  rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem metric_eq_of_energy_zero (g₁ g₂ : ℝ → SmoothRiemannianMetric I M) {t : ℝ}
    (hdcont : Continuous (fun x => forwardUniqueDensity (I := I) g₁ g₂ t x))
    (hidens : Integrable (fun x => forwardUniqueDensity (I := I) g₁ g₂ t x)
      (riemannianMeasureFamily (I := I) (M := M) g₁ t))
    (hE : forwardUniqueEnergy (I := I) (M := M) g₁ g₂ t = 0) :
    g₁ t = g₂ t := by
  rw [forwardUniqueEnergy] at hE
  have hae : (fun x => forwardUniqueDensity (I := I) g₁ g₂ t x)
      =ᵐ[riemannianMeasureFamily (I := I) (M := M) g₁ t] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg
      (fun x => density_nonneg (I := I) g₁ g₂ t x) hidens).mp hE
  have : (riemannianMeasureFamily (I := I) (M := M) g₁ t).IsOpenPosMeasure := by
    rw [riemannianMeasureFamily_def]
    exact riemannianVolumeMeasure_isOpenPosMeasure (I := I) (M := M) (g₁ t)
  have heq : (fun x => forwardUniqueDensity (I := I) g₁ g₂ t x) = 0 :=
    (Continuous.ae_eq_iff_eq (riemannianMeasureFamily (I := I) (M := M) g₁ t)
      hdcont continuous_const).mp hae
  refine metricExtInner (I := I) fun x X Y => ?_
  have hx : forwardUniqueDensity (I := I) g₁ g₂ t x = 0 := congrFun heq x
  have hmnn : (0 : ℝ) ≤ metricDiffSq (I := I) (g₁ t) (g₂ t) x := by
    rw [metricDiffSq_def]; exact normSq0S_nonneg (I := I) (g₁ t) x 2 _
  have hmle := metricDiffSq_le_dens (I := I) g₁ g₂ t x
  have hm : normSq0S (I := I) (g₁ t) x 2 (metricDiffAt (I := I) (g₁ t) (g₂ t) x) = 0 := by
    rw [← metricDiffSq_def]; linarith
  have h0 : metricDiffAt (I := I) (g₁ t) (g₂ t) x = 0 :=
    eq_zero_of_normSq0S (I := I) (g₁ t) x 2 hm
  have hval := congrArg (fun A : Tensor0SSpace 2 I x =>
    A (fun i : Fin 2 => if i = 0 then X else Y)) h0
  simp only [metricDiffAt_apply, Tensor0SSpace.zero_apply] at hval
  norm_num at hval
  linarith [hval]

end IntegralZero

section Capstone

theorem metrics_eq_on
    (g₁ g₂ : ℝ → SmoothRiemannianMetric I M)
    (Adot : ℝ → (x : M) → Tensor0SSpace 3 I x)
    (Sdot : ℝ → (x : M) → Tensor0SSpace 4 I x)
    (Sfield : ℝ → Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4)
    (Uflux : ℝ → Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 5)
    (rem : ℝ → (x : M) → Tensor0SSpace 4 I x)
    {a c ε δ C_A C_R C_Ric C_V C_U C_rem : ℝ}
    (hac : a < c)
    (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g₁ p.1) x₀ p.2 i j)
        (Ioo a c ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hdens : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => forwardUniqueDensity (I := I) g₁ g₂ p.1 p.2)
      (Ioo a c ×ˢ (Set.univ : Set M)))
    (hPDE₁ : ∀ t ∈ Ioo a c, ∀ (x : M) (X Y : TangentSpace I x),
      HasDerivAt (fun r : ℝ => (g₁ r).inner x X Y)
        ((-2 : ℝ) * metricRicciAt (I := I) (g₁ t) x
          (fun i : Fin 2 => if i = 0 then X else Y)) t)
    (hPDE₂ : ∀ t ∈ Ioo a c, ∀ (x : M) (X Y : TangentSpace I x),
      HasDerivAt (fun r : ℝ => (g₂ r).inner x X Y)
        ((-2 : ℝ) * metricRicciAt (I := I) (g₂ t) x
          (fun i : Fin 2 => if i = 0 then X else Y)) t)
    (hA : ∀ t ∈ Ioo a c, ∀ (x : M) (v : Fin 3 → TangentSpace I x),
      HasDerivAt (fun r : ℝ => connectionDifferenceLowAt (I := I) (g₁ r) (g₂ r) x v) (Adot t x v) t)
    (hS : ∀ t ∈ Ioo a c, ∀ (x : M) (v : Fin 4 → TangentSpace I x),
      HasDerivAt (fun r : ℝ => rmDiffLowAt (I := I) (g₁ r) (g₂ r) x v) (Sdot t x v) t)
    (hε : 0 < ε) (hδ : 0 < δ) (habs : δ * C_A + ε ≤ 1)
    (hcar : ∀ t ∈ Ioo a c, ∀ x, Sfield t x = rmDiffLowAt (I := I) (g₁ t) (g₂ t) x)
    (hSdec : ∀ t ∈ Ioo a c, ∀ x, Sdot t x =
      roughLap0SField (I := I) (g₁ t) (Sfield t) x +
        covDiv0SField (I := I) (g₁ t) (Uflux t) x + rem t x)
    (hUb : ∀ t ∈ Ioo a c, ∀ x, normSq0S (I := I) (g₁ t) x 5 (Uflux t x) ≤
      C_U * forwardUniqueDensity (I := I) g₁ g₂ t x)
    (hrem : ∀ t ∈ Ioo a c, ∀ x, normSq0S (I := I) (g₁ t) x 4 (rem t x) ≤
      C_rem * forwardUniqueDensity (I := I) g₁ g₂ t x)
    (hreact : ∀ t ∈ Ioo a c, ∀ x,
      movingReact0S (I := I) (g₁ t) x 2 (metricRicciAt (I := I) (g₁ t) x)
          (metricDiffAt (I := I) (g₁ t) (g₂ t) x) +
        movingReact0S (I := I) (g₁ t) x 3 (metricRicciAt (I := I) (g₁ t) x)
          (connectionDifferenceLowAt (I := I) (g₁ t) (g₂ t) x) +
        movingReact0S (I := I) (g₁ t) x 4 (metricRicciAt (I := I) (g₁ t) x)
          (rmDiffLowAt (I := I) (g₁ t) (g₂ t) x) ≤
      C_R * forwardUniqueDensity (I := I) g₁ g₂ t x)
    (hRic : ∀ t ∈ Ioo a c, ∀ x, normSq0S (I := I) (g₁ t) x 2
        (metricRicciAt (I := I) (g₁ t) x - metricRicciAt (I := I) (g₂ t) x) ≤
      C_Ric * forwardUniqueDensity (I := I) g₁ g₂ t x)
    (hAdot : ∀ t ∈ Ioo a c, ∀ x, normSq0S (I := I) (g₁ t) x 3 (Adot t x) ≤
      C_A * (forwardUniqueDensity (I := I) g₁ g₂ t x +
        normSq0S (I := I) (g₁ t) x 5 (metricNabla0S (I := I) (g₁ t) (Sfield t) x)))
    (hvol : ∀ t ∈ Ioo a c, ∀ x, (1 / 2 : ℝ) * traceTimeDerivMetric (I := I) g₁ t x ≤ C_V)
    (hirest : ∀ t ∈ Ioo a c, Integrable (fun x => rateRest (I := I) g₁ g₂ Adot t x)
      (riemannianMeasureFamily (I := I) (M := M) g₁ t))
    (hipair : ∀ t ∈ Ioo a c, Integrable
      (fun x => 2 * inner0S (I := I) (g₁ t) x 4 (Sdot t x)
        (rmDiffLowAt (I := I) (g₁ t) (g₂ t) x))
      (riemannianMeasureFamily (I := I) (M := M) g₁ t))
    (hilap : ∀ t ∈ Ioo a c, Integrable (fun x => inner0S (I := I) (g₁ t) x 4
        (roughLap0SField (I := I) (g₁ t) (Sfield t) x) (Sfield t x))
      (riemannianMeasureFamily (I := I) (M := M) g₁ t))
    (hidiv : ∀ t ∈ Ioo a c, Integrable (fun x => inner0S (I := I) (g₁ t) x 4
        (covDiv0SField (I := I) (g₁ t) (Uflux t) x) (Sfield t x))
      (riemannianMeasureFamily (I := I) (M := M) g₁ t))
    (hirem : ∀ t ∈ Ioo a c, Integrable
      (fun x => inner0S (I := I) (g₁ t) x 4 (rem t x) (Sfield t x))
      (riemannianMeasureFamily (I := I) (M := M) g₁ t))
    (hinab : ∀ t ∈ Ioo a c, Integrable (fun x => inner0S (I := I) (g₁ t) x 5
        (metricNabla0S (I := I) (g₁ t) (Sfield t) x) (Uflux t x))
      (riemannianMeasureFamily (I := I) (M := M) g₁ t))
    (hidis : ∀ t ∈ Ioo a c, Integrable (fun x => normSq0S (I := I) (g₁ t) x 5
        (metricNabla0S (I := I) (g₁ t) (Sfield t) x))
      (riemannianMeasureFamily (I := I) (M := M) g₁ t))
    (hidens : ∀ t ∈ Icc a c, Integrable (fun x => forwardUniqueDensity (I := I) g₁ g₂ t x)
      (riemannianMeasureFamily (I := I) (M := M) g₁ t))
    (hdcont : ∀ t ∈ Icc a c, Continuous (fun x => forwardUniqueDensity (I := I) g₁ g₂ t x))
    (hinit : g₁ a = g₂ a)
    (hcont : ContinuousOn (forwardUniqueEnergy (I := I) (M := M) g₁ g₂) (Icc a c)) :
    ∀ t ∈ Icc a c, g₁ t = g₂ t := by
  have hzero := energy_zero_on (I := I) g₁ g₂ Adot Sdot Sfield Uflux rem hac hgram hdens
    hPDE₁ hPDE₂ hA hS hε hδ habs hcar hSdec hUb hrem hreact hRic hAdot hvol hirest hipair
    hilap hidiv hirem hinab hidis (fun t ht => hidens t (Ioo_subset_Icc_self ht)) hinit hcont
  exact fun t ht => metric_eq_of_energy_zero (I := I) g₁ g₂ (hdcont t ht) (hidens t ht)
    (hzero t ht)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] [I.Boundaryless] in
theorem metrics_eq_ico (g₁ g₂ : ℝ → SmoothRiemannianMetric I M) {a b : ℝ}
    (h : ∀ c ∈ Ioo a b, ∀ t ∈ Icc a c, g₁ t = g₂ t) :
    ∀ t ∈ Ico a b, g₁ t = g₂ t := by
  intro t ht
  have htb : t < b := ht.2
  have hat : a ≤ t := ht.1
  refine h ((t + b) / 2) ⟨by linarith, by linarith⟩ t ⟨hat, by linarith⟩

end Capstone

end DifferentialGeometry.PDE.RicciFlow

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Energy/Vanishing.lean ======
