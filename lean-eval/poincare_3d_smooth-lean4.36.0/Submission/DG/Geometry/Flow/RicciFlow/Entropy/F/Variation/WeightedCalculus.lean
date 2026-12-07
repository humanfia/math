-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Connection/LeviCivita/Chart/LogDensity.lean, DifferentialGeometry/Geometry/Connection/LeviCivita/Variation/RicciCoord.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/F/Functional.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/F/Variation/WeightedCalculus.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Integration.DivergenceTheorem.Green.Identities
import Submission.DG.Geometry.Connection.ChartBridge.Connection.Christoffel
import Submission.DG.Geometry.Connection.LeviCivita.Variation.Connection
import Submission.DG.Analysis.Integration.Measure.Chart.Density
import Submission.DG.Analysis.Integration.Measure.Family.VolumeVariation
import Submission.DG.Analysis.Integration.DivergenceTheorem.Local.Formula
import Submission.DG.Geometry.Connection.MetricTrace.Higher
import Submission.DG.Tensor.RSTensor.Coordinates.BundleBasis
import Submission.DG.Tensor.RSTensor.Coordinates.Components
import Submission.DG.Tensor.RSTensor.Coordinates.CoordinateBasis
import Submission.DG.Tensor.RSTensor.Coordinates.Field
import Submission.DG.Geometry.Coordinates.NablaComponents.TensorRS.ApplyInput
import Submission.DG.Geometry.Coordinates.MetricCompatibility.Coordinate
import Submission.DG.Geometry.Coordinates.MetricCompatibility.Inverse
import Submission.DG.Geometry.Coordinates.Frame.Coordinate
import Submission.DG.Geometry.Connection.LeviCivita.Basic
import Submission.DG.Geometry.Coordinates.Calculus.FixedBaseDerivative

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Connection/LeviCivita/Chart/LogDensity.lean ======
section

open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

namespace DifferentialGeometry.Geometry.Connection

open Bundle
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [CompleteSpace E]
variable [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

private lemma traceChristoffelAlg
    {Idx : Type*} [Fintype Idx]
    (gInv : Idx → Idx → ℝ) (D : Idx → Idx → Idx → ℝ)
    (hsym : ∀ i j : Idx, gInv i j = gInv j i) (p : Idx) :
    (∑ a : Idx,
        (1 / 2 : ℝ) *
          ∑ l : Idx, gInv a l * (D p a l + D a p l - D l p a))
      =
    (1 / 2 : ℝ) * ∑ i : Idx, ∑ j : Idx, gInv i j * D p i j := by
  classical
  let S₁ : ℝ := ∑ a : Idx, ∑ l : Idx, gInv a l * D p a l
  let S₂ : ℝ := ∑ a : Idx, ∑ l : Idx, gInv a l * D a p l
  let S₃ : ℝ := ∑ a : Idx, ∑ l : Idx, gInv a l * D l p a
  have hS₃ : S₃ = S₂ := by
    unfold S₂ S₃
    calc
      (∑ a : Idx, ∑ l : Idx, gInv a l * D l p a)
          = ∑ l : Idx, ∑ a : Idx, gInv a l * D l p a := by
            rw [Finset.sum_comm]
      _ = ∑ l : Idx, ∑ a : Idx, gInv l a * D l p a := by
            refine Finset.sum_congr rfl fun l _ => ?_
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [hsym a l]
      _ = ∑ a : Idx, ∑ l : Idx, gInv a l * D a p l := rfl
  have hsplit :
      (∑ a : Idx, ∑ l : Idx, gInv a l * (D p a l + D a p l - D l p a))
        = S₁ + S₂ - S₃ := by
    unfold S₁ S₂ S₃
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  calc
    (∑ a : Idx,
        (1 / 2 : ℝ) *
          ∑ l : Idx, gInv a l * (D p a l + D a p l - D l p a))
        =
      (1 / 2 : ℝ) *
        (∑ a : Idx, ∑ l : Idx, gInv a l * (D p a l + D a p l - D l p a)) := by
          rw [Finset.mul_sum]
    _ = (1 / 2 : ℝ) * (S₁ + S₂ - S₃) := by
          rw [hsplit]
    _ = (1 / 2 : ℝ) * S₁ := by
          rw [hS₃]
          ring
    _ = (1 / 2 : ℝ) * ∑ i : Idx, ∑ j : Idx, gInv i j * D p i j := rfl

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] in
omit [InnerProductSpace ℝ E] in
theorem lcTrace_halfTrace
    (g : SmoothRiemannianMetric I M) (x : M)
    (p : Fin (Module.finrank ℝ E)) :
    (∑ a : Fin (Module.finrank ℝ E),
        chartChristoffel (I := I) g x p a a (extChartAt I x x))
      =
    (1 / 2 : ℝ) *
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          chartInvGramMatrix (I := I) g x x i j *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p
              (fun y : E =>
                DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x ((extChartAt I x).symm y) i j)
              (extChartAt I x x) := by
  classical
  let y₀ : E := extChartAt I x x
  have hsymm_y₀ : (extChartAt I x).symm y₀ = x := by
    simp only [y₀]
    rw [(extChartAt I x).left_inv (mem_extChartAt_source (I := I) x)]
  let gInv : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun i j => chartInvGramMatrix (I := I) g x x i j
  let D :
      Fin (Module.finrank ℝ E) →
        Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun r i j =>
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) r (chartGramOnE (I := I) g x i j) y₀
  have hsym : ∀ i j : Fin (Module.finrank ℝ E), gInv i j = gInv j i := by
    intro i j
    exact (chartInvGramMatrix_symm (I := I) g x x j i)
  have hformula :
      ∀ a : Fin (Module.finrank ℝ E),
        chartChristoffel (I := I) g x p a a y₀ =
          (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
            gInv a l * (D p a l + D a p l - D l p a) := by
    intro a
    rw [chartChristoffel_def]
    simp only [gInv, D, hsymm_y₀]
    refine congrArg (fun t => (1 / 2 : ℝ) * t) ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [show chartGramOnE (I := I) g x l a = chartGramOnE (I := I) g x a l from
          funext fun y => chartGramOnE_symm (I := I) g x l a y,
        show chartGramOnE (I := I) g x l p = chartGramOnE (I := I) g x p l from
          funext fun y => chartGramOnE_symm (I := I) g x l p y]
  calc
    (∑ a : Fin (Module.finrank ℝ E),
        chartChristoffel (I := I) g x p a a y₀)
        =
      ∑ a : Fin (Module.finrank ℝ E),
        (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
          gInv a l * (D p a l + D a p l - D l p a) := by
          refine Finset.sum_congr rfl fun a _ => hformula a
    _ =
      (1 / 2 : ℝ) * ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E), gInv i j * D p i j := by
          exact traceChristoffelAlg gInv D hsym p
    _ =
      (1 / 2 : ℝ) *
        ∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E),
            chartInvGramMatrix (I := I) g x x i j *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p
                (fun y : E =>
                  DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x ((extChartAt I x).symm y) i j)
                y₀ := rfl

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] in
omit [InnerProductSpace ℝ E] in
theorem lcTrace_logDensity
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (x : M)
    (p : Fin (Module.finrank ℝ E)) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p
        (chartDensityOnE (I := I) g x) (extChartAt I x x) /
      chartDensity (I := I) g x x
      =
    ∑ a : Fin (Module.finrank ℝ E),
      chartChristoffel (I := I) g x p a a (extChartAt I x x) := by
  have hρ :
      chartDensityOnE (I := I) g x (extChartAt I x x) =
        chartDensity (I := I) g x x := by
    change chartDensity (I := I) g x ((extChartAt I x).symm (extChartAt I x x)) =
      chartDensity (I := I) g x x
    rw [(extChartAt I x).left_inv (mem_extChartAt_source (I := I) x)]
  calc
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p
        (chartDensityOnE (I := I) g x) (extChartAt I x x) /
      chartDensity (I := I) g x x
        =
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p
        (chartDensityOnE (I := I) g x) (extChartAt I x x) /
      chartDensityOnE (I := I) g x (extChartAt I x x) := by
          rw [hρ]
    _ =
      (1 / 2 : ℝ) *
        ∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E),
            chartInvGramMatrix (I := I) g x x i j *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p
                (fun y : E =>
                  DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x ((extChartAt I x).symm y) i j)
                (extChartAt I x x) := by
          exact
            chartDensityOnE_partial_div_eq_half_trace_invGram_partialGram
              (I := I) g x p
    _ =
      ∑ a : Fin (Module.finrank ℝ E),
        chartChristoffel (I := I) g x p a a (extChartAt I x x) := by
          exact (lcTrace_halfTrace (I := I) g x p).symm

end DifferentialGeometry.Geometry.Connection
end
-- ====== end DifferentialGeometry/Geometry/Connection/LeviCivita/Chart/LogDensity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/LeviCivita/Variation/RicciCoord.lean ======
section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section


namespace DifferentialGeometry.Geometry.Connection

open Bundle
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]
variable {Idx : Type*} [Fintype Idx]
variable {u : Set M}

section RicciCoordVariation

open DifferentialGeometry.Tensor.Coordinates

variable [DecidableEq (CoordinateIdx (𝕜 := Real) E)]

def trace2
    {ι : Type*} [Fintype ι]
    (gInv T : ι -> ι -> Real) : Real :=
  ∑ i : ι, ∑ j : ι, gInv i j * T i j


theorem trace2_deriv
    {ι : Type*} [Fintype ι]
    {timeSet : Set Real} {base : Real}
    {gInvPath TPath : Real -> ι -> ι -> Real}
    {gInvDot TDot : ι -> ι -> Real}
    (hgInv :
      ∀ i j : ι,
        HasDerivWithinAt (fun s : Real => gInvPath s i j)
          (gInvDot i j) timeSet base)
    (hT :
      ∀ i j : ι,
        HasDerivWithinAt (fun s : Real => TPath s i j)
          (TDot i j) timeSet base) :
    HasDerivWithinAt
      (fun s : Real => trace2 (gInvPath s) (TPath s))
      ((Finset.univ : Finset ι).sum fun i =>
        (Finset.univ : Finset ι).sum fun j =>
          gInvDot i j * TPath base i j + gInvPath base i j * TDot i j)
      timeSet base := by
  unfold trace2
  refine HasDerivWithinAt.fun_sum ?_
  intro i _
  refine HasDerivWithinAt.fun_sum ?_
  intro j _
  have h := (hgInv i j).mul (hT i j)
  change HasDerivWithinAt
    (fun s : Real => gInvPath s i j * TPath s i j)
    (gInvDot i j * TPath base i j + gInvPath base i j * TDot i j)
    timeSet base at h
  exact h

theorem trace2_neg
    {ι : Type*} [Fintype ι]
    (gInvDot metricVariation T U : ι -> ι -> Real)
    (h : ∀ i j : ι, gInvDot i j = -metricVariation i j) :
    ((Finset.univ : Finset ι).sum fun i =>
      (Finset.univ : Finset ι).sum fun j =>
        gInvDot i j * T i j + U i j) =
      -trace2 metricVariation T +
        ((Finset.univ : Finset ι).sum fun i =>
          (Finset.univ : Finset ι).sum fun j => U i j) := by
  classical
  unfold trace2
  calc
    ((Finset.univ : Finset ι).sum fun i =>
      (Finset.univ : Finset ι).sum fun j =>
        gInvDot i j * T i j + U i j)
        =
      ((Finset.univ : Finset ι).sum fun i =>
        (Finset.univ : Finset ι).sum fun j =>
          gInvDot i j * T i j) +
        ((Finset.univ : Finset ι).sum fun i =>
          (Finset.univ : Finset ι).sum fun j => U i j) := by
        simp [Finset.sum_add_distrib]
    _ =
      ((Finset.univ : Finset ι).sum fun i =>
        (Finset.univ : Finset ι).sum fun j =>
          -metricVariation i j * T i j) +
        ((Finset.univ : Finset ι).sum fun i =>
          (Finset.univ : Finset ι).sum fun j => U i j) := by
        refine congrArg (fun z =>
          z + ((Finset.univ : Finset ι).sum fun i =>
            (Finset.univ : Finset ι).sum fun j => U i j)) ?_
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [h i j]
    _ =
      -((Finset.univ : Finset ι).sum fun i =>
        (Finset.univ : Finset ι).sum fun j =>
          metricVariation i j * T i j) +
        ((Finset.univ : Finset ι).sum fun i =>
          (Finset.univ : Finset ι).sum fun j => U i j) := by
        simp [Finset.sum_neg_distrib]

private def covDGamma
    {ι : Type*} [Fintype ι]
    (Gamma A : ι -> ι -> ι -> Real)
    (dA : ι -> ι -> ι -> ι -> Real)
    (dir k i j : ι) : Real :=
  dA dir i j k +
    (∑ a : ι, Gamma dir a k * A i j a) -
    (∑ a : ι, Gamma dir i a * A a j k) -
    (∑ a : ι, Gamma dir j a * A i a k)

private theorem curvVarAlg
    {ι : Type*} [Fintype ι]
    (Gamma A : ι -> ι -> ι -> Real)
    (dA : ι -> ι -> ι -> ι -> Real)
    (hGammaSymm : ∀ a b c : ι, Gamma a b c = Gamma b a c)
    (i k j m : ι) :
    dA i k j m - dA k i j m +
        (∑ a : ι, (A k j a * Gamma i a m + Gamma k j a * A i a m)) -
        (∑ a : ι, (A i j a * Gamma k a m + Gamma i j a * A k a m)) =
      covDGamma Gamma A dA i m k j -
        covDGamma Gamma A dA k m i j := by
  classical
  unfold covDGamma
  have hmid :
      (∑ a : ι, Gamma i k a * A a j m) =
        ∑ a : ι, Gamma k i a * A a j m := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hGammaSymm i k a]
  have hleft :
      (∑ a : ι, A k j a * Gamma i a m) =
        ∑ a : ι, Gamma i a m * A k j a := by
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  have hright :
      (∑ a : ι, A i j a * Gamma k a m) =
        ∑ a : ι, Gamma k a m * A i j a := by
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hleft, hright, hmid]
  ring

def gammaCoordDerivAt
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real)
    (timeSet : Set Real) (base : Real) (x0 : M)
    (gammaDot :
      M -> CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E ->
        CoordinateIdx (𝕜 := Real) E -> Real) : Prop :=
  ∀ i j k : CoordinateIdx (𝕜 := Real) E,
    HasDerivWithinAt
      (fun s : Real =>
        DifferentialGeometry.Geometry.Curvature.christoffelCoordAt (I := I) (G.connection s) x0 i j
          k)
      (gammaDot x0 k i j)
      timeSet
      base

def gammaMixedCoordAt
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real)
    (timeSet : Set Real) (base : Real) (x0 : M)
    (gammaDot :
      M -> CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E ->
        CoordinateIdx (𝕜 := Real) E -> Real) : Prop :=
  ∀ dir i j k : CoordinateIdx (𝕜 := Real) E,
    HasDerivWithinAt
      (fun s : Real =>
        DifferentialGeometry.Geometry.Curvature.christoffelCoordDerivAt (I := I) (G.connection s)
          x0 dir i j k)
      (mvfderiv (I := I) (fun y : M => gammaDot y k i j) x0
        (coordinateFrameAt (I := I) x0 dir x0))
      timeSet
      base

def gammaCovCoordAt
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (gammaDot :
      M -> CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E ->
        CoordinateIdx (𝕜 := Real) E -> Real)
    (x0 : M)
    (dir k i j : CoordinateIdx (𝕜 := Real) E) : Real :=
  mvfderiv (I := I) (fun y : M => gammaDot y k i j) x0
      (coordinateFrameAt (I := I) x0 dir x0) +
    (∑ a : CoordinateIdx (𝕜 := Real) E,
      DifferentialGeometry.Geometry.Curvature.christoffelCoordAt (I := I) cov x0 dir a k *
        gammaDot x0 a i j) -
    (∑ a : CoordinateIdx (𝕜 := Real) E,
      DifferentialGeometry.Geometry.Curvature.christoffelCoordAt (I := I) cov x0 dir i a *
        gammaDot x0 k a j) -
    (∑ a : CoordinateIdx (𝕜 := Real) E,
      DifferentialGeometry.Geometry.Curvature.christoffelCoordAt (I := I) cov x0 dir j a *
        gammaDot x0 k i a)


def gammaTraceCovAt
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (gammaDot :
      M -> CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E ->
        CoordinateIdx (𝕜 := Real) E -> Real)
    (x0 : M) (dir j : CoordinateIdx (𝕜 := Real) E) : Real :=
  ∑ p : CoordinateIdx (𝕜 := Real) E,
    gammaCovCoordAt (I := I) cov gammaDot x0 dir p p j


def ricciVarCoordRHS
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (gammaDot :
      M -> CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E ->
        CoordinateIdx (𝕜 := Real) E -> Real)
    (x0 : M) (i j : CoordinateIdx (𝕜 := Real) E) : Real :=
  (∑ p : CoordinateIdx (𝕜 := Real) E,
    gammaCovCoordAt (I := I) cov gammaDot x0 p p i j) -
    gammaTraceCovAt (I := I) cov gammaDot x0 i j

omit [SigmaCompactSpace M] [T2Space M] [DecidableEq (CoordinateIdx (𝕜 := Real) E)] in
private theorem christoffelCoordAt_symm_of_lc
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : SmoothRiemannianMetric I M)
    (hLC : IsLeviCivita (I := I) cov g)
    (x0 : M) (i j k : CoordinateIdx (𝕜 := Real) E) :
    DifferentialGeometry.Geometry.Curvature.christoffelCoordAt (I := I) cov x0 i j k =
      DifferentialGeometry.Geometry.Curvature.christoffelCoordAt (I := I) cov x0 j i k := by
  have htf : DifferentialGeometry.Geometry.Connection.IsTorsionFree (I := I) cov := hLC.2
  have hzero :
      (coordinateFrameAt_isLocalFrame_one (I := I) x0).coeff k x0
          (cov.torsion x0
            (coordinateFrameAt (I := I) x0 i x0)
            (coordinateFrameAt (I := I) x0 j x0)) = 0 := by
    rw [htf x0]
    simp
  have hskew :=
    DifferentialGeometry.Geometry.Connection.coordinate_torsion_coeff_eq_christoffel_skew
    (I := I) cov x0 i j k
  rw [hzero] at hskew
  simpa [DifferentialGeometry.Geometry.Curvature.christoffelCoordAt] using sub_eq_zero.mp
    hskew.symm

omit [SigmaCompactSpace M] [T2Space M] [DecidableEq (CoordinateIdx (𝕜 := Real) E)] in
private theorem curvVarCoord
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real)
    (hLC : ∀ s : Real,
      IsLeviCivita (I := I) (G.connection s) (G.metric s))
    (timeSet : Set Real) (base : Real) (x0 : M)
    (gammaDot :
      M -> CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E ->
        CoordinateIdx (𝕜 := Real) E -> Real)
    (hvar : gammaCoordDerivAt (I := I) G timeSet base x0 gammaDot)
    (hmix : gammaMixedCoordAt (I := I) G timeSet base x0 gammaDot)
    (i k j m : CoordinateIdx (𝕜 := Real) E) :
    HasDerivWithinAt
      (fun s : Real =>
        DifferentialGeometry.Geometry.Curvature.christoffelCurvCoeffAt (I := I) (G.connection s)
          x0 i k j m)
      (gammaCovCoordAt (I := I) (G.connection base) gammaDot x0 i m k j -
        gammaCovCoordAt (I := I) (G.connection base) gammaDot x0 k m i j)
      timeSet
      base := by
  classical
  have hD_i := hmix i k j m
  have hD_k := hmix k i j m
  have hGamma :
      ∀ a b c : CoordinateIdx (𝕜 := Real) E,
        HasDerivWithinAt
          (fun s : Real =>
            DifferentialGeometry.Geometry.Curvature.christoffelCoordAt (I := I) (G.connection s)
              x0 a b c)
          (gammaDot x0 c a b) timeSet base := by
    intro a b c
    exact hvar a b c
  have hprod_left :
      HasDerivWithinAt
        (fun s : Real =>
          ∑ a : CoordinateIdx (𝕜 := Real) E,
            DifferentialGeometry.Geometry.Curvature.christoffelCoordAt (I := I) (G.connection s)
              x0 k j a *
            DifferentialGeometry.Geometry.Curvature.christoffelCoordAt (I := I) (G.connection s)
              x0 i a m)
        (∑ a : CoordinateIdx (𝕜 := Real) E,
          (gammaDot x0 a k j *
            DifferentialGeometry.Geometry.Curvature.christoffelCoordAt (I := I) (G.connection base)
              x0 i a m +
          DifferentialGeometry.Geometry.Curvature.christoffelCoordAt (I := I) (G.connection base)
              x0 k j a *
            gammaDot x0 m i a))
        timeSet
        base := by
    simpa [Finset.sum_add_distrib] using
      (HasDerivWithinAt.fun_sum
        (fun a _ => (hGamma k j a).mul (hGamma i a m)))
  have hprod_right :
      HasDerivWithinAt
        (fun s : Real =>
          ∑ a : CoordinateIdx (𝕜 := Real) E,
            DifferentialGeometry.Geometry.Curvature.christoffelCoordAt (I := I) (G.connection s)
              x0 i j a *
            DifferentialGeometry.Geometry.Curvature.christoffelCoordAt (I := I) (G.connection s)
              x0 k a m)
        (∑ a : CoordinateIdx (𝕜 := Real) E,
          (gammaDot x0 a i j *
            DifferentialGeometry.Geometry.Curvature.christoffelCoordAt (I := I) (G.connection base)
              x0 k a m +
          DifferentialGeometry.Geometry.Curvature.christoffelCoordAt (I := I) (G.connection base)
              x0 i j a *
            gammaDot x0 m k a))
        timeSet
        base := by
    simpa [Finset.sum_add_distrib] using
      (HasDerivWithinAt.fun_sum
        (fun a _ => (hGamma i j a).mul (hGamma k a m)))
  have hraw :
      HasDerivWithinAt
        (fun s : Real =>
          DifferentialGeometry.Geometry.Curvature.christoffelCurvCoeffAt (I := I) (G.connection s)
            x0 i k j m)
        ((mvfderiv (I := I) (fun y : M => gammaDot y m k j) x0
            (coordinateFrameAt (I := I) x0 i x0) -
          mvfderiv (I := I) (fun y : M => gammaDot y m i j) x0
            (coordinateFrameAt (I := I) x0 k x0)) +
          (∑ a : CoordinateIdx (𝕜 := Real) E,
            (gammaDot x0 a k j *
              DifferentialGeometry.Geometry.Curvature.christoffelCoordAt (I := I)
                (G.connection base) x0 i a m +
            DifferentialGeometry.Geometry.Curvature.christoffelCoordAt (I := I)
                (G.connection base) x0 k j a *
              gammaDot x0 m i a)) -
          (∑ a : CoordinateIdx (𝕜 := Real) E,
            (gammaDot x0 a i j *
              DifferentialGeometry.Geometry.Curvature.christoffelCoordAt (I := I)
                (G.connection base) x0 k a m +
            DifferentialGeometry.Geometry.Curvature.christoffelCoordAt (I := I)
                (G.connection base) x0 i j a *
              gammaDot x0 m k a)))
        timeSet
        base := by
    have h := (((hD_i.sub hD_k).add hprod_left).sub hprod_right)
    change HasDerivWithinAt
      (fun s : Real =>
        DifferentialGeometry.Geometry.Curvature.christoffelCurvCoeffAt
          (I := I) (G.connection s) x0 i k j m)
      _ timeSet base at h
    simpa [DifferentialGeometry.Geometry.Curvature.christoffelCurvCoeffAt,
      sub_eq_add_neg, add_assoc, Finset.sum_add_distrib] using h
  refine hraw.congr_deriv ?_
  have hsymm :
      ∀ a b c : CoordinateIdx (𝕜 := Real) E,
        DifferentialGeometry.Geometry.Curvature.christoffelCoordAt (I := I) (G.connection base) x0
          a b c =
          DifferentialGeometry.Geometry.Curvature.christoffelCoordAt (I := I) (G.connection base)
            x0 b a c := by
    intro a b c
    exact christoffelCoordAt_symm_of_lc (I := I) (G.connection base)
      (G.metric base) (hLC base) x0 a b c
  let Gamma : CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E ->
      CoordinateIdx (𝕜 := Real) E -> Real :=
    fun a b c =>
      DifferentialGeometry.Geometry.Curvature.christoffelCoordAt (I := I) (G.connection base) x0 a
        b c
  let A : CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E ->
      CoordinateIdx (𝕜 := Real) E -> Real :=
    fun a b c => gammaDot x0 c a b
  let dA : CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E ->
      CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E -> Real :=
    fun dir a b c =>
      mvfderiv (I := I) (fun y : M => gammaDot y c a b) x0
        (coordinateFrameAt (I := I) x0 dir x0)
  have hGammaSymm :
      ∀ a b c : CoordinateIdx (𝕜 := Real) E, Gamma a b c = Gamma b a c := by
    intro a b c
    exact hsymm a b c
  simpa [Gamma, A, dA, gammaCovCoordAt, covDGamma] using
    (curvVarAlg Gamma A dA hGammaSymm i k j m)

omit [SigmaCompactSpace M] [T2Space M] [DecidableEq (CoordinateIdx (𝕜 := Real) E)] in
theorem lcRicciVarCoord
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real)
    (hLC : ∀ s : Real,
      IsLeviCivita (I := I) (G.connection s) (G.metric s))
    (timeSet : Set Real) (base : Real) (x0 : M)
    (gammaDot :
      M -> CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E ->
        CoordinateIdx (𝕜 := Real) E -> Real)
    (hvar : gammaCoordDerivAt (I := I) G timeSet base x0 gammaDot)
    (hmix : gammaMixedCoordAt (I := I) G timeSet base x0 gammaDot)
    (i j : CoordinateIdx (𝕜 := Real) E) :
    HasDerivWithinAt
      (fun s : Real =>
        DifferentialGeometry.Geometry.Curvature.christoffelRicciCoeffAt (I := I) (G.connection s)
          x0 i j)
      (ricciVarCoordRHS (I := I) (G.connection base) gammaDot x0 i j)
      timeSet
      base := by
  classical
  have hsum :
      HasDerivWithinAt
        (fun s : Real =>
          ∑ k : CoordinateIdx (𝕜 := Real) E,
            DifferentialGeometry.Geometry.Curvature.christoffelCurvCoeffAt (I := I)
              (G.connection s) x0 k i j k)
        (∑ k : CoordinateIdx (𝕜 := Real) E,
          (gammaCovCoordAt (I := I) (G.connection base) gammaDot x0 k k i j -
            gammaCovCoordAt (I := I) (G.connection base) gammaDot x0 i k k j))
        timeSet
        base := by
    exact HasDerivWithinAt.fun_sum fun k _ =>
      curvVarCoord (I := I) G hLC timeSet base x0 gammaDot hvar hmix k i j k
  refine hsum.congr_deriv ?_
  simp [ricciVarCoordRHS, gammaTraceCovAt, Finset.sum_sub_distrib]


def scalarCoordDerivAt
    (f : M -> Real) (x0 : M) (i : CoordinateIdx (𝕜 := Real) E) : Real :=
  mvfderiv (I := I) f x0 (coordinateFrameAt (I := I) x0 i x0)

def scalarCoordDerivFun
    (f : M -> Real) (x0 : M) (j : CoordinateIdx (𝕜 := Real) E)
    (x : M) : Real :=
  mvfderiv (I := I) f x (coordinateFrameAt (I := I) x0 j x)


def scalarCoordSecondAt
    (f : M -> Real) (x0 : M)
    (i j : CoordinateIdx (𝕜 := Real) E) : Real :=
  mvfderiv (I := I) (scalarCoordDerivFun (I := I) f x0 j) x0
    (coordinateFrameAt (I := I) x0 i x0)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]
    [DecidableEq (CoordinateIdx (𝕜 := Real) E)] in
private theorem mvfderiv_congr_eventually_real
    {f g : M -> Real} {x : M} (v : TangentSpace I x)
    (h : f =ᶠ[nhds x] g) :
    mvfderiv (I := I) f x v = mvfderiv (I := I) g x v := by
  have hmf := Filter.EventuallyEq.mfderiv_eq (I := I) (I' := 𝓘(Real, Real)) h
  have hx : f x = g x := h.eq_of_nhds
  unfold mvfderiv
  rw [hmf, hx]
  rfl

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]
    [DecidableEq (CoordinateIdx (𝕜 := Real) E)] in
theorem traceExtSum
    (gammaDot :
      M -> CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E ->
        CoordinateIdx (𝕜 := Real) E -> Real)
    (x0 : M) (i j : CoordinateIdx (𝕜 := Real) E)
    (hmdiff :
      ∀ p : CoordinateIdx (𝕜 := Real) E,
        MDifferentiableAt I 𝓘(Real, Real)
          (fun y : M => gammaDot y p p j) x0) :
    (∑ p : CoordinateIdx (𝕜 := Real) E,
        mvfderiv (I := I) (fun y : M => gammaDot y p p j) x0
          (coordinateFrameAt (I := I) x0 i x0)) =
      mvfderiv (I := I)
        (fun y : M => ∑ p : CoordinateIdx (𝕜 := Real) E,
          gammaDot y p p j)
        x0 (coordinateFrameAt (I := I) x0 i x0) := by
  classical
  let t : Finset (CoordinateIdx (𝕜 := Real) E) := Finset.univ
  let F : CoordinateIdx (𝕜 := Real) E -> M -> Real :=
    fun p y => gammaDot y p p j
  have hsum := DifferentialGeometry.Tensor.Coordinates.mvfderiv_finset_sum_real
    (I := I) (t := t) (f := F)
    (x := x0) (v := coordinateFrameAt (I := I) x0 i x0)
    (by
      intro p _hp
      exact hmdiff p)
  have hfun :
      t.sum F =
        fun y : M => ∑ p : CoordinateIdx (𝕜 := Real) E, gammaDot y p p j := by
    funext y
    simp [t, F]
  rw [← hfun]
  simpa [t, F] using hsum.symm

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]
    [DecidableEq (CoordinateIdx (𝕜 := Real) E)] in
theorem gammaTracePoint
    (gInv :
      DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M
        (CoordinateIdx (𝕜 := Real) E))
    (metricCovDerivDt gammaDot :
      M -> CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E ->
        CoordinateIdx (𝕜 := Real) E -> Real)
    (metricTrace : M -> Real) (x0 : M)
    (a : CoordinateIdx (𝕜 := Real) E)
    (hgammaTrace :
      (∑ p : CoordinateIdx (𝕜 := Real) E, gammaDot x0 p p a) =
        (1 / 2 : Real) * metricTraceCovAt gInv metricCovDerivDt x0 a)
    (hmetricTrace :
      metricTraceCovAt gInv metricCovDerivDt x0 a =
        scalarCoordDerivAt (I := I) metricTrace x0 a) :
    (∑ p : CoordinateIdx (𝕜 := Real) E, gammaDot x0 p p a) =
      (1 / 2 : Real) * scalarCoordDerivAt (I := I) metricTrace x0 a := by
  rw [hgammaTrace, hmetricTrace]

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]
    [DecidableEq (CoordinateIdx (𝕜 := Real) E)] in
theorem metricTraceCov_eq_deriv
    (gInv :
      DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M
        (CoordinateIdx (𝕜 := Real) E))
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (metricDot : M -> CoordinateIdx (𝕜 := Real) E ->
      CoordinateIdx (𝕜 := Real) E -> Real)
    (metricCovDerivDt :
      M -> CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E ->
        CoordinateIdx (𝕜 := Real) E -> Real)
    (metricTrace : M -> Real) (x0 : M)
    (j : CoordinateIdx (𝕜 := Real) E)
    (metricDotDeriv gInvDeriv :
      CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E -> Real)
    (htrace_deriv :
      scalarCoordDerivAt (I := I) metricTrace x0 j =
        ∑ p : CoordinateIdx (𝕜 := Real) E,
          ∑ l : CoordinateIdx (𝕜 := Real) E,
            (gInv x0 p l * metricDotDeriv p l +
              gInvDeriv p l * metricDot x0 p l))
    (hmetricCov :
      ∀ p l : CoordinateIdx (𝕜 := Real) E,
        metricCovDerivDt x0 j p l =
          metricDotDeriv p l -
            (∑ a : CoordinateIdx (𝕜 := Real) E,
              DifferentialGeometry.Geometry.Curvature.christoffelCoordAt (I := I) cov x0 j p a *
                metricDot x0 a l) -
            (∑ a : CoordinateIdx (𝕜 := Real) E,
              DifferentialGeometry.Geometry.Curvature.christoffelCoordAt (I := I) cov x0 j l a *
                metricDot x0 p a))
    (hinv_contract :
      (∑ p : CoordinateIdx (𝕜 := Real) E,
        ∑ l : CoordinateIdx (𝕜 := Real) E,
          gInvDeriv p l * metricDot x0 p l) =
        -∑ p : CoordinateIdx (𝕜 := Real) E,
          ∑ l : CoordinateIdx (𝕜 := Real) E,
            gInv x0 p l *
              ((∑ a : CoordinateIdx (𝕜 := Real) E,
                DifferentialGeometry.Geometry.Curvature.christoffelCoordAt (I := I) cov x0 j p a *
                  metricDot x0 a l) +
               (∑ a : CoordinateIdx (𝕜 := Real) E,
                DifferentialGeometry.Geometry.Curvature.christoffelCoordAt (I := I) cov x0 j l a *
                  metricDot x0 p a))) :
    metricTraceCovAt gInv metricCovDerivDt x0 j =
      scalarCoordDerivAt (I := I) metricTrace x0 j := by
  classical
  let correction :
      CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E -> Real :=
    fun p l =>
      (∑ a : CoordinateIdx (𝕜 := Real) E,
        DifferentialGeometry.Geometry.Curvature.christoffelCoordAt (I := I) cov x0 j p a *
          metricDot x0 a l) +
      (∑ a : CoordinateIdx (𝕜 := Real) E,
        DifferentialGeometry.Geometry.Curvature.christoffelCoordAt (I := I) cov x0 j l a *
          metricDot x0 p a)
  calc
    metricTraceCovAt gInv metricCovDerivDt x0 j =
        ∑ p : CoordinateIdx (𝕜 := Real) E,
          ∑ l : CoordinateIdx (𝕜 := Real) E,
            gInv x0 p l * (metricDotDeriv p l - correction p l) := by
          unfold metricTraceCovAt correction
          refine Finset.sum_congr rfl fun p _ => ?_
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [hmetricCov p l]
          ring
    _ =
        (∑ p : CoordinateIdx (𝕜 := Real) E,
          ∑ l : CoordinateIdx (𝕜 := Real) E,
            gInv x0 p l * metricDotDeriv p l) -
        (∑ p : CoordinateIdx (𝕜 := Real) E,
          ∑ l : CoordinateIdx (𝕜 := Real) E,
            gInv x0 p l * correction p l) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun l _ => ?_
          ring
    _ =
        (∑ p : CoordinateIdx (𝕜 := Real) E,
          ∑ l : CoordinateIdx (𝕜 := Real) E,
            gInv x0 p l * metricDotDeriv p l) +
        (∑ p : CoordinateIdx (𝕜 := Real) E,
          ∑ l : CoordinateIdx (𝕜 := Real) E,
            gInvDeriv p l * metricDot x0 p l) := by
          rw [hinv_contract]
          unfold correction
          ring
    _ = scalarCoordDerivAt (I := I) metricTrace x0 j := by
          rw [htrace_deriv]
          simp [Finset.sum_add_distrib]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]
    [DecidableEq (CoordinateIdx (𝕜 := Real) E)] in
theorem traceDerivAt
    (gInv : DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (metricDot : M -> Idx -> Idx -> Real)
    (metricTrace : M -> Real)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    {x : M} (d : Idx)
    (htrace :
      metricTrace =ᶠ[nhds x]
        fun y : M => ∑ p : Idx, ∑ l : Idx,
          gInv y p l * metricDot y p l)
    (hgInv_mdiff : ∀ p l : Idx,
      MDifferentiableAt I 𝓘(Real, Real) (fun y : M => gInv y p l) x)
    (hmetricDot_mdiff : ∀ p l : Idx,
      MDifferentiableAt I 𝓘(Real, Real) (fun y : M => metricDot y p l) x) :
    mvfderiv (I := I) metricTrace x (frame d x) =
      ∑ p : Idx, ∑ l : Idx,
        (gInv x p l *
          mvfderiv (I := I) (fun y : M => metricDot y p l)
            x (frame d x) +
        mvfderiv (I := I) (fun y : M => gInv y p l)
            x (frame d x) *
          metricDot x p l) := by
  classical
  have hcongr := mvfderiv_congr_eventually_real
    (I := I) (x := x) (frame d x) htrace
  rw [hcongr]
  have hmdiffInner : ∀ p : Idx,
      MDifferentiableAt I 𝓘(Real, Real)
        (fun y : M => ∑ l : Idx, gInv y p l * metricDot y p l) x := by
    intro p
    have hmd :=
      DifferentialGeometry.Tensor.Coordinates.mdiffAt_finset_sum_real
        (I := I) (t := (Finset.univ : Finset Idx))
        (f := fun l y => gInv y p l * metricDot y p l)
        (by
          intro l _hl
          exact (hgInv_mdiff p l).mul (hmetricDot_mdiff p l))
    have hfun :
        ((Finset.univ : Finset Idx).sum
          (fun l : Idx => fun y : M =>
            gInv y p l * metricDot y p l)) =
          (fun y : M =>
            ∑ l : Idx, gInv y p l * metricDot y p l) := by
      funext y
      simp
    rw [← hfun]
    exact hmd
  have houter :
      mvfderiv (I := I)
          (fun y : M => ∑ p : Idx, ∑ l : Idx,
            gInv y p l * metricDot y p l)
          x (frame d x) =
        ∑ p : Idx,
          mvfderiv (I := I)
            (fun y : M => ∑ l : Idx, gInv y p l * metricDot y p l)
            x (frame d x) := by
    have hsum := DifferentialGeometry.Tensor.Coordinates.mvfderiv_finset_sum_real
      (I := I) (t := (Finset.univ : Finset Idx))
      (f := fun p y => ∑ l : Idx, gInv y p l * metricDot y p l)
      (x := x) (v := frame d x)
      (by
        intro p _hp
        exact hmdiffInner p)
    have hfun :
        ((Finset.univ : Finset Idx).sum
          (fun p : Idx => fun y : M =>
            ∑ l : Idx, gInv y p l * metricDot y p l)) =
          (fun y : M => ∑ p : Idx, ∑ l : Idx,
            gInv y p l * metricDot y p l) := by
      funext y
      simp
    rw [← hfun]
    exact hsum
  rw [houter]
  refine Finset.sum_congr rfl fun p _hp => ?_
  have hinner :
      mvfderiv (I := I)
          (fun y : M => ∑ l : Idx, gInv y p l * metricDot y p l)
          x (frame d x) =
        ∑ l : Idx,
          mvfderiv (I := I)
            (fun y : M => gInv y p l * metricDot y p l)
            x (frame d x) := by
    have hsum := DifferentialGeometry.Tensor.Coordinates.mvfderiv_finset_sum_real
      (I := I) (t := (Finset.univ : Finset Idx))
      (f := fun l y => gInv y p l * metricDot y p l)
      (x := x) (v := frame d x)
      (by
        intro l _hl
        exact (hgInv_mdiff p l).mul (hmetricDot_mdiff p l))
    have hfun :
        ((Finset.univ : Finset Idx).sum
          (fun l : Idx => fun y : M =>
            gInv y p l * metricDot y p l)) =
          (fun y : M =>
            ∑ l : Idx, gInv y p l * metricDot y p l) := by
      funext y
      simp
    rw [← hfun]
    exact hsum
  rw [hinner]
  refine Finset.sum_congr rfl fun l _hl => ?_
  simpa [mul_comm, mul_left_comm, mul_assoc] using
    DifferentialGeometry.Tensor.Coordinates.mvfderiv_mul_real
      (I := I) (x := x) (frame d x)
      (hgInv_mdiff p l) (hmetricDot_mdiff p l)

private theorem traceCancelAlg
    {ι : Type*} [Fintype ι]
    (G V DU : ι -> ι -> Real)
    (Γ : ι -> ι -> Real)
    (hDU : ∀ p l : ι,
      DU p l =
        -((∑ a : ι, Γ a p * G a l) +
          (∑ a : ι, Γ a l * G p a))) :
    (∑ p : ι, ∑ l : ι, DU p l * V p l) =
      -∑ p : ι, ∑ l : ι,
        G p l *
          ((∑ a : ι, Γ p a * V a l) +
           (∑ a : ι, Γ l a * V p a)) := by
  classical
  have hfirst :
      (∑ p : ι, ∑ l : ι,
        (∑ a : ι, Γ a p * G a l) * V p l) =
        ∑ p : ι, ∑ l : ι,
          G p l * (∑ a : ι, Γ p a * V a l) := by
    calc
      (∑ p : ι, ∑ l : ι,
        (∑ a : ι, Γ a p * G a l) * V p l)
          =
        ∑ p : ι, ∑ l : ι, ∑ a : ι,
          Γ a p * G a l * V p l := by
            refine Finset.sum_congr rfl fun p _ => ?_
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.sum_mul]
      _ = ∑ a : ι, ∑ l : ι, ∑ p : ι,
          Γ a p * G a l * V p l := by
            calc
              (∑ p : ι, ∑ l : ι, ∑ a : ι,
                Γ a p * G a l * V p l)
                  =
                ∑ p : ι, ∑ a : ι, ∑ l : ι,
                  Γ a p * G a l * V p l := by
                    refine Finset.sum_congr rfl fun p _ => ?_
                    rw [Finset.sum_comm]
              _ = ∑ a : ι, ∑ p : ι, ∑ l : ι,
                  Γ a p * G a l * V p l := by
                    rw [Finset.sum_comm]
              _ = ∑ a : ι, ∑ l : ι, ∑ p : ι,
                  Γ a p * G a l * V p l := by
                    refine Finset.sum_congr rfl fun a _ => ?_
                    rw [Finset.sum_comm]
      _ = ∑ p : ι, ∑ l : ι, ∑ a : ι,
          Γ p a * G p l * V a l := by
            simp
      _ = ∑ p : ι, ∑ l : ι,
          G p l * (∑ a : ι, Γ p a * V a l) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            ring_nf
  have hsecond :
      (∑ p : ι, ∑ l : ι,
        (∑ a : ι, Γ a l * G p a) * V p l) =
        ∑ p : ι, ∑ l : ι,
          G p l * (∑ a : ι, Γ l a * V p a) := by
    calc
      (∑ p : ι, ∑ l : ι,
        (∑ a : ι, Γ a l * G p a) * V p l)
          =
        ∑ p : ι, ∑ l : ι, ∑ a : ι,
          Γ a l * G p a * V p l := by
            refine Finset.sum_congr rfl fun p _ => ?_
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.sum_mul]
      _ = ∑ p : ι, ∑ a : ι, ∑ l : ι,
          Γ a l * G p a * V p l := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_comm]
      _ = ∑ p : ι, ∑ l : ι, ∑ a : ι,
          Γ l a * G p l * V p a := by
            simp
      _ = ∑ p : ι, ∑ l : ι,
          G p l * (∑ a : ι, Γ l a * V p a) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            ring_nf
  calc
    (∑ p : ι, ∑ l : ι, DU p l * V p l)
        =
      ∑ p : ι, ∑ l : ι,
        -((∑ a : ι, Γ a p * G a l) +
          (∑ a : ι, Γ a l * G p a)) * V p l := by
        refine Finset.sum_congr rfl fun p _ => ?_
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hDU p l]
    _ =
      -((∑ p : ι, ∑ l : ι,
          (∑ a : ι, Γ a p * G a l) * V p l) +
        (∑ p : ι, ∑ l : ι,
          (∑ a : ι, Γ a l * G p a) * V p l)) := by
        simp [add_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    _ =
      -((∑ p : ι, ∑ l : ι,
          G p l * (∑ a : ι, Γ p a * V a l)) +
        (∑ p : ι, ∑ l : ι,
          G p l * (∑ a : ι, Γ l a * V p a))) := by
        rw [hfirst, hsecond]
    _ =
      -∑ p : ι, ∑ l : ι,
        G p l *
          ((∑ a : ι, Γ p a * V a l) +
           (∑ a : ι, Γ l a * V p a)) := by
        simp [Finset.sum_add_distrib, mul_add]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]
    [DecidableEq (CoordinateIdx (𝕜 := Real) E)] in
theorem gInvTraceCancel
    (gInv : DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (metricDot : M -> Idx -> Idx -> Real)
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (x : M) (d : Idx)
    (hzero : ∀ p l : Idx,
      DifferentialGeometry.Tensor.Coordinates.inverseMetricCovDerivForMetricCompInFrame
        (I := I) gInv cov frame hframe x d p l = 0) :
    (∑ p : Idx, ∑ l : Idx,
      mvfderiv (I := I) (fun y : M => gInv y p l) x (frame d x) *
        metricDot x p l) =
      -∑ p : Idx, ∑ l : Idx,
        gInv x p l *
          ((∑ a : Idx,
            DifferentialGeometry.Tensor.Coordinates.christoffelSymbolInFrame cov frame hframe x d p
              a *
              metricDot x a l) +
           (∑ a : Idx,
            DifferentialGeometry.Tensor.Coordinates.christoffelSymbolInFrame cov frame hframe x d l
              a *
              metricDot x p a)) := by
  classical
  let DU : Idx -> Idx -> Real := fun p l =>
    mvfderiv (I := I) (fun y : M => gInv y p l) x (frame d x)
  let G : Idx -> Idx -> Real := fun p l => gInv x p l
  let V : Idx -> Idx -> Real := fun p l => metricDot x p l
  let Γ : Idx -> Idx -> Real := fun a c =>
    DifferentialGeometry.Tensor.Coordinates.christoffelSymbolInFrame cov frame hframe x d a c
  have hDU : ∀ p l : Idx,
      DU p l =
        -((∑ a : Idx, Γ a p * G a l) +
          (∑ a : Idx, Γ a l * G p a)) := by
    intro p l
    have hz := hzero p l
    unfold DifferentialGeometry.Tensor.Coordinates.inverseMetricCovDerivForMetricCompInFrame at hz
    change DU p l +
        (∑ a : Idx, Γ a p * G a l) +
        (∑ a : Idx, Γ a l * G p a) = 0 at hz
    linarith
  simpa [DU, G, V, Γ] using traceCancelAlg G V DU Γ hDU

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]
    [DecidableEq (CoordinateIdx (𝕜 := Real) E)] in
theorem traceCovEqDeriv
    (gInv : DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (metricDot : M -> Idx -> Idx -> Real)
    (metricCovDerivDt : M -> Idx -> Idx -> Idx -> Real)
    (metricTrace : M -> Real)
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    {x : M} (d : Idx)
    (hmetricCov : ∀ p l : Idx,
      metricCovDerivDt x d p l =
        dotCovAt (I := I) cov frame hframe metricDot x d p l)
    (htrace :
      metricTrace =ᶠ[nhds x]
        fun y : M => ∑ p : Idx, ∑ l : Idx,
          gInv y p l * metricDot y p l)
    (hgInv_mdiff : ∀ p l : Idx,
      MDifferentiableAt I 𝓘(Real, Real) (fun y : M => gInv y p l) x)
    (hmetricDot_mdiff : ∀ p l : Idx,
      MDifferentiableAt I 𝓘(Real, Real) (fun y : M => metricDot y p l) x)
    (hzero : ∀ p l : Idx,
      DifferentialGeometry.Tensor.Coordinates.inverseMetricCovDerivForMetricCompInFrame
        (I := I) gInv cov frame hframe x d p l = 0) :
    metricTraceCovAt gInv metricCovDerivDt x d =
      mvfderiv (I := I) metricTrace x (frame d x) := by
  classical
  have htraceDeriv := traceDerivAt
    (I := I) gInv metricDot metricTrace frame d htrace
    hgInv_mdiff hmetricDot_mdiff
  have hcancel := gInvTraceCancel
    (I := I) gInv metricDot cov frame hframe x d hzero
  calc
    metricTraceCovAt gInv metricCovDerivDt x d =
        ∑ p : Idx, ∑ l : Idx,
          gInv x p l *
            dotCovAt (I := I) cov frame hframe metricDot x d p l := by
          unfold metricTraceCovAt
          refine Finset.sum_congr rfl fun p _ => ?_
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [hmetricCov p l]
    _ =
        (∑ p : Idx, ∑ l : Idx,
          gInv x p l *
            mvfderiv (I := I) (fun y : M => metricDot y p l)
              x (frame d x)) +
        (∑ p : Idx, ∑ l : Idx,
          mvfderiv (I := I) (fun y : M => gInv y p l)
              x (frame d x) *
            metricDot x p l) := by
          rw [hcancel]
          unfold dotCovAt
          simp [Finset.sum_add_distrib, Finset.sum_sub_distrib,
            Finset.mul_sum, mul_add, mul_sub]
          ring
    _ =
        ∑ p : Idx, ∑ l : Idx,
          (gInv x p l *
            mvfderiv (I := I) (fun y : M => metricDot y p l)
              x (frame d x) +
          mvfderiv (I := I) (fun y : M => gInv y p l)
              x (frame d x) *
            metricDot x p l) := by
          simp [Finset.sum_add_distrib]
    _ = mvfderiv (I := I) metricTrace x (frame d x) := htraceDeriv.symm

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]
    [DecidableEq (CoordinateIdx (𝕜 := Real) E)] in
theorem gammaTraceDeriv
    (gammaDot :
      M -> CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E ->
        CoordinateIdx (𝕜 := Real) E -> Real)
    (metricTrace : M -> Real) (x0 : M)
    (i j : CoordinateIdx (𝕜 := Real) E)
    (htrace_eventual :
      (fun y : M => ∑ p : CoordinateIdx (𝕜 := Real) E,
        gammaDot y p p j) =ᶠ[nhds x0]
          fun y : M =>
            (1 / 2 : Real) *
              scalarCoordDerivFun (I := I) metricTrace x0 j y)
    (hscalar_mdiff :
      MDifferentiableAt I 𝓘(Real, Real)
        (scalarCoordDerivFun (I := I) metricTrace x0 j) x0) :
    mvfderiv (I := I)
        (fun y : M => ∑ p : CoordinateIdx (𝕜 := Real) E,
          gammaDot y p p j)
        x0 (coordinateFrameAt (I := I) x0 i x0) =
      (1 / 2 : Real) *
        scalarCoordSecondAt (I := I) metricTrace x0 i j := by
  have hcongr := mvfderiv_congr_eventually_real
    (I := I) (x := x0)
    (coordinateFrameAt (I := I) x0 i x0) htrace_eventual
  rw [hcongr]
  have hconst := mvfderiv_const_mul
    (I := I) (c := (1 / 2 : Real))
    (f := scalarCoordDerivFun (I := I) metricTrace x0 j)
    (x := x0) hscalar_mdiff
  change mvfderiv (I := I)
      (fun y : M =>
        (1 / 2 : Real) *
          scalarCoordDerivFun (I := I) metricTrace x0 j y)
      x0 (coordinateFrameAt (I := I) x0 i x0) = _
  rw [hconst]
  rfl

end RicciCoordVariation

end DifferentialGeometry.Geometry.Connection
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/LeviCivita/Variation/RicciCoord.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/F/Functional.lean ======
section


set_option autoImplicit false

open DifferentialGeometry.Geometry.Connection
namespace DifferentialGeometry.PDE.RicciFlow.Entropy

noncomputable section

open Filter MeasureTheory
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

variable {M : Type*}


variable {M : Type*}

def expNegPotentialDensity (potential : M -> Real) : M -> Real :=
  fun x => Real.exp (-(potential x))

def expNegPotentialWeightedMeasure [MeasurableSpace M] (mu : Measure M)
    (potential : M -> Real) : Measure M :=
  mu.withDensity fun x => ENNReal.ofReal (expNegPotentialDensity potential x)

theorem expNegPotentialWeightedMeasure_integral_eq_base
    [MeasurableSpace M] (mu : Measure M) (potential integrand : M -> Real)
    (hmeas :
      AEMeasurable
        (fun x : M => ENNReal.ofReal (expNegPotentialDensity potential x))
        mu) :
    (∫ x, integrand x ∂(expNegPotentialWeightedMeasure mu potential)) =
      ∫ x, expNegPotentialDensity potential x * integrand x ∂mu := by
  rw [expNegPotentialWeightedMeasure]
  rw [integral_withDensity_eq_integral_toReal_smul₀
    (μ := mu)
    (f := fun x : M => ENNReal.ofReal (expNegPotentialDensity potential x))
    hmeas
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
    integrand]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall ?_
  intro x
  have hnonneg : 0 ≤ expNegPotentialDensity potential x :=
    le_of_lt (Real.exp_pos _)
  simp [ENNReal.toReal_ofReal hnonneg, smul_eq_mul]

theorem expWeightedIBP_of_baseIntegral_zero [MeasurableSpace M]
    (mu : Measure M) (potential lapPotential gradPotentialNormSq : M -> Real)
    (hmeas :
      AEMeasurable
        (fun x : M => ENNReal.ofReal (expNegPotentialDensity potential x))
        mu)
    (hbase :
      ∫ x,
        expNegPotentialDensity potential x *
          (lapPotential x - gradPotentialNormSq x)
        ∂mu = 0) :
    ∫ x, (lapPotential x - gradPotentialNormSq x)
      ∂(expNegPotentialWeightedMeasure mu potential) = 0 := by
  rw [expNegPotentialWeightedMeasure_integral_eq_base
    (mu := mu) (potential := potential)
    (integrand := fun x : M => lapPotential x - gradPotentialNormSq x)
    hmeas]
  exact hbase

def fFunctionalBracket (scalarCurvature gradPotentialNormSq : M -> Real) :
    M -> Real :=
  fun x => scalarCurvature x + gradPotentialNormSq x

def fFunctionalClosedBracket (scalarCurvature lapPotential : M -> Real) :
    M -> Real :=
  fun x => scalarCurvature x + lapPotential x

def fFunctionalClosedBracketVariation
    (scalarCurvatureVariation lapPotentialVariation : M -> Real) :
    M -> Real :=
  fun x => scalarCurvatureVariation x + lapPotentialVariation x

def fFunctional [MeasurableSpace M] (mu : Measure M)
    (scalarCurvature gradPotentialNormSq potential : M -> Real) : Real :=
  ∫ x, fFunctionalBracket scalarCurvature gradPotentialNormSq x
    ∂(expNegPotentialWeightedMeasure mu potential)

theorem fFunctional_eq_integral [MeasurableSpace M] (mu : Measure M)
    (scalarCurvature gradPotentialNormSq potential : M -> Real) :
    fFunctional mu scalarCurvature gradPotentialNormSq potential =
      ∫ x, fFunctionalBracket scalarCurvature gradPotentialNormSq x
        ∂(expNegPotentialWeightedMeasure mu potential) := rfl

def fFunctionalAlong [MeasurableSpace M] (mu : Real -> Measure M)
    (scalarCurvature gradPotentialNormSq potential : Real -> M -> Real) :
    Real -> Real :=
  fun s => fFunctional (mu s) (scalarCurvature s) (gradPotentialNormSq s)
    (potential s)

def FFunctionalHasFirstVariationAt [MeasurableSpace M]
    (mu : Real -> Measure M)
    (scalarCurvature gradPotentialNormSq potential : Real -> M -> Real)
    (s0 firstVariation : Real) : Prop :=
  HasDerivAt (fFunctionalAlong mu scalarCurvature gradPotentialNormSq potential)
    firstVariation s0

def fFunctionalFirstVariation [MeasurableSpace M]
    (mu : Real -> Measure M)
    (scalarCurvature gradPotentialNormSq potential : Real -> M -> Real)
    (s0 : Real) : Real :=
  deriv (fFunctionalAlong mu scalarCurvature gradPotentialNormSq potential) s0

theorem fFunctionalFirstVariation_eq_of_hasFirstVariationAt [MeasurableSpace M]
    {mu : Real -> Measure M}
    {scalarCurvature gradPotentialNormSq potential : Real -> M -> Real}
    {s0 firstVariation : Real}
    (h :
      FFunctionalHasFirstVariationAt mu scalarCurvature gradPotentialNormSq
        potential s0 firstVariation) :
    fFunctionalFirstVariation mu scalarCurvature gradPotentialNormSq potential s0 =
      firstVariation := by
  unfold fFunctionalFirstVariation FFunctionalHasFirstVariationAt at *
  exact h.deriv

theorem expNegPotentialDensity_hasDerivAt
    {potentialPath : Real -> M -> Real} {s0 : Real}
    {potentialVariation : M -> Real}
    (hpotential_deriv :
      ∀ x : M,
        HasDerivAt (fun s : Real => potentialPath s x)
          (potentialVariation x) s0)
    (x : M) :
    HasDerivAt
      (fun s : Real => expNegPotentialDensity (potentialPath s) x)
      (-(potentialVariation x) *
        expNegPotentialDensity (potentialPath s0) x)
      s0 := by
  have h := (hpotential_deriv x).neg.exp
  simpa [expNegPotentialDensity, mul_comm, mul_left_comm, mul_assoc] using h

def expWeightedMeasureVariationFactor
    (potentialVariation metricVariationTrace : M -> Real) : M -> Real :=
  fun x => metricVariationTrace x / 2 - potentialVariation x

def expWeightedIntegralVariationIntegrand
    (potential potentialVariation metricVariationTrace phi phiVariation :
      M -> Real) :
    M -> Real :=
  fun x =>
    expNegPotentialDensity potential x *
      (phiVariation x +
        phi x *
          expWeightedMeasureVariationFactor potentialVariation
            metricVariationTrace x)

end

end DifferentialGeometry.PDE.RicciFlow.Entropy
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/F/Functional.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/F/Variation/WeightedCalculus.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

open DifferentialGeometry.Geometry.Connection
namespace DifferentialGeometry.PDE.RicciFlow.Entropy

noncomputable section

open Filter MeasureTheory
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

variable {M : Type*}

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem weightedIBP
    [I.Boundaryless] [T2Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M)
    {potential : M -> Real}
    (hpotential : ContMDiff I 𝓘(Real, Real) ∞ potential)
    (hmeas :
      AEMeasurable
        (fun x : M => ENNReal.ofReal (expNegPotentialDensity potential x))
        (riemannianVolumeMeasure (I := I) (M := M) g))
    (hlap :
      Integrable (fun x : M =>
        expNegPotentialDensity potential x *
          DifferentialGeometry.Geometry.Operator.ΔG
            (I := I) g ⟨_, hpotential⟩ x)
        (riemannianVolumeMeasure (I := I) (M := M) g))
    (hgrad :
      Integrable (fun x : M =>
        expNegPotentialDensity potential x *
          g.inner x
            ((DifferentialGeometry.Geometry.Operator.gradG
              (I := I) g ⟨_, hpotential⟩ :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
            ((DifferentialGeometry.Geometry.Operator.gradG
              (I := I) g ⟨_, hpotential⟩ :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x))
        (riemannianVolumeMeasure (I := I) (M := M) g)) :
    ∫ x,
      (DifferentialGeometry.Geometry.Operator.ΔG
          (I := I) g ⟨_, hpotential⟩ x -
        g.inner x
          ((DifferentialGeometry.Geometry.Operator.gradG
            (I := I) g ⟨_, hpotential⟩ :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
          ((DifferentialGeometry.Geometry.Operator.gradG
            (I := I) g ⟨_, hpotential⟩ :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x))
      ∂(expNegPotentialWeightedMeasure
          (riemannianVolumeMeasure (I := I) (M := M) g) potential) = 0 := by
  apply expWeightedIBP_of_baseIntegral_zero
    (mu := riemannianVolumeMeasure (I := I) (M := M) g)
    (potential := potential)
    (lapPotential :=
      DifferentialGeometry.Geometry.Operator.ΔG
        (I := I) g ⟨_, hpotential⟩)
    (gradPotentialNormSq := fun x : M =>
      g.inner x
        ((DifferentialGeometry.Geometry.Operator.gradG
          (I := I) g ⟨_, hpotential⟩ :
          Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
        ((DifferentialGeometry.Geometry.Operator.gradG
          (I := I) g ⟨_, hpotential⟩ :
          Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x))
  · exact hmeas
  · simpa [expNegPotentialDensity] using
      DifferentialGeometry.Integral.DivergenceTheorem.expNegIBP
        (I := I) g hpotential hlap hgrad

omit [TopologicalSpace M] in
theorem bracket_eq_closed_of_ibp [MeasurableSpace M]
    (mu : Measure M)
    (scalarCurvature lapPotential gradPotentialNormSq potential : M -> Real)
    (hscalar_int :
      Integrable scalarCurvature
        (expNegPotentialWeightedMeasure mu potential))
    (hlap_int :
      Integrable lapPotential
        (expNegPotentialWeightedMeasure mu potential))
    (hgrad_int :
      Integrable gradPotentialNormSq
        (expNegPotentialWeightedMeasure mu potential))
    (hibp :
      ∫ x, (lapPotential x - gradPotentialNormSq x)
        ∂(expNegPotentialWeightedMeasure mu potential) = 0) :
    (∫ x, fFunctionalBracket scalarCurvature gradPotentialNormSq x
      ∂(expNegPotentialWeightedMeasure mu potential)) =
      ∫ x, fFunctionalClosedBracket scalarCurvature lapPotential x
        ∂(expNegPotentialWeightedMeasure mu potential) := by
  let μw := expNegPotentialWeightedMeasure mu potential
  have hdiff :
      (∫ x, lapPotential x ∂μw) =
        ∫ x, gradPotentialNormSq x ∂μw := by
    have hsub :
        (∫ x, (lapPotential x - gradPotentialNormSq x) ∂μw) =
          (∫ x, lapPotential x ∂μw) -
            ∫ x, gradPotentialNormSq x ∂μw := by
      exact integral_sub hlap_int hgrad_int
    rw [hsub] at hibp
    linarith
  calc
    (∫ x, fFunctionalBracket scalarCurvature gradPotentialNormSq x ∂μw)
        =
      ∫ x, scalarCurvature x + gradPotentialNormSq x ∂μw := by
        rfl
    _ =
      (∫ x, scalarCurvature x ∂μw) +
        ∫ x, gradPotentialNormSq x ∂μw := by
        exact integral_add hscalar_int hgrad_int
    _ =
      (∫ x, scalarCurvature x ∂μw) +
        ∫ x, lapPotential x ∂μw := by
        rw [hdiff]
    _ =
      ∫ x, scalarCurvature x + lapPotential x ∂μw := by
        exact (integral_add hscalar_int hlap_int).symm
    _ =
      ∫ x, fFunctionalClosedBracket scalarCurvature lapPotential x ∂μw := by
        rfl

theorem weightedGreen
    [I.Boundaryless] [T2Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M)
    {potential q : M -> Real}
    (hpotential : ContMDiff I 𝓘(Real, Real) ∞ potential)
    (hq : ContMDiff I 𝓘(Real, Real) ∞ q)
    (hmeas :
      AEMeasurable
        (fun x : M => ENNReal.ofReal (expNegPotentialDensity potential x))
        (riemannianVolumeMeasure (I := I) (M := M) g)) :
    ∫ x,
        DifferentialGeometry.Geometry.Operator.ΔG
          (I := I) g ⟨_, hq⟩ x
      ∂(expNegPotentialWeightedMeasure
          (riemannianVolumeMeasure (I := I) (M := M) g) potential) =
      ∫ x,
        q x *
          (-DifferentialGeometry.Geometry.Operator.ΔG
              (I := I) g ⟨_, hpotential⟩ x +
            g.inner x
              ((DifferentialGeometry.Geometry.Operator.gradG
                (I := I) g ⟨_, hpotential⟩ :
                Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
              ((DifferentialGeometry.Geometry.Operator.gradG
                (I := I) g ⟨_, hpotential⟩ :
                Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x))
      ∂(expNegPotentialWeightedMeasure
          (riemannianVolumeMeasure (I := I) (M := M) g) potential) := by
  classical
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let gradSq : M -> Real := fun x =>
    g.inner x
      ((DifferentialGeometry.Geometry.Operator.gradG
        (I := I) g ⟨_, hpotential⟩ :
        Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
      ((DifferentialGeometry.Geometry.Operator.gradG
        (I := I) g ⟨_, hpotential⟩ :
        Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
  rw [expNegPotentialWeightedMeasure_integral_eq_base
    (mu := μ) (potential := potential)
    (integrand := fun x : M =>
      DifferentialGeometry.Geometry.Operator.ΔG (I := I) g ⟨_, hq⟩ x)
    hmeas]
  rw [expNegPotentialWeightedMeasure_integral_eq_base
    (mu := μ) (potential := potential)
    (integrand := fun x : M =>
      q x *
        (-DifferentialGeometry.Geometry.Operator.ΔG
            (I := I) g ⟨_, hpotential⟩ x + gradSq x))
    hmeas]
  calc
    ∫ x,
        expNegPotentialDensity potential x *
          DifferentialGeometry.Geometry.Operator.ΔG (I := I) g ⟨_, hq⟩ x ∂μ =
      ∫ x,
        q x *
          (expNegPotentialDensity potential x *
            (-DifferentialGeometry.Geometry.Operator.ΔG
                (I := I) g ⟨_, hpotential⟩ x + gradSq x)) ∂μ := by
      simpa [μ, expNegPotentialDensity, gradSq] using
        DifferentialGeometry.Integral.DivergenceTheorem.expNegGreen
          (I := I) g hpotential hq
    _ =
      ∫ x,
        expNegPotentialDensity potential x *
          (q x *
            (-DifferentialGeometry.Geometry.Operator.ΔG
                (I := I) g ⟨_, hpotential⟩ x + gradSq x)) ∂μ := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall ?_
      intro x
      ring

theorem weightedDivZero
    [I.Boundaryless] [T2Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M)
    {potential weightedDivergenceTrace : M -> Real}
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hmeas :
      AEMeasurable
        (fun x : M => ENNReal.ofReal (expNegPotentialDensity potential x))
        (riemannianVolumeMeasure (I := I) (M := M) g))
    (hdiv :
      ∀ x : M,
        DifferentialGeometry.Integral.DivergenceTheorem.divergenceG
            (I := I) g X x =
          expNegPotentialDensity potential x * weightedDivergenceTrace x) :
    ∫ x, weightedDivergenceTrace x
      ∂(expNegPotentialWeightedMeasure
          (riemannianVolumeMeasure (I := I) (M := M) g) potential) = 0 := by
  classical
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  rw [expNegPotentialWeightedMeasure_integral_eq_base
    (mu := μ) (potential := potential)
    (integrand := weightedDivergenceTrace) hmeas]
  calc
    ∫ x, expNegPotentialDensity potential x * weightedDivergenceTrace x ∂μ =
        ∫ x, DifferentialGeometry.Integral.DivergenceTheorem.divergenceG
          (I := I) g X x ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => (hdiv x).symm
    _ = 0 := by
      simpa [μ] using
        DifferentialGeometry.Integral.DivergenceTheorem.integral_divergence_eq_zero_of_compact
          (I := I) g X

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem expNegPotentialDensity_contMDiff
    {potential : M -> Real}
    (hpotential : ContMDiff I 𝓘(Real, Real) ∞ potential) :
    ContMDiff I 𝓘(Real, Real) ∞ (expNegPotentialDensity potential) := by
  change ContMDiff I 𝓘(Real, Real) ∞ (fun x => Real.exp (-(potential x)))
  have h := Real.contDiff_exp.contMDiff.comp hpotential.neg
  simpa only [Function.comp_def] using h

omit [FiniteDimensional ℝ E] in
theorem tangentSectionAction_expNeg
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M -> Type _)⟯)
    {potential : M -> Real}
    (hpotential : ContMDiff I 𝓘(Real, Real) ∞ potential) (x : M) :
    DifferentialGeometry.Integral.DivergenceTheorem.tangentSectionAction
        (I := I) X (expNegPotentialDensity potential) x =
      -expNegPotentialDensity potential x *
        DifferentialGeometry.Integral.DivergenceTheorem.tangentSectionAction
          (I := I) X potential x := by
  have hmf :=
    DifferentialGeometry.Integral.DivergenceTheorem.mfderiv_exp_neg_toLinearMap
      (I := I) (f := potential) (x := x)
      (hpotential.mdifferentiableAt (by simp))
  unfold DifferentialGeometry.Integral.DivergenceTheorem.tangentSectionAction
    expNegPotentialDensity
  change
    (show ℝ from mfderiv I 𝓘(ℝ, ℝ) (fun y : M => Real.exp (-(potential y))) x (X x)) =
      -Real.exp (-(potential x)) *
        (show ℝ from mfderiv I 𝓘(ℝ, ℝ) potential x (X x))
  have happly := congrArg
    (fun L : TangentSpace I x →ₗ[ℝ] ℝ => L (X x)) hmf
  change
    (show ℝ from mfderiv I 𝓘(ℝ, ℝ) (fun y : M => Real.exp (-(potential y))) x (X x)) =
      -Real.exp (-(potential x)) *
        (show ℝ from mfderiv I 𝓘(ℝ, ℝ) potential x (X x)) at happly
  exact happly

def connTraceVec
    {potential : M -> Real}
    (hpotential : ContMDiff I 𝓘(Real, Real) ∞ potential)
    (traceVec : Cₛ^∞⟮I; E, (TangentSpace I : M -> Type _)⟯) :
    Cₛ^∞⟮I; E, (TangentSpace I : M -> Type _)⟯ :=
  DifferentialGeometry.Integral.DivergenceTheorem.smoothSmul
    (I := I) (expNegPotentialDensity potential)
    (expNegPotentialDensity_contMDiff (I := I) hpotential) traceVec

theorem connTraceDivEq
    [I.Boundaryless] (g : SmoothRiemannianMetric I M)
    {potential weightedDivergenceTrace rawTrace actionTrace : M -> Real}
    (hpotential : ContMDiff I 𝓘(Real, Real) ∞ potential)
    (traceVec : Cₛ^∞⟮I; E, (TangentSpace I : M -> Type _)⟯)
    (hdivTrace :
      ∀ x : M,
        DifferentialGeometry.Integral.DivergenceTheorem.divergenceG
            (I := I) g traceVec x =
          rawTrace x)
    (hactionTrace :
      ∀ x : M,
        DifferentialGeometry.Integral.DivergenceTheorem.tangentSectionAction
            (I := I) traceVec potential x =
          actionTrace x)
    (hweighted :
      ∀ x : M,
        weightedDivergenceTrace x = rawTrace x - actionTrace x) :
    ∀ x : M,
      DifferentialGeometry.Integral.DivergenceTheorem.divergenceG
          (I := I) g
          (connTraceVec (I := I) hpotential traceVec) x =
        expNegPotentialDensity potential x * weightedDivergenceTrace x := by
  intro x
  rw [connTraceVec]
  rw [DifferentialGeometry.Integral.DivergenceTheorem.divergence_g_smoothSmul
    (I := I) g (expNegPotentialDensity potential)
    (expNegPotentialDensity_contMDiff (I := I) hpotential) traceVec x]
  rw [hdivTrace x]
  rw [tangentSectionAction_expNeg (I := I) traceVec hpotential x]
  rw [hactionTrace x, hweighted x]
  ring

theorem weightedDivZero_of_connTrace
    [I.Boundaryless] [T2Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M)
    {potential weightedDivergenceTrace rawTrace actionTrace : M -> Real}
    (hpotential : ContMDiff I 𝓘(Real, Real) ∞ potential)
    (traceVec : Cₛ^∞⟮I; E, (TangentSpace I : M -> Type _)⟯)
    (hmeas :
      AEMeasurable
        (fun x : M => ENNReal.ofReal (expNegPotentialDensity potential x))
        (riemannianVolumeMeasure (I := I) (M := M) g))
    (hdivTrace :
      ∀ x : M,
        DifferentialGeometry.Integral.DivergenceTheorem.divergenceG
            (I := I) g traceVec x =
          rawTrace x)
    (hactionTrace :
      ∀ x : M,
        DifferentialGeometry.Integral.DivergenceTheorem.tangentSectionAction
            (I := I) traceVec potential x =
          actionTrace x)
    (hweighted :
      ∀ x : M,
        weightedDivergenceTrace x = rawTrace x - actionTrace x) :
    ∫ x, weightedDivergenceTrace x
      ∂(expNegPotentialWeightedMeasure
          (riemannianVolumeMeasure (I := I) (M := M) g) potential) = 0 := by
  exact weightedDivZero (I := I) g
    (connTraceVec (I := I) hpotential traceVec) hmeas
    (connTraceDivEq (I := I) g hpotential traceVec hdivTrace
      hactionTrace hweighted)

theorem weighted_grad_zero
    [I.Boundaryless] [T2Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M)
    {potential q : M -> Real}
    (hpotential : ContMDiff I 𝓘(Real, Real) ∞ potential)
    (hq : ContMDiff I 𝓘(Real, Real) ∞ q) :
    ∫ x,
        (DifferentialGeometry.Geometry.Operator.ΔG
            (I := I) g ⟨_, hq⟩ x -
          g.inner x
            ((DifferentialGeometry.Geometry.Operator.gradG
              (I := I) g ⟨_, hq⟩) x)
            ((DifferentialGeometry.Geometry.Operator.gradG
              (I := I) g ⟨_, hpotential⟩) x))
      ∂(expNegPotentialWeightedMeasure
          (riemannianVolumeMeasure (I := I) (M := M) g) potential) = 0 := by
  have hmeas :
      AEMeasurable
        (fun x : M => ENNReal.ofReal (expNegPotentialDensity potential x))
        (riemannianVolumeMeasure (I := I) (M := M) g) :=
    (ENNReal.continuous_ofReal.comp
      (expNegPotentialDensity_contMDiff (I := I) hpotential).continuous).aemeasurable
  exact weightedDivZero_of_connTrace (I := I) g hpotential
    (DifferentialGeometry.Geometry.Operator.gradG (I := I) g ⟨_, hq⟩)
    hmeas
    (fun x =>
      (DifferentialGeometry.Geometry.Operator.Δ_g_def
        (I := I) g ⟨_, hq⟩ x).symm)
    (fun x =>
      DifferentialGeometry.Geometry.Operator.tangentSectionAction_eq_inner_grad_g
        (I := I) g ⟨_, hpotential⟩
        (DifferentialGeometry.Geometry.Operator.gradG (I := I) g ⟨_, hq⟩) x)
    (fun _ => rfl)

theorem shiftIntEq
    [I.Boundaryless] [T2Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M)
    {potential q shiftedTrace potentialVariation metricVariationTrace :
      M -> Real}
    (hpotential : ContMDiff I 𝓘(Real, Real) ∞ potential)
    (hq : ContMDiff I 𝓘(Real, Real) ∞ q)
    (hmeas :
      AEMeasurable
        (fun x : M => ENNReal.ofReal (expNegPotentialDensity potential x))
        (riemannianVolumeMeasure (I := I) (M := M) g))
    (hshift :
      ∀ x : M,
        shiftedTrace x =
          DifferentialGeometry.Geometry.Operator.ΔG
            (I := I) g ⟨_, hq⟩ x)
    (hqeq :
      ∀ x : M,
        q x = potentialVariation x - metricVariationTrace x / 2) :
    ∫ x, shiftedTrace x
      ∂(expNegPotentialWeightedMeasure
          (riemannianVolumeMeasure (I := I) (M := M) g) potential) =
      ∫ x,
        expWeightedMeasureVariationFactor potentialVariation
          metricVariationTrace x *
          (DifferentialGeometry.Geometry.Operator.ΔG
              (I := I) g ⟨_, hpotential⟩ x -
            g.inner x
              ((DifferentialGeometry.Geometry.Operator.gradG
                (I := I) g ⟨_, hpotential⟩ :
                Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
              ((DifferentialGeometry.Geometry.Operator.gradG
                (I := I) g ⟨_, hpotential⟩ :
                Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x))
      ∂(expNegPotentialWeightedMeasure
          (riemannianVolumeMeasure (I := I) (M := M) g) potential) := by
  calc
    ∫ x, shiftedTrace x
      ∂(expNegPotentialWeightedMeasure
          (riemannianVolumeMeasure (I := I) (M := M) g) potential) =
        ∫ x,
          DifferentialGeometry.Geometry.Operator.ΔG (I := I) g ⟨_, hq⟩ x
        ∂(expNegPotentialWeightedMeasure
            (riemannianVolumeMeasure (I := I) (M := M) g) potential) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hshift
    _ = ∫ x,
        q x *
          (-DifferentialGeometry.Geometry.Operator.ΔG
              (I := I) g ⟨_, hpotential⟩ x +
            g.inner x
              ((DifferentialGeometry.Geometry.Operator.gradG
                (I := I) g ⟨_, hpotential⟩ :
                Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
              ((DifferentialGeometry.Geometry.Operator.gradG
                (I := I) g ⟨_, hpotential⟩ :
                Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x))
        ∂(expNegPotentialWeightedMeasure
            (riemannianVolumeMeasure (I := I) (M := M) g) potential) := by
      exact weightedGreen (I := I) g hpotential hq hmeas
    _ = ∫ x,
        expWeightedMeasureVariationFactor potentialVariation
          metricVariationTrace x *
          (DifferentialGeometry.Geometry.Operator.ΔG
              (I := I) g ⟨_, hpotential⟩ x -
            g.inner x
              ((DifferentialGeometry.Geometry.Operator.gradG
                (I := I) g ⟨_, hpotential⟩ :
                Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
              ((DifferentialGeometry.Geometry.Operator.gradG
                (I := I) g ⟨_, hpotential⟩ :
                Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x))
        ∂(expNegPotentialWeightedMeasure
            (riemannianVolumeMeasure (I := I) (M := M) g) potential) := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall ?_
      intro x
      dsimp
      rw [hqeq x]
      unfold expWeightedMeasureVariationFactor
      ring

theorem expWeightedMeasureIntegral_hasDerivAt_at
    [T2Space M] [CompactSpace M]
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real)
    {potentialPath phiPath : Real -> M -> Real}
    {s0 : Real}
    {potentialVariation metricVariationTrace phiVariation : M -> Real}
    (hpotential_deriv :
      ∀ x : M,
        HasDerivAt (fun s : Real => potentialPath s x)
          (potentialVariation x) s0)
    (hphi_deriv :
      ∀ x : M,
        HasDerivAt (fun s : Real => phiPath s x)
          (phiVariation x) s0)
    (htrace :
      ∀ x : M,
        traceTimeDerivMetricAt (I := I) G s0 x = metricVariationTrace x)
    (hmetric_regularity :
      MetricFamilyRegularAt (I := I)
        (metricFamilyForMeasure (I := I) (M := M) G) s0)
    (hintegrand_regularity :
      FunctionRegularAt
        (fun s : Real => fun x : M =>
          expNegPotentialDensity (potentialPath s) x * phiPath s x)
        s0) :
    HasDerivAt
      (fun s : Real =>
        ∫ x,
          expNegPotentialDensity (potentialPath s) x * phiPath s x
          ∂(volumeMeasureFamily (I := I) (M := M) G s))
      (∫ x,
        expWeightedIntegralVariationIntegrand
          (potentialPath s0) potentialVariation metricVariationTrace
          (phiPath s0) phiVariation x
        ∂(volumeMeasureFamily (I := I) (M := M) G s0))
      s0 := by
  have hvol :=
    volume_variation_formula_at
      (I := I) (M := M) G
      (f := fun s : Real => fun x : M =>
        expNegPotentialDensity (potentialPath s) x * phiPath s x)
      (t₀ := s0) hmetric_regularity hintegrand_regularity
  refine hvol.congr_deriv ?_
  apply integral_congr_ae
  refine Filter.Eventually.of_forall ?_
  intro x
  have hdens :=
    expNegPotentialDensity_hasDerivAt
      (M := M) (potentialPath := potentialPath)
      (potentialVariation := potentialVariation)
      hpotential_deriv x
  have hprod :
      HasDerivAt
        (fun s : Real =>
          expNegPotentialDensity (potentialPath s) x * phiPath s x)
        (-(potentialVariation x) *
            expNegPotentialDensity (potentialPath s0) x * phiPath s0 x +
          expNegPotentialDensity (potentialPath s0) x * phiVariation x)
        s0 :=
    hdens.mul (hphi_deriv x)
  have hderiv := hprod.deriv
  change
    deriv
        (fun s : Real =>
          expNegPotentialDensity (potentialPath s) x * phiPath s x)
        s0 +
      1 / 2 * traceTimeDerivMetricAt (I := I) G s0 x *
        (expNegPotentialDensity (potentialPath s0) x * phiPath s0 x) =
    expWeightedIntegralVariationIntegrand
      (potentialPath s0) potentialVariation metricVariationTrace
      (phiPath s0) phiVariation x
  rw [hderiv, htrace x]
  unfold expWeightedIntegralVariationIntegrand
    expWeightedMeasureVariationFactor
  ring

def fFunctionalBracketVariation
    (scalarCurvatureVariation gradPotentialNormSqVariation : M -> Real) :
    M -> Real :=
  fun x => scalarCurvatureVariation x + gradPotentialNormSqVariation x

omit [TopologicalSpace M] in
theorem fFunctionalBracket_hasDerivAt
    {scalarCurvaturePath gradPotentialNormSqPath : Real -> M -> Real}
    {s0 : Real}
    {scalarCurvatureVariation gradPotentialNormSqVariation : M -> Real}
    (hscalar_deriv :
      ∀ x : M,
        HasDerivAt (fun s : Real => scalarCurvaturePath s x)
          (scalarCurvatureVariation x) s0)
    (hgrad_deriv :
      ∀ x : M,
        HasDerivAt (fun s : Real => gradPotentialNormSqPath s x)
          (gradPotentialNormSqVariation x) s0)
    (x : M) :
    HasDerivAt
      (fun s : Real =>
        fFunctionalBracket (scalarCurvaturePath s)
          (gradPotentialNormSqPath s) x)
      (fFunctionalBracketVariation scalarCurvatureVariation
        gradPotentialNormSqVariation x)
      s0 := by
  have h := (hscalar_deriv x).add (hgrad_deriv x)
  change HasDerivAt
    (fun s : Real => scalarCurvaturePath s x + gradPotentialNormSqPath s x)
    (scalarCurvatureVariation x + gradPotentialNormSqVariation x) s0
  exact h

omit [TopologicalSpace M] in
theorem closedBracket_deriv
    {scalarCurvaturePath lapPotentialPath : Real -> M -> Real}
    {s0 : Real}
    {scalarCurvatureVariation lapPotentialVariation : M -> Real}
    (hscalar_deriv :
      ∀ x : M,
        HasDerivAt (fun s : Real => scalarCurvaturePath s x)
          (scalarCurvatureVariation x) s0)
    (hlap_deriv :
      ∀ x : M,
        HasDerivAt (fun s : Real => lapPotentialPath s x)
          (lapPotentialVariation x) s0)
    (x : M) :
    HasDerivAt
      (fun s : Real =>
        fFunctionalClosedBracket (scalarCurvaturePath s)
          (lapPotentialPath s) x)
      (fFunctionalClosedBracketVariation scalarCurvatureVariation
        lapPotentialVariation x)
      s0 := by
  have h := (hscalar_deriv x).add (hlap_deriv x)
  change HasDerivAt
    (fun s : Real => scalarCurvaturePath s x + lapPotentialPath s x)
    (scalarCurvatureVariation x + lapPotentialVariation x) s0
  exact h

theorem fFunctionalBaseIntegral_hasDerivAt_at
    [T2Space M] [CompactSpace M]
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real)
    {scalarCurvaturePath gradPotentialNormSqPath potentialPath :
      Real -> M -> Real}
    {s0 : Real}
    {scalarCurvatureVariation gradPotentialNormSqVariation potentialVariation
      metricVariationTrace : M -> Real}
    (hscalar_deriv :
      ∀ x : M,
        HasDerivAt (fun s : Real => scalarCurvaturePath s x)
          (scalarCurvatureVariation x) s0)
    (hgrad_deriv :
      ∀ x : M,
        HasDerivAt (fun s : Real => gradPotentialNormSqPath s x)
          (gradPotentialNormSqVariation x) s0)
    (hpotential_deriv :
      ∀ x : M,
        HasDerivAt (fun s : Real => potentialPath s x)
          (potentialVariation x) s0)
    (htrace :
      ∀ x : M,
        traceTimeDerivMetricAt (I := I) G s0 x = metricVariationTrace x)
    (hmetric_regularity :
      MetricFamilyRegularAt (I := I)
        (metricFamilyForMeasure (I := I) (M := M) G) s0)
    (hintegrand_regularity :
      FunctionRegularAt
        (fun s : Real => fun x : M =>
          expNegPotentialDensity (potentialPath s) x *
            fFunctionalBracket (scalarCurvaturePath s)
              (gradPotentialNormSqPath s) x)
        s0) :
    HasDerivAt
      (fun s : Real =>
        ∫ x,
          expNegPotentialDensity (potentialPath s) x *
            fFunctionalBracket (scalarCurvaturePath s)
              (gradPotentialNormSqPath s) x
          ∂(volumeMeasureFamily (I := I) (M := M) G s))
      (∫ x,
        expWeightedIntegralVariationIntegrand
          (potentialPath s0) potentialVariation metricVariationTrace
          (fFunctionalBracket (scalarCurvaturePath s0)
            (gradPotentialNormSqPath s0))
          (fFunctionalBracketVariation scalarCurvatureVariation
            gradPotentialNormSqVariation) x
        ∂(volumeMeasureFamily (I := I) (M := M) G s0))
      s0 :=
  expWeightedMeasureIntegral_hasDerivAt_at
    (I := I) (M := M) G
    (potentialPath := potentialPath)
    (phiPath := fun s : Real => fun x : M =>
      fFunctionalBracket (scalarCurvaturePath s)
        (gradPotentialNormSqPath s) x)
    (s0 := s0)
    (potentialVariation := potentialVariation)
    (metricVariationTrace := metricVariationTrace)
    (phiVariation :=
      fFunctionalBracketVariation scalarCurvatureVariation
        gradPotentialNormSqVariation)
    hpotential_deriv
    (fFunctionalBracket_hasDerivAt
      (M := M) (scalarCurvaturePath := scalarCurvaturePath)
      (gradPotentialNormSqPath := gradPotentialNormSqPath)
      (s0 := s0)
      (scalarCurvatureVariation := scalarCurvatureVariation)
      (gradPotentialNormSqVariation := gradPotentialNormSqVariation)
      hscalar_deriv hgrad_deriv)
    htrace hmetric_regularity hintegrand_regularity

theorem closedBase_deriv
    [T2Space M] [CompactSpace M]
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real)
    {scalarCurvaturePath lapPotentialPath potentialPath :
      Real -> M -> Real}
    {s0 : Real}
    {scalarCurvatureVariation lapPotentialVariation potentialVariation
      metricVariationTrace : M -> Real}
    (hscalar_deriv :
      ∀ x : M,
        HasDerivAt (fun s : Real => scalarCurvaturePath s x)
          (scalarCurvatureVariation x) s0)
    (hlap_deriv :
      ∀ x : M,
        HasDerivAt (fun s : Real => lapPotentialPath s x)
          (lapPotentialVariation x) s0)
    (hpotential_deriv :
      ∀ x : M,
        HasDerivAt (fun s : Real => potentialPath s x)
          (potentialVariation x) s0)
    (htrace :
      ∀ x : M,
        traceTimeDerivMetricAt (I := I) G s0 x = metricVariationTrace x)
    (hmetric_regularity :
      MetricFamilyRegularAt (I := I)
        (metricFamilyForMeasure (I := I) (M := M) G) s0)
    (hintegrand_regularity :
      FunctionRegularAt
        (fun s : Real => fun x : M =>
          expNegPotentialDensity (potentialPath s) x *
            fFunctionalClosedBracket (scalarCurvaturePath s)
              (lapPotentialPath s) x)
        s0) :
    HasDerivAt
      (fun s : Real =>
        ∫ x,
          expNegPotentialDensity (potentialPath s) x *
            fFunctionalClosedBracket (scalarCurvaturePath s)
              (lapPotentialPath s) x
          ∂(volumeMeasureFamily (I := I) (M := M) G s))
      (∫ x,
        expWeightedIntegralVariationIntegrand
          (potentialPath s0) potentialVariation metricVariationTrace
          (fFunctionalClosedBracket (scalarCurvaturePath s0)
            (lapPotentialPath s0))
          (fFunctionalClosedBracketVariation scalarCurvatureVariation
            lapPotentialVariation) x
        ∂(volumeMeasureFamily (I := I) (M := M) G s0))
      s0 :=
  expWeightedMeasureIntegral_hasDerivAt_at
    (I := I) (M := M) G
    (potentialPath := potentialPath)
    (phiPath := fun s : Real => fun x : M =>
      fFunctionalClosedBracket (scalarCurvaturePath s)
        (lapPotentialPath s) x)
    (s0 := s0)
    (potentialVariation := potentialVariation)
    (metricVariationTrace := metricVariationTrace)
    (phiVariation :=
      fFunctionalClosedBracketVariation scalarCurvatureVariation
        lapPotentialVariation)
    hpotential_deriv
    (closedBracket_deriv
      (M := M) (scalarCurvaturePath := scalarCurvaturePath)
      (lapPotentialPath := lapPotentialPath) (s0 := s0)
      (scalarCurvatureVariation := scalarCurvatureVariation)
      (lapPotentialVariation := lapPotentialVariation)
      hscalar_deriv hlap_deriv)
    htrace hmetric_regularity hintegrand_regularity

omit [TopologicalSpace M] in
theorem FFunctionalHasFirstVariationAt_of_baseIntegral_hasDerivAt
    [MeasurableSpace M]
    {muPath : Real -> Measure M}
    {scalarCurvaturePath gradPotentialNormSqPath potentialPath :
      Real -> M -> Real}
    {s0 firstVariation : Real}
    (hbase_eq :
      (fun s : Real =>
        fFunctional (muPath s) (scalarCurvaturePath s)
          (gradPotentialNormSqPath s) (potentialPath s))
        =ᶠ[nhds s0]
      fun s : Real =>
        ∫ x,
          expNegPotentialDensity (potentialPath s) x *
            fFunctionalBracket (scalarCurvaturePath s)
              (gradPotentialNormSqPath s) x
          ∂(muPath s))
    (hbase :
      HasDerivAt
        (fun s : Real =>
          ∫ x,
            expNegPotentialDensity (potentialPath s) x *
              fFunctionalBracket (scalarCurvaturePath s)
                (gradPotentialNormSqPath s) x
            ∂(muPath s))
        firstVariation s0) :
    FFunctionalHasFirstVariationAt muPath scalarCurvaturePath
      gradPotentialNormSqPath potentialPath s0 firstVariation := by
  unfold FFunctionalHasFirstVariationAt fFunctionalAlong
  exact hbase.congr_of_eventuallyEq hbase_eq

theorem FFunctionalHasFirstVariationAt_of_volumeVariation
    [T2Space M] [CompactSpace M]
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real)
    {scalarCurvaturePath gradPotentialNormSqPath potentialPath :
      Real -> M -> Real}
    {s0 : Real}
    {scalarCurvatureVariation gradPotentialNormSqVariation potentialVariation
      metricVariationTrace : M -> Real}
    (hbase_eq :
      (fun s : Real =>
        fFunctional (volumeMeasureFamily (I := I) (M := M) G s)
          (scalarCurvaturePath s) (gradPotentialNormSqPath s)
          (potentialPath s))
        =ᶠ[nhds s0]
      fun s : Real =>
        ∫ x,
          expNegPotentialDensity (potentialPath s) x *
            fFunctionalBracket (scalarCurvaturePath s)
              (gradPotentialNormSqPath s) x
          ∂(volumeMeasureFamily (I := I) (M := M) G s))
    (hscalar_deriv :
      ∀ x : M,
        HasDerivAt (fun s : Real => scalarCurvaturePath s x)
          (scalarCurvatureVariation x) s0)
    (hgrad_deriv :
      ∀ x : M,
        HasDerivAt (fun s : Real => gradPotentialNormSqPath s x)
          (gradPotentialNormSqVariation x) s0)
    (hpotential_deriv :
      ∀ x : M,
        HasDerivAt (fun s : Real => potentialPath s x)
          (potentialVariation x) s0)
    (htrace :
      ∀ x : M,
        traceTimeDerivMetricAt (I := I) G s0 x = metricVariationTrace x)
    (hmetric_regularity :
      MetricFamilyRegularAt (I := I)
        (metricFamilyForMeasure (I := I) (M := M) G) s0)
    (hintegrand_regularity :
      FunctionRegularAt
        (fun s : Real => fun x : M =>
          expNegPotentialDensity (potentialPath s) x *
            fFunctionalBracket (scalarCurvaturePath s)
              (gradPotentialNormSqPath s) x)
        s0) :
    FFunctionalHasFirstVariationAt
      (volumeMeasureFamily (I := I) (M := M) G)
      scalarCurvaturePath gradPotentialNormSqPath potentialPath s0
      (∫ x,
        expWeightedIntegralVariationIntegrand
          (potentialPath s0) potentialVariation metricVariationTrace
          (fFunctionalBracket (scalarCurvaturePath s0)
            (gradPotentialNormSqPath s0))
          (fFunctionalBracketVariation scalarCurvatureVariation
            gradPotentialNormSqVariation) x
        ∂(volumeMeasureFamily (I := I) (M := M) G s0)) := by
  exact FFunctionalHasFirstVariationAt_of_baseIntegral_hasDerivAt
    (M := M)
    (muPath := volumeMeasureFamily (I := I) (M := M) G)
    hbase_eq
    (fFunctionalBaseIntegral_hasDerivAt_at
      (I := I) (M := M) G
      hscalar_deriv hgrad_deriv hpotential_deriv htrace hmetric_regularity
      hintegrand_regularity)

end Geometry

end

end DifferentialGeometry.PDE.RicciFlow.Entropy
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/F/Variation/WeightedCalculus.lean ======
