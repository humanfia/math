-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Spectral/Intrinsic/DeTurckCoefficients/Metric/IntrinsicThirdJet.lean, DifferentialGeometry/Analysis/Spectral/Tensor/Estimates/ComponentL2/UniformFromRaw.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Action/PathLowerBounds.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Forcing/FirstOrderBounds.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Remainder/ForcingFirstOrderBounds.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Metric.Coordinates.JetDifference
import Submission.DG.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Christoffel.Perturbation
import Submission.DG.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Chart.RawComponentIdentification
import Submission.DG.Analysis.Spectral.Intrinsic.MetricRealization.MetricJets.CovariantJetBounds
import Submission.DG.Analysis.Parabolic.RicciLinearization.ResidualCoefficient.Decomposition
import Submission.DG.Analysis.Spectral.Tensor.Estimates.ComponentL2.TensorSection
import Submission.DG.Analysis.Spectral.Tensor.UniformChartBounds.FiberNorm.RawComponentBound
import Submission.DG.Analysis.Integration.L2.Tensor.FiberNormBounds
import Submission.DG.Analysis.Parabolic.RicciLinearization.ConnectionDifference.Bounds.Coefficients
import Submission.DG.Analysis.Spectral.Tensor.Estimates.Principal.H2H3
import Submission.DG.Analysis.Spectral.Tensor.Estimates.OperatorField.H1H2Application
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Coefficients.Basic
import Submission.DG.Analysis.Spectral.Intrinsic.DeTurckCoefficients.RHS.ChartComponentIdentity
import Submission.DG.Analysis.Spectral.Tensor.SobolevScale.Jet.Bounds.IteratedCovariantDerivative
import Submission.DG.Analysis.Spectral.Intrinsic.DeTurck.PrincipalPath.Decomposition
import Submission.DG.Analysis.Spectral.Intrinsic.DeTurck.Remainder.PrincipalTerm.TameBounds

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Spectral/Intrinsic/DeTurckCoefficients/Metric/IntrinsicThirdJet.lean ======
section

open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator


noncomputable section


open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Sobolev
    DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.TensorMetric (riemannianFiberNormSq)

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem metricComp_sub
    (gBase g₁ g₂ : SmoothRiemannianMetric I M) (α : M) {x : M}
    (hx : x ∈ (chartAt H α).source)
    (a b : Fin (Module.finrank ℝ E)) :
    tensorChartComponentRaw (I := I) (M := M) gBase 0 2
        (metricCcTensor (I := I) (M := M) gBase g₁ -
          metricCcTensor (I := I) (M := M) gBase g₂)
        α (![] : Fin 0 → Fin (Module.finrank ℝ E)) ![a, b] x =
      DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g₁ α x a b -
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g₂ α x a b := by
  have hIdx : (![] : Fin 0 → Fin (Module.finrank ℝ E)) =
      fun _ : Fin 0 => (0 : Fin (Module.finrank ℝ E)) :=
    Subsingleton.elim _ _
  have hcomp := ccTensorBilin_chartBasisVecFiber_eq_tensorChartComponentRaw
    (I := I) gBase
    (metricCcTensor (I := I) (M := M) gBase g₁ -
      metricCcTensor (I := I) (M := M) gBase g₂) α hx a b
  rw [← hIdx] at hcomp
  rw [← hcomp]
  rw [ccTensorBilin_sub,
    metricCcTensor_apply, metricCcTensor_apply,
    g_inner_eq_chartGramMatrix_basis, g_inner_eq_chartGramMatrix_basis]

omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem gramDiff_eqOn
    (gBase g₁ g₂ : SmoothRiemannianMetric I M) (α : M)
    (a b : Fin (Module.finrank ℝ E)) :
    Set.EqOn
      (fun y : E => chartGramOnE (I := I) g₁ α a b y -
        chartGramOnE (I := I) g₂ α a b y)
      (tensorChartComponentOnModel (I := I) (M := M) gBase
        (metricCcTensor (I := I) (M := M) gBase g₁ -
          metricCcTensor (I := I) (M := M) gBase g₂) α ![a, b])
      (interior (extChartAt I α).target) := by
  intro y hy
  have hx : (extChartAt I α).symm y ∈ (chartAt H α).source := by
    have hsrc := (extChartAt I α).map_target (interior_subset hy)
    rwa [extChartAt_source] at hsrc
  rw [tensorChartComponentOnModel,
    metricComp_sub (I := I) (M := M) gBase g₁ g₂ α hx a b]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
private lemma basisJet_apply_le {m : ℕ}
    (F : ContinuousMultilinearMap ℝ (fun _ : Fin m => E) ℝ)
    (v : Fin m → Fin (Module.finrank ℝ E)) :
    |F (fun i => (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (v i))| ≤
      ‖F‖ * (∑ a : Fin (Module.finrank ℝ E), ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) a‖) ^ m := by
  classical
  set B : ℝ := ∑ a : Fin (Module.finrank ℝ E), ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) a‖ with hB_def
  have hB : 0 ≤ B := by
    rw [hB_def]
    exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hsingle : ∀ i : Fin m, ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (v i)‖ ≤ B := by
    intro i
    rw [hB_def]
    exact Finset.single_le_sum (fun a _ => norm_nonneg ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) a))
      (Finset.mem_univ (v i))
  have hprod : (∏ i : Fin m, ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (v i)‖) ≤ B ^ m := by
    calc
      (∏ i : Fin m, ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (v i)‖) ≤ ∏ _i : Fin m, B :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hsingle i)
      _ = B ^ m := by simp
  have hop := F.le_opNorm (fun i => (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (v i))
  rw [Real.norm_eq_abs] at hop
  exact hop.trans (mul_le_mul_of_nonneg_left hprod (norm_nonneg F))

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma gramIter_le
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) {y : E}
    (hy : y ∈ interior (extChartAt I α).target)
    (a b : Fin (Module.finrank ℝ E)) {N m : ℕ} (hm : m ≤ N) :
    ‖iteratedFDeriv ℝ m
        (fun z => chartGramOnE (I := I) g₁ α a b z -
          chartGramOnE (I := I) g₂ α a b z) y‖ ≤
      chartGramJetDiffSeminormSum (I := I) (M := M) N g₁ g₂ α
        (interior (extChartAt I α).target) y := by
  rw [← iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) m isOpen_interior hy]
  exact (norm_iteratedFDerivWithin_le_seminorm hm _ _ _).trans
    (iteratedFDerivSeminorm_gramDiff_le_sum
      (I := I) (M := M) N g₁ g₂ α
      (interior (extChartAt I α).target) y a b)

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma gram0_le
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) (N : ℕ) {y : E}
    (hy : y ∈ interior (extChartAt I α).target)
    (a b : Fin (Module.finrank ℝ E)) :
    |DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g₁ α ((extChartAt I α).symm y) a b -
      DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g₂ α ((extChartAt I α).symm y) a b| ≤
      chartGramJetDiffSeminormSum (I := I) (M := M) N g₁ g₂ α
        (interior (extChartAt I α).target) y := by
  have h := gramIter_le (I := I) (M := M) g₁ g₂ α hy a b
    (N := N) (m := 0) (Nat.zero_le N)
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  exact h

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma gram1_le
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) (N : ℕ)
    (hN : 1 ≤ N) {y : E}
    (hy : y ∈ interior (extChartAt I α).target)
    (d a b : Fin (Module.finrank ℝ E)) :
    |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartGramOnE (I := I) g₁ α a b) y -
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartGramOnE (I := I) g₂ α a b) y| ≤
      (∑ q : Fin (Module.finrank ℝ E), ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) q‖) *
        chartGramJetDiffSeminormSum (I := I) (M := M) N g₁ g₂ α
          (interior (extChartAt I α).target) y := by
  let f₁ : E → ℝ := chartGramOnE (I := I) g₁ α a b
  let f₂ : E → ℝ := chartGramOnE (I := I) g₂ α a b
  have h₁ : ContDiffAt ℝ ∞ f₁ y :=
    (chartGramOnE_contDiffOn_int (I := I) g₁ α a b).contDiffAt
      (isOpen_interior.mem_nhds hy)
  have h₂ : ContDiffAt ℝ ∞ f₂ y :=
    (chartGramOnE_contDiffOn_int (I := I) g₂ α a b).contDiffAt
      (isOpen_interior.mem_nhds hy)
  have hsub : iteratedFDeriv ℝ 1 f₁ y - iteratedFDeriv ℝ 1 f₂ y =
      iteratedFDeriv ℝ 1 (fun z => f₁ z - f₂ z) y := by
    change iteratedFDeriv ℝ 1 f₁ y - iteratedFDeriv ℝ 1 f₂ y =
      iteratedFDeriv ℝ 1 (f₁ - f₂) y
    exact (iteratedFDeriv_sub_apply
      (h₁.of_le (WithTop.coe_le_coe.2
        (show ((1 : ℕ) : ℕ∞) ≤ ⊤ from le_top)))
      (h₂.of_le (WithTop.coe_le_coe.2
        (show ((1 : ℕ) : ℕ∞) ≤ ⊤ from le_top)))).symm
  have heq : DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d f₁ y - DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d f₂ y =
      iteratedFDeriv ℝ 1 (fun z => f₁ z - f₂ z) y
        ![(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) d] := by
    rw [partialDeriv_eq_iteratedFDeriv_one, partialDeriv_eq_iteratedFDeriv_one]
    exact congrArg (fun F => F ![(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) d]) hsub
  rw [show chartGramOnE (I := I) g₁ α a b = f₁ from rfl,
    show chartGramOnE (I := I) g₂ α a b = f₂ from rfl, heq]
  have happ := basisJet_apply_le
    (E := E) (iteratedFDeriv ℝ 1 (fun z => f₁ z - f₂ z) y) ![d]
  have hnorm := gramIter_le (I := I) (M := M) g₁ g₂ α hy a b
    (N := N) (m := 1) hN
  calc
    |iteratedFDeriv ℝ 1 (fun z => f₁ z - f₂ z) y ![(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) d]|
        ≤ ‖iteratedFDeriv ℝ 1 (fun z => f₁ z - f₂ z) y‖ *
            (∑ q : Fin (Module.finrank ℝ E), ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) q‖) ^ 1 := by
          simpa using happ
    _ ≤ chartGramJetDiffSeminormSum (I := I) (M := M) N g₁ g₂ α
          (interior (extChartAt I α).target) y *
            (∑ q : Fin (Module.finrank ℝ E), ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) q‖) ^ 1 :=
      mul_le_mul_of_nonneg_right hnorm (pow_nonneg (Finset.sum_nonneg
        fun _ _ => norm_nonneg _) _)
    _ = (∑ q : Fin (Module.finrank ℝ E), ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) q‖) *
          chartGramJetDiffSeminormSum (I := I) (M := M) N g₁ g₂ α
            (interior (extChartAt I α).target) y := by ring

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma gram2_le
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) (N : ℕ)
    (hN : 2 ≤ N) {y : E}
    (hy : y ∈ interior (extChartAt I α).target)
    (d c a b : Fin (Module.finrank ℝ E)) :
    |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) c (chartGramOnE (I := I) g₁ α a b)) y -
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) c (chartGramOnE (I := I) g₂ α a b)) y| ≤
      (∑ q : Fin (Module.finrank ℝ E), ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) q‖) ^ 2 *
        chartGramJetDiffSeminormSum (I := I) (M := M) N g₁ g₂ α
          (interior (extChartAt I α).target) y := by
  let f₁ : E → ℝ := chartGramOnE (I := I) g₁ α a b
  let f₂ : E → ℝ := chartGramOnE (I := I) g₂ α a b
  have h₁ : ContDiffAt ℝ ∞ f₁ y :=
    (chartGramOnE_contDiffOn_int (I := I) g₁ α a b).contDiffAt
      (isOpen_interior.mem_nhds hy)
  have h₂ : ContDiffAt ℝ ∞ f₂ y :=
    (chartGramOnE_contDiffOn_int (I := I) g₂ α a b).contDiffAt
      (isOpen_interior.mem_nhds hy)
  have hsub : iteratedFDeriv ℝ 2 f₁ y - iteratedFDeriv ℝ 2 f₂ y =
      iteratedFDeriv ℝ 2 (fun z => f₁ z - f₂ z) y := by
    change iteratedFDeriv ℝ 2 f₁ y - iteratedFDeriv ℝ 2 f₂ y =
      iteratedFDeriv ℝ 2 (f₁ - f₂) y
    exact (iteratedFDeriv_sub_apply
      (h₁.of_le (WithTop.coe_le_coe.2
        (show ((2 : ℕ) : ℕ∞) ≤ ⊤ from le_top)))
      (h₂.of_le (WithTop.coe_le_coe.2
        (show ((2 : ℕ) : ℕ∞) ≤ ⊤ from le_top)))).symm
  have heq : DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) c f₁) y -
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) c f₂) y =
        iteratedFDeriv ℝ 2 (fun z => f₁ z - f₂ z) y
          ![(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) d, (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) c] := by
    rw [partialDeriv_partialDeriv_eq_iteratedFDeriv_two f₁ h₁ d c,
      partialDeriv_partialDeriv_eq_iteratedFDeriv_two f₂ h₂ d c]
    exact congrArg
      (fun F => F ![(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) d, (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) c]) hsub
  rw [show chartGramOnE (I := I) g₁ α a b = f₁ from rfl,
    show chartGramOnE (I := I) g₂ α a b = f₂ from rfl, heq]
  have happ := basisJet_apply_le
    (E := E) (iteratedFDeriv ℝ 2 (fun z => f₁ z - f₂ z) y) ![d, c]
  have hv : (fun i => (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (![d, c] i)) =
      ![(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) d, (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) c] := by
    funext i
    fin_cases i <;> rfl
  have hnorm := gramIter_le (I := I) (M := M) g₁ g₂ α hy a b
    (N := N) (m := 2) hN
  calc
    |iteratedFDeriv ℝ 2 (fun z => f₁ z - f₂ z) y
        ![(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) d, (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) c]|
        ≤ ‖iteratedFDeriv ℝ 2 (fun z => f₁ z - f₂ z) y‖ *
            (∑ q : Fin (Module.finrank ℝ E), ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) q‖) ^ 2 := by
          rw [← hv]
          exact happ
    _ ≤ chartGramJetDiffSeminormSum (I := I) (M := M) N g₁ g₂ α
          (interior (extChartAt I α).target) y *
            (∑ q : Fin (Module.finrank ℝ E), ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) q‖) ^ 2 :=
      mul_le_mul_of_nonneg_right hnorm (pow_nonneg (Finset.sum_nonneg
        fun _ _ => norm_nonneg _) _)
    _ = (∑ q : Fin (Module.finrank ℝ E), ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) q‖) ^ 2 *
          chartGramJetDiffSeminormSum (I := I) (M := M) N g₁ g₂ α
            (interior (extChartAt I α).target) y := by ring

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma gram3_le
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) (N : ℕ)
    (hN : 3 ≤ N) {y : E}
    (hy : y ∈ interior (extChartAt I α).target)
    (d c m a b : Fin (Module.finrank ℝ E)) :
    |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) c
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartGramOnE (I := I) g₁ α a b))) y -
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) c
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartGramOnE (I := I) g₂ α a b))) y| ≤
      (∑ q : Fin (Module.finrank ℝ E), ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) q‖) ^ 3 *
        chartGramJetDiffSeminormSum (I := I) (M := M) N g₁ g₂ α
          (interior (extChartAt I α).target) y := by
  let f₁ : E → ℝ := chartGramOnE (I := I) g₁ α a b
  let f₂ : E → ℝ := chartGramOnE (I := I) g₂ α a b
  have h₁ : ContDiffAt ℝ ∞ f₁ y :=
    (chartGramOnE_contDiffOn_int (I := I) g₁ α a b).contDiffAt
      (isOpen_interior.mem_nhds hy)
  have h₂ : ContDiffAt ℝ ∞ f₂ y :=
    (chartGramOnE_contDiffOn_int (I := I) g₂ α a b).contDiffAt
      (isOpen_interior.mem_nhds hy)
  have hsub : iteratedFDeriv ℝ 3 f₁ y - iteratedFDeriv ℝ 3 f₂ y =
      iteratedFDeriv ℝ 3 (fun z => f₁ z - f₂ z) y := by
    change iteratedFDeriv ℝ 3 f₁ y - iteratedFDeriv ℝ 3 f₂ y =
      iteratedFDeriv ℝ 3 (f₁ - f₂) y
    exact (iteratedFDeriv_sub_apply
      (h₁.of_le (WithTop.coe_le_coe.2
        (show ((3 : ℕ) : ℕ∞) ≤ ⊤ from le_top)))
      (h₂.of_le (WithTop.coe_le_coe.2
        (show ((3 : ℕ) : ℕ∞) ≤ ⊤ from le_top)))).symm
  have heq :
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) c
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m f₁)) y -
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) c
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m f₂)) y =
        iteratedFDeriv ℝ 3 (fun z => f₁ z - f₂ z) y
          ![(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) d, (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) c,
            (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) m] := by
    rw [partialDeriv_partialDeriv_partialDeriv_eq_iteratedFDeriv_three f₁ h₁ d c m,
      partialDeriv_partialDeriv_partialDeriv_eq_iteratedFDeriv_three f₂ h₂ d c m]
    exact congrArg
      (fun F => F ![(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) d, (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) c,
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) m]) hsub
  rw [show chartGramOnE (I := I) g₁ α a b = f₁ from rfl,
    show chartGramOnE (I := I) g₂ α a b = f₂ from rfl, heq]
  have happ := basisJet_apply_le
    (E := E) (iteratedFDeriv ℝ 3 (fun z => f₁ z - f₂ z) y) ![d, c, m]
  have hv : (fun i => (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (![d, c, m] i)) =
      ![(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) d, (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) c,
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) m] := by
    funext i
    fin_cases i <;> rfl
  have hnorm := gramIter_le (I := I) (M := M) g₁ g₂ α hy a b
    (N := N) (m := 3) hN
  calc
    |iteratedFDeriv ℝ 3 (fun z => f₁ z - f₂ z) y
        ![(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) d, (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) c,
          (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) m]|
        ≤ ‖iteratedFDeriv ℝ 3 (fun z => f₁ z - f₂ z) y‖ *
            (∑ q : Fin (Module.finrank ℝ E), ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) q‖) ^ 3 := by
          rw [← hv]
          exact happ
    _ ≤ chartGramJetDiffSeminormSum (I := I) (M := M) N g₁ g₂ α
          (interior (extChartAt I α).target) y *
            (∑ q : Fin (Module.finrank ℝ E), ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) q‖) ^ 3 :=
      mul_le_mul_of_nonneg_right hnorm (pow_nonneg (Finset.sum_nonneg
        fun _ _ => norm_nonneg _) _)
    _ = (∑ q : Fin (Module.finrank ℝ E), ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) q‖) ^ 3 *
          chartGramJetDiffSeminormSum (I := I) (M := M) N g₁ g₂ α
            (interior (extChartAt I α).target) y := by ring

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem metricJet2_le_gram (α : M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (g₁ g₂ : SmoothRiemannianMetric I M) {y : E},
        y ∈ interior (extChartAt I α).target →
        DifferentialGeometry.Tensor.Coordinates.chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y ≤
          C * chartGramJetDiffSeminormSum (I := I) (M := M) 2 g₁ g₂ α
            (interior (extChartAt I α).target) y := by
  classical
  let B : ℝ := ∑ q : Fin (Module.finrank ℝ E), ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) q‖
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let C : ℝ :=
    (∑ _p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E), (1 : ℝ)) +
    (∑ _p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) ×
      Fin (Module.finrank ℝ E), B) +
    (∑ _p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) ×
      Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E), B ^ 2)
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro g₁ g₂ y hy
  set J : ℝ := chartGramJetDiffSeminormSum (I := I) (M := M) 2 g₁ g₂ α
    (interior (extChartAt I α).target) y with hJ_def
  have hJ : 0 ≤ J := by
    rw [hJ_def]
    exact chartGramJetDiffSeminormSum_nonneg (I := I) (M := M) 2 g₁ g₂ α _ y
  have h0 : DifferentialGeometry.Tensor.Coordinates.chartGramDiffSum (I := I) (M := M) g₁ g₂ α
      ((extChartAt I α).symm y) ≤
      (∑ _p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E), (1 : ℝ)) * J := by
    unfold DifferentialGeometry.Tensor.Coordinates.chartGramDiffSum Matrix.entrywiseL1
    calc
      (∑ p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E),
          |(DifferentialGeometry.Tensor.Coordinates.chartGramMatrix g₁ α ((extChartAt I α).symm y) -
            DifferentialGeometry.Tensor.Coordinates.chartGramMatrix g₂ α ((extChartAt I α).symm y)) p.1 p.2|)
          ≤ ∑ _p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E), J :=
        Finset.sum_le_sum fun p _ => by
          simpa [Matrix.sub_apply, hJ_def] using
            gram0_le (I := I) (M := M) g₁ g₂ α 2 hy p.1 p.2
      _ = (∑ _p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E),
          (1 : ℝ)) * J := by simp
  have h1 : DifferentialGeometry.Tensor.Coordinates.chartGramPartialDiffSum (I := I) (M := M) g₁ g₂ α y ≤
      (∑ _p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) ×
        Fin (Module.finrank ℝ E), B) * J := by
    unfold DifferentialGeometry.Tensor.Coordinates.chartGramPartialDiffSum DifferentialGeometry.Tensor.Coordinates.chartGramPartialAbsDiffEntry
    calc
      (∑ p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) ×
          Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p.2.1 (chartGramOnE (I := I) g₁ α p.1 p.2.2) y -
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p.2.1 (chartGramOnE (I := I) g₂ α p.1 p.2.2) y|)
          ≤ ∑ _p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) ×
              Fin (Module.finrank ℝ E), B * J :=
        Finset.sum_le_sum fun p _ => by
          simpa [B, hJ_def] using
            gram1_le (I := I) (M := M) g₁ g₂ α 2 (by omega)
              hy p.2.1 p.1 p.2.2
      _ = (∑ _p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) ×
          Fin (Module.finrank ℝ E), B) * J := by
        simp only [B, Finset.sum_mul]
  have h2 : DifferentialGeometry.Tensor.Coordinates.chartGramPartial2DiffSum (I := I) (M := M) g₁ g₂ α y ≤
      (∑ _p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) ×
        Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E), B ^ 2) * J := by
    unfold DifferentialGeometry.Tensor.Coordinates.chartGramPartial2DiffSum DifferentialGeometry.Tensor.Coordinates.chartGramPartial2AbsDiffEntry
    calc
      (∑ p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) ×
          Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p.1
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p.2.1
                (chartGramOnE (I := I) g₁ α p.2.2.1 p.2.2.2)) y -
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p.1
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p.2.1
                (chartGramOnE (I := I) g₂ α p.2.2.1 p.2.2.2)) y|)
          ≤ ∑ _p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) ×
              Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E), B ^ 2 * J :=
        Finset.sum_le_sum fun p _ => by
          simpa [B, hJ_def] using gram2_le (I := I) (M := M) g₁ g₂ α 2
            (by omega) hy p.1 p.2.1 p.2.2.1 p.2.2.2
      _ = (∑ _p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) ×
          Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E), B ^ 2) * J := by
        rw [Finset.sum_mul]
  unfold DifferentialGeometry.Tensor.Coordinates.chartMetricJet2DiffSum DifferentialGeometry.Tensor.Coordinates.chartMetricJet1DiffSum
  calc
    DifferentialGeometry.Tensor.Coordinates.chartGramDiffSum (I := I) (M := M) g₁ g₂ α ((extChartAt I α).symm y) +
          DifferentialGeometry.Tensor.Coordinates.chartGramPartialDiffSum (I := I) (M := M) g₁ g₂ α y +
        DifferentialGeometry.Tensor.Coordinates.chartGramPartial2DiffSum (I := I) (M := M) g₁ g₂ α y
        ≤ ((∑ _p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E), (1 : ℝ)) * J +
            (∑ _p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) ×
              Fin (Module.finrank ℝ E), B) * J) +
          (∑ _p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) ×
            Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E), B ^ 2) * J :=
      add_le_add (add_le_add h0 h1) h2
    _ = C * J := by
      dsimp [C]
      ring
    _ = C * chartGramJetDiffSeminormSum (I := I) (M := M) 2 g₁ g₂ α
          (interior (extChartAt I α).target) y := by rw [hJ_def]

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem metricJet3_le_gram (α : M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (g₁ g₂ : SmoothRiemannianMetric I M) {y : E},
        y ∈ interior (extChartAt I α).target →
        DifferentialGeometry.Tensor.Coordinates.chartMetricJet3DiffSum (I := I) (M := M) g₁ g₂ α y ≤
          C * chartGramJetDiffSeminormSum (I := I) (M := M) 3 g₁ g₂ α
            (interior (extChartAt I α).target) y := by
  classical
  let B : ℝ := ∑ q : Fin (Module.finrank ℝ E), ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) q‖
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let C : ℝ :=
    (∑ _p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E), (1 : ℝ)) +
    (∑ _p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) ×
      Fin (Module.finrank ℝ E), B) +
    (∑ _p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) ×
      Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E), B ^ 2) +
    (∑ _p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) ×
      Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) ×
      Fin (Module.finrank ℝ E), B ^ 3)
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro g₁ g₂ y hy
  set J : ℝ := chartGramJetDiffSeminormSum (I := I) (M := M) 3 g₁ g₂ α
    (interior (extChartAt I α).target) y with hJ_def
  have hJ : 0 ≤ J := by
    rw [hJ_def]
    exact chartGramJetDiffSeminormSum_nonneg (I := I) (M := M) 3 g₁ g₂ α _ y
  have h0 : DifferentialGeometry.Tensor.Coordinates.chartGramDiffSum (I := I) (M := M) g₁ g₂ α
      ((extChartAt I α).symm y) ≤
      (∑ _p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E), (1 : ℝ)) * J := by
    unfold DifferentialGeometry.Tensor.Coordinates.chartGramDiffSum Matrix.entrywiseL1
    calc
      (∑ p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E),
          |(DifferentialGeometry.Tensor.Coordinates.chartGramMatrix g₁ α ((extChartAt I α).symm y) -
            DifferentialGeometry.Tensor.Coordinates.chartGramMatrix g₂ α ((extChartAt I α).symm y)) p.1 p.2|)
          ≤ ∑ _p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E), J :=
        Finset.sum_le_sum fun p _ => by
          simpa [Matrix.sub_apply, hJ_def] using
            gram0_le (I := I) (M := M) g₁ g₂ α 3 hy p.1 p.2
      _ = (∑ _p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E),
          (1 : ℝ)) * J := by simp
  have h1 : DifferentialGeometry.Tensor.Coordinates.chartGramPartialDiffSum (I := I) (M := M) g₁ g₂ α y ≤
      (∑ _p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) ×
        Fin (Module.finrank ℝ E), B) * J := by
    unfold DifferentialGeometry.Tensor.Coordinates.chartGramPartialDiffSum DifferentialGeometry.Tensor.Coordinates.chartGramPartialAbsDiffEntry
    calc
      (∑ p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) ×
          Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p.2.1 (chartGramOnE (I := I) g₁ α p.1 p.2.2) y -
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p.2.1 (chartGramOnE (I := I) g₂ α p.1 p.2.2) y|)
          ≤ ∑ _p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) ×
              Fin (Module.finrank ℝ E), B * J :=
        Finset.sum_le_sum fun p _ => by
          simpa [B, hJ_def] using
            gram1_le (I := I) (M := M) g₁ g₂ α 3 (by omega)
              hy p.2.1 p.1 p.2.2
      _ = (∑ _p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) ×
          Fin (Module.finrank ℝ E), B) * J := by
        simp only [B, Finset.sum_mul]
  have h2 : DifferentialGeometry.Tensor.Coordinates.chartGramPartial2DiffSum (I := I) (M := M) g₁ g₂ α y ≤
      (∑ _p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) ×
        Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E), B ^ 2) * J := by
    unfold DifferentialGeometry.Tensor.Coordinates.chartGramPartial2DiffSum DifferentialGeometry.Tensor.Coordinates.chartGramPartial2AbsDiffEntry
    calc
      (∑ p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) ×
          Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p.1
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p.2.1
                (chartGramOnE (I := I) g₁ α p.2.2.1 p.2.2.2)) y -
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p.1
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p.2.1
                (chartGramOnE (I := I) g₂ α p.2.2.1 p.2.2.2)) y|)
          ≤ ∑ _p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) ×
              Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E), B ^ 2 * J :=
        Finset.sum_le_sum fun p _ => by
          simpa [B, hJ_def] using gram2_le (I := I) (M := M) g₁ g₂ α 3
            (by omega) hy p.1 p.2.1 p.2.2.1 p.2.2.2
      _ = (∑ _p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) ×
          Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E), B ^ 2) * J := by
        rw [Finset.sum_mul]
  have h3 : DifferentialGeometry.Tensor.Coordinates.chartGramPartial3DiffSum (I := I) (M := M) g₁ g₂ α y ≤
      (∑ _p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) ×
        Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) ×
        Fin (Module.finrank ℝ E), B ^ 3) * J := by
    unfold DifferentialGeometry.Tensor.Coordinates.chartGramPartial3DiffSum
    calc
      (∑ p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) ×
          Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) ×
          Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p.1
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p.2.1
                (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p.2.2.1
                  (chartGramOnE (I := I) g₁ α p.2.2.2.1 p.2.2.2.2))) y -
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p.1
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p.2.1
                (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p.2.2.1
                  (chartGramOnE (I := I) g₂ α p.2.2.2.1 p.2.2.2.2))) y|)
          ≤ ∑ _p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) ×
              Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) ×
              Fin (Module.finrank ℝ E), B ^ 3 * J :=
        Finset.sum_le_sum fun p _ => by
          simpa [B, hJ_def] using gram3_le (I := I) (M := M) g₁ g₂ α 3
            (by omega) hy p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
      _ = (∑ _p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) ×
          Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) ×
          Fin (Module.finrank ℝ E), B ^ 3) * J := by
        rw [Finset.sum_mul]
  unfold DifferentialGeometry.Tensor.Coordinates.chartMetricJet3DiffSum DifferentialGeometry.Tensor.Coordinates.chartMetricJet2DiffSum DifferentialGeometry.Tensor.Coordinates.chartMetricJet1DiffSum
  calc
    DifferentialGeometry.Tensor.Coordinates.chartGramDiffSum (I := I) (M := M) g₁ g₂ α ((extChartAt I α).symm y) +
          DifferentialGeometry.Tensor.Coordinates.chartGramPartialDiffSum (I := I) (M := M) g₁ g₂ α y +
        DifferentialGeometry.Tensor.Coordinates.chartGramPartial2DiffSum (I := I) (M := M) g₁ g₂ α y +
      DifferentialGeometry.Tensor.Coordinates.chartGramPartial3DiffSum (I := I) (M := M) g₁ g₂ α y
        ≤ ((∑ _p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E), (1 : ℝ)) * J +
            (∑ _p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) ×
              Fin (Module.finrank ℝ E), B) * J) +
          (∑ _p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) ×
            Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E), B ^ 2) * J +
          (∑ _p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) ×
            Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) ×
            Fin (Module.finrank ℝ E), B ^ 3) * J :=
      add_le_add (add_le_add (add_le_add h0 h1) h2) h3
    _ = C * J := by
      dsimp [C]
      ring
    _ = C * chartGramJetDiffSeminormSum (I := I) (M := M) 3 g₁ g₂ α
          (interior (extChartAt I α).target) y := by rw [hJ_def]

omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem chartGramJetDiffSeminormSum_le_chartComponentJetSeminormSum
    (gBase g₁ g₂ : SmoothRiemannianMetric I M) (α : M) (N : ℕ)
    {y : E} (hy : y ∈ interior (extChartAt I α).target) :
    chartGramJetDiffSeminormSum (I := I) (M := M) N g₁ g₂ α
        (interior (extChartAt I α).target) y ≤
      (∑ _a : Fin (Module.finrank ℝ E),
        ∑ _b : Fin (Module.finrank ℝ E), (1 : ℝ)) *
        chartComponentJetSeminormSum (I := I) (M := M) gBase
          (metricCcTensor (I := I) (M := M) gBase g₁ -
            metricCcTensor (I := I) (M := M) gBase g₂) α N y := by
  classical
  let D : SmoothCcTensor gBase 0 2 :=
    metricCcTensor (I := I) (M := M) gBase g₁ -
      metricCcTensor (I := I) (M := M) gBase g₂
  set B : ℝ := chartComponentJetSeminormSum (I := I) (M := M) gBase D α N y
    with hB_def
  have hB : 0 ≤ B := by
    rw [hB_def]
    exact chartComponentJetSeminormSum_nonneg (I := I) (M := M) gBase D α N y
  have hpair : ∀ a b : Fin (Module.finrank ℝ E),
      iteratedFDerivSeminorm N
        (fun z => chartGramOnE (I := I) g₁ α a b z -
          chartGramOnE (I := I) g₂ α a b z)
        (interior (extChartAt I α).target) y ≤ B := by
    intro a b
    have heq := gramDiff_eqOn (I := I) (M := M) gBase g₁ g₂ α a b
    change Set.EqOn _ (tensorChartComponentOnModel (I := I) (M := M) gBase D α ![a, b]) _ at heq
    unfold iteratedFDerivSeminorm
    calc
      (∑ m ∈ Finset.range (N + 1),
          ‖iteratedFDerivWithin ℝ m
            (fun z => chartGramOnE (I := I) g₁ α a b z -
              chartGramOnE (I := I) g₂ α a b z)
            (interior (extChartAt I α).target) y‖)
          = ∑ m ∈ Finset.range (N + 1),
              ‖iteratedFDerivWithin ℝ m
                (tensorChartComponentOnModel (I := I) (M := M) gBase D α ![a, b])
                (interior (extChartAt I α).target) y‖ := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [iteratedFDerivWithin_congr (𝕜 := ℝ) heq hy m]
      _ ≤ B := by
        rw [hB_def]
        unfold chartComponentJetSeminormSum
        exact Finset.single_le_sum
          (fun (Jdx : Fin 2 → Fin (Module.finrank ℝ E)) _ =>
            Finset.sum_nonneg fun m _ =>
              norm_nonneg (iteratedFDerivWithin ℝ m
                (tensorChartComponentOnModel (I := I) (M := M) gBase D α Jdx)
                (interior (extChartAt I α).target) y))
          (Finset.mem_univ ![a, b])
  unfold chartGramJetDiffSeminormSum
  calc
    (∑ a : Fin (Module.finrank ℝ E),
        ∑ b : Fin (Module.finrank ℝ E),
          iteratedFDerivSeminorm N
            (fun z => chartGramOnE (I := I) g₁ α a b z -
              chartGramOnE (I := I) g₂ α a b z)
            (interior (extChartAt I α).target) y)
        ≤ ∑ _a : Fin (Module.finrank ℝ E),
            ∑ _b : Fin (Module.finrank ℝ E), B :=
      Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hpair a b
    _ = (∑ _a : Fin (Module.finrank ℝ E),
          ∑ _b : Fin (Module.finrank ℝ E), (1 : ℝ)) * B := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    _ = (∑ _a : Fin (Module.finrank ℝ E),
          ∑ _b : Fin (Module.finrank ℝ E), (1 : ℝ)) *
        chartComponentJetSeminormSum (I := I) (M := M) gBase
          (metricCcTensor (I := I) (M := M) gBase g₁ -
            metricCcTensor (I := I) (M := M) gBase g₂) α N y := by
      rw [hB_def]

omit [BoundarylessManifold I M] in
theorem metricJet2_intrinsic
    (gBase : SmoothRiemannianMetric I M) (α : M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (g₁ g₂ : SmoothRiemannianMetric I M) {b : M},
        b ∈ tsupport (fun x : M =>
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) →
        DifferentialGeometry.Tensor.Coordinates.chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α (extChartAt I α b) ≤
          C * ∑ i ∈ Finset.range 3,
            Real.sqrt (riemannianFiberNormSq (I := I) (M := M) gBase 0 (2 + i) b
              ((iteratedCovGrad (I := I) gBase 0 2 i
                (metricCcTensor (I := I) (M := M) gBase g₁ -
                  metricCcTensor (I := I) (M := M) gBase g₂)).toSection b)) := by
  classical
  obtain ⟨Cmetric, hCmetric, hmetric⟩ :=
    metricJet2_le_gram (I := I) (M := M) α
  obtain ⟨Ceucl, hCeucl, heucl⟩ :=
    chartComponentJetSeminormSum_le_euclideanChartComponentJetNormSum (I := I) (M := M) gBase α 2
  obtain ⟨Cfib, hCfib, hfib⟩ :=
    euclideanChartComponentJetNormSum_le_fiberNormSum_uniform (I := I) (M := M) gBase 0 2 α 2
  let Npair : ℝ := ∑ _a : Fin (Module.finrank ℝ E),
    ∑ _b : Fin (Module.finrank ℝ E), (1 : ℝ)
  have hNpair : 0 ≤ Npair := by
    dsimp [Npair]
    positivity
  refine ⟨Cmetric * Npair * Ceucl * Cfib, by positivity, ?_⟩
  intro g₁ g₂ b hb
  let D : SmoothCcTensor gBase 0 2 :=
    metricCcTensor (I := I) (M := M) gBase g₁ -
      metricCcTensor (I := I) (M := M) gBase g₂
  have hb_source : b ∈ (extChartAt I α).source := by
    rw [extChartAt_source]
    exact (chartAtlasPOU_isSubordinate I M) α hb
  have hy_int : extChartAt I α b ∈ interior (extChartAt I α).target :=
    chartImage_pouTsupport_subset_interior_target (I := I) (M := M) α
      ⟨b, hb, rfl⟩
  have hyK : toEuclidean (E := E) (extChartAt I α b) ∈
      chartPouKernel (I := I) (M := M) α := by
    exact ⟨extChartAt I α b, ⟨b, hb, rfl⟩, rfl⟩
  have hb_pre :
      (extChartAt I α).symm
          ((toEuclidean (E := E)).symm
            (toEuclidean (E := E) (extChartAt I α b))) = b := by
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact (extChartAt I α).left_inv hb_source
  have hmetric' := hmetric g₁ g₂ hy_int
  have hgram := chartGramJetDiffSeminormSum_le_chartComponentJetSeminormSum (I := I) (M := M) gBase g₁ g₂ α 2 hy_int
  change chartGramJetDiffSeminormSum (I := I) (M := M) 2 g₁ g₂ α
      (interior (extChartAt I α).target) (extChartAt I α b) ≤
        Npair * chartComponentJetSeminormSum (I := I) (M := M) gBase D α 2
          (extChartAt I α b) at hgram
  have heucl' := heucl D hy_int
  have hfib' := hfib D hyK
  rw [hb_pre] at hfib'
  calc
    DifferentialGeometry.Tensor.Coordinates.chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α (extChartAt I α b)
        ≤ Cmetric * chartGramJetDiffSeminormSum (I := I) (M := M) 2 g₁ g₂ α
            (interior (extChartAt I α).target) (extChartAt I α b) := hmetric'
    _ ≤ Cmetric * (Npair *
          chartComponentJetSeminormSum (I := I) (M := M) gBase D α 2
            (extChartAt I α b)) :=
      mul_le_mul_of_nonneg_left hgram hCmetric
    _ ≤ Cmetric * (Npair * (Ceucl *
          euclideanChartComponentJetNormSum (I := I) (M := M) gBase 0 2 D α 2
            (toEuclidean (E := E) (extChartAt I α b)))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left heucl' hNpair) hCmetric
    _ ≤ Cmetric * (Npair * (Ceucl * (Cfib *
          ∑ i ∈ Finset.range 3,
            Real.sqrt (riemannianFiberNormSq (I := I) (M := M) gBase 0 (2 + i) b
              ((iteratedCovGrad (I := I) gBase 0 2 i D).toSection b))))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hfib' hCeucl) hNpair) hCmetric
    _ = (Cmetric * Npair * Ceucl * Cfib) *
          ∑ i ∈ Finset.range 3,
            Real.sqrt (riemannianFiberNormSq (I := I) (M := M) gBase 0 (2 + i) b
              ((iteratedCovGrad (I := I) gBase 0 2 i
                (metricCcTensor (I := I) (M := M) gBase g₁ -
                  metricCcTensor (I := I) (M := M) gBase g₂)).toSection b)) := by
      dsimp [D]
      ring

omit [BoundarylessManifold I M] in
theorem metricJet3_intrinsic
    (gBase : SmoothRiemannianMetric I M) (α : M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (g₁ g₂ : SmoothRiemannianMetric I M) {b : M},
        b ∈ tsupport (fun x : M =>
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) →
        DifferentialGeometry.Tensor.Coordinates.chartMetricJet3DiffSum (I := I) (M := M) g₁ g₂ α (extChartAt I α b) ≤
          C * ∑ i ∈ Finset.range 4,
            Real.sqrt (riemannianFiberNormSq (I := I) (M := M) gBase 0 (2 + i) b
              ((iteratedCovGrad (I := I) gBase 0 2 i
                (metricCcTensor (I := I) (M := M) gBase g₁ -
                  metricCcTensor (I := I) (M := M) gBase g₂)).toSection b)) := by
  classical
  obtain ⟨Cmetric, hCmetric, hmetric⟩ :=
    metricJet3_le_gram (I := I) (M := M) α
  obtain ⟨Ceucl, hCeucl, heucl⟩ :=
    chartComponentJetSeminormSum_le_euclideanChartComponentJetNormSum (I := I) (M := M) gBase α 3
  obtain ⟨Cfib, hCfib, hfib⟩ :=
    euclideanChartComponentJetNormSum_le_fiberNormSum_uniform (I := I) (M := M) gBase 0 2 α 3
  let Npair : ℝ := ∑ _a : Fin (Module.finrank ℝ E),
    ∑ _b : Fin (Module.finrank ℝ E), (1 : ℝ)
  have hNpair : 0 ≤ Npair := by
    dsimp [Npair]
    positivity
  refine ⟨Cmetric * Npair * Ceucl * Cfib, by positivity, ?_⟩
  intro g₁ g₂ b hb
  let D : SmoothCcTensor gBase 0 2 :=
    metricCcTensor (I := I) (M := M) gBase g₁ -
      metricCcTensor (I := I) (M := M) gBase g₂
  have hb_source : b ∈ (extChartAt I α).source := by
    rw [extChartAt_source]
    exact (chartAtlasPOU_isSubordinate I M) α hb
  have hy_int : extChartAt I α b ∈ interior (extChartAt I α).target :=
    chartImage_pouTsupport_subset_interior_target (I := I) (M := M) α
      ⟨b, hb, rfl⟩
  have hyK : toEuclidean (E := E) (extChartAt I α b) ∈
      chartPouKernel (I := I) (M := M) α := by
    exact ⟨extChartAt I α b, ⟨b, hb, rfl⟩, rfl⟩
  have hb_pre :
      (extChartAt I α).symm
          ((toEuclidean (E := E)).symm
            (toEuclidean (E := E) (extChartAt I α b))) = b := by
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact (extChartAt I α).left_inv hb_source
  have hmetric' := hmetric g₁ g₂ hy_int
  have hgram := chartGramJetDiffSeminormSum_le_chartComponentJetSeminormSum (I := I) (M := M) gBase g₁ g₂ α 3 hy_int
  change chartGramJetDiffSeminormSum (I := I) (M := M) 3 g₁ g₂ α
      (interior (extChartAt I α).target) (extChartAt I α b) ≤
        Npair * chartComponentJetSeminormSum (I := I) (M := M) gBase D α 3
          (extChartAt I α b) at hgram
  have heucl' := heucl D hy_int
  have hfib' := hfib D hyK
  rw [hb_pre] at hfib'
  calc
    DifferentialGeometry.Tensor.Coordinates.chartMetricJet3DiffSum (I := I) (M := M) g₁ g₂ α (extChartAt I α b)
        ≤ Cmetric * chartGramJetDiffSeminormSum (I := I) (M := M) 3 g₁ g₂ α
            (interior (extChartAt I α).target) (extChartAt I α b) := hmetric'
    _ ≤ Cmetric * (Npair *
          chartComponentJetSeminormSum (I := I) (M := M) gBase D α 3
            (extChartAt I α b)) :=
      mul_le_mul_of_nonneg_left hgram hCmetric
    _ ≤ Cmetric * (Npair * (Ceucl *
          euclideanChartComponentJetNormSum (I := I) (M := M) gBase 0 2 D α 3
            (toEuclidean (E := E) (extChartAt I α b)))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left heucl' hNpair) hCmetric
    _ ≤ Cmetric * (Npair * (Ceucl * (Cfib *
          ∑ i ∈ Finset.range 4,
            Real.sqrt (riemannianFiberNormSq (I := I) (M := M) gBase 0 (2 + i) b
              ((iteratedCovGrad (I := I) gBase 0 2 i D).toSection b))))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hfib' hCeucl) hNpair) hCmetric
    _ = (Cmetric * Npair * Ceucl * Cfib) *
          ∑ i ∈ Finset.range 4,
            Real.sqrt (riemannianFiberNormSq (I := I) (M := M) gBase 0 (2 + i) b
              ((iteratedCovGrad (I := I) gBase 0 2 i
                (metricCcTensor (I := I) (M := M) gBase g₁ -
                  metricCcTensor (I := I) (M := M) gBase g₂)).toSection b)) := by
      dsimp [D]
      ring

end DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients
end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Intrinsic/DeTurckCoefficients/Metric/IntrinsicThirdJet.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/Estimates/ComponentL2/UniformFromRaw.lean ======
section

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq
  riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Analysis.Sobolev.Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem exists_uniform_l2_bound_of_raw_component_bound {ι : Type*}
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : ι → SmoothCcTensor g r s) (B : ℝ) (hB : 0 ≤ B)
    (hraw : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ Idx : Fin r → Fin (Module.finrank ℝ E),
          ∀ Jdx : Fin s → Fin (Module.finrank ℝ E),
            |tensorChartComponentRaw (I := I) (M := M)
              g r s (S k) α Idx Jdx b| ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ι, ‖S k‖ ≤ C := by
  classical
  let μ : Measure M := riemannianVolumeMeasure (I := I) (M := M) g
  let R : ℝ≥0∞ := μ Set.univ ^ ((2 : ℝ≥0∞).toReal⁻¹) * ENNReal.ofReal B
  let A : ℝ := R.toReal
  have : IsFiniteMeasure μ := by
    dsimp [μ]
    exact riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (I := I) (M := M) g
  have hR_ne : R ≠ (⊤ : ℝ≥0∞) := by
    dsimp [R]
    exact ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top μ Set.univ))
      ENNReal.ofReal_ne_top
  have hscalar : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b : M,
        ∀ Idx : Fin r → Fin (Module.finrank ℝ E),
          ∀ Jdx : Fin s → Fin (Module.finrank ℝ E),
        ‖tensorChartComponentScalar (I := I) (M := M)
          g r s (S k) α Idx Jdx b‖ ≤ B := by
    intro α hα k b Idx Jdx
    rw [Real.norm_eq_abs]
    by_cases hb : b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ)
    · rw [tensorChartComponentScalar_def]
      unfold tensorChartComponentPou
      rw [abs_mul, abs_of_nonneg ((chartAtlasPOU I M).nonneg α b)]
      calc
        (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) b *
              |tensorChartComponentRaw (I := I) (M := M)
                g r s (S k) α Idx Jdx b|
            ≤ 1 * B := mul_le_mul ((chartAtlasPOU I M).le_one α b)
              (hraw α hα k b hb Idx Jdx) (abs_nonneg _) zero_le_one
        _ = B := one_mul B
    · have hρ : (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) b = 0 :=
        image_eq_zero_of_notMem_tsupport hb
      simp [tensorChartComponentScalar_def, tensorChartComponentPou, hρ, hB]
  have hcomponent : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι,
        ∀ Idx : Fin r → Fin (Module.finrank ℝ E),
          ∀ Jdx : Fin s → Fin (Module.finrank ℝ E),
            ((eLpNorm (tensorChartComponentScalar (I := I) (M := M)
              g r s (S k) α Idx Jdx) 2 μ).toReal) ^ 2 ≤ A ^ 2 := by
    intro α hα k Idx Jdx
    have hpt : ∀ b : M,
        ‖tensorChartComponentScalar (I := I) (M := M)
          g r s (S k) α Idx Jdx b‖ ≤ B := by
      intro b
      exact hscalar α hα k b Idx Jdx
    have hlp : eLpNorm (tensorChartComponentScalar (I := I) (M := M)
          g r s (S k) α Idx Jdx) 2 μ ≤ R := by
      dsimp [R]
      have hmeas : Measurable (tensorChartComponentScalar (I := I) (M := M)
          g r s (S k) α Idx Jdx) :=
        (tensorChartComponentScalar_contMDiff (I := I) (M := M) g r s (S k) α Idx Jdx).continuous.measurable
      exact MeasureTheory.eLpNorm_le_of_ae_bound
        hmeas.aestronglyMeasurable
        (Filter.Eventually.of_forall hpt)
    have hreal : (eLpNorm (tensorChartComponentScalar (I := I) (M := M)
          g r s (S k) α Idx Jdx) 2 μ).toReal ≤ A := by
      dsimp [A]
      exact ENNReal.toReal_mono hR_ne hlp
    exact (sq_le_sq₀ ENNReal.toReal_nonneg ENNReal.toReal_nonneg).2 hreal
  obtain ⟨C₀, hC₀, hglobal⟩ :=
    tensorL2Norm_sq_le_const_mul_sum_componentL2Norm_sq
      (I := I) (M := M) g r s
  let Q : ℝ :=
    ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∑ _Idx : Fin r → Fin (Module.finrank ℝ E),
        ∑ _Jdx : Fin s → Fin (Module.finrank ℝ E), A ^ 2
  have hQ : 0 ≤ Q := by
    dsimp [Q]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg A
  refine ⟨Real.sqrt (C₀ * Q), Real.sqrt_nonneg _, fun k => ?_⟩
  rw [SmoothCcTensor.norm_def]
  have hnorm : 0 ≤ tensorL2Norm (I := I) (M := M) g r s (S k).toFun := by
    unfold tensorL2Norm
    exact Real.sqrt_nonneg _
  apply (Real.le_sqrt hnorm (mul_nonneg hC₀ hQ)).2
  refine (hglobal (S k)).trans (mul_le_mul_of_nonneg_left ?_ hC₀)
  dsimp [Q]
  refine Finset.sum_le_sum fun α hα => ?_
  refine Finset.sum_le_sum fun Idx _ => ?_
  exact Finset.sum_le_sum fun Jdx _ => hcomponent α hα k Idx Jdx

omit [I.Boundaryless] in
theorem l2_le_of_raw_sum
    (g : SmoothRiemannianMetric I M) (c N : ℕ) (v : ℕ → ℕ)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (T : ∀ i, SmoothCcTensor g 0 (v i)) (S : SmoothCcTensor g 0 c),
        (∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
          ∀ b ∈ tsupport
            ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
          ∀ Idx : Fin 0 → Fin (Module.finrank ℝ E),
            ∀ Jdx : Fin c → Fin (Module.finrank ℝ E),
              |tensorChartComponentRaw (I := I) (M := M)
                  g 0 c S α Idx Jdx b| ≤
                B * ∑ i ∈ Finset.range N,
                  Real.sqrt (riemannianFiberNormSq (I := I) (M := M)
                    g 0 (v i) b ((T i).toSection b))) →
        ‖S‖ ≤ C * ∑ i ∈ Finset.range N, ‖T i‖ := by
  classical
  let Sf : Finset M := chartAtlasPOUFinset (I := I) (M := M)
  choose Cα hCα_nn hCα_bound using fun α (_ : α ∈ Sf) =>
    riemannianFiberNormSq_le_raw_components_on_pouTsupport
      (I := I) (M := M) g 0 c α
  let Cmax : ℝ := ∑ α ∈ Sf.attach, Cα α.val α.property
  have hCmax : 0 ≤ Cmax := by
    dsimp [Cmax]
    exact Finset.sum_nonneg fun α _ => hCα_nn α.val α.property
  let Q : ℝ :=
    ∑ _Idx : Fin 0 → Fin (Module.finrank ℝ E),
      ∑ _Jdx : Fin c → Fin (Module.finrank ℝ E), (1 : ℝ)
  have hQ : 0 ≤ Q := by
    dsimp [Q]
    positivity
  let K : ℝ := Cmax * Q * B ^ 2 * (N : ℝ)
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  let C : ℝ := Real.sqrt K
  refine ⟨C, Real.sqrt_nonneg _, ?_⟩
  intro T S hraw
  apply tensorL2Norm_le_of_pointwise_fiberNormSq_bound_sum
    (I := I) (M := M) g N v T S C (Real.sqrt_nonneg _)
  intro x
  have hsum := chartAtlasPOU_finset_sum_eq_one (I := I) (M := M) x
  have hexists : ∃ α ∈ Sf,
      0 < ((chartAtlasPOU I M) α : C^∞⟮I, M; ℝ⟯) x := by
    by_contra hcon
    push Not at hcon
    have hzero : ∀ α ∈ Sf, ((chartAtlasPOU I M) α : M → ℝ) x = 0 := by
      intro α hα
      have hle := hcon α hα
      have hnn := (chartAtlasPOU I M).nonneg α x
      linarith
    change ∑ α ∈ Sf, ((chartAtlasPOU I M) α : C^∞⟮I, M; ℝ⟯) x = 1 at hsum
    rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero] at hsum
    exact absurd hsum (by norm_num)
  obtain ⟨α, hα, hαpos⟩ := hexists
  have hx_tsupp : x ∈ tsupport
      ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) :=
    subset_tsupport _ (Function.mem_support.mpr (ne_of_gt hαpos))
  set A : ℝ := ∑ i ∈ Finset.range N,
    Real.sqrt (riemannianFiberNormSq (I := I) (M := M)
      g 0 (v i) x ((T i).toSection x)) with hA_def
  have hA : 0 ≤ A := by
    rw [hA_def]
    exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hCα_le : Cα α hα ≤ Cmax := by
    dsimp [Cmax]
    simpa using Finset.single_le_sum
      (fun β _ => hCα_nn β.val β.property)
      (Finset.mem_attach Sf ⟨α, hα⟩)
  have hraw_sq :
      (∑ Idx : Fin 0 → Fin (Module.finrank ℝ E),
        ∑ Jdx : Fin c → Fin (Module.finrank ℝ E),
          (tensorChartComponentRaw (I := I) (M := M)
            g 0 c S α Idx Jdx x) ^ 2) ≤ Q * (B * A) ^ 2 := by
    calc
      (∑ Idx : Fin 0 → Fin (Module.finrank ℝ E),
          ∑ Jdx : Fin c → Fin (Module.finrank ℝ E),
            (tensorChartComponentRaw (I := I) (M := M)
              g 0 c S α Idx Jdx x) ^ 2)
          ≤ ∑ _Idx : Fin 0 → Fin (Module.finrank ℝ E),
              ∑ _Jdx : Fin c → Fin (Module.finrank ℝ E), (B * A) ^ 2 := by
        refine Finset.sum_le_sum fun Idx _ => ?_
        refine Finset.sum_le_sum fun Jdx _ => ?_
        have habs := hraw α (by simpa [Sf] using hα) x hx_tsupp Idx Jdx
        rw [← hA_def] at habs
        have hsquare :
            |tensorChartComponentRaw (I := I) (M := M)
                g 0 c S α Idx Jdx x| ^ 2 ≤ (B * A) ^ 2 :=
          (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hB hA)).2 habs
        simpa only [sq_abs] using hsquare
      _ = Q * (B * A) ^ 2 := by
        dsimp [Q]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
  have hpoint :
      riemannianFiberNormSq (I := I) (M := M) g 0 c x (S.toSection x) ≤
        Cmax * Q * (B * A) ^ 2 := by
    calc
      riemannianFiberNormSq (I := I) (M := M) g 0 c x (S.toSection x)
          ≤ Cα α hα *
              (∑ Idx : Fin 0 → Fin (Module.finrank ℝ E),
                ∑ Jdx : Fin c → Fin (Module.finrank ℝ E),
                  (tensorChartComponentRaw (I := I) (M := M)
                    g 0 c S α Idx Jdx x) ^ 2) :=
        hCα_bound α hα S hx_tsupp
      _ ≤ Cα α hα * (Q * (B * A) ^ 2) :=
        mul_le_mul_of_nonneg_left hraw_sq (hCα_nn α hα)
      _ ≤ Cmax * (Q * (B * A) ^ 2) :=
        mul_le_mul_of_nonneg_right hCα_le (mul_nonneg hQ (sq_nonneg _))
      _ = Cmax * Q * (B * A) ^ 2 := by ring
  have hA_sq : A ^ 2 ≤ (N : ℝ) *
      ∑ i ∈ Finset.range N,
        riemannianFiberNormSq (I := I) (M := M)
          g 0 (v i) x ((T i).toSection x) := by
    rw [hA_def]
    have hcheb := sq_sum_le_card_mul_sum_sq (s := Finset.range N)
      (f := fun i => Real.sqrt (riemannianFiberNormSq (I := I) (M := M)
        g 0 (v i) x ((T i).toSection x)))
    rw [Finset.card_range] at hcheb
    refine hcheb.trans (le_of_eq ?_)
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Real.sq_sqrt (riemannianFiberNormSq_nonneg
      (I := I) (M := M) g 0 (v i) x _)
  have hcoef : 0 ≤ Cmax * Q * B ^ 2 := by positivity
  calc
    riemannianFiberNormSq (I := I) (M := M) g 0 c x (S.toSection x)
        ≤ Cmax * Q * (B * A) ^ 2 := hpoint
    _ = (Cmax * Q * B ^ 2) * A ^ 2 := by ring
    _ ≤ (Cmax * Q * B ^ 2) * ((N : ℝ) *
          ∑ i ∈ Finset.range N,
            riemannianFiberNormSq (I := I) (M := M)
              g 0 (v i) x ((T i).toSection x)) :=
      mul_le_mul_of_nonneg_left hA_sq hcoef
    _ = K * ∑ i ∈ Finset.range N,
          riemannianFiberNormSq (I := I) (M := M)
            g 0 (v i) x ((T i).toSection x) := by
      dsimp [K]
      ring
    _ = C ^ 2 * ∑ i ∈ Finset.range N,
          riemannianFiberNormSq (I := I) (M := M)
            g 0 (v i) x ((T i).toSection x) := by
      rw [show C ^ 2 = K by exact Real.sq_sqrt hK]

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/Estimates/ComponentL2/UniformFromRaw.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Action/PathLowerBounds.lean ======
section

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq)
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow

open scoped ContDiff Manifold Topology BigOperators
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure

section GeneralModel

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [T2Space M]
theorem lower_coeff_h1
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (Φ₀ : SmoothCcTensor g 2 2) (Φ₁ : SmoothCcTensor g 3 2)
        (U : SmoothCcTensor g 0 2) (B₀ B₀' B₁ : ℝ),
        0 ≤ B₀ → 0 ≤ B₀' → 0 ≤ B₁ →
        (∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g 2 2 x
              (Φ₀.toSection x) ≤ B₀ ^ 2) →
        ‖covGrad (I := I) (M := M) g 2 2 Φ₀‖ ≤ B₀' →
        (∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g 3 2 x
              (Φ₁.toSection x) ≤ B₁ ^ 2) →
        (∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g 3 2 j Φ₁‖ ^ 2) ≤ B₁ ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (1 : ℝ)
            (operatorFieldApply (I := I) (M := M) g 2 2 Φ₀ U +
              operatorFieldApply (I := I) (M := M) g 3 2 Φ₁
                (covGrad (I := I) (M := M) g 0 2 U))‖ ≤
          C * (B₀ + B₀' + B₁) *
            ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ := by
  obtain ⟨C₀, hC₀, hzero⟩ := operatorFieldApplication_c1_h2_h1 (I := I) (M := M) hDim g 2 2
  obtain ⟨C₁, hC₁, hone⟩ := operatorFieldApplication_h2_cov_h1 (I := I) (M := M) hDim g 1 2
  refine ⟨C₀ + C₁, add_nonneg hC₀ hC₁, ?_⟩
  intro Φ₀ Φ₁ U B₀ B₀' B₁ hB₀ hB₀' hB₁ hΦ₀ hΦ₀' hΦ₁ hΦ₁'
  have hzero' := hzero Φ₀ U B₀ B₀' hB₀ hB₀' hΦ₀ hΦ₀'
  have hone' := hone Φ₁ U B₁ hB₁ hΦ₁ hΦ₁'
  have hsum : 0 ≤ B₀ + B₀' + B₁ := by positivity
  have hnorm : 0 ≤
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ := norm_nonneg _
  rw [ccTensorToHs_add]
  calc
    _ ≤
        ‖ccTensorToHs (I := I) (M := M) g 2 (1 : ℝ)
            (operatorFieldApply (I := I) (M := M) g 2 2 Φ₀ U)‖ +
          ‖ccTensorToHs (I := I) (M := M) g 2 (1 : ℝ)
            (operatorFieldApply (I := I) (M := M) g 3 2 Φ₁
              (covGrad (I := I) (M := M) g 0 2 U))‖ := norm_add_le _ _
    _ ≤ C₀ * (B₀ + B₀') *
          ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ +
        C₁ * B₁ *
          ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ :=
      add_le_add hzero' hone'
    _ ≤ C₀ * (B₀ + B₀' + B₁) *
          ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ +
        C₁ * (B₀ + B₀' + B₁) *
          ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) hC₀) hnorm
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) hC₁) hnorm
    _ = (C₀ + C₁) * (B₀ + B₀' + B₁) *
          ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ := by ring

end GeneralModel

section GeneralJetModel

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [T2Space M] [SigmaCompactSpace M]

theorem lower_jet_h1
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (Φ₀ : SmoothCcTensor g 2 2) (Φ₁ : SmoothCcTensor g 3 2)
        (U : SmoothCcTensor g 0 2) (A₀ A₁ : ℝ),
        0 ≤ A₀ → 0 ≤ A₁ →
        (∑ j ∈ Finset.range 2,
          ‖iteratedCovGrad (I := I) g 2 2 j Φ₀‖ ^ 2) ≤ A₀ ^ 2 →
        (∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g 3 2 j Φ₁‖ ^ 2) ≤ A₁ ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (1 : ℝ)
            (operatorFieldApply (I := I) (M := M) g 2 2 Φ₀ U +
              operatorFieldApply (I := I) (M := M) g 3 2 Φ₁
                (covGrad (I := I) (M := M) g 0 2 U))‖ ≤
          C * (A₀ + A₁) *
            ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ := by
  obtain ⟨C₀, hC₀, hzero⟩ := operator_field_application_h1_h2_to_h1_bound
    (I := I) (M := M) (hDim := hDim) (g := g) (r := 2) (c := 2)
  obtain ⟨C₁, hC₁, hone⟩ := operatorFieldApplication_h2_cov_h1
    (I := I) (M := M) (hDim := hDim) (g := g) (s := 1) (c := 2)
  obtain ⟨Cp, hCp, hp⟩ :=
    exists_riemannianFiberNorm_le_iteratedCovGrad_l2_jetSum_supercritical
      (I := I) (M := M) g 3 2
  let K : ℝ := 1 + Cp
  refine ⟨C₀ + C₁ * K, add_nonneg hC₀ (mul_nonneg hC₁ (by dsimp [K]; linarith)), ?_⟩
  intro Φ₀ Φ₁ U A₀ A₁ hA₀ hA₁ hΦ₀ hΦ₁
  have hK : 0 ≤ K := by dsimp [K]; linarith
  have hKone : 1 ≤ K := by dsimp [K]; linarith
  have hzero' := hzero Φ₀ U A₀ hA₀ hΦ₀
  have hrange :
      Finset.range (Module.finrank ℝ E / 2 + 2) = Finset.range 3 := by
    rw [hDim]
  have hpoint : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 3 2 x
          (Φ₁.toSection x) ≤ (K * A₁) ^ 2 := by
    intro x
    have hpx := hp Φ₁ x
    rw [hrange] at hpx
    calc
      riemannianFiberNormSq (I := I) (M := M) g 3 2 x
          (Φ₁.toSection x)
          ≤ Cp ^ 2 * (∑ j ∈ Finset.range 3,
              ‖iteratedCovGrad (I := I) g 3 2 j Φ₁‖ ^ 2) := hpx
      _ ≤ Cp ^ 2 * A₁ ^ 2 :=
        mul_le_mul_of_nonneg_left hΦ₁ (sq_nonneg Cp)
      _ = (Cp * A₁) ^ 2 := by ring
      _ ≤ (K * A₁) ^ 2 := by
        apply pow_le_pow_left₀ (mul_nonneg hCp hA₁)
        exact mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) hA₁
  have hjet : (∑ j ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g 3 2 j Φ₁‖ ^ 2) ≤ (K * A₁) ^ 2 := by
    refine hΦ₁.trans ?_
    have hA₁K : A₁ ≤ K * A₁ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hKone hA₁
    exact pow_le_pow_left₀ hA₁ hA₁K 2
  have hone' := hone Φ₁ U (K * A₁) (mul_nonneg hK hA₁) hpoint hjet
  have hnorm : 0 ≤
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ := norm_nonneg _
  rw [ccTensorToHs_add]
  calc
    _ ≤
        ‖ccTensorToHs (I := I) (M := M) g 2 (1 : ℝ)
            (operatorFieldApply (I := I) (M := M) g 2 2 Φ₀ U)‖ +
          ‖ccTensorToHs (I := I) (M := M) g 2 (1 : ℝ)
            (operatorFieldApply (I := I) (M := M) g 3 2 Φ₁
              (covGrad (I := I) (M := M) g 0 2 U))‖ := norm_add_le _ _
    _ ≤ C₀ * A₀ *
          ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ +
        C₁ * (K * A₁) *
          ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ :=
      add_le_add hzero' hone'
    _ ≤ C₀ * (A₀ + A₁) *
          ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ +
        (C₁ * K) * (A₀ + A₁) *
          ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) hC₀) hnorm
      · apply mul_le_mul_of_nonneg_right _ hnorm
        calc
          C₁ * (K * A₁) = (C₁ * K) * A₁ := by ring
          _ ≤ (C₁ * K) * (A₀ + A₁) :=
            mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hC₁ hK)
    _ = (C₀ + C₁ * K) * (A₀ + A₁) *
          ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ := by ring

end GeneralJetModel

end DifferentialGeometry.PDE.RicciFlow
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Action/PathLowerBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Forcing/FirstOrderBounds.lean ======
section

open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Analysis.Spectral
    DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients
    DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection


noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators Matrix

namespace DifferentialGeometry.PDE.RicciFlow

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq)


open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients
open DifferentialGeometry.Analysis.Spectral.MetricRealization

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M]

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [NeZero (Module.finrank ℝ E)] in
private theorem rhs_raw_eq
    (gBase g : SmoothRiemannianMetric I M) (α : M) {b : M}
    (hb : b ∈ chartLeviCivitaGoodSet (I := I) α)
    (Idx : Fin 0 → Fin (Module.finrank ℝ E))
    (Jdx : Fin 2 → Fin (Module.finrank ℝ E)) :
    tensorChartComponentRaw (I := I) (M := M) gBase 0 2
        (deTurckRHSSectionBackground (I := I) gBase g) α Idx Jdx b =
      chartDeTurckRHSComp (I := I) gBase g α (Jdx 0) (Jdx 1)
        (extChartAt I α b) := by
  simpa only [chartDeTurckRHSComp_def] using
    tensorChartComponentRaw_deTurckRHSSectionBackground_eq_chartRicciLie
      (I := I) (M := M) gBase g α hb Idx Jdx

omit [NeZero (Module.finrank ℝ E)] in
private theorem rhs_raw_sub_eq
    (gBase g₁ g₂ : SmoothRiemannianMetric I M) (α : M) {b : M}
    (hb : b ∈ chartLeviCivitaGoodSet (I := I) α)
    (Idx : Fin 0 → Fin (Module.finrank ℝ E))
    (Jdx : Fin 2 → Fin (Module.finrank ℝ E)) :
    tensorChartComponentRaw (I := I) (M := M) gBase 0 2
        (deTurckRHSSectionBackground (I := I) gBase g₁ -
          deTurckRHSSectionBackground (I := I) gBase g₂) α Idx Jdx b =
      chartDeTurckRHSComp (I := I) gBase g₁ α (Jdx 0) (Jdx 1)
          (extChartAt I α b) -
        chartDeTurckRHSComp (I := I) gBase g₂ α (Jdx 0) (Jdx 1)
          (extChartAt I α b) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ
      (deTurckRHSSectionBackground (I := I) gBase g₂),
    tensorChartComponentRaw_add, tensorChartComponentRaw_smul,
    rhs_raw_eq (I := I) (M := M) gBase g₁ α hb,
    rhs_raw_eq (I := I) (M := M) gBase g₂ α hb]
  simp only [smul_eq_mul, neg_one_mul, sub_eq_add_neg]

private theorem rhs_pull_eq
    (gBase g : SmoothRiemannianMetric I M) (α : M)
    (Jdx : Fin 2 → Fin (Module.finrank ℝ E)) :
    Set.EqOn
      (chartPushedRaw I α
        (tensorChartComponentRaw (I := I) (M := M) gBase 0 2
          (deTurckRHSSectionBackground (I := I) gBase g) α
          (fun _ : Fin 0 => (0 : Fin (Module.finrank ℝ E))) Jdx))
      (chartDeTurckRHSComp (I := I) gBase g α (Jdx 0) (Jdx 1) ∘
        (toEuclidean (E := E)).symm)
      (chartTargetEuclid (I := I) (M := M) α) := by
  intro y hy
  rw [chartPushedRaw_apply_of_mem (I := I) (M := M) α _ hy]
  let b : M := (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
  have hy_target : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target :=
    DifferentialGeometry.Analysis.Laplacian.MetricExtension.toEuclidean_symm_mem_target
      (I := I) hy
  have hb_source : b ∈ (extChartAt I α).source :=
    (extChartAt I α).map_target hy_target
  have hb_good : b ∈ chartLeviCivitaGoodSet (I := I) α :=
    (mem_chartLeviCivitaGoodSet_iff_mem_extChartAt_source
      (I := I) α b).2 hb_source
  have hφ : extChartAt I α b = (toEuclidean (E := E)).symm y :=
    (extChartAt I α).right_inv hy_target
  rw [rhs_raw_eq (I := I) (M := M) gBase g α hb_good]
  simp only [Function.comp_apply, hφ]

private theorem rhs_partial_eq
    (gBase g : SmoothRiemannianMetric I M) (α : M)
    (d : Fin (Module.finrank ℝ E))
    (Jdx : Fin 2 → Fin (Module.finrank ℝ E)) {y : EuclN}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    euclidPartial (E := E) d
        (chartPushedRaw I α
          (tensorChartComponentRaw (I := I) (M := M) gBase 0 2
            (deTurckRHSSectionBackground (I := I) gBase g) α
            (fun _ : Fin 0 => (0 : Fin (Module.finrank ℝ E))) Jdx)) y =
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
        (chartDeTurckRHSComp (I := I) gBase g α (Jdx 0) (Jdx 1))
        ((toEuclidean (E := E)).symm y) := by
  have hderiv := euclidPartial_congr_of_eqOn_isOpen (E := E) d
    (chartTargetEuclid_isOpen (I := I) (M := M) α)
    (rhs_pull_eq (I := I) (M := M) gBase g α Jdx) hy
  calc
    euclidPartial (E := E) d
        (chartPushedRaw I α
          (tensorChartComponentRaw (I := I) (M := M) gBase 0 2
            (deTurckRHSSectionBackground (I := I) gBase g) α
            (fun _ : Fin 0 => (0 : Fin (Module.finrank ℝ E))) Jdx)) y
        = euclidPartial (E := E) d
            (chartDeTurckRHSComp (I := I) gBase g α (Jdx 0) (Jdx 1) ∘
              (toEuclidean (E := E)).symm) y := hderiv
    _ = ((DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
          (chartDeTurckRHSComp (I := I) gBase g α (Jdx 0) (Jdx 1))) ∘
            (toEuclidean (E := E)).symm) y :=
      (congrFun (partialDeriv_comp_toEuclidean_symm_eq_euclidPartial
        (E := E) d
        (chartDeTurckRHSComp (I := I) gBase g α (Jdx 0) (Jdx 1))) y).symm
    _ = _ := rfl

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M] in
private theorem rawComp_sub
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S₁ S₂ : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) (b : M) :
    tensorChartComponentRaw (I := I) (M := M) g r s (S₁ - S₂) α Idx Jdx b =
      tensorChartComponentRaw (I := I) (M := M) g r s S₁ α Idx Jdx b -
        tensorChartComponentRaw (I := I) (M := M) g r s S₂ α Idx Jdx b := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ S₂,
    tensorChartComponentRaw_add, tensorChartComponentRaw_smul]
  simp only [smul_eq_mul, neg_one_mul, sub_eq_add_neg]

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [T2Space M] in
private theorem lowerTerm_sub
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S₁ S₂ : SmoothCcTensor g r s) (α : M)
    (m : Fin (Module.finrank ℝ E))
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) (y : EuclN) :
    covDerivLowerOrderTerm (I := I) (M := M) g r s (S₁ - S₂) α m Idx Jdx y =
      covDerivLowerOrderTerm (I := I) (M := M) g r s S₁ α m Idx Jdx y -
        covDerivLowerOrderTerm (I := I) (M := M) g r s S₂ α m Idx Jdx y := by
  classical
  rw [covDerivLowerOrderTerm_def, covDerivLowerOrderTerm_def,
    covDerivLowerOrderTerm_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [rawComp_sub (I := I) (M := M)]
  ring

private theorem rhs_cov_raw_eq
    (gBase g : SmoothRiemannianMetric I M) (α : M) {b : M}
    (hb_source : b ∈ (extChartAt I α).source)
    (Kdx : Fin 3 → Fin (Module.finrank ℝ E)) :
    tensorChartComponentRaw (I := I) (M := M) gBase 0 3
        (covGrad (I := I) (M := M) gBase 0 2
          (deTurckRHSSectionBackground (I := I) gBase g)) α
        (fun _ : Fin 0 => (0 : Fin (Module.finrank ℝ E))) Kdx b =
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) (Kdx 0)
          (chartDeTurckRHSComp (I := I) gBase g α
            ((Matrix.vecTail Kdx) 0) ((Matrix.vecTail Kdx) 1))
          (extChartAt I α b) +
        covDerivLowerOrderTerm (I := I) (M := M) gBase 0 2
          (deTurckRHSSectionBackground (I := I) gBase g) α (Kdx 0)
          (fun _ : Fin 0 => (0 : Fin (Module.finrank ℝ E)))
          (Matrix.vecTail Kdx) (toEuclidean (E := E) (extChartAt I α b)) := by
  let d : Fin (Module.finrank ℝ E) := Kdx 0
  let Jdx : Fin 2 → Fin (Module.finrank ℝ E) := Matrix.vecTail Kdx
  let y : EuclN := toEuclidean (E := E) (extChartAt I α b)
  have hy : y ∈ chartTargetEuclid (I := I) (M := M) α :=
    ⟨extChartAt I α b, (extChartAt I α).map_source hb_source, rfl⟩
  have hround :
      (extChartAt I α).symm ((toEuclidean (E := E)).symm y) = b := by
    dsimp [y]
    simpa using (extChartAt I α).left_inv hb_source
  have hcons : (Fin.cons d Jdx : Fin 3 → Fin (Module.finrank ℝ E)) = Kdx :=
    Fin.cons_self_tail Kdx
  have hinv := euclidPartial_chartPushedRaw_eq_covGrad_sub_lowerOrder
    (I := I) (M := M) gBase 2
      (deTurckRHSSectionBackground (I := I) gBase g) α d Jdx hy
  rw [hcons, hround] at hinv
  have hderiv := rhs_partial_eq (I := I) (M := M) gBase g α d Jdx hy
  have hyround : (toEuclidean (E := E)).symm y = extChartAt I α b := by
    dsimp [y]
    simp
  rw [hyround] at hderiv
  rw [hderiv] at hinv
  simpa only [d, Jdx, y] using (eq_sub_iff_add_eq.mp hinv).symm

theorem rhs_raw_lip {ι : Type*}
    (gBase : SmoothRiemannianMetric I M)
    (gSeq : ι → SmoothRiemannianMetric I M) (D : LowRegularityCoefficientBounds)
    (hD : HasLowRegularityCoefficientBounds (I := I) gBase gSeq D) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        ∀ k₁ k₂ : ι, ∀ b ∈ tsupport
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
          ∀ Idx : Fin 0 → Fin (Module.finrank ℝ E),
            ∀ Jdx : Fin 2 → Fin (Module.finrank ℝ E),
              |tensorChartComponentRaw (I := I) (M := M) gBase 0 2
                (deTurckRHSSectionBackground (I := I) gBase (gSeq k₁) -
                  deTurckRHSSectionBackground (I := I) gBase (gSeq k₂))
                α Idx Jdx b| ≤
                B * ∑ i ∈ Finset.range 3,
                  Real.sqrt (riemannianFiberNormSq (I := I) (M := M)
                    gBase 0 (2 + i) b
                    ((iteratedCovGrad (I := I) gBase 0 2 i
                      (metricCcTensor (I := I) (M := M) gBase (gSeq k₁) -
                        metricCcTensor (I := I) (M := M) gBase (gSeq k₂))).toSection b)) := by
  classical
  choose Cjet hCjet hjet using fun α : M =>
    metricJet2_intrinsic (I := I) (M := M) gBase α
  let CjetAll : ℝ :=
    ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M), Cjet α
  have hCjetAll : 0 ≤ CjetAll := by
    dsimp [CjetAll]
    exact Finset.sum_nonneg fun α _ => hCjet α
  have hCjet_le : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      Cjet α ≤ CjetAll := by
    intro α hα
    dsimp [CjetAll]
    exact Finset.single_le_sum (fun β _ => hCjet β) hα
  let B : ℝ := D.rhsLip * CjetAll
  have hB : 0 ≤ B := mul_nonneg hD.rhsLip_pos.le hCjetAll
  refine ⟨B, hB, ?_⟩
  intro α hα k₁ k₂ b hb Idx Jdx
  have hb_source : b ∈ (extChartAt I α).source := by
    rw [extChartAt_source]
    exact chartAtlasPOU_isSubordinate I M α hb
  have hb_good : b ∈ chartLeviCivitaGoodSet (I := I) α :=
    (mem_chartLeviCivitaGoodSet_iff_mem_extChartAt_source
      (I := I) α b).2 hb_source
  set A : ℝ := ∑ i ∈ Finset.range 3,
    Real.sqrt (riemannianFiberNormSq (I := I) (M := M)
      gBase 0 (2 + i) b
      ((iteratedCovGrad (I := I) gBase 0 2 i
        (metricCcTensor (I := I) (M := M) gBase (gSeq k₁) -
          metricCcTensor (I := I) (M := M) gBase (gSeq k₂))).toSection b)) with hA_def
  have hA : 0 ≤ A := by
    rw [hA_def]
    exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hjet' := hjet α (gSeq k₁) (gSeq k₂) hb
  have hjetAll : DifferentialGeometry.Tensor.Coordinates.chartMetricJet2DiffSum (I := I) (M := M)
      (gSeq k₁) (gSeq k₂) α (extChartAt I α b) ≤ CjetAll * A := by
    rw [hA_def]
    exact hjet'.trans (mul_le_mul_of_nonneg_right (hCjet_le α hα)
      (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _))
  rw [rhs_raw_sub_eq (I := I) (M := M) gBase (gSeq k₁) (gSeq k₂) α hb_good]
  calc
    |chartDeTurckRHSComp (I := I) gBase (gSeq k₁) α (Jdx 0) (Jdx 1)
          (extChartAt I α b) -
        chartDeTurckRHSComp (I := I) gBase (gSeq k₂) α (Jdx 0) (Jdx 1)
          (extChartAt I α b)|
        ≤ D.rhsLip * DifferentialGeometry.Tensor.Coordinates.chartMetricJet2DiffSum (I := I) (M := M)
            (gSeq k₁) (gSeq k₂) α (extChartAt I α b) :=
      hD.rhs_lipschitz α hα k₁ k₂ b hb (Jdx 0) (Jdx 1)
    _ ≤ D.rhsLip * (CjetAll * A) :=
      mul_le_mul_of_nonneg_left hjetAll hD.rhsLip_pos.le
    _ = B * ∑ i ∈ Finset.range 3,
          Real.sqrt (riemannianFiberNormSq (I := I) (M := M)
            gBase 0 (2 + i) b
            ((iteratedCovGrad (I := I) gBase 0 2 i
              (metricCcTensor (I := I) (M := M) gBase (gSeq k₁) -
                metricCcTensor (I := I) (M := M) gBase (gSeq k₂))).toSection b)) := by
      rw [hA_def]
      dsimp [B]
      ring

theorem rhs_cov_lip {ι : Type*}
    (gBase : SmoothRiemannianMetric I M)
    (gSeq : ι → SmoothRiemannianMetric I M) (D : LowRegularityCoefficientBounds)
    (hD : HasLowRegularityCoefficientBounds (I := I) gBase gSeq D) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        ∀ k₁ k₂ : ι, ∀ b ∈ tsupport
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
          ∀ Idx : Fin 0 → Fin (Module.finrank ℝ E),
            ∀ Kdx : Fin 3 → Fin (Module.finrank ℝ E),
              |tensorChartComponentRaw (I := I) (M := M) gBase 0 3
                (covGrad (I := I) (M := M) gBase 0 2
                  (deTurckRHSSectionBackground (I := I) gBase (gSeq k₁) -
                    deTurckRHSSectionBackground (I := I) gBase (gSeq k₂)))
                α Idx Kdx b| ≤
                B * ∑ i ∈ Finset.range 4,
                  Real.sqrt (riemannianFiberNormSq (I := I) (M := M)
                    gBase 0 (2 + i) b
                    ((iteratedCovGrad (I := I) gBase 0 2 i
                      (metricCcTensor (I := I) (M := M) gBase (gSeq k₁) -
                        metricCcTensor (I := I) (M := M) gBase (gSeq k₂))).toSection b)) := by
  classical
  obtain ⟨B₀, hB₀, hraw₀⟩ := rhs_raw_lip (I := I) (M := M) gBase gSeq D hD
  choose Cjet hCjet hjet using fun α : M =>
    metricJet3_intrinsic (I := I) (M := M) gBase α
  let CjetAll : ℝ :=
    ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M), Cjet α
  have hCjetAll : 0 ≤ CjetAll := by
    dsimp [CjetAll]
    exact Finset.sum_nonneg fun α _ => hCjet α
  have hCjet_le : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      Cjet α ≤ CjetAll := by
    intro α hα
    dsimp [CjetAll]
    exact Finset.single_le_sum (fun β _ => hCjet β) hα
  choose Cα hCα hCα_bd using fun α : M =>
    exists_lowerOrderCoeff_uniform_boundR
      (I := I) (M := M) gBase 0 2 α 0
  let CΓ : ℝ := ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M), Cα α
  have hCΓ : 0 ≤ CΓ := by
    dsimp [CΓ]
    exact Finset.sum_nonneg fun α _ => hCα α
  have hcoeff : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ m : Fin (Module.finrank ℝ E),
        ∀ Idx : Fin 0 → Fin (Module.finrank ℝ E),
          ∀ Jdx : Fin 2 → Fin (Module.finrank ℝ E),
            ∀ p : (Fin 0 → Fin (Module.finrank ℝ E)) ×
                (Fin 2 → Fin (Module.finrank ℝ E)),
              ∀ y ∈ chartImagePOUTsupport (I := I) (M := M) α,
                |covDerivLowerOrderCoeff (I := I) (M := M)
                  gBase 0 2 α m Idx p.1 Jdx p.2 y| ≤ CΓ := by
    intro α hα m Idx Jdx p y hy
    have h := hCα_bd α m Idx Jdx p 0 (by omega) y hy
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    exact h.trans (Finset.single_le_sum (f := Cα)
      (fun β _ => hCα β) hα)
  let L : ℝ :=
    ∑ _p : (Fin 0 → Fin (Module.finrank ℝ E)) ×
      (Fin 2 → Fin (Module.finrank ℝ E)), CΓ * B₀
  have hL : 0 ≤ L := by
    dsimp [L]
    exact Finset.sum_nonneg fun _ _ => mul_nonneg hCΓ hB₀
  let B : ℝ := D.rhsD1Lip * CjetAll + L
  have hB : 0 ≤ B :=
    add_nonneg (mul_nonneg hD.rhsD1Lip_pos.le hCjetAll) hL
  refine ⟨B, hB, ?_⟩
  intro α hα k₁ k₂ b hb Idx Kdx
  have hIdx : Idx = fun _ : Fin 0 => (0 : Fin (Module.finrank ℝ E)) :=
    Subsingleton.elim _ _
  subst Idx
  let d : Fin (Module.finrank ℝ E) := Kdx 0
  let Jdx : Fin 2 → Fin (Module.finrank ℝ E) := Matrix.vecTail Kdx
  let y : EuclN := toEuclidean (E := E) (extChartAt I α b)
  set A : ℝ := ∑ i ∈ Finset.range 4,
    Real.sqrt (riemannianFiberNormSq (I := I) (M := M)
      gBase 0 (2 + i) b
      ((iteratedCovGrad (I := I) gBase 0 2 i
        (metricCcTensor (I := I) (M := M) gBase (gSeq k₁) -
          metricCcTensor (I := I) (M := M) gBase (gSeq k₂))).toSection b)) with hA_def
  have hA : 0 ≤ A := by
    rw [hA_def]
    exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hA3 : (∑ i ∈ Finset.range 3,
      Real.sqrt (riemannianFiberNormSq (I := I) (M := M)
        gBase 0 (2 + i) b
        ((iteratedCovGrad (I := I) gBase 0 2 i
          (metricCcTensor (I := I) (M := M) gBase (gSeq k₁) -
            metricCcTensor (I := I) (M := M) gBase (gSeq k₂))).toSection b))) ≤ A := by
    rw [hA_def]
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.mpr (by omega)) ?_
    intro i _ _
    exact Real.sqrt_nonneg _
  have hb_source : b ∈ (extChartAt I α).source := by
    rw [extChartAt_source]
    exact chartAtlasPOU_isSubordinate I M α hb
  have hround :
      (extChartAt I α).symm ((toEuclidean (E := E)).symm y) = b := by
    dsimp [y]
    simpa using (extChartAt I α).left_inv hb_source
  have hyK : y ∈ chartImagePOUTsupport (I := I) (M := M) α := by
    dsimp [y]
    exact ⟨extChartAt I α b, ⟨b, hb, rfl⟩, rfl⟩
  have hjet' := hjet α (gSeq k₁) (gSeq k₂) hb
  have hjetAll : DifferentialGeometry.Tensor.Coordinates.chartMetricJet3DiffSum (I := I) (M := M)
      (gSeq k₁) (gSeq k₂) α (extChartAt I α b) ≤ CjetAll * A := by
    rw [hA_def]
    exact hjet'.trans (mul_le_mul_of_nonneg_right (hCjet_le α hα)
      (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _))
  have hlower :
      |covDerivLowerOrderTerm (I := I) (M := M) gBase 0 2
        (deTurckRHSSectionBackground (I := I) gBase (gSeq k₁) -
          deTurckRHSSectionBackground (I := I) gBase (gSeq k₂)) α d
        (fun _ : Fin 0 => (0 : Fin (Module.finrank ℝ E))) Jdx y| ≤ L * A := by
    rw [covDerivLowerOrderTerm_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      (∑ p : (Fin 0 → Fin (Module.finrank ℝ E)) ×
          (Fin 2 → Fin (Module.finrank ℝ E)),
          |covDerivLowerOrderCoeff (I := I) (M := M) gBase 0 2 α d
              (fun _ : Fin 0 => (0 : Fin (Module.finrank ℝ E))) p.1 Jdx p.2 y *
            tensorChartComponentRaw (I := I) (M := M) gBase 0 2
              (deTurckRHSSectionBackground (I := I) gBase (gSeq k₁) -
                deTurckRHSSectionBackground (I := I) gBase (gSeq k₂)) α p.1 p.2
              ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))|)
          ≤ ∑ _p : (Fin 0 → Fin (Module.finrank ℝ E)) ×
              (Fin 2 → Fin (Module.finrank ℝ E)), CΓ * (B₀ * A) :=
        Finset.sum_le_sum fun p _ => by
          rw [abs_mul, hround]
          exact mul_le_mul (hcoeff α hα d _ Jdx p y hyK)
            ((hraw₀ α hα k₁ k₂ b hb p.1 p.2).trans
              (mul_le_mul_of_nonneg_left hA3 hB₀))
            (abs_nonneg _) hCΓ
      _ = L * A := by
        dsimp [L]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
  have hrawcov :
      tensorChartComponentRaw (I := I) (M := M) gBase 0 3
          (covGrad (I := I) (M := M) gBase 0 2
            (deTurckRHSSectionBackground (I := I) gBase (gSeq k₁) -
              deTurckRHSSectionBackground (I := I) gBase (gSeq k₂))) α
          (fun _ : Fin 0 => (0 : Fin (Module.finrank ℝ E))) Kdx b =
        tensorChartComponentRaw (I := I) (M := M) gBase 0 3
            (covGrad (I := I) (M := M) gBase 0 2
              (deTurckRHSSectionBackground (I := I) gBase (gSeq k₁))) α
            (fun _ : Fin 0 => (0 : Fin (Module.finrank ℝ E))) Kdx b -
          tensorChartComponentRaw (I := I) (M := M) gBase 0 3
            (covGrad (I := I) (M := M) gBase 0 2
              (deTurckRHSSectionBackground (I := I) gBase (gSeq k₂))) α
            (fun _ : Fin 0 => (0 : Fin (Module.finrank ℝ E))) Kdx b := by
    rw [covGrad_sub (I := I) (M := M) gBase 0 2]
    exact rawComp_sub (I := I) (M := M) gBase 0 3 _ _ α _ _ b
  have hcov₁ := rhs_cov_raw_eq (I := I) (M := M)
    gBase (gSeq k₁) α hb_source Kdx
  have hcov₂ := rhs_cov_raw_eq (I := I) (M := M)
    gBase (gSeq k₂) α hb_source Kdx
  have hlower_eq := lowerTerm_sub (I := I) (M := M) gBase 0 2
    (deTurckRHSSectionBackground (I := I) gBase (gSeq k₁))
    (deTurckRHSSectionBackground (I := I) gBase (gSeq k₂)) α d
    (fun _ : Fin 0 => (0 : Fin (Module.finrank ℝ E))) Jdx y
  have hcov :
      tensorChartComponentRaw (I := I) (M := M) gBase 0 3
          (covGrad (I := I) (M := M) gBase 0 2
            (deTurckRHSSectionBackground (I := I) gBase (gSeq k₁) -
              deTurckRHSSectionBackground (I := I) gBase (gSeq k₂))) α
          (fun _ : Fin 0 => (0 : Fin (Module.finrank ℝ E))) Kdx b =
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
            (chartDeTurckRHSComp (I := I) gBase (gSeq k₁) α (Jdx 0) (Jdx 1))
              (extChartAt I α b) -
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
            (chartDeTurckRHSComp (I := I) gBase (gSeq k₂) α (Jdx 0) (Jdx 1))
              (extChartAt I α b)) +
        covDerivLowerOrderTerm (I := I) (M := M) gBase 0 2
          (deTurckRHSSectionBackground (I := I) gBase (gSeq k₁) -
            deTurckRHSSectionBackground (I := I) gBase (gSeq k₂)) α d
          (fun _ : Fin 0 => (0 : Fin (Module.finrank ℝ E))) Jdx y := by
    rw [hrawcov, hcov₁, hcov₂, hlower_eq]
    dsimp [d, Jdx, y]
    ring
  have hderiv :
      |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
          (chartDeTurckRHSComp (I := I) gBase (gSeq k₁) α (Jdx 0) (Jdx 1))
            (extChartAt I α b) -
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
          (chartDeTurckRHSComp (I := I) gBase (gSeq k₂) α (Jdx 0) (Jdx 1))
            (extChartAt I α b)| ≤ D.rhsD1Lip * (CjetAll * A) :=
    (hD.rhs_d1_lipschitz α hα k₁ k₂ b hb d (Jdx 0) (Jdx 1)).trans
      (mul_le_mul_of_nonneg_left hjetAll hD.rhsD1Lip_pos.le)
  rw [hcov]
  calc
    |(DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
          (chartDeTurckRHSComp (I := I) gBase (gSeq k₁) α (Jdx 0) (Jdx 1))
            (extChartAt I α b) -
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
          (chartDeTurckRHSComp (I := I) gBase (gSeq k₂) α (Jdx 0) (Jdx 1))
            (extChartAt I α b)) +
      covDerivLowerOrderTerm (I := I) (M := M) gBase 0 2
        (deTurckRHSSectionBackground (I := I) gBase (gSeq k₁) -
          deTurckRHSSectionBackground (I := I) gBase (gSeq k₂)) α d
        (fun _ : Fin 0 => (0 : Fin (Module.finrank ℝ E))) Jdx y|
        ≤ |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
              (chartDeTurckRHSComp (I := I) gBase (gSeq k₁) α (Jdx 0) (Jdx 1))
                (extChartAt I α b) -
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
              (chartDeTurckRHSComp (I := I) gBase (gSeq k₂) α (Jdx 0) (Jdx 1))
                (extChartAt I α b)| +
          |covDerivLowerOrderTerm (I := I) (M := M) gBase 0 2
            (deTurckRHSSectionBackground (I := I) gBase (gSeq k₁) -
              deTurckRHSSectionBackground (I := I) gBase (gSeq k₂)) α d
            (fun _ : Fin 0 => (0 : Fin (Module.finrank ℝ E))) Jdx y| :=
      abs_add_le _ _
    _ ≤ D.rhsD1Lip * (CjetAll * A) + L * A := add_le_add hderiv hlower
    _ = B * ∑ i ∈ Finset.range 4,
          Real.sqrt (riemannianFiberNormSq (I := I) (M := M)
            gBase 0 (2 + i) b
            ((iteratedCovGrad (I := I) gBase 0 2 i
              (metricCcTensor (I := I) (M := M) gBase (gSeq k₁) -
                metricCcTensor (I := I) (M := M) gBase (gSeq k₂))).toSection b)) := by
      rw [hA_def]
      dsimp [B]
      ring

theorem rhs_h0_lip {ι : Type*}
    (gBase : SmoothRiemannianMetric I M)
    (gSeq : ι → SmoothRiemannianMetric I M) (D : LowRegularityCoefficientBounds)
    (hD : HasLowRegularityCoefficientBounds (I := I) gBase gSeq D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k₁ k₂ : ι,
      ‖ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ)
        (deTurckRHSSectionBackground (I := I) gBase (gSeq k₁) -
          deTurckRHSSectionBackground (I := I) gBase (gSeq k₂))‖ ≤
        C * ‖ccTensorToHs (I := I) (M := M) gBase 2 (2 : ℝ)
          (metricCcTensor (I := I) (M := M) gBase (gSeq k₁) -
            metricCcTensor (I := I) (M := M) gBase (gSeq k₂))‖ := by
  classical
  obtain ⟨B₀, hB₀, hraw₀⟩ := rhs_raw_lip (I := I) (M := M) gBase gSeq D hD
  obtain ⟨C₀, hC₀, hL2₀⟩ := l2_le_of_raw_sum
    (I := I) (M := M) gBase 2 3 (fun i => 2 + i) B₀ hB₀
  obtain ⟨Csp, hCsp, hsp⟩ := hs_le_jet (I := I) (M := M) gBase 2 0
  obtain ⟨Cin, hCin, hin⟩ := hsJet_le (I := I) (M := M) gBase 2 2
  refine ⟨Csp * C₀ * Cin, mul_nonneg (mul_nonneg hCsp hC₀) hCin, ?_⟩
  intro k₁ k₂
  let U : SmoothCcTensor gBase 0 2 :=
    metricCcTensor (I := I) (M := M) gBase (gSeq k₁) -
      metricCcTensor (I := I) (M := M) gBase (gSeq k₂)
  let S : SmoothCcTensor gBase 0 2 :=
    deTurckRHSSectionBackground (I := I) gBase (gSeq k₁) -
      deTurckRHSSectionBackground (I := I) gBase (gSeq k₂)
  let T : ∀ i : ℕ, SmoothCcTensor gBase 0 (2 + i) := fun i =>
    iteratedCovGrad (I := I) gBase 0 2 i U
  have hS : ‖S‖ ≤ C₀ * ∑ i ∈ Finset.range 3, ‖T i‖ := by
    apply hL2₀ T S
    intro α hα b hb Idx Jdx
    simpa only [S, U, T] using hraw₀ α hα k₁ k₂ b hb Idx Jdx
  have hout : ‖ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ) S‖ ≤
      Csp * ‖S‖ := by
    have hsp' := hsp S
    have hcast : ((0 : ℕ) : ℝ) = (0 : ℝ) := by norm_num
    rw [hcast] at hsp'
    simpa only [Finset.sum_range_one, iteratedCovGrad_zero, Nat.zero_add] using hsp'
  have hinput : ∑ i ∈ Finset.range 3, ‖T i‖ ≤
      Cin * ‖ccTensorToHs (I := I) (M := M) gBase 2 (2 : ℝ) U‖ := by
    have hinput' := hin U
    norm_num at hinput' ⊢
    exact hinput'
  change ‖ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ) S‖ ≤
    (Csp * C₀ * Cin) *
      ‖ccTensorToHs (I := I) (M := M) gBase 2 (2 : ℝ) U‖
  calc
    ‖ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ) S‖
        ≤ Csp * ‖S‖ := hout
    _ ≤ Csp * (C₀ * ∑ i ∈ Finset.range 3, ‖T i‖) :=
      mul_le_mul_of_nonneg_left hS hCsp
    _ ≤ Csp * (C₀ *
          (Cin * ‖ccTensorToHs (I := I) (M := M) gBase 2 (2 : ℝ) U‖)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hinput hC₀) hCsp
    _ = (Csp * C₀ * Cin) *
          ‖ccTensorToHs (I := I) (M := M) gBase 2 (2 : ℝ) U‖ := by ring

theorem deTurck_rhs_sobolev_one_uniform_bound {ι : Type*}
    (gBase : SmoothRiemannianMetric I M)
    (gSeq : ι → SmoothRiemannianMetric I M) (D : LowRegularityCoefficientBounds)
    (hD : HasLowRegularityCoefficientBounds (I := I) gBase gSeq D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ι,
      ‖ccTensorToHs (I := I) (M := M) gBase 2 (1 : ℝ)
        (deTurckRHSSectionBackground (I := I) gBase (gSeq k))‖ ≤ C := by
  classical
  let S : ι → SmoothCcTensor gBase 0 2 := fun k =>
    deTurckRHSSectionBackground (I := I) gBase (gSeq k)
  have hraw0 : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ Idx : Fin 0 → Fin (Module.finrank ℝ E),
          ∀ Jdx : Fin 2 → Fin (Module.finrank ℝ E),
            |tensorChartComponentRaw (I := I) (M := M)
              gBase 0 2 (S k) α Idx Jdx b| ≤ D.rhsBound := by
    intro α hα k b hb Idx Jdx
    have hb_source : b ∈ (extChartAt I α).source := by
      rw [extChartAt_source]
      exact chartAtlasPOU_isSubordinate I M α hb
    have hb_good : b ∈ chartLeviCivitaGoodSet (I := I) α :=
      (mem_chartLeviCivitaGoodSet_iff_mem_extChartAt_source
        (I := I) α b).2 hb_source
    rw [show S k = deTurckRHSSectionBackground (I := I) gBase (gSeq k) from rfl,
      rhs_raw_eq (I := I) (M := M) gBase (gSeq k) α hb_good]
    exact hD.rhs_bound α hα k b hb (Jdx 0) (Jdx 1)
  obtain ⟨C₀, hC₀, hL2₀⟩ := exists_uniform_l2_bound_of_raw_component_bound
    (I := I) (M := M) gBase 0 2 S D.rhsBound hD.rhsBound_pos.le hraw0
  choose Cα hCα hCα_bd using fun α : M =>
    exists_lowerOrderCoeff_uniform_boundR
      (I := I) (M := M) gBase 0 2 α 0
  let CΓ : ℝ := ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M), Cα α
  have hCΓ : 0 ≤ CΓ := by
    dsimp [CΓ]
    exact Finset.sum_nonneg fun α _ => hCα α
  have hcoeff : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ m : Fin (Module.finrank ℝ E),
        ∀ Idx : Fin 0 → Fin (Module.finrank ℝ E),
          ∀ Jdx : Fin 2 → Fin (Module.finrank ℝ E),
            ∀ p : (Fin 0 → Fin (Module.finrank ℝ E)) ×
                (Fin 2 → Fin (Module.finrank ℝ E)),
              ∀ y ∈ chartImagePOUTsupport (I := I) (M := M) α,
                |covDerivLowerOrderCoeff (I := I) (M := M)
                  gBase 0 2 α m Idx p.1 Jdx p.2 y| ≤ CΓ := by
    intro α hα m Idx Jdx p y hy
    have h := hCα_bd α m Idx Jdx p 0 (by omega) y hy
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    refine h.trans ?_
    exact Finset.single_le_sum (f := Cα)
      (fun β _ => hCα β) hα
  let L : ℝ :=
    ∑ _p : (Fin 0 → Fin (Module.finrank ℝ E)) ×
        (Fin 2 → Fin (Module.finrank ℝ E)), CΓ * D.rhsBound
  have hL : 0 ≤ L := by
    dsimp [L]
    exact Finset.sum_nonneg fun _ _ =>
      mul_nonneg hCΓ hD.rhsBound_pos.le
  let B₁ : ℝ := D.rhsD1Bound + L
  have hB₁ : 0 ≤ B₁ := by
    dsimp [B₁]
    exact add_nonneg hD.rhsD1Bound_pos.le hL
  have hlower : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ m : Fin (Module.finrank ℝ E),
          ∀ Jdx : Fin 2 → Fin (Module.finrank ℝ E),
            |covDerivLowerOrderTerm (I := I) (M := M) gBase 0 2
              (S k) α m (fun _ : Fin 0 => (0 : Fin (Module.finrank ℝ E))) Jdx
              (toEuclidean (E := E) (extChartAt I α b))| ≤ L := by
    intro α hα k b hb m Jdx
    have hb_source : b ∈ (extChartAt I α).source := by
      rw [extChartAt_source]
      exact chartAtlasPOU_isSubordinate I M α hb
    have hround :
        (extChartAt I α).symm
          ((toEuclidean (E := E)).symm
            (toEuclidean (E := E) (extChartAt I α b))) = b := by
      simpa using (extChartAt I α).left_inv hb_source
    have hyK : toEuclidean (E := E) (extChartAt I α b) ∈
        chartImagePOUTsupport (I := I) (M := M) α :=
      ⟨extChartAt I α b, ⟨b, hb, rfl⟩, rfl⟩
    have hsum :
        (∑ p : (Fin 0 → Fin (Module.finrank ℝ E)) ×
            (Fin 2 → Fin (Module.finrank ℝ E)),
          |covDerivLowerOrderCoeff (I := I) (M := M) gBase 0 2 α m
              (fun _ : Fin 0 => (0 : Fin (Module.finrank ℝ E))) p.1 Jdx p.2
              (toEuclidean (E := E) (extChartAt I α b)) *
            tensorChartComponentRaw (I := I) (M := M) gBase 0 2 (S k) α p.1 p.2
              ((extChartAt I α).symm
                ((toEuclidean (E := E)).symm
                  (toEuclidean (E := E) (extChartAt I α b))))|) ≤
          ∑ _p : (Fin 0 → Fin (Module.finrank ℝ E)) ×
            (Fin 2 → Fin (Module.finrank ℝ E)), CΓ * D.rhsBound := by
      exact Finset.sum_le_sum fun p _ => by
        rw [abs_mul, hround]
        exact mul_le_mul (hcoeff α hα m _ Jdx p _ hyK)
          (hraw0 α hα k b hb p.1 p.2) (abs_nonneg _) hCΓ
    rw [covDerivLowerOrderTerm_def]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (hsum.trans_eq rfl)
  have hraw1 : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ Idx : Fin 0 → Fin (Module.finrank ℝ E),
          ∀ Kdx : Fin 3 → Fin (Module.finrank ℝ E),
            |tensorChartComponentRaw (I := I) (M := M) gBase 0 3
              (covGrad (I := I) (M := M) gBase 0 2 (S k))
              α Idx Kdx b| ≤ B₁ := by
    intro α hα k b hb Idx Kdx
    have hIdx : Idx = fun _ : Fin 0 => (0 : Fin (Module.finrank ℝ E)) :=
      Subsingleton.elim _ _
    subst Idx
    let d : Fin (Module.finrank ℝ E) := Kdx 0
    let Jdx : Fin 2 → Fin (Module.finrank ℝ E) := Matrix.vecTail Kdx
    let y : EuclN := toEuclidean (E := E) (extChartAt I α b)
    have hb_source : b ∈ (extChartAt I α).source := by
      rw [extChartAt_source]
      exact chartAtlasPOU_isSubordinate I M α hb
    have hy : y ∈ chartTargetEuclid (I := I) (M := M) α :=
      ⟨extChartAt I α b, (extChartAt I α).map_source hb_source, rfl⟩
    have hround :
        (extChartAt I α).symm ((toEuclidean (E := E)).symm y) = b := by
      dsimp [y]
      simpa using (extChartAt I α).left_inv hb_source
    have hcons : (Fin.cons d Jdx : Fin 3 → Fin (Module.finrank ℝ E)) = Kdx := by
      exact Fin.cons_self_tail Kdx
    have hinv := euclidPartial_chartPushedRaw_eq_covGrad_sub_lowerOrder
      (I := I) (M := M) gBase 2 (S k) α d Jdx hy
    rw [hcons, hround] at hinv
    have hderiv := rhs_partial_eq
      (I := I) (M := M) gBase (gSeq k) α d Jdx hy
    have hyround : (toEuclidean (E := E)).symm y = extChartAt I α b := by
      dsimp [y]
      simp
    rw [hyround] at hderiv
    rw [hderiv] at hinv
    have hcov :
        tensorChartComponentRaw (I := I) (M := M) gBase 0 3
            (covGrad (I := I) (M := M) gBase 0 2 (S k)) α
            (fun _ : Fin 0 => (0 : Fin (Module.finrank ℝ E))) Kdx b =
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
              (chartDeTurckRHSComp (I := I) gBase (gSeq k) α
                (Jdx 0) (Jdx 1)) (extChartAt I α b) +
            covDerivLowerOrderTerm (I := I) (M := M) gBase 0 2
              (S k) α d (fun _ : Fin 0 => (0 : Fin (Module.finrank ℝ E))) Jdx y := by
      linarith
    rw [hcov]
    calc
      |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
            (chartDeTurckRHSComp (I := I) gBase (gSeq k) α
              (Jdx 0) (Jdx 1)) (extChartAt I α b) +
          covDerivLowerOrderTerm (I := I) (M := M) gBase 0 2
            (S k) α d (fun _ : Fin 0 => (0 : Fin (Module.finrank ℝ E))) Jdx y|
          ≤ |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
              (chartDeTurckRHSComp (I := I) gBase (gSeq k) α
                (Jdx 0) (Jdx 1)) (extChartAt I α b)| +
            |covDerivLowerOrderTerm (I := I) (M := M) gBase 0 2
              (S k) α d (fun _ : Fin 0 => (0 : Fin (Module.finrank ℝ E))) Jdx y| :=
            abs_add_le _ _
      _ ≤ D.rhsD1Bound + L := add_le_add
        (hD.rhs_d1_bound α hα k b hb d (Jdx 0) (Jdx 1))
        (by simpa [y] using hlower α hα k b hb d Jdx)
      _ = B₁ := rfl
  obtain ⟨C₁, hC₁, hL2₁⟩ := exists_uniform_l2_bound_of_raw_component_bound
    (I := I) (M := M) gBase 0 3
    (fun k => covGrad (I := I) (M := M) gBase 0 2 (S k))
    B₁ hB₁ hraw1
  obtain ⟨Csp, hCsp, hsp⟩ := hs_le_jet (I := I) (M := M) gBase 2 1
  refine ⟨Csp * (C₀ + C₁), mul_nonneg hCsp (add_nonneg hC₀ hC₁), fun k => ?_⟩
  have hsum : ∑ j ∈ Finset.range (1 + 1),
        ‖iteratedCovGrad (I := I) gBase 0 2 j (S k)‖ =
      ‖S k‖ + ‖covGrad (I := I) (M := M) gBase 0 2 (S k)‖ := by
    rw [show (1 + 1) = 2 by omega, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [iteratedCovGrad_zero, iteratedCovGrad_succ, Nat.add_zero]
  calc
    ‖ccTensorToHs (I := I) (M := M) gBase 2 (1 : ℝ) (S k)‖
        ≤ Csp * ∑ j ∈ Finset.range (1 + 1),
            ‖iteratedCovGrad (I := I) gBase 0 2 j (S k)‖ := by
              have hcast : (1 : ℝ) = ((1 : ℕ) : ℝ) := by norm_num
              rw [hcast]
              exact hsp (S k)
    _ = Csp * (‖S k‖ + ‖covGrad (I := I) (M := M) gBase 0 2 (S k)‖) := by
      rw [hsum]
    _ ≤ Csp * (C₀ + C₁) :=
      mul_le_mul_of_nonneg_left (add_le_add (hL2₀ k) (hL2₁ k)) hCsp

theorem rhs_h1_lip {ι : Type*}
    (gBase : SmoothRiemannianMetric I M)
    (gSeq : ι → SmoothRiemannianMetric I M) (D : LowRegularityCoefficientBounds)
    (hD : HasLowRegularityCoefficientBounds (I := I) gBase gSeq D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k₁ k₂ : ι,
      ‖ccTensorToHs (I := I) (M := M) gBase 2 (1 : ℝ)
        (deTurckRHSSectionBackground (I := I) gBase (gSeq k₁) -
          deTurckRHSSectionBackground (I := I) gBase (gSeq k₂))‖ ≤
        C * ‖ccTensorToHs (I := I) (M := M) gBase 2 (3 : ℝ)
          (metricCcTensor (I := I) (M := M) gBase (gSeq k₁) -
            metricCcTensor (I := I) (M := M) gBase (gSeq k₂))‖ := by
  classical
  obtain ⟨B₀, hB₀, hraw₀⟩ := rhs_raw_lip (I := I) (M := M) gBase gSeq D hD
  obtain ⟨B₁, hB₁, hraw₁⟩ := rhs_cov_lip (I := I) (M := M) gBase gSeq D hD
  obtain ⟨C₀, hC₀, hL2₀⟩ := l2_le_of_raw_sum
    (I := I) (M := M) gBase 2 3 (fun i => 2 + i) B₀ hB₀
  obtain ⟨C₁, hC₁, hL2₁⟩ := l2_le_of_raw_sum
    (I := I) (M := M) gBase 3 4 (fun i => 2 + i) B₁ hB₁
  obtain ⟨Csp, hCsp, hsp⟩ := hs_le_jet (I := I) (M := M) gBase 2 1
  obtain ⟨Cin, hCin, hin⟩ := hsJet_le (I := I) (M := M) gBase 2 3
  refine ⟨Csp * (C₀ + C₁) * Cin,
    mul_nonneg (mul_nonneg hCsp (add_nonneg hC₀ hC₁)) hCin, ?_⟩
  intro k₁ k₂
  let U : SmoothCcTensor gBase 0 2 :=
    metricCcTensor (I := I) (M := M) gBase (gSeq k₁) -
      metricCcTensor (I := I) (M := M) gBase (gSeq k₂)
  let S : SmoothCcTensor gBase 0 2 :=
    deTurckRHSSectionBackground (I := I) gBase (gSeq k₁) -
      deTurckRHSSectionBackground (I := I) gBase (gSeq k₂)
  let T : ∀ i : ℕ, SmoothCcTensor gBase 0 (2 + i) := fun i =>
    iteratedCovGrad (I := I) gBase 0 2 i U
  have hS₀ : ‖S‖ ≤ C₀ * ∑ i ∈ Finset.range 3, ‖T i‖ := by
    apply hL2₀ T S
    intro α hα b hb Idx Jdx
    simpa only [S, U, T] using hraw₀ α hα k₁ k₂ b hb Idx Jdx
  have hS₁ : ‖covGrad (I := I) (M := M) gBase 0 2 S‖ ≤
      C₁ * ∑ i ∈ Finset.range 4, ‖T i‖ := by
    apply hL2₁ T (covGrad (I := I) (M := M) gBase 0 2 S)
    intro α hα b hb Idx Kdx
    simpa only [S, U, T] using hraw₁ α hα k₁ k₂ b hb Idx Kdx
  have hsum : ∑ j ∈ Finset.range (1 + 1),
        ‖iteratedCovGrad (I := I) gBase 0 2 j S‖ =
      ‖S‖ + ‖covGrad (I := I) (M := M) gBase 0 2 S‖ := by
    rw [show (1 + 1) = 2 by omega, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [iteratedCovGrad_zero, iteratedCovGrad_succ, Nat.add_zero]
  have hT34 : (∑ i ∈ Finset.range 3, ‖T i‖) ≤
      ∑ i ∈ Finset.range 4, ‖T i‖ := by
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.mpr (by omega)) ?_
    intro i _ _
    exact norm_nonneg (T i)
  have hS₀' : ‖S‖ ≤ C₀ * ∑ i ∈ Finset.range 4, ‖T i‖ :=
    hS₀.trans (mul_le_mul_of_nonneg_left hT34 hC₀)
  have hout :
      ‖ccTensorToHs (I := I) (M := M) gBase 2 (1 : ℝ) S‖ ≤
        Csp * (‖S‖ + ‖covGrad (I := I) (M := M) gBase 0 2 S‖) := by
    calc
      ‖ccTensorToHs (I := I) (M := M) gBase 2 (1 : ℝ) S‖
          ≤ Csp * ∑ j ∈ Finset.range (1 + 1),
              ‖iteratedCovGrad (I := I) gBase 0 2 j S‖ := by
        have hcast : (1 : ℝ) = ((1 : ℕ) : ℝ) := by norm_num
        rw [hcast]
        exact hsp S
      _ = Csp * (‖S‖ + ‖covGrad (I := I) (M := M) gBase 0 2 S‖) := by
        rw [hsum]
  have hpair :
      ‖S‖ + ‖covGrad (I := I) (M := M) gBase 0 2 S‖ ≤
        (C₀ + C₁) * ∑ i ∈ Finset.range 4, ‖T i‖ := by
    calc
      ‖S‖ + ‖covGrad (I := I) (M := M) gBase 0 2 S‖
          ≤ C₀ * ∑ i ∈ Finset.range 4, ‖T i‖ +
              C₁ * ∑ i ∈ Finset.range 4, ‖T i‖ := add_le_add hS₀' hS₁
      _ = (C₀ + C₁) * ∑ i ∈ Finset.range 4, ‖T i‖ := by ring
  have hinput : ∑ i ∈ Finset.range 4, ‖T i‖ ≤
      Cin * ‖ccTensorToHs (I := I) (M := M) gBase 2 (3 : ℝ) U‖ := by
    have hinput' := hin U
    norm_num at hinput' ⊢
    exact hinput'
  change ‖ccTensorToHs (I := I) (M := M) gBase 2 (1 : ℝ) S‖ ≤
    (Csp * (C₀ + C₁) * Cin) *
      ‖ccTensorToHs (I := I) (M := M) gBase 2 (3 : ℝ) U‖
  calc
    ‖ccTensorToHs (I := I) (M := M) gBase 2 (1 : ℝ) S‖
        ≤ Csp * (‖S‖ + ‖covGrad (I := I) (M := M) gBase 0 2 S‖) := hout
    _ ≤ Csp * ((C₀ + C₁) * ∑ i ∈ Finset.range 4, ‖T i‖) :=
      mul_le_mul_of_nonneg_left hpair hCsp
    _ ≤ Csp * ((C₀ + C₁) *
          (Cin * ‖ccTensorToHs (I := I) (M := M) gBase 2 (3 : ℝ) U‖)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hinput (add_nonneg hC₀ hC₁)) hCsp
    _ = (Csp * (C₀ + C₁) * Cin) *
          ‖ccTensorToHs (I := I) (M := M) gBase 2 (3 : ℝ) U‖ := by ring

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Forcing/FirstOrderBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Remainder/ForcingFirstOrderBounds.lean ======
section


open DifferentialGeometry.TensorMetric
  (riemannianFiberNormSq)
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Analysis.Spectral
    DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients
    DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.PDE.RicciFlow


open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

theorem rem_h0_lip {ι : Type*}
    (gBase : SmoothRiemannianMetric I M)
    (gSeq : ι → SmoothRiemannianMetric I M) (D : LowRegularityCoefficientBounds)
    (hD : HasLowRegularityCoefficientBounds (I := I) gBase gSeq D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k₁ k₂ : ι,
      ‖ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ)
        ((deTurckRHSSectionBackground (I := I) gBase (gSeq k₁) -
            deTurckRHSSectionBackground (I := I) gBase (gSeq k₂)) -
          rawTensorConnLapSmooth (I := I) gBase 0 2
            (metricCcTensor (I := I) (M := M) gBase (gSeq k₁) -
              metricCcTensor (I := I) (M := M) gBase (gSeq k₂)))‖ ≤
        C * ‖ccTensorToHs (I := I) (M := M) gBase 2 (2 : ℝ)
          (metricCcTensor (I := I) (M := M) gBase (gSeq k₁) -
            metricCcTensor (I := I) (M := M) gBase (gSeq k₂))‖ := by
  obtain ⟨Crhs, hCrhs, hrhs⟩ := rhs_h0_lip (I := I) (M := M) gBase gSeq D hD
  refine ⟨Crhs + 1, add_nonneg hCrhs zero_le_one, ?_⟩
  intro k₁ k₂
  let U : SmoothCcTensor gBase 0 2 :=
    metricCcTensor (I := I) (M := M) gBase (gSeq k₁) -
      metricCcTensor (I := I) (M := M) gBase (gSeq k₂)
  let S : SmoothCcTensor gBase 0 2 :=
    deTurckRHSSectionBackground (I := I) gBase (gSeq k₁) -
      deTurckRHSSectionBackground (I := I) gBase (gSeq k₂)
  have hrhs' : ‖ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ) S‖ ≤
      Crhs * ‖ccTensorToHs (I := I) (M := M) gBase 2 (2 : ℝ) U‖ := by
    simpa only [S, U] using hrhs k₁ k₂
  have hlap := smoothCcToTensorHs_rawTensorConnLapSmooth_le
    (I := I) (M := M) gBase (0 : ℝ) U
  change ‖ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ)
      (rawTensorConnLapSmooth (I := I) gBase 0 2 U)‖ ≤
    ‖ccTensorToHs (I := I) (M := M) gBase 2 ((0 : ℝ) + 2) U‖ at hlap
  have hlap' : ‖ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ)
        (rawTensorConnLapSmooth (I := I) gBase 0 2 U)‖ ≤
      ‖ccTensorToHs (I := I) (M := M) gBase 2 (2 : ℝ) U‖ := by
    have h02 : (0 : ℝ) + 2 = 2 := by norm_num
    rw [h02] at hlap
    exact hlap
  change ‖ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ)
      (S - rawTensorConnLapSmooth (I := I) gBase 0 2 U)‖ ≤
    (Crhs + 1) * ‖ccTensorToHs (I := I) (M := M) gBase 2 (2 : ℝ) U‖
  have hsub : ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ)
        (S - rawTensorConnLapSmooth (I := I) gBase 0 2 U) =
      ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ) S -
        ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ)
          (rawTensorConnLapSmooth (I := I) gBase 0 2 U) := by
    have hneg : ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ)
          (-rawTensorConnLapSmooth (I := I) gBase 0 2 U) =
        -ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ)
          (rawTensorConnLapSmooth (I := I) gBase 0 2 U) := by
      rw [show -rawTensorConnLapSmooth (I := I) gBase 0 2 U =
          (-1 : ℝ) • rawTensorConnLapSmooth (I := I) gBase 0 2 U by simp,
        ccTensorToHs_smul]
      simp
    rw [sub_eq_add_neg, ccTensorToHs_add, hneg]
    rfl
  rw [hsub]
  calc
    ‖ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ) S -
        ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ)
          (rawTensorConnLapSmooth (I := I) gBase 0 2 U)‖
        ≤ ‖ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ) S‖ +
          ‖ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ)
            (rawTensorConnLapSmooth (I := I) gBase 0 2 U)‖ := norm_sub_le _ _
    _ ≤ Crhs * ‖ccTensorToHs (I := I) (M := M) gBase 2 (2 : ℝ) U‖ +
          ‖ccTensorToHs (I := I) (M := M) gBase 2 (2 : ℝ) U‖ :=
      add_le_add hrhs' hlap'
    _ = (Crhs + 1) *
          ‖ccTensorToHs (I := I) (M := M) gBase 2 (2 : ℝ) U‖ := by ring

theorem rem_h1_of_bounds
    (hDim : Module.finrank ℝ E = 3)
    (g₀ g_bg : SmoothRiemannianMetric I M) :
    ∃ ρ Ctop Clow Ccoef : ℝ,
      0 < ρ ∧ 0 ≤ Ctop ∧ 0 ≤ Clow ∧ 0 ≤ Ccoef ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        (_hTsymm : ∀ (x : M) (v w : TangentSpace I x),
          smoothCcTensorBilinForm (I := I) g₀ T x v w =
            smoothCcTensorBilinForm (I := I) g₀ T x w v)
        (_hT'symm : ∀ (x : M) (v w : TangentSpace I x),
          smoothCcTensorBilinForm (I := I) g₀ T' x v w =
            smoothCcTensorBilinForm (I := I) g₀ T' x w v)
        {δ : ℝ} (hδ_lt : δ < 1)
        (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (hδ'_lt : δ' < 1)
        (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ T') δ')
        {R : ℝ} (_hR : 0 ≤ R) (_hRρ : R ≤ ρ)
        (_hT : ‖ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) T‖ ≤ R)
        (_hT' : ‖ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) T'‖ ≤ R)
        (B₀ B₀' B₁ : ℝ) (_hB₀ : 0 ≤ B₀) (_hB₀' : 0 ≤ B₀') (_hB₁ : 0 ≤ B₁)
        (_hΦ₀ : ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x
            ((ricciDeTurckRemainderZeroOrderPathIntegral (I := I) (M := M) g₀ g_bg T T'
              hδ_lt hδ hδ'_lt hδ').toSection x) ≤ B₀ ^ 2)
        (_hΦ₀' : ‖covGrad (I := I) (M := M) g₀ 2 2
          (ricciDeTurckRemainderZeroOrderPathIntegral (I := I) (M := M) g₀ g_bg T T'
            hδ_lt hδ hδ'_lt hδ')‖ ≤ B₀')
        (_hΦ₁ : ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ 3 2 x
            ((ricciDeTurckRemainderFirstOrderPathIntegral (I := I) (M := M) g₀ g_bg T T'
              hδ_lt hδ hδ'_lt hδ').toSection x) ≤ B₁ ^ 2)
        (_hΦ₁' : (∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g₀ 3 2 j
            (ricciDeTurckRemainderFirstOrderPathIntegral (I := I) (M := M) g₀ g_bg T T'
              hδ_lt hδ hδ'_lt hδ')‖ ^ 2) ≤ B₁ ^ 2),
        ‖ccTensorToHs (I := I) (M := M) g₀ 2 (1 : ℝ)
          ((deTurckRHSAtMetricPerturbation (I := I) g₀ g_bg T
                hδ_lt hδ -
              deTurckRHSAtMetricPerturbation (I := I) g₀ g_bg T'
                hδ'_lt hδ') -
            rawTensorConnLapSmooth (I := I) g₀ 0 2 (T - T'))‖ ≤
          Ctop * R * ‖ccTensorToHs (I := I) (M := M) g₀ 2 (3 : ℝ) (T - T')‖ +
            (Clow + Ccoef * (B₀ + B₀' + B₁)) *
              ‖ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) (T - T')‖ := by
  obtain ⟨ρ, Ctop, Clow, hρ, hCtop, hClow, htop⟩ :=
    top_path_ball_h1 (I := I) (M := M) hDim g₀
  obtain ⟨Ccoef, hCcoef, hlower⟩ := lower_coeff_h1 (I := I) (M := M) hDim g₀
  refine ⟨ρ, Ctop, Clow, Ccoef, hρ, hCtop, hClow, hCcoef, ?_⟩
  intro T T' hTsymm hT'symm δ hδ_lt hδ δ' hδ'_lt hδ' R hR hRρ hT hT'
    B₀ B₀' B₁ hB₀ hB₀' hB₁ hΦ₀ hΦ₀' hΦ₁ hΦ₁'
  let U : SmoothCcTensor g₀ 0 2 := T - T'
  let Φ₀ : SmoothCcTensor g₀ 2 2 :=
    ricciDeTurckRemainderZeroOrderPathIntegral (I := I) (M := M) g₀ g_bg T T' hδ_lt hδ hδ'_lt hδ'
  let Φ₁ : SmoothCcTensor g₀ 3 2 :=
    ricciDeTurckRemainderFirstOrderPathIntegral (I := I) (M := M) g₀ g_bg T T' hδ_lt hδ hδ'_lt hδ'
  let Φ₂ : SmoothCcTensor g₀ 4 2 :=
    rhsTopPathIntegral (I := I) (M := M) g₀ T T' hδ_lt hδ hδ'_lt hδ'
  have hpath :
      deTurckRHSAtMetricPerturbation (I := I) g₀ g_bg T hδ_lt hδ -
          deTurckRHSAtMetricPerturbation (I := I) g₀ g_bg T' hδ'_lt hδ' =
        operatorFieldApply (I := I) (M := M) g₀ 2 2 Φ₀
            (iteratedCovGrad (I := I) g₀ 0 2 0 U) +
          operatorFieldApply (I := I) (M := M) g₀ 3 2 Φ₁
            (iteratedCovGrad (I := I) g₀ 0 2 1 U) +
          operatorFieldApply (I := I) (M := M) g₀ 4 2 Φ₂
            (iteratedCovGrad (I := I) g₀ 0 2 2 U) := by
    simpa only [U, Φ₀, Φ₁, Φ₂] using
      de_turck_rhs_at_metric_perturbation_sub_eq_path_integrals (I := I) (M := M) g₀ g_bg T T'
        hTsymm hT'symm hδ_lt hδ hδ'_lt hδ'
  have hiter₀ : iteratedCovGrad (I := I) g₀ 0 2 0 U = U := by
    rw [iteratedCovGrad_zero]
  have hiter₁ : iteratedCovGrad (I := I) g₀ 0 2 1 U =
      covGrad (I := I) (M := M) g₀ 0 2 U := by
    rw [iteratedCovGrad_succ, iteratedCovGrad_zero]
  rw [hiter₀, hiter₁] at hpath
  have hlower' :
      ‖ccTensorToHs (I := I) (M := M) g₀ 2 (1 : ℝ)
        (operatorFieldApply (I := I) (M := M) g₀ 2 2 Φ₀ U +
          operatorFieldApply (I := I) (M := M) g₀ 3 2 Φ₁
            (covGrad (I := I) (M := M) g₀ 0 2 U))‖ ≤
        Ccoef * (B₀ + B₀' + B₁) *
          ‖ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) U‖ := by
    apply hlower Φ₀ Φ₁ U B₀ B₀' B₁ hB₀ hB₀' hB₁
    · simpa only [Φ₀] using hΦ₀
    · simpa only [Φ₀] using hΦ₀'
    · simpa only [Φ₁] using hΦ₁
    · simpa only [Φ₁] using hΦ₁'
  have htop' :
      ‖ccTensorToHs (I := I) (M := M) g₀ 2 (1 : ℝ)
        (operatorFieldApply (I := I) (M := M) g₀ 4 2 Φ₂
            (iteratedCovGrad (I := I) g₀ 0 2 2 U) -
          rawTensorConnLapSmooth (I := I) g₀ 0 2 U)‖ ≤
        Ctop * R * ‖ccTensorToHs (I := I) (M := M) g₀ 2 (3 : ℝ) U‖ +
          Clow * ‖ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) U‖ := by
    simpa only [U, Φ₂] using
      htop T T' hδ_lt hδ hδ'_lt hδ' hR hRρ hT hT' U
  rw [hpath]
  let Slow : SmoothCcTensor g₀ 0 2 :=
    operatorFieldApply (I := I) (M := M) g₀ 2 2 Φ₀ U +
      operatorFieldApply (I := I) (M := M) g₀ 3 2 Φ₁
        (covGrad (I := I) (M := M) g₀ 0 2 U)
  let Stop : SmoothCcTensor g₀ 0 2 :=
    operatorFieldApply (I := I) (M := M) g₀ 4 2 Φ₂
        (iteratedCovGrad (I := I) g₀ 0 2 2 U) -
      rawTensorConnLapSmooth (I := I) g₀ 0 2 U
  have hsplit :
      (operatorFieldApply (I := I) (M := M) g₀ 2 2 Φ₀ U +
          operatorFieldApply (I := I) (M := M) g₀ 3 2 Φ₁
            (covGrad (I := I) (M := M) g₀ 0 2 U) +
        operatorFieldApply (I := I) (M := M) g₀ 4 2 Φ₂
            (iteratedCovGrad (I := I) g₀ 0 2 2 U)) -
          rawTensorConnLapSmooth (I := I) g₀ 0 2 U = Slow + Stop := by
    simp only [Slow, Stop]
    abel
  rw [hsplit, ccTensorToHs_add]
  calc
    _ ≤ ‖ccTensorToHs (I := I) (M := M) g₀ 2 (1 : ℝ) Slow‖ +
          ‖ccTensorToHs (I := I) (M := M) g₀ 2 (1 : ℝ) Stop‖ := norm_add_le _ _
    _ ≤ Ccoef * (B₀ + B₀' + B₁) *
          ‖ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) U‖ +
        (Ctop * R * ‖ccTensorToHs (I := I) (M := M) g₀ 2 (3 : ℝ) U‖ +
          Clow * ‖ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) U‖) := by
      apply add_le_add
      · simpa only [Slow] using hlower'
      · simpa only [Stop] using htop'
    _ = Ctop * R * ‖ccTensorToHs (I := I) (M := M) g₀ 2 (3 : ℝ) U‖ +
          (Clow + Ccoef * (B₀ + B₀' + B₁)) *
            ‖ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) U‖ := by ring

theorem rem_h1_of_jets
    (hDim : Module.finrank ℝ E = 3)
    (g₀ g_bg : SmoothRiemannianMetric I M) :
    ∃ ρ Ctop Clow Ccoef : ℝ,
      0 < ρ ∧ 0 ≤ Ctop ∧ 0 ≤ Clow ∧ 0 ≤ Ccoef ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        (_hTsymm : ∀ (x : M) (v w : TangentSpace I x),
          smoothCcTensorBilinForm (I := I) g₀ T x v w =
            smoothCcTensorBilinForm (I := I) g₀ T x w v)
        (_hT'symm : ∀ (x : M) (v w : TangentSpace I x),
          smoothCcTensorBilinForm (I := I) g₀ T' x v w =
            smoothCcTensorBilinForm (I := I) g₀ T' x w v)
        {δ : ℝ} (hδ_lt : δ < 1)
        (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (hδ'_lt : δ' < 1)
        (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ T') δ')
        {R : ℝ} (_hR : 0 ≤ R) (_hRρ : R ≤ ρ)
        (_hT : ‖ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) T‖ ≤ R)
        (_hT' : ‖ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) T'‖ ≤ R)
        (A₀ A₁ : ℝ) (_hA₀ : 0 ≤ A₀) (_hA₁ : 0 ≤ A₁)
        (_hΦ₀ : (∑ j ∈ Finset.range 2,
          ‖iteratedCovGrad (I := I) g₀ 2 2 j
            (ricciDeTurckRemainderZeroOrderPathIntegral (I := I) (M := M) g₀ g_bg T T'
              hδ_lt hδ hδ'_lt hδ')‖ ^ 2) ≤ A₀ ^ 2)
        (_hΦ₁ : (∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g₀ 3 2 j
            (ricciDeTurckRemainderFirstOrderPathIntegral (I := I) (M := M) g₀ g_bg T T'
              hδ_lt hδ hδ'_lt hδ')‖ ^ 2) ≤ A₁ ^ 2),
        ‖ccTensorToHs (I := I) (M := M) g₀ 2 (1 : ℝ)
          ((deTurckRHSAtMetricPerturbation (I := I) g₀ g_bg T hδ_lt hδ -
              deTurckRHSAtMetricPerturbation (I := I) g₀ g_bg T' hδ'_lt hδ') -
            rawTensorConnLapSmooth (I := I) g₀ 0 2 (T - T'))‖ ≤
          Ctop * R * ‖ccTensorToHs (I := I) (M := M) g₀ 2 (3 : ℝ) (T - T')‖ +
            (Clow + Ccoef * (A₀ + A₁)) *
              ‖ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) (T - T')‖ := by
  obtain ⟨ρ, Ctop, Clow, hρ, hCtop, hClow, htop⟩ :=
    top_path_ball_h1 (I := I) (M := M) hDim g₀
  obtain ⟨Ccoef, hCcoef, hlower⟩ := lower_jet_h1 (I := I) (M := M) hDim g₀
  refine ⟨ρ, Ctop, Clow, Ccoef, hρ, hCtop, hClow, hCcoef, ?_⟩
  intro T T' hTsymm hT'symm δ hδ_lt hδ δ' hδ'_lt hδ' R hR hRρ hT hT'
    A₀ A₁ hA₀ hA₁ hΦ₀ hΦ₁
  let U : SmoothCcTensor g₀ 0 2 := T - T'
  let Φ₀ : SmoothCcTensor g₀ 2 2 :=
    ricciDeTurckRemainderZeroOrderPathIntegral (I := I) (M := M) g₀ g_bg T T' hδ_lt hδ hδ'_lt hδ'
  let Φ₁ : SmoothCcTensor g₀ 3 2 :=
    ricciDeTurckRemainderFirstOrderPathIntegral (I := I) (M := M) g₀ g_bg T T' hδ_lt hδ hδ'_lt hδ'
  let Φ₂ : SmoothCcTensor g₀ 4 2 :=
    rhsTopPathIntegral (I := I) (M := M) g₀ T T' hδ_lt hδ hδ'_lt hδ'
  have hpath :
      deTurckRHSAtMetricPerturbation (I := I) g₀ g_bg T hδ_lt hδ -
          deTurckRHSAtMetricPerturbation (I := I) g₀ g_bg T' hδ'_lt hδ' =
        operatorFieldApply (I := I) (M := M) g₀ 2 2 Φ₀
            (iteratedCovGrad (I := I) g₀ 0 2 0 U) +
          operatorFieldApply (I := I) (M := M) g₀ 3 2 Φ₁
            (iteratedCovGrad (I := I) g₀ 0 2 1 U) +
          operatorFieldApply (I := I) (M := M) g₀ 4 2 Φ₂
            (iteratedCovGrad (I := I) g₀ 0 2 2 U) := by
    simpa only [U, Φ₀, Φ₁, Φ₂] using
      de_turck_rhs_at_metric_perturbation_sub_eq_path_integrals (I := I) (M := M) g₀ g_bg T T'
        hTsymm hT'symm hδ_lt hδ hδ'_lt hδ'
  have hiter₀ : iteratedCovGrad (I := I) g₀ 0 2 0 U = U := by
    rw [iteratedCovGrad_zero]
  have hiter₁ : iteratedCovGrad (I := I) g₀ 0 2 1 U =
      covGrad (I := I) (M := M) g₀ 0 2 U := by
    rw [iteratedCovGrad_succ, iteratedCovGrad_zero]
  rw [hiter₀, hiter₁] at hpath
  have hlower' :
      ‖ccTensorToHs (I := I) (M := M) g₀ 2 (1 : ℝ)
        (operatorFieldApply (I := I) (M := M) g₀ 2 2 Φ₀ U +
          operatorFieldApply (I := I) (M := M) g₀ 3 2 Φ₁
            (covGrad (I := I) (M := M) g₀ 0 2 U))‖ ≤
        Ccoef * (A₀ + A₁) *
          ‖ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) U‖ := by
    apply hlower Φ₀ Φ₁ U A₀ A₁ hA₀ hA₁
    · simpa only [Φ₀] using hΦ₀
    · simpa only [Φ₁] using hΦ₁
  have htop' :
      ‖ccTensorToHs (I := I) (M := M) g₀ 2 (1 : ℝ)
        (operatorFieldApply (I := I) (M := M) g₀ 4 2 Φ₂
            (iteratedCovGrad (I := I) g₀ 0 2 2 U) -
          rawTensorConnLapSmooth (I := I) g₀ 0 2 U)‖ ≤
        Ctop * R * ‖ccTensorToHs (I := I) (M := M) g₀ 2 (3 : ℝ) U‖ +
          Clow * ‖ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) U‖ := by
    simpa only [U, Φ₂] using
      htop T T' hδ_lt hδ hδ'_lt hδ' hR hRρ hT hT' U
  rw [hpath]
  let Slow : SmoothCcTensor g₀ 0 2 :=
    operatorFieldApply (I := I) (M := M) g₀ 2 2 Φ₀ U +
      operatorFieldApply (I := I) (M := M) g₀ 3 2 Φ₁
        (covGrad (I := I) (M := M) g₀ 0 2 U)
  let Stop : SmoothCcTensor g₀ 0 2 :=
    operatorFieldApply (I := I) (M := M) g₀ 4 2 Φ₂
        (iteratedCovGrad (I := I) g₀ 0 2 2 U) -
      rawTensorConnLapSmooth (I := I) g₀ 0 2 U
  have hsplit :
      (operatorFieldApply (I := I) (M := M) g₀ 2 2 Φ₀ U +
          operatorFieldApply (I := I) (M := M) g₀ 3 2 Φ₁
            (covGrad (I := I) (M := M) g₀ 0 2 U) +
        operatorFieldApply (I := I) (M := M) g₀ 4 2 Φ₂
            (iteratedCovGrad (I := I) g₀ 0 2 2 U)) -
          rawTensorConnLapSmooth (I := I) g₀ 0 2 U = Slow + Stop := by
    simp only [Slow, Stop]
    abel
  rw [hsplit, ccTensorToHs_add]
  calc
    _ ≤ ‖ccTensorToHs (I := I) (M := M) g₀ 2 (1 : ℝ) Slow‖ +
          ‖ccTensorToHs (I := I) (M := M) g₀ 2 (1 : ℝ) Stop‖ := norm_add_le _ _
    _ ≤ Ccoef * (A₀ + A₁) *
          ‖ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) U‖ +
        (Ctop * R * ‖ccTensorToHs (I := I) (M := M) g₀ 2 (3 : ℝ) U‖ +
          Clow * ‖ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) U‖) := by
      apply add_le_add
      · simpa only [Slow] using hlower'
      · simpa only [Stop] using htop'
    _ = Ctop * R * ‖ccTensorToHs (I := I) (M := M) g₀ 2 (3 : ℝ) U‖ +
          (Clow + Ccoef * (A₀ + A₁)) *
            ‖ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) U‖ := by ring

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Remainder/ForcingFirstOrderBounds.lean ======
