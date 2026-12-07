-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Bounds/Uniform/JetComparison/ThirdCovariantDerivative.lean, DifferentialGeometry/Geometry/Metric/DeTurck/CovariantDerivative.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Bounds/Uniform/Curvature/LowJets.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Bounds/Uniform/DeTurck/RHS.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Bounds/Uniform/DeTurck/RHSFirstDerivative.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Application/FixedConnectionSecondOrderBounds.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Bounds.Connection.SecondDerivative
import Submission.DG.Geometry.Metric.DeTurck.ConnectionDifference.Identities
import Submission.DG.Geometry.Curvature.Bochner.OrthonormalFrameTrace
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Bounds.Uniform.Curvature.Supremum
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.Curvature.PerturbationOperatorBounds
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.CovariantDerivativeQuadraticBounds
import Submission.DG.Geometry.Flow.RicciFlow.DeTurck.Pullback
import Submission.DG.Geometry.Metric.LieDerivative.Cartan
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Bounds.Uniform.JetComparison.Tower
import Submission.DG.Geometry.Connection.Convergence.DifferenceDerivativeBound
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Bounds.Uniform.Curvature.FirstJet
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Bounds.Uniform.JetComparison.ReverseSecondDerivative
import Submission.DG.Geometry.Metric.Convergence.DerivativeNorm.Arity
import Submission.DG.Analysis.Sobolev.TensorHilbert.DeTurckVectorField.CovariantDerivative
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.Trace
import Submission.DG.Analysis.Elliptic.ConnectionLaplacian.Commutation.OperatorFieldApplication
import Submission.DG.Geometry.Connection.MetricTrace.NormBound
import Submission.DG.Geometry.Connection.ChartBridge.Scalar.Laplacian
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Bounds.Uniform.Sobolev.GagliardoNirenberg
import Submission.DG.Analysis.Sobolev.TensorHilbert.MetricPerturbation.CovariantOrderCoefficient.ReindexingNorm

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Bounds/Uniform/JetComparison/ThirdCovariantDerivative.lean ======
section



set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Connection

namespace DifferentialGeometry
namespace PDE
namespace RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [T2Space M] [IsManifold I ∞ M]
variable [CompactSpace M] [I.Boundaryless]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
private theorem covariant_derivative_step_zero (gRef : SmoothRiemannianMetric I M) (s : ℕ) :
    covStep (I := I) gRef s 0 = 0 := by
  have h := covStep_add (I := I) gRef s 0 0
  rw [add_zero] at h
  have hc : covStep (I := I) gRef s 0 + covStep (I := I) gRef s 0 =
      covStep (I := I) gRef s 0 + 0 := by rw [add_zero]; exact h.symm
  exact add_left_cancel hc

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] [I.Boundaryless] in
private theorem sqrt_covariant_tensor_norm_sq_zero (g : SmoothRiemannianMetric I M) (x : M) (s : ℕ) :
    Real.sqrt (normSq0S (I := I) g x s (0 : Tensor0SBundle.Tensor0SSpace s I x)) = 0 := by
  classical
  obtain ⟨basis, hON⟩ :=
    DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis (I := I) g x
  have hinv : MetricInverseInBasis (I := I) g x basis
      (identityInvMetric (Idx := Fin (Module.finrank Real (TangentSpace I x)))) := by
    intro i j; constructor <;> simp [identityInvMetric, diagonalInvMetric, hON]
  rw [normSq0S_identity_eq_sum_sq (I := I) g x s basis hinv]
  rw [show (∑ slots : Fin s → Fin (Module.finrank Real (TangentSpace I x)),
      (component0S (I := I) basis (0 : Tensor0SBundle.Tensor0SSpace s I x) slots) ^ 2) = 0 from ?_]
  · exact Real.sqrt_zero
  · refine Finset.sum_eq_zero (fun slots _ => ?_)
    rw [component0S_apply]; simp

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
private theorem telescoping_covariant_derivative_difference_accumulation_one (g₁ g₂ : SmoothRiemannianMetric I M) (r : ℕ)
    (T : Tensor0SBundle.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) r) :
    telescAccum (I := I) g₁ g₂ r T 1 = diffStep (I := I) g₁ g₂ r T := by
  have hunfold : telescAccum (I := I) g₁ g₂ r T 1
      = covStep (I := I) g₁ r (telescAccum (I := I) g₁ g₂ r T 0)
        + diffStep (I := I) g₁ g₂ r T := rfl
  rw [hunfold, show telescAccum (I := I) g₁ g₂ r T 0 = 0 from rfl, covariant_derivative_step_zero, zero_add]

noncomputable def covariantDerivativeStepAccumulationTwoComparisonConstant (r : ℕ) (Λ Λ' Λ'' Λ''' : ℝ) : ℝ :=
  max 0 (secondCovariantDerivativeStepDifferenceConstant (E := E) r Λ Λ' Λ'' Λ''' +
    (((r + 1 : ℕ) : ℝ) * Real.sqrt ((Module.finrank ℝ E : ℝ) ^ (r + 3)) *
      (3 / 2 * Λ ^ 4 * (Λ'' + Λ * Λ' ^ 2) +
        (3 / 2 : ℝ) * (Real.sqrt (Λ ^ 3) * Λ'))) *
      ((r : ℝ) * Real.sqrt ((Module.finrank ℝ E : ℝ) ^ (r + 1)) *
          ((3 / 2 : ℝ) * (Real.sqrt (Λ ^ 3) * Λ')) +
        (r : ℝ) * Real.sqrt ((Module.finrank ℝ E : ℝ) ^ (r + 2)) *
          (3 / 2 * Λ ^ 4 * (Λ'' + Λ * Λ' ^ 2) +
            (3 / 2 : ℝ) * (Real.sqrt (Λ ^ 3) * Λ')) + 1))
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem covariant_derivative_step_accumulation_two_le_comparison_constant
    {K : Set M} (g₁ g₂ : SmoothRiemannianMetric I M) (r : ℕ)
    {Λ Λ' Λ'' Λ''' : ℝ}
    (hEq : MetricUniformEquivalentOn (I := I) K g₁ g₂ Λ)
    (hjet : MetricCovDerivOrderBoundOn (I := I) K 1 g₂ g₁ Λ')
    (hJet1 : MetricCovDerivOrderBoundOn (I := I) K 1 g₁ g₂ Λ')
    (hJet2 : MetricCovDerivOrderBoundOn (I := I) K 2 g₁ g₂ Λ'')
    (hJet3 : MetricCovDerivOrderBoundOn (I := I) K 3 g₁ g₂ Λ''') :
    ∀ (T : Tensor0SBundle.Tensor0SField (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) r) (x : M), x ∈ K →
      Real.sqrt (normSq0S (I := I) g₂ x (r + 3)
          (covStep (I := I) g₂ (r + 2) (telescAccum (I := I) g₁ g₂ r T 2) x)) ≤
        covariantDerivativeStepAccumulationTwoComparisonConstant (E := E) r Λ Λ' Λ'' Λ''' *
          ∑ k ∈ Finset.range 3,
            Real.sqrt (normSq0S (I := I) g₂ x (r + k) (iterCov (I := I) g₂ r T k x)) := by
  classical
  let C₂ : ℝ := secondCovariantDerivativeStepDifferenceConstant (E := E) r Λ Λ' Λ'' Λ'''
  have hC₂nn : 0 ≤ C₂ := by
    dsimp [C₂, secondCovariantDerivativeStepDifferenceConstant]
    exact le_max_left _ _
  have hC₂ := second_covariant_derivative_step_difference_le (I := I) g₁ g₂ r
    (metricUniformEquivalentOn_symm (I := I) hEq) hJet1 hJet2 hJet3 hjet
  set CA0 : ℝ := (r : ℝ) * Real.sqrt ((Module.finrank ℝ E : ℝ) ^ (r + 2)) *
    (3 / 2 * Λ ^ 4 * (Λ'' + Λ * Λ' ^ 2) + (3 / 2 : ℝ) * (Real.sqrt (Λ ^ 3) * Λ')) with hCA0def
  set CA1 : ℝ := ((r + 1 : ℕ) : ℝ) * Real.sqrt ((Module.finrank ℝ E : ℝ) ^ (r + 3)) *
    (3 / 2 * Λ ^ 4 * (Λ'' + Λ * Λ' ^ 2) + (3 / 2 : ℝ) * (Real.sqrt (Λ ^ 3) * Λ')) with hCA1def
  set cs0 : ℝ := (r : ℝ) * Real.sqrt ((Module.finrank ℝ E : ℝ) ^ (r + 1)) *
    ((3 / 2 : ℝ) * (Real.sqrt (Λ ^ 3) * Λ')) with hcs0def
  intro T x hx
  have hLnn : (0 : ℝ) ≤ Λ := le_trans zero_le_one hEq.1
  have hL'nn : (0 : ℝ) ≤ Λ' := le_trans (Real.sqrt_nonneg _) (hjet x hx)
  have hL''nn : (0 : ℝ) ≤ Λ'' := le_trans (Real.sqrt_nonneg _) (hJet2 x hx)
  have hCA0nn : (0 : ℝ) ≤ CA0 := by rw [hCA0def]; positivity
  have hCA1nn : (0 : ℝ) ≤ CA1 := by rw [hCA1def]; positivity
  have hcs0nn : (0 : ℝ) ≤ cs0 := by rw [hcs0def]; positivity
  have hsplit : covStep (I := I) g₂ (r + 2) (telescAccum (I := I) g₁ g₂ r T 2)
      = covStep (I := I) g₂ (r + 2)
            (covStep (I := I) g₂ (r + 1) (diffStep (I := I) g₁ g₂ r T))
        + covStep (I := I) g₂ (r + 2)
            (diffStep (I := I) g₁ g₂ (r + 1) (diffStep (I := I) g₁ g₂ r T))
        + covStep (I := I) g₂ (r + 2)
            (diffStep (I := I) g₁ g₂ (r + 1) (iterCov (I := I) g₂ r T 1)) := by
    have h2 : telescAccum (I := I) g₁ g₂ r T 2
        = covStep (I := I) g₁ (r + 1) (diffStep (I := I) g₁ g₂ r T)
          + diffStep (I := I) g₁ g₂ (r + 1) (iterCov (I := I) g₂ r T 1) := by
      have hu : telescAccum (I := I) g₁ g₂ r T 2
          = covStep (I := I) g₁ (r + 1) (telescAccum (I := I) g₁ g₂ r T 1)
            + diffStep (I := I) g₁ g₂ (r + 1) (iterCov (I := I) g₂ r T 1) := rfl
      rw [hu, telescoping_covariant_derivative_difference_accumulation_one]
    have hg1 : covStep (I := I) g₁ (r + 1) (diffStep (I := I) g₁ g₂ r T)
        = covStep (I := I) g₂ (r + 1) (diffStep (I := I) g₁ g₂ r T)
          + diffStep (I := I) g₁ g₂ (r + 1) (diffStep (I := I) g₁ g₂ r T) := by
      simp only [diffStep]
      abel
    rw [h2, covStep_add, hg1, covStep_add]
  have hsplitx : covStep (I := I) g₂ (r + 2) (telescAccum (I := I) g₁ g₂ r T 2) x
      = covStep (I := I) g₂ (r + 2)
            (covStep (I := I) g₂ (r + 1) (diffStep (I := I) g₁ g₂ r T)) x
        + covStep (I := I) g₂ (r + 2)
            (diffStep (I := I) g₁ g₂ (r + 1) (diffStep (I := I) g₁ g₂ r T)) x
        + covStep (I := I) g₂ (r + 2)
            (diffStep (I := I) g₁ g₂ (r + 1) (iterCov (I := I) g₂ r T 1)) x := by
    rw [hsplit]; rfl
  obtain ⟨basis, hON⟩ :=
    DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis (I := I) g₂ x
  have hinv : MetricInverseInBasis (I := I) g₂ x basis
      (identityInvMetric (Idx := Fin (Module.finrank Real (TangentSpace I x)))) := by
    intro i j; constructor <;> simp [identityInvMetric, diagonalInvMetric, hON]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  set p0 := Real.sqrt (normSq0S (I := I) g₂ x (r + 0) (iterCov (I := I) g₂ r T 0 x)) with hp0def
  set p1 := Real.sqrt (normSq0S (I := I) g₂ x (r + 1) (iterCov (I := I) g₂ r T 1 x)) with hp1def
  set p2 := Real.sqrt (normSq0S (I := I) g₂ x (r + 2) (iterCov (I := I) g₂ r T 2 x)) with hp2def
  have hp0nn : 0 ≤ p0 := Real.sqrt_nonneg _
  have hp1nn : 0 ≤ p1 := Real.sqrt_nonneg _
  have hp2nn : 0 ≤ p2 := Real.sqrt_nonneg _
  have hb1' : Real.sqrt (normSq0S (I := I) g₂ x (r + 3)
        (covStep (I := I) g₂ (r + 2)
          (covStep (I := I) g₂ (r + 1) (diffStep (I := I) g₁ g₂ r T)) x)) ≤
      C₂ * (p0 + p1 + p2) := hC₂ T x hx
  have hb2' : Real.sqrt (normSq0S (I := I) g₂ x (r + 3)
        (covStep (I := I) g₂ (r + 2)
          (diffStep (I := I) g₁ g₂ (r + 1) (diffStep (I := I) g₁ g₂ r T)) x)) ≤
      CA1 * (Real.sqrt (normSq0S (I := I) g₂ x (r + 1) (diffStep (I := I) g₁ g₂ r T x))
        + Real.sqrt (normSq0S (I := I) g₂ x (r + 2)
            (covStep (I := I) g₂ (r + 1) (diffStep (I := I) g₁ g₂ r T) x))) :=
    covStepDiff_of_jets (I := I) g₁ g₂ (r + 1) (diffStep (I := I) g₁ g₂ r T) x
      (metricUniformEquivalentOn_symm (I := I) hEq) hJet1 hJet2 hjet hx
  have hb3' : Real.sqrt (normSq0S (I := I) g₂ x (r + 3)
        (covStep (I := I) g₂ (r + 2)
          (diffStep (I := I) g₁ g₂ (r + 1) (iterCov (I := I) g₂ r T 1)) x)) ≤
      CA1 * (p1 + p2) :=
    covStepDiff_of_jets (I := I) g₁ g₂ (r + 1) (iterCov (I := I) g₂ r T 1) x
      (metricUniformEquivalentOn_symm (I := I) hEq) hJet1 hJet2 hjet hx
  have hb2a' : Real.sqrt (normSq0S (I := I) g₂ x (r + 1) (diffStep (I := I) g₁ g₂ r T x)) ≤
      cs0 * p0 :=
    diffStep_jet_one_le (I := I) g₁ g₂ r T hEq hjet hx
  have hb2b' : Real.sqrt (normSq0S (I := I) g₂ x (r + 2)
        (covStep (I := I) g₂ (r + 1) (diffStep (I := I) g₁ g₂ r T) x)) ≤
      CA0 * (p0 + p1) :=
    covStepDiff_of_jets (I := I) g₁ g₂ r T x
      (metricUniformEquivalentOn_symm (I := I) hEq) hJet1 hJet2 hjet hx
  have hb2'' : Real.sqrt (normSq0S (I := I) g₂ x (r + 3)
        (covStep (I := I) g₂ (r + 2)
          (diffStep (I := I) g₁ g₂ (r + 1) (diffStep (I := I) g₁ g₂ r T)) x)) ≤
      CA1 * (cs0 * p0 + CA0 * (p0 + p1)) :=
    le_trans hb2' (mul_le_mul_of_nonneg_left (add_le_add hb2a' hb2b') hCA1nn)
  set av := covStep (I := I) g₂ (r + 2)
    (covStep (I := I) g₂ (r + 1) (diffStep (I := I) g₁ g₂ r T)) x with hav
  set bv := covStep (I := I) g₂ (r + 2)
    (diffStep (I := I) g₁ g₂ (r + 1) (diffStep (I := I) g₁ g₂ r T)) x with hbv
  set cv := covStep (I := I) g₂ (r + 2)
    (diffStep (I := I) g₁ g₂ (r + 1) (iterCov (I := I) g₂ r T 1)) x with hcv
  clear_value av bv cv
  have hSle : C₂ * (p0 + p1 + p2) + CA1 * (cs0 * p0 + CA0 * (p0 + p1)) + CA1 * (p1 + p2)
      ≤ (C₂ + CA1 * (cs0 + CA0 + 1)) * (p0 + p1 + p2) := by
    have h1 : 0 ≤ CA1 * cs0 * p1 := by positivity
    have h2 : 0 ≤ CA1 * cs0 * p2 := by positivity
    have h3 : 0 ≤ CA1 * CA0 * p2 := by positivity
    have h4 : 0 ≤ CA1 * p0 := by positivity
    have hdiff :
        (C₂ + CA1 * (cs0 + CA0 + 1)) * (p0 + p1 + p2) -
            (C₂ * (p0 + p1 + p2) + CA1 * (cs0 * p0 + CA0 * (p0 + p1)) + CA1 * (p1 + p2))
          = CA1 * cs0 * p1 + CA1 * cs0 * p2 + CA1 * CA0 * p2 + CA1 * p0 := by
      ring
    rw [← sub_nonneg, hdiff]
    exact add_nonneg (add_nonneg (add_nonneg h1 h2) h3) h4
  have hfin : (C₂ + CA1 * (cs0 + CA0 + 1)) * (p0 + p1 + p2)
      ≤ max 0 (C₂ + CA1 * (cs0 + CA0 + 1)) * (p0 + p1 + p2) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _)
      (add_nonneg (add_nonneg hp0nn hp1nn) hp2nn)
  calc Real.sqrt (normSq0S (I := I) g₂ x (r + 3)
        (covStep (I := I) g₂ (r + 2) (telescAccum (I := I) g₁ g₂ r T 2) x))
      ≤ Real.sqrt (normSq0S (I := I) g₂ x (r + 3) av)
          + Real.sqrt (normSq0S (I := I) g₂ x (r + 3) bv)
          + Real.sqrt (normSq0S (I := I) g₂ x (r + 3) cv) := by
        rw [hsplitx]
        refine le_trans (sqrt_normSq0S_add_le (I := I) g₂ (av + bv) cv basis hinv) ?_
        exact add_le_add (sqrt_normSq0S_add_le (I := I) g₂ av bv basis hinv) (le_refl _)
    _ ≤ C₂ * (p0 + p1 + p2) + CA1 * (cs0 * p0 + CA0 * (p0 + p1)) + CA1 * (p1 + p2) :=
        add_le_add (add_le_add hb1' hb2'') hb3'
    _ ≤ (C₂ + CA1 * (cs0 + CA0 + 1)) * (p0 + p1 + p2) := hSle
    _ ≤ max 0 (C₂ + CA1 * (cs0 + CA0 + 1)) * (p0 + p1 + p2) := hfin

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem exists_covariant_derivative_step_accumulation_two_bound
    {K : Set M} (g₁ g₂ : SmoothRiemannianMetric I M) (r : ℕ)
    {Λ Λ' Λ'' Λ''' : ℝ}
    (hEq : MetricUniformEquivalentOn (I := I) K g₁ g₂ Λ)
    (hjet : MetricCovDerivOrderBoundOn (I := I) K 1 g₂ g₁ Λ')
    (hJet1 : MetricCovDerivOrderBoundOn (I := I) K 1 g₁ g₂ Λ')
    (hJet2 : MetricCovDerivOrderBoundOn (I := I) K 2 g₁ g₂ Λ'')
    (hJet3 : MetricCovDerivOrderBoundOn (I := I) K 3 g₁ g₂ Λ''') :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (T : Tensor0SBundle.Tensor0SField (𝕜 := Real) (E := E) (H := H)
          (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) r) (x : M), x ∈ K →
        Real.sqrt (normSq0S (I := I) g₂ x (r + 3)
            (covStep (I := I) g₂ (r + 2) (telescAccum (I := I) g₁ g₂ r T 2) x)) ≤
          C * ∑ k ∈ Finset.range 3,
            Real.sqrt (normSq0S (I := I) g₂ x (r + k) (iterCov (I := I) g₂ r T k x)) := by
  refine ⟨covariantDerivativeStepAccumulationTwoComparisonConstant (E := E) r Λ Λ' Λ'' Λ''', ?_, ?_⟩
  · dsimp [covariantDerivativeStepAccumulationTwoComparisonConstant]
    exact le_max_left _ _
  · exact covariant_derivative_step_accumulation_two_le_comparison_constant (I := I) g₁ g₂ r hEq hjet hJet1 hJet2 hJet3

noncomputable def thirdIteratedCovariantDerivativeComparisonConstant (r : ℕ) (Λ Λ' Λ'' Λ''' : ℝ) : ℝ :=
  max 0 (Dtower (Module.finrank ℝ E)
    ((3 / 2 : ℝ) * (Real.sqrt (Λ ^ 3) * Λ')) r
    (fun m => if m = 1 then
      (r : ℝ) * Real.sqrt ((Module.finrank ℝ E : ℝ) ^ (r + 2)) *
        (3 / 2 * Λ ^ 4 * (Λ'' + Λ * Λ' ^ 2) +
          (3 / 2 : ℝ) * (Real.sqrt (Λ ^ 3) * Λ'))
    else if m = 2 then covariantDerivativeStepAccumulationTwoComparisonConstant (E := E) r Λ Λ' Λ'' Λ''' else 0) 3)
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem third_iterated_covariant_derivative_le_comparison_constant
    {K : Set M} (g₁ g₂ : SmoothRiemannianMetric I M) (r : ℕ)
    {Λ Λ' Λ'' Λ''' : ℝ}
    (hEq : MetricUniformEquivalentOn (I := I) K g₁ g₂ Λ)
    (hjet : MetricCovDerivOrderBoundOn (I := I) K 1 g₂ g₁ Λ')
    (hJet1 : MetricCovDerivOrderBoundOn (I := I) K 1 g₁ g₂ Λ')
    (hJet2 : MetricCovDerivOrderBoundOn (I := I) K 2 g₁ g₂ Λ'')
    (hJet3 : MetricCovDerivOrderBoundOn (I := I) K 3 g₁ g₂ Λ''') :
    ∀ (T : Tensor0SBundle.Tensor0SField (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) r) (x : M), x ∈ K →
      Real.sqrt (normSq0S (I := I) g₂ x (r + 3) (iterCov (I := I) g₁ r T 3 x)) ≤
        thirdIteratedCovariantDerivativeComparisonConstant (E := E) r Λ Λ' Λ'' Λ''' *
          ∑ k ∈ Finset.range 4,
            Real.sqrt (normSq0S (I := I) g₂ x (r + k) (iterCov (I := I) g₂ r T k x)) := by
  classical
  let C2acc : ℝ := covariantDerivativeStepAccumulationTwoComparisonConstant (E := E) r Λ Λ' Λ'' Λ'''
  have hC2accnn : 0 ≤ C2acc := by
    dsimp [C2acc, covariantDerivativeStepAccumulationTwoComparisonConstant]
    exact le_max_left _ _
  have hC2acc := covariant_derivative_step_accumulation_two_le_comparison_constant (I := I) g₁ g₂ r
    hEq hjet hJet1 hJet2 hJet3
  intro T x hx
  have hLnn : (0 : ℝ) ≤ Λ := le_trans zero_le_one hEq.1
  have hL'nn : (0 : ℝ) ≤ Λ' := le_trans (Real.sqrt_nonneg _) (hjet x hx)
  have hL''nn : (0 : ℝ) ≤ Λ'' := le_trans (Real.sqrt_nonneg _) (hJet2 x hx)
  have hCA0nn : (0 : ℝ) ≤ (r : ℝ) * Real.sqrt ((Module.finrank ℝ E : ℝ) ^ (r + 2)) *
      (3 / 2 * Λ ^ 4 * (Λ'' + Λ * Λ' ^ 2) + (3 / 2 : ℝ) * (Real.sqrt (Λ ^ 3) * Λ')) := by
    positivity
  have hRnn : ∀ m : ℕ, (0 : ℝ) ≤ if m = 1 then
      (r : ℝ) * Real.sqrt ((Module.finrank ℝ E : ℝ) ^ (r + 2)) *
        (3 / 2 * Λ ^ 4 * (Λ'' + Λ * Λ' ^ 2) + (3 / 2 : ℝ) * (Real.sqrt (Λ ^ 3) * Λ'))
      else if m = 2 then C2acc else 0 := by
    intro m
    split
    · exact hCA0nn
    · split
      · exact hC2accnn
      · exact le_refl 0
  refine le_trans (iterCovG1_le (I := I) g₁ g₂ r T x
    (fun m => if m = 1 then
      (r : ℝ) * Real.sqrt ((Module.finrank ℝ E : ℝ) ^ (r + 2)) *
        (3 / 2 * Λ ^ 4 * (Λ'' + Λ * Λ' ^ 2) + (3 / 2 : ℝ) * (Real.sqrt (Λ ^ 3) * Λ'))
    else if m = 2 then C2acc else 0) hRnn hEq hjet hx 3 ?_) ?_
  · intro m hm
    interval_cases m
    · simp only [ite_eq_right (by norm_num : (0 : ℕ) ≠ 1), ite_eq_right (by norm_num : (0 : ℕ) ≠ 2), zero_mul]
      rw [show telescAccum (I := I) g₁ g₂ r T 0 = 0 from rfl, covariant_derivative_step_zero]
      simp only [ContMDiffSection.coe_zero, Pi.zero_apply, sqrt_covariant_tensor_norm_sq_zero, le_refl]
    · simp only [reduceIte]
      rw [telescoping_covariant_derivative_difference_accumulation_one (I := I) g₁ g₂ r T]
      refine le_trans (covStepDiff_of_jets (I := I) g₁ g₂ r T x
        (metricUniformEquivalentOn_symm (I := I) hEq) hJet1 hJet2 hjet hx) ?_
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      refine mul_le_mul_of_nonneg_left ?_ hCA0nn
      have hA : Real.sqrt (normSq0S (I := I) g₂ x r (T x))
          = Real.sqrt (normSq0S (I := I) g₂ x (r + 0) (iterCov (I := I) g₂ r T 0 x)) := rfl
      have hB : Real.sqrt (normSq0S (I := I) g₂ x (r + 1) (covStep (I := I) g₂ r T x))
          = Real.sqrt (normSq0S (I := I) g₂ x (r + 1) (iterCov (I := I) g₂ r T 1 x)) := rfl
      rw [hA, hB]
      exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
    · simp only [reduceIte]
      rw [Finset.sum_range_succ]
      exact le_trans (hC2acc T x hx)
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.sqrt_nonneg _)) hC2accnn)
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Finset.sum_nonneg fun k _ => Real.sqrt_nonneg _)

omit [NeZero (Module.finrank ℝ E)] in
omit [CompactSpace M] in
theorem exists_third_iterated_covariant_derivative_comparison_bound
    {K : Set M} (g₁ g₂ : SmoothRiemannianMetric I M) (r : ℕ)
    {Λ Λ' Λ'' Λ''' : ℝ}
    (hEq : MetricUniformEquivalentOn (I := I) K g₁ g₂ Λ)
    (hjet : MetricCovDerivOrderBoundOn (I := I) K 1 g₂ g₁ Λ')
    (hJet1 : MetricCovDerivOrderBoundOn (I := I) K 1 g₁ g₂ Λ')
    (hJet2 : MetricCovDerivOrderBoundOn (I := I) K 2 g₁ g₂ Λ'')
    (hJet3 : MetricCovDerivOrderBoundOn (I := I) K 3 g₁ g₂ Λ''') :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (T : Tensor0SBundle.Tensor0SField (𝕜 := Real) (E := E) (H := H)
          (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) r) (x : M), x ∈ K →
        Real.sqrt (normSq0S (I := I) g₂ x (r + 3) (iterCov (I := I) g₁ r T 3 x)) ≤
          C * ∑ k ∈ Finset.range 4,
            Real.sqrt (normSq0S (I := I) g₂ x (r + k) (iterCov (I := I) g₂ r T k x)) := by
  refine ⟨thirdIteratedCovariantDerivativeComparisonConstant (E := E) r Λ Λ' Λ'' Λ''', ?_, ?_⟩
  · dsimp [thirdIteratedCovariantDerivativeComparisonConstant]
    exact le_max_left _ _
  · exact third_iterated_covariant_derivative_le_comparison_constant (I := I) g₁ g₂ r hEq hjet hJet1 hJet2 hJet3

end RicciFlow
end PDE
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Bounds/Uniform/JetComparison/ThirdCovariantDerivative.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/DeTurck/CovariantDerivative.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace PDE
namespace DeTurck

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

omit [InnerProductSpace ℝ E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem orthoFrame_expand (g : SmoothRiemannianMetric I M) (x : M)
    (B : Fin (Module.finrank ℝ E) → TangentSpace I x)
    (hB : ∀ i j : Fin (Module.finrank ℝ E),
      g.inner x (B i) (B j) = if i = j then (1 : ℝ) else 0)
    (u : TangentSpace I x) :
    u = ∑ i : Fin (Module.finrank ℝ E), g.inner x u (B i) • B i := by
  classical
  set c : Fin (Module.finrank ℝ E) → ℝ := fun i => g.inner x u (B i) with hc
  set S : TangentSpace I x := ∑ i, c i • B i with hS
  have hsecond : ∀ w : TangentSpace I x,
      g.inner x w S = ∑ i, c i * g.inner x w (B i) := by
    intro w
    rw [hS, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
  have hfirst : ∀ w : TangentSpace I x,
      g.inner x S w = ∑ i, c i * g.inner x (B i) w := by
    intro w
    rw [hS, map_sum, sum_apply]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_smul, smul_apply, smul_eq_mul]
  have huu : g.inner x u u = ∑ i, c i * c i := by
    rw [g_inner_eq_orthonormal_parseval_sum (I := I) g x u u B hB]
    exact Finset.sum_congr rfl fun i _ => by rw [hc]; rw [g.symm x (B i) u]
  have huS : g.inner x u S = ∑ i, c i * c i := by
    rw [hsecond u]
  have hSu : g.inner x S u = ∑ i, c i * c i := by
    rw [hfirst u]
    exact Finset.sum_congr rfl fun i _ => by rw [g.symm x (B i) u]
  have hBS : ∀ i, g.inner x (B i) S = c i := by
    intro i
    rw [hsecond (B i)]
    rw [Finset.sum_congr rfl (fun j _ => by rw [hB i j]; split_ifs <;> simp :
      ∀ j ∈ Finset.univ, c j * g.inner x (B i) (B j) =
        if i = j then c j else 0)]
    simp
  have hSS : g.inner x S S = ∑ i, c i * c i := by
    rw [hfirst S]
    exact Finset.sum_congr rfl fun i _ => by rw [hBS i]
  have hlin : ∀ w : TangentSpace I x,
      g.inner x (u - S) w = g.inner x u w - g.inner x S w := by
    intro w
    rw [map_sub (g.inner x) u S, sub_apply]
  have hzero : g.inner x (u - S) (u - S) = 0 := by
    rw [map_sub (g.inner x (u - S)) u S, hlin u, hlin S, huu, huS, hSu, hSS]
    ring
  by_contra hne
  have hsub : u - S ≠ 0 := sub_ne_zero.mpr hne
  have := g.pos x (u - S) hsub
  rw [hzero] at this
  exact lt_irrefl 0 this

omit [InnerProductSpace ℝ E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem frameDiag_indep (g : SmoothRiemannianMetric I M) (x : M)
    (B B' : Fin (Module.finrank ℝ E) → TangentSpace I x)
    (hB : ∀ i j : Fin (Module.finrank ℝ E),
      g.inner x (B i) (B j) = if i = j then (1 : ℝ) else 0)
    (hB' : ∀ i j : Fin (Module.finrank ℝ E),
      g.inner x (B' i) (B' j) = if i = j then (1 : ℝ) else 0)
    (A : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x) :
    ∑ i : Fin (Module.finrank ℝ E), A (B i) (B i) =
      ∑ j : Fin (Module.finrank ℝ E), A (B' j) (B' j) := by
  classical
  have key : ∀ u₁ u₂ : TangentSpace I x, A u₁ u₂ =
      ∑ k : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        (g.inner x u₁ (B' j) * g.inner x u₂ (B' k)) • A (B' j) (B' k) := by
    intro u₁ u₂
    conv_lhs => rw [orthoFrame_expand (I := I) g x B' hB' u₁,
      orthoFrame_expand (I := I) g x B' hB' u₂]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, map_sum, sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_apply, smul_smul, mul_comm]
  have hcoef : ∀ j k : Fin (Module.finrank ℝ E),
      (∑ i : Fin (Module.finrank ℝ E),
        g.inner x (B i) (B' j) * g.inner x (B i) (B' k)) =
      (if j = k then (1 : ℝ) else 0) := by
    intro j k
    rw [← hB' j k, g_inner_eq_orthonormal_parseval_sum (I := I) g x (B' j) (B' k) B hB]
    exact Finset.sum_congr rfl fun i _ => by
      rw [g.symm x (B' j) (B i), g.symm x (B i) (B' k)]
  rw [Finset.sum_congr rfl (fun i _ => key (B i) (B i)), Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  have hinner : ∀ j : Fin (Module.finrank ℝ E),
      (∑ i : Fin (Module.finrank ℝ E),
        (g.inner x (B i) (B' j) * g.inner x (B i) (B' k)) • A (B' j) (B' k)) =
      (if j = k then (1 : ℝ) else 0) • A (B' j) (B' k) := by
    intro j
    rw [← Finset.sum_smul, hcoef j k]
  rw [Finset.sum_congr rfl (fun j _ => hinner j)]
  simp

omit [InnerProductSpace ℝ E] [SigmaCompactSpace M] in
theorem deTurckVF_frame_trace (g g_bg : SmoothRiemannianMetric I M) (x : M)
    (B : Fin (Module.finrank ℝ E) → TangentSpace I x)
    (hB : ∀ i j : Fin (Module.finrank ℝ E),
      g.inner x (B i) (B j) = if i = j then (1 : ℝ) else 0) :
    (deTurckVF (I := I) g g_bg :
        Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x =
      ∑ i : Fin (Module.finrank ℝ E), connectionDifference (I := I) g g_bg x (B i) (B i) := by
  rw [deTurckVF_eq_orthoFrame_trace (I := I) g g_bg x]
  exact frameDiag_indep (I := I) g x
    (fun i => smoothOrthoFrame (I := I) g x i x) B
    (fun i j => smoothOrthoFrame_orthonormal_at_center (I := I) g x i j) hB
    (connectionDifference (I := I) g g_bg x)

omit [InnerProductSpace ℝ E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
private theorem skewDiag_zero (g : SmoothRiemannianMetric I M) (x : M)
    (B D : Fin (Module.finrank ℝ E) → TangentSpace I x)
    (hB : ∀ i j : Fin (Module.finrank ℝ E),
      g.inner x (B i) (B j) = if i = j then (1 : ℝ) else 0)
    (hskew : ∀ i j : Fin (Module.finrank ℝ E),
      g.inner x (D i) (B j) = - g.inner x (D j) (B i))
    (A : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
    (hA : ∀ u w : TangentSpace I x, A u w = A w u) :
    ∑ i : Fin (Module.finrank ℝ E), A (D i) (B i) = 0 := by
  classical
  have hexp : ∑ i : Fin (Module.finrank ℝ E), A (D i) (B i)
      = ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          g.inner x (D i) (B j) • A (B j) (B i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [orthoFrame_expand (I := I) g x B hB (D i)]
    rw [map_sum, sum_apply]
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_smul, smul_apply]
  have hflip : (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        g.inner x (D i) (B j) • A (B j) (B i))
      = - ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          g.inner x (D i) (B j) • A (B j) (B i) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [show (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
          g.inner x (D b) (B a) • A (B a) (B b))
        = ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
            (- g.inner x (D a) (B b)) • A (B b) (B a) from
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
        rw [hskew b a, hA (B a) (B b)]]
    simp only [neg_smul, Finset.sum_neg_distrib]
  rw [hexp]
  have h2 : (2 : ℝ) • (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
      g.inner x (D i) (B j) • A (B j) (B i)) = 0 := by
    rw [two_smul]
    nth_rewrite 2 [hflip]
    exact add_neg_cancel _
  rcases smul_eq_zero.mp h2 with h | h
  · exact absurd h (by norm_num)
  · exact h

omit [InnerProductSpace ℝ E] [SigmaCompactSpace M] in
theorem frameCorrection_vanish (g g_bg : SmoothRiemannianMetric I M) (x : M)
    (v : TangentSpace I x) :
    ∑ i : Fin (Module.finrank ℝ E),
        connectionDifference (I := I) g g_bg x
          ((LeviCivita (I := I) g).toFun (smoothOrthoFrame (I := I) g x i) x v)
          (smoothOrthoFrame (I := I) g x i x) = 0 :=
  skewDiag_zero (I := I) g x
    (fun i => smoothOrthoFrame (I := I) g x i x)
    (fun i => (LeviCivita (I := I) g).toFun (smoothOrthoFrame (I := I) g x i) x v)
    (fun i j => smoothOrthoFrame_orthonormal_at_center (I := I) g x i j)
    (fun i j => by
      rw [smoothOrthoFrame_cov_skew (I := I) g x i j v]
      exact congrArg Neg.neg (g.symm x _ _))
    (connectionDifference (I := I) g g_bg x)
    (fun u w => connectionDifference_symm (I := I) g g_bg x u w)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
private theorem cov_sum (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {ι : Type*} (σ : ι → Π b : M, TangentSpace I b)
    (hσ : ∀ i, ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (σ i))) (s : Finset ι) (x : M) :
    cov.toFun (fun b : M => ∑ i ∈ s, σ i b) x = ∑ i ∈ s, cov.toFun (σ i) x := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp only [Finset.sum_empty]
    exact congrFun (CovariantDerivative.zero cov) x
  · intro a t ha ih
    have hsm : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (fun b : M => ∑ i ∈ t, σ i b)) :=
      ContMDiff.sum_section (fun i _ => hσ i)
    have hstep : (fun b : M => ∑ i ∈ insert a t, σ i b)
        = σ a + (fun b : M => ∑ i ∈ t, σ i b) := by
      funext b
      rw [Finset.sum_insert ha]
      rfl
    rw [hstep, cov.isCovariantDerivativeOnUniv.add ((hσ a x).mdifferentiableAt (by simp))
      ((hsm x).mdifferentiableAt (by simp)) (Set.mem_univ x), ih, Finset.sum_insert ha]

omit [InnerProductSpace ℝ E] [SigmaCompactSpace M] in
theorem deTurckVF_covDeriv_eq (g g_bg : SmoothRiemannianMetric I M) (x : M)
    (v : TangentSpace I x) :
    (LeviCivita (I := I) g).toFun
        (fun b : M => (deTurckVF (I := I) g g_bg : Π b : M, TangentSpace I b) b) x v =
      ∑ i : Fin (Module.finrank ℝ E),
        (covDerivConnectionDifference (I := I) g_bg g (smoothExtensionTangent (I := I) x v)
            (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i) x
          + (connectionDifference (I := I) g g_bg x
                (connectionDifference (I := I) g g_bg x (smoothOrthoFrame (I := I) g x i x)
                  (smoothOrthoFrame (I := I) g x i x)) v
              - connectionDifference (I := I) g g_bg x (smoothOrthoFrame (I := I) g x i x)
                  (connectionDifference (I := I) g g_bg x (smoothOrthoFrame (I := I) g x i x) v)
              - connectionDifference (I := I) g g_bg x
                  (connectionDifference (I := I) g g_bg x (smoothOrthoFrame (I := I) g x i x) v)
                  (smoothOrthoFrame (I := I) g x i x))) := by
  classical
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hXx : smoothExtensionTangent (I := I) x v x = v :=
    smoothExtensionTangent_eq (I := I) x v
  have hBsm : ∀ i : Fin (Module.finrank ℝ E),
      ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (smoothOrthoFrame (I := I) g x i)) := fun i =>
    smoothOrthoFrame_smooth (I := I) g x i
  have hσsm : ∀ i : Fin (Module.finrank ℝ E),
      ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
        (T% (diffSec (LeviCivita (I := I) g_bg) (LeviCivita (I := I) g)
          (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i))) := fun i =>
    diffSec_contMDiff (LeviCivita (I := I) g_bg) (LeviCivita (I := I) g) (hBsm i)
      (by simpa using hBsm i)
  have hW : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (T% (fun b : M => (deTurckVF (I := I) g g_bg : Π b : M, TangentSpace I b) b)) :=
    (deTurckVF (I := I) g g_bg).contMDiff
  have hSsm : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (T% (fun b : M => ∑ i : Fin (Module.finrank ℝ E),
        diffSec (LeviCivita (I := I) g_bg) (LeviCivita (I := I) g)
          (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i) b)) :=
    ContMDiff.sum_section (fun i _ => hσsm i)
  have hev : ∀ᶠ b in nhds x,
      (deTurckVF (I := I) g g_bg : Π b : M, TangentSpace I b) b =
        ∑ i : Fin (Module.finrank ℝ E),
          diffSec (LeviCivita (I := I) g_bg) (LeviCivita (I := I) g)
            (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i) b := by
    filter_upwards [smoothOrthoFrameNeighborhood_mem_nhds (I := I) (M := M) x] with b hb
    rw [deTurckVF_frame_trace (I := I) g g_bg b
      (fun i => smoothOrthoFrame (I := I) g x i b)
      (fun i j => smoothOrthoFrame_orthonormal (I := I) g x hb i j)]
    exact Finset.sum_congr rfl fun i _ => rfl
  have hcongr := (LeviCivita (I := I) g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (σ := fun b : M => (deTurckVF (I := I) g g_bg : Π b : M, TangentSpace I b) b)
    (σ' := fun b : M => ∑ i : Fin (Module.finrank ℝ E),
      diffSec (LeviCivita (I := I) g_bg) (LeviCivita (I := I) g)
        (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i) b)
    ((hW x).mdifferentiableAt (by simp)) ((hSsm x).mdifferentiableAt (by simp))
    Filter.univ_mem hev
  rw [hcongr, cov_sum (I := I) (LeviCivita (I := I) g)
    (fun i : Fin (Module.finrank ℝ E) =>
      diffSec (LeviCivita (I := I) g_bg) (LeviCivita (I := I) g)
        (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i))
    hσsm Finset.univ x, sum_apply]
  have hper : ∀ i : Fin (Module.finrank ℝ E),
      (LeviCivita (I := I) g).toFun
          (diffSec (LeviCivita (I := I) g_bg) (LeviCivita (I := I) g)
            (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i)) x v =
        (covDerivConnectionDifference (I := I) g_bg g (smoothExtensionTangent (I := I) x v)
            (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i) x
          + (connectionDifference (I := I) g g_bg x
                (connectionDifference (I := I) g g_bg x (smoothOrthoFrame (I := I) g x i x)
                  (smoothOrthoFrame (I := I) g x i x)) v
              - connectionDifference (I := I) g g_bg x (smoothOrthoFrame (I := I) g x i x)
                  (connectionDifference (I := I) g g_bg x (smoothOrthoFrame (I := I) g x i x) v)
              - connectionDifference (I := I) g g_bg x
                  (connectionDifference (I := I) g g_bg x (smoothOrthoFrame (I := I) g x i x) v)
                  (smoothOrthoFrame (I := I) g x i x)))
        + (connectionDifference (I := I) g g_bg x (smoothOrthoFrame (I := I) g x i x)
              ((LeviCivita (I := I) g).toFun (smoothOrthoFrame (I := I) g x i) x v)
            + connectionDifference (I := I) g g_bg x
                ((LeviCivita (I := I) g).toFun (smoothOrthoFrame (I := I) g x i) x v)
                (smoothOrthoFrame (I := I) g x i x)) := by
    intro i
    have hkey := connectionDifference_outerCovDeriv_eq (I := I) g g_bg
      (X := smoothExtensionTangent (I := I) x v)
      (Y := smoothOrthoFrame (I := I) g x i) (Z := smoothOrthoFrame (I := I) g x i)
      (hBsm i) (hBsm i) x
    rw [hXx] at hkey
    have hcov : covApply (LeviCivita (I := I) g) (smoothExtensionTangent (I := I) x v)
        (smoothOrthoFrame (I := I) g x i) x =
        (LeviCivita (I := I) g).toFun (smoothOrthoFrame (I := I) g x i) x v := by
      rw [covApply_apply, hXx]
    rw [hcov] at hkey
    linear_combination (norm := abel) hkey
  have hcorr2 : ∑ i : Fin (Module.finrank ℝ E),
      connectionDifference (I := I) g g_bg x
        ((LeviCivita (I := I) g).toFun (smoothOrthoFrame (I := I) g x i) x v)
        (smoothOrthoFrame (I := I) g x i x) = 0 :=
    frameCorrection_vanish (I := I) g g_bg x v
  have hcorr1 : ∑ i : Fin (Module.finrank ℝ E),
      connectionDifference (I := I) g g_bg x (smoothOrthoFrame (I := I) g x i x)
        ((LeviCivita (I := I) g).toFun (smoothOrthoFrame (I := I) g x i) x v) = 0 := by
    rw [Finset.sum_congr rfl
      (fun i _ => connectionDifference_symm (I := I) g g_bg x (smoothOrthoFrame (I := I) g x i x)
        ((LeviCivita (I := I) g).toFun (smoothOrthoFrame (I := I) g x i) x v))]
    exact hcorr2
  have hcorr : ∑ i : Fin (Module.finrank ℝ E),
      (connectionDifference (I := I) g g_bg x (smoothOrthoFrame (I := I) g x i x)
            ((LeviCivita (I := I) g).toFun (smoothOrthoFrame (I := I) g x i) x v)
          + connectionDifference (I := I) g g_bg x
              ((LeviCivita (I := I) g).toFun (smoothOrthoFrame (I := I) g x i) x v)
              (smoothOrthoFrame (I := I) g x i x)) = 0 := by
    rw [Finset.sum_add_distrib, hcorr1, hcorr2, add_zero]
  rw [Finset.sum_congr rfl (fun i _ => hper i), Finset.sum_add_distrib,
    Finset.sum_add_distrib, hcorr, add_zero]

end DeTurck
end PDE
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Metric/DeTurck/CovariantDerivative.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Bounds/Uniform/Curvature/LowJets.lean ======
section


open DifferentialGeometry.SmoothRiemannianMetric
  (abs_metric_inner_le_sqrt_metric_quadratic)

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness

namespace DifferentialGeometry
namespace PDE
namespace RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E


omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma gBase_le_scaled (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hcomp : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v)
    (x : M) (v : TangentSpace I x) :
    gBase.inner x v v ≤ Λ * g₀.inner x v v := by
  have hΛ0 : (0 : ℝ) < Λ := lt_of_lt_of_le one_pos hΛ
  have hz := mul_le_mul_of_nonneg_left (hcomp x v).1 hΛ0.le
  rwa [← mul_assoc, mul_inv_cancel₀ hΛ0.ne', one_mul] at hz

theorem uniformRicSup
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ) (hΛ2 : Λ < 2)
    (hcomp : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v)
    (hjet1 : MetricCovDerivOrderBoundOn Set.univ 1 g₀ gBase Λ)
    (hjet2 : MetricCovDerivOrderBoundOn Set.univ 2 g₀ gBase Λ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (x : M) (v : TangentSpace I x),
        g₀.inner x (ricEndoRaisedFib (I := I) g₀ x v)
            (ricEndoRaisedFib (I := I) g₀ x v) ≤
          C ^ 2 * g₀.inner x v v := by
  classical
  have hΛ0 : (0 : ℝ) < Λ := lt_of_lt_of_le one_pos hΛ
  have hΛ1 : (0 : ℝ) ≤ Λ - 1 := by linarith
  have hB0 : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) * (Λ - 1) + 2 * Λ :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) hΛ1) (by linarith)
  obtain ⟨C, hC0, hC⟩ :=
    exists_ricEndoRaisedFib_perturbed_gQuadratic_le_of_jetEnvelope (I := I) (M := M)
      gBase (δ₀ := Λ - 1) (by linarith : Λ - 1 < 1)
      ((Module.finrank ℝ E : ℝ) * (Λ - 1) + 2 * Λ) hB0
  refine ⟨Λ * C, mul_nonneg hΛ0.le hC0, ?_⟩
  intro x v
  have hbase := hC g₀ (metricDifferenceCcTensor (I := I) (M := M) gBase g₀) (δ := Λ - 1)
    (le_of_eq (max_eq_left hΛ1).symm)
    (metricDifference_gFibreOpBound (I := I) (M := M) gBase g₀ hΛ hcomp)
    (fun y a b => metricDifference_tie (I := I) (M := M) gBase g₀ y a b) x
    (metricDifference_jetEnvelope (I := I) (M := M) gBase g₀ hΛ hcomp hjet1 hjet2 x) v
  set R : TangentSpace I x := ricEndoRaisedFib (I := I) g₀ x v with hR
  have hout : g₀.inner x R R ≤ Λ * gBase.inner x R R := (hcomp x R).2
  have hin : gBase.inner x v v ≤ Λ * g₀.inner x v v :=
    gBase_le_scaled (I := I) (M := M) gBase g₀ hΛ hcomp x v
  calc g₀.inner x R R
      ≤ Λ * gBase.inner x R R := hout
    _ ≤ Λ * (C ^ 2 * gBase.inner x v v) := mul_le_mul_of_nonneg_left hbase hΛ0.le
    _ ≤ Λ * (C ^ 2 * (Λ * g₀.inner x v v)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hin (sq_nonneg C)) hΛ0.le
    _ = (Λ * C) ^ 2 * g₀.inner x v v := by ring

attribute [-instance] Tensor0SBundle.tensorRSSpaceNormedAddCommGroup
  Tensor0SBundle.tensorRSSpaceNormedSpace in
noncomputable def connectionDifferenceZeroC (Λ : ℝ) : ℝ :=
  3 / 2 * Λ ^ 3 * Λ

attribute [-instance] Tensor0SBundle.tensorRSSpaceNormedAddCommGroup
  Tensor0SBundle.tensorRSSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem connectionDifferenceSup_le
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hcomp : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v)
    (hjet1 : MetricCovDerivOrderBoundOn Set.univ 1 g₀ gBase Λ) :
    ∀ (x : M) (v w : TangentSpace I x),
      Real.sqrt (gBase.inner x
          (DifferentialGeometry.PDE.DeTurck.connectionDifference (I := I) g₀ gBase x v w)
          (DifferentialGeometry.PDE.DeTurck.connectionDifference (I := I) g₀ gBase x v w)) ≤
        connectionDifferenceZeroC Λ * Real.sqrt (gBase.inner x v v) *
          Real.sqrt (gBase.inner x w w) := by
  have hEq : MetricUniformEquivalentOn (I := I) Set.univ gBase g₀ Λ :=
    ⟨hΛ, fun x _ => hcomp x⟩
  intro x v w
  have h := connectionDifference_gJet_le (I := I) hEq hjet1 (Set.mem_univ x) w v
  unfold DifferentialGeometry.PDE.DeTurck.connectionDifference
    DifferentialGeometry.Geometry.Connection.LeviCivita
  simpa [connectionDifferenceZeroC, mul_assoc, mul_left_comm, mul_comm] using h

attribute [-instance] Tensor0SBundle.tensorRSSpaceNormedAddCommGroup
  Tensor0SBundle.tensorRSSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem uniformConnectionDifferenceSup
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hcomp : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v)
    (hjet1 : MetricCovDerivOrderBoundOn Set.univ 1 g₀ gBase Λ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (x : M) (v w : TangentSpace I x),
        Real.sqrt (gBase.inner x
            (DifferentialGeometry.PDE.DeTurck.connectionDifference (I := I) g₀ gBase x v w)
            (DifferentialGeometry.PDE.DeTurck.connectionDifference (I := I) g₀ gBase x v w)) ≤
          C * Real.sqrt (gBase.inner x v v) * Real.sqrt (gBase.inner x w w) := by
  refine ⟨connectionDifferenceZeroC Λ, ?_, ?_⟩
  · dsimp [connectionDifferenceZeroC]
    positivity
  · exact connectionDifferenceSup_le (I := I) (M := M) gBase g₀ hΛ hcomp hjet1

attribute [-instance] Tensor0SBundle.tensorRSSpaceNormedAddCommGroup
  Tensor0SBundle.tensorRSSpaceNormedSpace in
noncomputable def connectionDifferenceOneC (Λ : ℝ) : ℝ :=
  3 / 2 * Λ ^ 4 * (Λ + Λ * Λ ^ 2)

attribute [-instance] Tensor0SBundle.tensorRSSpaceNormedAddCommGroup
  Tensor0SBundle.tensorRSSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] in
theorem covConnectionDifference_le
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hcomp : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v)
    (hjet1 : MetricCovDerivOrderBoundOn Set.univ 1 g₀ gBase Λ)
    (hjet2 : MetricCovDerivOrderBoundOn Set.univ 2 g₀ gBase Λ) :
    ∀ (x : M) (v w u : TangentSpace I x),
      Real.sqrt (gBase.inner x
          (covDerivConnectionDifference (I := I) gBase g₀
              (smoothExtensionTangent (I := I) x v)
              (smoothExtensionTangent (I := I) x w)
              (smoothExtensionTangent (I := I) x u) x)
          (covDerivConnectionDifference (I := I) gBase g₀
              (smoothExtensionTangent (I := I) x v)
              (smoothExtensionTangent (I := I) x w)
              (smoothExtensionTangent (I := I) x u) x)) ≤
        connectionDifferenceOneC Λ * Real.sqrt (gBase.inner x v v) *
          Real.sqrt (gBase.inner x w w) * Real.sqrt (gBase.inner x u u) := by
  have hEq : MetricUniformEquivalentOn (I := I) Set.univ gBase g₀ Λ :=
    ⟨hΛ, fun x _ => hcomp x⟩
  intro x v w u
  simpa [connectionDifferenceOneC] using
    covDerivConnectionDifference_gJet_le (I := I) hEq hjet1 hjet2
      (Set.mem_univ x) v w u

attribute [-instance] Tensor0SBundle.tensorRSSpaceNormedAddCommGroup
  Tensor0SBundle.tensorRSSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] in
theorem uniformCovConnectionDifferenceSup
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hcomp : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v)
    (hjet1 : MetricCovDerivOrderBoundOn Set.univ 1 g₀ gBase Λ)
    (hjet2 : MetricCovDerivOrderBoundOn Set.univ 2 g₀ gBase Λ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (x : M) (v w u : TangentSpace I x),
        Real.sqrt (gBase.inner x
            (covDerivConnectionDifference (I := I) gBase g₀
                (smoothExtensionTangent (I := I) x v)
                (smoothExtensionTangent (I := I) x w)
                (smoothExtensionTangent (I := I) x u) x)
            (covDerivConnectionDifference (I := I) gBase g₀
                (smoothExtensionTangent (I := I) x v)
                (smoothExtensionTangent (I := I) x w)
                (smoothExtensionTangent (I := I) x u) x)) ≤
          C * Real.sqrt (gBase.inner x v v) * Real.sqrt (gBase.inner x w w) *
            Real.sqrt (gBase.inner x u u) := by
  refine ⟨connectionDifferenceOneC Λ, ?_, ?_⟩
  · dsimp [connectionDifferenceOneC]
    positivity
  · exact covConnectionDifference_le (I := I) (M := M) gBase g₀
      hΛ hcomp hjet1 hjet2


noncomputable def ricciZeroC (Λ Kb : ℝ) : ℝ :=
  (Module.finrank ℝ E : ℝ) *
    (Λ ^ 2 * (riemannDiffC Λ Λ Λ + Real.sqrt Kb))


omit [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] in
theorem ricciBilin_of
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {Kb : ℝ} (hKb0 : 0 ≤ Kb)
    (hKb : ∀ (x : M) (v w u : TangentSpace I x),
      gBase.inner x (riemannOp (cov := LeviCivita (I := I) gBase) x v w u)
          (riemannOp (cov := LeviCivita (I := I) gBase) x v w u) ≤
        Kb * gBase.inner x v v * gBase.inner x w w * gBase.inner x u u)
    (hcomp : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v)
    (hjet1 : MetricCovDerivOrderBoundOn Set.univ 1 g₀ gBase Λ)
    (hjet2 : MetricCovDerivOrderBoundOn Set.univ 2 g₀ gBase Λ) :
    ∀ (x : M) (v w : TangentSpace I x),
      |ricciTensor (I := I) g₀ x v w| ≤
        ricciZeroC (E := E) Λ Kb * Real.sqrt (g₀.inner x v v) *
          Real.sqrt (g₀.inner x w w) := by
  classical
  let F : ℝ := Λ ^ 2 * (riemannDiffC Λ Λ Λ + Real.sqrt Kb)
  have hCd0 : 0 ≤ riemannDiffC Λ Λ Λ := by
    unfold riemannDiffC
    positivity
  have hF0 : 0 ≤ F :=
    mul_nonneg (sq_nonneg _) (add_nonneg hCd0 (Real.sqrt_nonneg _))
  have hF := uniformCurvSup_of (I := I) (M := M) gBase g₀ hΛ
    hKb0 hKb hcomp hjet1 hjet2
  intro x v w
  let B : Fin (Module.finrank ℝ E) → TangentSpace I x :=
    fun i => smoothOrthoFrame (I := I) g₀ x i x
  have hB : ∀ i j : Fin (Module.finrank ℝ E),
      g₀.inner x (B i) (B j) = if i = j then (1 : ℝ) else 0 := by
    intro i j
    exact smoothOrthoFrame_orthonormal_at_center (I := I) g₀ x i j
  rw [ricciTensor_eq_orthonormal_trace (I := I) g₀ x v w B hB]
  calc
    |∑ i, g₀.inner x
        (riemannOp (cov := LeviCivita (I := I) g₀) x (B i) v w) (B i)|
        ≤ ∑ i, |g₀.inner x
          (riemannOp (cov := LeviCivita (I := I) g₀) x (B i) v w) (B i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℝ E),
        F * Real.sqrt (g₀.inner x v v) * Real.sqrt (g₀.inner x w w) := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      set R : TangentSpace I x :=
        riemannOp (cov := LeviCivita (I := I) g₀) x (B i) v w with hR
      have hBii : g₀.inner x (B i) (B i) = 1 := by
        rw [hB i i]
        simp
      have hRR : g₀.inner x R R ≤
          F ^ 2 * g₀.inner x v v * g₀.inner x w w := by
        have h := hF x (B i) v w
        rw [← hR, hBii] at h
        simpa only [mul_one] using h
      have hv0 : 0 ≤ g₀.inner x v v :=
        metric_inner_self_nonneg (I := I) (M := M) g₀ x v
      have hw0 : 0 ≤ g₀.inner x w w :=
        metric_inner_self_nonneg (I := I) (M := M) g₀ x w
      have hsqrt : Real.sqrt (g₀.inner x R R) ≤
          F * Real.sqrt (g₀.inner x v v) *
            Real.sqrt (g₀.inner x w w) := by
        have heq : F ^ 2 * g₀.inner x v v * g₀.inner x w w =
            (F * Real.sqrt (g₀.inner x v v) *
              Real.sqrt (g₀.inner x w w)) ^ 2 := by
          calc
            F ^ 2 * g₀.inner x v v * g₀.inner x w w =
                F ^ 2 * Real.sqrt (g₀.inner x v v) ^ 2 *
                  Real.sqrt (g₀.inner x w w) ^ 2 := by
              rw [Real.sq_sqrt hv0, Real.sq_sqrt hw0]
            _ = (F * Real.sqrt (g₀.inner x v v) *
                Real.sqrt (g₀.inner x w w)) ^ 2 := by ring
        rw [heq] at hRR
        have h := Real.sqrt_le_sqrt hRR
        rwa [Real.sqrt_sq
          (mul_nonneg (mul_nonneg hF0 (Real.sqrt_nonneg _))
            (Real.sqrt_nonneg _))] at h
      change |g₀.inner x R (B i)| ≤ _
      calc
        |g₀.inner x R (B i)| ≤
            Real.sqrt (g₀.inner x R R) *
              Real.sqrt (g₀.inner x (B i) (B i)) :=
          abs_metric_inner_le_sqrt_metric_quadratic
            (I := I) (M := M) g₀ x R (B i)
        _ = Real.sqrt (g₀.inner x R R) := by
          rw [hBii]
          simp
        _ ≤ _ := hsqrt
    _ = ricciZeroC (E := E) Λ Kb *
        Real.sqrt (g₀.inner x v v) * Real.sqrt (g₀.inner x w w) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp [ricciZeroC, F]
      ring


theorem uniformRicBilin
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hcomp : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v)
    (hjet1 : MetricCovDerivOrderBoundOn Set.univ 1 g₀ gBase Λ)
    (hjet2 : MetricCovDerivOrderBoundOn Set.univ 2 g₀ gBase Λ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (x : M) (v w : TangentSpace I x),
        |ricciTensor (I := I) g₀ x v w| ≤
          C * Real.sqrt (g₀.inner x v v) * Real.sqrt (g₀.inner x w w) := by
  obtain ⟨Kb, hKb0, hKb⟩ :=
    exists_uniform_riemannOp_LeviCivita_gNorm_bound (I := I) (M := M) gBase
  have hCd0 : 0 ≤ riemannDiffC Λ Λ Λ := by
    unfold riemannDiffC
    positivity
  refine ⟨ricciZeroC (E := E) Λ Kb, ?_, ?_⟩
  · dsimp [ricciZeroC]
    exact mul_nonneg (Nat.cast_nonneg _) <|
      mul_nonneg (sq_nonneg _) (add_nonneg hCd0 (Real.sqrt_nonneg _))
  · exact ricciBilin_of (I := I) (M := M) gBase g₀ hΛ
      hKb0 hKb hcomp hjet1 hjet2

end RicciFlow
end PDE
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Bounds/Uniform/Curvature/LowJets.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Bounds/Uniform/DeTurck/RHS.lean ======
section


open DifferentialGeometry.SmoothRiemannianMetric
  (abs_metric_inner_le_sqrt_metric_quadratic)
open DifferentialGeometry.TensorMetric
  (riemannianFiberNormSq)

set_option autoImplicit false


noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness

namespace DifferentialGeometry
namespace PDE
namespace RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E


omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem covDerivConnectionDifference_tens (g₂ g₁ : SmoothRiemannianMetric I M) (x : M)
    (X Y Z X' Y' Z' : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hX : X x = X' x) (hY : Y x = Y' x) (hZ : Z x = Z' x) :
    covDerivConnectionDifference (I := I) g₂ g₁ X Y Z x =
      covDerivConnectionDifference (I := I) g₂ g₁ X' Y' Z' x := by
  classical
  have hflat : ∀ p q : TangentSpace I x,
      (g0FlatCLM (I := I) g₂ x p) (fun _ : Fin 1 => q) = g₂.inner x p q := by
    intro p q
    rw [show (g0FlatCLM (I := I) g₂ x p) (fun _ : Fin 1 => q) =
        cotangentToDual (I := I) (x := x) (g0FlatCLM (I := I) g₂ x p) q from
      (cotangentToDual_apply (I := I) (x := x) _ _).symm]
    rw [cotangentToDual_g0FlatCLM (I := I) g₂ x p q]
  obtain ⟨om, hom⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
    (F := Tensor0SModel 1 ℝ E) (V := fun y : M => Tensor0SSpace 1 I y) x
    (g0FlatCLM (I := I) g₂ x
      (covDerivConnectionDifference (I := I) g₂ g₁ X Y Z x - covDerivConnectionDifference (I := I) g₂ g₁ X' Y' Z' x))
  have h1 := connectionDifferenceSection_covGrad_eq_covDerivConnectionDifference (I := I) g₁ g₂ om X Z Y x
  have h2 := connectionDifferenceSection_covGrad_eq_covDerivConnectionDifference (I := I) g₁ g₂ om X' Z' Y' x
  rw [hX, hY, hZ] at h1
  have h3 : om x (fun _ : Fin 1 => covDerivConnectionDifference (I := I) g₂ g₁ X Y Z x) =
      om x (fun _ : Fin 1 => covDerivConnectionDifference (I := I) g₂ g₁ X' Y' Z' x) := by
    rw [← h1, h2]
  rw [hom, hflat, hflat] at h3
  have hz : g₂.inner x
      (covDerivConnectionDifference (I := I) g₂ g₁ X Y Z x - covDerivConnectionDifference (I := I) g₂ g₁ X' Y' Z' x)
      (covDerivConnectionDifference (I := I) g₂ g₁ X Y Z x -
        covDerivConnectionDifference (I := I) g₂ g₁ X' Y' Z' x) = 0 := by
    rw [map_sub, h3, sub_self]
  by_contra hne
  exact absurd hz (ne_of_gt (g₂.pos x _ (sub_ne_zero.mpr hne)))


omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem rhsTermBound (gBase g₀ : SmoothRiemannianMetric I M) {Λ C₀ C₁ : ℝ}
    (hΛ : 1 ≤ Λ) (hC₀0 : 0 ≤ C₀) (hC₁0 : 0 ≤ C₁)
    (hcomp : ∀ (y : M) (u : TangentSpace I y),
      Λ⁻¹ * gBase.inner y u u ≤ g₀.inner y u u ∧
        g₀.inner y u u ≤ Λ * gBase.inner y u u)
    (hC₀ : ∀ (y : M) (p q : TangentSpace I y),
      Real.sqrt (gBase.inner y
          (DifferentialGeometry.PDE.DeTurck.connectionDifference (I := I) g₀ gBase y p q)
          (DifferentialGeometry.PDE.DeTurck.connectionDifference (I := I) g₀ gBase y p q)) ≤
        C₀ * Real.sqrt (gBase.inner y p p) * Real.sqrt (gBase.inner y q q))
    (hC₁ : ∀ (y : M) (p q r : TangentSpace I y),
      Real.sqrt (gBase.inner y
          (covDerivConnectionDifference (I := I) gBase g₀
            (smoothExtensionTangent (I := I) y p)
            (smoothExtensionTangent (I := I) y q)
            (smoothExtensionTangent (I := I) y r) y)
          (covDerivConnectionDifference (I := I) gBase g₀
            (smoothExtensionTangent (I := I) y p)
            (smoothExtensionTangent (I := I) y q)
            (smoothExtensionTangent (I := I) y r) y)) ≤
        C₁ * Real.sqrt (gBase.inner y p p) * Real.sqrt (gBase.inner y q q) *
          Real.sqrt (gBase.inner y r r))
    (x : M) (v w b : TangentSpace I x) (hb : g₀.inner x b b = 1) :
    |g₀.inner x
        (covDerivConnectionDifference (I := I) gBase g₀ (smoothExtensionTangent (I := I) x v)
            (smoothExtensionTangent (I := I) x b) (smoothExtensionTangent (I := I) x b) x
          + (DifferentialGeometry.PDE.DeTurck.connectionDifference (I := I) g₀ gBase x
                (DifferentialGeometry.PDE.DeTurck.connectionDifference (I := I) g₀ gBase x b b) v
              - DifferentialGeometry.PDE.DeTurck.connectionDifference (I := I) g₀ gBase x b
                  (DifferentialGeometry.PDE.DeTurck.connectionDifference (I := I) g₀ gBase x b v)
              - DifferentialGeometry.PDE.DeTurck.connectionDifference (I := I) g₀ gBase x
                  (DifferentialGeometry.PDE.DeTurck.connectionDifference (I := I) g₀ gBase x b v) b)) w|
      ≤ (C₁ + 3 * C₀ ^ 2) * Λ ^ 4 * Real.sqrt (g₀.inner x v v) *
          Real.sqrt (g₀.inner x w w) := by
  classical
  have hΛ0 : (0 : ℝ) < Λ := lt_of_lt_of_le one_pos hΛ
  have hsqΛ : Real.sqrt Λ ≤ Λ := by
    have h1 : (1 : ℝ) ≤ Real.sqrt Λ := by
      rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
      exact Real.sqrt_le_sqrt hΛ
    nlinarith [Real.sq_sqrt hΛ0.le, Real.sqrt_nonneg Λ]
  have hcross : ∀ u : TangentSpace I x,
      Real.sqrt (gBase.inner x u u) ≤ Λ * Real.sqrt (g₀.inner x u u) := by
    intro u
    have h1 : gBase.inner x u u ≤ Λ * g₀.inner x u u := by
      have hz := mul_le_mul_of_nonneg_left (hcomp x u).1 hΛ0.le
      rwa [← mul_assoc, mul_inv_cancel₀ hΛ0.ne', one_mul] at hz
    calc Real.sqrt (gBase.inner x u u) ≤ Real.sqrt (Λ * g₀.inner x u u) :=
          Real.sqrt_le_sqrt h1
      _ = Real.sqrt Λ * Real.sqrt (g₀.inner x u u) := Real.sqrt_mul hΛ0.le _
      _ ≤ Λ * Real.sqrt (g₀.inner x u u) :=
          mul_le_mul_of_nonneg_right hsqΛ (Real.sqrt_nonneg _)
  have hcross' : ∀ u : TangentSpace I x,
      Real.sqrt (g₀.inner x u u) ≤ Λ * Real.sqrt (gBase.inner x u u) := by
    intro u
    calc Real.sqrt (g₀.inner x u u) ≤ Real.sqrt (Λ * gBase.inner x u u) :=
          Real.sqrt_le_sqrt (hcomp x u).2
      _ = Real.sqrt Λ * Real.sqrt (gBase.inner x u u) := Real.sqrt_mul hΛ0.le _
      _ ≤ Λ * Real.sqrt (gBase.inner x u u) :=
          mul_le_mul_of_nonneg_right hsqΛ (Real.sqrt_nonneg _)
  have hbB : Real.sqrt (gBase.inner x b b) ≤ Λ := by
    have := hcross b
    rwa [hb, Real.sqrt_one, mul_one] at this
  have hvB : Real.sqrt (gBase.inner x v v) ≤ Λ * Real.sqrt (g₀.inner x v v) := hcross v
  have hSv0 : (0 : ℝ) ≤ Real.sqrt (g₀.inner x v v) := Real.sqrt_nonneg _
  have hSw0 : (0 : ℝ) ≤ Real.sqrt (g₀.inner x w w) := Real.sqrt_nonneg _
  have hpair : ∀ (Y : TangentSpace I x) (c : ℝ),
      Real.sqrt (gBase.inner x Y Y) ≤ c →
      |g₀.inner x Y w| ≤ Λ * c * Real.sqrt (g₀.inner x w w) := by
    intro Y c hc
    refine le_trans (abs_metric_inner_le_sqrt_metric_quadratic (I := I) (M := M) g₀ x Y w) ?_
    exact mul_le_mul_of_nonneg_right
      (le_trans (hcross' Y) (mul_le_mul_of_nonneg_left hc hΛ0.le)) (Real.sqrt_nonneg _)
  have hAle : ∀ (p q : TangentSpace I x) (cp cq : ℝ), 0 ≤ cp →
      Real.sqrt (gBase.inner x p p) ≤ cp → Real.sqrt (gBase.inner x q q) ≤ cq →
      Real.sqrt (gBase.inner x
          (DifferentialGeometry.PDE.DeTurck.connectionDifference (I := I) g₀ gBase x p q)
          (DifferentialGeometry.PDE.DeTurck.connectionDifference (I := I) g₀ gBase x p q)) ≤
        C₀ * cp * cq := by
    intro p q cp cq hcp hp hq
    refine le_trans (hC₀ x p q) ?_
    calc C₀ * Real.sqrt (gBase.inner x p p) * Real.sqrt (gBase.inner x q q)
        ≤ C₀ * cp * Real.sqrt (gBase.inner x q q) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hC₀0) (Real.sqrt_nonneg _)
      _ ≤ C₀ * cp * cq := mul_le_mul_of_nonneg_left hq (mul_nonneg hC₀0 hcp)
  have hCbound : Real.sqrt (gBase.inner x
      (covDerivConnectionDifference (I := I) gBase g₀ (smoothExtensionTangent (I := I) x v)
        (smoothExtensionTangent (I := I) x b) (smoothExtensionTangent (I := I) x b) x)
      (covDerivConnectionDifference (I := I) gBase g₀ (smoothExtensionTangent (I := I) x v)
        (smoothExtensionTangent (I := I) x b) (smoothExtensionTangent (I := I) x b) x)) ≤
      C₁ * Λ ^ 3 * Real.sqrt (g₀.inner x v v) := by
    refine le_trans (hC₁ x v b b) ?_
    have h1 : C₁ * Real.sqrt (gBase.inner x v v) ≤ C₁ * (Λ * Real.sqrt (g₀.inner x v v)) :=
      mul_le_mul_of_nonneg_left hvB hC₁0
    have hbase0 : (0 : ℝ) ≤ C₁ * (Λ * Real.sqrt (g₀.inner x v v)) :=
      mul_nonneg hC₁0 (mul_nonneg hΛ0.le hSv0)
    calc C₁ * Real.sqrt (gBase.inner x v v) * Real.sqrt (gBase.inner x b b) *
            Real.sqrt (gBase.inner x b b)
        ≤ C₁ * (Λ * Real.sqrt (g₀.inner x v v)) * Real.sqrt (gBase.inner x b b) *
            Real.sqrt (gBase.inner x b b) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
      _ ≤ C₁ * (Λ * Real.sqrt (g₀.inner x v v)) * Λ * Real.sqrt (gBase.inner x b b) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hbB hbase0) (Real.sqrt_nonneg _)
      _ ≤ C₁ * (Λ * Real.sqrt (g₀.inner x v v)) * Λ * Λ :=
          mul_le_mul_of_nonneg_left hbB (mul_nonneg hbase0 hΛ0.le)
      _ = C₁ * Λ ^ 3 * Real.sqrt (g₀.inner x v v) := by ring
  have hPbound : Real.sqrt (gBase.inner x
      (DifferentialGeometry.PDE.DeTurck.connectionDifference (I := I) g₀ gBase x b b)
      (DifferentialGeometry.PDE.DeTurck.connectionDifference (I := I) g₀ gBase x b b)) ≤
      C₀ * Λ * Λ :=
    hAle b b Λ Λ hΛ0.le hbB hbB
  have hRbound : Real.sqrt (gBase.inner x
      (DifferentialGeometry.PDE.DeTurck.connectionDifference (I := I) g₀ gBase x b v)
      (DifferentialGeometry.PDE.DeTurck.connectionDifference (I := I) g₀ gBase x b v)) ≤
      C₀ * Λ * (Λ * Real.sqrt (g₀.inner x v v)) :=
    hAle b v Λ (Λ * Real.sqrt (g₀.inner x v v)) hΛ0.le hbB hvB
  have hQ1 : Real.sqrt (gBase.inner x
      (DifferentialGeometry.PDE.DeTurck.connectionDifference (I := I) g₀ gBase x
        (DifferentialGeometry.PDE.DeTurck.connectionDifference (I := I) g₀ gBase x b b) v)
      (DifferentialGeometry.PDE.DeTurck.connectionDifference (I := I) g₀ gBase x
        (DifferentialGeometry.PDE.DeTurck.connectionDifference (I := I) g₀ gBase x b b) v)) ≤
      C₀ ^ 2 * Λ ^ 3 * Real.sqrt (g₀.inner x v v) := by
    have h := hAle _ v (C₀ * Λ * Λ) (Λ * Real.sqrt (g₀.inner x v v))
      (by positivity) hPbound hvB
    calc _ ≤ C₀ * (C₀ * Λ * Λ) * (Λ * Real.sqrt (g₀.inner x v v)) := h
      _ = C₀ ^ 2 * Λ ^ 3 * Real.sqrt (g₀.inner x v v) := by ring
  have hQ2 : Real.sqrt (gBase.inner x
      (DifferentialGeometry.PDE.DeTurck.connectionDifference (I := I) g₀ gBase x b
        (DifferentialGeometry.PDE.DeTurck.connectionDifference (I := I) g₀ gBase x b v))
      (DifferentialGeometry.PDE.DeTurck.connectionDifference (I := I) g₀ gBase x b
        (DifferentialGeometry.PDE.DeTurck.connectionDifference (I := I) g₀ gBase x b v))) ≤
      C₀ ^ 2 * Λ ^ 3 * Real.sqrt (g₀.inner x v v) := by
    have h := hAle b _ Λ (C₀ * Λ * (Λ * Real.sqrt (g₀.inner x v v))) hΛ0.le hbB hRbound
    calc _ ≤ C₀ * Λ * (C₀ * Λ * (Λ * Real.sqrt (g₀.inner x v v))) := h
      _ = C₀ ^ 2 * Λ ^ 3 * Real.sqrt (g₀.inner x v v) := by ring
  have hQ3 : Real.sqrt (gBase.inner x
      (DifferentialGeometry.PDE.DeTurck.connectionDifference (I := I) g₀ gBase x
        (DifferentialGeometry.PDE.DeTurck.connectionDifference (I := I) g₀ gBase x b v) b)
      (DifferentialGeometry.PDE.DeTurck.connectionDifference (I := I) g₀ gBase x
        (DifferentialGeometry.PDE.DeTurck.connectionDifference (I := I) g₀ gBase x b v) b)) ≤
      C₀ ^ 2 * Λ ^ 3 * Real.sqrt (g₀.inner x v v) := by
    have h := hAle _ b (C₀ * Λ * (Λ * Real.sqrt (g₀.inner x v v))) Λ
      (by positivity) hRbound hbB
    calc _ ≤ C₀ * (C₀ * Λ * (Λ * Real.sqrt (g₀.inner x v v))) * Λ := h
      _ = C₀ ^ 2 * Λ ^ 3 * Real.sqrt (g₀.inner x v v) := by ring
  have hadd1 : ∀ p q : TangentSpace I x,
      g₀.inner x (p + q) w = g₀.inner x p w + g₀.inner x q w := by
    intro p q; rw [map_add, add_apply]
  have hsub1 : ∀ p q : TangentSpace I x,
      g₀.inner x (p - q) w = g₀.inner x p w - g₀.inner x q w := by
    intro p q; rw [map_sub, sub_apply]
  rw [hadd1, hsub1, hsub1]
  rcases abs_le.mp (hpair _ _ hCbound) with ⟨h1l, h1r⟩
  rcases abs_le.mp (hpair _ _ hQ1) with ⟨h2l, h2r⟩
  rcases abs_le.mp (hpair _ _ hQ2) with ⟨h3l, h3r⟩
  rcases abs_le.mp (hpair _ _ hQ3) with ⟨h4l, h4r⟩
  refine abs_le.mpr ⟨by nlinarith, by nlinarith⟩


noncomputable def vfZeroC (Λ : ℝ) : ℝ :=
  (Module.finrank ℝ E : ℝ) *
    ((connectionDifferenceOneC Λ + 3 * connectionDifferenceZeroC Λ ^ 2) * Λ ^ 4)


omit [SigmaCompactSpace M] in
theorem uniformCovDerivVF_of
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hcomp : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v)
    (hjet1 : MetricCovDerivOrderBoundOn Set.univ 1 g₀ gBase Λ)
    (hjet2 : MetricCovDerivOrderBoundOn Set.univ 2 g₀ gBase Λ) :
    ∀ (x : M) (v w : TangentSpace I x),
      |g₀.inner x ((LeviCivita (I := I) g₀).toFun
          (fun b : M => (DifferentialGeometry.PDE.DeTurck.deTurckVF (I := I) g₀ gBase :
            Π b : M, TangentSpace I b) b) x v) w| ≤
        vfZeroC (E := E) Λ * Real.sqrt (g₀.inner x v v) *
          Real.sqrt (g₀.inner x w w) := by
  classical
  let C₀ : ℝ := connectionDifferenceZeroC Λ
  let C₁ : ℝ := connectionDifferenceOneC Λ
  have hC₀0 : 0 ≤ C₀ := by
    dsimp [C₀, connectionDifferenceZeroC]
    positivity
  have hC₁0 : 0 ≤ C₁ := by
    dsimp [C₁, connectionDifferenceOneC]
    positivity
  have hC₀ := connectionDifferenceSup_le (I := I) (M := M)
    gBase g₀ hΛ hcomp hjet1
  have hC₁ := covConnectionDifference_le (I := I) (M := M)
    gBase g₀ hΛ hcomp hjet1 hjet2
  have hΛ0 : (0 : ℝ) < Λ := lt_of_lt_of_le one_pos hΛ
  have hκ0 : (0 : ℝ) ≤ (C₁ + 3 * C₀ ^ 2) * Λ ^ 4 := by
    have h1 : (0 : ℝ) ≤ C₁ + 3 * C₀ ^ 2 := by nlinarith [sq_nonneg C₀]
    have h2 : (0 : ℝ) ≤ Λ ^ 4 := by positivity
    exact mul_nonneg h1 h2
  intro x v w
  rw [DifferentialGeometry.PDE.DeTurck.deTurckVF_covDeriv_eq (I := I) g₀ gBase x v,
    map_sum, sum_apply]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ E))),
      |g₀.inner x
        (covDerivConnectionDifference (I := I) gBase g₀ (smoothExtensionTangent (I := I) x v)
            (smoothOrthoFrame (I := I) g₀ x i) (smoothOrthoFrame (I := I) g₀ x i) x
          + (DifferentialGeometry.PDE.DeTurck.connectionDifference (I := I) g₀ gBase x
                (DifferentialGeometry.PDE.DeTurck.connectionDifference (I := I) g₀ gBase x
                  (smoothOrthoFrame (I := I) g₀ x i x)
                  (smoothOrthoFrame (I := I) g₀ x i x)) v
              - DifferentialGeometry.PDE.DeTurck.connectionDifference (I := I) g₀ gBase x
                  (smoothOrthoFrame (I := I) g₀ x i x)
                  (DifferentialGeometry.PDE.DeTurck.connectionDifference (I := I) g₀ gBase x
                    (smoothOrthoFrame (I := I) g₀ x i x) v)
              - DifferentialGeometry.PDE.DeTurck.connectionDifference (I := I) g₀ gBase x
                  (DifferentialGeometry.PDE.DeTurck.connectionDifference (I := I) g₀ gBase x
                    (smoothOrthoFrame (I := I) g₀ x i x) v)
                  (smoothOrthoFrame (I := I) g₀ x i x))) w| ≤
        (C₁ + 3 * C₀ ^ 2) * Λ ^ 4 * Real.sqrt (g₀.inner x v v) *
          Real.sqrt (g₀.inner x w w) := by
    intro i _
    have hb : g₀.inner x (smoothOrthoFrame (I := I) g₀ x i x)
        (smoothOrthoFrame (I := I) g₀ x i x) = 1 := by
      rw [smoothOrthoFrame_orthonormal_at_center (I := I) g₀ x i i]; simp
    have htens : covDerivConnectionDifference (I := I) gBase g₀ (smoothExtensionTangent (I := I) x v)
          (smoothOrthoFrame (I := I) g₀ x i) (smoothOrthoFrame (I := I) g₀ x i) x =
        covDerivConnectionDifference (I := I) gBase g₀ (smoothExtensionTangent (I := I) x v)
          (smoothExtensionTangent (I := I) x (smoothOrthoFrame (I := I) g₀ x i x))
          (smoothExtensionTangent (I := I) x (smoothOrthoFrame (I := I) g₀ x i x)) x := by
      refine covDerivConnectionDifference_tens (I := I) gBase g₀ x
        (ContMDiffSection.mk (smoothExtensionTangent (I := I) x v)
          (smoothExtensionTangent_contMDiff (I := I) x v))
        (ContMDiffSection.mk (smoothOrthoFrame (I := I) g₀ x i)
          (smoothOrthoFrame_smooth (I := I) g₀ x i))
        (ContMDiffSection.mk (smoothOrthoFrame (I := I) g₀ x i)
          (smoothOrthoFrame_smooth (I := I) g₀ x i))
        (ContMDiffSection.mk (smoothExtensionTangent (I := I) x v)
          (smoothExtensionTangent_contMDiff (I := I) x v))
        (ContMDiffSection.mk
          (smoothExtensionTangent (I := I) x (smoothOrthoFrame (I := I) g₀ x i x))
          (smoothExtensionTangent_contMDiff (I := I) x
            (smoothOrthoFrame (I := I) g₀ x i x)))
        (ContMDiffSection.mk
          (smoothExtensionTangent (I := I) x (smoothOrthoFrame (I := I) g₀ x i x))
          (smoothExtensionTangent_contMDiff (I := I) x
            (smoothOrthoFrame (I := I) g₀ x i x)))
        rfl
        (smoothExtensionTangent_eq (I := I) x (smoothOrthoFrame (I := I) g₀ x i x)).symm
        (smoothExtensionTangent_eq (I := I) x (smoothOrthoFrame (I := I) g₀ x i x)).symm
    rw [htens]
    exact rhsTermBound (I := I) (M := M) gBase g₀ hΛ hC₀0 hC₁0 hcomp hC₀ hC₁ x v w _ hb
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  apply le_of_eq
  dsimp [vfZeroC, C₀, C₁]
  ring


omit [SigmaCompactSpace M] in
theorem uniformCovDerivVF
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hcomp : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v)
    (hjet1 : MetricCovDerivOrderBoundOn Set.univ 1 g₀ gBase Λ)
    (hjet2 : MetricCovDerivOrderBoundOn Set.univ 2 g₀ gBase Λ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (x : M) (v w : TangentSpace I x),
        |g₀.inner x ((LeviCivita (I := I) g₀).toFun
            (fun b : M => (DifferentialGeometry.PDE.DeTurck.deTurckVF (I := I) g₀ gBase :
              Π b : M, TangentSpace I b) b) x v) w| ≤
          K * Real.sqrt (g₀.inner x v v) * Real.sqrt (g₀.inner x w w) := by
  refine ⟨vfZeroC (E := E) Λ, ?_,
    uniformCovDerivVF_of (I := I) (M := M) gBase g₀ hΛ hcomp hjet1 hjet2⟩
  dsimp [vfZeroC, connectionDifferenceZeroC, connectionDifferenceOneC]
  positivity


noncomputable def rhsZeroC (Λ Kb : ℝ) : ℝ :=
  2 * ricciZeroC (E := E) Λ Kb + 2 * vfZeroC (E := E) Λ


omit [SigmaCompactSpace M] in
theorem uniformRHSBilin_of
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {Kb : ℝ} (hKb0 : 0 ≤ Kb)
    (hKb : ∀ (x : M) (v w u : TangentSpace I x),
      gBase.inner x (riemannOp (cov := LeviCivita (I := I) gBase) x v w u)
          (riemannOp (cov := LeviCivita (I := I) gBase) x v w u) ≤
        Kb * gBase.inner x v v * gBase.inner x w w * gBase.inner x u u)
    (hcomp : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v)
    (hjet1 : MetricCovDerivOrderBoundOn Set.univ 1 g₀ gBase Λ)
    (hjet2 : MetricCovDerivOrderBoundOn Set.univ 2 g₀ gBase Λ) :
    ∀ (x : M) (v w : TangentSpace I x),
      |deTurckRicciRHS (I := I) gBase g₀ x v w| ≤
        rhsZeroC (E := E) Λ Kb * Real.sqrt (g₀.inner x v v) *
          Real.sqrt (g₀.inner x w w) := by
  classical
  let Kr : ℝ := ricciZeroC (E := E) Λ Kb
  let Kl : ℝ := vfZeroC (E := E) Λ
  have hKr := ricciBilin_of (I := I) (M := M) gBase g₀ hΛ
    hKb0 hKb hcomp hjet1 hjet2
  have hKl := uniformCovDerivVF_of (I := I) (M := M)
    gBase g₀ hΛ hcomp hjet1 hjet2
  intro x v w
  dsimp [rhsZeroC, Kr, Kl]
  rw [deTurckRicciRHS_apply (I := I) gBase g₀ x v w,
    DifferentialGeometry.PDE.RicciFlow.Pullback.cartan_formula_for_lie_deriv_metric (I := I) g₀
      (DifferentialGeometry.PDE.DeTurck.deTurckVF (I := I) g₀ gBase) x v w]
  have h1 := hKr x v w
  have h2 := hKl x v w
  have h3 : |g₀.inner x v ((LeviCivita (I := I) g₀).toFun
        (fun b : M => (DifferentialGeometry.PDE.DeTurck.deTurckVF (I := I) g₀ gBase :
          Π b : M, TangentSpace I b) b) x w)| ≤
      Kl * Real.sqrt (g₀.inner x v v) * Real.sqrt (g₀.inner x w w) := by
    rw [g₀.symm x v _]
    have h := hKl x w v
    have heq : Kl * Real.sqrt (g₀.inner x w w) * Real.sqrt (g₀.inner x v v)
        = Kl * Real.sqrt (g₀.inner x v v) * Real.sqrt (g₀.inner x w w) := by ring
    linarith
  rcases abs_le.mp h1 with ⟨h1l, h1r⟩
  rcases abs_le.mp h2 with ⟨h2l, h2r⟩
  rcases abs_le.mp h3 with ⟨h3l, h3r⟩
  refine abs_le.mpr ⟨by nlinarith, by nlinarith⟩


theorem uniformRHSBilin
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hcomp : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v)
    (hjet1 : MetricCovDerivOrderBoundOn Set.univ 1 g₀ gBase Λ)
    (hjet2 : MetricCovDerivOrderBoundOn Set.univ 2 g₀ gBase Λ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (x : M) (v w : TangentSpace I x),
        |deTurckRicciRHS (I := I) gBase g₀ x v w| ≤
          K * Real.sqrt (g₀.inner x v v) * Real.sqrt (g₀.inner x w w) := by
  obtain ⟨Kb, hKb0, hKb⟩ :=
    exists_uniform_riemannOp_LeviCivita_gNorm_bound (I := I) (M := M) gBase
  have hCd0 : 0 ≤ riemannDiffC Λ Λ Λ := by
    unfold riemannDiffC
    positivity
  have hKr0 : 0 ≤ ricciZeroC (E := E) Λ Kb := by
    dsimp [ricciZeroC]
    exact mul_nonneg (Nat.cast_nonneg _) <|
      mul_nonneg (sq_nonneg _) (add_nonneg hCd0 (Real.sqrt_nonneg _))
  have hKl0 : 0 ≤ vfZeroC (E := E) Λ := by
    dsimp [vfZeroC, connectionDifferenceZeroC, connectionDifferenceOneC]
    positivity
  refine ⟨rhsZeroC (E := E) Λ Kb, ?_,
    uniformRHSBilin_of (I := I) (M := M) gBase g₀ hΛ
      hKb0 hKb hcomp hjet1 hjet2⟩
  dsimp [rhsZeroC]
  linarith


omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
theorem rhsZeroC_nonneg {Kb Λ : ℝ} (hΛ : 1 ≤ Λ) :
    0 ≤ rhsZeroC (E := E) Λ Kb := by
  have hCd0 : 0 ≤ riemannDiffC Λ Λ Λ := by
    unfold riemannDiffC
    positivity
  have hRic0 : 0 ≤ ricciZeroC (E := E) Λ Kb := by
    dsimp [ricciZeroC]
    exact mul_nonneg (Nat.cast_nonneg _) <|
      mul_nonneg (sq_nonneg _) (add_nonneg hCd0 (Real.sqrt_nonneg _))
  have hVF0 : 0 ≤ vfZeroC (E := E) Λ := by
    dsimp [vfZeroC, connectionDifferenceZeroC, connectionDifferenceOneC]
    positivity
  dsimp [rhsZeroC]
  linarith

noncomputable def ksupZeroC (Λ Kb : ℝ) : ℝ :=
  (Module.finrank ℝ E : ℝ) * rhsZeroC (E := E) Λ Kb

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
theorem ksupZeroC_nonneg {Kb Λ : ℝ} (hΛ : 1 ≤ Λ) :
    0 ≤ ksupZeroC (E := E) Λ Kb := by
  exact mul_nonneg (Nat.cast_nonneg _) (rhsZeroC_nonneg (E := E) hΛ)


omit [SigmaCompactSpace M] in
theorem uniformRHSFib_of
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {Kb : ℝ} (hKb0 : 0 ≤ Kb)
    (hKb : ∀ (x : M) (v w u : TangentSpace I x),
      gBase.inner x (riemannOp (cov := LeviCivita (I := I) gBase) x v w u)
          (riemannOp (cov := LeviCivita (I := I) gBase) x v w u) ≤
        Kb * gBase.inner x v v * gBase.inner x w w * gBase.inner x u u)
    (hcomp : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v)
    (hjet1 : MetricCovDerivOrderBoundOn Set.univ 1 g₀ gBase Λ)
    (hjet2 : MetricCovDerivOrderBoundOn Set.univ 2 g₀ gBase Λ) :
    ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x
        ((deTurckRHSSection (I := I) gBase g₀).toSection x) ≤
          ksupZeroC (E := E) Λ Kb ^ 2 := by
  classical
  let K₀ : ℝ := rhsZeroC (E := E) Λ Kb
  have hK₀0 : 0 ≤ K₀ := rhsZeroC_nonneg (E := E) hΛ
  have hK₀ := uniformRHSBilin_of (I := I) (M := M) gBase g₀ hΛ
    hKb0 hKb hcomp hjet1 hjet2
  intro x
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis (I := I) g₀ x
  rw [riemannianFiberNormSq0_unit_eq (I := I) g₀ 2 x (deTurckRHSSection (I := I) gBase g₀)]
  have hcompbound : ∀ slots : Fin 2 → Fin (Module.finrank ℝ (TangentSpace I x)),
      |Tensor0SBundle.component0S (I := I) basis
          (ccUnitField (I := I) g₀ 2 (deTurckRHSSection (I := I) gBase g₀) x) slots| ≤ K₀ := by
    intro slots
    have hval : Tensor0SBundle.component0S (I := I) basis
        (ccUnitField (I := I) g₀ 2 (deTurckRHSSection (I := I) gBase g₀) x) slots =
        deTurckRicciRHS (I := I) gBase g₀ x (basis (slots 0)) (basis (slots 1)) := by
      rw [Tensor0SBundle.component0S_apply,
        ← deTurckRHSSection_eval (I := I) gBase g₀ x (fun a => basis (slots a))]
      rfl
    rw [hval]
    have h := hK₀ x (basis (slots 0)) (basis (slots 1))
    have h0 : g₀.inner x (basis (slots 0)) (basis (slots 0)) = 1 := by
      rw [hON (slots 0) (slots 0)]; simp
    have h1 : g₀.inner x (basis (slots 1)) (basis (slots 1)) = 1 := by
      rw [hON (slots 1) (slots 1)]; simp
    rwa [h0, h1, Real.sqrt_one, mul_one, mul_one] at h
  have hnormsq := Tensor0SBundle.normSq0S_le_card_of_component_bound (I := I) g₀ x 2 basis
    (DifferentialGeometry.Tensor0SBundle.metricInverseInBasis_of_orthonormal (I := I) g₀ basis hON)
    (ccUnitField (I := I) g₀ 2 (deTurckRHSSection (I := I) gBase g₀) x) K₀ hK₀0 hcompbound
  have hcard : (Fintype.card (Fin 2 → Fin (Module.finrank ℝ (TangentSpace I x))) : ℝ) =
      (Module.finrank ℝ E : ℝ) ^ 2 := by
    have hc : Fintype.card (Fin 2 → Fin (Module.finrank ℝ (TangentSpace I x))) =
        Module.finrank ℝ E ^ 2 := by
      change Fintype.card (Fin 2 → Fin (Module.finrank ℝ E)) = Module.finrank ℝ E ^ 2
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    rw [hc]; push_cast; ring
  rw [hcard] at hnormsq
  calc Tensor0SBundle.normSq0S (I := I) g₀ x 2
        (ccUnitField (I := I) g₀ 2 (deTurckRHSSection (I := I) gBase g₀) x)
      ≤ (Module.finrank ℝ E : ℝ) ^ 2 * K₀ ^ 2 := hnormsq
    _ = ksupZeroC (E := E) Λ Kb ^ 2 := by
      dsimp [ksupZeroC, K₀]
      ring


theorem uniformRHSFib
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hcomp : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v)
    (hjet1 : MetricCovDerivOrderBoundOn Set.univ 1 g₀ gBase Λ)
    (hjet2 : MetricCovDerivOrderBoundOn Set.univ 2 g₀ gBase Λ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ x : M,
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x
          ((deTurckRHSSection (I := I) gBase g₀).toSection x) ≤ K ^ 2 := by
  obtain ⟨Kb, hKb0, hKb⟩ :=
    exists_uniform_riemannOp_LeviCivita_gNorm_bound (I := I) (M := M) gBase
  exact ⟨ksupZeroC (E := E) Λ Kb, ksupZeroC_nonneg (E := E) hΛ,
    uniformRHSFib_of (I := I) (M := M) gBase g₀ hΛ
      hKb0 hKb hcomp hjet1 hjet2⟩


omit [SigmaCompactSpace M] in
theorem uniformKsupZero_of
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ Kb : ℝ} (hΛ : 1 ≤ Λ)
    (hKb0 : 0 ≤ Kb)
    (hKb : ∀ (x : M) (v w u : TangentSpace I x),
      gBase.inner x (riemannOp (cov := LeviCivita (I := I) gBase) x v w u)
          (riemannOp (cov := LeviCivita (I := I) gBase) x v w u) ≤
        Kb * gBase.inner x v v * gBase.inner x w w * gBase.inner x u u)
    (hcomp : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v)
    (hjet1 : MetricCovDerivOrderBoundOn Set.univ 1 g₀ gBase Λ)
    (hjet2 : MetricCovDerivOrderBoundOn Set.univ 2 g₀ gBase Λ) :
    ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 0) x
        ((iteratedCovGrad (I := I) g₀ 0 2 0
          (deTurckRHSSection (I := I) gBase g₀)).toSection x) ≤
        ksupZeroC (E := E) Λ Kb ^ 2 := by
  exact uniformRHSFib_of (I := I) (M := M) gBase g₀ hΛ
    hKb0 hKb hcomp hjet1 hjet2


theorem uniformKsupZero
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hcomp : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v)
    (hjet1 : MetricCovDerivOrderBoundOn Set.univ 1 g₀ gBase Λ)
    (hjet2 : MetricCovDerivOrderBoundOn Set.univ 2 g₀ gBase Λ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ x : M,
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 0) x
          ((iteratedCovGrad (I := I) g₀ 0 2 0
            (deTurckRHSSection (I := I) gBase g₀)).toSection x) ≤ K ^ 2 := by
  obtain ⟨Kb, hKb0, hKb⟩ :=
    exists_uniform_riemannOp_LeviCivita_gNorm_bound (I := I) (M := M) gBase
  exact ⟨ksupZeroC (E := E) Λ Kb, ksupZeroC_nonneg (E := E) hΛ,
    uniformKsupZero_of (I := I) (M := M) gBase g₀ hΛ
      hKb0 hKb hcomp hjet1 hjet2⟩

end RicciFlow
end PDE
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Bounds/Uniform/DeTurck/RHS.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Bounds/Uniform/DeTurck/RHSFirstDerivative.lean ======
section


open DifferentialGeometry.SmoothRiemannianMetric
  (abs_metric_inner_le_sqrt_metric_quadratic)
open DifferentialGeometry.TensorMetric
  (riemannianFiberNormSq
   riemannianFiberNormSq_add_le
   riemannianFiberNormSq_eq_tensorInnerPointwise
   tensorInnerPointwise_smul_left
   tensorInnerPointwise_smul_right)

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.CheegerGromovCompactness

namespace DifferentialGeometry
namespace PDE
namespace RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem centeredBasis
    (g : SmoothRiemannianMetric I M) (x : M) :
    ∃ basis : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x),
      (∀ i, basis i = smoothOrthoFrame (I := I) g x i x) ∧
      ∀ i j, g.inner x (basis i) (basis j) = if i = j then (1 : ℝ) else 0 := by
  refine ⟨smoothOrthoFrameBasis g x, smoothOrthoFrameBasis_apply g x, ?_⟩
  intro i j
  rw [smoothOrthoFrameBasis_apply, smoothOrthoFrameBasis_apply]
  exact smoothOrthoFrame_orthonormal_at_center g x i j

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem cometricTrace_eq
    (g : SmoothRiemannianMetric I M) (p : ℕ) (x : M)
    (D : Tensor0SSpace (p + 2) I x) :
    cometricDoubleTraceFib (I := I) g p x D =
      metricTraceFirstTwo0STensor (I := I) g D := by
  classical
  obtain ⟨basis, hbasis, horth⟩ := centeredBasis (I := I) g x
  have hinv : MetricInverseInBasis (I := I) g x basis
      (identityInvMetric (Idx := Fin (Module.finrank ℝ E))) := by
    intro i j
    simpa [identityInvMetric, diagonalInvMetric] using
      DifferentialGeometry.Tensor0SBundle.metricInverseInBasis_of_orthonormal (I := I) g basis horth i j
  apply tensor0SSpace_ext (𝕜 := ℝ) p x
  intro tail
  rw [cometricDoubleTraceFib_eq_orthoFrame_diag (I := I) g p x
    (mem_smoothOrthoFrameNeighborhood_self (I := I) (M := M) x) D]
  rw [metricTraceFirstTwo0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_basis (I := I) g basis
      (identityInvMetric (Idx := Fin (Module.finrank ℝ E))) hinv D tail]
  simp only [tensor0SSpace_sum_apply]
  simp only [metricTrace0S2InBasis, identityInvMetric, diagonalInvMetric, hbasis,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [SigmaCompactSpace M] in
set_option backward.isDefEq.respectTransparency false in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem exists_trace31
    (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 3) (k : ℕ) :
    ∃ e : Fin (3 + k) ≃ Fin ((1 + k) + 2),
      iterCov (I := I) g 1
          (metricTraceFirstTwoField (I := I) (M := M) g A) k =
        metricTraceFirstTwoField (I := I) (M := M) g
          (Tensor0SField.domDomCongr (𝕜 := ℝ) (I := I)
            (∞ : WithTop ℕ∞) e
            (iterCov (I := I) g 3 A k)) := by
  classical
  induction k with
  | zero =>
      refine ⟨Equiv.refl _, ?_⟩
      change metricTraceFirstTwoField (I := I) (M := M) g A =
        metricTraceFirstTwoField (I := I) (M := M) g
          (Tensor0SField.domDomCongr (𝕜 := ℝ) (I := I)
            (∞ : WithTop ℕ∞) (Equiv.refl (Fin 3)) A)
      rw [Tensor0SField.domDomCongr_refl]
  | succ k ih =>
      obtain ⟨e, he⟩ := ih
      let cov := leviCivitaConnectionOfMetric (I := I) g
      have hmc : IsMetricCompatible (I := I) cov g := by
        exact leviCivitaConnectionOfMetric_isMetricCompatible (I := I) g
      have hA := iterCov_realizes (I := I) g A k
      have hreindex := totalNabla0SRealizes_domDomCongr (I := I) cov e _ _ hA
      have htrace := nablaRealizes_metricTraceFirstTwo (I := I) (M := M)
        (s := 1 + k) cov g hmc _ _ hreindex
      rw [← he] at htrace
      have hout₀ := iterCov_realizes (I := I) g
        (metricTraceFirstTwoField (I := I) (M := M) g A) k
      have hout := Tensor0SBundle.totalNabla0SRealizes_unique (I := I) hout₀ htrace
      refine ⟨(frontExtendEquiv e).trans (traceNablaShuffle (1 + k)), ?_⟩
      rw [← Tensor0SField.domDomCongr_trans]
      exact hout

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem trace31_norm_le
    (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 3) (k : ℕ) (x : M) :
    normSq0S (I := I) g x (1 + k)
        (iterCov (I := I) g 1
          (metricTraceFirstTwoField (I := I) (M := M) g A) k x) ≤
      (Module.finrank ℝ E : ℝ) ^ ((1 + k) + 2) *
        normSq0S (I := I) g x (3 + k)
          (iterCov (I := I) g 3 A k x) := by
  classical
  obtain ⟨e, he⟩ := exists_trace31 (I := I) g A k
  rw [he]
  have htrace := trace_normSq_rank_le (I := I) g
    ((Tensor0SField.domDomCongr (𝕜 := ℝ) (I := I)
      (∞ : WithTop ℕ∞) e
      (iterCov (I := I) g 3 A k)) x)
  rw [Tensor0SField.domDomCongr_apply] at htrace
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis (I := I) g x
  have hinv : MetricInverseInBasis (I := I) g x basis
      (identityInvMetric
        (Idx := Fin (Module.finrank ℝ (TangentSpace I x)))) := by
    have h' := DifferentialGeometry.Tensor0SBundle.metricInverseInBasis_of_orthonormal (I := I) g basis hON
    intro i j
    simpa [identityInvMetric, diagonalInvMetric] using h' i j
  have hperm :
      normSq0S (I := I) g x ((1 + k) + 2)
          ((iterCov (I := I) g 3 A k x).domDomCongr e) =
        normSq0S (I := I) g x (3 + k)
          (iterCov (I := I) g 3 A k x) :=
    normSq0S_domDomCongr (I := I) g x basis hinv e
      (iterCov (I := I) g 3 A k x)
  rw [metricTraceFirstTwoField_apply]
  exact htrace.trans_eq
    (congrArg
      (fun z => (Module.finrank ℝ E : ℝ) ^ ((1 + k) + 2) * z) hperm)

noncomputable def revJetThreeC (Λ : ℝ) : ℝ :=
  let L₁ := max (revJetOneC (E := E) Λ) Λ
  let D := thirdIteratedCovariantDerivativeComparisonConstant (E := E) 2 Λ L₁ Λ Λ
  Real.sqrt (Λ ^ 5) * (D * Real.sqrt (Module.finrank ℝ E : ℝ))

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem reverseJetThree
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ}
    (hEq : MetricUniformEquivalentOn (I := I) Set.univ gBase g₀ Λ)
    (hjet1 : MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ)
    (hjet2 : MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g₀ gBase Λ)
    (hjet3 : MetricCovDerivOrderBoundOn (I := I) Set.univ 3 g₀ gBase Λ) :
    MetricCovDerivOrderBoundOn (I := I) Set.univ 3 gBase g₀
      (revJetThreeC (E := E) Λ) := by
  let C₁ : ℝ := revJetOneC (E := E) Λ
  have hrev1 := reverseJetOne (I := I) gBase g₀ hEq hjet1
  let L₁ : ℝ := max C₁ Λ
  have hrev1' :
      MetricCovDerivOrderBoundOn (I := I) Set.univ 1 gBase g₀ L₁ :=
    fun x hx => (hrev1 x hx).trans (le_max_left _ _)
  have hfwd1' :
      MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase L₁ :=
    fun x hx => (hjet1 x hx).trans (le_max_right _ _)
  let D : ℝ := thirdIteratedCovariantDerivativeComparisonConstant (E := E) 2 Λ L₁ Λ Λ
  have hD := third_iterated_covariant_derivative_le_comparison_constant (I := I) (K := Set.univ)
    g₀ gBase 2 (metricUniformEquivalentOn_symm (I := I) hEq)
      hrev1' hfwd1' hjet2 hjet3
  intro x _
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis (I := I) g₀ x
  have hinv : MetricInverseInBasis (I := I) g₀ x basis
      (identityInvMetric (Idx := Fin (Module.finrank ℝ (TangentSpace I x)))) :=
    DifferentialGeometry.Tensor0SBundle.metricInverseInBasis_of_orthonormal (I := I) g₀ basis hON
  rw [metricCovDerivNorm_eq_iterCov (I := I) gBase g₀ 3 basis hinv]
  have hcomp := sqrt_normSq0S_comp (I := I) hEq (Set.mem_univ x) 5
    (iterCov (I := I) g₀ 2 (metricTensorField (I := I) gBase) 3 x)
  have hthree := hD (metricTensorField (I := I) gBase) x (Set.mem_univ x)
  rw [metric_self_sum (I := I) gBase x 3] at hthree
  have hthree' :
      Real.sqrt (normSq0S (I := I) gBase x 5
        (iterCov (I := I) g₀ 2 (metricTensorField (I := I) gBase) 3 x)) ≤
        D * Real.sqrt (Module.finrank ℝ E : ℝ) := by
    simpa using hthree
  refine hcomp.trans ?_
  simpa [revJetThreeC, C₁, L₁, D] using
    (mul_le_mul_of_nonneg_left hthree' (Real.sqrt_nonneg (Λ ^ 5)))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] in
private theorem connLowOne_eval
    (gBase g₀ : SmoothRiemannianMetric I M)
    (X Y Z W : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _)) (x : M) :
    covStep (I := I) g₀ 3 (metricLoweredConnectionDifferenceField (I := I) g₀ gBase) x
        (vec4 (I := I) (X x) (Y x) (Z x) (W x)) =
      g₀.inner x
        (covDerivConnectionDifference (I := I) g₀ gBase X Z Y x) (W x) := by
  classical
  let cov := leviCivitaConnectionOfMetric (I := I) g₀
  let hcov :=
    leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
      (I := I) (M := M) g₀
  let A : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _) :=
    ⟨fun p => PDE.DeTurck.connectionDifference (I := I) gBase g₀ p (Y p) (Z p),
      PDE.DeTurck.connectionDifference_contMDiff (I := I) gBase g₀ Y.contMDiff Z.contMDiff⟩
  let DY : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _) :=
    ⟨fun p => (cov (fun q => Y q) p) (X p), by
      intro p
      exact CovariantDerivative.cov_smooth_apply_contMDiffAt
        (I := I) cov hcov X Y p⟩
  let DZ : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _) :=
    ⟨fun p => (cov (fun q => Z q) p) (X p), by
      intro p
      exact CovariantDerivative.cov_smooth_apply_contMDiffAt
        (I := I) cov hcov X Z p⟩
  let DW : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _) :=
    ⟨fun p => (cov (fun q => W q) p) (X p), by
      intro p
      exact CovariantDerivative.cov_smooth_apply_contMDiffAt
        (I := I) cov hcov X W p⟩
  let slots : Fin 3 → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _)
    | ⟨0, _⟩ => Y
    | ⟨1, _⟩ => Z
    | ⟨2, _⟩ => W
  have hvec :
      vec4 (I := I) (X x) (Y x) (Z x) (W x) =
        Fin.cons (X x) (fun q : Fin 3 => slots q x) := by
    funext q
    fin_cases q <;> rfl
  have hfun :
      (fun p : M =>
        metricLoweredConnectionDifferenceField (I := I) g₀ gBase p
          (fun q : Fin 3 => slots q p)) =
        fun p : M => g₀.inner p (A p) (W p) := by
    funext p
    rfl
  have hpairfun :
      (fun p : M => g₀.inner p (A p) (W p)) =
        fun p : M =>
          metricTensorField (I := I) g₀ p
            (fun q : Fin 2 => (![A, W] : Fin 2 →
              ContMDiffSection I E (∞ : WithTop ℕ∞)
                (TangentSpace I : M → Type _)) q p) := by
    funext p
    rfl
  have hderiv :
      mvfderiv (I := I)
          (fun p : M =>
            metricLoweredConnectionDifferenceField (I := I) g₀ gBase p
              (fun q : Fin 3 => slots q p))
          x (X x) =
        g₀.inner x ((cov (fun p : M => A p) x) (X x)) (W x) +
          g₀.inner x (A x) (DW x) := by
    rw [hfun, hpairfun,
      metric_leibniz_extDeriv (I := I) g₀ g₀ ![A, W] X x,
      nabla_metric_zero (I := I) (LeviCivita (I := I) g₀) g₀
        (leviCivitaConnectionOfMetric_isMetricCompatible (I := I) g₀) X x]
    simp [Fin.sum_univ_two, metricTensorField_apply, cov, DW,
      LeviCivita_eq_leviCivitaConnectionOfMetric]
  have hcorr :
      (∑ q : Fin 3,
        metricLoweredConnectionDifferenceField (I := I) g₀ gBase x
          (Function.update (fun b : Fin 3 => slots b x) q
            ((cov (fun p : M => slots q p) x) (X x)))) =
        g₀.inner x
            (PDE.DeTurck.connectionDifference (I := I) gBase g₀ x (DY x) (Z x)) (W x) +
          g₀.inner x
            (PDE.DeTurck.connectionDifference (I := I) gBase g₀ x (Y x) (DZ x)) (W x) +
          g₀.inner x (A x) (DW x) := by
    rw [Fin.sum_univ_three]
    rfl
  rw [hvec, covStep_eval_smooth_slots (I := I) g₀ 3
    (metricLoweredConnectionDifferenceField (I := I) g₀ gBase) X slots x]
  rw [hderiv, hcorr]
  have hvalue :
      covDerivConnectionDifference (I := I) g₀ gBase X Z Y x =
        (cov (fun p : M => A p) x) (X x) -
          PDE.DeTurck.connectionDifference (I := I) gBase g₀ x (Y x) (DZ x) -
          PDE.DeTurck.connectionDifference (I := I) gBase g₀ x (DY x) (Z x) := by
    rw [covDerivConnectionDifference_eq]
    unfold covDerivDiff
    rw [LeviCivita_eq_leviCivitaConnectionOfMetric]
    dsimp only [A, DY, DZ, cov]
    rfl
  rw [hvalue]
  simp only [map_sub, sub_apply]
  ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] in
private theorem connLowTwo_eval
    (gBase g₀ : SmoothRiemannianMetric I M)
    (D X Y Z W : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _)) (x : M) :
    iterCov (I := I) g₀ 3 (metricLoweredConnectionDifferenceField (I := I) g₀ gBase) 2 x
        (vec5 (I := I) (D x) (X x) (Y x) (Z x) (W x)) =
      g₀.inner x
        (DifferentialGeometry.Geometry.Curvature.secondCovDerivConnectionDifference
          (I := I) g₀ gBase D X Z Y x) (W x) := by
  classical
  let cov := leviCivitaConnectionOfMetric (I := I) g₀
  let hcov :=
    leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
      (I := I) (M := M) g₀
  let R : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _) :=
    ⟨fun p => covDerivConnectionDifference (I := I) g₀ gBase X Z Y p,
      covDerivConnectionDifference_contMDiff (I := I) g₀ gBase X Z Y⟩
  let DX : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _) :=
    ⟨fun p => (cov (fun q => X q) p) (D p), by
      intro p
      exact CovariantDerivative.cov_smooth_apply_contMDiffAt
        (I := I) cov hcov D X p⟩
  let DY : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _) :=
    ⟨fun p => (cov (fun q => Y q) p) (D p), by
      intro p
      exact CovariantDerivative.cov_smooth_apply_contMDiffAt
        (I := I) cov hcov D Y p⟩
  let DZ : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _) :=
    ⟨fun p => (cov (fun q => Z q) p) (D p), by
      intro p
      exact CovariantDerivative.cov_smooth_apply_contMDiffAt
        (I := I) cov hcov D Z p⟩
  let DW : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _) :=
    ⟨fun p => (cov (fun q => W q) p) (D p), by
      intro p
      exact CovariantDerivative.cov_smooth_apply_contMDiffAt
        (I := I) cov hcov D W p⟩
  let slots : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _)
    | ⟨0, _⟩ => X
    | ⟨1, _⟩ => Y
    | ⟨2, _⟩ => Z
    | ⟨3, _⟩ => W
  have hvec :
      vec5 (I := I) (D x) (X x) (Y x) (Z x) (W x) =
        Fin.cons (D x) (fun q : Fin 4 => slots q x) := by
    funext q
    fin_cases q <;> rfl
  have hfun :
      (fun p : M =>
        covStep (I := I) g₀ 3 (metricLoweredConnectionDifferenceField (I := I) g₀ gBase) p
          (fun q : Fin 4 => slots q p)) =
        fun p : M => g₀.inner p (R p) (W p) := by
    funext p
    have ht :
        (fun q : Fin 4 => slots q p) =
          vec4 (I := I) (X p) (Y p) (Z p) (W p) := by
      funext q
      fin_cases q <;> rfl
    rw [ht]
    exact connLowOne_eval (I := I) gBase g₀ X Y Z W p
  have hpairfun :
      (fun p : M => g₀.inner p (R p) (W p)) =
        fun p : M =>
          metricTensorField (I := I) g₀ p
            (fun q : Fin 2 => (![R, W] : Fin 2 →
              ContMDiffSection I E (∞ : WithTop ℕ∞)
                (TangentSpace I : M → Type _)) q p) := by
    funext p
    rfl
  have hderiv :
      mvfderiv (I := I)
          (fun p : M =>
            covStep (I := I) g₀ 3
              (metricLoweredConnectionDifferenceField (I := I) g₀ gBase) p
              (fun q : Fin 4 => slots q p))
          x (D x) =
        g₀.inner x ((cov (fun p : M => R p) x) (D x)) (W x) +
          g₀.inner x (R x) (DW x) := by
    rw [hfun, hpairfun,
      metric_leibniz_extDeriv (I := I) g₀ g₀ ![R, W] D x,
      nabla_metric_zero (I := I) (LeviCivita (I := I) g₀) g₀
        (leviCivitaConnectionOfMetric_isMetricCompatible (I := I) g₀) D x]
    simp [Fin.sum_univ_two, metricTensorField_apply, cov, DW,
      LeviCivita_eq_leviCivitaConnectionOfMetric]
  have hcorr0 :
      covStep (I := I) g₀ 3 (metricLoweredConnectionDifferenceField (I := I) g₀ gBase) x
          (Function.update (fun b : Fin 4 => slots b x) 0
            ((cov (fun p : M => slots 0 p) x) (D x))) =
        g₀.inner x
          (covDerivConnectionDifference (I := I) g₀ gBase DX Z Y x) (W x) := by
    have ht :
        Function.update (fun b : Fin 4 => slots b x) 0
            ((cov (fun p : M => slots 0 p) x) (D x)) =
          vec4 (I := I) (DX x) (Y x) (Z x) (W x) := by
      funext q
      fin_cases q <;> simp [slots, DX, vec4]
      rfl
    rw [ht]
    exact connLowOne_eval (I := I) gBase g₀ DX Y Z W x
  have hcorr1 :
      covStep (I := I) g₀ 3 (metricLoweredConnectionDifferenceField (I := I) g₀ gBase) x
          (Function.update (fun b : Fin 4 => slots b x) 1
            ((cov (fun p : M => slots 1 p) x) (D x))) =
        g₀.inner x
          (covDerivConnectionDifference (I := I) g₀ gBase X Z DY x) (W x) := by
    have ht :
        Function.update (fun b : Fin 4 => slots b x) 1
            ((cov (fun p : M => slots 1 p) x) (D x)) =
          vec4 (I := I) (X x) (DY x) (Z x) (W x) := by
      funext q
      fin_cases q <;> simp [slots, DY, vec4]
      rfl
    rw [ht]
    exact connLowOne_eval (I := I) gBase g₀ X DY Z W x
  have hcorr2 :
      covStep (I := I) g₀ 3 (metricLoweredConnectionDifferenceField (I := I) g₀ gBase) x
          (Function.update (fun b : Fin 4 => slots b x) 2
            ((cov (fun p : M => slots 2 p) x) (D x))) =
        g₀.inner x
          (covDerivConnectionDifference (I := I) g₀ gBase X DZ Y x) (W x) := by
    have ht :
        Function.update (fun b : Fin 4 => slots b x) 2
            ((cov (fun p : M => slots 2 p) x) (D x)) =
          vec4 (I := I) (X x) (Y x) (DZ x) (W x) := by
      funext q
      fin_cases q <;> simp [slots, DZ, vec4]
      rfl
    rw [ht]
    exact connLowOne_eval (I := I) gBase g₀ X Y DZ W x
  have hcorr3 :
      covStep (I := I) g₀ 3 (metricLoweredConnectionDifferenceField (I := I) g₀ gBase) x
          (Function.update (fun b : Fin 4 => slots b x) 3
            ((cov (fun p : M => slots 3 p) x) (D x))) =
        g₀.inner x (R x) (DW x) := by
    have ht :
        Function.update (fun b : Fin 4 => slots b x) 3
            ((cov (fun p : M => slots 3 p) x) (D x)) =
          vec4 (I := I) (X x) (Y x) (Z x) (DW x) := by
      funext q
      fin_cases q <;> simp [slots, DW, vec4]
      rfl
    rw [ht]
    exact connLowOne_eval (I := I) gBase g₀ X Y Z DW x
  have hcorr :
      (∑ q : Fin 4,
        covStep (I := I) g₀ 3 (metricLoweredConnectionDifferenceField (I := I) g₀ gBase) x
          (Function.update (fun b : Fin 4 => slots b x) q
            ((cov (fun p : M => slots q p) x) (D x)))) =
        g₀.inner x
            (covDerivConnectionDifference (I := I) g₀ gBase DX Z Y x) (W x) +
          g₀.inner x
            (covDerivConnectionDifference (I := I) g₀ gBase X Z DY x) (W x) +
          g₀.inner x
            (covDerivConnectionDifference (I := I) g₀ gBase X DZ Y x) (W x) +
          g₀.inner x (R x) (DW x) := by
    rw [Fin.sum_univ_four, hcorr0, hcorr1, hcorr2, hcorr3]
  change covStep (I := I) g₀ 4
      (covStep (I := I) g₀ 3 (metricLoweredConnectionDifferenceField (I := I) g₀ gBase)) x
        (vec5 (I := I) (D x) (X x) (Y x) (Z x) (W x)) = _
  rw [hvec, covStep_eval_smooth_slots (I := I) g₀ 4
    (covStep (I := I) g₀ 3 (metricLoweredConnectionDifferenceField (I := I) g₀ gBase))
      D slots x]
  rw [hderiv, hcorr]
  have hvalue :
      DifferentialGeometry.Geometry.Curvature.secondCovDerivConnectionDifference (I := I) g₀ gBase D X Z Y x =
        (cov (fun p : M => R p) x) (D x) -
          covDerivConnectionDifference (I := I) g₀ gBase DX Z Y x -
          covDerivConnectionDifference (I := I) g₀ gBase X DZ Y x -
          covDerivConnectionDifference (I := I) g₀ gBase X Z DY x := by
    rw [DifferentialGeometry.Geometry.Curvature.secondCovDerivConnectionDifference_apply]
    rw [LeviCivita_eq_leviCivitaConnectionOfMetric]
    dsimp only [R, DX, DY, DZ, cov]
    rfl
  rw [hvalue]
  simp only [map_sub, sub_apply]
  ring

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private theorem connLow_unit
    (g₀ gBase : SmoothRiemannianMetric I M) :
    ccUnitField (I := I) g₀ 3 (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gBase) =
      metricLoweredConnectionDifferenceField (I := I) g₀ gBase :=
  MixedSection.toMultilinearSection_fromMultilinearSection
    (𝕜 := ℝ) (F := E) (IB := I)
    (E := (TangentSpace I : M → Type _)) ∞
      (metricLoweredConnectionDifferenceField (I := I) g₀ gBase)

noncomputable def connectionDifferenceZeroSqC (Λ : ℝ) : ℝ :=
  let C₁ := revJetOneC (E := E) Λ
  let C := 3 / 2 * Λ ^ 3 * C₁
  (Module.finrank ℝ E : ℝ) ^ 3 * C ^ 2

omit [SigmaCompactSpace M] in
theorem uniformConnectionDifferenceZero
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ}
    (hΛ : 1 ≤ Λ)
    (hcomp : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v)
    (hjet1 : MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ) :
    ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + 0) x
          ((iteratedCovGrad (I := I) g₀ 1 2 0
            (connectionDifferenceSection (I := I) gBase g₀)).toSection x) ≤
        connectionDifferenceZeroSqC (E := E) Λ := by
  classical
  have hEq : MetricUniformEquivalentOn (I := I) Set.univ gBase g₀ Λ :=
    ⟨hΛ, fun x _ v => hcomp x v⟩
  have hEq' := metricUniformEquivalentOn_symm (I := I) hEq
  let C₁ : ℝ := revJetOneC (E := E) Λ
  have hrev1 := reverseJetOne (I := I) gBase g₀ hEq hjet1
  have hC₁0 : 0 ≤ C₁ := by
    dsimp [C₁, revJetOneC]
    positivity
  let C : ℝ := 3 / 2 * Λ ^ 3 * C₁
  have hC0 : 0 ≤ C := by
    dsimp [C]
    positivity
  let d : ℝ := Module.finrank ℝ E
  have hd0 : 0 ≤ d := by
    dsimp [d]
    positivity
  intro x
  obtain ⟨basis, _hbasis, horth⟩ := centeredBasis (I := I) g₀ x
  have hinv : MetricInverseInBasis (I := I) g₀ x basis
      (identityInvMetric (Idx := Fin (Module.finrank ℝ E))) := by
    intro i j
    simpa [identityInvMetric, diagonalInvMetric] using
      DifferentialGeometry.Tensor0SBundle.metricInverseInBasis_of_orthonormal (I := I) g₀ basis horth i j
  have hunit : ∀ i, g₀.inner x (basis i) (basis i) = 1 := by
    intro i
    rw [horth i i]
    simp
  let T : Tensor0SSpace 3 I x :=
    metricLoweredConnectionDifferenceField (I := I) g₀ gBase x
  have hcompB : ∀ slots : Fin 3 → Fin (Module.finrank ℝ E),
      |component0S (I := I) basis T slots| ≤ C := by
    intro slots
    let N : TangentSpace I x :=
      PDE.DeTurck.connectionDifference (I := I) gBase g₀ x
        (basis (slots 0)) (basis (slots 1))
    have hNN : Real.sqrt (g₀.inner x N N) ≤ C := by
      have h := connectionDifference_gJet_le (I := I) hEq' hrev1 (Set.mem_univ x)
        (basis (slots 1)) (basis (slots 0))
      rw [hunit (slots 1), hunit (slots 0)] at h
      simpa [C, C₁, N, PDE.DeTurck.connectionDifference,
        LeviCivita_eq_leviCivitaConnectionOfMetric] using h
    have hval :
        component0S (I := I) basis T slots =
          g₀.inner x N (basis (slots 2)) := by
      rfl
    rw [hval]
    calc
      |g₀.inner x N (basis (slots 2))| ≤
          Real.sqrt (g₀.inner x N N) *
            Real.sqrt (g₀.inner x (basis (slots 2)) (basis (slots 2))) :=
        abs_metric_inner_le_sqrt_metric_quadratic
          (I := I) (M := M) g₀ x N (basis (slots 2))
      _ = Real.sqrt (g₀.inner x N N) := by
        rw [hunit (slots 2)]
        simp
      _ ≤ C := hNN
  have hcard :=
    normSq0S_le_card_of_component_bound (I := I) g₀ x 3 basis hinv T C hC0 hcompB
  have hcardval :
      (Fintype.card (Fin 3 → Fin (Module.finrank ℝ E)) : ℝ) =
        (Module.finrank ℝ E : ℝ) ^ 3 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    push_cast
    ring
  rw [hcardval] at hcard
  calc
    riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + 0) x
          ((iteratedCovGrad (I := I) g₀ 1 2 0
            (connectionDifferenceSection (I := I) gBase g₀)).toSection x) =
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + 0) x
          ((iteratedCovGrad (I := I) g₀ 0 3 0
            (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gBase)).toSection x) :=
      (metricLoweredConnectionDifferenceCoefficient_fiber_norm_sq_eq (I := I) (M := M) g₀ gBase 0 x).symm
    _ = normSq0S (I := I) g₀ x 3 T := by
      rw [riemannianFiberNormSq_iterCovGrad_eq (I := I) g₀ 3 0
        (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gBase) x,
        connLow_unit (I := I) g₀ gBase]
      rfl
    _ ≤ d ^ 3 * C ^ 2 := by
      simpa [d] using hcard
    _ = connectionDifferenceZeroSqC (E := E) Λ := rfl

noncomputable def connectionDifferenceOneSqC (Λ : ℝ) : ℝ :=
  let C₁ := revJetOneC (E := E) Λ
  let C₂ := revJetTwoC (E := E) Λ
  let C := 3 / 2 * Λ ^ 4 * (C₂ + Λ * C₁ ^ 2)
  (Module.finrank ℝ E : ℝ) ^ 4 * C ^ 2

omit [SigmaCompactSpace M] in
theorem uniformConnectionDifferenceOne
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ}
    (hΛ : 1 ≤ Λ)
    (hcomp : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v)
    (hjet1 : MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ)
    (hjet2 : MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g₀ gBase Λ) :
    ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + 1) x
          ((iteratedCovGrad (I := I) g₀ 1 2 1
            (connectionDifferenceSection (I := I) gBase g₀)).toSection x) ≤
        connectionDifferenceOneSqC (E := E) Λ := by
  classical
  have hEq : MetricUniformEquivalentOn (I := I) Set.univ gBase g₀ Λ :=
    ⟨hΛ, fun x _ v => hcomp x v⟩
  have hEq' := metricUniformEquivalentOn_symm (I := I) hEq
  let C₁ : ℝ := revJetOneC (E := E) Λ
  let C₂ : ℝ := revJetTwoC (E := E) Λ
  have hrev1 := reverseJetOne (I := I) gBase g₀ hEq hjet1
  have hrev2 := reverseJetTwo (I := I) gBase g₀ hEq hjet1 hjet2
  have hC₁0 : 0 ≤ C₁ := by
    dsimp [C₁, revJetOneC]
    positivity
  have hC₂0 : 0 ≤ C₂ := by
    dsimp [C₂, revJetTwoC]
    exact le_max_left _ _
  let C : ℝ := 3 / 2 * Λ ^ 4 * (C₂ + Λ * C₁ ^ 2)
  have hC0 : 0 ≤ C := by
    dsimp [C]
    positivity
  let d : ℝ := Module.finrank ℝ E
  have hd0 : 0 ≤ d := by
    dsimp [d]
    positivity
  intro x
  obtain ⟨basis, _hbasis, horth⟩ := centeredBasis (I := I) g₀ x
  have hinv : MetricInverseInBasis (I := I) g₀ x basis
      (identityInvMetric (Idx := Fin (Module.finrank ℝ E))) := by
    intro i j
    simpa [identityInvMetric, diagonalInvMetric] using
      DifferentialGeometry.Tensor0SBundle.metricInverseInBasis_of_orthonormal (I := I) g₀ basis horth i j
  have hunit : ∀ i, g₀.inner x (basis i) (basis i) = 1 := by
    intro i
    rw [horth i i]
    simp
  let T : Tensor0SSpace 4 I x :=
    iterCov (I := I) g₀ 3 (metricLoweredConnectionDifferenceField (I := I) g₀ gBase) 1 x
  have hcompB : ∀ slots : Fin 4 → Fin (Module.finrank ℝ E),
      |component0S (I := I) basis T slots| ≤ C := by
    intro slots
    let X : ContMDiffSection I E (∞ : WithTop ℕ∞)
        (TangentSpace I : M → Type _) :=
      ⟨smoothExtensionTangent (I := I) x (basis (slots 0)),
        smoothExtensionTangent_contMDiff (I := I) x (basis (slots 0))⟩
    let Y : ContMDiffSection I E (∞ : WithTop ℕ∞)
        (TangentSpace I : M → Type _) :=
      ⟨smoothExtensionTangent (I := I) x (basis (slots 1)),
        smoothExtensionTangent_contMDiff (I := I) x (basis (slots 1))⟩
    let Z : ContMDiffSection I E (∞ : WithTop ℕ∞)
        (TangentSpace I : M → Type _) :=
      ⟨smoothExtensionTangent (I := I) x (basis (slots 2)),
        smoothExtensionTangent_contMDiff (I := I) x (basis (slots 2))⟩
    let W : ContMDiffSection I E (∞ : WithTop ℕ∞)
        (TangentSpace I : M → Type _) :=
      ⟨smoothExtensionTangent (I := I) x (basis (slots 3)),
        smoothExtensionTangent_contMDiff (I := I) x (basis (slots 3))⟩
    have hX : X x = basis (slots 0) :=
      smoothExtensionTangent_eq (I := I) x (basis (slots 0))
    have hY : Y x = basis (slots 1) :=
      smoothExtensionTangent_eq (I := I) x (basis (slots 1))
    have hZ : Z x = basis (slots 2) :=
      smoothExtensionTangent_eq (I := I) x (basis (slots 2))
    have hW : W x = basis (slots 3) :=
      smoothExtensionTangent_eq (I := I) x (basis (slots 3))
    have hvec : (fun a : Fin 4 => basis (slots a)) =
        vec4 (I := I) (basis (slots 0)) (basis (slots 1))
          (basis (slots 2)) (basis (slots 3)) := by
      funext a
      fin_cases a <;> simp [vec4]
    have hval :
        component0S (I := I) basis T slots =
          g₀.inner x
            (covDerivConnectionDifference (I := I) g₀ gBase X Z Y x) (W x) := by
      rw [component0S]
      rw [show (fun a : Fin 4 => basis (slots a)) =
          vec4 (I := I) (X x) (Y x) (Z x) (W x) by
        rw [hX, hY, hZ, hW]
        exact hvec]
      exact connLowOne_eval (I := I) gBase g₀ X Y Z W x
    let N : TangentSpace I x :=
      covDerivConnectionDifference (I := I) g₀ gBase X Z Y x
    have hNN : Real.sqrt (g₀.inner x N N) ≤ C := by
      have h := covDerivConnectionDifference_gJet_le (I := I)
        hEq' hrev1 hrev2 (Set.mem_univ x)
        (basis (slots 0)) (basis (slots 2)) (basis (slots 1))
      rw [hunit (slots 0), hunit (slots 2), hunit (slots 1)] at h
      simpa [C, N, X, Y, Z] using h
    rw [hval]
    change |g₀.inner x N (W x)| ≤ C
    calc
      |g₀.inner x N (W x)| ≤
          Real.sqrt (g₀.inner x N N) *
            Real.sqrt (g₀.inner x (W x) (W x)) :=
        abs_metric_inner_le_sqrt_metric_quadratic
          (I := I) (M := M) g₀ x N (W x)
      _ = Real.sqrt (g₀.inner x N N) := by
        rw [hW, hunit (slots 3)]
        simp
      _ ≤ C := hNN
  have hcard :=
    normSq0S_le_card_of_component_bound (I := I) g₀ x 4 basis hinv T C hC0 hcompB
  have hcardval :
      (Fintype.card (Fin 4 → Fin (Module.finrank ℝ E)) : ℝ) =
        (Module.finrank ℝ E : ℝ) ^ 4 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    push_cast
    ring
  rw [hcardval] at hcard
  calc
    riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + 1) x
          ((iteratedCovGrad (I := I) g₀ 1 2 1
            (connectionDifferenceSection (I := I) gBase g₀)).toSection x) =
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + 1) x
          ((iteratedCovGrad (I := I) g₀ 0 3 1
            (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gBase)).toSection x) :=
      (metricLoweredConnectionDifferenceCoefficient_fiber_norm_sq_eq (I := I) (M := M) g₀ gBase 1 x).symm
    _ = normSq0S (I := I) g₀ x 4 T := by
      rw [riemannianFiberNormSq_iterCovGrad_eq (I := I) g₀ 3 1
        (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gBase) x,
        connLow_unit (I := I) g₀ gBase]
    _ ≤ d ^ 4 * C ^ 2 := by
      simpa [d] using hcard
    _ = connectionDifferenceOneSqC (E := E) Λ := rfl

noncomputable def connectionDifferenceTwoC (Λ : ℝ) : ℝ :=
  let C₁ := revJetOneC (E := E) Λ
  let C₂ := revJetTwoC (E := E) Λ
  let C₃ := revJetThreeC (E := E) Λ
  let C :=
    3 / 2 * Λ ^ 5 * C₃ +
      9 / 2 * Λ ^ 6 * C₁ * C₂ +
      3 * Λ ^ 7 * C₁ ^ 3
  (Module.finrank ℝ E : ℝ) ^ 5 * C ^ 2

omit [SigmaCompactSpace M] in
theorem uniformConnectionDifferenceTwo
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ}
    (hΛ : 1 ≤ Λ)
    (hcomp : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v)
    (hjet1 : MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ)
    (hjet2 : MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g₀ gBase Λ)
    (hjet3 : MetricCovDerivOrderBoundOn (I := I) Set.univ 3 g₀ gBase Λ) :
    ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + 2) x
          ((iteratedCovGrad (I := I) g₀ 1 2 2
            (connectionDifferenceSection (I := I) gBase g₀)).toSection x) ≤
        connectionDifferenceTwoC (E := E) Λ := by
  classical
  have hEq : MetricUniformEquivalentOn (I := I) Set.univ gBase g₀ Λ :=
    ⟨hΛ, fun x _ v => hcomp x v⟩
  have hEq' := metricUniformEquivalentOn_symm (I := I) hEq
  let C₁ : ℝ := revJetOneC (E := E) Λ
  let C₂ : ℝ := revJetTwoC (E := E) Λ
  let C₃ : ℝ := revJetThreeC (E := E) Λ
  have hrev1 := reverseJetOne (I := I) gBase g₀ hEq hjet1
  have hrev2 := reverseJetTwo (I := I) gBase g₀ hEq hjet1 hjet2
  have hrev3 := reverseJetThree (I := I) gBase g₀ hEq hjet1 hjet2 hjet3
  have hC₁0 : 0 ≤ C₁ := by
    dsimp [C₁, revJetOneC]
    positivity
  have hC₂0 : 0 ≤ C₂ := by
    dsimp [C₂, revJetTwoC]
    exact le_max_left _ _
  have hC₃0 : 0 ≤ C₃ := by
    dsimp [C₃, revJetThreeC]
    exact mul_nonneg (Real.sqrt_nonneg _) <|
      mul_nonneg (le_max_left _ _) (Real.sqrt_nonneg _)
  let C : ℝ :=
    3 / 2 * Λ ^ 5 * C₃ +
      9 / 2 * Λ ^ 6 * C₁ * C₂ +
      3 * Λ ^ 7 * C₁ ^ 3
  have hC0 : 0 ≤ C := by
    dsimp [C]
    positivity
  let d : ℝ := Module.finrank ℝ E
  have hd0 : 0 ≤ d := by
    dsimp [d]
    positivity
  intro x
  obtain ⟨basis, _hbasis, horth⟩ := centeredBasis (I := I) g₀ x
  have hinv : MetricInverseInBasis (I := I) g₀ x basis
      (identityInvMetric (Idx := Fin (Module.finrank ℝ E))) := by
    intro i j
    simpa [identityInvMetric, diagonalInvMetric] using
      DifferentialGeometry.Tensor0SBundle.metricInverseInBasis_of_orthonormal (I := I) g₀ basis horth i j
  have hunit : ∀ i, g₀.inner x (basis i) (basis i) = 1 := by
    intro i
    rw [horth i i]
    simp
  let T : Tensor0SSpace 5 I x :=
    iterCov (I := I) g₀ 3 (metricLoweredConnectionDifferenceField (I := I) g₀ gBase) 2 x
  have hcompB : ∀ slots : Fin 5 → Fin (Module.finrank ℝ E),
      |component0S (I := I) basis T slots| ≤ C := by
    intro slots
    let D : ContMDiffSection I E (∞ : WithTop ℕ∞)
        (TangentSpace I : M → Type _) :=
      ⟨smoothExtensionTangent (I := I) x (basis (slots 0)),
        smoothExtensionTangent_contMDiff (I := I) x (basis (slots 0))⟩
    let X : ContMDiffSection I E (∞ : WithTop ℕ∞)
        (TangentSpace I : M → Type _) :=
      ⟨smoothExtensionTangent (I := I) x (basis (slots 1)),
        smoothExtensionTangent_contMDiff (I := I) x (basis (slots 1))⟩
    let Y : ContMDiffSection I E (∞ : WithTop ℕ∞)
        (TangentSpace I : M → Type _) :=
      ⟨smoothExtensionTangent (I := I) x (basis (slots 2)),
        smoothExtensionTangent_contMDiff (I := I) x (basis (slots 2))⟩
    let Z : ContMDiffSection I E (∞ : WithTop ℕ∞)
        (TangentSpace I : M → Type _) :=
      ⟨smoothExtensionTangent (I := I) x (basis (slots 3)),
        smoothExtensionTangent_contMDiff (I := I) x (basis (slots 3))⟩
    let W : ContMDiffSection I E (∞ : WithTop ℕ∞)
        (TangentSpace I : M → Type _) :=
      ⟨smoothExtensionTangent (I := I) x (basis (slots 4)),
        smoothExtensionTangent_contMDiff (I := I) x (basis (slots 4))⟩
    have hD : D x = basis (slots 0) := by
      exact smoothExtensionTangent_eq (I := I) x (basis (slots 0))
    have hX : X x = basis (slots 1) := by
      exact smoothExtensionTangent_eq (I := I) x (basis (slots 1))
    have hY : Y x = basis (slots 2) := by
      exact smoothExtensionTangent_eq (I := I) x (basis (slots 2))
    have hZ : Z x = basis (slots 3) := by
      exact smoothExtensionTangent_eq (I := I) x (basis (slots 3))
    have hW : W x = basis (slots 4) := by
      exact smoothExtensionTangent_eq (I := I) x (basis (slots 4))
    have hvec : (fun a : Fin 5 => basis (slots a)) =
        vec5 (I := I) (basis (slots 0)) (basis (slots 1))
          (basis (slots 2)) (basis (slots 3)) (basis (slots 4)) := by
      funext a
      fin_cases a <;> simp [vec5]
    have hval :
        component0S (I := I) basis T slots =
          g₀.inner x
            (DifferentialGeometry.Geometry.Curvature.secondCovDerivConnectionDifference
              (I := I) g₀ gBase D X Z Y x) (W x) := by
      rw [component0S]
      rw [show (fun a : Fin 5 => basis (slots a)) =
          vec5 (I := I) (D x) (X x) (Y x) (Z x) (W x) by
        rw [hD, hX, hY, hZ, hW]
        exact hvec]
      exact connLowTwo_eval (I := I) gBase g₀ D X Y Z W x
    let N : TangentSpace I x :=
      DifferentialGeometry.Geometry.Curvature.secondCovDerivConnectionDifference
        (I := I) g₀ gBase D X Z Y x
    have hNN : Real.sqrt (g₀.inner x N N) ≤ C := by
      have h := second_covariant_derivative_connection_difference_norm_le (I := I)
        hEq' hrev1 hrev2 hrev3 (Set.mem_univ x)
        (basis (slots 0)) (basis (slots 1))
        (basis (slots 3)) (basis (slots 2))
      rw [hunit (slots 0), hunit (slots 1),
        hunit (slots 3), hunit (slots 2)] at h
      norm_num at h
      simpa [C, C₁, C₂, C₃, D, X, Y, Z, N] using h
    rw [hval]
    change |g₀.inner x N (W x)| ≤ C
    calc
      |g₀.inner x N (W x)| ≤
          Real.sqrt (g₀.inner x N N) *
            Real.sqrt (g₀.inner x (W x) (W x)) :=
        abs_metric_inner_le_sqrt_metric_quadratic
          (I := I) (M := M) g₀ x N (W x)
      _ = Real.sqrt (g₀.inner x N N) := by
        rw [hW, hunit (slots 4)]
        simp
      _ ≤ C := hNN
  have hcard :=
    normSq0S_le_card_of_component_bound (I := I) g₀ x 5 basis hinv T C hC0 hcompB
  have hcardval :
      (Fintype.card (Fin 5 → Fin (Module.finrank ℝ E)) : ℝ) =
        (Module.finrank ℝ E : ℝ) ^ 5 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    push_cast
    ring
  rw [hcardval] at hcard
  calc
    riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + 2) x
          ((iteratedCovGrad (I := I) g₀ 1 2 2
            (connectionDifferenceSection (I := I) gBase g₀)).toSection x) =
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + 2) x
          ((iteratedCovGrad (I := I) g₀ 0 3 2
            (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gBase)).toSection x) :=
      (metricLoweredConnectionDifferenceCoefficient_fiber_norm_sq_eq (I := I) (M := M) g₀ gBase 2 x).symm
    _ = normSq0S (I := I) g₀ x 5 T := by
      rw [riemannianFiberNormSq_iterCovGrad_eq (I := I) g₀ 3 2
        (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gBase) x,
        connLow_unit (I := I) g₀ gBase]
    _ ≤ d ^ 5 * C ^ 2 := by
      simpa [d] using hcard
    _ = connectionDifferenceTwoC (E := E) Λ := rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private theorem connLow_self_zero
    (g : SmoothRiemannianMetric I M) :
    metricLoweredConnectionDifferenceCoefficient (I := I) g g = 0 := by
  apply smoothCcTensor_ext_of_unitModel (I := I) (M := M) g
  intro x
  apply ContinuousMultilinearMap.ext
  intro m
  change unitModel (I := I) (M := M) g 3
      (metricLoweredConnectionDifferenceCoefficient (I := I) g g) x m = 0
  have hm : m = fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m i)) := by
    funext i
    rw [ContinuousLinearEquiv.apply_symm_apply]
  rw [hm]
  rw [connectionDifferenceLoweredCc_unitModel_apply]
  rw [PDE.DeTurck.connectionDifference_self]
  simp

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem wXi_base_eq
    (gBase g₀ : SmoothRiemannianMetric I M) :
    metricLoweredConnectionDifference (I := I) (M := M) g₀ g₀ gBase =
      -metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gBase := by
  unfold metricLoweredConnectionDifference
  rw [connLow_self_zero (I := I) g₀, zero_sub]

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem cometricCast_self
    (g : SmoothRiemannianMetric I M) :
    cometricCastG0 (I := I) g g =
      cometricDoubleTraceField (I := I) g 1 := by
  apply SmoothCcTensor.ext
  rfl

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem wOmega_base_eq
    (gBase g₀ : SmoothRiemannianMetric I M) :
    deTurckVectorFieldCovector (I := I) (M := M) g₀ g₀ gBase =
      operatorFieldApply (I := I) (M := M) g₀ 3 1
        (cometricDoubleTraceField (I := I) g₀ 1)
        (-metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gBase) := by
  unfold deTurckVectorFieldCovector
  rw [wXi_base_eq (I := I) gBase g₀, cometricCast_self (I := I) g₀]

omit [I.Boundaryless] [SigmaCompactSpace M] in
private theorem wOmega_trace
    (gBase g₀ : SmoothRiemannianMetric I M) :
    ccUnitField (I := I) g₀ 1
        (deTurckVectorFieldCovector (I := I) (M := M) g₀ g₀ gBase) =
      metricTraceFirstTwoField (I := I) (M := M) g₀
        (ccUnitField (I := I) g₀ 3
          (-metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gBase)) := by
  refine DFunLike.ext _ _ (fun x => ?_)
  rw [wOmega_base_eq (I := I) gBase g₀]
  rw [ccUnitField_apply, operatorFieldApplication_toSection, ContinuousLinearMap.comp_apply,
    metricTraceFirstTwoField_apply, ccUnitField_apply,
    cometricDoubleTraceField_toSection]
  exact cometricTrace_eq (I := I) g₀ 1 x
    ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
      (-metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gBase).toSection x)
      (unitZeroSec (I := I) (M := M) x))

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem wAlphaA_shift
    (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (i : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + i) x
        ((iteratedCovGrad (I := I) g₀ 0 2 i
          (deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g₀ g₁ g_bg)).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (1 + (i + 1)) x
        ((iteratedCovGrad (I := I) g₀ 0 1 (i + 1)
          (deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ g_bg)).toSection x) := by
  calc
    riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + i) x
        ((iteratedCovGrad (I := I) g₀ 0 2 i
          (deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g₀ g₁ g_bg)).toSection x)
        =
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + i) x
        ((iteratedCovGrad (I := I) g₀ 0 2 i
          (covGrad (I := I) (M := M) g₀ 0 1
            (deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ g_bg))).toSection x) := by
          rw [deTurckVectorFieldCovariantDerivativeLoweredBase]
          exact riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection
            (I := I) (M := M) g₀ (Equiv.swap (0 : Fin 2) 1)
            (covGrad (I := I) (M := M) g₀ 0 1
              (deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ g_bg)) i x
    _ =
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (1 + (i + 1)) x
        ((iteratedCovGrad (I := I) g₀ 0 1 (i + 1)
          (deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ g_bg)).toSection x) :=
      riemannianFiberNormSq_iteratedCovGrad_covGrad_comm_rs (I := I) (M := M) g₀ 0 1 i
        (deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ g_bg) x

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem riemannianFiberNormSq_neg
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (v : TensorRSSpace r s I x) :
    riemannianFiberNormSq (I := I) (M := M) g r s x (-v) =
      riemannianFiberNormSq (I := I) (M := M) g r s x v := by
  rw [riemannianFiberNormSq_eq_tensorInnerPointwise
      (I := I) (M := M) g r s x (-v),
    riemannianFiberNormSq_eq_tensorInnerPointwise
      (I := I) (M := M) g r s x v]
  rw [TensorRSSpace.toModel_neg]
  rw [← neg_one_smul ℝ
    (TensorRSSpace.toModel (𝕜 := ℝ) (E := E) (I := I) (M := M)
      (r := r) (s := s) (x := x) v),
    tensorInnerPointwise_smul_left, tensorInnerPointwise_smul_right]
  ring

omit [CompactSpace M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private theorem riemannianFiberNormSq_iter_neg
    (g : SmoothRiemannianMetric I M) (r s j : ℕ)
    (W : SmoothCcTensor g r s) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g r (s + j) x
        ((iteratedCovGrad (I := I) g r s j (-W)).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g r (s + j) x
        ((iteratedCovGrad (I := I) g r s j W).toSection x) := by
  rw [iteratedCovGrad_neg]
  rw [show
    ((-(iteratedCovGrad (I := I) g r s j W)).toSection x) =
        -((iteratedCovGrad (I := I) g r s j W).toSection x) from by
      rw [SmoothCcTensor.toSection_neg]
      rfl]
  exact riemannianFiberNormSq_neg (I := I) g r (s + j) x _

noncomputable def alphaOneC (Λ : ℝ) : ℝ :=
  Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 5 * connectionDifferenceTwoC (E := E) Λ)

omit [SigmaCompactSpace M] in
private theorem uniformOmegaTwo_of
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ}
    (hΛ : 1 ≤ Λ)
    (hcomp : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v)
    (hjet1 : MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ)
    (hjet2 : MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g₀ gBase Λ)
    (hjet3 : MetricCovDerivOrderBoundOn (I := I) Set.univ 3 g₀ gBase Λ) :
    ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (1 + 2) x
        ((iteratedCovGrad (I := I) g₀ 0 1 2
          (deTurckVectorFieldCovector (I := I) (M := M) g₀ g₀ gBase)).toSection x) ≤
        alphaOneC (E := E) Λ ^ 2 := by
  let KC : ℝ := connectionDifferenceTwoC (E := E) Λ
  have hKC0 : 0 ≤ KC := by
    dsimp [KC, connectionDifferenceTwoC]
    positivity
  have hC := uniformConnectionDifferenceTwo (I := I) gBase g₀
    hΛ hcomp hjet1 hjet2 hjet3
  let d : ℝ := Module.finrank ℝ E
  have hd0 : 0 ≤ d := by
    dsimp [d]
    positivity
  intro x
  rw [riemannianFiberNormSq_iterCovGrad_eq (I := I) g₀ 1 2
    (deTurckVectorFieldCovector (I := I) (M := M) g₀ g₀ gBase) x,
    wOmega_trace (I := I) gBase g₀]
  calc
    normSq0S (I := I) g₀ x (1 + 2)
        (iterCov (I := I) g₀ 1
          (metricTraceFirstTwoField (I := I) (M := M) g₀
            (ccUnitField (I := I) g₀ 3
              (-metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gBase))) 2 x)
        ≤ d ^ 5 *
          normSq0S (I := I) g₀ x (3 + 2)
            (iterCov (I := I) g₀ 3
              (ccUnitField (I := I) g₀ 3
                (-metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gBase)) 2 x) := by
          simpa [d] using trace31_norm_le (I := I) g₀
            (ccUnitField (I := I) g₀ 3
              (-metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gBase)) 2 x
    _ = d ^ 5 *
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + 2) x
          ((iteratedCovGrad (I := I) g₀ 0 3 2
            (-metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gBase)).toSection x) := by
          rw [riemannianFiberNormSq_iterCovGrad_eq (I := I) g₀ 3 2
            (-metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gBase) x]
    _ = d ^ 5 *
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + 2) x
          ((iteratedCovGrad (I := I) g₀ 0 3 2
            (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gBase)).toSection x) := by
          exact congrArg (fun z : ℝ => d ^ 5 * z)
            (riemannianFiberNormSq_iter_neg (I := I) g₀ 0 3 2
              (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gBase) x)
    _ = d ^ 5 *
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + 2) x
          ((iteratedCovGrad (I := I) g₀ 1 2 2
            (connectionDifferenceSection (I := I) gBase g₀)).toSection x) := by
          exact congrArg (fun z : ℝ => d ^ 5 * z)
            (metricLoweredConnectionDifferenceCoefficient_fiber_norm_sq_eq (I := I) (M := M) g₀ gBase 2 x)
    _ ≤ d ^ 5 * KC :=
      mul_le_mul_of_nonneg_left (hC x) (pow_nonneg hd0 5)
    _ = alphaOneC (E := E) Λ ^ 2 := by
      change d ^ 5 * KC = (Real.sqrt (d ^ 5 * KC)) ^ 2
      rw [Real.sq_sqrt (mul_nonneg (pow_nonneg hd0 5) hKC0)]

omit [SigmaCompactSpace M] in
private theorem uniformOmegaTwo
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ}
    (hΛ : 1 ≤ Λ)
    (hcomp : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v)
    (hjet1 : MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ)
    (hjet2 : MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g₀ gBase Λ)
    (hjet3 : MetricCovDerivOrderBoundOn (I := I) Set.univ 3 g₀ gBase Λ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (1 + 2) x
        ((iteratedCovGrad (I := I) g₀ 0 1 2
          (deTurckVectorFieldCovector (I := I) (M := M) g₀ g₀ gBase)).toSection x) ≤ K ^ 2 := by
  exact ⟨alphaOneC (E := E) Λ, Real.sqrt_nonneg _,
    uniformOmegaTwo_of (I := I) gBase g₀ hΛ hcomp hjet1 hjet2 hjet3⟩

omit [SigmaCompactSpace M] in
private theorem uniformAlphaOne_of
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ}
    (hΛ : 1 ≤ Λ)
    (hcomp : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v)
    (hjet1 : MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ)
    (hjet2 : MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g₀ gBase Λ)
    (hjet3 : MetricCovDerivOrderBoundOn (I := I) Set.univ 3 g₀ gBase Λ) :
    ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 1) x
        ((iteratedCovGrad (I := I) g₀ 0 2 1
          (deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g₀ g₀ gBase)).toSection x) ≤
        alphaOneC (E := E) Λ ^ 2 := by
  have hK := uniformOmegaTwo_of (I := I) gBase g₀
    hΛ hcomp hjet1 hjet2 hjet3
  intro x
  rw [wAlphaA_shift (I := I) g₀ g₀ gBase 1 x]
  simpa using hK x

omit [SigmaCompactSpace M] in
private theorem uniformAlphaOne
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ}
    (hΛ : 1 ≤ Λ)
    (hcomp : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v)
    (hjet1 : MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ)
    (hjet2 : MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g₀ gBase Λ)
    (hjet3 : MetricCovDerivOrderBoundOn (I := I) Set.univ 3 g₀ gBase Λ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 1) x
        ((iteratedCovGrad (I := I) g₀ 0 2 1
          (deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g₀ g₀ gBase)).toSection x) ≤ K ^ 2 := by
  exact ⟨alphaOneC (E := E) Λ, Real.sqrt_nonneg _,
    uniformAlphaOne_of (I := I) gBase g₀ hΛ hcomp hjet1 hjet2 hjet3⟩

noncomputable def ricciOneC (Λ Kb₀ Kb₁ : ℝ) : ℝ :=
  Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 5 *
    rmOneC (E := E) Λ Kb₀ Kb₁ ^ 2)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private theorem uniformRicOne_of
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ}
    (hΛ : 1 ≤ Λ)
    {Kb₀ Kb₁ : ℝ} (hKb₀0 : 0 ≤ Kb₀)
    (hKb₀ : ∀ (x : M) (v w u : TangentSpace I x),
      gBase.inner x (riemannOp (cov := LeviCivita (I := I) gBase) x v w u)
          (riemannOp (cov := LeviCivita (I := I) gBase) x v w u) ≤
        Kb₀ * gBase.inner x v v * gBase.inner x w w * gBase.inner x u u)
    (hKb₁0 : 0 ≤ Kb₁)
    (hKb₁ : ∀ x : M,
      Real.sqrt (normSq0S (I := I) gBase x 5
        (iterCov (I := I) gBase 4
          (metricRm04 (I := I) (M := M) gBase) 1 x)) ≤ Kb₁)
    (hcomp : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v)
    (hjet1 : MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ)
    (hjet2 : MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g₀ gBase Λ)
    (hjet3 : MetricCovDerivOrderBoundOn (I := I) Set.univ 3 g₀ gBase Λ) :
    ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 1) x
        ((iteratedCovGrad (I := I) g₀ 0 2 1
          (smoothCompactTensorOfField (I := I) g₀ 2
            (metricRicci (I := I) (M := M) g₀))).toSection x) ≤
        ricciOneC (E := E) Λ Kb₀ Kb₁ ^ 2 := by
  let KR : ℝ := rmOneC (E := E) Λ Kb₀ Kb₁
  have hRm := uniformRmSecOne_of (I := I) (M := M) gBase g₀ hΛ
    hKb₀0 hKb₀ hKb₁0 hKb₁ hcomp hjet1 hjet2 hjet3
  let d : ℝ := Module.finrank ℝ E
  let K : ℝ := ricciOneC (E := E) Λ Kb₀ Kb₁
  have hd0 : 0 ≤ d := by
    dsimp [d]
    positivity
  intro x
  have hcan :
      metricRicci (I := I) (M := M) g₀ =
        metricTraceCovariantFourField (I := I) (M := M) g₀
          (metricRm04 (I := I) (M := M) g₀) := by
    simpa [metricRicci, metricRm04, metricCov] using
      (levi_civita_ricci_section_eq_riemann_trace (I := I) (M := M) g₀)
  rw [riemannianFiberNormSq_iterCovGrad_eq (I := I) g₀ 2 1
      (smoothCompactTensorOfField (I := I) g₀ 2
        (metricRicci (I := I) (M := M) g₀)) x,
    smoothCompactTensorOfField_unit, hcan]
  calc
    normSq0S (I := I) g₀ x (2 + 1)
        (iterCov (I := I) g₀ 2
          (metricTraceCovariantFourField (I := I) (M := M) g₀
            (metricRm04 (I := I) (M := M) g₀)) 1 x)
        ≤ d ^ 5 *
          normSq0S (I := I) g₀ x (4 + 1)
            (iterCov (I := I) g₀ 4
              (metricRm04 (I := I) (M := M) g₀) 1 x) := by
          simpa [d] using
            (iterRic_normSq_le (I := I) g₀
              (metricRm04 (I := I) (M := M) g₀) 1 x)
    _ = d ^ 5 *
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + 1) x
          ((iteratedCovGrad (I := I) g₀ 0 4 1
            (riemannCurvatureSection (I := I) (M := M) g₀)).toSection x) := by
          rw [riemannianFiberNormSq_riemannCurvatureSection_eq (I := I) g₀ 1 x]
    _ ≤ d ^ 5 * KR ^ 2 :=
      mul_le_mul_of_nonneg_left (hRm x) (pow_nonneg hd0 5)
    _ = K ^ 2 := by
      dsimp [K, ricciOneC, KR, d]
      rw [Real.sq_sqrt (mul_nonneg (pow_nonneg hd0 5) (sq_nonneg KR))]

private theorem uniformRicOne
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ}
    (hΛ : 1 ≤ Λ)
    (hcomp : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v)
    (hjet1 : MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ)
    (hjet2 : MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g₀ gBase Λ)
    (hjet3 : MetricCovDerivOrderBoundOn (I := I) Set.univ 3 g₀ gBase Λ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 1) x
        ((iteratedCovGrad (I := I) g₀ 0 2 1
          (smoothCompactTensorOfField (I := I) g₀ 2
            (metricRicci (I := I) (M := M) g₀))).toSection x) ≤ K ^ 2 := by
  obtain ⟨Kb₀, hKb₀0, hKb₀⟩ :=
    exists_uniform_riemannOp_LeviCivita_gNorm_bound (I := I) (M := M) gBase
  obtain ⟨Kb₁, hKb₁0, hKb₁⟩ :=
    exists_curvJet_sup (I := I) (M := M) gBase 1
  refine ⟨ricciOneC (E := E) Λ Kb₀ Kb₁, Real.sqrt_nonneg _, ?_⟩
  exact uniformRicOne_of (I := I) gBase g₀ hΛ
    hKb₀0 hKb₀ hKb₁0 hKb₁ hcomp hjet1 hjet2 hjet3

private def ricciCc
    (g : SmoothRiemannianMetric I M) : SmoothCcTensor g 0 2 :=
  smoothCompactTensorOfField (I := I) g 2 (metricRicci (I := I) (M := M) g)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma unit_add2
    (g : SmoothRiemannianMetric I M)
    (S T : SmoothCcTensor g 0 2) (x : M) :
    unitModel (I := I) (M := M) g 2 (S + T) x =
      unitModel (I := I) (M := M) g 2 S x +
        unitModel (I := I) (M := M) g 2 T x := by
  rw [unitModel, unitModel, unitModel]
  have hsec : (S + T).toSection x = S.toSection x + T.toSection x := by
    rw [SmoothCcTensor.toSection_add]
    rfl
  rw [show
    ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
      (S + T).toSection x) (unitTensor (I := I) (M := M) x)) =
        (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
          S.toSection x) (unitTensor (I := I) (M := M) x) +
        (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
          T.toSection x) (unitTensor (I := I) (M := M) x) from by
      rw [hsec]
      rfl]
  rw [Tensor0SSpace.toModel_add]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma unit_add2_apply
    (g : SmoothRiemannianMetric I M)
    (S T : SmoothCcTensor g 0 2) (x : M)
    (v : Fin 2 → E) :
    unitModel (I := I) (M := M) g 2 (S + T) x v =
      unitModel (I := I) (M := M) g 2 S x v +
        unitModel (I := I) (M := M) g 2 T x v := by
  rw [unit_add2, add_apply]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma unit_smul2
    (g : SmoothRiemannianMetric I M)
    (c : ℝ) (T : SmoothCcTensor g 0 2) (x : M) :
    unitModel (I := I) (M := M) g 2 (c • T) x =
      c • unitModel (I := I) (M := M) g 2 T x := by
  rw [unitModel, unitModel]
  have hsec : (c • T).toSection x = c • T.toSection x := by
    rw [SmoothCcTensor.toSection_smul]
    rfl
  rw [show
    ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
      (c • T).toSection x) (unitTensor (I := I) (M := M) x)) =
        c • (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
          T.toSection x) (unitTensor (I := I) (M := M) x) from by
      rw [hsec]
      rfl]
  rw [Tensor0SSpace.toModel_smul]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma unit_smul2_apply
    (g : SmoothRiemannianMetric I M)
    (c : ℝ) (T : SmoothCcTensor g 0 2) (x : M)
    (v : Fin 2 → E) :
    unitModel (I := I) (M := M) g 2 (c • T) x v =
      c * unitModel (I := I) (M := M) g 2 T x v := by
  rw [unit_smul2, smul_apply, smul_eq_mul]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private theorem rhs_unit
    (gBase g : SmoothRiemannianMetric I M) (x : M)
    (v : Fin 2 → E) :
    unitModel (I := I) (M := M) g 2
        (deTurckRHSSection (I := I) gBase g) x v =
      deTurckRicciRHS (I := I) gBase g x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1)) := by
  rw [unitModel]
  rw [Tensor0SSpace.toModel_apply_model_vector]
  exact deTurckRHSSection_eval (I := I) gBase g x
    (fun i => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v i))

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private theorem ricci_unit
    (g : SmoothRiemannianMetric I M) (x : M)
    (v : Fin 2 → E) :
    unitModel (I := I) (M := M) g 2
        (ricciCc (I := I) (M := M) g) x v =
      ricciTensor (I := I) g x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1)) := by
  rw [unitModel]
  rw [Tensor0SSpace.toModel_apply_model_vector]
  change Tensor0SSpace.eval
    (ccUnitField (I := I) g 2 (ricciCc (I := I) (M := M) g) x)
      (fun i => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v i)) = _
  rw [ricciCc, smoothCompactTensorOfField_unit]
  rw [Tensor0SSpace.eval_eq]
  have hcmm : metricRicciAt (I := I) (M := M) g x
        (fun i => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v i)) =
      metricRicciAt (I := I) (M := M) g x
        (vec2 ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1))) :=
    congrArg _ (by
      funext i
      fin_cases i <;> rfl)
  rw [metricRicci_apply, hcmm]
  exact metricRicciAt_apply_eq_ricciTensor (I := I) g x
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1))

omit [SigmaCompactSpace M] in
private theorem rhs_split
    (gBase g : SmoothRiemannianMetric I M) :
    deTurckRHSSection (I := I) gBase g =
      ((-2 : ℝ) • ricciCc (I := I) (M := M) g +
        deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g g gBase) +
      domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1)
        (deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g g gBase) := by
  classical
  refine smoothCcTensor_ext_of_unitModel (I := I) (M := M) g (fun x => ?_)
  refine ContinuousMultilinearMap.ext (fun v => ?_)
  have hv : v = fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x
      ((![((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0)),
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1))] :
        Fin 2 → TangentSpace I x) i) := by
    funext i
    fin_cases i <;> simp
  have hswap :
      (fun i => v ((Equiv.swap (0 : Fin 2) 1) i)) =
        fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x
          ((![((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1)),
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))] :
            Fin 2 → TangentSpace I x) i) := by
    funext i
    fin_cases i <;> simp
  rw [rhs_unit, unit_add2_apply, unit_add2_apply,
    unit_smul2_apply, ricci_unit]
  rw [domDomCongrSection_unitModel, ContinuousMultilinearMap.domDomCongr_apply]
  rw [hswap, hv]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [deTurckVectorFieldCovariantDerivativeLoweredBase_unitModel_apply, deTurckVectorFieldCovariantDerivativeLoweredBase_unitModel_apply,
    deTurckRicciRHS_apply,
    DifferentialGeometry.PDE.RicciFlow.Pullback.cartan_formula_for_lie_deriv_metric]
  simp only [ContinuousLinearEquiv.symm_apply_apply]
  rw [g.symm x ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))]
  unfold deTurckVectorFieldSection
  ring

omit [SigmaCompactSpace M] in
private theorem rhs_one_split
    (gBase g : SmoothRiemannianMetric I M) :
    iteratedCovGrad (I := I) g 0 2 1
        (deTurckRHSSection (I := I) gBase g) =
      ((-2 : ℝ) • iteratedCovGrad (I := I) g 0 2 1
          (ricciCc (I := I) (M := M) g) +
        iteratedCovGrad (I := I) g 0 2 1
          (deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g g gBase)) +
      iteratedCovGrad (I := I) g 0 2 1
        (domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1)
          (deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g g gBase)) := by
  rw [rhs_split, iteratedCovGrad_add, iteratedCovGrad_add,
    iteratedCovGrad_smul]

noncomputable def ksupOneC (Λ Kb₀ Kb₁ : ℝ) : ℝ :=
  4 * (ricciOneC (E := E) Λ Kb₀ Kb₁ + alphaOneC (E := E) Λ)

omit [SigmaCompactSpace M] in
theorem uniformKsupOne_of
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ}
    (hΛ : 1 ≤ Λ)
    {Kb₀ Kb₁ : ℝ} (hKb₀0 : 0 ≤ Kb₀)
    (hKb₀ : ∀ (x : M) (v w u : TangentSpace I x),
      gBase.inner x (riemannOp (cov := LeviCivita (I := I) gBase) x v w u)
          (riemannOp (cov := LeviCivita (I := I) gBase) x v w u) ≤
        Kb₀ * gBase.inner x v v * gBase.inner x w w * gBase.inner x u u)
    (hKb₁0 : 0 ≤ Kb₁)
    (hKb₁ : ∀ x : M,
      Real.sqrt (normSq0S (I := I) gBase x 5
        (iterCov (I := I) gBase 4
          (metricRm04 (I := I) (M := M) gBase) 1 x)) ≤ Kb₁)
    (hcomp : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v)
    (hjet1 : MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ)
    (hjet2 : MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g₀ gBase Λ)
    (hjet3 : MetricCovDerivOrderBoundOn (I := I) Set.univ 3 g₀ gBase Λ) :
    ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 1) x
        ((iteratedCovGrad (I := I) g₀ 0 2 1
          (deTurckRHSSection (I := I) gBase g₀)).toSection x) ≤
        ksupOneC (E := E) Λ Kb₀ Kb₁ ^ 2 := by
  let KR : ℝ := ricciOneC (E := E) Λ Kb₀ Kb₁
  let KA : ℝ := alphaOneC (E := E) Λ
  have hKR0 : 0 ≤ KR := by
    dsimp [KR, ricciOneC]
    positivity
  have hKA0 : 0 ≤ KA := by
    dsimp [KA, alphaOneC]
    positivity
  have hRic := uniformRicOne_of (I := I) gBase g₀ hΛ
    hKb₀0 hKb₀ hKb₁0 hKb₁ hcomp hjet1 hjet2 hjet3
  have hAlpha := uniformAlphaOne_of (I := I) gBase g₀
    hΛ hcomp hjet1 hjet2 hjet3
  intro x
  let R1 := (iteratedCovGrad (I := I) g₀ 0 2 1
    (ricciCc (I := I) (M := M) g₀)).toSection x
  let A1 := (iteratedCovGrad (I := I) g₀ 0 2 1
    (deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g₀ g₀ gBase)).toSection x
  let P1 := (iteratedCovGrad (I := I) g₀ 0 2 1
    (domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1)
      (deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g₀ g₀ gBase))).toSection x
  have hR :
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 1) x R1 ≤
        KR ^ 2 := by
    simpa [R1, ricciCc] using hRic x
  have hA :
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 1) x A1 ≤
        KA ^ 2 := by
    simpa [A1] using hAlpha x
  have hP :
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 1) x P1 =
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 1) x A1 := by
    simpa [P1, A1] using
      (riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection
        (I := I) (M := M) g₀ (Equiv.swap (0 : Fin 2) 1)
        (deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g₀ g₀ gBase) 1 x)
  have hS :
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 1) x
          ((-2 : ℝ) • R1) =
        4 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 1) x R1 := by
    rw [DifferentialGeometry.TensorMetric.riemannianFiberNormSq_smul]
    norm_num
  have hRA :=
    riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 0 (2 + 1) x
      ((-2 : ℝ) • R1) A1
  have hRAP :=
    riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 0 (2 + 1) x
      (((-2 : ℝ) • R1) + A1) P1
  have hsum :
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 1) x
          (((-2 : ℝ) • R1) + A1 + P1) ≤
        16 * KR ^ 2 + 6 * KA ^ 2 := by
    nlinarith [hRA, hRAP, hR, hA, hS, hP]
  rw [rhs_one_split (I := I) gBase g₀]
  have hout :
      (((-2 : ℝ) • iteratedCovGrad (I := I) g₀ 0 2 1
          (ricciCc (I := I) (M := M) g₀) +
        iteratedCovGrad (I := I) g₀ 0 2 1
          (deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g₀ g₀ gBase)) +
        iteratedCovGrad (I := I) g₀ 0 2 1
          (domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1)
            (deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g₀ g₀ gBase))).toSection x =
        ((-2 : ℝ) • R1) + A1 + P1 := by
    rw [SmoothCcTensor.toSection_add, SmoothCcTensor.toSection_add,
      SmoothCcTensor.toSection_smul]
    rfl
  rw [hout]
  exact hsum.trans (by
    dsimp [ksupOneC, KR, KA]
    nlinarith [mul_nonneg hKR0 hKA0, sq_nonneg KA])

theorem uniformKsupOne
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ}
    (hΛ : 1 ≤ Λ)
    (hcomp : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v)
    (hjet1 : MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ)
    (hjet2 : MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g₀ gBase Λ)
    (hjet3 : MetricCovDerivOrderBoundOn (I := I) Set.univ 3 g₀ gBase Λ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 1) x
        ((iteratedCovGrad (I := I) g₀ 0 2 1
          (deTurckRHSSection (I := I) gBase g₀)).toSection x) ≤ K ^ 2 := by
  obtain ⟨Kb₀, hKb₀0, hKb₀⟩ :=
    exists_uniform_riemannOp_LeviCivita_gNorm_bound (I := I) (M := M) gBase
  obtain ⟨Kb₁, hKb₁0, hKb₁⟩ :=
    exists_curvJet_sup (I := I) (M := M) gBase 1
  refine ⟨ksupOneC (E := E) Λ Kb₀ Kb₁, ?_, ?_⟩
  · dsimp [ksupOneC]
    exact mul_nonneg (by norm_num) <|
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · exact uniformKsupOne_of (I := I) gBase g₀ hΛ
      hKb₀0 hKb₀ hKb₁0 hKb₁ hcomp hjet1 hjet2 hjet3

theorem uniformKsupLeOne
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ}
    (hΛ : 1 ≤ Λ) :
    ∃ Kstar : ℝ, 0 ≤ Kstar ∧
      ∀ g₀ : SmoothRiemannianMetric I M,
        (∀ (x : M) (v : TangentSpace I x),
          Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
            g₀.inner x v v ≤ Λ * gBase.inner x v v) →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g₀ gBase Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 3 g₀ gBase Λ →
        ∀ j : ℕ, j ≤ 1 → ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
            ((iteratedCovGrad (I := I) g₀ 0 2 j
              (deTurckRHSSection (I := I) gBase g₀)).toSection x) ≤ Kstar ^ 2 := by
  obtain ⟨Kb₀, hKb₀0, hKb₀⟩ :=
    exists_uniform_riemannOp_LeviCivita_gNorm_bound (I := I) (M := M) gBase
  obtain ⟨Kb₁, hKb₁0, hKb₁⟩ :=
    exists_curvJet_sup (I := I) (M := M) gBase 1
  let K₀ : ℝ := ksupZeroC (E := E) Λ Kb₀
  let K₁ : ℝ := ksupOneC (E := E) Λ Kb₀ Kb₁
  have hK₀0 : 0 ≤ K₀ := by
    dsimp [K₀]
    exact ksupZeroC_nonneg (E := E) hΛ
  have hK₁0 : 0 ≤ K₁ := by
    dsimp [K₁, ksupOneC]
    exact mul_nonneg (by norm_num) <|
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine ⟨K₀ + K₁, add_nonneg hK₀0 hK₁0, ?_⟩
  intro g₀ hcomp hjet1 hjet2 hjet3 j hj x
  have h0 := uniformKsupZero_of (I := I) (M := M) gBase g₀ hΛ
    hKb₀0 hKb₀ hcomp hjet1 hjet2
  have h1 := uniformKsupOne_of (I := I) gBase g₀ hΛ
    hKb₀0 hKb₀ hKb₁0 hKb₁ hcomp hjet1 hjet2 hjet3
  interval_cases j
  · exact (h0 x).trans (by
      nlinarith [mul_nonneg hK₀0 hK₁0, sq_nonneg K₁])
  · exact (h1 x).trans (by
      nlinarith [mul_nonneg hK₀0 hK₁0, sq_nonneg K₀])

theorem uniformKsupLow
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ}
    (hΛ : 1 ≤ Λ)
    (hcomp : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v)
    (hjet1 : MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ)
    (hjet2 : MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g₀ gBase Λ)
    (hjet3 : MetricCovDerivOrderBoundOn (I := I) Set.univ 3 g₀ gBase Λ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ j : ℕ, j ≤ 1 → ∀ x : M,
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
          ((iteratedCovGrad (I := I) g₀ 0 2 j
            (deTurckRHSSection (I := I) gBase g₀)).toSection x) ≤ K ^ 2 := by
  obtain ⟨K₀, hK₀, h0⟩ :=
    uniformKsupZero (I := I) (M := M) gBase g₀
      hΛ hcomp hjet1 hjet2
  obtain ⟨K₁, hK₁, h1⟩ :=
    uniformKsupOne (I := I) gBase g₀
      hΛ hcomp hjet1 hjet2 hjet3
  refine ⟨K₀ + K₁, add_nonneg hK₀ hK₁, ?_⟩
  intro j hj x
  interval_cases j
  · exact (h0 x).trans (by
      nlinarith [mul_nonneg hK₀ hK₁, sq_nonneg K₁])
  · exact (h1 x).trans (by
      nlinarith [mul_nonneg hK₀ hK₁, sq_nonneg K₀])

end RicciFlow
end PDE
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Bounds/Uniform/DeTurck/RHSFirstDerivative.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Application/FixedConnectionSecondOrderBounds.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq)
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

noncomputable def connFixH2C
    (gBase : SmoothRiemannianMetric I M) (Λ : ℝ) : ℝ :=
  let R₁ := revJetOneC (E := E) Λ
  let R₂ := revJetTwoC (E := E) Λ
  let R₃ := revJetThreeC (E := E) Λ
  let A₀ := 3 / 2 * Λ ^ 3 * R₁
  let A₁ := 3 / 2 * Λ ^ 4 * (R₂ + Λ * R₁ ^ 2)
  let A₂ :=
    3 / 2 * Λ ^ 5 * R₃ +
      9 / 2 * Λ ^ 6 * R₁ * R₂ +
      3 * Λ ^ 7 * R₁ ^ 3
  Real.sqrt
    (((3 : ℝ) ^ 3 * A₀ ^ 2 + (3 : ℝ) ^ 4 * A₁ ^ 2 +
        (3 : ℝ) ^ 5 * A₂ ^ 2) *
      (volCompareC (E := E) Λ *
        ((riemannianVolumeMeasure (I := I) (M := M) gBase) Set.univ).toReal))

noncomputable def connFixGridC (Λ : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then connectionDifferenceZeroSqC (E := E) Λ
  else if j = 1 then connectionDifferenceOneSqC (E := E) Λ
  else connectionDifferenceTwoC (E := E) Λ

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma connFixGridC_nonneg (Λ : ℝ) (j : ℕ) :
    0 ≤ connFixGridC (E := E) Λ j := by
  unfold connFixGridC
  split
  · unfold connectionDifferenceZeroSqC
    positivity
  · split
    · unfold connectionDifferenceOneSqC
      positivity
    · unfold connectionDifferenceTwoC
      positivity

omit [SigmaCompactSpace M] in
theorem connFix_grid_uniform
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ F : ℕ → ℝ, (∀ j, 0 ≤ F j) ∧
      ∀ g₀ : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g₀ Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g₀ gBase Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 3 g₀ gBase Λ →
        ∀ j, j < 3 → ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + j) x
              ((iteratedCovGrad (I := I) g₀ 1 2 j
                (connectionDifferenceSection (I := I) gBase g₀)).toSection x) ≤
            F j := by
  refine ⟨connFixGridC (E := E) Λ, connFixGridC_nonneg (E := E) Λ, ?_⟩
  intro g₀ hEq hjet1 hjet2 hjet3 j hj x
  have hcomp : ∀ (y : M) (v : TangentSpace I y),
      Λ⁻¹ * gBase.inner y v v ≤ g₀.inner y v v ∧
        g₀.inner y v v ≤ Λ * gBase.inner y v v :=
    fun y v => hEq.2 y (Set.mem_univ y) v
  by_cases hj0 : j = 0
  · subst j
    simpa [connFixGridC] using
      (uniformConnectionDifferenceZero (I := I) (M := M) gBase g₀ hΛ hcomp hjet1 x)
  by_cases hj1 : j = 1
  · subst j
    simpa [connFixGridC] using
      (uniformConnectionDifferenceOne (I := I) (M := M) gBase g₀ hΛ hcomp hjet1 hjet2 x)
  have hj2 : j = 2 := by omega
  subst j
  simpa [connFixGridC] using
    (uniformConnectionDifferenceTwo (I := I) (M := M) gBase g₀ hΛ hcomp hjet1 hjet2 hjet3 x)

theorem connFix_h2_uniform
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ F : ℝ, 0 ≤ F ∧
      ∀ g₀ : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g₀ Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g₀ gBase Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 3 g₀ gBase Λ →
        (∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g₀ 1 2 j
            (connectionDifferenceSection (I := I) gBase g₀)‖ ^ 2) ≤ F ^ 2 := by
  classical
  let R₁ : ℝ := revJetOneC (E := E) Λ
  let R₂ : ℝ := revJetTwoC (E := E) Λ
  let R₃ : ℝ := revJetThreeC (E := E) Λ
  let A₀ : ℝ := 3 / 2 * Λ ^ 3 * R₁
  let A₁ : ℝ := 3 / 2 * Λ ^ 4 * (R₂ + Λ * R₁ ^ 2)
  let A₂ : ℝ :=
    3 / 2 * Λ ^ 5 * R₃ +
      9 / 2 * Λ ^ 6 * R₁ * R₂ +
      3 * Λ ^ 7 * R₁ ^ 3
  let C₀ : ℝ := (3 : ℝ) ^ 3 * A₀ ^ 2
  let C₁ : ℝ := (3 : ℝ) ^ 4 * A₁ ^ 2
  let C₂ : ℝ := (3 : ℝ) ^ 5 * A₂ ^ 2
  let V : ℝ := volCompareC (E := E) Λ *
    ((riemannianVolumeMeasure (I := I) (M := M) gBase) Set.univ).toReal
  have hC₀ : 0 ≤ C₀ := by
    dsimp [C₀]
    positivity
  have hC₁ : 0 ≤ C₁ := by
    dsimp [C₁]
    positivity
  have hC₂ : 0 ≤ C₂ := by
    dsimp [C₂]
    positivity
  have hV : 0 ≤ V := by
    dsimp [V, volCompareC]
    positivity
  refine ⟨connFixH2C (E := E) (I := I) (M := M) gBase Λ,
    Real.sqrt_nonneg _, ?_⟩
  intro g₀ hEq hjet1 hjet2 hjet3
  have hcomp : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v :=
    fun x v => hEq.2 x (Set.mem_univ x) v
  have hpt₀ := uniformConnectionDifferenceZero (I := I) (M := M) gBase g₀
    hΛ hcomp hjet1
  have hpt₁ := uniformConnectionDifferenceOne (I := I) (M := M) gBase g₀
    hΛ hcomp hjet1 hjet2
  have hpt₂ := uniformConnectionDifferenceTwo (I := I) (M := M) gBase g₀
    hΛ hcomp hjet1 hjet2 hjet3
  have hpt₀' : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + 0) x
          ((iteratedCovGrad (I := I) g₀ 1 2 0
            (connectionDifferenceSection (I := I) gBase g₀)).toSection x) ≤ C₀ := by
    simpa only [C₀, A₀, R₁, connectionDifferenceZeroSqC, hDim, Nat.cast_ofNat] using hpt₀
  have hpt₁' : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + 1) x
          ((iteratedCovGrad (I := I) g₀ 1 2 1
            (connectionDifferenceSection (I := I) gBase g₀)).toSection x) ≤ C₁ := by
    simpa only [C₁, A₁, R₁, R₂, connectionDifferenceOneSqC, hDim, Nat.cast_ofNat] using hpt₁
  have hpt₂' : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + 2) x
          ((iteratedCovGrad (I := I) g₀ 1 2 2
            (connectionDifferenceSection (I := I) gBase g₀)).toSection x) ≤ C₂ := by
    simpa only [C₂, A₂, R₁, R₂, R₃, connectionDifferenceTwoC, hDim, Nat.cast_ofNat] using hpt₂
  have hvol := (volumeReal_cross (I := I) (M := M) gBase g₀ hEq).1
  have hvolV :
      ((riemannianVolumeMeasure (I := I) (M := M) g₀) Set.univ).toReal ≤ V := by
    simpa only [V] using hvol
  have hnorm₀ :
      ‖iteratedCovGrad (I := I) g₀ 1 2 0
          (connectionDifferenceSection (I := I) gBase g₀)‖ ^ 2 ≤ C₀ * V := by
    refine (norm_le_of_pointwise_fiberNormSq_bound_rs
      (I := I) (M := M) g₀ 1 (2 + 0)
      (iteratedCovGrad (I := I) g₀ 1 2 0
        (connectionDifferenceSection (I := I) gBase g₀)) C₀ ?_).trans ?_
    · exact hpt₀'
    · exact mul_le_mul_of_nonneg_left hvolV hC₀
  have hnorm₁ :
      ‖iteratedCovGrad (I := I) g₀ 1 2 1
          (connectionDifferenceSection (I := I) gBase g₀)‖ ^ 2 ≤ C₁ * V := by
    refine (norm_le_of_pointwise_fiberNormSq_bound_rs
      (I := I) (M := M) g₀ 1 (2 + 1)
      (iteratedCovGrad (I := I) g₀ 1 2 1
        (connectionDifferenceSection (I := I) gBase g₀)) C₁ ?_).trans ?_
    · exact hpt₁'
    · exact mul_le_mul_of_nonneg_left hvolV hC₁
  have hnorm₂ :
      ‖iteratedCovGrad (I := I) g₀ 1 2 2
          (connectionDifferenceSection (I := I) gBase g₀)‖ ^ 2 ≤ C₂ * V := by
    refine (norm_le_of_pointwise_fiberNormSq_bound_rs
      (I := I) (M := M) g₀ 1 (2 + 2)
      (iteratedCovGrad (I := I) g₀ 1 2 2
        (connectionDifferenceSection (I := I) gBase g₀)) C₂ ?_).trans ?_
    · exact hpt₂'
    · exact mul_le_mul_of_nonneg_left hvolV hC₂
  let f : ℕ → ℝ := fun j =>
    ‖iteratedCovGrad (I := I) g₀ 1 2 j
      (connectionDifferenceSection (I := I) gBase g₀)‖ ^ 2
  change (∑ j ∈ Finset.range 3, f j) ≤
    connFixH2C (E := E) (I := I) (M := M) gBase Λ ^ 2
  have hf₀ : f 0 ≤ C₀ * V := by simpa only [f] using hnorm₀
  have hf₁ : f 1 ≤ C₁ * V := by simpa only [f] using hnorm₁
  have hf₂ : f 2 ≤ C₂ * V := by simpa only [f] using hnorm₂
  calc
    ∑ j ∈ Finset.range 3, f j = f 0 + f 1 + f 2 := by
      norm_num [Finset.sum_range_succ]
    _ ≤ C₀ * V + C₁ * V + C₂ * V :=
      add_le_add (add_le_add hf₀ hf₁) hf₂
    _ = (C₀ + C₁ + C₂) * V := by ring
    _ = connFixH2C (E := E) (I := I) (M := M) gBase Λ ^ 2 := by
      change (C₀ + C₁ + C₂) * V = Real.sqrt ((C₀ + C₁ + C₂) * V) ^ 2
      rw [Real.sq_sqrt (mul_nonneg (add_nonneg (add_nonneg hC₀ hC₁) hC₂) hV)]

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Application/FixedConnectionSecondOrderBounds.lean ======
