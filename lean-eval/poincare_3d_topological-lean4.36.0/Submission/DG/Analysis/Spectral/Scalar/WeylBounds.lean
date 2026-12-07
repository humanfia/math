-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Spectral/Intrinsic/Garding/Spectrum/TailSummability.lean, DifferentialGeometry/Analysis/Spectral/Intrinsic/MetricRealization/Counting/Weyl.lean, DifferentialGeometry/Analysis/Spectral/Intrinsic/MetricRealization/Counting/Diagonal.lean, DifferentialGeometry/Analysis/Spectral/Scalar/WeylBounds.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Spectral.Intrinsic.MetricRealization.Regularity.Chart
import Submission.DG.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.Basic
import Submission.DG.Analysis.Integration.Measure.Riemannian.Invariance
import Submission.DG.Analysis.Spectral.Intrinsic.TensorHsInterpolationLimit
import Submission.DG.Analysis.Spectral.Tensor.Estimates.Embedding.H2Pointwise
import Submission.DG.Analysis.Spectral.Tensor.SobolevScale.Embedding.SmoothCompactSupportDense

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Spectral/Intrinsic/Garding/Spectrum/TailSummability.lean ======
section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

theorem counting_summable_dyadic {ι : Type*} (w : ι → ℝ) (hw : ∀ i, 1 ≤ w i)
    (q : ℕ) (A : ℝ) (hA : 0 ≤ A)
    (count : ℕ → Finset ι)
    (hcount_mem : ∀ (n : ℕ) (i : ι), w i < 2 ^ (n + 1) → i ∈ count n)
    (hcount_card : ∀ n : ℕ, ((count n).card : ℝ) ≤ A * 2 ^ ((n + 1) * q)) :
    Summable (fun i => (w i) ^ (-((q : ℝ) + 2))) := by
  classical
  set p : ℝ := (q : ℝ) + 2 with hp_def
  have hp_nn : (0 : ℝ) ≤ p := by rw [hp_def]; positivity
  set f : ι → ℝ := fun i => (w i) ^ (-p) with hf_def
  set shell : ι → ℕ := fun i => Nat.log 2 ⌊w i⌋₊ with hshell_def
  have hwpos : ∀ i, 0 < w i := fun i => lt_of_lt_of_le one_pos (hw i)
  have hwnn : ∀ i, 0 ≤ w i := fun i => (hwpos i).le
  have hfloor1 : ∀ i, 1 ≤ ⌊w i⌋₊ := fun i => (Nat.one_le_floor_iff (w i)).mpr (hw i)
  have h_lower : ∀ i, (2 : ℝ) ^ (shell i) ≤ w i := by
    intro i
    have h1 : 2 ^ (shell i) ≤ ⌊w i⌋₊ :=
      Nat.pow_log_le_self 2 (Nat.one_le_iff_ne_zero.mp (hfloor1 i))
    calc (2 : ℝ) ^ (shell i) = ((2 ^ (shell i) : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (⌊w i⌋₊ : ℝ) := by exact_mod_cast h1
      _ ≤ w i := Nat.floor_le (hwnn i)
  have h_upper : ∀ i, w i < 2 ^ (shell i + 1) := by
    intro i
    have h0 : ⌊w i⌋₊ < 2 ^ (shell i + 1) :=
      Nat.lt_pow_succ_log_self one_lt_two ⌊w i⌋₊
    have h1 : ⌊w i⌋₊ + 1 ≤ 2 ^ (shell i + 1) := Nat.succ_le_of_lt h0
    have h2 : w i < (⌊w i⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (w i)
    have h3 : (⌊w i⌋₊ : ℝ) + 1 ≤ (2 : ℝ) ^ (shell i + 1) := by
      calc (⌊w i⌋₊ : ℝ) + 1 = ((⌊w i⌋₊ + 1 : ℕ) : ℝ) := by push_cast; ring
        _ ≤ ((2 ^ (shell i + 1) : ℕ) : ℝ) := by exact_mod_cast h1
        _ = (2 : ℝ) ^ (shell i + 1) := by push_cast; ring
    linarith
  have h_mem_count : ∀ i, i ∈ count (shell i) := fun i => hcount_mem (shell i) i (h_upper i)
  have hf_nn : ∀ i, 0 ≤ f i := fun i => Real.rpow_nonneg (hwnn i) _
  have hf_le : ∀ i, f i ≤ (2 : ℝ) ^ (-(shell i : ℝ) * p) := by
    intro i
    rw [hf_def]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (shell i) := by positivity
    have hstep : (w i) ^ (-p) ≤ ((2 : ℝ) ^ (shell i)) ^ (-p) :=
      Real.rpow_le_rpow_of_nonpos h2pos (h_lower i) (neg_nonpos.mpr hp_nn)
    refine hstep.trans (le_of_eq ?_)
    rw [← Real.rpow_natCast (2 : ℝ) (shell i),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    ring_nf
  set g : ℕ → ℝ := fun m => A * 2 ^ q * (2 : ℝ) ^ (-(2 : ℝ) * m) with hg_def
  have hsummand_eq : (fun m : ℕ => (2 : ℝ) ^ (-(2 : ℝ) * m)) = fun m : ℕ => ((1 : ℝ) / 4) ^ m := by
    funext m
    have hbase : (2 : ℝ) ^ (-(2 : ℝ)) = (1 : ℝ) / 4 := by
      rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg (by norm_num), Real.rpow_natCast]
      norm_num
    rw [show (-(2 : ℝ) * (m : ℝ)) = ((m : ℝ) * (-(2 : ℝ))) by ring,
      Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg h2m_pos.le, Real.rpow_natCast]
    rw [← pow_mul, mul_comm m 2, pow_mul, ← inv_pow]
    norm_num
  have hbase_summable : Summable (fun m : ℕ => (2 : ℝ) ^ (-(2 : ℝ) * m)) := by
    rw [hsummand_eq]
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hg_summable : Summable g := hbase_summable.mul_left (A * 2 ^ q)
  have hg_nn : ∀ m, 0 ≤ g m := fun m => by rw [hg_def]; positivity
  refine summable_of_sum_le (c := ∑' m, g m) hf_nn (fun u => ?_)
  have hpartition :
      ∑ m ∈ u.image shell, ∑ i ∈ u with shell i = m, f i = ∑ i ∈ u, f i :=
    Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem shell hi) f
  rw [← hpartition]
  have hfiber : ∀ m ∈ u.image shell,
      ∑ i ∈ u with shell i = m, f i ≤ g m := by
    intro m _hm
    have hbound_each : ∀ i ∈ u.filter (fun i => shell i = m),
        f i ≤ (2 : ℝ) ^ (-(m : ℝ) * p) := by
      intro i hi
      have hsi : shell i = m := (Finset.mem_filter.mp hi).2
      have := hf_le i
      rwa [hsi] at this
    have hcard_le :
        (u.filter (fun i => shell i = m)).card ≤ (count m).card := by
      apply Finset.card_le_card
      intro i hi
      have hsi : shell i = m := (Finset.mem_filter.mp hi).2
      have := h_mem_count i
      rwa [hsi] at this
    calc ∑ i ∈ u with shell i = m, f i
        ≤ ∑ _i ∈ u.filter (fun i => shell i = m), (2 : ℝ) ^ (-(m : ℝ) * p) :=
          Finset.sum_le_sum hbound_each
      _ = ((u.filter (fun i => shell i = m)).card : ℝ) * (2 : ℝ) ^ (-(m : ℝ) * p) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((count m).card : ℝ) * (2 : ℝ) ^ (-(m : ℝ) * p) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by norm_num) _)
          exact_mod_cast hcard_le
      _ ≤ (A * 2 ^ ((m + 1) * q)) * (2 : ℝ) ^ (-(m : ℝ) * p) := by
          apply mul_le_mul_of_nonneg_right (hcount_card m)
            (Real.rpow_nonneg (by norm_num) _)
      _ = g m := by
          simp only [hg_def, hp_def]
          have h2pos : (0:ℝ) < 2 := by norm_num
          have h2q : (2 : ℝ) ^ ((m + 1) * q) = (2 : ℝ) ^ (((m : ℝ) * q + q) : ℝ) := by
            rw [← Real.rpow_natCast (2 : ℝ) ((m + 1) * q)]
            congr 1
            push_cast
            ring
          have h2qcast : (2 : ℝ) ^ q = (2 : ℝ) ^ ((q : ℝ)) := (Real.rpow_natCast 2 q).symm
          have hexpL : ((m : ℝ) * q + q) + (-(m : ℝ) * (q + 2)) = (q : ℝ) + (-2 * (m : ℝ)) := by
            ring
          rw [h2q, h2qcast, mul_assoc A, mul_assoc A,
            ← Real.rpow_add h2pos, ← Real.rpow_add h2pos, hexpL]
  refine (Finset.sum_le_sum hfiber).trans ?_
  exact hg_summable.sum_le_tsum _ (fun m _ => hg_nn m)

open MetricRealization
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] in
theorem eigenvalueTailSummable_of_polynomial_counting_bound
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (q : ℕ) (A : ℝ) (hA : 0 ≤ A)
    (count : ℕ → Finset (TensorSpectral.TensorEigenIdx (I := I) (M := M) g r s))
    (hcount_mem : ∀ (n : ℕ) (i : TensorSpectral.TensorEigenIdx (I := I) (M := M) g r s),
      1 + TensorEigenIdx.lambda (I := I) (M := M) i < 2 ^ (n + 1) → i ∈ count n)
    (hcount_card : ∀ n : ℕ, ((count n).card : ℝ) ≤ A * 2 ^ ((n + 1) * q)) :
    EigenvalueTailSummable (I := I) (M := M) g r s := by
  refine ⟨(q : ℝ) + 2, by positivity, ?_⟩
  have hw : ∀ i : TensorSpectral.TensorEigenIdx (I := I) (M := M) g r s,
      (1 : ℝ) ≤ 1 + TensorEigenIdx.lambda (I := I) (M := M) i := by
    intro i
    have := tensor_lambda_nonneg (I := I) (M := M) i
    linarith
  exact counting_summable_dyadic
    (fun i => 1 + TensorEigenIdx.lambda (I := I) (M := M) i) hw q A hA count
    hcount_mem hcount_card

end Spectral
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Intrinsic/Garding/Spectrum/TailSummability.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Intrinsic/MetricRealization/Counting/Weyl.lean ======
section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral
namespace MetricRealization

open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

def EigenvalueCountingBound (g : SmoothRiemannianMetric I M) (r s : ℕ) : Prop :=
  ∃ (q : ℕ) (A : ℝ), 0 ≤ A ∧
    ∃ count : ℝ → Finset (TensorSpectral.TensorEigenIdx (I := I) (M := M) g r s),
      (∀ (Λ : ℝ) (i : TensorSpectral.TensorEigenIdx (I := I) (M := M) g r s),
        1 + TensorEigenIdx.lambda (I := I) (M := M) i < Λ → i ∈ count Λ) ∧
      (∀ Λ : ℝ, ((count Λ).card : ℝ) ≤ A * Λ ^ q)

omit [NeZero (Module.finrank ℝ E)] in
theorem eigenvalueTailSummable_of_countingBound
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (h : EigenvalueCountingBound (I := I) (M := M) g r s) :
    EigenvalueTailSummable (I := I) (M := M) g r s := by
  obtain ⟨q, A, hA, count, hcount_mem, hcount_card⟩ := h
  refine eigenvalueTailSummable_of_polynomial_counting_bound (I := I) (M := M) g r s q A hA
    (fun n => count ((2 : ℝ) ^ (n + 1))) ?_ ?_
  · intro n i hi
    exact hcount_mem ((2 : ℝ) ^ (n + 1)) i hi
  · intro n
    refine (hcount_card ((2 : ℝ) ^ (n + 1))).trans (le_of_eq ?_)
    congr 1
    rw [← pow_mul]

theorem spectralChartRegularity_of_countingBound
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (h : EigenvalueCountingBound (I := I) (M := M) g r s) :
    SpectralChartRegularity (I := I) (M := M) g r s :=
  spectralChartRegularity_of_eigenvalueTailSummable (I := I) (M := M) g r s
    (eigenvalueTailSummable_of_countingBound (I := I) (M := M) g r s h)

theorem spectralSmoothRealizesAsSmooth_of_countingBound
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (h : EigenvalueCountingBound (I := I) (M := M) g r s) :
    SpectralSmoothRealizesAsSmooth (I := I) (M := M) g r s :=
  spectralSmoothRealizesAsSmooth_of_eigenvalueTailSummable (I := I) (M := M) g r s
    (eigenvalueTailSummable_of_countingBound (I := I) (M := M) g r s h)

end MetricRealization
end Spectral
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Intrinsic/MetricRealization/Counting/Weyl.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Intrinsic/MetricRealization/Counting/Diagonal.lean ======
section

open DifferentialGeometry.TensorMetric (tensorInnerPointwise)
open DifferentialGeometry.Geometry.Curvature

noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral
namespace MetricRealization

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
theorem smoothCcTensor_normSq_eq_integral
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (S : SmoothCcTensor g r s) :
    ‖S‖ ^ 2 =
      ∫ x, tensorInnerPointwise (I := I) (M := M) g r s x (S.toFun x) (S.toFun x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  rw [SmoothCcTensor.norm_def, tensorL2Norm_def,
    Real.sq_sqrt (tensorL2Inner_nonneg (I := I) (M := M) g r s S.toFun)]
  rfl

theorem eigenvectorSmooth_norm_eq_one
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorSpectral.TensorEigenIdx (I := I) (M := M) g r s) :
    ‖eigenvectorSmooth (I := I) (M := M) g r s i‖ = 1 := by
  have h_class : (eigenvectorSmooth (I := I) (M := M) g r s i :
        TensorL2 r s g) =
      tensorResolventEigenbasisVec (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s) i :=
    eigenvectorSmooth_toL2 (I := I) (M := M) g r s i
  have h_one := (tensorResolventEigenbasisVec_orthonormal (I := I) (M := M)
    (g := g) (r := r) (s := s)
    (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s)).norm_eq_one i
  have h_coe : ‖(eigenvectorSmooth (I := I) (M := M) g r s i :
        TensorL2 r s g)‖ =
      ‖eigenvectorSmooth (I := I) (M := M) g r s i‖ :=
    UniformSpace.Completion.norm_coe _
  rw [h_class, h_one] at h_coe
  exact h_coe.symm

theorem eigenvectorSmooth_integral_normSq_eq_one
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorSpectral.TensorEigenIdx (I := I) (M := M) g r s) :
    ∫ x, tensorInnerPointwise (I := I) (M := M) g r s x
        ((eigenvectorSmooth (I := I) (M := M) g r s i).toFun x)
        ((eigenvectorSmooth (I := I) (M := M) g r s i).toFun x)
      ∂(riemannianVolumeMeasure (I := I) (M := M) g) = 1 := by
  have h := smoothCcTensor_normSq_eq_integral (I := I) (M := M) g r s
    (eigenvectorSmooth (I := I) (M := M) g r s i)
  rw [eigenvectorSmooth_norm_eq_one (I := I) (M := M) g r s i] at h
  rw [← h]; norm_num

def diagonalKernel (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (F : Finset (TensorSpectral.TensorEigenIdx (I := I) (M := M) g r s)) (x : M) : ℝ :=
  ∑ i ∈ F,
    tensorInnerPointwise (I := I) (M := M) g r s x
      ((eigenvectorSmooth (I := I) (M := M) g r s i).toFun x)
      ((eigenvectorSmooth (I := I) (M := M) g r s i).toFun x)

private lemma diagonalKernel_summand_integrable
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorSpectral.TensorEigenIdx (I := I) (M := M) g r s) :
    Integrable
      (fun x => tensorInnerPointwise (I := I) (M := M) g r s x
        ((eigenvectorSmooth (I := I) (M := M) g r s i).toFun x)
        ((eigenvectorSmooth (I := I) (M := M) g r s i).toFun x))
      (riemannianVolumeMeasure (I := I) (M := M) g) :=
  (SmoothCcTensor.memL2_toFun (I := I) (M := M)
    (eigenvectorSmooth (I := I) (M := M) g r s i)).integrable_inner_self

theorem finsetCard_eq_integral_diagonalKernel
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (F : Finset (TensorSpectral.TensorEigenIdx (I := I) (M := M) g r s)) :
    (F.card : ℝ) =
      ∫ x, diagonalKernel (I := I) (M := M) g r s F x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  simp only [diagonalKernel]
  rw [MeasureTheory.integral_finsetSum F
    (fun i _ => diagonalKernel_summand_integrable (I := I) (M := M) g r s i)]
  rw [Finset.sum_congr rfl
    (fun i _ => eigenvectorSmooth_integral_normSq_eq_one (I := I) (M := M) g r s i)]
  simp

private lemma diagonalKernel_integrable
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (F : Finset (TensorSpectral.TensorEigenIdx (I := I) (M := M) g r s)) :
    Integrable (diagonalKernel (I := I) (M := M) g r s F)
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
  have h : diagonalKernel (I := I) (M := M) g r s F =
      fun x => ∑ i ∈ F,
        tensorInnerPointwise (I := I) (M := M) g r s x
          ((eigenvectorSmooth (I := I) (M := M) g r s i).toFun x)
          ((eigenvectorSmooth (I := I) (M := M) g r s i).toFun x) := rfl
  rw [h]
  exact MeasureTheory.integrable_finsetSum F
    (fun i _ => diagonalKernel_summand_integrable (I := I) (M := M) g r s i)

theorem eigenvalueCountingBound_of_pointwiseDiagonalKernelBound
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (q : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (count : ℝ → Finset (TensorSpectral.TensorEigenIdx (I := I) (M := M) g r s))
    (hmem : ∀ (Λ : ℝ) (i : TensorSpectral.TensorEigenIdx (I := I) (M := M) g r s),
      1 + TensorEigenIdx.lambda (I := I) (M := M) i < Λ → i ∈ count Λ)
    (hkernel : ∀ (Λ : ℝ) (x : M),
      diagonalKernel (I := I) (M := M) g r s (count Λ) x ≤ B * Λ ^ q) :
    EigenvalueCountingBound (I := I) (M := M) g r s := by
  have hfin : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  set vol : ℝ :=
    (riemannianVolumeMeasure (I := I) (M := M) g).real Set.univ with hvol_def
  have hvol_nonneg : 0 ≤ vol := by rw [hvol_def]; exact MeasureTheory.measureReal_nonneg
  refine ⟨q, B * vol, mul_nonneg hB hvol_nonneg, count, hmem, ?_⟩
  intro Λ
  rw [finsetCard_eq_integral_diagonalKernel (I := I) (M := M) g r s (count Λ)]
  have h_int_mono :
      ∫ x, diagonalKernel (I := I) (M := M) g r s (count Λ) x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) ≤
        ∫ _x, B * Λ ^ q ∂(riemannianVolumeMeasure (I := I) (M := M) g) :=
    MeasureTheory.integral_mono
      (diagonalKernel_integrable (I := I) (M := M) g r s (count Λ))
      (MeasureTheory.integrable_const _)
      (fun x => hkernel Λ x)
  refine le_trans h_int_mono (le_of_eq ?_)
  rw [MeasureTheory.integral_const, smul_eq_mul, ← hvol_def]
  ring

end MetricRealization
end Spectral
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Intrinsic/MetricRealization/Counting/Diagonal.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Scalar/WeylBounds.lean ======
section

open DifferentialGeometry.TensorMetric
  (riemannianFiberNormSq_eq_tensorInnerPointwise)
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral (eigenvectorSmooth)
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private noncomputable def scalarCombo
    (g : SmoothRiemannianMetric I M)
    (F : Finset (TensorEigenIdx (I := I) (M := M) g 0 0))
    (c : TensorEigenIdx (I := I) (M := M) g 0 0 → ℝ) :
    SmoothCcTensor g 0 0 :=
  ∑ i ∈ F, c i • eigenvectorSmooth (I := I) (M := M) g 0 0 i

private lemma combo_hs
    (g : SmoothRiemannianMetric I M)
    (F : Finset (TensorEigenIdx (I := I) (M := M) g 0 0))
    (c : TensorEigenIdx (I := I) (M := M) g 0 0 → ℝ)
    (σ : ℝ) (hσ : 0 ≤ σ) :
    ccTensorToHs (I := I) (M := M) g 0 σ
        (scalarCombo (I := I) (M := M) g F c) =
      ∑ i ∈ F, c i •
        tensorHsBasisVec (I := I) (M := M)
          (g := g) (r := 0) (s := 0) σ i := by
  rw [← ccToHsLin_apply]
  simp only [scalarCombo, map_sum, map_smul, ccToHsLin_apply,
    ccToHs_eigen (I := I) (M := M) g 0 hσ]

omit [BoundarylessManifold I M] in
private lemma combo_val
    (g : SmoothRiemannianMetric I M)
    (F : Finset (TensorEigenIdx (I := I) (M := M) g 0 0))
    (c : TensorEigenIdx (I := I) (M := M) g 0 0 → ℝ)
    (x : M) :
    TensorRSField.scalar0
        (scalarCombo (I := I) (M := M) g F c).toSection x =
      ∑ i ∈ F, c i * TensorRSField.scalar0
        (eigenvectorSmooth (I := I) (M := M) g 0 0 i).toSection x := by
  classical
  induction F using Finset.induction_on with
  | empty =>
      simp [scalarCombo]
  | @insert i F hi ih =>
      unfold scalarCombo at ih ⊢
      simp [hi, ih, smul_eq_mul]

omit [BoundarylessManifold I M] [NeZero (Module.finrank ℝ E)] in
open scoped Classical in
private lemma basis_sum_coeff
    (g : SmoothRiemannianMetric I M)
    (F : Finset (TensorEigenIdx (I := I) (M := M) g 0 0))
    (c : TensorEigenIdx (I := I) (M := M) g 0 0 → ℝ)
    (σ : ℝ) (i : TensorEigenIdx (I := I) (M := M) g 0 0) :
    (∑ j ∈ F, c j •
      tensorHsBasisVec (I := I) (M := M)
        (g := g) (r := 0) (s := 0) σ j).coeff i =
      if i ∈ F then c i else 0 := by
  classical
  induction F using Finset.induction_on with
  | empty =>
      simp
  | @insert j F hj ih =>
      rw [Finset.sum_insert hj]
      simp only [TensorHs.add_coeff, TensorHs.smul_coeff,
        tensorHsBasisVec_coeff]
      by_cases hij : i = j
      · subst i
        rw [ih, ite_eq_right hj]
        simp [hj]
      · simp [hij, ih]

private lemma combo_norm_sq
    (g : SmoothRiemannianMetric I M)
    (F : Finset (TensorEigenIdx (I := I) (M := M) g 0 0))
    (c : TensorEigenIdx (I := I) (M := M) g 0 0 → ℝ)
    (σ : ℝ) (hσ : 0 ≤ σ) :
    ‖ccTensorToHs (I := I) (M := M) g 0 σ
        (scalarCombo (I := I) (M := M) g F c)‖ ^ 2 =
      ∑ i ∈ F, tensorSobolevWeight (I := I) (M := M) i σ * (c i) ^ 2 := by
  rw [combo_hs (I := I) (M := M) g F c σ hσ,
    TensorHs.norm_sq_eq_tsum]
  rw [tsum_eq_sum (s := F) (f := fun i =>
    tensorSobolevWeight (I := I) (M := M) i σ *
      ((∑ j ∈ F, c j •
        tensorHsBasisVec (I := I) (M := M)
          (g := g) (r := 0) (s := 0) σ j).coeff i) ^ 2) ?_]
  · refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [basis_sum_coeff (I := I) (M := M), ite_eq_left hi]
  · intro i hi
    change tensorSobolevWeight (I := I) (M := M) i σ *
      ((∑ j ∈ F, c j •
        tensorHsBasisVec (I := I) (M := M)
          (g := g) (r := 0) (s := 0) σ j).coeff i) ^ 2 = 0
    rw [basis_sum_coeff (I := I) (M := M), ite_eq_right hi]
    ring

theorem scalar_diag_le
    (g : SmoothRiemannianMetric I M) :
    ∃ (q : ℕ) (B : ℝ), 0 ≤ B ∧
      ∃ count : ℝ → Finset (TensorEigenIdx (I := I) (M := M) g 0 0),
        (∀ (Λ : ℝ) (i : TensorEigenIdx (I := I) (M := M) g 0 0),
          1 + TensorEigenIdx.lambda (I := I) (M := M) i < Λ →
            i ∈ count Λ) ∧
        (∀ (Λ : ℝ) (x : M),
          diagonalKernel (I := I) (M := M) g 0 0 (count Λ) x ≤
            B * Λ ^ q) := by
  classical
  let k : ℕ := Module.finrank ℝ E / 2 + 1
  let count : ℝ → Finset (TensorEigenIdx (I := I) (M := M) g 0 0) :=
    fun Λ =>
      (tensorEigenIdx_one_add_lambda_lt_finite
        (I := I) (M := M) g 0 0 Λ).toFinset
  obtain ⟨C, hC, hpoint⟩ := scalar0_abs_le_hs (I := I) (M := M) g
  refine ⟨2 * k, C ^ 2, sq_nonneg C, count, ?_, ?_⟩
  · intro Λ i hi
    change i ∈ (tensorEigenIdx_one_add_lambda_lt_finite
      (I := I) (M := M) g 0 0 Λ).toFinset
    rw [(tensorEigenIdx_one_add_lambda_lt_finite
      (I := I) (M := M) g 0 0 Λ).mem_toFinset]
    exact hi
  · intro Λ x
    by_cases hΛ : 1 < Λ
    · let F := count Λ
      let c : TensorEigenIdx (I := I) (M := M) g 0 0 → ℝ :=
        fun i => TensorRSField.scalar0
          (eigenvectorSmooth (I := I) (M := M) g 0 0 i).toSection x
      let S : ℝ := ∑ i ∈ F, (c i) ^ 2
      have hS : 0 ≤ S := Finset.sum_nonneg (fun i _ => sq_nonneg (c i))
      have hkernel :
          diagonalKernel (I := I) (M := M) g 0 0 F x = S := by
        unfold diagonalKernel S
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [← scalar0_fiber_sq (I := I) (M := M) g
          (eigenvectorSmooth (I := I) (M := M) g 0 0 i) x]
        symm
        rw [riemannianFiberNormSq_eq_tensorInnerPointwise]
        rfl
      have hvalue :
          TensorRSField.scalar0
              (scalarCombo (I := I) (M := M) g F c).toSection x = S := by
        rw [combo_val (I := I) (M := M) g F c x]
        unfold S
        refine Finset.sum_congr rfl (fun i _ => ?_)
        change c i * c i = c i ^ 2
        ring
      have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := by positivity
      have hpoint' :
          S ≤ C * ‖ccTensorToHs (I := I) (M := M) g 0 (k : ℝ)
            (scalarCombo (I := I) (M := M) g F c)‖ := by
        have h := hpoint (scalarCombo (I := I) (M := M) g F c) x
        rw [hvalue, abs_of_nonneg hS] at h
        exact h
      have hpoint_sq :
          S ^ 2 ≤ C ^ 2 *
            ‖ccTensorToHs (I := I) (M := M) g 0 (k : ℝ)
              (scalarCombo (I := I) (M := M) g F c)‖ ^ 2 := by
        have hright : 0 ≤ C *
            ‖ccTensorToHs (I := I) (M := M) g 0 (k : ℝ)
              (scalarCombo (I := I) (M := M) g F c)‖ :=
          mul_nonneg hC (norm_nonneg _)
        have hsquare := pow_le_pow_left₀ hS hpoint' 2
        nlinarith
      have hnorm :
          ‖ccTensorToHs (I := I) (M := M) g 0 (k : ℝ)
              (scalarCombo (I := I) (M := M) g F c)‖ ^ 2 ≤
            Λ ^ k * S := by
        rw [combo_norm_sq (I := I) (M := M) g F c (k : ℝ) hk_nonneg]
        unfold S
        calc
          ∑ i ∈ F, tensorSobolevWeight (I := I) (M := M) i (k : ℝ) *
                (c i) ^ 2 ≤
              ∑ i ∈ F, Λ ^ k * (c i) ^ 2 := by
            refine Finset.sum_le_sum (fun i hi => ?_)
            have hi_lt :
                1 + TensorEigenIdx.lambda (I := I) (M := M) i < Λ := by
              change i ∈ (tensorEigenIdx_one_add_lambda_lt_finite
                (I := I) (M := M) g 0 0 Λ).toFinset at hi
              rw [(tensorEigenIdx_one_add_lambda_lt_finite
                (I := I) (M := M) g 0 0 Λ).mem_toFinset] at hi
              exact hi
            have hbase :
                0 ≤ 1 + TensorEigenIdx.lambda (I := I) (M := M) i := by
              linarith [tensor_lambda_nonneg (I := I) (M := M) i]
            calc
              tensorSobolevWeight (I := I) (M := M) i (k : ℝ) * (c i) ^ 2 =
                  (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ k *
                    (c i) ^ 2 := by
                      unfold tensorSobolevWeight
                      rw [Real.rpow_natCast]
              _ ≤ Λ ^ k * (c i) ^ 2 :=
                mul_le_mul_of_nonneg_right
                  (pow_le_pow_left₀ hbase hi_lt.le k) (sq_nonneg _)
          _ = Λ ^ k * ∑ i ∈ F, (c i) ^ 2 := by
            rw [Finset.mul_sum]
      have hmain : S ^ 2 ≤ C ^ 2 * (Λ ^ k * S) :=
        hpoint_sq.trans
          (mul_le_mul_of_nonneg_left hnorm (sq_nonneg C))
      have hsmall : S ≤ C ^ 2 * Λ ^ k := by
        by_cases hS0 : S = 0
        · rw [hS0]
          exact mul_nonneg (sq_nonneg C)
            (pow_nonneg (le_trans zero_le_one hΛ.le) k)
        · have hSpos : 0 < S := lt_of_le_of_ne hS (Ne.symm hS0)
          nlinarith
      have hpow : Λ ^ k ≤ Λ ^ (2 * k) :=
        pow_le_pow_right₀ hΛ.le (by omega)
      rw [hkernel]
      exact hsmall.trans
        (mul_le_mul_of_nonneg_left hpow (sq_nonneg C))
    · have hcount : count Λ = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        have hi_lt :
            1 + TensorEigenIdx.lambda (I := I) (M := M) i < Λ := by
          simpa only [count, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hi
        exact (not_lt_of_ge
          (by linarith [tensor_lambda_nonneg (I := I) (M := M) i])) hi_lt
      have hpow : 0 ≤ Λ ^ (2 * k) := by
        rw [mul_comm 2 k, pow_mul]
        positivity
      rw [hcount]
      simpa only [diagonalKernel, Finset.sum_empty] using
        (mul_nonneg (sq_nonneg C) hpow)

theorem scalar_eigen_tail
    (g : SmoothRiemannianMetric I M) :
    EigenvalueTailSummable (I := I) (M := M) g 0 0 := by
  obtain ⟨q, B, hB, count, hmem, hkernel⟩ :=
    scalar_diag_le (I := I) (M := M) g
  exact eigenvalueTailSummable_of_countingBound (I := I) (M := M) g 0 0
    (eigenvalueCountingBound_of_pointwiseDiagonalKernelBound
      (I := I) (M := M) g 0 0 q B hB count hmem hkernel)

end DifferentialGeometry.Analysis.Spectral
end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Scalar/WeylBounds.lean ======
