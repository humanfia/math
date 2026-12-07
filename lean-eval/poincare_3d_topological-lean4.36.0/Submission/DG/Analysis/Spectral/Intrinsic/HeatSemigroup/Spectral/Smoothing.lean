-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Parabolic/TensorHeatEquation/Smoothing/Sobolev.lean, DifferentialGeometry/Analysis/Parabolic/AbstractSemigroup/Spectral/SemigroupContinuity.lean, DifferentialGeometry/Analysis/Spectral/Intrinsic/HeatSemigroup/Basic.lean, DifferentialGeometry/Analysis/Spectral/Intrinsic/HeatSemigroup/Spectral/Smoothing.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Submission.DG.Analysis.Spectral.Tensor.SobolevScale.Basic.FractionalPower
import Submission.DG.Analysis.Spectral.Tensor.SobolevScale.Defs
import Submission.DG.Analysis.Parabolic.AbstractSemigroup.Spectral.SemigroupLaw
import Submission.DG.Analysis.Spectral.Intrinsic.CompactResolvent
import Submission.DG.Analysis.Sobolev.Embedding.CovariantDerivative.Cm

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Parabolic/TensorHeatEquation/Smoothing/Sobolev.lean ======
section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorHeatEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

def tensorSmoothingConst (μ : ℝ) : ℝ :=
  max 1 ((μ / 2) ^ μ * Real.exp (-μ) * Real.exp 2)

lemma one_le_tensorSmoothingConst (μ : ℝ) : 1 ≤ tensorSmoothingConst μ :=
  le_max_left _ _

lemma tensorSmoothingConst_pos (μ : ℝ) : 0 < tensorSmoothingConst μ :=
  lt_of_lt_of_le one_pos (one_le_tensorSmoothingConst μ)

lemma tensorSmoothingConst_nonneg (μ : ℝ) : 0 ≤ tensorSmoothingConst μ :=
  (tensorSmoothingConst_pos μ).le

private lemma mul_exp_neg_le_exp_neg_one (z : ℝ) :
    z * Real.exp (-z) ≤ Real.exp (-1) := by
  have h1 : z ≤ Real.exp (z - 1) := by
    have h := Real.add_one_le_exp (z - 1)
    linarith
  have hexp_pos : 0 < Real.exp (-z) := Real.exp_pos _
  have h_mul : z * Real.exp (-z) ≤ Real.exp (z - 1) * Real.exp (-z) :=
    mul_le_mul_of_nonneg_right h1 hexp_pos.le
  rw [← Real.exp_add] at h_mul
  have h_sum : z - 1 + -z = -1 := by ring
  rwa [h_sum] at h_mul

private lemma rpow_mul_exp_neg_le (μ : ℝ) (hμ : 0 ≤ μ) {c y : ℝ}
    (hc : 0 < c) (hy : 0 < y) :
    y ^ μ * Real.exp (-(c * y)) ≤ (μ / c) ^ μ * Real.exp (-μ) := by
  rcases eq_or_lt_of_le hμ with hμ0 | hμ_pos
  · subst hμ0
    rw [Real.rpow_zero, Real.rpow_zero, one_mul, one_mul, neg_zero,
      Real.exp_zero]
    rw [Real.exp_le_one_iff]
    have : 0 ≤ c * y := mul_nonneg hc.le hy.le
    linarith
  · set z : ℝ := c * y / μ with hz_def
    have hz_nn : 0 ≤ z := by
      rw [hz_def]
      exact div_nonneg (mul_nonneg hc.le hy.le) hμ_pos.le
    have hμ_ne : μ ≠ 0 := hμ_pos.ne'
    have hc_ne : c ≠ 0 := hc.ne'
    have hy_eq : y = (μ / c) * z := by
      rw [hz_def]; field_simp
    have hcy_eq : c * y = μ * z := by
      rw [hz_def]; field_simp
    have hzz : z * Real.exp (-z) ≤ Real.exp (-1) :=
      mul_exp_neg_le_exp_neg_one z
    have hzz_nn : 0 ≤ z * Real.exp (-z) :=
      mul_nonneg hz_nn (Real.exp_pos _).le
    have h_pow : (z * Real.exp (-z)) ^ μ ≤ (Real.exp (-1)) ^ μ :=
      Real.rpow_le_rpow hzz_nn hzz hμ
    have hμc_nn : 0 ≤ μ / c := div_nonneg hμ_pos.le hc.le
    have h_exp_mz : Real.exp (-(μ * z)) = Real.exp (-z) ^ μ := by
      rw [← Real.exp_mul]
      congr 1
      ring
    have h_exp_m1 : (Real.exp (-1)) ^ μ = Real.exp (-μ) := by
      rw [← Real.exp_mul]
      congr 1
      ring
    have h_step1 :
        y ^ μ * Real.exp (-(c * y)) =
          ((μ / c) * z) ^ μ * Real.exp (-(μ * z)) := by
      have hy_pow : y ^ μ = ((μ / c) * z) ^ μ := by rw [hy_eq]
      have hy_exp : Real.exp (-(c * y)) = Real.exp (-(μ * z)) := by
        rw [hcy_eq]
      rw [hy_pow, hy_exp]
    calc
      y ^ μ * Real.exp (-(c * y))
          = ((μ / c) * z) ^ μ * Real.exp (-(μ * z)) := h_step1
      _ = (μ / c) ^ μ * z ^ μ * Real.exp (-(μ * z)) := by
            rw [Real.mul_rpow hμc_nn hz_nn]
      _ = (μ / c) ^ μ * (z ^ μ * Real.exp (-z) ^ μ) := by
            rw [h_exp_mz]; ring
      _ = (μ / c) ^ μ * (z * Real.exp (-z)) ^ μ := by
            rw [← Real.mul_rpow hz_nn (Real.exp_pos _).le]
      _ ≤ (μ / c) ^ μ * (Real.exp (-1)) ^ μ :=
            mul_le_mul_of_nonneg_left h_pow (Real.rpow_nonneg hμc_nn μ)
      _ = (μ / c) ^ μ * Real.exp (-μ) := by rw [h_exp_m1]

theorem tensorSmoothingScalarBound {μ : ℝ} (hμ : 0 ≤ μ) {t : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) {lam : ℝ} (hlam : 0 ≤ lam) :
    (1 + lam) ^ μ * Real.exp (-(2 * lam * t)) ≤
      tensorSmoothingConst μ * t ^ (-μ) := by
  have hbase_pos : (0 : ℝ) < 1 + lam := by linarith
  have ht_pow_pos : (0 : ℝ) < t ^ (-μ) := Real.rpow_pos_of_pos ht _
  have ht_pow_ge_one : (1 : ℝ) ≤ t ^ (-μ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht1 (neg_nonpos_of_nonneg hμ)
  rcases le_or_gt μ (2 * t) with hμle | hμgt
  · have h_le_one : (1 + lam) ^ μ * Real.exp (-(2 * lam * t)) ≤ 1 := by
      have h_base_le_exp : 1 + lam ≤ Real.exp lam := by
        have := Real.add_one_le_exp lam
        linarith
      have h_pow_le : (1 + lam) ^ μ ≤ (Real.exp lam) ^ μ :=
        Real.rpow_le_rpow hbase_pos.le h_base_le_exp hμ
      have h_exp_pow : (Real.exp lam) ^ μ = Real.exp (lam * μ) :=
        (Real.exp_mul lam μ).symm
      have h_exp_mono : Real.exp (lam * μ) ≤ Real.exp (lam * (2 * t)) := by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_left hμle hlam
      have h_arg : lam * (2 * t) = 2 * lam * t := by ring
      have h_pow_le' : (1 + lam) ^ μ ≤ Real.exp (2 * lam * t) := by
        rw [h_exp_pow] at h_pow_le
        calc (1 + lam) ^ μ ≤ Real.exp (lam * μ) := h_pow_le
          _ ≤ Real.exp (lam * (2 * t)) := h_exp_mono
          _ = Real.exp (2 * lam * t) := by rw [h_arg]
      have hexp_neg_pos : 0 < Real.exp (-(2 * lam * t)) := Real.exp_pos _
      calc
        (1 + lam) ^ μ * Real.exp (-(2 * lam * t))
            ≤ Real.exp (2 * lam * t) * Real.exp (-(2 * lam * t)) :=
              mul_le_mul_of_nonneg_right h_pow_le' hexp_neg_pos.le
        _ = Real.exp (2 * lam * t + -(2 * lam * t)) := by
              rw [← Real.exp_add]
        _ = 1 := by rw [add_neg_cancel, Real.exp_zero]
    calc
      (1 + lam) ^ μ * Real.exp (-(2 * lam * t)) ≤ 1 := h_le_one
      _ ≤ 1 * t ^ (-μ) := by rw [one_mul]; exact ht_pow_ge_one
      _ ≤ tensorSmoothingConst μ * t ^ (-μ) :=
            mul_le_mul_of_nonneg_right (one_le_tensorSmoothingConst μ)
              ht_pow_pos.le
  · have h2t_pos : (0 : ℝ) < 2 * t := by linarith
    have h_exp_split :
        Real.exp (-(2 * lam * t)) =
          Real.exp (-(2 * t * (1 + lam))) * Real.exp (2 * t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h_core :
        (1 + lam) ^ μ * Real.exp (-(2 * t * (1 + lam))) ≤
          (μ / (2 * t)) ^ μ * Real.exp (-μ) :=
      rpow_mul_exp_neg_le μ hμ h2t_pos hbase_pos
    have h_exp2t : Real.exp (2 * t) ≤ Real.exp 2 := by
      apply Real.exp_le_exp.mpr
      linarith
    have h_rpow_split : (μ / (2 * t)) ^ μ = (μ / 2) ^ μ * t ^ (-μ) := by
      have hμ2t_nn : 0 ≤ μ / (2 * t) := div_nonneg hμ h2t_pos.le
      have hμ2_nn : 0 ≤ μ / 2 := by positivity
      have h_factor : μ / (2 * t) = (μ / 2) * t⁻¹ := by
        field_simp
      rw [h_factor, Real.mul_rpow hμ2_nn (by positivity)]
      congr 1
      rw [Real.inv_rpow ht.le, ← Real.rpow_neg ht.le]
    have hC2_nn : 0 ≤ (μ / 2) ^ μ * Real.exp (-μ) * Real.exp 2 :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) μ)
        (Real.exp_pos _).le) (Real.exp_pos _).le
    have h_le_C2 :
        (1 + lam) ^ μ * Real.exp (-(2 * lam * t)) ≤
          ((μ / 2) ^ μ * Real.exp (-μ) * Real.exp 2) * t ^ (-μ) := by
      calc
        (1 + lam) ^ μ * Real.exp (-(2 * lam * t))
            = (1 + lam) ^ μ * Real.exp (-(2 * t * (1 + lam))) *
                Real.exp (2 * t) := by
              rw [h_exp_split]; ring
        _ ≤ ((μ / (2 * t)) ^ μ * Real.exp (-μ)) * Real.exp 2 := by
              apply mul_le_mul h_core h_exp2t (Real.exp_pos _).le
              exact mul_nonneg (Real.rpow_nonneg
                (div_nonneg hμ h2t_pos.le) μ) (Real.exp_pos _).le
        _ = ((μ / 2) ^ μ * t ^ (-μ)) * Real.exp (-μ) * Real.exp 2 := by
              rw [h_rpow_split]
        _ = ((μ / 2) ^ μ * Real.exp (-μ) * Real.exp 2) * t ^ (-μ) := by
              ring
    refine le_trans h_le_C2 ?_
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) ht_pow_pos.le

theorem tensorSmoothingScalarBound_of_pos {μ : ℝ} (hμ : 0 ≤ μ) {t : ℝ}
    (ht : 0 < t) {lam : ℝ} (hlam : 0 ≤ lam) :
    (1 + lam) ^ μ * Real.exp (-(2 * lam * t)) ≤
      tensorSmoothingConst μ * (min t 1) ^ (-μ) := by
  set t' : ℝ := min t 1 with ht'_def
  have ht'_pos : 0 < t' := lt_min ht one_pos
  have ht'_le_one : t' ≤ 1 := min_le_right _ _
  have ht'_le_t : t' ≤ t := min_le_left _ _
  have h_exp_mono :
      Real.exp (-(2 * lam * t)) ≤ Real.exp (-(2 * lam * t')) := by
    apply Real.exp_le_exp.mpr
    have h : 2 * lam * t' ≤ 2 * lam * t :=
      mul_le_mul_of_nonneg_left ht'_le_t (by positivity)
    linarith
  have hbase_nn : (0 : ℝ) ≤ (1 + lam) ^ μ :=
    Real.rpow_nonneg (by linarith) μ
  calc
    (1 + lam) ^ μ * Real.exp (-(2 * lam * t))
        ≤ (1 + lam) ^ μ * Real.exp (-(2 * lam * t')) :=
          mul_le_mul_of_nonneg_left h_exp_mono hbase_nn
    _ ≤ tensorSmoothingConst μ * t' ^ (-μ) :=
          tensorSmoothingScalarBound hμ ht'_pos ht'_le_one hlam

omit [NeZero (Module.finrank ℝ E)] in
private lemma tensorHeat_weight_term_le {g : SmoothRiemannianMetric I M}
    {r s : ℕ} (i : TensorEigenIdx (I := I) (M := M) g r s)
    (a b : ℝ) {t : ℝ} (ht : 0 < t) (c : ℝ) :
    tensorSobolevWeight (I := I) (M := M) i b *
        (Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * t) * c) ^ 2 ≤
      max 1 (tensorSmoothingConst (b - a) * (min t 1) ^ (-(b - a))) *
        (tensorSobolevWeight (I := I) (M := M) i a * c ^ 2) := by
  set lam := TensorEigenIdx.lambda (I := I) (M := M) i with hlam_def
  have hlam_nn : 0 ≤ lam := tensor_lambda_nonneg (I := I) (M := M) i
  have hbase_pos : (0 : ℝ) < 1 + lam := by linarith
  set K : ℝ :=
    max 1 (tensorSmoothingConst (b - a) * (min t 1) ^ (-(b - a))) with hK_def
  have hK_ge_one : (1 : ℝ) ≤ K := le_max_left _ _
  have h_weight_split :
      tensorSobolevWeight (I := I) (M := M) i b =
        tensorSobolevWeight (I := I) (M := M) i a *
          (1 + lam) ^ (b - a) := by
    unfold tensorSobolevWeight
    rw [hlam_def, ← Real.rpow_add hbase_pos]
    congr 1
    ring
  have h_pe_le :
      (1 + lam) ^ (b - a) *
          Real.exp (-(lam * t) * 2) ≤ K := by
    rcases le_or_gt 0 (b - a) with hba | hba
    · have h_arg : -(lam * t) * 2 = -(2 * lam * t) := by ring
      rw [h_arg]
      have h := tensorSmoothingScalarBound_of_pos hba ht hlam_nn
      exact le_trans h (le_max_right _ _)
    · have h_w_le_one : (1 + lam) ^ (b - a) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith) hba.le
      have h_exp_le_one : Real.exp (-(lam * t) * 2) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : 0 ≤ lam * t := mul_nonneg hlam_nn ht.le
        nlinarith
      calc
        (1 + lam) ^ (b - a) * Real.exp (-(lam * t) * 2)
            ≤ 1 * 1 :=
              mul_le_mul (le_trans h_w_le_one (le_refl 1)) h_exp_le_one
                (Real.exp_pos _).le (by norm_num)
        _ = 1 := by norm_num
        _ ≤ K := hK_ge_one
  have hwa_nn : 0 ≤ tensorSobolevWeight (I := I) (M := M) i a :=
    tensorSobolevWeight_nonneg (I := I) (M := M) i a
  have hexp_sq :
      (Real.exp (-lam * t)) ^ 2 = Real.exp (-(lam * t) * 2) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  calc
    tensorSobolevWeight (I := I) (M := M) i b *
          (Real.exp (-lam * t) * c) ^ 2
        = (tensorSobolevWeight (I := I) (M := M) i a * c ^ 2) *
            ((1 + lam) ^ (b - a) * (Real.exp (-lam * t)) ^ 2) := by
          rw [h_weight_split]; ring
    _ = (tensorSobolevWeight (I := I) (M := M) i a * c ^ 2) *
          ((1 + lam) ^ (b - a) * Real.exp (-(lam * t) * 2)) := by
          rw [hexp_sq]
    _ ≤ (tensorSobolevWeight (I := I) (M := M) i a * c ^ 2) * K := by
          apply mul_le_mul_of_nonneg_left h_pe_le
          have : 0 ≤ c ^ 2 := sq_nonneg c
          positivity
    _ = K * (tensorSobolevWeight (I := I) (M := M) i a * c ^ 2) := by ring

namespace TensorHs

variable {g : SmoothRiemannianMetric I M} {r s : ℕ}

omit [NeZero (Module.finrank ℝ E)] in
lemma heatHs_weighted_summable {a : ℝ} (b : ℝ) {t : ℝ} (ht : 0 < t)
    (T : TensorHs (I := I) (M := M) g r s a) :
    Summable (fun i : TensorEigenIdx (I := I) (M := M) g r s =>
      tensorSobolevWeight (I := I) (M := M) i b *
        (Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * t) *
          T.coeff i) ^ 2) := by
  set K : ℝ :=
    max 1 (tensorSmoothingConst (b - a) * (min t 1) ^ (-(b - a))) with hK_def
  refine Summable.of_nonneg_of_le ?_ ?_ (T.weighted_summable.mul_left K)
  · intro i
    have hw : 0 ≤ tensorSobolevWeight (I := I) (M := M) i b :=
      tensorSobolevWeight_nonneg (I := I) (M := M) i b
    positivity
  · intro i
    exact tensorHeat_weight_term_le (I := I) (M := M) i a b ht (T.coeff i)

def heatHsFun {a : ℝ} (b : ℝ) {t : ℝ} (ht : 0 < t)
    (T : TensorHs (I := I) (M := M) g r s a) :
    TensorHs (I := I) (M := M) g r s b where
  coeff i := Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * t) *
    T.coeff i
  weighted_summable := heatHs_weighted_summable (I := I) (M := M) b ht T

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma heatHsFun_coeff {a : ℝ} (b : ℝ) {t : ℝ} (ht : 0 < t)
    (T : TensorHs (I := I) (M := M) g r s a)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    (heatHsFun (I := I) (M := M) b ht T).coeff i =
      Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * t) *
        T.coeff i := rfl

omit [NeZero (Module.finrank ℝ E)] in
lemma heatHsFun_add {a : ℝ} (b : ℝ) {t : ℝ} (ht : 0 < t)
    (S T : TensorHs (I := I) (M := M) g r s a) :
    heatHsFun (I := I) (M := M) b ht (S + T) =
      heatHsFun (I := I) (M := M) b ht S +
        heatHsFun (I := I) (M := M) b ht T := by
  ext i
  simp only [heatHsFun_coeff, add_coeff]
  ring

omit [NeZero (Module.finrank ℝ E)] in
lemma heatHsFun_smul {a : ℝ} (b : ℝ) {t : ℝ} (ht : 0 < t) (c : ℝ)
    (T : TensorHs (I := I) (M := M) g r s a) :
    heatHsFun (I := I) (M := M) b ht (c • T) =
      c • heatHsFun (I := I) (M := M) b ht T := by
  ext i
  simp only [heatHsFun_coeff, smul_coeff]
  ring

omit [NeZero (Module.finrank ℝ E)] in
lemma norm_heatHsFun_le_smoothing {a b : ℝ} (hab : a ≤ b) {t : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1)
    (T : TensorHs (I := I) (M := M) g r s a) :
    ‖heatHsFun (I := I) (M := M) b ht T‖ ≤
      Real.sqrt (tensorSmoothingConst (b - a)) *
        t ^ (-((b - a) / 2)) * ‖T‖ := by
  have hba_nn : 0 ≤ b - a := by linarith
  have hC_nn : 0 ≤ tensorSmoothingConst (b - a) :=
    tensorSmoothingConst_nonneg (b - a)
  have h_b_sq : ‖heatHsFun (I := I) (M := M) b ht T‖ ^ 2 =
      ∑' i, tensorSobolevWeight (I := I) (M := M) i b *
        (Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * t) *
          T.coeff i) ^ 2 := by
    have h := norm_sq_eq_tsum (I := I) (M := M)
      (heatHsFun (I := I) (M := M) b ht T)
    simpa only [heatHsFun_coeff] using h
  have h_a_sq : ‖T‖ ^ 2 =
      ∑' i, tensorSobolevWeight (I := I) (M := M) i a * (T.coeff i) ^ 2 :=
    norm_sq_eq_tsum (I := I) (M := M) T
  have h_term_le : ∀ i : TensorEigenIdx (I := I) (M := M) g r s,
      tensorSobolevWeight (I := I) (M := M) i b *
          (Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * t) *
            T.coeff i) ^ 2 ≤
        (tensorSmoothingConst (b - a) * t ^ (-(b - a))) *
          (tensorSobolevWeight (I := I) (M := M) i a * (T.coeff i) ^ 2) := by
    intro i
    set lam := TensorEigenIdx.lambda (I := I) (M := M) i with hlam_def
    have hlam_nn : 0 ≤ lam := tensor_lambda_nonneg (I := I) (M := M) i
    have hbase_pos : (0 : ℝ) < 1 + lam := by linarith
    have h_weight_split :
        tensorSobolevWeight (I := I) (M := M) i b =
          tensorSobolevWeight (I := I) (M := M) i a *
            (1 + lam) ^ (b - a) := by
      unfold tensorSobolevWeight
      rw [hlam_def, ← Real.rpow_add hbase_pos]
      congr 1
      ring
    have hexp_sq :
        (Real.exp (-lam * t)) ^ 2 = Real.exp (-(2 * lam * t)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have h_scalar :
        (1 + lam) ^ (b - a) * Real.exp (-(2 * lam * t)) ≤
          tensorSmoothingConst (b - a) * t ^ (-(b - a)) :=
      tensorSmoothingScalarBound hba_nn ht ht1 hlam_nn
    have hwa_nn : 0 ≤ tensorSobolevWeight (I := I) (M := M) i a :=
      tensorSobolevWeight_nonneg (I := I) (M := M) i a
    have hc2_nn : 0 ≤ (T.coeff i) ^ 2 := sq_nonneg _
    calc
      tensorSobolevWeight (I := I) (M := M) i b *
            (Real.exp (-lam * t) * T.coeff i) ^ 2
          = (tensorSobolevWeight (I := I) (M := M) i a * (T.coeff i) ^ 2) *
              ((1 + lam) ^ (b - a) * (Real.exp (-lam * t)) ^ 2) := by
            rw [h_weight_split]; ring
      _ = (tensorSobolevWeight (I := I) (M := M) i a * (T.coeff i) ^ 2) *
            ((1 + lam) ^ (b - a) * Real.exp (-(2 * lam * t))) := by
            rw [hexp_sq]
      _ ≤ (tensorSobolevWeight (I := I) (M := M) i a * (T.coeff i) ^ 2) *
            (tensorSmoothingConst (b - a) * t ^ (-(b - a))) := by
            apply mul_le_mul_of_nonneg_left h_scalar
            positivity
      _ = (tensorSmoothingConst (b - a) * t ^ (-(b - a))) *
            (tensorSobolevWeight (I := I) (M := M) i a *
              (T.coeff i) ^ 2) := by ring
  have h_summ_b :
      Summable (fun i : TensorEigenIdx (I := I) (M := M) g r s =>
        tensorSobolevWeight (I := I) (M := M) i b *
          (Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * t) *
            T.coeff i) ^ 2) :=
    heatHs_weighted_summable (I := I) (M := M) b ht T
  have h_summ_dom :
      Summable (fun i : TensorEigenIdx (I := I) (M := M) g r s =>
        (tensorSmoothingConst (b - a) * t ^ (-(b - a))) *
          (tensorSobolevWeight (I := I) (M := M) i a *
            (T.coeff i) ^ 2)) :=
    T.weighted_summable.mul_left _
  have h_tsum_le :
      ∑' i, tensorSobolevWeight (I := I) (M := M) i b *
          (Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * t) *
            T.coeff i) ^ 2 ≤
        ∑' i, (tensorSmoothingConst (b - a) * t ^ (-(b - a))) *
          (tensorSobolevWeight (I := I) (M := M) i a *
            (T.coeff i) ^ 2) :=
    Summable.tsum_le_tsum h_term_le h_summ_b h_summ_dom
  have h_tsum_factor :
      ∑' i, (tensorSmoothingConst (b - a) * t ^ (-(b - a))) *
          (tensorSobolevWeight (I := I) (M := M) i a *
            (T.coeff i) ^ 2) =
        (tensorSmoothingConst (b - a) * t ^ (-(b - a))) *
          ∑' i, (tensorSobolevWeight (I := I) (M := M) i a *
            (T.coeff i) ^ 2) :=
    tsum_mul_left
  have h_sq_le : ‖heatHsFun (I := I) (M := M) b ht T‖ ^ 2 ≤
      (tensorSmoothingConst (b - a) * t ^ (-(b - a))) * ‖T‖ ^ 2 := by
    rw [h_b_sq, h_a_sq]
    calc
      ∑' i, tensorSobolevWeight (I := I) (M := M) i b *
            (Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * t) *
              T.coeff i) ^ 2
          ≤ ∑' i, (tensorSmoothingConst (b - a) * t ^ (-(b - a))) *
              (tensorSobolevWeight (I := I) (M := M) i a *
                (T.coeff i) ^ 2) := h_tsum_le
      _ = (tensorSmoothingConst (b - a) * t ^ (-(b - a))) *
            ∑' i, (tensorSobolevWeight (I := I) (M := M) i a *
              (T.coeff i) ^ 2) := h_tsum_factor
  have h_rhs_sq :
      (Real.sqrt (tensorSmoothingConst (b - a)) * t ^ (-((b - a) / 2))) ^ 2 =
        tensorSmoothingConst (b - a) * t ^ (-(b - a)) := by
    have h_sqrt_sq :
        Real.sqrt (tensorSmoothingConst (b - a)) ^ 2 =
          tensorSmoothingConst (b - a) :=
      Real.sq_sqrt hC_nn
    have h_t_sq : (t ^ (-((b - a) / 2))) ^ 2 = t ^ (-(b - a)) := by
      rw [← Real.rpow_natCast (t ^ (-((b - a) / 2))) 2,
        ← Real.rpow_mul ht.le]
      congr 1
      push_cast
      ring
    calc
      (Real.sqrt (tensorSmoothingConst (b - a)) * t ^ (-((b - a) / 2))) ^ 2
          = Real.sqrt (tensorSmoothingConst (b - a)) ^ 2 *
              (t ^ (-((b - a) / 2))) ^ 2 := by ring
      _ = tensorSmoothingConst (b - a) * t ^ (-(b - a)) := by
            rw [h_sqrt_sq, h_t_sq]
  have h_final_sq : ‖heatHsFun (I := I) (M := M) b ht T‖ ^ 2 ≤
      (Real.sqrt (tensorSmoothingConst (b - a)) * t ^ (-((b - a) / 2)) *
        ‖T‖) ^ 2 := by
    have h_expand :
        (Real.sqrt (tensorSmoothingConst (b - a)) * t ^ (-((b - a) / 2)) *
            ‖T‖) ^ 2 =
          (Real.sqrt (tensorSmoothingConst (b - a)) *
              t ^ (-((b - a) / 2))) ^ 2 * ‖T‖ ^ 2 := by
      ring
    rw [h_expand, h_rhs_sq]
    exact h_sq_le
  have h_lhs_nn : 0 ≤ ‖heatHsFun (I := I) (M := M) b ht T‖ := norm_nonneg _
  have h_rhs_nn :
      0 ≤ Real.sqrt (tensorSmoothingConst (b - a)) * t ^ (-((b - a) / 2)) *
        ‖T‖ := by
    have h1 : 0 ≤ Real.sqrt (tensorSmoothingConst (b - a)) :=
      Real.sqrt_nonneg _
    have h2 : 0 ≤ ‖T‖ := norm_nonneg T
    have h3 : 0 ≤ t ^ (-((b - a) / 2)) := (Real.rpow_pos_of_pos ht _).le
    positivity
  nlinarith [h_final_sq, h_lhs_nn, h_rhs_nn]

omit [NeZero (Module.finrank ℝ E)] in
lemma norm_heatHsFun_le_self {a : ℝ} {t : ℝ} (ht : 0 < t)
    (T : TensorHs (I := I) (M := M) g r s a) :
    ‖heatHsFun (I := I) (M := M) a ht T‖ ≤ ‖T‖ := by
  have h_a_sq_heat : ‖heatHsFun (I := I) (M := M) a ht T‖ ^ 2 =
      ∑' i, tensorSobolevWeight (I := I) (M := M) i a *
        (Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * t) *
          T.coeff i) ^ 2 := by
    have h := norm_sq_eq_tsum (I := I) (M := M)
      (heatHsFun (I := I) (M := M) a ht T)
    simpa only [heatHsFun_coeff] using h
  have h_a_sq : ‖T‖ ^ 2 =
      ∑' i, tensorSobolevWeight (I := I) (M := M) i a * (T.coeff i) ^ 2 :=
    norm_sq_eq_tsum (I := I) (M := M) T
  have h_term_le : ∀ i : TensorEigenIdx (I := I) (M := M) g r s,
      tensorSobolevWeight (I := I) (M := M) i a *
          (Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * t) *
            T.coeff i) ^ 2 ≤
        tensorSobolevWeight (I := I) (M := M) i a * (T.coeff i) ^ 2 := by
    intro i
    set lam := TensorEigenIdx.lambda (I := I) (M := M) i with hlam_def
    have hlam_nn : 0 ≤ lam := tensor_lambda_nonneg (I := I) (M := M) i
    have hwa_nn : 0 ≤ tensorSobolevWeight (I := I) (M := M) i a :=
      tensorSobolevWeight_nonneg (I := I) (M := M) i a
    have h_exp_le_one :
        Real.exp (-lam * t) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ lam * t := mul_nonneg hlam_nn ht.le
      nlinarith
    have h_exp_nn : 0 ≤ Real.exp (-lam * t) := (Real.exp_pos _).le
    have h_sq_le : (Real.exp (-lam * t) * T.coeff i) ^ 2 ≤ (T.coeff i) ^ 2 := by
      have h_exp_sq_le : (Real.exp (-lam * t)) ^ 2 ≤ 1 := by
        nlinarith [h_exp_le_one, h_exp_nn]
      have hc2 : 0 ≤ (T.coeff i) ^ 2 := sq_nonneg _
      calc
        (Real.exp (-lam * t) * T.coeff i) ^ 2
            = (Real.exp (-lam * t)) ^ 2 * (T.coeff i) ^ 2 := by ring
        _ ≤ 1 * (T.coeff i) ^ 2 :=
              mul_le_mul_of_nonneg_right h_exp_sq_le hc2
        _ = (T.coeff i) ^ 2 := one_mul _
    exact mul_le_mul_of_nonneg_left h_sq_le hwa_nn
  have h_summ_heat :
      Summable (fun i : TensorEigenIdx (I := I) (M := M) g r s =>
        tensorSobolevWeight (I := I) (M := M) i a *
          (Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * t) *
            T.coeff i) ^ 2) :=
    heatHs_weighted_summable (I := I) (M := M) a ht T
  have h_tsum_le :
      ∑' i, tensorSobolevWeight (I := I) (M := M) i a *
          (Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * t) *
            T.coeff i) ^ 2 ≤
        ∑' i, tensorSobolevWeight (I := I) (M := M) i a * (T.coeff i) ^ 2 :=
    Summable.tsum_le_tsum h_term_le h_summ_heat T.weighted_summable
  have h_sq_le : ‖heatHsFun (I := I) (M := M) a ht T‖ ^ 2 ≤ ‖T‖ ^ 2 := by
    rw [h_a_sq_heat, h_a_sq]
    exact h_tsum_le
  have h1 : 0 ≤ ‖heatHsFun (I := I) (M := M) a ht T‖ := norm_nonneg _
  have h2 : 0 ≤ ‖T‖ := norm_nonneg T
  nlinarith [h_sq_le, h1, h2]

end TensorHs

def tensorHeatSemigroupHs {g : SmoothRiemannianMetric I M} {r s : ℕ}
    {t : ℝ} (ht : 0 < t)
    {a b : ℝ} :
    TensorHs (I := I) (M := M) g r s a →L[ℝ]
      TensorHs (I := I) (M := M) g r s b :=
  LinearMap.mkContinuous
    { toFun := TensorHs.heatHsFun (I := I) (M := M) b ht
      map_add' := TensorHs.heatHsFun_add (I := I) (M := M) b ht
      map_smul' := fun c T =>
        TensorHs.heatHsFun_smul (I := I) (M := M) b ht c T }
    (max 1 (tensorSmoothingConst (b - a) * (min t 1) ^ (-(b - a))))
    (fun T => by
      change ‖TensorHs.heatHsFun (I := I) (M := M) b ht T‖ ≤ _
      set K : ℝ :=
        max 1 (tensorSmoothingConst (b - a) * (min t 1) ^ (-(b - a)))
        with hK_def
      have hK_ge_one : (1 : ℝ) ≤ K := le_max_left _ _
      have hK_nn : 0 ≤ K := le_trans zero_le_one hK_ge_one
      have h_b_sq : ‖TensorHs.heatHsFun (I := I) (M := M) b ht T‖ ^ 2 =
          ∑' i, tensorSobolevWeight (I := I) (M := M) i b *
            (Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * t) *
              T.coeff i) ^ 2 := by
        have h := TensorHs.norm_sq_eq_tsum (I := I) (M := M)
          (TensorHs.heatHsFun (I := I) (M := M) b ht T)
        simpa only [TensorHs.heatHsFun_coeff] using h
      have h_a_sq : ‖T‖ ^ 2 =
          ∑' i, tensorSobolevWeight (I := I) (M := M) i a *
            (T.coeff i) ^ 2 :=
        TensorHs.norm_sq_eq_tsum (I := I) (M := M) T
      have h_term_le : ∀ i : TensorEigenIdx (I := I) (M := M) g r s,
          tensorSobolevWeight (I := I) (M := M) i b *
              (Real.exp
                  (-(TensorEigenIdx.lambda (I := I) (M := M) i) * t) *
                T.coeff i) ^ 2 ≤
            K * (tensorSobolevWeight (I := I) (M := M) i a *
              (T.coeff i) ^ 2) := by
        intro i
        exact tensorHeat_weight_term_le (I := I) (M := M) i a b ht
          (T.coeff i)
      have h_summ_b :
          Summable (fun i : TensorEigenIdx (I := I) (M := M) g r s =>
            tensorSobolevWeight (I := I) (M := M) i b *
              (Real.exp
                  (-(TensorEigenIdx.lambda (I := I) (M := M) i) * t) *
                T.coeff i) ^ 2) :=
        TensorHs.heatHs_weighted_summable (I := I) (M := M) b ht T
      have h_summ_dom :
          Summable (fun i : TensorEigenIdx (I := I) (M := M) g r s =>
            K * (tensorSobolevWeight (I := I) (M := M) i a *
              (T.coeff i) ^ 2)) :=
        T.weighted_summable.mul_left K
      have h_tsum_le :
          ∑' i, tensorSobolevWeight (I := I) (M := M) i b *
              (Real.exp
                  (-(TensorEigenIdx.lambda (I := I) (M := M) i) * t) *
                T.coeff i) ^ 2 ≤
            ∑' i, K * (tensorSobolevWeight (I := I) (M := M) i a *
              (T.coeff i) ^ 2) :=
        Summable.tsum_le_tsum h_term_le h_summ_b h_summ_dom
      have h_tsum_factor :
          ∑' i, K * (tensorSobolevWeight (I := I) (M := M) i a *
              (T.coeff i) ^ 2) =
            K * ∑' i, (tensorSobolevWeight (I := I) (M := M) i a *
              (T.coeff i) ^ 2) :=
        tsum_mul_left
      have h_sq_le :
          ‖TensorHs.heatHsFun (I := I) (M := M) b ht T‖ ^ 2 ≤
            K * ‖T‖ ^ 2 := by
        rw [h_b_sq, h_a_sq]
        rw [← h_tsum_factor]
        exact h_tsum_le
      have h_sqrtK_sq : Real.sqrt K ^ 2 = K := Real.sq_sqrt hK_nn
      have h_final_sq :
          ‖TensorHs.heatHsFun (I := I) (M := M) b ht T‖ ^ 2 ≤
            (Real.sqrt K * ‖T‖) ^ 2 := by
        have h_expand : (Real.sqrt K * ‖T‖) ^ 2 = K * ‖T‖ ^ 2 := by
          rw [mul_pow, h_sqrtK_sq]
        rw [h_expand]
        exact h_sq_le
      have h1 : 0 ≤ ‖TensorHs.heatHsFun (I := I) (M := M) b ht T‖ :=
        norm_nonneg _
      have h2 : 0 ≤ ‖T‖ := norm_nonneg T
      have h_sqrtK_nn : 0 ≤ Real.sqrt K := Real.sqrt_nonneg _
      have h_norm_le_sqrt :
          ‖TensorHs.heatHsFun (I := I) (M := M) b ht T‖ ≤
            Real.sqrt K * ‖T‖ := by
        nlinarith [h_final_sq, h1, mul_nonneg h_sqrtK_nn h2]
      have h_sqrtK_le_K : Real.sqrt K ≤ K := by
        have h_K_le_sq : K ≤ K ^ 2 := by nlinarith [hK_ge_one]
        calc Real.sqrt K ≤ Real.sqrt (K ^ 2) :=
              Real.sqrt_le_sqrt h_K_le_sq
          _ = K := Real.sqrt_sq hK_nn
      calc
        ‖TensorHs.heatHsFun (I := I) (M := M) b ht T‖ ≤ Real.sqrt K * ‖T‖ :=
          h_norm_le_sqrt
        _ ≤ K * ‖T‖ := mul_le_mul_of_nonneg_right h_sqrtK_le_K h2)

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma tensorHeatSemigroupHs_apply {g : SmoothRiemannianMetric I M}
    {r s : ℕ} {t : ℝ}
    (ht : 0 < t) {a b : ℝ}
    (T : TensorHs (I := I) (M := M) g r s a) :
    tensorHeatSemigroupHs (I := I) (M := M) (g := g) (r := r) (s := s) ht (a := a) (b := b) T =
      TensorHs.heatHsFun (I := I) (M := M) b ht T := rfl

omit [NeZero (Module.finrank ℝ E)] in
@[simp] theorem tensorHeatSemigroupHs_coeff {g : SmoothRiemannianMetric I M}
    {r s : ℕ} {t : ℝ}
    (ht : 0 < t) {a b : ℝ}
    (T : TensorHs (I := I) (M := M) g r s a)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    (tensorHeatSemigroupHs (I := I) (M := M) (g := g) (r := r) (s := s) ht (a := a) (b := b)
        T).coeff i =
      Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * t) *
        T.coeff i := rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHeatSemigroupHs_opNorm_le {g : SmoothRiemannianMetric I M}
    {r s : ℕ}
    {a b : ℝ} (hab : a ≤ b) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ‖tensorHeatSemigroupHs (I := I) (M := M) (g := g) (r := r) (s := s) ht (a := a) (b := b)‖ ≤
      Real.sqrt (tensorSmoothingConst (b - a)) * t ^ (-((b - a) / 2)) := by
  have h_bound_nn :
      0 ≤ Real.sqrt (tensorSmoothingConst (b - a)) *
        t ^ (-((b - a) / 2)) := by
    have h1 : 0 ≤ Real.sqrt (tensorSmoothingConst (b - a)) :=
      Real.sqrt_nonneg _
    have h2 : 0 ≤ t ^ (-((b - a) / 2)) :=
      (Real.rpow_pos_of_pos ht _).le
    positivity
  refine ContinuousLinearMap.opNorm_le_bound _ h_bound_nn (fun T => ?_)
  rw [tensorHeatSemigroupHs_apply]
  exact TensorHs.norm_heatHsFun_le_smoothing (I := I) (M := M) hab ht ht1 T

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHeatSemigroupHs_opNorm_le_one {g : SmoothRiemannianMetric I M}
    {r s : ℕ} {a : ℝ}
    {t : ℝ} (ht : 0 < t) :
    ‖tensorHeatSemigroupHs (I := I) (M := M) (g := g) (r := r) (s := s) ht (a := a) (b := a)‖ ≤
      1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun T => ?_)
  rw [tensorHeatSemigroupHs_apply, one_mul]
  exact TensorHs.norm_heatHsFun_le_self (I := I) (M := M) ht T

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHeatSemigroupHs_add {g : SmoothRiemannianMetric I M}
    {r s : ℕ}
    {t u : ℝ} (ht : 0 < t) (hu : 0 < u) {a b c : ℝ}
    (T : TensorHs (I := I) (M := M) g r s a) :
    tensorHeatSemigroupHs (I := I) (M := M) (g := g) (r := r) (s := s) (show (0:ℝ) < t + u by
        linarith) (a := a) (b := b) T =
      tensorHeatSemigroupHs (I := I) (M := M) (g := g) (r := r) (s := s) ht (a := c) (b := b)
        (tensorHeatSemigroupHs (I := I) (M := M) (g := g) (r := r) (s := s) hu (a := a) (b := c)
          T) := by
  refine TensorHs.ext ?_
  funext i
  rw [tensorHeatSemigroupHs_coeff, tensorHeatSemigroupHs_coeff,
    tensorHeatSemigroupHs_coeff]
  set lam := TensorEigenIdx.lambda (I := I) (M := M) i with hlam_def
  have h_exp_add :
      Real.exp (-lam * (t + u)) =
        Real.exp (-lam * t) * Real.exp (-lam * u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h_exp_add]
  ring

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHeatSemigroupHs_add_comp {g : SmoothRiemannianMetric I M}
    {r s : ℕ}
    {t u : ℝ} (ht : 0 < t) (hu : 0 < u) {a : ℝ} :
    tensorHeatSemigroupHs (I := I) (M := M) (g := g) (r := r) (s := s)
        (show (0:ℝ) < t + u by linarith) (a := a) (b := a) =
      (tensorHeatSemigroupHs (I := I) (M := M) (g := g) (r := r) (s := s) ht
          (a := a) (b := a)).comp
        (tensorHeatSemigroupHs (I := I) (M := M) (g := g) (r := r) (s := s) hu
          (a := a) (b := a)) := by
  refine ContinuousLinearMap.ext (fun T => ?_)
  rw [ContinuousLinearMap.comp_apply]
  exact tensorHeatSemigroupHs_add (I := I) (M := M) ht hu
    (a := a) (b := a) (c := a) T

end TensorHeatEquation
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/TensorHeatEquation/Smoothing/Sobolev.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/AbstractSemigroup/Spectral/SemigroupContinuity.lean ======
section


noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace InnerProductSpace BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic

variable {ι : Type*} {X : Type*} [NormedAddCommGroup X]
  [InnerProductSpace ℝ X] [CompleteSpace X]

theorem abstractSpectralSemigroup_continuous_at_zero (b : HilbertBasis ι ℝ X)
    {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) (v : X) :
    Filter.Tendsto
      (fun t : ℝ => abstractSpectralSemigroup b hlam t v)
      (𝓝[Set.Ici (0 : ℝ)] 0) (𝓝 v) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h_summable_sq := summable_basis_real_inner_sq b v
  have hε16_pos : (0 : ℝ) < ε ^ 2 / 16 := by positivity
  obtain ⟨T_fin, hT_fin⟩ : ∃ T_fin : Finset ι,
      ∑' i : { i : ι // i ∉ T_fin },
        (⟪b (i : ι), v⟫_ℝ) ^ 2 < ε ^ 2 / 16 := by
    have h_hsum := h_summable_sq.hasSum
    rw [HasSum, Metric.tendsto_nhds] at h_hsum
    have h_evt := h_hsum (ε ^ 2 / 16) hε16_pos
    obtain ⟨T_fin, hT_T⟩ := h_evt.exists
    refine ⟨T_fin, ?_⟩
    have h_split : ∑' i : ι, (⟪b i, v⟫_ℝ) ^ 2 =
        (∑ i ∈ T_fin, (⟪b i, v⟫_ℝ) ^ 2) +
        ∑' i : { i : ι // i ∉ T_fin }, (⟪b (i : ι), v⟫_ℝ) ^ 2 :=
      (h_summable_sq.sum_add_tsum_subtype_compl T_fin).symm
    rw [dist_eq_norm, h_split] at hT_T
    have h_simp : ∑ i ∈ T_fin, (⟪b i, v⟫_ℝ) ^ 2 -
        ((∑ i ∈ T_fin, (⟪b i, v⟫_ℝ) ^ 2) +
          ∑' i : { i : ι // i ∉ T_fin }, (⟪b (i : ι), v⟫_ℝ) ^ 2) =
        -(∑' i : { i : ι // i ∉ T_fin }, (⟪b (i : ι), v⟫_ℝ) ^ 2) := by ring
    rw [h_simp, norm_neg, Real.norm_eq_abs] at hT_T
    have h_tail_nn : 0 ≤
        ∑' i : { i : ι // i ∉ T_fin }, (⟪b (i : ι), v⟫_ℝ) ^ 2 := by
      apply tsum_nonneg; intro i; exact sq_nonneg _
    rwa [abs_of_nonneg h_tail_nn] at hT_T
  have h_head_tendsto : Tendsto (fun t : ℝ =>
      ∑ i ∈ T_fin,
        (heatCoeff lam t i - 1) ^ 2 * (⟪b i, v⟫_ℝ) ^ 2) (𝓝 (0 : ℝ)) (𝓝 0) := by
    have h_each : ∀ i ∈ T_fin, Tendsto (fun t : ℝ =>
        (heatCoeff lam t i - 1) ^ 2 * (⟪b i, v⟫_ℝ) ^ 2) (𝓝 0) (𝓝 0) := by
      intro i _
      have h_arg : Tendsto (fun t : ℝ => -(lam i) * t) (𝓝 (0 : ℝ)) (𝓝 0) := by
        have h_id : Tendsto (fun t : ℝ => t) (𝓝 (0 : ℝ)) (𝓝 0) := tendsto_id
        have := h_id.const_mul (-(lam i))
        simpa using this
      have h_exp_to_one : Tendsto (fun t : ℝ => heatCoeff lam t i)
          (𝓝 (0 : ℝ)) (𝓝 1) := by
        have := h_arg.rexp
        simp only [heatCoeff_def]
        simpa [Real.exp_zero] using this
      have h_diff_to_zero : Tendsto (fun t : ℝ => heatCoeff lam t i - 1)
          (𝓝 (0 : ℝ)) (𝓝 0) := by
        have := h_exp_to_one.sub_const 1
        simpa using this
      have h_sq_to_zero : Tendsto (fun t : ℝ => (heatCoeff lam t i - 1) ^ 2)
          (𝓝 (0 : ℝ)) (𝓝 0) := by
        have := h_diff_to_zero.pow 2
        simpa using this
      have := h_sq_to_zero.mul_const ((⟪b i, v⟫_ℝ) ^ 2)
      simpa using this
    have h_total := tendsto_finsetSum T_fin h_each
    simpa using h_total
  rw [Metric.tendsto_nhds] at h_head_tendsto
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff_ball.mp
    (h_head_tendsto (ε ^ 2 / 4) (by positivity))
  rw [Filter.eventually_iff_exists_mem]
  refine ⟨{t : ℝ | 0 ≤ t ∧ t < δ}, ?_, ?_⟩
  · rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    refine ⟨Set.Iio δ, Iio_mem_nhds hδ_pos, ?_⟩
    intro x hx
    exact ⟨hx.2, hx.1⟩
  intro t ht_in
  obtain ⟨ht_nn, ht_lt⟩ := ht_in
  rw [dist_eq_norm]
  suffices h_sq : ‖abstractSpectralSemigroup b hlam t v - v‖ ^ 2 < ε ^ 2 by
    exact (abs_lt_of_sq_lt_sq' h_sq hε.le).2
  rw [abstractSpectralSemigroup_apply_of_nonneg b hlam ht_nn v]
  have h_summable_heat := summable_heatTerm b hlam ht_nn v
  have h_hsum_heat : HasSum (fun i : ι => heatCoeff lam t i • ⟪b i, v⟫_ℝ • b i)
      (∑' i, heatCoeff lam t i • ⟪b i, v⟫_ℝ • b i) := h_summable_heat.hasSum
  have h_hsum_basis : HasSum (fun i : ι => ⟪b i, v⟫_ℝ • b i) v := by
    have h_repr : HasSum (fun i => b.repr v i • b i) v := b.hasSum_repr v
    have h_eq : (fun i => b.repr v i • b i) = (fun i => ⟪b i, v⟫_ℝ • b i) := by
      funext i; rw [b.repr_apply_apply]
    rwa [h_eq] at h_repr
  have h_hsum_diff : HasSum (fun i : ι =>
      heatCoeff lam t i • ⟪b i, v⟫_ℝ • b i - ⟪b i, v⟫_ℝ • b i)
      ((∑' i, heatCoeff lam t i • ⟪b i, v⟫_ℝ • b i) - v) :=
    h_hsum_heat.sub h_hsum_basis
  have h_sum_diff :
      (∑' i : ι, heatCoeff lam t i • ⟪b i, v⟫_ℝ • b i) - v =
      ∑' i : ι, (heatCoeff lam t i - 1) • ⟪b i, v⟫_ℝ • b i := by
    have h_summand_eq : (fun i : ι =>
        heatCoeff lam t i • ⟪b i, v⟫_ℝ • b i - ⟪b i, v⟫_ℝ • b i) =
        (fun i => (heatCoeff lam t i - 1) • ⟪b i, v⟫_ℝ • b i) := by
      funext i; rw [sub_smul, one_smul]
    rw [h_summand_eq] at h_hsum_diff
    exact h_hsum_diff.tsum_eq.symm
  rw [h_sum_diff]
  have h_sum_eq : (fun i : ι => (heatCoeff lam t i - 1) • ⟪b i, v⟫_ℝ • b i) =
      (fun i => ((heatCoeff lam t i - 1) * ⟪b i, v⟫_ℝ) • b i) := by
    funext i; rw [mul_smul]
  rw [h_sum_eq]
  set f : ι → ℝ := fun i => (heatCoeff lam t i - 1) * ⟪b i, v⟫_ℝ
  have h_f_sq_le : ∀ i, (f i) ^ 2 ≤ 4 * (⟪b i, v⟫_ℝ) ^ 2 := by
    intro i
    have h_pos : 0 < heatCoeff lam t i := Real.exp_pos _
    have h_le : heatCoeff lam t i ≤ 1 := (heatCoeff_mem_unit_interval hlam ht_nn i).2
    have h_diff_sq : (heatCoeff lam t i - 1) ^ 2 ≤ 4 := by
      nlinarith [h_pos, h_le, sq_nonneg (heatCoeff lam t i - 1)]
    have h_inner_sq_nn : 0 ≤ (⟪b i, v⟫_ℝ) ^ 2 := sq_nonneg _
    change ((heatCoeff lam t i - 1) * ⟪b i, v⟫_ℝ) ^ 2 ≤ 4 * (⟪b i, v⟫_ℝ) ^ 2
    have h_factor : ((heatCoeff lam t i - 1) * ⟪b i, v⟫_ℝ) ^ 2 =
        (heatCoeff lam t i - 1) ^ 2 * (⟪b i, v⟫_ℝ) ^ 2 := by ring
    rw [h_factor]
    nlinarith [h_diff_sq, h_inner_sq_nn]
  have h_summable_f_sq : Summable (fun i : ι => (f i) ^ 2) := by
    refine Summable.of_nonneg_of_le ?_ ?_ (h_summable_sq.mul_left 4)
    · intro i; positivity
    · intro i; exact h_f_sq_le i
  have h_norm_sq_eq := orthonormal_norm_sq_eq_tsum_sq b f h_summable_f_sq
  change ‖∑' i, f i • b i‖ ^ 2 < ε ^ 2
  rw [h_norm_sq_eq]
  have h_split : ∑' i : ι, (f i) ^ 2 =
      (∑ i ∈ T_fin, (f i) ^ 2) +
      ∑' i : { i : ι // i ∉ T_fin }, (f (i : ι)) ^ 2 :=
    (h_summable_f_sq.sum_add_tsum_subtype_compl T_fin).symm
  rw [h_split]
  have h_head_bound : ∑ i ∈ T_fin, (f i) ^ 2 < ε ^ 2 / 4 := by
    have h_in_ball : t ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg ht_nn]
      exact ht_lt
    have h_dist := hδ t h_in_ball
    rw [dist_zero_right, Real.norm_eq_abs] at h_dist
    have h_head_eq_f : ∀ i,
        (heatCoeff lam t i - 1) ^ 2 * (⟪b i, v⟫_ℝ) ^ 2 = (f i) ^ 2 := by
      intro i
      change _ = ((heatCoeff lam t i - 1) * ⟪b i, v⟫_ℝ) ^ 2
      ring
    have h_sum_eq' : ∑ i ∈ T_fin,
        (heatCoeff lam t i - 1) ^ 2 * (⟪b i, v⟫_ℝ) ^ 2 =
        ∑ i ∈ T_fin, (f i) ^ 2 := by
      apply Finset.sum_congr rfl; intros i _; exact h_head_eq_f i
    rw [h_sum_eq'] at h_dist
    have h_nn : 0 ≤ ∑ i ∈ T_fin, (f i) ^ 2 := by
      apply Finset.sum_nonneg; intros; exact sq_nonneg _
    rwa [abs_of_nonneg h_nn] at h_dist
  have h_tail_bound :
      ∑' i : { i : ι // i ∉ T_fin }, (f (i : ι)) ^ 2 < ε ^ 2 / 4 := by
    have h_tail_le :
        ∑' i : { i : ι // i ∉ T_fin }, (f (i : ι)) ^ 2 ≤
        4 * ∑' i : { i : ι // i ∉ T_fin }, (⟪b (i : ι), v⟫_ℝ) ^ 2 := by
      rw [← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun i => h_f_sq_le i) ?_ ?_
      · exact h_summable_f_sq.subtype _
      · exact (h_summable_sq.subtype _).mul_left 4
    have h_lt : 4 *
        ∑' i : { i : ι // i ∉ T_fin }, (⟪b (i : ι), v⟫_ℝ) ^ 2 <
        4 * (ε ^ 2 / 16) :=
      mul_lt_mul_of_pos_left hT_fin (by norm_num : (0 : ℝ) < 4)
    have h_eq : 4 * (ε ^ 2 / 16) = ε ^ 2 / 4 := by ring
    linarith [h_tail_le, h_lt, h_eq]
  linarith [h_head_bound, h_tail_bound]

private lemma norm_abstractSpectralSemigroup_sub_le_diff (b : HilbertBasis ι ℝ X)
    {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) {t t₀ : ℝ} (ht : 0 ≤ t) (ht₀ : 0 ≤ t₀)
    (v : X) :
    ‖abstractSpectralSemigroup b hlam t v -
        abstractSpectralSemigroup b hlam t₀ v‖ ≤
      ‖abstractSpectralSemigroup b hlam |t - t₀| v - v‖ := by
  rcases le_or_gt t₀ t with h | h
  · have h_diff_nn : 0 ≤ t - t₀ := sub_nonneg.mpr h
    have h_abs : |t - t₀| = t - t₀ := abs_of_nonneg h_diff_nn
    have h_law : abstractSpectralSemigroup b hlam t =
        (abstractSpectralSemigroup b hlam t₀).comp
          (abstractSpectralSemigroup b hlam (t - t₀)) := by
      have h_add := abstractSpectralSemigroup_apply_add b hlam ht₀ h_diff_nn
      rwa [show t₀ + (t - t₀) = t from by ring] at h_add
    have h_apply : abstractSpectralSemigroup b hlam t v =
        abstractSpectralSemigroup b hlam t₀
          (abstractSpectralSemigroup b hlam (t - t₀) v) := by rw [h_law]; rfl
    rw [h_apply]
    have h_sub_eq :
        abstractSpectralSemigroup b hlam t₀
            (abstractSpectralSemigroup b hlam (t - t₀) v) -
          abstractSpectralSemigroup b hlam t₀ v =
        abstractSpectralSemigroup b hlam t₀
          (abstractSpectralSemigroup b hlam (t - t₀) v - v) := by
      rw [← (abstractSpectralSemigroup b hlam t₀).map_sub]
    rw [h_sub_eq]
    have h_op_le_one := abstractSpectralSemigroup_opNorm_le_one b hlam t₀
    have h_norm_nn :
        0 ≤ ‖abstractSpectralSemigroup b hlam (t - t₀) v - v‖ := norm_nonneg _
    calc ‖abstractSpectralSemigroup b hlam t₀
              (abstractSpectralSemigroup b hlam (t - t₀) v - v)‖
        ≤ ‖abstractSpectralSemigroup b hlam t₀‖ *
            ‖abstractSpectralSemigroup b hlam (t - t₀) v - v‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖abstractSpectralSemigroup b hlam (t - t₀) v - v‖ :=
          mul_le_mul_of_nonneg_right h_op_le_one h_norm_nn
      _ = ‖abstractSpectralSemigroup b hlam (t - t₀) v - v‖ := one_mul _
      _ = ‖abstractSpectralSemigroup b hlam |t - t₀| v - v‖ := by rw [h_abs]
  · have h_diff_nn : 0 ≤ t₀ - t := sub_nonneg.mpr h.le
    have h_abs : |t - t₀| = t₀ - t := by rw [abs_sub_comm, abs_of_nonneg h_diff_nn]
    have h_law : abstractSpectralSemigroup b hlam t₀ =
        (abstractSpectralSemigroup b hlam t).comp
          (abstractSpectralSemigroup b hlam (t₀ - t)) := by
      have h_add := abstractSpectralSemigroup_apply_add b hlam ht h_diff_nn
      rwa [show t + (t₀ - t) = t₀ from by ring] at h_add
    have h_apply : abstractSpectralSemigroup b hlam t₀ v =
        abstractSpectralSemigroup b hlam t
          (abstractSpectralSemigroup b hlam (t₀ - t) v) := by rw [h_law]; rfl
    rw [h_apply]
    have h_sub_eq :
        abstractSpectralSemigroup b hlam t v -
          abstractSpectralSemigroup b hlam t
            (abstractSpectralSemigroup b hlam (t₀ - t) v) =
        abstractSpectralSemigroup b hlam t
          (v - abstractSpectralSemigroup b hlam (t₀ - t) v) := by
      rw [← (abstractSpectralSemigroup b hlam t).map_sub]
    rw [h_sub_eq]
    have h_op_le_one := abstractSpectralSemigroup_opNorm_le_one b hlam t
    have h_norm_nn :
        0 ≤ ‖v - abstractSpectralSemigroup b hlam (t₀ - t) v‖ := norm_nonneg _
    have h_norm_swap :
        ‖v - abstractSpectralSemigroup b hlam (t₀ - t) v‖ =
          ‖abstractSpectralSemigroup b hlam (t₀ - t) v - v‖ := by rw [norm_sub_rev]
    calc ‖abstractSpectralSemigroup b hlam t
              (v - abstractSpectralSemigroup b hlam (t₀ - t) v)‖
        ≤ ‖abstractSpectralSemigroup b hlam t‖ *
            ‖v - abstractSpectralSemigroup b hlam (t₀ - t) v‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖v - abstractSpectralSemigroup b hlam (t₀ - t) v‖ :=
          mul_le_mul_of_nonneg_right h_op_le_one h_norm_nn
      _ = ‖abstractSpectralSemigroup b hlam (t₀ - t) v - v‖ := by
          rw [one_mul, h_norm_swap]
      _ = ‖abstractSpectralSemigroup b hlam |t - t₀| v - v‖ := by rw [h_abs]

private theorem abstractSpectralSemigroup_continuous_at_pos (b : HilbertBasis ι ℝ X)
    {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) {t : ℝ} (ht : 0 < t) (v : X) :
    ContinuousAt (fun u : ℝ => abstractSpectralSemigroup b hlam u v) t := by
  change Filter.Tendsto (fun u : ℝ => abstractSpectralSemigroup b hlam u v)
      (𝓝 t) (𝓝 (abstractSpectralSemigroup b hlam t v))
  rw [show (𝓝 (abstractSpectralSemigroup b hlam t v)) =
      𝓝 (0 + abstractSpectralSemigroup b hlam t v) by rw [zero_add]]
  have h_diff_to_zero :
      Tendsto (fun u : ℝ =>
          abstractSpectralSemigroup b hlam u v -
            abstractSpectralSemigroup b hlam t v) (𝓝 t) (𝓝 0) := by
    have h_pos_nhds : Set.Ioi (0 : ℝ) ∈ 𝓝 t := Ioi_mem_nhds ht
    have h_bound_event : ∀ᶠ u : ℝ in 𝓝 t,
        ‖abstractSpectralSemigroup b hlam u v -
            abstractSpectralSemigroup b hlam t v‖ ≤
          ‖abstractSpectralSemigroup b hlam |u - t| v - v‖ := by
      filter_upwards [h_pos_nhds] with u hu_pos
      exact norm_abstractSpectralSemigroup_sub_le_diff b hlam
        (le_of_lt hu_pos) ht.le v
    have h_abs_to_zero : Tendsto (fun u : ℝ => |u - t|) (𝓝 t) (𝓝 0) := by
      have h_sub : Tendsto (fun u : ℝ => u - t) (𝓝 t) (𝓝 (0 : ℝ)) := by
        have : Tendsto (fun u : ℝ => u - t) (𝓝 t) (𝓝 (t - t)) :=
          Filter.Tendsto.sub tendsto_id tendsto_const_nhds
        simpa using this
      have := h_sub.abs
      simpa using this
    have h_abs_to_zero_within :
        Tendsto (fun u : ℝ => |u - t|) (𝓝 t) (𝓝[≥] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨h_abs_to_zero,
        Eventually.of_forall (fun _ => Set.mem_Ici.mpr (abs_nonneg _))⟩
    have h_strong := abstractSpectralSemigroup_continuous_at_zero b hlam v
    have h_compose :
        Tendsto (fun u : ℝ => abstractSpectralSemigroup b hlam |u - t| v)
          (𝓝 t) (𝓝 v) := h_strong.comp h_abs_to_zero_within
    have h_diff_to_zero' :
        Tendsto (fun u : ℝ => abstractSpectralSemigroup b hlam |u - t| v - v)
          (𝓝 t) (𝓝 0) := by
      have := h_compose.sub (tendsto_const_nhds (x := v))
      simpa using this
    have h_norm_to_zero :
        Tendsto (fun u : ℝ => ‖abstractSpectralSemigroup b hlam |u - t| v - v‖)
          (𝓝 t) (𝓝 0) := by
      have := h_diff_to_zero'.norm
      simpa using this
    exact squeeze_zero_norm' h_bound_event h_norm_to_zero
  have h_added := h_diff_to_zero.add (tendsto_const_nhds
    (x := abstractSpectralSemigroup b hlam t v))
  simpa using h_added

theorem abstractSpectralSemigroup_continuousOn (b : HilbertBasis ι ℝ X)
    {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) (v : X) :
    ContinuousOn (fun u : ℝ => abstractSpectralSemigroup b hlam u v)
      (Set.Ici (0 : ℝ)) := by
  intro t ht
  rcases lt_or_eq_of_le (Set.mem_Ici.mp ht) with ht_pos | ht_eq
  · exact (abstractSpectralSemigroup_continuous_at_pos b hlam ht_pos v).continuousWithinAt
  · subst ht_eq
    have h_zero : abstractSpectralSemigroup b hlam 0 v = v := by
      rw [abstractSpectralSemigroup_apply_zero b hlam]; rfl
    rw [ContinuousWithinAt, h_zero]
    exact abstractSpectralSemigroup_continuous_at_zero b hlam v

end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/AbstractSemigroup/Spectral/SemigroupContinuity.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Intrinsic/HeatSemigroup/Basic.lean ======
section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private noncomputable def intrinsicEigenbasis
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    HilbertBasis (TensorEigenIdx (I := I) (M := M) g r s) ℝ (TensorL2 r s g) :=
  tensorResolventHilbertEigenbasisSigma (I := I) (M := M)
    (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s)

omit [NeZero (Module.finrank ℝ E)] in
private lemma intrinsic_lambda_nonneg (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    ∀ i : TensorEigenIdx (I := I) (M := M) g r s,
      0 ≤ TensorEigenIdx.lambda (I := I) (M := M) i :=
  fun i => tensor_lambda_nonneg (I := I) (M := M) i

noncomputable def tensorHeatSemigroup
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (t : ℝ) :
    TensorL2 r s g →L[ℝ] TensorL2 r s g :=
  abstractSpectralSemigroup (intrinsicEigenbasis (I := I) (M := M) g r s)
    (intrinsic_lambda_nonneg (I := I) (M := M) g r s) t

theorem tensorHeatSemigroup_apply_zero
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    tensorHeatSemigroup (I := I) (M := M) g r s 0 =
      ContinuousLinearMap.id ℝ (TensorL2 r s g) :=
  abstractSpectralSemigroup_apply_zero (intrinsicEigenbasis (I := I) (M := M) g r s)
    (intrinsic_lambda_nonneg (I := I) (M := M) g r s)

theorem tensorHeatSemigroup_apply_add
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    {t s' : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s') :
    tensorHeatSemigroup (I := I) (M := M) g r s (t + s') =
      (tensorHeatSemigroup (I := I) (M := M) g r s t).comp
        (tensorHeatSemigroup (I := I) (M := M) g r s s') :=
  abstractSpectralSemigroup_apply_add (intrinsicEigenbasis (I := I) (M := M) g r s)
    (intrinsic_lambda_nonneg (I := I) (M := M) g r s) ht hs

theorem tensorHeatSemigroup_opNorm_le_one
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (t : ℝ) :
    ‖tensorHeatSemigroup (I := I) (M := M) g r s t‖ ≤ 1 :=
  abstractSpectralSemigroup_opNorm_le_one (intrinsicEigenbasis (I := I) (M := M) g r s)
    (intrinsic_lambda_nonneg (I := I) (M := M) g r s) t

theorem tensorHeatSemigroup_continuousOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (T : TensorL2 r s g) :
    ContinuousOn (fun t : ℝ =>
        tensorHeatSemigroup (I := I) (M := M) g r s t T)
      (Set.Ici (0 : ℝ)) :=
  abstractSpectralSemigroup_continuousOn (intrinsicEigenbasis (I := I) (M := M) g r s)
    (intrinsic_lambda_nonneg (I := I) (M := M) g r s) T

theorem tensorHeatSemigroup_inner_eigenbasis
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    {t : ℝ} (ht : 0 ≤ t) (u₀ : TensorL2 r s g)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    ⟪tensorResolventHilbertEigenbasisSigma (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s) i,
      tensorHeatSemigroup (I := I) (M := M) g r s t u₀⟫_ℝ =
      Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * t) *
        ⟪tensorResolventHilbertEigenbasisSigma (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s) i,
          u₀⟫_ℝ := by
  classical
  set b := intrinsicEigenbasis (I := I) (M := M) g r s with hb_def
  change ⟪b i, tensorHeatSemigroup (I := I) (M := M) g r s t u₀⟫_ℝ =
    Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * t) * ⟪b i, u₀⟫_ℝ
  have h_apply :
      tensorHeatSemigroup (I := I) (M := M) g r s t u₀ =
        ∑' j, heatCoeff (TensorEigenIdx.lambda (I := I) (M := M)) t j •
          ⟪b j, u₀⟫_ℝ • b j := by
    unfold tensorHeatSemigroup
    rw [abstractSpectralSemigroup_apply_of_nonneg b
      (intrinsic_lambda_nonneg (I := I) (M := M) g r s) ht u₀]
  rw [h_apply]
  have h_summable :=
    summable_heatTerm b (intrinsic_lambda_nonneg (I := I) (M := M) g r s) ht u₀
  have h_hsum := h_summable.hasSum
  have h_inner_hsum := h_hsum.mapL (innerSL ℝ (b i))
  have h_orthonormal : Orthonormal ℝ b := b.orthonormal
  have h_inner_eq : ∀ j : TensorEigenIdx (I := I) (M := M) g r s,
      ⟪b i, b j⟫_ℝ = if j = i then (1 : ℝ) else 0 := by
    intro j
    rw [show ⟪b i, b j⟫_ℝ = ⟪b j, b i⟫_ℝ from real_inner_comm _ _]
    exact (orthonormal_iff_ite (𝕜 := ℝ) (v := b)).mp h_orthonormal j i
  have h_summand_eq : ∀ j : TensorEigenIdx (I := I) (M := M) g r s,
      (innerSL ℝ (b i))
          (heatCoeff (TensorEigenIdx.lambda (I := I) (M := M)) t j •
            ⟪b j, u₀⟫_ℝ • b j) =
        if j = i then
          heatCoeff (TensorEigenIdx.lambda (I := I) (M := M)) t j *
            ⟪b j, u₀⟫_ℝ
        else 0 := by
    intro j
    change ⟪b i,
        heatCoeff (TensorEigenIdx.lambda (I := I) (M := M)) t j •
          ⟪b j, u₀⟫_ℝ • b j⟫_ℝ = _
    rw [real_inner_smul_right, real_inner_smul_right, h_inner_eq]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  have h_inner_hsum' : HasSum (fun j =>
      if j = i then
        heatCoeff (TensorEigenIdx.lambda (I := I) (M := M)) t j *
          ⟪b j, u₀⟫_ℝ
      else 0)
      ((innerSL ℝ (b i))
        (∑' j, heatCoeff (TensorEigenIdx.lambda (I := I) (M := M)) t j •
          ⟪b j, u₀⟫_ℝ • b j)) :=
    HasSum.congr_fun h_inner_hsum fun j => (h_summand_eq j).symm
  have h_tsum_ite :
      ∑' j : TensorEigenIdx (I := I) (M := M) g r s,
        (if j = i then
          heatCoeff (TensorEigenIdx.lambda (I := I) (M := M)) t j *
            ⟪b j, u₀⟫_ℝ
        else 0) =
      heatCoeff (TensorEigenIdx.lambda (I := I) (M := M)) t i *
        ⟪b i, u₀⟫_ℝ := by
    rw [tsum_ite_eq i]
  have h_eq := h_inner_hsum'.tsum_eq
  rw [h_tsum_ite] at h_eq
  have h_inner_val :
      ⟪b i, ∑' j, heatCoeff (TensorEigenIdx.lambda (I := I) (M := M)) t j •
            ⟪b j, u₀⟫_ℝ • b j⟫_ℝ =
        heatCoeff (TensorEigenIdx.lambda (I := I) (M := M)) t i *
          ⟪b i, u₀⟫_ℝ := h_eq.symm
  rw [h_inner_val, heatCoeff_def]

end Spectral
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Intrinsic/HeatSemigroup/Basic.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Intrinsic/HeatSemigroup/Spectral/Smoothing.lean ======
section

open DifferentialGeometry.Analysis.Sobolev.IntrinsicSobolev.SmoothCcTensorHs
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem tensorL2Coeff_tensorHeatSemigroup
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    {t : ℝ} (ht : 0 ≤ t) (u₀ : TensorL2 r s g)
    (i : TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g r s) :
    tensorL2Coeff (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s)
        (tensorHeatSemigroup (I := I) (M := M) g r s t u₀) i =
      Real.exp (-(TensorHeatEquation.TensorEigenIdx.lambda (I := I) (M := M) i) * t) *
        tensorL2Coeff (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s)
          u₀ i := by
  rw [tensorL2Coeff_eq_inner, tensorL2Coeff_eq_inner]
  exact tensorHeatSemigroup_inner_eigenbasis
    (I := I) (M := M) g r s ht u₀ i

private def baseHZero (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (u₀ : TensorL2 r s g) :
    TensorHs (I := I) (M := M) g r s 0 :=
  (tensorHsZeroEquivL2 (I := I) (M := M)
    (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s)).symm u₀

private lemma baseHZero_coeff (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (u₀ : TensorL2 r s g) (i : TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g r s) :
    (baseHZero (I := I) (M := M) g r s u₀).coeff i =
      tensorL2Coeff (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s)
        u₀ i :=
  tensorHsZeroEquivL2_symm_coeff (I := I) (M := M) _ u₀ i

def tensorHeatSemigroupHs (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (σ : ℝ) {t : ℝ} (ht : 0 < t) (u₀ : TensorL2 r s g) :
    TensorHs (I := I) (M := M) g r s σ :=
  TensorHs.heatHsFun (I := I) (M := M) σ ht
    (baseHZero (I := I) (M := M) g r s u₀)

@[simp] theorem tensorHeatSemigroupHs_coeff (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (σ : ℝ) {t : ℝ} (ht : 0 < t) (u₀ : TensorL2 r s g)
    (i : TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g r s) :
    (tensorHeatSemigroupHs (I := I) (M := M) g r s σ ht u₀).coeff i =
      Real.exp (-(TensorHeatEquation.TensorEigenIdx.lambda (I := I) (M := M) i) * t) *
        tensorL2Coeff (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s)
          u₀ i := by
  unfold tensorHeatSemigroupHs
  rw [TensorHs.heatHsFun_coeff, baseHZero_coeff]

theorem heat_semigroup_into_tensorHs (g : SmoothRiemannianMetric I M) (r s : ℕ)
    {σ : ℝ} (hσ : 0 ≤ σ) {t : ℝ} (ht : 0 < t) (u₀ : TensorL2 r s g) :
    tensorHsToL2 (I := I) (M := M) (g := g) (r := r) (s := s)
        (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s)
        hσ (tensorHeatSemigroupHs (I := I) (M := M) g r s σ ht u₀) =
      tensorHeatSemigroup (I := I) (M := M) g r s t u₀ := by
  set h_compact :=
    tensorResolventL2_isCompactOperator (I := I) (M := M) g r s
    with hcompact_def
  refine (tensorResolventHilbertEigenbasisSigma
    (I := I) (M := M) h_compact).repr.injective ?_
  ext i
  have hlhs :
      ((tensorResolventHilbertEigenbasisSigma
          (I := I) (M := M) h_compact).repr
        (tensorHsToL2 (I := I) (M := M) (g := g) (r := r) (s := s)
          h_compact hσ (tensorHeatSemigroupHs (I := I) (M := M) g r s σ ht u₀))) i =
        Real.exp (-(TensorHeatEquation.TensorEigenIdx.lambda (I := I) (M := M) i) * t) *
          tensorL2Coeff (I := I) (M := M) h_compact u₀ i := by
    have h := tensorHsToL2_tensorL2Coeff
      (I := I) (M := M) (h_compact := h_compact) hσ
      (tensorHeatSemigroupHs (I := I) (M := M) g r s σ ht u₀) i
    rw [tensorHeatSemigroupHs_coeff] at h
    simpa only [tensorL2Coeff] using h
  have hrhs :
      ((tensorResolventHilbertEigenbasisSigma
          (I := I) (M := M) h_compact).repr
        (tensorHeatSemigroup (I := I) (M := M) g r s t u₀)) i =
        Real.exp (-(TensorHeatEquation.TensorEigenIdx.lambda (I := I) (M := M) i) * t) *
          tensorL2Coeff (I := I) (M := M) h_compact u₀ i := by
    have h := tensorL2Coeff_tensorHeatSemigroup
      (I := I) (M := M) g r s ht.le u₀ i
    simpa only [tensorL2Coeff] using h
  rw [hlhs, hrhs]

theorem heat_semigroup_into_all_tensorHs (g : SmoothRiemannianMetric I M)
    (r s : ℕ) {t : ℝ} (ht : 0 < t) (u₀ : TensorL2 r s g) :
    ∀ σ : ℝ, ∀ hσ : 0 ≤ σ,
      ∃ v : TensorHs (I := I) (M := M) g r s σ,
        tensorHsToL2 (I := I) (M := M) (g := g) (r := r) (s := s)
            (tensorResolventL2_isCompactOperator
              (I := I) (M := M) g r s) hσ v =
          tensorHeatSemigroup (I := I) (M := M) g r s t u₀ :=
  fun σ hσ =>
    ⟨tensorHeatSemigroupHs (I := I) (M := M) g r s σ ht u₀,
      heat_semigroup_into_tensorHs (I := I) (M := M) g r s hσ ht u₀⟩

def SpectralSmoothRealizesAsSmooth (g : SmoothRiemannianMetric I M)
    (r s : ℕ) : Prop :=
  ∀ u : TensorL2 r s g,
    (∀ σ : ℝ, ∀ hσ : 0 ≤ σ,
      ∃ v : TensorHs (I := I) (M := M) g r s σ,
        tensorHsToL2 (I := I) (M := M) (g := g) (r := r) (s := s)
            (tensorResolventL2_isCompactOperator
              (I := I) (M := M) g r s) hσ v = u) →
    ∃ T : SmoothCcTensor g r s, (T : TensorL2 r s g) = u

theorem spectral_smooth_realization_reduction
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (h_gate : SpectralSmoothRealizesAsSmooth (I := I) (M := M) g r s)
    {t : ℝ} (ht : 0 < t) (u₀ : TensorL2 r s g) :
    ∃ T : SmoothCcTensor g r s,
      (T : TensorL2 r s g) =
        tensorHeatSemigroup (I := I) (M := M) g r s t u₀ :=
  h_gate _ (fun σ hσ =>
    ⟨tensorHeatSemigroupHs (I := I) (M := M) g r s σ ht u₀,
      heat_semigroup_into_tensorHs (I := I) (M := M) g r s hσ ht u₀⟩)

end Spectral
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Intrinsic/HeatSemigroup/Spectral/Smoothing.lean ======
