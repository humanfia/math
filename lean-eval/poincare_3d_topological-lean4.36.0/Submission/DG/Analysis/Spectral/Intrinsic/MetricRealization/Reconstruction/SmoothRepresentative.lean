-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Spectral/Intrinsic/MetricRealization/Reconstruction/HeatOutput.lean, DifferentialGeometry/Analysis/Spectral/Intrinsic/MetricRealization/Reconstruction/SmoothRepresentative.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
import Submission.DG.Analysis.Spectral.Intrinsic.HeatSemigroup.Spectral.Smoothing

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Spectral/Intrinsic/MetricRealization/Reconstruction/HeatOutput.lean ======
section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Spectral
namespace MetricRealization

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev.Tensor
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

def spectralCoeff (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (u₀ : TensorL2 r s g) :
    TensorSpectral.TensorEigenIdx (I := I) (M := M) g r s → ℝ :=
  tensorL2Coeff (I := I) (M := M)
    (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s) u₀

@[simp] lemma spectralCoeff_apply (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (u₀ : TensorL2 r s g) (i : TensorSpectral.TensorEigenIdx (I := I) (M := M) g r s) :
    spectralCoeff (I := I) (M := M) g r s u₀ i =
      tensorL2Coeff (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s)
        u₀ i := rfl

theorem tensorHeatSemigroupHs_support_eq (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (σ : ℝ) {t : ℝ} (ht : 0 < t) (u₀ : TensorL2 r s g) :
    Function.support (tensorHeatSemigroupHs (I := I) (M := M) g r s σ ht u₀).coeff =
      Function.support (spectralCoeff (I := I) (M := M) g r s u₀) := by
  apply Set.ext
  intro i
  have hexp : Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * t) ≠ 0 :=
    ne_of_gt (Real.exp_pos _)
  rw [Function.mem_support, Function.mem_support, tensorHeatSemigroupHs_coeff,
    spectralCoeff_apply]
  exact mul_ne_zero_iff_left hexp

theorem tensorHeatSemigroupHs_finite_support_of_finite
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (σ : ℝ) {t : ℝ} (ht : 0 < t) (u₀ : TensorL2 r s g)
    (hu₀_fs : (Function.support (spectralCoeff (I := I) (M := M) g r s u₀)).Finite) :
    (Function.support (tensorHeatSemigroupHs (I := I) (M := M) g r s σ ht u₀).coeff).Finite := by
  rw [tensorHeatSemigroupHs_support_eq (I := I) (M := M) g r s σ ht u₀]
  exact hu₀_fs

def heatOutputSmoothRepr (g : SmoothRiemannianMetric I M) (r s : ℕ)
    {t : ℝ} (ht : 0 < t) (u₀ : TensorL2 r s g)
    (hu₀_fs : (Function.support (spectralCoeff (I := I) (M := M) g r s u₀)).Finite) :
    SmoothCcTensor g r s :=
  tensorHsSmoothRepr (I := I) (M := M)
    (tensorHeatSemigroupHs (I := I) (M := M) g r s 0 ht u₀)
    (tensorHeatSemigroupHs_finite_support_of_finite (I := I) (M := M) g r s 0 ht u₀ hu₀_fs)

theorem heatOutputSmoothRepr_toL2 (g : SmoothRiemannianMetric I M) (r s : ℕ)
    {t : ℝ} (ht : 0 < t) (u₀ : TensorL2 r s g)
    (hu₀_fs : (Function.support (spectralCoeff (I := I) (M := M) g r s u₀)).Finite) :
    (heatOutputSmoothRepr (I := I) (M := M) g r s ht u₀ hu₀_fs :
        TensorL2 r s g) =
      tensorHeatSemigroup (I := I) (M := M) g r s t u₀ := by
  unfold heatOutputSmoothRepr
  rw [tensorHsSmoothRepr_toL2 (I := I) (M := M) (le_refl (0 : ℝ))
    (tensorHeatSemigroupHs (I := I) (M := M) g r s 0 ht u₀)
    (tensorHeatSemigroupHs_finite_support_of_finite (I := I) (M := M) g r s 0 ht u₀ hu₀_fs)]
  exact heat_semigroup_into_tensorHs (I := I) (M := M) g r s (le_refl (0 : ℝ)) ht u₀

theorem heatOutputSmoothRepr_memWtwokTwo (g : SmoothRiemannianMetric I M) (r s : ℕ)
    {t : ℝ} (ht : 0 < t) (u₀ : TensorL2 r s g)
    (hu₀_fs : (Function.support (spectralCoeff (I := I) (M := M) g r s u₀)).Finite)
    (k : ℕ) :
    MemWtwokTwo (I := I) (M := M) g k
      (heatOutputSmoothRepr (I := I) (M := M) g r s ht u₀ hu₀_fs) :=
  tensorHsSmoothRepr_memWtwokTwo (I := I) (M := M)
    (tensorHeatSemigroupHs (I := I) (M := M) g r s 0 ht u₀)
    (tensorHeatSemigroupHs_finite_support_of_finite (I := I) (M := M) g r s 0 ht u₀ hu₀_fs) k

theorem exists_smooth_heatOutput_representative (g : SmoothRiemannianMetric I M)
    (r s : ℕ) {t : ℝ} (ht : 0 < t) (u₀ : TensorL2 r s g)
    (hu₀_fs : (Function.support (spectralCoeff (I := I) (M := M) g r s u₀)).Finite) :
    ∃ T : SmoothCcTensor g r s,
      (T : TensorL2 r s g) =
          tensorHeatSemigroup (I := I) (M := M) g r s t u₀ ∧
        ∀ k : ℕ, MemWtwokTwo (I := I) (M := M) g k T :=
  ⟨heatOutputSmoothRepr (I := I) (M := M) g r s ht u₀ hu₀_fs,
    heatOutputSmoothRepr_toL2 (I := I) (M := M) g r s ht u₀ hu₀_fs,
    fun k => heatOutputSmoothRepr_memWtwokTwo (I := I) (M := M) g r s ht u₀ hu₀_fs k⟩

theorem spectralSmooth_realizesAsSmooth_of_finite_support
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (u : TensorL2 r s g)
    (h_mem : ∀ σ : ℝ, ∀ hσ : 0 ≤ σ,
      ∃ v : TensorHs (I := I) (M := M) g r s σ,
        tensorHsToL2 (I := I) (M := M) (g := g) (r := r) (s := s)
            (tensorResolventL2_isCompactOperator
              (I := I) (M := M) g r s) hσ v = u)
    (hu_fs : ∀ v : TensorHs (I := I) (M := M) g r s 0,
        tensorHsToL2 (I := I) (M := M) (g := g) (r := r) (s := s)
            (tensorResolventL2_isCompactOperator
              (I := I) (M := M) g r s) (le_refl (0 : ℝ)) v = u →
          (Function.support v.coeff).Finite) :
    ∃ T : SmoothCcTensor g r s, (T : TensorL2 r s g) = u := by
  obtain ⟨v₀, hv₀⟩ := h_mem 0 (le_refl (0 : ℝ))
  have hv₀_fs : (Function.support v₀.coeff).Finite := hu_fs v₀ hv₀
  refine ⟨tensorHsSmoothRepr (I := I) (M := M) v₀ hv₀_fs, ?_⟩
  rw [tensorHsSmoothRepr_toL2 (I := I) (M := M)
    (le_refl (0 : ℝ)) v₀ hv₀_fs]
  exact hv₀

def heatOutputBilinSymm (g : SmoothRiemannianMetric I M)
    {t : ℝ} (ht : 0 < t) (u₀ : TensorL2 0 2 g)
    (hu₀_fs : (Function.support (spectralCoeff (I := I) (M := M) g 0 2 u₀)).Finite)
    (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  ccTensorBilinSymm (I := I) g
    (heatOutputSmoothRepr (I := I) (M := M) g 0 2 ht u₀ hu₀_fs) x

theorem exists_smooth_metric_of_heatOutput_small
    (g : SmoothRiemannianMetric I M)
    {t : ℝ} (ht : 0 < t) (u₀ : TensorL2 0 2 g)
    (hu₀_fs : (Function.support (spectralCoeff (I := I) (M := M) g 0 2 u₀)).Finite)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g
      (heatOutputBilinSymm (I := I) g ht u₀ hu₀_fs) δ') :
    ∃ g' : SmoothRiemannianMetric I M,
      ∀ (x : M) (v w : TangentSpace I x),
        g'.inner x v w =
          g.inner x v w + heatOutputBilinSymm (I := I) g ht u₀ hu₀_fs x v w :=
  exists_smooth_metric_of_smooth_tensor_small (I := I) g
    (heatOutputSmoothRepr (I := I) (M := M) g 0 2 ht u₀ hu₀_fs) hδ'_lt hδ'

end MetricRealization
end Spectral
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Intrinsic/MetricRealization/Reconstruction/HeatOutput.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Intrinsic/MetricRealization/Reconstruction/SmoothRepresentative.lean ======
section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Spectral
namespace MetricRealization

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev.Tensor
open DifferentialGeometry.Analysis.Sobolev.Chart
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

def MemAllTensorHs (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (u : TensorL2 r s g) : Prop :=
  ∀ σ : ℝ, ∀ hσ : 0 ≤ σ,
    ∃ v : TensorHs (I := I) (M := M) g r s σ,
      tensorHsToL2 (I := I) (M := M) (g := g) (r := r) (s := s)
          (tensorResolventL2_isCompactOperator
            (I := I) (M := M) g r s) hσ v = u

theorem tensorHs_coeff_eq_spectralCoeff_of_toL2_eq (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (u : TensorL2 r s g) {σ : ℝ} (hσ : 0 ≤ σ)
    (v : TensorHs (I := I) (M := M) g r s σ)
    (hv : tensorHsToL2 (I := I) (M := M) (g := g) (r := r) (s := s)
        (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s)
        hσ v = u)
    (i : TensorSpectral.TensorEigenIdx (I := I) (M := M) g r s) :
    v.coeff i = spectralCoeff (I := I) (M := M) g r s u i := by
  have h :=
    tensorHsToL2_tensorL2Coeff
      (I := I) (M := M)
      (h_compact := tensorResolventL2_isCompactOperator
        (I := I) (M := M) g r s) hσ v i
  rw [hv] at h
  rw [spectralCoeff_apply]
  exact h.symm

theorem spectralWeighted_summable_of_mem (g : SmoothRiemannianMetric I M)
    (r s : ℕ) (u : TensorL2 r s g) (h_mem : MemAllTensorHs (I := I) (M := M) g r s u)
    {σ : ℝ} (hσ : 0 ≤ σ) :
    Summable (fun i : TensorSpectral.TensorEigenIdx (I := I) (M := M) g r s =>
      tensorSobolevWeight (I := I) (M := M) i σ *
        (spectralCoeff (I := I) (M := M) g r s u i) ^ 2) := by
  obtain ⟨v, hv⟩ := h_mem σ hσ
  have hsumm := v.weighted_summable
  have h_eq :
      (fun i : TensorSpectral.TensorEigenIdx (I := I) (M := M) g r s =>
        tensorSobolevWeight (I := I) (M := M) i σ * (v.coeff i) ^ 2) =
      (fun i => tensorSobolevWeight (I := I) (M := M) i σ *
        (spectralCoeff (I := I) (M := M) g r s u i) ^ 2) := by
    funext i
    rw [tensorHs_coeff_eq_spectralCoeff_of_toL2_eq (I := I) (M := M) g r s u hσ v hv i]
  rwa [h_eq] at hsumm

theorem chosenTensorHs_zero_coeff_eq (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (u : TensorL2 r s g) (h_mem : MemAllTensorHs (I := I) (M := M) g r s u)
    (i : TensorSpectral.TensorEigenIdx (I := I) (M := M) g r s) :
    (Classical.choose (h_mem 0 (le_refl (0 : ℝ)))).coeff i =
      spectralCoeff (I := I) (M := M) g r s u i :=
  tensorHs_coeff_eq_spectralCoeff_of_toL2_eq (I := I) (M := M) g r s u (le_refl (0 : ℝ))
    (Classical.choose (h_mem 0 (le_refl (0 : ℝ))))
    (Classical.choose_spec (h_mem 0 (le_refl (0 : ℝ)))) i

theorem spectral_smooth_realizes_as_smooth_of_mem_all_and_finite_support
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (u : TensorL2 r s g)
    (h_mem : MemAllTensorHs (I := I) (M := M) g r s u)
    (hu_fs : (Function.support (spectralCoeff (I := I) (M := M) g r s u)).Finite) :
    ∃ T : SmoothCcTensor g r s, (T : TensorL2 r s g) = u := by
  obtain ⟨v₀, hv₀⟩ := h_mem 0 (le_refl (0 : ℝ))
  have h_coeff : v₀.coeff = spectralCoeff (I := I) (M := M) g r s u := by
    funext i
    exact tensorHs_coeff_eq_spectralCoeff_of_toL2_eq (I := I) (M := M) g r s u (le_refl (0 : ℝ)) v₀ hv₀ i
  have hv₀_fs : (Function.support v₀.coeff).Finite := by
    rw [h_coeff]; exact hu_fs
  refine ⟨tensorHsSmoothRepr (I := I) (M := M) v₀ hv₀_fs, ?_⟩
  rw [tensorHsSmoothRepr_toL2 (I := I) (M := M)
    (le_refl (0 : ℝ)) v₀ hv₀_fs]
  exact hv₀

def IteratedGardingExtensionBound (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    Prop :=
  ∀ k : ℕ, ∃ σ : ℝ, ∃ _hσ : 0 ≤ σ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (T : TensorHs (I := I) (M := M) g r s σ)
      (hT_fs : (Function.support T.coeff).Finite),
      (wtwokTwoNorm (I := I) (M := M) g k
          (tensorHsSmoothRepr (I := I) (M := M) T hT_fs)).toReal ≤
        C * ‖T‖

def EigenvalueTailSummable (g : SmoothRiemannianMetric I M) (r s : ℕ) : Prop :=
  ∃ p : ℝ, 0 < p ∧
    Summable (fun i : TensorSpectral.TensorEigenIdx (I := I) (M := M) g r s =>
      (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (-p))

omit [NeZero (Module.finrank ℝ E)] in
private lemma eigenvalueTail_eq_weight
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (p : ℝ)
    (i : TensorSpectral.TensorEigenIdx (I := I) (M := M) g r s) :
    (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (-p) =
      tensorSobolevWeight (I := I) (M := M) i (-p) := rfl

theorem spectralCoeff_weightedPow_summable
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (u : TensorL2 r s g)
    (h_mem : MemAllTensorHs (I := I) (M := M) g r s u)
    (h_tail : EigenvalueTailSummable (I := I) (M := M) g r s)
    (N : ℕ) :
    Summable (fun i : TensorSpectral.TensorEigenIdx (I := I) (M := M) g r s =>
      |spectralCoeff (I := I) (M := M) g r s u i| *
        tensorSobolevWeight (I := I) (M := M) i (N : ℝ)) := by
  obtain ⟨p, hp_pos, h_tail_p⟩ := h_tail
  have hp_nonneg : (0 : ℝ) ≤ p := hp_pos.le
  have hσ_nonneg : (0 : ℝ) ≤ 2 * (N : ℝ) + p := by positivity
  have h_spec :
      Summable (fun i : TensorSpectral.TensorEigenIdx (I := I) (M := M) g r s =>
        tensorSobolevWeight (I := I) (M := M) i (2 * (N : ℝ) + p) *
          (spectralCoeff (I := I) (M := M) g r s u i) ^ 2) :=
    spectralWeighted_summable_of_mem (I := I) (M := M) g r s u h_mem hσ_nonneg
  have h_tailp :
      Summable (fun i : TensorSpectral.TensorEigenIdx (I := I) (M := M) g r s =>
        tensorSobolevWeight (I := I) (M := M) i (-p)) := by
    simpa only [eigenvalueTail_eq_weight] using h_tail_p
  have h_dom :
      Summable (fun i : TensorSpectral.TensorEigenIdx (I := I) (M := M) g r s =>
        (1 / 2) * (tensorSobolevWeight (I := I) (M := M) i (2 * (N : ℝ) + p) *
            (spectralCoeff (I := I) (M := M) g r s u i) ^ 2) +
          (1 / 2) * tensorSobolevWeight (I := I) (M := M) i (-p)) :=
    (h_spec.mul_left _).add (h_tailp.mul_left _)
  refine Summable.of_nonneg_of_le ?_ ?_ h_dom
  · intro i
    have hw : 0 ≤ tensorSobolevWeight (I := I) (M := M) i (N : ℝ) :=
      tensorSobolevWeight_nonneg (I := I) (M := M) i (N : ℝ)
    positivity
  · intro i
    set c := spectralCoeff (I := I) (M := M) g r s u i with hc_def
    set wN := tensorSobolevWeight (I := I) (M := M) i (N : ℝ) with hwN_def
    have hwN_nonneg : 0 ≤ wN := tensorSobolevWeight_nonneg (I := I) (M := M) i (N : ℝ)
    have hwp_pos : 0 < tensorSobolevWeight (I := I) (M := M) i p :=
      tensorSobolevWeight_pos (I := I) (M := M) i p
    have h_split :
        tensorSobolevWeight (I := I) (M := M) i (2 * (N : ℝ) + p) =
          wN * wN * tensorSobolevWeight (I := I) (M := M) i p := by
      rw [hwN_def]
      rw [show (2 * (N : ℝ) + p) = ((N : ℝ) + (N : ℝ)) + p by ring,
        TensorHs.tensorSobolevWeight_add (I := I) (M := M) i ((N : ℝ) + (N : ℝ)) p,
        TensorHs.tensorSobolevWeight_add (I := I) (M := M) i (N : ℝ) (N : ℝ)]
    have h_neg :
        tensorSobolevWeight (I := I) (M := M) i (-p) =
          (tensorSobolevWeight (I := I) (M := M) i p)⁻¹ :=
      TensorHs.tensorSobolevWeight_neg (I := I) (M := M) i p
    set wp := tensorSobolevWeight (I := I) (M := M) i p with hwp_def
    rw [h_split, h_neg]
    have hwp_ne : wp ≠ 0 := ne_of_gt hwp_pos
    have key : 2 * (|c| * wN) ≤ wN * wN * wp * c ^ 2 + wp⁻¹ := by
      set a := Real.sqrt wp with ha_def
      have hsqrt_sq : a ^ 2 = wp := Real.sq_sqrt (le_of_lt hwp_pos)
      have hsqrt_pos : 0 < a := Real.sqrt_pos.mpr hwp_pos
      have hsqrt_ne : a ≠ 0 := ne_of_gt hsqrt_pos
      have hc_sq : c ^ 2 = |c| ^ 2 := (sq_abs c).symm
      have h_amgm : 2 * (a * wN * |c|) * a⁻¹ ≤ (a * wN * |c|) ^ 2 + a⁻¹ ^ 2 :=
        two_mul_le_add_sq (a * wN * |c|) a⁻¹
      have hinv_mul : a⁻¹ * a = 1 := inv_mul_cancel₀ hsqrt_ne
      have hinv_sq : a⁻¹ ^ 2 = wp⁻¹ := by rw [inv_pow, hsqrt_sq]
      have hcross : 2 * (a * wN * |c|) * a⁻¹ = 2 * (|c| * wN) := by
        have : a * wN * |c| * a⁻¹ = (a⁻¹ * a) * (wN * |c|) := by ring
        rw [show 2 * (a * wN * |c|) * a⁻¹ = 2 * (a * wN * |c| * a⁻¹) by ring,
          this, hinv_mul, one_mul]
        ring
      have hlead : (a * wN * |c|) ^ 2 = wN * wN * wp * c ^ 2 := by
        rw [mul_pow, mul_pow, hsqrt_sq, ← hc_sq]; ring
      rw [hcross, hlead, hinv_sq] at h_amgm
      exact h_amgm
    nlinarith [key, hwN_nonneg, abs_nonneg c, hwp_pos.le]

def TensorSuperCriticalReconstruct (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    Prop :=
  ∀ w : TensorL2 r s g,
    (∀ k : ℕ, ∀ (α : M) (P₀ : TensorCompIdx (E := E) r s),
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) (2 * k) 2
        (fun y => (tensorL2ChartComponent (I := I) (M := M) g r s w α P₀ y))
        (chartTargetEuclid (I := I) (M := M) α)) →
    ∃ T : SmoothCcTensor g r s, (T : TensorL2 r s g) = w

def SpectralChartRegularity (g : SmoothRiemannianMetric I M) (r s : ℕ) : Prop :=
  ∀ u : TensorL2 r s g, MemAllTensorHs (I := I) (M := M) g r s u →
    ∀ k : ℕ, ∀ (α : M) (P₀ : TensorCompIdx (E := E) r s),
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) (2 * k) 2
        (fun y => (tensorL2ChartComponent (I := I) (M := M) g r s u α P₀ y))
        (chartTargetEuclid (I := I) (M := M) α)

theorem spectralSmooth_realizesAsSmooth_of_reduction
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (h_regularity : SpectralChartRegularity (I := I) (M := M) g r s)
    (h_recon : TensorSuperCriticalReconstruct (I := I) (M := M) g r s) :
    SpectralSmoothRealizesAsSmooth (I := I) (M := M) g r s := by
  intro u h_mem
  have h_memAll : MemAllTensorHs (I := I) (M := M) g r s u := h_mem
  exact h_recon u (fun k α P₀ => h_regularity u h_memAll k α P₀)

end MetricRealization
end Spectral
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Intrinsic/MetricRealization/Reconstruction/SmoothRepresentative.lean ======
