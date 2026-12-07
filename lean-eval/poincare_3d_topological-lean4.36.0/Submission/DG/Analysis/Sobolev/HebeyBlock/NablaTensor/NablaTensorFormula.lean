-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Sobolev/TensorHilbert/Hilbert/Inclusion.lean, DifferentialGeometry/Analysis/Sobolev/HebeyBlock/NablaTensor/NablaTensorFormula.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Submission.DG.Analysis.Sobolev.TensorHilbert.Hilbert.Defs
import Submission.DG.Analysis.Sobolev.Approximation.Density.Smooth
import Submission.DG.Analysis.Spectral.Tensor.ChartTensor.Components.Defs
import Submission.DG.Geometry.Connection.ChartTensorNabla.TensorRS.ChartTensorRSCovariantDerivative
import Submission.DG.Analysis.Sobolev.Tensor.PartitionOfUnity.WeightedSobolevNorm
import Submission.DG.Tensor.Multilinear.Norm.HilbertSchmidt

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Sobolev/TensorHilbert/Hilbert/Inclusion.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators Matrix
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace IntrinsicSobolev

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev.Tensor
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]


noncomputable def smoothInclusionHsSuccLin
    (g : SmoothRiemannianMetric I M) (r s k : ℕ) :
    SmoothCcTensorHs g r s (k + 1) →ₗ[ℝ] SmoothCcTensorHs g r s k where
  toFun S := ⟨S.toCcTensor⟩
  map_add' S T := by
    change (⟨(S + T).toCcTensor⟩ : SmoothCcTensorHs g r s k) =
      (⟨S.toCcTensor⟩ : SmoothCcTensorHs g r s k) +
        (⟨T.toCcTensor⟩ : SmoothCcTensorHs g r s k)
    rw [SmoothCcTensorHs.toCcTensor_add]
    rfl
  map_smul' c S := by
    change (⟨(c • S).toCcTensor⟩ : SmoothCcTensorHs g r s k) =
      c • (⟨S.toCcTensor⟩ : SmoothCcTensorHs g r s k)
    rw [SmoothCcTensorHs.toCcTensor_smul]
    rfl

omit [NeZero (Module.finrank ℝ E)] in
private lemma tensorPouSobolevNorm_inner_integral_lt_top
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (j : ℕ) :
    (∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
        ENNReal.ofReal
          (((chartAtlasPOU I M α : M → ℝ)
              ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
            ‖iteratedFDeriv ℝ j
                (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx
                  ∘ (extChartAt I α).symm)
                ((toEuclidean (E := E)).symm y)‖ ^ 2)
        ∂(volume :
          Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))) < ⊤ := by
  classical
  set K : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    chartImagePOUTsupport (I := I) (M := M) α with hK_def
  have hK_compact : IsCompact K :=
    chartImagePOUTsupport_isCompact (I := I) (M := M) α
  have hK_sub : K ⊆ chartTargetEuclid (I := I) (M := M) α :=
    chartImagePOUTsupport_subset_target (I := I) (M := M) α
  set f : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ≥0∞ :=
    fun y =>
      ENNReal.ofReal
        (((chartAtlasPOU I M α : M → ℝ)
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
          ‖iteratedFDeriv ℝ j
              (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx
                ∘ (extChartAt I α).symm)
              ((toEuclidean (E := E)).symm y)‖ ^ 2) with hf_def
  have hf_zero_off_K : ∀ y ∈ chartTargetEuclid (I := I) (M := M) α,
      y ∉ K → f y = 0 := by
    intro y hy_target hy_off
    have hpush_zero :
        chartPushed (I := I) (M := M)
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M)
          α (fun _ : M => (1 : ℝ)) y = 0 :=
      chartPushed_eq_zero_off_chartImagePOUTsupport (I := I) (M := M)
        α (fun _ => 1) hy_target hy_off
    have hpush_unfold :
        chartPushed (I := I) (M := M)
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M)
            α (fun _ : M => (1 : ℝ)) y =
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
            : M → ℝ)
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) := by
      simp [chartPushed]
    have hPOU_y : (chartAtlasPOU I M α : M → ℝ)
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) = 0 := by
      rw [← hpush_unfold]; exact hpush_zero
    change ENNReal.ofReal (((chartAtlasPOU I M α : M → ℝ)
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) * _) = 0
    rw [hPOU_y, zero_mul, ENNReal.ofReal_zero]
  have hK_meas : MeasurableSet K := hK_compact.isClosed.measurableSet
  have hT_meas : MeasurableSet (chartTargetEuclid (I := I) (M := M) α) :=
    (chartTargetEuclid_isOpen (I := I) (M := M) α).measurableSet
  have hsplit :
      (∫⁻ y in chartTargetEuclid (I := I) (M := M) α, f y
        ∂(volume :
          Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))) =
      ∫⁻ y in K, f y
        ∂(volume :
          Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) := by
    rw [← MeasureTheory.lintegral_indicator hT_meas,
        ← MeasureTheory.lintegral_indicator hK_meas]
    refine MeasureTheory.lintegral_congr (fun y => ?_)
    by_cases hyK : y ∈ K
    · have hyT : y ∈ chartTargetEuclid (I := I) (M := M) α := hK_sub hyK
      simp [Set.indicator_of_mem, hyK, hyT]
    · by_cases hyT : y ∈ chartTargetEuclid (I := I) (M := M) α
      · have hf0 : f y = 0 := hf_zero_off_K y hyT hyK
        rw [Set.indicator_of_mem hyT, Set.indicator_of_notMem hyK, hf0]
      · simp [Set.indicator_of_notMem, hyK, hyT]
  rw [hsplit]
  have hK_vol : (volume :
      Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) K < ⊤ :=
    hK_compact.measure_lt_top
  refine MeasureTheory.setLIntegral_lt_top_of_le_nnreal hK_vol.ne ?_
  set ψ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ := fun y =>
    ((chartAtlasPOU I M α : M → ℝ)
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
      ‖iteratedFDeriv ℝ j
          (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx
            ∘ (extChartAt I α).symm)
          ((toEuclidean (E := E)).symm y)‖ ^ 2 with hψ_def
  have hψ_contOn :
      ContinuousOn ψ (chartTargetEuclid (I := I) (M := M) α) := by
    have hPOU_smooth :
        ContMDiff I (𝓘(ℝ, ℝ)) ∞
          (fun x : M => (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x) :=
      (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯).contMDiff
    have hPOU_pull_cont :
        ContinuousOn (fun y : EuclideanSpace ℝ
              (Fin (Module.finrank ℝ E)) =>
            (chartAtlasPOU I M α : M → ℝ)
              ((extChartAt I α).symm
                ((toEuclidean (E := E)).symm y)))
          (chartTargetEuclid (I := I) (M := M) α) := by
      have hPOU_cont :
          Continuous fun x : M => (chartAtlasPOU I M α : M → ℝ) x :=
        hPOU_smooth.continuous
      have hSymmCont : ContinuousOn ((extChartAt I α).symm)
          (extChartAt I α).target :=
        continuousOn_extChartAt_symm α
      have h_toEucl_cont : Continuous
          ((toEuclidean (E := E)).symm : _ → _) :=
        (toEuclidean (E := E)).symm.continuous
      have h_inner : ContinuousOn
          (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
            (extChartAt I α).symm ((toEuclidean (E := E)).symm y))
          (chartTargetEuclid (I := I) (M := M) α) := by
        refine hSymmCont.comp h_toEucl_cont.continuousOn ?_
        intro y hy
        unfold chartTargetEuclid at hy
        obtain ⟨z, hz_target, hz_eq⟩ := hy
        rw [← hz_eq]
        change (toEuclidean (E := E)).symm
            ((toEuclidean (E := E)) z) ∈ (extChartAt I α).target
        rw [(toEuclidean (E := E)).symm_apply_apply]
        exact hz_target
      exact hPOU_cont.comp_continuousOn' h_inner
    have h_raw_smoothOn : ContMDiffOn I (𝓘(ℝ, ℝ)) ∞
        (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx)
        ((chartAt H α).source) :=
      tensorChartComponentRaw_contMDiffOn_chart_source
        (I := I) (M := M) g r s T α Idx Jdx
    have h_raw_pull_contDiffOn :
        ContDiffOn ℝ ∞
          (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx
            ∘ (extChartAt I α).symm)
          (extChartAt I α).target := by
      have h_extSymm : ContMDiffOn 𝓘(ℝ, E) I ∞
          ((extChartAt I α).symm : E → M) (extChartAt I α).target :=
        contMDiffOn_extChartAt_symm α
      have h_comp_mdiff : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, ℝ)) ∞
          (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx
            ∘ (extChartAt I α).symm)
          (extChartAt I α).target := by
        refine h_raw_smoothOn.comp h_extSymm ?_
        intro y hy
        change (extChartAt I α).symm y ∈ (chartAt H α).source
        rw [← extChartAt_source (I := I)]
        exact (extChartAt I α).map_target hy
      exact h_comp_mdiff.contDiffOn
    have h_iter_contOn : ContinuousOn
        (iteratedFDeriv ℝ j
          (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx
            ∘ (extChartAt I α).symm))
        (extChartAt I α).target := by
      have h_open : IsOpen (extChartAt I α).target :=
        isOpen_extChartAt_target α
      have h_cd_at : ∀ y ∈ (extChartAt I α).target,
          ContDiffAt ℝ ∞
            (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx
              ∘ (extChartAt I α).symm) y :=
        fun y hy => h_raw_pull_contDiffOn.contDiffAt
          (h_open.mem_nhds hy)
      intro y hy
      have h_cd : ContDiffAt ℝ ∞
          (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx
            ∘ (extChartAt I α).symm) y := h_cd_at y hy
      have h_cont_iter : ContinuousAt
          (iteratedFDeriv ℝ j
            (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx
              ∘ (extChartAt I α).symm)) y := by
        exact h_cd.continuousAt_iteratedFDeriv (k := j) (by exact_mod_cast le_top)
      exact h_cont_iter.continuousWithinAt
    have h_iter_pull_contOn : ContinuousOn
        (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
          iteratedFDeriv ℝ j
            (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx
              ∘ (extChartAt I α).symm)
            ((toEuclidean (E := E)).symm y))
        (chartTargetEuclid (I := I) (M := M) α) := by
      have h_toEucl_cont : Continuous
          ((toEuclidean (E := E)).symm : _ → _) :=
        (toEuclidean (E := E)).symm.continuous
      refine h_iter_contOn.comp h_toEucl_cont.continuousOn ?_
      intro y hy
      unfold chartTargetEuclid at hy
      obtain ⟨z, hz_target, hz_eq⟩ := hy
      rw [← hz_eq]
      change (toEuclidean (E := E)).symm
          ((toEuclidean (E := E)) z) ∈ (extChartAt I α).target
      rw [(toEuclidean (E := E)).symm_apply_apply]
      exact hz_target
    have h_norm_sq_contOn : ContinuousOn
        (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
          ‖iteratedFDeriv ℝ j
              (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx
                ∘ (extChartAt I α).symm)
              ((toEuclidean (E := E)).symm y)‖ ^ 2)
        (chartTargetEuclid (I := I) (M := M) α) := by
      have h_norm : ContinuousOn
          (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
            ‖iteratedFDeriv ℝ j
                (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx
                  ∘ (extChartAt I α).symm)
                ((toEuclidean (E := E)).symm y)‖)
          (chartTargetEuclid (I := I) (M := M) α) :=
        h_iter_pull_contOn.norm
      exact h_norm.pow 2
    exact hPOU_pull_cont.mul h_norm_sq_contOn
  have hψ_contOn_K : ContinuousOn ψ K := hψ_contOn.mono hK_sub
  have hψ_bdd : ∃ M : ℝ, ∀ y ∈ K, ψ y ≤ M := by
    obtain ⟨M, hM⟩ := (hK_compact.image_of_continuousOn hψ_contOn_K).bddAbove
    refine ⟨M, fun y hy => ?_⟩
    exact hM ⟨y, hy, rfl⟩
  obtain ⟨B, hB⟩ := hψ_bdd
  refine ⟨B.toNNReal, fun y hy => ?_⟩
  rw [hf_def]
  refine ENNReal.ofReal_le_of_le_toReal ?_
  change ψ y ≤ (B.toNNReal : ℝ≥0∞).toReal
  rw [ENNReal.coe_toReal, Real.coe_toNNReal']
  exact (hB y hy).trans (le_max_left _ _)

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorPouSobolevNorm_ne_top
    (g : SmoothRiemannianMetric I M) {r s : ℕ}
    (k : ℕ) (T : SmoothCcTensor g r s) :
    tensorPouSobolevNorm (I := I) (M := M) g k T ≠ ⊤ := by
  classical
  suffices h : tensorPouSobolevNorm (I := I) (M := M) g k T < ⊤ from h.ne
  rw [tensorPouSobolevNorm_eq]
  refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
  have htsum_eq :
      (∑' α : M,
        ∑ IJ : (Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin s → Fin (Module.finrank ℝ E)),
          ∑ j ∈ Finset.range (2 * k + 1),
            ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
              ENNReal.ofReal
                (((chartAtlasPOU I M α : M → ℝ)
                    ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
                  ‖iteratedFDeriv ℝ j
                      (tensorChartComponentRaw (I := I) (M := M) g r s T α
                          IJ.1 IJ.2
                        ∘ (extChartAt I α).symm)
                      ((toEuclidean (E := E)).symm y)‖ ^ 2)
              ∂(volume :
                Measure (EuclideanSpace ℝ
                  (Fin (Module.finrank ℝ E))))) =
      ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        ∑ IJ : (Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin s → Fin (Module.finrank ℝ E)),
          ∑ j ∈ Finset.range (2 * k + 1),
            ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
              ENNReal.ofReal
                (((chartAtlasPOU I M α : M → ℝ)
                    ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
                  ‖iteratedFDeriv ℝ j
                      (tensorChartComponentRaw (I := I) (M := M) g r s T α
                          IJ.1 IJ.2
                        ∘ (extChartAt I α).symm)
                      ((toEuclidean (E := E)).symm y)‖ ^ 2)
              ∂(volume :
                Measure (EuclideanSpace ℝ
                  (Fin (Module.finrank ℝ E)))) := by
    refine tsum_eq_sum ?_
    intro α hα
    have hPOU_zero : ∀ x : M, (chartAtlasPOU I M α : M → ℝ) x = 0 :=
      fun x => chartAtlasPOU_weight_zero_of_notMem (I := I) (M := M) hα x
    refine Finset.sum_eq_zero ?_
    intro IJ _
    refine Finset.sum_eq_zero ?_
    intro j _
    have h_integrand_zero :
        ∀ y ∈ chartTargetEuclid (I := I) (M := M) α,
          ENNReal.ofReal
            (((chartAtlasPOU I M α : M → ℝ)
                ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
              ‖iteratedFDeriv ℝ j
                  (tensorChartComponentRaw (I := I) (M := M) g r s T α
                      IJ.1 IJ.2
                    ∘ (extChartAt I α).symm)
                  ((toEuclidean (E := E)).symm y)‖ ^ 2) = 0 := by
      intro y _
      rw [hPOU_zero, zero_mul, ENNReal.ofReal_zero]
    rw [MeasureTheory.setLIntegral_congr_fun
      (chartTargetEuclid_isOpen (I := I) (M := M) α).measurableSet
      h_integrand_zero]
    simp
  rw [htsum_eq]
  refine (ENNReal.sum_lt_top.mpr ?_).ne
  intro α _
  refine ENNReal.sum_lt_top.mpr ?_
  intro IJ _
  refine ENNReal.sum_lt_top.mpr ?_
  intro j _
  exact tensorPouSobolevNorm_inner_integral_lt_top
    (I := I) (M := M) g r s T α IJ.1 IJ.2 j

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma tensorChartComponentRaw_euclidPull_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx
        ∘ (extChartAt I α).symm
        ∘ (toEuclidean (E := E)).symm)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have h_raw_smoothOn : ContMDiffOn I (𝓘(ℝ, ℝ)) ∞
      (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx)
      ((chartAt H α).source) :=
    tensorChartComponentRaw_contMDiffOn_chart_source
      (I := I) (M := M) g r s T α Idx Jdx
  have h_raw_pull_contDiffOn :
      ContDiffOn ℝ ∞
        (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx
          ∘ (extChartAt I α).symm)
        (extChartAt I α).target := by
    have h_extSymm : ContMDiffOn 𝓘(ℝ, E) I ∞
        ((extChartAt I α).symm : E → M) (extChartAt I α).target :=
      contMDiffOn_extChartAt_symm α
    have h_comp_mdiff : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, ℝ)) ∞
        (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx
          ∘ (extChartAt I α).symm)
        (extChartAt I α).target := by
      refine h_raw_smoothOn.comp h_extSymm ?_
      intro y hy
      change (extChartAt I α).symm y ∈ (chartAt H α).source
      rw [← extChartAt_source (I := I)]
      exact (extChartAt I α).map_target hy
    exact h_comp_mdiff.contDiffOn
  have h_toEucl_symm_smooth : ContDiff ℝ ∞ ((toEuclidean (E := E)).symm) :=
    ContinuousLinearEquiv.contDiff _
  have h_maps : Set.MapsTo ((toEuclidean (E := E)).symm)
      (chartTargetEuclid (I := I) (M := M) α)
      (extChartAt I α).target := by
    intro y hy
    rcases hy with ⟨z, hz_target, hz_eq⟩
    have h_eq : (toEuclidean (E := E)).symm y = z := by
      rw [← hz_eq]; exact (toEuclidean (E := E)).symm_apply_apply z
    rw [h_eq]; exact hz_target
  exact h_raw_pull_contDiffOn.comp
    h_toEucl_symm_smooth.contDiffOn h_maps

omit [NeZero (Module.finrank ℝ E)] in
private lemma tensorPouSobolevHsNorm_inner_integral_lt_top
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (j : ℕ) (basisIdx : Fin j → Fin (Module.finrank ℝ E)) :
    (∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
        ENNReal.ofReal
          (((chartAtlasPOU I M α : M → ℝ)
              ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
            |(iteratedFDeriv ℝ j
                  (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx
                    ∘ (extChartAt I α).symm
                    ∘ (toEuclidean (E := E)).symm)
                  y)
                (fun i => EuclideanSpace.basisFun
                  (Fin (Module.finrank ℝ E)) ℝ (basisIdx i))| ^ 2)
        ∂(volume :
          Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))) < ⊤ := by
  classical
  set K : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    chartImagePOUTsupport (I := I) (M := M) α with hK_def
  have hK_compact : IsCompact K :=
    chartImagePOUTsupport_isCompact (I := I) (M := M) α
  have hK_sub : K ⊆ chartTargetEuclid (I := I) (M := M) α :=
    chartImagePOUTsupport_subset_target (I := I) (M := M) α
  set f : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ≥0∞ :=
    fun y =>
      ENNReal.ofReal
        (((chartAtlasPOU I M α : M → ℝ)
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
          |(iteratedFDeriv ℝ j
                (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx
                  ∘ (extChartAt I α).symm
                  ∘ (toEuclidean (E := E)).symm)
                y)
              (fun i => EuclideanSpace.basisFun
                (Fin (Module.finrank ℝ E)) ℝ (basisIdx i))| ^ 2) with hf_def
  have hf_zero_off_K : ∀ y ∈ chartTargetEuclid (I := I) (M := M) α,
      y ∉ K → f y = 0 := by
    intro y hy_target hy_off
    have hpush_zero :
        chartPushed (I := I) (M := M)
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M)
          α (fun _ : M => (1 : ℝ)) y = 0 :=
      chartPushed_eq_zero_off_chartImagePOUTsupport (I := I) (M := M)
        α (fun _ => 1) hy_target hy_off
    have hpush_unfold :
        chartPushed (I := I) (M := M)
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M)
            α (fun _ : M => (1 : ℝ)) y =
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
            : M → ℝ)
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) := by
      simp [chartPushed]
    have hPOU_y : (chartAtlasPOU I M α : M → ℝ)
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) = 0 := by
      rw [← hpush_unfold]; exact hpush_zero
    change ENNReal.ofReal (((chartAtlasPOU I M α : M → ℝ)
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) * _) = 0
    rw [hPOU_y, zero_mul, ENNReal.ofReal_zero]
  have hK_meas : MeasurableSet K := hK_compact.isClosed.measurableSet
  have hT_meas : MeasurableSet (chartTargetEuclid (I := I) (M := M) α) :=
    (chartTargetEuclid_isOpen (I := I) (M := M) α).measurableSet
  have hsplit :
      (∫⁻ y in chartTargetEuclid (I := I) (M := M) α, f y
        ∂(volume :
          Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))) =
      ∫⁻ y in K, f y
        ∂(volume :
          Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) := by
    rw [← MeasureTheory.lintegral_indicator hT_meas,
        ← MeasureTheory.lintegral_indicator hK_meas]
    refine MeasureTheory.lintegral_congr (fun y => ?_)
    by_cases hyK : y ∈ K
    · have hyT : y ∈ chartTargetEuclid (I := I) (M := M) α := hK_sub hyK
      simp [Set.indicator_of_mem, hyK, hyT]
    · by_cases hyT : y ∈ chartTargetEuclid (I := I) (M := M) α
      · have hf0 : f y = 0 := hf_zero_off_K y hyT hyK
        rw [Set.indicator_of_mem hyT, Set.indicator_of_notMem hyK, hf0]
      · simp [Set.indicator_of_notMem, hyK, hyT]
  rw [hsplit]
  have hK_vol : (volume :
      Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) K < ⊤ :=
    hK_compact.measure_lt_top
  set ψ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ := fun y =>
    ((chartAtlasPOU I M α : M → ℝ)
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
      |(iteratedFDeriv ℝ j
            (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx
              ∘ (extChartAt I α).symm
              ∘ (toEuclidean (E := E)).symm)
            y)
          (fun i => EuclideanSpace.basisFun
            (Fin (Module.finrank ℝ E)) ℝ (basisIdx i))| ^ 2 with hψ_def
  have hψ_contOn :
      ContinuousOn ψ (chartTargetEuclid (I := I) (M := M) α) := by
    have hPOU_smooth :
        ContMDiff I (𝓘(ℝ, ℝ)) ∞
          (fun x : M => (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x) :=
      (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯).contMDiff
    have hPOU_pull_cont :
        ContinuousOn (fun y : EuclideanSpace ℝ
              (Fin (Module.finrank ℝ E)) =>
            (chartAtlasPOU I M α : M → ℝ)
              ((extChartAt I α).symm
                ((toEuclidean (E := E)).symm y)))
          (chartTargetEuclid (I := I) (M := M) α) := by
      have hPOU_cont :
          Continuous fun x : M => (chartAtlasPOU I M α : M → ℝ) x :=
        hPOU_smooth.continuous
      have hSymmCont : ContinuousOn ((extChartAt I α).symm)
          (extChartAt I α).target :=
        continuousOn_extChartAt_symm α
      have h_toEucl_cont : Continuous
          ((toEuclidean (E := E)).symm : _ → _) :=
        (toEuclidean (E := E)).symm.continuous
      have h_inner : ContinuousOn
          (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
            (extChartAt I α).symm ((toEuclidean (E := E)).symm y))
          (chartTargetEuclid (I := I) (M := M) α) := by
        refine hSymmCont.comp h_toEucl_cont.continuousOn ?_
        intro y hy
        unfold chartTargetEuclid at hy
        obtain ⟨z, hz_target, hz_eq⟩ := hy
        rw [← hz_eq]
        change (toEuclidean (E := E)).symm
            ((toEuclidean (E := E)) z) ∈ (extChartAt I α).target
        rw [(toEuclidean (E := E)).symm_apply_apply]
        exact hz_target
      exact hPOU_cont.comp_continuousOn' h_inner
    have h_iter_contOn : ContinuousOn
        (iteratedFDeriv ℝ j
          (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx
            ∘ (extChartAt I α).symm
            ∘ (toEuclidean (E := E)).symm))
        (chartTargetEuclid (I := I) (M := M) α) := by
      have h_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
        chartTargetEuclid_isOpen (I := I) (M := M) α
      have h_cdOn :
          ContDiffOn ℝ ∞
            (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx
              ∘ (extChartAt I α).symm
              ∘ (toEuclidean (E := E)).symm)
            (chartTargetEuclid (I := I) (M := M) α) :=
        tensorChartComponentRaw_euclidPull_contDiffOn
          (I := I) (M := M) g r s T α Idx Jdx
      intro y hy
      have h_cd : ContDiffAt ℝ ∞
          (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx
            ∘ (extChartAt I α).symm
            ∘ (toEuclidean (E := E)).symm) y :=
        h_cdOn.contDiffAt (h_open.mem_nhds hy)
      have h_cont_iter : ContinuousAt
          (iteratedFDeriv ℝ j
            (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx
              ∘ (extChartAt I α).symm
              ∘ (toEuclidean (E := E)).symm)) y :=
        h_cd.continuousAt_iteratedFDeriv (k := j) (by exact_mod_cast le_top)
      exact h_cont_iter.continuousWithinAt
    have h_eval_contOn : ContinuousOn
        (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
          (iteratedFDeriv ℝ j
              (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx
                ∘ (extChartAt I α).symm
                ∘ (toEuclidean (E := E)).symm)
              y)
            (fun i => EuclideanSpace.basisFun
              (Fin (Module.finrank ℝ E)) ℝ (basisIdx i)))
        (chartTargetEuclid (I := I) (M := M) α) := by
      have h_apply : Continuous
          fun A : ContinuousMultilinearMap ℝ
              (fun _ : Fin j => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ℝ =>
            A (fun i => EuclideanSpace.basisFun
              (Fin (Module.finrank ℝ E)) ℝ (basisIdx i)) :=
        continuous_eval_const _
      exact h_apply.comp_continuousOn h_iter_contOn
    have h_abs_sq_contOn : ContinuousOn
        (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
          |(iteratedFDeriv ℝ j
                (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx
                  ∘ (extChartAt I α).symm
                  ∘ (toEuclidean (E := E)).symm)
                y)
              (fun i => EuclideanSpace.basisFun
                (Fin (Module.finrank ℝ E)) ℝ (basisIdx i))| ^ 2)
        (chartTargetEuclid (I := I) (M := M) α) := by
      have h_abs : ContinuousOn
          (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
            |(iteratedFDeriv ℝ j
                  (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx
                    ∘ (extChartAt I α).symm
                    ∘ (toEuclidean (E := E)).symm)
                  y)
                (fun i => EuclideanSpace.basisFun
                  (Fin (Module.finrank ℝ E)) ℝ (basisIdx i))|)
          (chartTargetEuclid (I := I) (M := M) α) :=
        h_eval_contOn.abs
      exact h_abs.pow 2
    exact hPOU_pull_cont.mul h_abs_sq_contOn
  have hψ_contOn_K : ContinuousOn ψ K := hψ_contOn.mono hK_sub
  have hψ_bdd : ∃ M : ℝ, ∀ y ∈ K, ψ y ≤ M := by
    obtain ⟨M, hM⟩ := (hK_compact.image_of_continuousOn hψ_contOn_K).bddAbove
    refine ⟨M, fun y hy => ?_⟩
    exact hM ⟨y, hy, rfl⟩
  obtain ⟨B, hB⟩ := hψ_bdd
  refine MeasureTheory.setLIntegral_lt_top_of_le_nnreal hK_vol.ne ?_
  refine ⟨B.toNNReal, fun y hy => ?_⟩
  rw [hf_def]
  refine ENNReal.ofReal_le_of_le_toReal ?_
  change ψ y ≤ (B.toNNReal : ℝ≥0∞).toReal
  rw [ENNReal.coe_toReal, Real.coe_toNNReal']
  exact (hB y hy).trans (le_max_left _ _)

omit [NeZero (Module.finrank ℝ E)] in
private lemma tensorPouSobolevHsNorm_ne_top
    (g : SmoothRiemannianMetric I M) {r s : ℕ}
    (k : ℕ) (T : SmoothCcTensor g r s) :
    tensorPouSobolevHsNorm (I := I) (M := M) g k T ≠ ⊤ := by
  classical
  suffices h : tensorPouSobolevHsNorm (I := I) (M := M) g k T < ⊤ from h.ne
  rw [tensorPouSobolevHsNorm_eq]
  refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
  have htsum_eq :
      (∑' α : M,
        ∑ IJ : (Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin s → Fin (Module.finrank ℝ E)),
          ∑ j ∈ Finset.range (2 * k + 1),
            ∑ basisIdx : Fin j → Fin (Module.finrank ℝ E),
              ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
                ENNReal.ofReal
                  (((chartAtlasPOU I M α : M → ℝ)
                      ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
                    |(iteratedFDeriv ℝ j
                          (tensorChartComponentRaw (I := I) (M := M) g r s T α
                              IJ.1 IJ.2
                            ∘ (extChartAt I α).symm
                            ∘ (toEuclidean (E := E)).symm)
                          y)
                        (fun i => EuclideanSpace.basisFun
                          (Fin (Module.finrank ℝ E)) ℝ (basisIdx i))| ^ 2)
                ∂(volume :
                  Measure (EuclideanSpace ℝ
                    (Fin (Module.finrank ℝ E))))) =
      ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        ∑ IJ : (Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin s → Fin (Module.finrank ℝ E)),
          ∑ j ∈ Finset.range (2 * k + 1),
            ∑ basisIdx : Fin j → Fin (Module.finrank ℝ E),
              ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
                ENNReal.ofReal
                  (((chartAtlasPOU I M α : M → ℝ)
                      ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
                    |(iteratedFDeriv ℝ j
                          (tensorChartComponentRaw (I := I) (M := M) g r s T α
                              IJ.1 IJ.2
                            ∘ (extChartAt I α).symm
                            ∘ (toEuclidean (E := E)).symm)
                          y)
                        (fun i => EuclideanSpace.basisFun
                          (Fin (Module.finrank ℝ E)) ℝ (basisIdx i))| ^ 2)
                ∂(volume :
                  Measure (EuclideanSpace ℝ
                    (Fin (Module.finrank ℝ E)))) := by
    refine tsum_eq_sum ?_
    intro α hα
    have hPOU_zero : ∀ x : M, (chartAtlasPOU I M α : M → ℝ) x = 0 :=
      fun x => chartAtlasPOU_weight_zero_of_notMem (I := I) (M := M) hα x
    refine Finset.sum_eq_zero ?_
    intro IJ _
    refine Finset.sum_eq_zero ?_
    intro j _
    refine Finset.sum_eq_zero ?_
    intro basisIdx _
    have h_integrand_zero :
        ∀ y ∈ chartTargetEuclid (I := I) (M := M) α,
          ENNReal.ofReal
            (((chartAtlasPOU I M α : M → ℝ)
                ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
              |(iteratedFDeriv ℝ j
                    (tensorChartComponentRaw (I := I) (M := M) g r s T α
                        IJ.1 IJ.2
                      ∘ (extChartAt I α).symm
                      ∘ (toEuclidean (E := E)).symm)
                    y)
                  (fun i => EuclideanSpace.basisFun
                    (Fin (Module.finrank ℝ E)) ℝ (basisIdx i))| ^ 2) = 0 := by
      intro y _
      rw [hPOU_zero, zero_mul, ENNReal.ofReal_zero]
    rw [MeasureTheory.setLIntegral_congr_fun
      (chartTargetEuclid_isOpen (I := I) (M := M) α).measurableSet
      h_integrand_zero]
    simp
  rw [htsum_eq]
  refine (ENNReal.sum_lt_top.mpr ?_).ne
  intro α _
  refine ENNReal.sum_lt_top.mpr ?_
  intro IJ _
  refine ENNReal.sum_lt_top.mpr ?_
  intro j _
  refine ENNReal.sum_lt_top.mpr ?_
  intro basisIdx _
  exact tensorPouSobolevHsNorm_inner_integral_lt_top
    (I := I) (M := M) g r s T α IJ.1 IJ.2 j basisIdx


omit [NeZero (Module.finrank ℝ E)] in
lemma smoothInclusionHsSuccLin_norm_le
    (g : SmoothRiemannianMetric I M) (r s k : ℕ)
    (S : SmoothCcTensorHs g r s (k + 1)) :
    ‖smoothInclusionHsSuccLin (I := I) (M := M) g r s k S‖ ≤ 1 * ‖S‖ := by
  rw [one_mul]
  set T : SmoothCcTensor g r s := S.toCcTensor
  have h_inclusion :
      smoothInclusionHsSuccLin (I := I) (M := M) g r s k S =
        (⟨T⟩ : SmoothCcTensorHs g r s k) := rfl
  rw [h_inclusion]
  have h_lhs_coe :
      ‖(⟨T⟩ : SmoothCcTensorHs g r s k)‖ =
        ‖((⟨T⟩ : SmoothCcTensorHs g r s k) :
          UniformSpace.Completion (SmoothCcTensorHs g r s k))‖ :=
    (UniformSpace.Completion.norm_coe (⟨T⟩ : SmoothCcTensorHs g r s k)).symm
  have h_lhs_eq :
      ‖((⟨T⟩ : SmoothCcTensorHs g r s k) :
        UniformSpace.Completion (SmoothCcTensorHs g r s k))‖ =
      (tensorPouSobolevHsNorm (I := I) (M := M) g k T).toReal := by
    change ‖SmoothCcTensor.toHs (g := g) (r := r) (s := s) k T‖ =
        (tensorPouSobolevHsNorm (I := I) (M := M) g k T).toReal
    exact tensorPouSobolevHilbert_norm_eq (I := I) (M := M) g k T
  have h_rhs_coe :
      ‖S‖ = ‖((⟨T⟩ : SmoothCcTensorHs g r s (k + 1)) :
        UniformSpace.Completion (SmoothCcTensorHs g r s (k + 1)))‖ := by
    have hS : S = (⟨T⟩ : SmoothCcTensorHs g r s (k + 1)) := by
      cases S; rfl
    calc ‖S‖
        = ‖(⟨T⟩ : SmoothCcTensorHs g r s (k + 1))‖ := by rw [hS]
      _ = ‖((⟨T⟩ : SmoothCcTensorHs g r s (k + 1)) :
            UniformSpace.Completion (SmoothCcTensorHs g r s (k + 1)))‖ :=
          (UniformSpace.Completion.norm_coe
            (⟨T⟩ : SmoothCcTensorHs g r s (k + 1))).symm
  have h_rhs_eq :
      ‖((⟨T⟩ : SmoothCcTensorHs g r s (k + 1)) :
        UniformSpace.Completion (SmoothCcTensorHs g r s (k + 1)))‖ =
      (tensorPouSobolevHsNorm (I := I) (M := M) g (k + 1) T).toReal := by
    change ‖SmoothCcTensor.toHs (g := g) (r := r) (s := s) (k + 1) T‖ =
        (tensorPouSobolevHsNorm (I := I) (M := M) g (k + 1) T).toReal
    exact tensorPouSobolevHilbert_norm_eq (I := I) (M := M) g (k + 1) T
  rw [h_lhs_coe, h_lhs_eq, h_rhs_coe, h_rhs_eq]
  exact ENNReal.toReal_mono
    (tensorPouSobolevHsNorm_ne_top (I := I) (M := M) g (k + 1) T)
    (tensorPouSobolevHsNorm_le_succ (I := I) (M := M) g k T)


noncomputable def smoothInclusionHsSucc
    (g : SmoothRiemannianMetric I M) (r s k : ℕ) :
    SmoothCcTensorHs g r s (k + 1) →L[ℝ] SmoothCcTensorHs g r s k :=
  (smoothInclusionHsSuccLin (I := I) (M := M) g r s k).mkContinuous 1
    (fun S => smoothInclusionHsSuccLin_norm_le (I := I) (M := M) g r s k S)


noncomputable def smoothInclusionHsSuccToHkCompl
    (g : SmoothRiemannianMetric I M) (r s k : ℕ) :
    SmoothCcTensorHs g r s (k + 1) →L[ℝ]
      TensorPouSobolevHilbert g r s k :=
  (UniformSpace.Completion.toComplL :
    SmoothCcTensorHs g r s k →L[ℝ] TensorPouSobolevHilbert g r s k).comp
    (smoothInclusionHsSucc (I := I) (M := M) g r s k)


noncomputable def inclusionHkSucc
    (g : SmoothRiemannianMetric I M) (r s k : ℕ) :
    TensorPouSobolevHilbert g r s (k + 1) →L[ℝ]
      TensorPouSobolevHilbert g r s k :=
  ContinuousLinearMap.extend
    (smoothInclusionHsSuccToHkCompl (I := I) (M := M) g r s k)
    (UniformSpace.Completion.toComplL :
      SmoothCcTensorHs g r s (k + 1) →L[ℝ]
        TensorPouSobolevHilbert g r s (k + 1))


omit [NeZero (Module.finrank ℝ E)] in
theorem inclusionHk_succ_opNorm_le_one
    (g : SmoothRiemannianMetric I M) (r s k : ℕ) :
    ‖inclusionHkSucc (I := I) (M := M) g r s k‖ ≤ 1 := by
  have h_dense :
      DenseRange
        (UniformSpace.Completion.toComplL :
          SmoothCcTensorHs g r s (k + 1) →L[ℝ]
            TensorPouSobolevHilbert g r s (k + 1)) := by
    rw [show (UniformSpace.Completion.toComplL :
          SmoothCcTensorHs g r s (k + 1) → TensorPouSobolevHilbert g r s (k + 1)) =
        ((↑) : SmoothCcTensorHs g r s (k + 1) →
          UniformSpace.Completion (SmoothCcTensorHs g r s (k + 1))) from
        UniformSpace.Completion.coe_toComplL]
    exact UniformSpace.Completion.denseRange_coe
  have h_to_hk_compl_norm :
      ‖smoothInclusionHsSuccToHkCompl (I := I) (M := M) g r s k‖ ≤ 1 := by
    unfold smoothInclusionHsSuccToHkCompl
    have h_toCompl :
        ‖(UniformSpace.Completion.toComplL :
          SmoothCcTensorHs g r s k →L[ℝ] TensorPouSobolevHilbert g r s k)‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => ?_)
      rw [one_mul]
      change ‖((x : UniformSpace.Completion (SmoothCcTensorHs g r s k)))‖ ≤ ‖x‖
      rw [UniformSpace.Completion.norm_coe]
    have h_smooth_succ :
        ‖smoothInclusionHsSucc (I := I) (M := M) g r s k‖ ≤ 1 := by
      exact (smoothInclusionHsSuccLin (I := I) (M := M) g r s k).mkContinuous_norm_le
        zero_le_one
        (fun S => smoothInclusionHsSuccLin_norm_le (I := I) (M := M) g r s k S)
    calc ‖(UniformSpace.Completion.toComplL :
            SmoothCcTensorHs g r s k →L[ℝ] TensorPouSobolevHilbert g r s k).comp
              (smoothInclusionHsSucc (I := I) (M := M) g r s k)‖
        ≤ ‖(UniformSpace.Completion.toComplL :
              SmoothCcTensorHs g r s k →L[ℝ] TensorPouSobolevHilbert g r s k)‖ *
          ‖smoothInclusionHsSucc (I := I) (M := M) g r s k‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * 1 := mul_le_mul h_toCompl h_smooth_succ (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have h_ext_bound' :
      ‖inclusionHkSucc (I := I) (M := M) g r s k‖ ≤
        ‖smoothInclusionHsSuccToHkCompl (I := I) (M := M) g r s k‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) ?_
    intro x
    refine UniformSpace.Completion.induction_on (p := fun x =>
        ‖inclusionHkSucc (I := I) (M := M) g r s k x‖ ≤
          ‖smoothInclusionHsSuccToHkCompl (I := I) (M := M) g r s k‖ * ‖x‖) x
      ?_ ?_
    · exact isClosed_le (by fun_prop) (by fun_prop)
    · intro w
      have h_inc_eq :
          inclusionHkSucc (I := I) (M := M) g r s k
              ((w : UniformSpace.Completion (SmoothCcTensorHs g r s (k + 1)))) =
            smoothInclusionHsSuccToHkCompl (I := I) (M := M) g r s k w := by
        change inclusionHkSucc (I := I) (M := M) g r s k
            ((UniformSpace.Completion.toComplL :
              SmoothCcTensorHs g r s (k + 1) →L[ℝ]
                TensorPouSobolevHilbert g r s (k + 1)) w) =
          smoothInclusionHsSuccToHkCompl (I := I) (M := M) g r s k w
        unfold inclusionHkSucc
        exact ContinuousLinearMap.extend_eq _
          (e := UniformSpace.Completion.toComplL)
          h_dense
          (by
            rw [show (UniformSpace.Completion.toComplL :
                  SmoothCcTensorHs g r s (k + 1) →
                    TensorPouSobolevHilbert g r s (k + 1)) =
                ((↑) : SmoothCcTensorHs g r s (k + 1) →
                  UniformSpace.Completion (SmoothCcTensorHs g r s (k + 1))) from
                UniformSpace.Completion.coe_toComplL]
            exact UniformSpace.Completion.isUniformInducing_coe
              (SmoothCcTensorHs g r s (k + 1))) w
      rw [h_inc_eq]
      calc ‖smoothInclusionHsSuccToHkCompl (I := I) (M := M) g r s k w‖
          ≤ ‖smoothInclusionHsSuccToHkCompl (I := I) (M := M) g r s k‖ * ‖w‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖smoothInclusionHsSuccToHkCompl (I := I) (M := M) g r s k‖ *
            ‖((w : UniformSpace.Completion (SmoothCcTensorHs g r s (k + 1))))‖ := by
            rw [UniformSpace.Completion.norm_coe]
  linarith

end IntrinsicSobolev
end Sobolev
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/TensorHilbert/Hilbert/Inclusion.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/HebeyBlock/NablaTensor/NablaTensorFormula.lean ======
section

open DifferentialGeometry.Analysis.Sobolev.IntrinsicSobolev.SmoothCcTensorHs
open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Connection
namespace DifferentialGeometry.Analysis.Sobolev.HebeyBlock

open Bundle
open MeasureTheory
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Sobolev.Tensor
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2
open scoped Manifold ContDiff BigOperators ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem nabla_equals_partial_plus_christoffel_on_tensors
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (α : M) (T : Π b : M, TensorRSSpace r s I b)
    (X : Π b : M, TangentSpace I b) (b : M) :
    chartTensorRSCovariantDerivative (I := I) r s g α T X b =
      tensorRSIntrinsicChartCLM (I := I) r s α T b (X b)
        + (∑ k : Fin r,
            chartTensorRSInputSlotCorrection (I := I) r s g α T X b k)
        - (∑ l : Fin s,
            chartTensorRSOutputSlotCorrection (I := I) r s g α T X b l) :=
  chartTensorRSCovariantDerivative_def (I := I) r s g α T X b

omit [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma nabla_tensor_toEucl_symm_preimage_target (α : M) :
    ((toEuclidean (E := E)).symm) ⁻¹' (extChartAt I α).target =
      chartTargetEuclid (I := I) (M := M) α := by
  ext y
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · refine ⟨(toEuclidean (E := E)).symm y, hy, ?_⟩
    exact (toEuclidean (E := E)).apply_symm_apply y
  · rcases hy with ⟨z, hz_target, hz_eq⟩
    have h_eq : (toEuclidean (E := E)).symm y = z := by
      rw [← hz_eq]; exact (toEuclidean (E := E)).symm_apply_apply z
    rw [Set.mem_preimage, h_eq]; exact hz_target

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma nabla_tensor_raw_pull_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx
        ∘ (extChartAt I α).symm
        ∘ (toEuclidean (E := E)).symm)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have h_raw_smoothOn : ContMDiffOn I (𝓘(ℝ, ℝ)) ∞
      (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx)
      ((chartAt H α).source) :=
    tensorChartComponentRaw_contMDiffOn_chart_source
      (I := I) (M := M) g r s T α Idx Jdx
  have h_raw_pull_contDiffOn :
      ContDiffOn ℝ ∞
        (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx
          ∘ (extChartAt I α).symm)
        (extChartAt I α).target := by
    have h_extSymm : ContMDiffOn 𝓘(ℝ, E) I ∞
        ((extChartAt I α).symm : E → M) (extChartAt I α).target :=
      contMDiffOn_extChartAt_symm α
    have h_comp_mdiff : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, ℝ)) ∞
        (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx
          ∘ (extChartAt I α).symm)
        (extChartAt I α).target := by
      refine h_raw_smoothOn.comp h_extSymm ?_
      intro y hy
      change (extChartAt I α).symm y ∈ (chartAt H α).source
      rw [← extChartAt_source (I := I)]
      exact (extChartAt I α).map_target hy
    exact h_comp_mdiff.contDiffOn
  have h_toEucl_symm_smooth :
      ContDiff ℝ ∞ ((toEuclidean (E := E)).symm) :=
    ContinuousLinearEquiv.contDiff _
  have h_maps : Set.MapsTo ((toEuclidean (E := E)).symm)
      (chartTargetEuclid (I := I) (M := M) α)
      (extChartAt I α).target := by
    intro y hy
    rcases hy with ⟨z, hz_target, hz_eq⟩
    have h_eq : (toEuclidean (E := E)).symm y = z := by
      rw [← hz_eq]; exact (toEuclidean (E := E)).symm_apply_apply z
    rw [h_eq]; exact hz_target
  exact h_raw_pull_contDiffOn.comp
    h_toEucl_symm_smooth.contDiffOn h_maps

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
private lemma nabla_tensor_iteratedFDeriv_chain_rule
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (j : ℕ) {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    iteratedFDeriv ℝ j
        (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx
          ∘ (extChartAt I α).symm
          ∘ (toEuclidean (E := E)).symm) y =
      (iteratedFDeriv ℝ j
          (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx
            ∘ (extChartAt I α).symm)
          ((toEuclidean (E := E)).symm y)).compContinuousLinearMap
        (fun _ : Fin j => ((toEuclidean (E := E)).symm
          : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E)) := by
  classical
  set f : E → ℝ :=
    tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx
      ∘ (extChartAt I α).symm with hf_def
  set L : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃L[ℝ] E :=
    (toEuclidean (E := E)).symm with hL_def
  have hpre : L ⁻¹' (extChartAt I α).target =
      chartTargetEuclid (I := I) (M := M) α :=
    nabla_tensor_toEucl_symm_preimage_target α
  have hLy : L y ∈ (extChartAt I α).target := by
    rw [← hpre] at hy; exact hy
  have hOpenT : IsOpen (extChartAt I α).target :=
    isOpen_extChartAt_target (I := I) α
  have hOpenCT : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  have hUniqT : UniqueDiffOn ℝ (extChartAt I α).target :=
    hOpenT.uniqueDiffOn
  have h_chain : iteratedFDerivWithin ℝ j (f ∘ L)
      (L ⁻¹' (extChartAt I α).target) y =
      ContinuousMultilinearMap.compContinuousLinearMap
        (iteratedFDerivWithin ℝ j f (extChartAt I α).target (L y))
        (fun _ : Fin j => (L : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E)) :=
    ContinuousLinearEquiv.iteratedFDerivWithin_comp_right
      (g := L) (f := f) hUniqT hLy j
  have h_swap_left :
      iteratedFDerivWithin ℝ j (f ∘ L)
          (L ⁻¹' (extChartAt I α).target) y =
        iteratedFDeriv ℝ j (f ∘ L) y := by
    rw [hpre]
    exact iteratedFDerivWithin_of_isOpen j hOpenCT hy
  have h_swap_right :
      iteratedFDerivWithin ℝ j f (extChartAt I α).target (L y) =
        iteratedFDeriv ℝ j f (L y) :=
    iteratedFDerivWithin_of_isOpen j hOpenT hLy
  rw [h_swap_left, h_swap_right] at h_chain
  exact h_chain

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
private lemma basis_sum_sq_le_opNorm_sq_E
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (j : ℕ) {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    ∑ basisIdx : Fin j → Fin (Module.finrank ℝ E),
      |(iteratedFDeriv ℝ j
            (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx
              ∘ (extChartAt I α).symm
              ∘ (toEuclidean (E := E)).symm) y)
          (fun i => EuclideanSpace.basisFun
            (Fin (Module.finrank ℝ E)) ℝ (basisIdx i))| ^ 2 ≤
      ((Module.finrank ℝ E : ℝ) ^ j) *
        (‖((toEuclidean (E := E)).symm :
            EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E)‖ ^ (2 * j)) *
        ‖iteratedFDeriv ℝ j
            (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx
              ∘ (extChartAt I α).symm)
            ((toEuclidean (E := E)).symm y)‖ ^ 2 := by
  classical
  set Lsymm : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E :=
    ((toEuclidean (E := E)).symm
      : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E) with hLsymm_def
  set A : ContinuousMultilinearMap ℝ
      (fun _ : Fin j => E) ℝ :=
    iteratedFDeriv ℝ j
        (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx
          ∘ (extChartAt I α).symm)
        ((toEuclidean (E := E)).symm y) with hA_def
  set B : ContinuousMultilinearMap ℝ
      (fun _ : Fin j => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ℝ :=
    iteratedFDeriv ℝ j
        (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx
          ∘ (extChartAt I α).symm
          ∘ (toEuclidean (E := E)).symm) y with hB_def
  have hBeq : B =
      A.compContinuousLinearMap (fun _ : Fin j => Lsymm) := by
    rw [hB_def, hA_def, hLsymm_def]
    exact nabla_tensor_iteratedFDeriv_chain_rule
      (I := I) (M := M) g r s T α Idx Jdx j hy
  have hLsymm_nonneg : 0 ≤ ‖Lsymm‖ := norm_nonneg _
  have hB_norm_le : ‖B‖ ≤ ‖A‖ * (‖Lsymm‖ ^ j) := by
    calc ‖B‖
        = ‖A.compContinuousLinearMap (fun _ : Fin j => Lsymm)‖ := by rw [hBeq]
      _ ≤ ‖A‖ * ∏ _ : Fin j, ‖Lsymm‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ = ‖A‖ * (‖Lsymm‖ ^ j) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hAnn : 0 ≤ ‖A‖ := norm_nonneg _
  have hBnn : 0 ≤ ‖B‖ := norm_nonneg _
  have hB_sq_le : ‖B‖ ^ 2 ≤ (‖A‖ ^ 2) * (‖Lsymm‖ ^ (2 * j)) := by
    have h1 : ‖B‖ ^ 2 ≤ (‖A‖ * (‖Lsymm‖ ^ j)) ^ 2 :=
      pow_le_pow_left₀ hBnn hB_norm_le 2
    have h2 : (‖A‖ * (‖Lsymm‖ ^ j)) ^ 2 =
        (‖A‖ ^ 2) * (‖Lsymm‖ ^ (2 * j)) := by
      rw [mul_pow]
      congr 1
      rw [← pow_mul, mul_comm j 2]
    rw [h2] at h1
    exact h1
  have h_per_basis : ∀ (basisIdx : Fin j → Fin (Module.finrank ℝ E)),
      |B (fun i => EuclideanSpace.basisFun
          (Fin (Module.finrank ℝ E)) ℝ (basisIdx i))| ^ 2 ≤ ‖B‖ ^ 2 := by
    intro basisIdx
    have h_abs_eq :
        |B (fun i => EuclideanSpace.basisFun
            (Fin (Module.finrank ℝ E)) ℝ (basisIdx i))| =
        ‖B (fun i => EuclideanSpace.basisFun
            (Fin (Module.finrank ℝ E)) ℝ (basisIdx i))‖ :=
      (Real.norm_eq_abs _).symm
    have h_opNorm : ‖B (fun i => EuclideanSpace.basisFun
            (Fin (Module.finrank ℝ E)) ℝ (basisIdx i))‖ ≤
        ‖B‖ * ∏ i : Fin j, ‖EuclideanSpace.basisFun
          (Fin (Module.finrank ℝ E)) ℝ (basisIdx i)‖ :=
      B.le_opNorm _
    have h_prod_one : ∏ i : Fin j, ‖EuclideanSpace.basisFun
          (Fin (Module.finrank ℝ E)) ℝ (basisIdx i)‖ = 1 := by
      refine Finset.prod_eq_one ?_
      intro i _
      exact OrthonormalBasis.norm_eq_one _ _
    rw [h_prod_one, mul_one] at h_opNorm
    have h_apply_nn : 0 ≤ ‖B (fun i => EuclideanSpace.basisFun
          (Fin (Module.finrank ℝ E)) ℝ (basisIdx i))‖ := norm_nonneg _
    rw [h_abs_eq]
    have := pow_le_pow_left₀ h_apply_nn h_opNorm 2
    exact this
  have h_card : (Finset.univ :
      Finset (Fin j → Fin (Module.finrank ℝ E))).card =
      (Module.finrank ℝ E) ^ j := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have h_sum_le : ∑ basisIdx : Fin j → Fin (Module.finrank ℝ E),
      |B (fun i => EuclideanSpace.basisFun
          (Fin (Module.finrank ℝ E)) ℝ (basisIdx i))| ^ 2 ≤
        ((Finset.univ : Finset (Fin j → Fin (Module.finrank ℝ E))).card : ℝ) *
          ‖B‖ ^ 2 := by
    have h_le_const :
        ∑ basisIdx : Fin j → Fin (Module.finrank ℝ E),
          |B (fun i => EuclideanSpace.basisFun
              (Fin (Module.finrank ℝ E)) ℝ (basisIdx i))| ^ 2 ≤
        ∑ _ : Fin j → Fin (Module.finrank ℝ E), ‖B‖ ^ 2 :=
      Finset.sum_le_sum (fun basisIdx _ => h_per_basis basisIdx)
    rw [Finset.sum_const, nsmul_eq_mul] at h_le_const
    exact h_le_const
  rw [h_card] at h_sum_le
  have hnj_nn : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) ^ j := by
    positivity
  have h_combine : ((Module.finrank ℝ E : ℝ) ^ j) * ‖B‖ ^ 2 ≤
      ((Module.finrank ℝ E : ℝ) ^ j) *
        ((‖A‖ ^ 2) * (‖Lsymm‖ ^ (2 * j))) :=
    mul_le_mul_of_nonneg_left hB_sq_le hnj_nn
  have h_cast : ((Finset.univ :
      Finset (Fin j → Fin (Module.finrank ℝ E))).card : ℝ) =
      ((Module.finrank ℝ E) ^ j : ℝ) := by
    rw [h_card]; push_cast; rfl
  calc ∑ basisIdx : Fin j → Fin (Module.finrank ℝ E),
        |B (fun i => EuclideanSpace.basisFun
            (Fin (Module.finrank ℝ E)) ℝ (basisIdx i))| ^ 2
      ≤ (((Module.finrank ℝ E) ^ j : ℕ) : ℝ) * ‖B‖ ^ 2 := by
        exact_mod_cast h_sum_le
    _ = ((Module.finrank ℝ E : ℝ) ^ j) * ‖B‖ ^ 2 := by push_cast; rfl
    _ ≤ ((Module.finrank ℝ E : ℝ) ^ j) *
          ((‖A‖ ^ 2) * (‖Lsymm‖ ^ (2 * j))) := h_combine
    _ = ((Module.finrank ℝ E : ℝ) ^ j) *
          (‖Lsymm‖ ^ (2 * j)) * ‖A‖ ^ 2 := by ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
private lemma nabla_tensor_pouPull_contOn (α : M) :
    ContinuousOn
      (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        (chartAtlasPOU I M α : M → ℝ)
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))
      (chartTargetEuclid (I := I) (M := M) α) := by
  have hPOU_cont : Continuous fun x : M => (chartAtlasPOU I M α : M → ℝ) x :=
    ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯).contMDiff).continuous
  have hSymmCont : ContinuousOn ((extChartAt I α).symm)
      (extChartAt I α).target :=
    continuousOn_extChartAt_symm α
  have h_toEucl_cont : Continuous
      ((toEuclidean (E := E)).symm : _ → _) :=
    (toEuclidean (E := E)).symm.continuous
  have h_inner : ContinuousOn
      (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        (extChartAt I α).symm ((toEuclidean (E := E)).symm y))
      (chartTargetEuclid (I := I) (M := M) α) := by
    refine hSymmCont.comp h_toEucl_cont.continuousOn ?_
    intro y hy
    rcases hy with ⟨z, hz_target, hz_eq⟩
    rw [← hz_eq]
    change (toEuclidean (E := E)).symm
        ((toEuclidean (E := E)) z) ∈ (extChartAt I α).target
    rw [(toEuclidean (E := E)).symm_apply_apply]
    exact hz_target
  exact hPOU_cont.comp_continuousOn' h_inner

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
private lemma per_alpha_j_basis_integral_bound
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (j : ℕ) (CE : ℝ)
    (hCE : ((Module.finrank ℝ E : ℝ) ^ j) *
        (‖((toEuclidean (E := E)).symm :
            EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E)‖ ^ (2 * j))
            ≤ CE)
    (hCE_nn : 0 ≤ CE) :
    ∑ basisIdx : Fin j → Fin (Module.finrank ℝ E),
      ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
        ENNReal.ofReal
          (((chartAtlasPOU I M α : M → ℝ)
              ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
            |(iteratedFDeriv ℝ j
                  (tensorChartComponentRaw (I := I) (M := M) g r s T α
                      Idx Jdx
                    ∘ (extChartAt I α).symm
                    ∘ (toEuclidean (E := E)).symm)
                  y)
                (fun i => EuclideanSpace.basisFun
                  (Fin (Module.finrank ℝ E)) ℝ (basisIdx i))| ^ 2)
        ∂(volume :
          Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) ≤
      ENNReal.ofReal CE *
        ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
          ENNReal.ofReal
            (((chartAtlasPOU I M α : M → ℝ)
                ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
              ‖iteratedFDeriv ℝ j
                  (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx
                    ∘ (extChartAt I α).symm)
                  ((toEuclidean (E := E)).symm y)‖ ^ 2)
          ∂(volume :
            Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) := by
  classical
  have h_pt : ∀ y ∈ chartTargetEuclid (I := I) (M := M) α,
      ∑ basisIdx : Fin j → Fin (Module.finrank ℝ E),
        ENNReal.ofReal
          (((chartAtlasPOU I M α : M → ℝ)
              ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
            |(iteratedFDeriv ℝ j
                  (tensorChartComponentRaw (I := I) (M := M) g r s T α
                      Idx Jdx
                    ∘ (extChartAt I α).symm
                    ∘ (toEuclidean (E := E)).symm)
                  y)
                (fun i => EuclideanSpace.basisFun
                  (Fin (Module.finrank ℝ E)) ℝ (basisIdx i))| ^ 2) ≤
        ENNReal.ofReal CE *
          ENNReal.ofReal
            (((chartAtlasPOU I M α : M → ℝ)
                ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
              ‖iteratedFDeriv ℝ j
                  (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx
                    ∘ (extChartAt I α).symm)
                  ((toEuclidean (E := E)).symm y)‖ ^ 2) := by
    intro y hy
    set ρ : ℝ := (chartAtlasPOU I M α : M → ℝ)
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) with hρ_def
    have hρ_nn : 0 ≤ ρ := (chartAtlasPOU I M).nonneg α _
    set Asq : ℝ := ‖iteratedFDeriv ℝ j
        (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx
          ∘ (extChartAt I α).symm)
        ((toEuclidean (E := E)).symm y)‖ ^ 2 with hAsq_def
    have hAsq_nn : 0 ≤ Asq := sq_nonneg _
    have h_per_term_nn : ∀ basisIdx : Fin j → Fin (Module.finrank ℝ E),
        0 ≤ ρ *
          |(iteratedFDeriv ℝ j
                (tensorChartComponentRaw (I := I) (M := M) g r s T α
                    Idx Jdx
                  ∘ (extChartAt I α).symm
                  ∘ (toEuclidean (E := E)).symm) y)
              (fun i => EuclideanSpace.basisFun
                (Fin (Module.finrank ℝ E)) ℝ (basisIdx i))| ^ 2 :=
      fun _ => mul_nonneg hρ_nn (sq_nonneg _)
    have h_sum_ofReal :
        ∑ basisIdx : Fin j → Fin (Module.finrank ℝ E),
          ENNReal.ofReal
            (ρ *
              |(iteratedFDeriv ℝ j
                    (tensorChartComponentRaw (I := I) (M := M) g r s T α
                        Idx Jdx
                      ∘ (extChartAt I α).symm
                      ∘ (toEuclidean (E := E)).symm)
                    y)
                  (fun i => EuclideanSpace.basisFun
                    (Fin (Module.finrank ℝ E)) ℝ (basisIdx i))| ^ 2) =
        ENNReal.ofReal
          (∑ basisIdx : Fin j → Fin (Module.finrank ℝ E),
            ρ *
              |(iteratedFDeriv ℝ j
                    (tensorChartComponentRaw (I := I) (M := M) g r s T α
                        Idx Jdx
                      ∘ (extChartAt I α).symm
                      ∘ (toEuclidean (E := E)).symm)
                    y)
                  (fun i => EuclideanSpace.basisFun
                    (Fin (Module.finrank ℝ E)) ℝ (basisIdx i))| ^ 2) :=
      (ENNReal.ofReal_sum_of_nonneg (fun b _ => h_per_term_nn b)).symm
    have h_factor_rho :
        ∑ basisIdx : Fin j → Fin (Module.finrank ℝ E),
          ρ *
            |(iteratedFDeriv ℝ j
                  (tensorChartComponentRaw (I := I) (M := M) g r s T α
                      Idx Jdx
                    ∘ (extChartAt I α).symm
                    ∘ (toEuclidean (E := E)).symm)
                  y)
                (fun i => EuclideanSpace.basisFun
                  (Fin (Module.finrank ℝ E)) ℝ (basisIdx i))| ^ 2 =
        ρ * ∑ basisIdx : Fin j → Fin (Module.finrank ℝ E),
              |(iteratedFDeriv ℝ j
                    (tensorChartComponentRaw (I := I) (M := M) g r s T α
                        Idx Jdx
                      ∘ (extChartAt I α).symm
                      ∘ (toEuclidean (E := E)).symm)
                    y)
                  (fun i => EuclideanSpace.basisFun
                    (Fin (Module.finrank ℝ E)) ℝ (basisIdx i))| ^ 2 :=
      (Finset.mul_sum _ _ _).symm
    have h_basis_bound := basis_sum_sq_le_opNorm_sq_E
      (I := I) (M := M) g r s T α Idx Jdx j hy
    have h_inner_le : ∑ basisIdx : Fin j → Fin (Module.finrank ℝ E),
        |(iteratedFDeriv ℝ j
              (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx
                ∘ (extChartAt I α).symm
                ∘ (toEuclidean (E := E)).symm) y)
            (fun i => EuclideanSpace.basisFun
              (Fin (Module.finrank ℝ E)) ℝ (basisIdx i))| ^ 2 ≤
        CE * Asq := by
      calc ∑ basisIdx : Fin j → Fin (Module.finrank ℝ E),
            |(iteratedFDeriv ℝ j
                  (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx
                    ∘ (extChartAt I α).symm
                    ∘ (toEuclidean (E := E)).symm) y)
                (fun i => EuclideanSpace.basisFun
                  (Fin (Module.finrank ℝ E)) ℝ (basisIdx i))| ^ 2
          ≤ ((Module.finrank ℝ E : ℝ) ^ j) *
              (‖((toEuclidean (E := E)).symm :
                  EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E)‖ ^
                  (2 * j)) * Asq := h_basis_bound
        _ ≤ CE * Asq :=
            mul_le_mul_of_nonneg_right hCE hAsq_nn
    have h_rho_le : ρ * ∑ basisIdx : Fin j → Fin (Module.finrank ℝ E),
          |(iteratedFDeriv ℝ j
                (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx
                  ∘ (extChartAt I α).symm
                  ∘ (toEuclidean (E := E)).symm) y)
              (fun i => EuclideanSpace.basisFun
                (Fin (Module.finrank ℝ E)) ℝ (basisIdx i))| ^ 2 ≤
        ρ * (CE * Asq) :=
      mul_le_mul_of_nonneg_left h_inner_le hρ_nn
    have h_rearr : ρ * (CE * Asq) = CE * (ρ * Asq) := by ring
    have hρAsq_nn : 0 ≤ ρ * Asq := mul_nonneg hρ_nn hAsq_nn
    rw [h_sum_ofReal, h_factor_rho]
    have h_ofReal_le : ENNReal.ofReal (ρ * (CE * Asq)) =
        ENNReal.ofReal CE * ENNReal.ofReal (ρ * Asq) := by
      rw [h_rearr, ENNReal.ofReal_mul hCE_nn]
    calc ENNReal.ofReal (ρ * _)
        ≤ ENNReal.ofReal (ρ * (CE * Asq)) := ENNReal.ofReal_le_ofReal h_rho_le
      _ = ENNReal.ofReal CE * ENNReal.ofReal (ρ * Asq) := h_ofReal_le
  have h_meas_set : MeasurableSet (chartTargetEuclid (I := I) (M := M) α) :=
    (chartTargetEuclid_isOpen (I := I) (M := M) α).measurableSet
  have h_basis_aem : ∀ basisIdx : Fin j → Fin (Module.finrank ℝ E),
      AEMeasurable
        (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
          ENNReal.ofReal
            (((chartAtlasPOU I M α : M → ℝ)
                ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
              |(iteratedFDeriv ℝ j
                    (tensorChartComponentRaw (I := I) (M := M) g r s T α
                        Idx Jdx
                      ∘ (extChartAt I α).symm
                      ∘ (toEuclidean (E := E)).symm)
                    y)
                  (fun i => EuclideanSpace.basisFun
                    (Fin (Module.finrank ℝ E)) ℝ (basisIdx i))| ^ 2))
        ((volume :
          Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).restrict
            (chartTargetEuclid (I := I) (M := M) α)) := by
    intro basisIdx
    have h_pou := nabla_tensor_pouPull_contOn (I := I) (M := M) α
    have h_cdOn := nabla_tensor_raw_pull_contDiffOn
      (I := I) (M := M) g r s T α Idx Jdx
    have h_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
      chartTargetEuclid_isOpen (I := I) (M := M) α
    have h_iter_contOn : ContinuousOn
        (iteratedFDeriv ℝ j
          (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx
            ∘ (extChartAt I α).symm
            ∘ (toEuclidean (E := E)).symm))
        (chartTargetEuclid (I := I) (M := M) α) := by
      intro y hy
      have h_cd : ContDiffAt ℝ ∞
          (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx
            ∘ (extChartAt I α).symm
            ∘ (toEuclidean (E := E)).symm) y :=
        h_cdOn.contDiffAt (h_open.mem_nhds hy)
      exact (h_cd.continuousAt_iteratedFDeriv (k := j)
        (by exact_mod_cast le_top)).continuousWithinAt
    have h_apply : Continuous
        (fun A : ContinuousMultilinearMap ℝ
            (fun _ : Fin j => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ℝ =>
          A (fun i => EuclideanSpace.basisFun
            (Fin (Module.finrank ℝ E)) ℝ (basisIdx i))) :=
      continuous_eval_const _
    have h_eval_contOn := h_apply.comp_continuousOn h_iter_contOn
    have h_full_cont : ContinuousOn
        (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
          ((chartAtlasPOU I M α : M → ℝ)
              ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
            |(iteratedFDeriv ℝ j
                  (tensorChartComponentRaw (I := I) (M := M) g r s T α
                      Idx Jdx
                    ∘ (extChartAt I α).symm
                    ∘ (toEuclidean (E := E)).symm)
                  y)
                (fun i => EuclideanSpace.basisFun
                  (Fin (Module.finrank ℝ E)) ℝ (basisIdx i))| ^ 2)
        (chartTargetEuclid (I := I) (M := M) α) :=
      h_pou.mul (h_eval_contOn.abs.pow 2)
    have h_aesm : AEStronglyMeasurable
        (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
          ((chartAtlasPOU I M α : M → ℝ)
              ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
            |(iteratedFDeriv ℝ j
                  (tensorChartComponentRaw (I := I) (M := M) g r s T α
                      Idx Jdx
                    ∘ (extChartAt I α).symm
                    ∘ (toEuclidean (E := E)).symm)
                  y)
                (fun i => EuclideanSpace.basisFun
                  (Fin (Module.finrank ℝ E)) ℝ (basisIdx i))| ^ 2)
        ((volume :
          Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).restrict
            (chartTargetEuclid (I := I) (M := M) α)) :=
      h_full_cont.aestronglyMeasurable h_meas_set
    exact ENNReal.measurable_ofReal.comp_aemeasurable h_aesm.aemeasurable
  have h_swap_sum :
      (∑ basisIdx : Fin j → Fin (Module.finrank ℝ E),
        ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
          ENNReal.ofReal
            (((chartAtlasPOU I M α : M → ℝ)
                ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
              |(iteratedFDeriv ℝ j
                    (tensorChartComponentRaw (I := I) (M := M) g r s T α
                        Idx Jdx
                      ∘ (extChartAt I α).symm
                      ∘ (toEuclidean (E := E)).symm)
                    y)
                  (fun i => EuclideanSpace.basisFun
                    (Fin (Module.finrank ℝ E)) ℝ (basisIdx i))| ^ 2)
          ∂(volume :
            Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))) =
      ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
        ∑ basisIdx : Fin j → Fin (Module.finrank ℝ E),
          ENNReal.ofReal
            (((chartAtlasPOU I M α : M → ℝ)
                ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
              |(iteratedFDeriv ℝ j
                    (tensorChartComponentRaw (I := I) (M := M) g r s T α
                        Idx Jdx
                      ∘ (extChartAt I α).symm
                      ∘ (toEuclidean (E := E)).symm)
                    y)
                (fun i => EuclideanSpace.basisFun
                  (Fin (Module.finrank ℝ E)) ℝ (basisIdx i))| ^ 2)
          ∂(volume :
            Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) := by
    rw [MeasureTheory.lintegral_finsetSum' _ (fun basisIdx _ => h_basis_aem basisIdx)]
  have h_pt_le :
      (∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
        ∑ basisIdx : Fin j → Fin (Module.finrank ℝ E),
          ENNReal.ofReal
            (((chartAtlasPOU I M α : M → ℝ)
                ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
              |(iteratedFDeriv ℝ j
                    (tensorChartComponentRaw (I := I) (M := M) g r s T α
                        Idx Jdx
                      ∘ (extChartAt I α).symm
                      ∘ (toEuclidean (E := E)).symm)
                    y)
                (fun i => EuclideanSpace.basisFun
                  (Fin (Module.finrank ℝ E)) ℝ (basisIdx i))| ^ 2)
          ∂(volume :
            Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))) ≤
      ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
        ENNReal.ofReal CE *
          ENNReal.ofReal
            (((chartAtlasPOU I M α : M → ℝ)
                ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
              ‖iteratedFDeriv ℝ j
                  (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx
                    ∘ (extChartAt I α).symm)
                  ((toEuclidean (E := E)).symm y)‖ ^ 2)
        ∂(volume :
          Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) := by
    refine MeasureTheory.setLIntegral_mono_ae' h_meas_set ?_
    refine ae_of_all _ ?_
    intro y
    by_cases hy : y ∈ chartTargetEuclid (I := I) (M := M) α
    · exact fun _ => h_pt y hy
    · intro hy'; exact absurd hy' hy
  have h_pull_const :
      (∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
        ENNReal.ofReal CE *
          ENNReal.ofReal
            (((chartAtlasPOU I M α : M → ℝ)
                ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
              ‖iteratedFDeriv ℝ j
                  (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx
                    ∘ (extChartAt I α).symm)
                  ((toEuclidean (E := E)).symm y)‖ ^ 2)
        ∂(volume :
          Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))) =
      ENNReal.ofReal CE *
        ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
          ENNReal.ofReal
            (((chartAtlasPOU I M α : M → ℝ)
                ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
              ‖iteratedFDeriv ℝ j
                  (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx
                    ∘ (extChartAt I α).symm)
                  ((toEuclidean (E := E)).symm y)‖ ^ 2)
          ∂(volume :
            Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) :=
    MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  calc _
      = _ := h_swap_sum
    _ ≤ _ := h_pt_le
    _ = _ := h_pull_const

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem hs_le_pou_uniform
    (g : SmoothRiemannianMetric I M) (r s k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ T : SmoothCcTensor g r s,
        (tensorPouSobolevHsNorm (I := I) (M := M) g k T).toReal ≤
          C * (tensorPouSobolevNorm (I := I) (M := M) g k T).toReal := by
  classical
  set n : ℝ := (Module.finrank ℝ E : ℝ) with hn_def
  have hn_nn : 0 ≤ n := by
    rw [hn_def]; exact Nat.cast_nonneg _
  set Msym : ℝ :=
    ‖((toEuclidean (E := E)).symm :
        EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E)‖ with hMsym_def
  have hMsym_nn : 0 ≤ Msym := norm_nonneg _
  set D : ℝ := (1 + n ^ (2 * k)) * (1 + Msym ^ (4 * k)) with hD_def
  have hD_nn : 0 ≤ D := by
    have h1 : (0 : ℝ) ≤ 1 + n ^ (2 * k) := by
      have hpos : (0 : ℝ) ≤ n ^ (2 * k) := pow_nonneg hn_nn _
      linarith
    have h2 : (0 : ℝ) ≤ 1 + Msym ^ (4 * k) := by
      have hpos : (0 : ℝ) ≤ Msym ^ (4 * k) := pow_nonneg hMsym_nn _
      linarith
    exact mul_nonneg h1 h2
  have hD_dom : ∀ j ∈ Finset.range (2 * k + 1),
      n ^ j * Msym ^ (2 * j) ≤ D := by
    intro j hj
    have hj_le : j ≤ 2 * k := by
      have : j < 2 * k + 1 := Finset.mem_range.mp hj
      omega
    have h_n_dom : n ^ j ≤ 1 + n ^ (2 * k) := by
      by_cases h_n_ge_one : 1 ≤ n
      · have h1 : n ^ j ≤ n ^ (2 * k) :=
          pow_le_pow_right₀ h_n_ge_one hj_le
        have hpos : (0 : ℝ) ≤ n ^ (2 * k) := pow_nonneg hn_nn _
        linarith
      · have h_n_lt : n < 1 := lt_of_not_ge h_n_ge_one
        have h_le_one : n ^ j ≤ 1 := pow_le_one₀ hn_nn (le_of_lt h_n_lt)
        have hpos : (0 : ℝ) ≤ n ^ (2 * k) := pow_nonneg hn_nn _
        linarith
    have h_Msym_dom : Msym ^ (2 * j) ≤ 1 + Msym ^ (4 * k) := by
      by_cases h_M_ge_one : 1 ≤ Msym
      · have h2j_le_4k : 2 * j ≤ 4 * k := by omega
        have h1 : Msym ^ (2 * j) ≤ Msym ^ (4 * k) :=
          pow_le_pow_right₀ h_M_ge_one h2j_le_4k
        have hpos : (0 : ℝ) ≤ Msym ^ (4 * k) := pow_nonneg hMsym_nn _
        linarith
      · have h_M_lt : Msym < 1 := lt_of_not_ge h_M_ge_one
        have h_le_one : Msym ^ (2 * j) ≤ 1 :=
          pow_le_one₀ hMsym_nn (le_of_lt h_M_lt)
        have hpos : (0 : ℝ) ≤ Msym ^ (4 * k) := pow_nonneg hMsym_nn _
        linarith
    have h_nj_nn : (0 : ℝ) ≤ n ^ j := pow_nonneg hn_nn _
    have h_Mj_nn : (0 : ℝ) ≤ Msym ^ (2 * j) := pow_nonneg hMsym_nn _
    have h_1pn_nn : (0 : ℝ) ≤ 1 + n ^ (2 * k) := by
      have := pow_nonneg hn_nn (2 * k); linarith
    have h_1pM_nn : (0 : ℝ) ≤ 1 + Msym ^ (4 * k) := by
      have := pow_nonneg hMsym_nn (4 * k); linarith
    calc n ^ j * Msym ^ (2 * j)
        ≤ (1 + n ^ (2 * k)) * Msym ^ (2 * j) :=
          mul_le_mul_of_nonneg_right h_n_dom h_Mj_nn
      _ ≤ (1 + n ^ (2 * k)) * (1 + Msym ^ (4 * k)) :=
          mul_le_mul_of_nonneg_left h_Msym_dom h_1pn_nn
  refine ⟨Real.sqrt D, Real.sqrt_nonneg _, ?_⟩
  intro T
  have hpou_ne_top :
      tensorPouSobolevNorm (I := I) (M := M) g k T ≠ ⊤ :=
    DifferentialGeometry.Analysis.Sobolev.IntrinsicSobolev.tensorPouSobolevNorm_ne_top
      (I := I) (M := M) g k T
  rw [tensorPouSobolevNorm_eq, tensorPouSobolevHsNorm_eq]
  set tsumPou : ℝ≥0∞ :=
    ∑' α : M,
      ∑ IJ : (Fin r → Fin (Module.finrank ℝ E)) ×
          (Fin s → Fin (Module.finrank ℝ E)),
        ∑ j ∈ Finset.range (2 * k + 1),
          ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
            ENNReal.ofReal
              (((chartAtlasPOU I M α : M → ℝ)
                  ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
                ‖iteratedFDeriv ℝ j
                    (tensorChartComponentRaw (I := I) (M := M) g r s T α
                        IJ.1 IJ.2
                      ∘ (extChartAt I α).symm)
                    ((toEuclidean (E := E)).symm y)‖ ^ 2)
            ∂(volume :
              Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    with htsumPou_def
  set tsumHs : ℝ≥0∞ :=
    ∑' α : M,
      ∑ IJ : (Fin r → Fin (Module.finrank ℝ E)) ×
          (Fin s → Fin (Module.finrank ℝ E)),
        ∑ j ∈ Finset.range (2 * k + 1),
          ∑ basisIdx : Fin j → Fin (Module.finrank ℝ E),
            ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
              ENNReal.ofReal
                (((chartAtlasPOU I M α : M → ℝ)
                    ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
                  |(iteratedFDeriv ℝ j
                        (tensorChartComponentRaw (I := I) (M := M) g r s T α
                            IJ.1 IJ.2
                          ∘ (extChartAt I α).symm
                          ∘ (toEuclidean (E := E)).symm)
                        y)
                      (fun i => EuclideanSpace.basisFun
                        (Fin (Module.finrank ℝ E)) ℝ (basisIdx i))| ^ 2)
              ∂(volume :
                Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    with htsumHs_def
  have h_main : tsumHs ≤ ENNReal.ofReal D * tsumPou := by
    rw [htsumHs_def, htsumPou_def]
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum (fun α => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun IJ _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun j hj => ?_)
    exact per_alpha_j_basis_integral_bound
      (I := I) (M := M) g r s T α IJ.1 IJ.2 j D (hD_dom j hj) hD_nn
  have h_rpow_le : tsumHs ^ (1 / 2 : ℝ) ≤
      (ENNReal.ofReal D * tsumPou) ^ (1 / 2 : ℝ) :=
    ENNReal.rpow_le_rpow h_main (by norm_num)
  have h_split :
      (ENNReal.ofReal D * tsumPou) ^ (1 / 2 : ℝ) =
        ENNReal.ofReal (Real.sqrt D) * tsumPou ^ (1 / 2 : ℝ) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1 / 2)]
    congr 1
    rw [ENNReal.ofReal_rpow_of_nonneg hD_nn (by norm_num : (0:ℝ) ≤ 1 / 2)]
    rw [← Real.sqrt_eq_rpow]
  rw [h_split] at h_rpow_le
  have h_tsumPou_ne_top : tsumPou ≠ ⊤ := by
    have hpou_lt_top : tensorPouSobolevNorm (I := I) (M := M) g k T < ⊤ :=
      lt_of_le_of_ne le_top hpou_ne_top
    rw [tensorPouSobolevNorm_eq, ← htsumPou_def] at hpou_lt_top
    intro h_top
    rw [h_top] at hpou_lt_top
    have hrw := ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 1/2)
    rw [hrw] at hpou_lt_top
    exact hpou_lt_top.ne rfl
  have h_RHS_split_ne_top :
      ENNReal.ofReal (Real.sqrt D) * tsumPou ^ (1 / 2 : ℝ) ≠ ⊤ := by
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    exact (ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)
      h_tsumPou_ne_top).ne
  have h_toReal_mono :
      (tsumHs ^ (1 / 2 : ℝ)).toReal ≤
        (ENNReal.ofReal (Real.sqrt D) * tsumPou ^ (1 / 2 : ℝ)).toReal :=
    ENNReal.toReal_mono h_RHS_split_ne_top h_rpow_le
  calc (tsumHs ^ (1 / 2 : ℝ)).toReal
      ≤ (ENNReal.ofReal (Real.sqrt D) * tsumPou ^ (1 / 2 : ℝ)).toReal :=
        h_toReal_mono
    _ = (ENNReal.ofReal (Real.sqrt D)).toReal * (tsumPou ^ (1 / 2 : ℝ)).toReal := by
        rw [ENNReal.toReal_mul]
    _ = Real.sqrt D * (tsumPou ^ (1 / 2 : ℝ)).toReal := by
        rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem nabla_tensor_single_step_formula
    (g : SmoothRiemannianMetric I M) (r s k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ T : SmoothCcTensor g r s,
        (tensorPouSobolevHsNorm (I := I) (M := M) g k T).toReal ≤
          C * (tensorPouSobolevNorm (I := I) (M := M) g k T).toReal :=
  hs_le_pou_uniform (I := I) (M := M) g r s k

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem nabla_tensor_iterated_Hk_formula
    (g : SmoothRiemannianMetric I M) (r s k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ T : SmoothCcTensor g r s,
        (tensorPouSobolevHsNorm (I := I) (M := M) g k T).toReal ≤
          C * (tensorPouSobolevNorm (I := I) (M := M) g k T).toReal :=
  hs_le_pou_uniform (I := I) (M := M) g r s k

end DifferentialGeometry.Analysis.Sobolev.HebeyBlock
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/HebeyBlock/NablaTensor/NablaTensorFormula.lean ======
