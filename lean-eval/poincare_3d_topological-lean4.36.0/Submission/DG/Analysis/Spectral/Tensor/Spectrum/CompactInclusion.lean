-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Spectral/Tensor/Estimates/ChartComponent/ComponentSobolevBoundPerSection.lean, DifferentialGeometry/Analysis/Spectral/Tensor/Rellich/Diagonal.lean, DifferentialGeometry/Analysis/Spectral/Tensor/Rellich/TensorL2SubsequenceExtraction.lean, DifferentialGeometry/Analysis/Spectral/Tensor/Spectrum/CompactInclusion.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Spectral.Tensor.Estimates.ChartComponent.ComponentSobolevBound
import Submission.DG.Analysis.Spectral.Tensor.Estimates.WeakPartial.ComponentSobolevBoundDerivBridge
import Submission.DG.Analysis.Spectral.Tensor.Estimates.WeakPartial.PartialL2Transfer
import Submission.DG.Analysis.Spectral.Tensor.Estimates.ChartComponent.ComponentL2BoundUniform
import Submission.DG.Analysis.Spectral.Tensor.ChartTensor.ChartGeometry.IntrinsicL2Bridge
import Submission.DG.Analysis.Sobolev.Manifold.Rellich.OnManifold
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Topology.MetricSpace.Cauchy
import Submission.DG.Analysis.Spectral.Tensor.Estimates.ComponentL2.TensorSection
import Submission.DG.Analysis.Spectral.Tensor.Variational.H1Compl
import Submission.DG.Analysis.Integration.L2.Hilbert.Defs
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Topology.Sequences
import Submission.DG.Analysis.Spectral.Tensor.NormEstimates.TensorComponent.SobolevBound

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/Estimates/ChartComponent/ComponentSobolevBoundPerSection.lean ======
section

open DifferentialGeometry.Geometry.Curvature

noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev.Chart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private lemma le_sum_of_mem_finset_nonneg
    {ι : Type*} [Fintype ι]
    (f : ι → ℝ) (hf_nn : ∀ i, 0 ≤ f i) (i : ι) :
    f i ≤ ∑ j, f j := by
  classical
  have hmem : i ∈ (Finset.univ : Finset ι) := Finset.mem_univ _
  have h_split :
      ∑ j, f j = f i + ∑ j ∈ Finset.univ.erase i, f j := by
    rw [← Finset.sum_erase_add _ _ hmem, add_comm]
  have h_rest_nn :
      0 ≤ ∑ j ∈ Finset.univ.erase i, f j :=
    Finset.sum_nonneg (fun j _ => hf_nn j)
  linarith

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorChartComponentScalar_wkpNormChart_le_per_section_improved
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (S : SmoothCcTensorH1 g r s) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (Idx : Fin r → Fin (Module.finrank ℝ E))
        (Jdx : Fin s → Fin (Module.finrank ℝ E)),
        wkpNormChart (I := I) (M := M) 1 2
            (tensorChartComponentScalar (I := I) (M := M)
              g r s S.toCcTensor α Idx Jdx) ≤
          ENNReal.ofReal C * (‖S‖₊ + 1) := by
  classical
  have hper : ∀ (IJ : (Fin r → Fin (Module.finrank ℝ E)) ×
                      (Fin s → Fin (Module.finrank ℝ E))),
      ∃ C : ℝ, 0 ≤ C ∧
        wkpNormChart (I := I) (M := M) 1 2
            (tensorChartComponentScalar (I := I) (M := M)
              g r s S.toCcTensor α IJ.1 IJ.2) ≤
          ENNReal.ofReal C * (‖S‖₊ + 1) := fun IJ =>
    tensorChartComponent_wkpNormChart_le_per_section
      (I := I) (M := M) g r s S α IJ.1 IJ.2
  choose CIJ hCIJ_nn hCIJ_le using hper
  set Csum : ℝ := ∑ IJ : (Fin r → Fin (Module.finrank ℝ E)) ×
                          (Fin s → Fin (Module.finrank ℝ E)),
    CIJ IJ with hCsum_def
  have hCsum_nn : 0 ≤ Csum :=
    Finset.sum_nonneg (fun IJ _ => hCIJ_nn IJ)
  refine ⟨Csum, hCsum_nn, ?_⟩
  intro Idx Jdx
  have hsmd : CIJ (Idx, Jdx) ≤ Csum :=
    le_sum_of_mem_finset_nonneg
      (f := fun IJ : (Fin r → Fin (Module.finrank ℝ E)) ×
                    (Fin s → Fin (Module.finrank ℝ E)) => CIJ IJ)
      (fun IJ => hCIJ_nn IJ) (Idx, Jdx)
  have h_ofReal_le : ENNReal.ofReal (CIJ (Idx, Jdx)) ≤
      ENNReal.ofReal Csum := ENNReal.ofReal_le_ofReal hsmd
  have h_envelope_le :
      ENNReal.ofReal (CIJ (Idx, Jdx)) * (‖S‖₊ + 1) ≤
        ENNReal.ofReal Csum * (‖S‖₊ + 1) :=
    mul_le_mul_of_nonneg_right h_ofReal_le (by exact zero_le)
  exact (hCIJ_le (Idx, Jdx)).trans h_envelope_le

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorChartComponentScalar_wkpNormChart_le_per_section_improved_forall
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    ∀ S : SmoothCcTensorH1 g r s,
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ (Idx : Fin r → Fin (Module.finrank ℝ E))
          (Jdx : Fin s → Fin (Module.finrank ℝ E)),
          wkpNormChart (I := I) (M := M) 1 2
              (tensorChartComponentScalar (I := I) (M := M)
                g r s S.toCcTensor α Idx Jdx) ≤
            ENNReal.ofReal C * (‖S‖₊ + 1) := fun S =>
  tensorChartComponentScalar_wkpNormChart_le_per_section_improved
    (I := I) (M := M) g r s α S

omit [NeZero (Module.finrank ℝ E)] in
theorem sum_tensorChartComponentScalar_wkpNormChart_le_per_section
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (S : SmoothCcTensorH1 g r s) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∑ IJ : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
        wkpNormChart (I := I) (M := M) 1 2
            (tensorChartComponentScalar (I := I) (M := M)
              g r s S.toCcTensor α IJ.1 IJ.2) ≤
        ENNReal.ofReal C * (‖S‖₊ + 1) := by
  classical
  obtain ⟨C, hC_nn, hC_le⟩ :=
    tensorChartComponentScalar_wkpNormChart_le_per_section_improved
      (I := I) (M := M) g r s α S
  set N : ℕ := Fintype.card ((Fin r → Fin (Module.finrank ℝ E)) ×
                              (Fin s → Fin (Module.finrank ℝ E))) with hN_def
  refine ⟨(N : ℝ) * C, mul_nonneg (Nat.cast_nonneg _) hC_nn, ?_⟩
  have h_sum_le :
      ∑ IJ : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
        wkpNormChart (I := I) (M := M) 1 2
            (tensorChartComponentScalar (I := I) (M := M)
              g r s S.toCcTensor α IJ.1 IJ.2) ≤
      ∑ _IJ : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
        ENNReal.ofReal C * (‖S‖₊ + 1) :=
    Finset.sum_le_sum (fun IJ _ => hC_le IJ.1 IJ.2)
  refine h_sum_le.trans ?_
  rw [Finset.sum_const, Finset.card_univ]
  change (N : ℕ) • (ENNReal.ofReal C * (‖S‖₊ + 1)) ≤
      ENNReal.ofReal ((N : ℝ) * C) * (‖S‖₊ + 1)
  rw [nsmul_eq_mul]
  have hN_ofReal : (N : ℝ≥0∞) = ENNReal.ofReal (N : ℝ) := by
    rw [ENNReal.ofReal_natCast]
  rw [hN_ofReal]
  rw [show ENNReal.ofReal (N : ℝ) * (ENNReal.ofReal C * (‖S‖₊ + 1)) =
        (ENNReal.ofReal (N : ℝ) * ENNReal.ofReal C) * (‖S‖₊ + 1) from
      (mul_assoc _ _ _).symm]
  rw [show ENNReal.ofReal (N : ℝ) * ENNReal.ofReal C =
        ENNReal.ofReal ((N : ℝ) * C) from
      (ENNReal.ofReal_mul (Nat.cast_nonneg _)).symm]

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/Estimates/ChartComponent/ComponentSobolevBoundPerSection.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/Rellich/Diagonal.lean ======
section

open DifferentialGeometry.Geometry.Curvature


noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev.Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
theorem tensorChartComponentScalar_measurable
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    Measurable
      (tensorChartComponentScalar (I := I) (M := M) g r s S α Idx Jdx) := by
  have hsmooth :=
    tensorChartComponentScalar_contMDiff (I := I) (M := M) g r s S α Idx Jdx
  exact hsmooth.continuous.measurable

private abbrev Triple (r s : ℕ) :=
  { α : M // α ∈ chartAtlasPOUFinset (I := I) (M := M) } ×
    (Fin r → Fin (Module.finrank ℝ E)) ×
    (Fin s → Fin (Module.finrank ℝ E))

private noncomputable def tripleFinset (r s : ℕ) :
    Finset (Triple (I := I) (M := M) r s) :=
  Finset.univ

private lemma single_triple_extraction
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {S : ℕ → SmoothCcTensorH1 g r s}
    {R : ℝ}
    (hu_bdd : ∀ n,
      wkpNormChart (I := I) (M := M) 1 2
          (tensorChartComponentScalar (I := I) (M := M)
            g r s (S n).toCcTensor α Idx Jdx) ≤
        ENNReal.ofReal R) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ u_lim : M → ℝ,
        MemLp u_lim 2 (riemannianVolumeMeasure (I := I) (M := M) g) ∧
        Filter.Tendsto
          (fun j => eLpNorm
              (fun b => tensorChartComponentScalar (I := I) (M := M)
                g r s (S (σ j)).toCcTensor α Idx Jdx b - u_lim b)
              2 (riemannianVolumeMeasure (I := I) (M := M) g))
          Filter.atTop (𝓝 0) := by
  classical
  have hp_one : (1 : ℝ) < 2 := by norm_num
  have h_mem : ∀ n, MemWkpChart (I := I) (M := M) 1 (ENNReal.ofReal 2)
      (tensorChartComponentScalar (I := I) (M := M)
        g r s (S n).toCcTensor α Idx Jdx) := by
    intro n
    have h2_eq : (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) := by
      simp
    rw [← h2_eq]
    exact tensorChartComponent_memWkpChart_one_two
      (I := I) (M := M) g r s (S n) α Idx Jdx
  have h_meas : ∀ n, Measurable
      (tensorChartComponentScalar (I := I) (M := M)
        g r s (S n).toCcTensor α Idx Jdx) := by
    intro n
    exact tensorChartComponentScalar_measurable
      (I := I) (M := M) g r s (S n).toCcTensor α Idx Jdx
  have h_bdd : ∀ n, wkpNormChart (I := I) (M := M) 1 (ENNReal.ofReal 2)
      (tensorChartComponentScalar (I := I) (M := M)
        g r s (S n).toCcTensor α Idx Jdx) ≤ ENNReal.ofReal R := by
    intro n
    have h2_eq : (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) := by simp
    rw [← h2_eq]
    exact hu_bdd n
  obtain ⟨σ, hσ_mono, u_lim, hu_lim_memLp, h_tendsto⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Chart.rellich_kondrachov_chart_seq
      (I := I) (M := M) (E := E) (H := H) g hp_one
      h_meas h_mem h_bdd
  refine ⟨σ, hσ_mono, u_lim, ?_, ?_⟩
  · have h2_eq : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by simp
    have h_vol :
        riemannianVolumeMeasure (I := I) (M := M) g =
          riemannianMeasure (I := I) g (chartAtlasPOU I M) :=
      riemannianVolumeMeasure_def (I := I) (M := M) g
    rw [h_vol, ← h2_eq]
    exact hu_lim_memLp
  · have h2_eq : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by simp
    have h_vol :
        riemannianVolumeMeasure (I := I) (M := M) g =
          riemannianMeasure (I := I) g (chartAtlasPOU I M) :=
      riemannianVolumeMeasure_def (I := I) (M := M) g
    rw [h_vol, ← h2_eq]
    exact h_tendsto

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
private lemma tendsto_eLpNorm_diff_comp
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {S : ℕ → SmoothCcTensorH1 g r s}
    {φ : ℕ → ℕ} {u_lim : M → ℝ}
    (h_tendsto :
      Filter.Tendsto
        (fun j => eLpNorm
            (fun b => tensorChartComponentScalar (I := I) (M := M)
              g r s (S (φ j)).toCcTensor α Idx Jdx b - u_lim b)
            2 (riemannianVolumeMeasure (I := I) (M := M) g))
        Filter.atTop (𝓝 0))
    {ψ : ℕ → ℕ} (hψ_mono : StrictMono ψ) :
    Filter.Tendsto
      (fun j => eLpNorm
          (fun b => tensorChartComponentScalar (I := I) (M := M)
            g r s (S ((φ ∘ ψ) j)).toCcTensor α Idx Jdx b - u_lim b)
          2 (riemannianVolumeMeasure (I := I) (M := M) g))
      Filter.atTop (𝓝 0) := by
  have h_at_top : Filter.Tendsto ψ Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop_of_monotone hψ_mono.monotone
      (fun n => ⟨n, hψ_mono.id_le n⟩)
  exact h_tendsto.comp h_at_top

private lemma diagonal_extraction
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    {S : ℕ → SmoothCcTensorH1 g r s}
    {R : ℝ}
    (hu_bdd : ∀ (α : M)
        (Idx : Fin r → Fin (Module.finrank ℝ E))
        (Jdx : Fin s → Fin (Module.finrank ℝ E)) (n : ℕ),
      wkpNormChart (I := I) (M := M) 1 2
          (tensorChartComponentScalar (I := I) (M := M)
            g r s (S n).toCcTensor α Idx Jdx) ≤
        ENNReal.ofReal R)
    (T : Finset (Triple (I := I) (M := M) r s)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ t ∈ T, ∃ u_lim : M → ℝ,
        MemLp u_lim 2 (riemannianVolumeMeasure (I := I) (M := M) g) ∧
        Filter.Tendsto
          (fun j => eLpNorm
              (fun b => tensorChartComponentScalar (I := I) (M := M)
                g r s (S (φ j)).toCcTensor t.1.1 t.2.1 t.2.2 b - u_lim b)
              2 (riemannianVolumeMeasure (I := I) (M := M) g))
          Filter.atTop (𝓝 0) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
      refine ⟨id, strictMono_id, fun t ht => ?_⟩
      exact absurd ht (Finset.notMem_empty t)
  | insert t T' ht_notin ih =>
      rcases ih with ⟨φ_T', hφ_T'_mono, hP_T'⟩
      have hu_bdd_comp : ∀ n,
          wkpNormChart (I := I) (M := M) 1 2
              (tensorChartComponentScalar (I := I) (M := M)
                g r s (S (φ_T' n)).toCcTensor t.1.1 t.2.1 t.2.2) ≤
            ENNReal.ofReal R := fun n => hu_bdd t.1.1 t.2.1 t.2.2 (φ_T' n)
      obtain ⟨σ_t, hσ_t_mono, u_t, hu_t_memLp, h_tendsto_t⟩ :=
        single_triple_extraction (I := I) (M := M) g r s t.1.1 t.2.1 t.2.2
          (S := fun n => S (φ_T' n))
          (R := R) hu_bdd_comp
      refine ⟨φ_T' ∘ σ_t, hφ_T'_mono.comp hσ_t_mono, ?_⟩
      intro t' ht'
      rcases Finset.mem_insert.mp ht' with rfl | ht'_T'
      · refine ⟨u_t, hu_t_memLp, ?_⟩
        exact h_tendsto_t
      · rcases hP_T' t' ht'_T' with ⟨u_t', hu_t'_memLp, h_tendsto_t'⟩
        refine ⟨u_t', hu_t'_memLp, ?_⟩
        exact tendsto_eLpNorm_diff_comp (I := I) (M := M) g r s t'.1.1 t'.2.1 t'.2.2
          h_tendsto_t' hσ_t_mono

theorem tensorChartComponent_rellich_extraction_of_uniform_bound
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    {S : ℕ → SmoothCcTensorH1 g r s}
    {R : ℝ}
    (hu_bdd : ∀ (α : M)
        (Idx : Fin r → Fin (Module.finrank ℝ E))
        (Jdx : Fin s → Fin (Module.finrank ℝ E)) (n : ℕ),
      wkpNormChart (I := I) (M := M) 1 2
          (tensorChartComponentScalar (I := I) (M := M)
            g r s (S n).toCcTensor α Idx Jdx) ≤
        ENNReal.ofReal R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        ∀ (Idx : Fin r → Fin (Module.finrank ℝ E))
          (Jdx : Fin s → Fin (Module.finrank ℝ E)),
        ∃ u_lim : M → ℝ,
          MemLp u_lim 2 (riemannianVolumeMeasure (I := I) (M := M) g) ∧
          Filter.Tendsto
            (fun j => eLpNorm
                (fun b => tensorChartComponentScalar (I := I) (M := M)
                  g r s (S (φ j)).toCcTensor α Idx Jdx b - u_lim b)
                2 (riemannianVolumeMeasure (I := I) (M := M) g))
            Filter.atTop (𝓝 0) := by
  classical
  obtain ⟨φ, hφ_mono, hP⟩ :=
    diagonal_extraction (I := I) (M := M) g r s (S := S) (R := R) hu_bdd
      (tripleFinset (I := I) (M := M) r s)
  refine ⟨φ, hφ_mono, ?_⟩
  intro α hα Idx Jdx
  have hmem : (⟨⟨α, hα⟩, Idx, Jdx⟩ : Triple (I := I) (M := M) r s) ∈
      tripleFinset (I := I) (M := M) r s :=
    Finset.mem_univ _
  rcases hP ⟨⟨α, hα⟩, Idx, Jdx⟩ hmem with ⟨u_lim, hu_lim_memLp, h_tendsto⟩
  exact ⟨u_lim, hu_lim_memLp, h_tendsto⟩

theorem tensorChartComponent_rellich_extraction
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    {S : ℕ → SmoothCcTensorH1 g r s}
    {R : ℝ}
    (hu_bdd : ∀ (α : M)
        (Idx : Fin r → Fin (Module.finrank ℝ E))
        (Jdx : Fin s → Fin (Module.finrank ℝ E)) (n : ℕ),
      wkpNormChart (I := I) (M := M) 1 2
          (tensorChartComponentScalar (I := I) (M := M)
            g r s (S n).toCcTensor α Idx Jdx) ≤
        ENNReal.ofReal R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        ∀ (Idx : Fin r → Fin (Module.finrank ℝ E))
          (Jdx : Fin s → Fin (Module.finrank ℝ E)),
        ∃ u_lim : M → ℝ,
          MemLp u_lim 2 (riemannianVolumeMeasure (I := I) (M := M) g) ∧
          Filter.Tendsto
            (fun j => eLpNorm
                (fun b => tensorChartComponentScalar (I := I) (M := M)
                  g r s (S (φ j)).toCcTensor α Idx Jdx b - u_lim b)
                2 (riemannianVolumeMeasure (I := I) (M := M) g))
            Filter.atTop (𝓝 0) :=
  tensorChartComponent_rellich_extraction_of_uniform_bound
    (I := I) (M := M) g r s (S := S) (R := R) hu_bdd

theorem tensorChartComponent_rellich_extraction_restricted
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    {S : ℕ → SmoothCcTensorH1 g r s}
    {R : ℝ}
    (hu_bdd : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        ∀ (Idx : Fin r → Fin (Module.finrank ℝ E))
          (Jdx : Fin s → Fin (Module.finrank ℝ E)) (n : ℕ),
      wkpNormChart (I := I) (M := M) 1 2
          (tensorChartComponentScalar (I := I) (M := M)
            g r s (S n).toCcTensor α Idx Jdx) ≤
        ENNReal.ofReal R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        ∀ (Idx : Fin r → Fin (Module.finrank ℝ E))
          (Jdx : Fin s → Fin (Module.finrank ℝ E)),
        ∃ u_lim : M → ℝ,
          MemLp u_lim 2 (riemannianVolumeMeasure (I := I) (M := M) g) ∧
          Filter.Tendsto
            (fun j => eLpNorm
                (fun b => tensorChartComponentScalar (I := I) (M := M)
                  g r s (S (φ j)).toCcTensor α Idx Jdx b - u_lim b)
                2 (riemannianVolumeMeasure (I := I) (M := M) g))
            Filter.atTop (𝓝 0) := by
  classical
  suffices hgoal :
      ∀ T : Finset (Triple (I := I) (M := M) r s),
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          ∀ t ∈ T, ∃ u_lim : M → ℝ,
            MemLp u_lim 2 (riemannianVolumeMeasure (I := I) (M := M) g) ∧
            Filter.Tendsto
              (fun j => eLpNorm
                  (fun b => tensorChartComponentScalar (I := I) (M := M)
                    g r s (S (φ j)).toCcTensor t.1.1 t.2.1 t.2.2 b - u_lim b)
                  2 (riemannianVolumeMeasure (I := I) (M := M) g))
              Filter.atTop (𝓝 0) by
    obtain ⟨φ, hφ_mono, hP_T⟩ := hgoal (tripleFinset (I := I) (M := M) r s)
    refine ⟨φ, hφ_mono, ?_⟩
    intro α hα Idx Jdx
    have hmem : (⟨⟨α, hα⟩, Idx, Jdx⟩ : Triple (I := I) (M := M) r s) ∈
        tripleFinset (I := I) (M := M) r s :=
      Finset.mem_univ _
    rcases hP_T ⟨⟨α, hα⟩, Idx, Jdx⟩ hmem with ⟨u_lim, hu_lim_memLp, h_tendsto⟩
    exact ⟨u_lim, hu_lim_memLp, h_tendsto⟩
  intro T
  induction T using Finset.induction_on with
  | empty =>
      refine ⟨id, strictMono_id, fun t ht => ?_⟩
      exact absurd ht (Finset.notMem_empty t)
  | insert t T' ht_notin ih =>
      rcases ih with ⟨φ_T', hφ_T'_mono, hP_T'⟩
      have hu_bdd_comp : ∀ n,
          wkpNormChart (I := I) (M := M) 1 2
              (tensorChartComponentScalar (I := I) (M := M)
                g r s (S (φ_T' n)).toCcTensor t.1.1 t.2.1 t.2.2) ≤
            ENNReal.ofReal R := fun n =>
        hu_bdd t.1.1 t.1.2 t.2.1 t.2.2 (φ_T' n)
      obtain ⟨σ_t, hσ_t_mono, u_t, hu_t_memLp, h_tendsto_t⟩ :=
        single_triple_extraction (I := I) (M := M) g r s t.1.1 t.2.1 t.2.2
          (S := fun n => S (φ_T' n))
          (R := R) hu_bdd_comp
      refine ⟨φ_T' ∘ σ_t, hφ_T'_mono.comp hσ_t_mono, ?_⟩
      intro t' ht'
      rcases Finset.mem_insert.mp ht' with rfl | ht'_T'
      · exact ⟨u_t, hu_t_memLp, h_tendsto_t⟩
      · rcases hP_T' t' ht'_T' with ⟨u_t', hu_t'_memLp, h_tendsto_t'⟩
        refine ⟨u_t', hu_t'_memLp, ?_⟩
        exact tendsto_eLpNorm_diff_comp (I := I) (M := M) g r s t'.1.1 t'.2.1 t'.2.2
          h_tendsto_t' hσ_t_mono

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/Rellich/Diagonal.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/Rellich/TensorL2SubsequenceExtraction.lean ======
section

open DifferentialGeometry.Geometry.Curvature

noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev.Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
lemma tensorChartComponentScalar_sub
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S₁ S₂ : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    tensorChartComponentScalar (I := I) (M := M) g r s (S₁ - S₂) α Idx Jdx =
      (fun x => tensorChartComponentScalar (I := I) (M := M)
          g r s S₁ α Idx Jdx x -
        tensorChartComponentScalar (I := I) (M := M)
          g r s S₂ α Idx Jdx x) := by
  have h_sub_eq : S₁ - S₂ = S₁ + ((-1 : ℝ) • S₂) := by
    rw [neg_one_smul]; abel
  rw [h_sub_eq]
  rw [tensorChartComponentScalar_add (I := I) (M := M)
    g r s S₁ ((-1 : ℝ) • S₂) α Idx Jdx]
  funext x
  rw [tensorChartComponentScalar_smul (I := I) (M := M)
    g r s (-1 : ℝ) S₂ α Idx Jdx]
  ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
private lemma eLpNorm_diff_le_via_common_limit
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S₁ S₂ : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {u_lim : M → ℝ} :
    eLpNorm
        (fun b => tensorChartComponentScalar (I := I) (M := M)
            g r s S₁ α Idx Jdx b -
          tensorChartComponentScalar (I := I) (M := M)
            g r s S₂ α Idx Jdx b)
        2 (riemannianVolumeMeasure (I := I) (M := M) g) ≤
      eLpNorm
          (fun b => tensorChartComponentScalar (I := I) (M := M)
              g r s S₁ α Idx Jdx b - u_lim b)
          2 (riemannianVolumeMeasure (I := I) (M := M) g) +
        eLpNorm
            (fun b => tensorChartComponentScalar (I := I) (M := M)
                g r s S₂ α Idx Jdx b - u_lim b)
            2 (riemannianVolumeMeasure (I := I) (M := M) g) := by
  set f₁ : M → ℝ := tensorChartComponentScalar (I := I) (M := M)
    g r s S₁ α Idx Jdx
  set f₂ : M → ℝ := tensorChartComponentScalar (I := I) (M := M)
    g r s S₂ α Idx Jdx
  have h_eq : (fun b => f₁ b - f₂ b) =
      (fun b => f₁ b - u_lim b) - (fun b => f₂ b - u_lim b) := by
    funext b
    simp only [Pi.sub_apply]
    ring
  rw [h_eq]
  have hp : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  exact eLpNorm_sub_le hp

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
private lemma eLpNorm_diff_tendsto_zero_of_tendsto_zero
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    {S : ℕ → SmoothCcTensorH1 g r s}
    (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {φ : ℕ → ℕ}
    {u_lim : M → ℝ}
    (h_tendsto :
      Filter.Tendsto
        (fun j => eLpNorm
            (fun b => tensorChartComponentScalar (I := I) (M := M)
              g r s (S (φ j)).toCcTensor α Idx Jdx b - u_lim b)
            2 (riemannianVolumeMeasure (I := I) (M := M) g))
        Filter.atTop (𝓝 0))
    (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N,
      eLpNorm
          (fun b => tensorChartComponentScalar (I := I) (M := M)
              g r s (S (φ i)).toCcTensor α Idx Jdx b -
            tensorChartComponentScalar (I := I) (M := M)
              g r s (S (φ j)).toCcTensor α Idx Jdx b)
          2 (riemannianVolumeMeasure (I := I) (M := M) g) ≤ ε := by
  have hε_half : (0 : ℝ≥0∞) < ε / 2 := ENNReal.div_pos hε.ne' (by norm_num)
  have h_eventually :
      ∀ᶠ j in Filter.atTop, eLpNorm
          (fun b => tensorChartComponentScalar (I := I) (M := M)
              g r s (S (φ j)).toCcTensor α Idx Jdx b - u_lim b)
          2 (riemannianVolumeMeasure (I := I) (M := M) g) ≤ ε / 2 := by
    have h_open : (Set.Iic (ε / 2)) ∈ 𝓝 (0 : ℝ≥0∞) :=
      Iic_mem_nhds hε_half
    exact h_tendsto h_open
  rcases (Filter.eventually_atTop.mp h_eventually) with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro i hi j hj
  have h_tri := eLpNorm_diff_le_via_common_limit
    (I := I) (M := M) g r s (S (φ i)).toCcTensor (S (φ j)).toCcTensor
    α Idx Jdx (u_lim := u_lim)
  have h_i_le : eLpNorm
      (fun b => tensorChartComponentScalar (I := I) (M := M)
          g r s (S (φ i)).toCcTensor α Idx Jdx b - u_lim b)
      2 (riemannianVolumeMeasure (I := I) (M := M) g) ≤ ε / 2 := hN i hi
  have h_j_le : eLpNorm
      (fun b => tensorChartComponentScalar (I := I) (M := M)
          g r s (S (φ j)).toCcTensor α Idx Jdx b - u_lim b)
      2 (riemannianVolumeMeasure (I := I) (M := M) g) ≤ ε / 2 := hN j hj
  have h_sum : eLpNorm
        (fun b => tensorChartComponentScalar (I := I) (M := M)
            g r s (S (φ i)).toCcTensor α Idx Jdx b - u_lim b)
        2 (riemannianVolumeMeasure (I := I) (M := M) g) +
      eLpNorm
        (fun b => tensorChartComponentScalar (I := I) (M := M)
            g r s (S (φ j)).toCcTensor α Idx Jdx b - u_lim b)
        2 (riemannianVolumeMeasure (I := I) (M := M) g) ≤ ε / 2 + ε / 2 :=
    add_le_add h_i_le h_j_le
  have h_half : ε / 2 + ε / 2 = ε := ENNReal.add_halves ε
  exact h_tri.trans (h_sum.trans (le_of_eq h_half))

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma tensorL2_diff_sq_le_const_mul_sum_componentDiff_sq
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S₁ S₂ : SmoothCcTensor g r s),
        ‖(S₁ - S₂ : SmoothCcTensor g r s)‖ ^ 2 ≤
          C *
            ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
              ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
                ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
                  ((eLpNorm
                      (fun b => tensorChartComponentScalar (I := I) (M := M)
                          g r s S₁ α Idx Jdx b -
                        tensorChartComponentScalar (I := I) (M := M)
                          g r s S₂ α Idx Jdx b) 2
                      (riemannianVolumeMeasure (I := I) (M := M) g)).toReal)
                    ^ 2 := by
  classical
  obtain ⟨C, hC_nn, h_bound⟩ :=
    tensorL2Norm_sq_le_const_mul_sum_componentL2Norm_sq
      (I := I) (M := M) g r s
  refine ⟨C, hC_nn, ?_⟩
  intro S₁ S₂
  have h := h_bound (S₁ - S₂)
  rw [SmoothCcTensor.norm_def]
  refine h.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hC_nn
  refine Finset.sum_le_sum fun α _ => ?_
  refine Finset.sum_le_sum fun Idx _ => ?_
  refine Finset.sum_le_sum fun Jdx _ => ?_
  have h_sub :=
    tensorChartComponentScalar_sub (I := I) (M := M)
      g r s S₁ S₂ α Idx Jdx
  rw [h_sub]

private lemma cauchySeq_tensorL2_of_componentBounded
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    {S : ℕ → SmoothCcTensorH1 g r s}
    {R : ℝ}
    (hu_bdd : ∀ (α : M)
        (Idx : Fin r → Fin (Module.finrank ℝ E))
        (Jdx : Fin s → Fin (Module.finrank ℝ E)) (n : ℕ),
      wkpNormChart (I := I) (M := M) 1 2
          (tensorChartComponentScalar (I := I) (M := M)
            g r s (S n).toCcTensor α Idx Jdx) ≤
        ENNReal.ofReal R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      CauchySeq
        (fun j =>
          ((S (φ j)).toCcTensor : TensorL2 r s g)) := by
  classical
  obtain ⟨φ, hφ_mono, h_per_triple⟩ :=
    tensorChartComponent_rellich_extraction (I := I) (M := M) g r s
      (S := S) (R := R) hu_bdd
  refine ⟨φ, hφ_mono, ?_⟩
  obtain ⟨C, hC_nn, h_const_bound⟩ :=
    tensorL2_diff_sq_le_const_mul_sum_componentDiff_sq
      (I := I) (M := M) g r s
  rw [Metric.cauchySeq_iff]
  intro ε hε
  set Sf : Finset M := chartAtlasPOUFinset (I := I) (M := M)
  set K : ℕ := Sf.card *
      ((Finset.univ : Finset (Fin r → Fin (Module.finrank ℝ E))).card) *
      ((Finset.univ : Finset (Fin s → Fin (Module.finrank ℝ E))).card)
  set δ : ℝ := (ε / 2) / Real.sqrt ((C + 1) * (K + 1 : ℝ))
  have hCK_pos : 0 < (C + 1) * (K + 1 : ℝ) :=
    mul_pos (by linarith) (by positivity)
  have h_sqrt_pos : 0 < Real.sqrt ((C + 1) * (K + 1 : ℝ)) :=
    Real.sqrt_pos.mpr hCK_pos
  have hε_half_pos : 0 < ε / 2 := by positivity
  have hδ_pos : 0 < δ := div_pos hε_half_pos h_sqrt_pos
  have hδ_ennreal_pos : (0 : ℝ≥0∞) < ENNReal.ofReal δ := by
    rw [ENNReal.ofReal_pos]; exact hδ_pos
  have h_per_N : ∀ α ∈ Sf,
      ∀ (Idx : Fin r → Fin (Module.finrank ℝ E))
        (Jdx : Fin s → Fin (Module.finrank ℝ E)),
        ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N,
          eLpNorm
              (fun b => tensorChartComponentScalar (I := I) (M := M)
                  g r s (S (φ i)).toCcTensor α Idx Jdx b -
                tensorChartComponentScalar (I := I) (M := M)
                  g r s (S (φ j)).toCcTensor α Idx Jdx b)
              2 (riemannianVolumeMeasure (I := I) (M := M) g) ≤
            ENNReal.ofReal δ := by
    intro α hα Idx Jdx
    obtain ⟨u_lim, _, h_tendsto⟩ :=
      h_per_triple α hα Idx Jdx
    exact eLpNorm_diff_tendsto_zero_of_tendsto_zero
      (I := I) (M := M) g r s (S := S) α Idx Jdx (φ := φ)
      (u_lim := u_lim) h_tendsto
      (ENNReal.ofReal δ) hδ_ennreal_pos
  let triples : Finset (M × (Fin r → Fin (Module.finrank ℝ E)) ×
      (Fin s → Fin (Module.finrank ℝ E))) :=
    Sf ×ˢ ((Finset.univ : Finset (Fin r → Fin (Module.finrank ℝ E))) ×ˢ
      (Finset.univ : Finset (Fin s → Fin (Module.finrank ℝ E))))
  choose N hN using fun (t : M × (Fin r → Fin (Module.finrank ℝ E)) ×
      (Fin s → Fin (Module.finrank ℝ E))) (ht : t ∈ triples) =>
    h_per_N t.1
      (by
        simp only [triples, Finset.mem_product] at ht
        exact ht.1) t.2.1 t.2.2
  let Nmax : ℕ := triples.attach.sup (fun ⟨t, ht⟩ => N t ht)
  refine ⟨Nmax, ?_⟩
  intro i hi j hj
  rw [dist_eq_norm,
    show ((S (φ i)).toCcTensor : TensorL2 r s g) -
            ((S (φ j)).toCcTensor : TensorL2 r s g) =
          (((S (φ i)).toCcTensor - (S (φ j)).toCcTensor :
              SmoothCcTensor g r s) : TensorL2 r s g) from
      (UniformSpace.Completion.coe_sub _ _).symm,
    UniformSpace.Completion.norm_coe]
  have h_norm_sq_le :=
    h_const_bound (S (φ i)).toCcTensor (S (φ j)).toCcTensor
  have h_K_delta_sq_eq :
      ∑ _α ∈ Sf, ∑ _Idx : Fin r → Fin (Module.finrank ℝ E),
          ∑ _Jdx : Fin s → Fin (Module.finrank ℝ E), δ ^ 2 =
        (K : ℝ) * δ ^ 2 := by
    simp only [Finset.sum_const, nsmul_eq_mul]
    change (Sf.card : ℝ) *
        (((Finset.univ : Finset (Fin r → Fin (Module.finrank ℝ E))).card : ℝ) *
          (((Finset.univ : Finset (Fin s → Fin (Module.finrank ℝ E))).card : ℝ) *
            δ ^ 2)) =
        ((Sf.card *
            (Finset.univ : Finset (Fin r → Fin (Module.finrank ℝ E))).card *
            (Finset.univ : Finset (Fin s → Fin (Module.finrank ℝ E))).card : ℕ) : ℝ) *
          δ ^ 2
    push_cast
    ring
  have h_sum_le :
      ∑ α ∈ Sf, ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
        ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
          ((eLpNorm
              (fun b => tensorChartComponentScalar (I := I) (M := M)
                  g r s (S (φ i)).toCcTensor α Idx Jdx b -
                tensorChartComponentScalar (I := I) (M := M)
                  g r s (S (φ j)).toCcTensor α Idx Jdx b) 2
              (riemannianVolumeMeasure (I := I) (M := M) g)).toReal) ^ 2 ≤
        (K : ℝ) * δ ^ 2 := by
    rw [← h_K_delta_sq_eq]
    refine Finset.sum_le_sum fun α hα => ?_
    refine Finset.sum_le_sum fun Idx _ => ?_
    refine Finset.sum_le_sum fun Jdx _ => ?_
    have ht_mem : (α, Idx, Jdx) ∈ triples :=
      Finset.mem_product.mpr ⟨hα,
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
    have h_N_le_Nmax : N (α, Idx, Jdx) ht_mem ≤ Nmax := by
      have := Finset.le_sup (s := triples.attach)
        (f := fun x : { x // x ∈ triples } => N x.1 x.2)
        (b := ⟨(α, Idx, Jdx), ht_mem⟩) (Finset.mem_attach _ _)
      simpa [Nmax] using this
    have h_eLp_le := hN (α, Idx, Jdx) ht_mem i
      (h_N_le_Nmax.trans hi) j (h_N_le_Nmax.trans hj)
    have h_toReal_le : (eLpNorm
        (fun b => tensorChartComponentScalar (I := I) (M := M)
            g r s (S (φ i)).toCcTensor α Idx Jdx b -
          tensorChartComponentScalar (I := I) (M := M)
            g r s (S (φ j)).toCcTensor α Idx Jdx b) 2
        (riemannianVolumeMeasure (I := I) (M := M) g)).toReal ≤ δ := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_eLp_le
      rw [ENNReal.toReal_ofReal hδ_pos.le] at this
      exact this
    have h_toReal_nn : 0 ≤ (eLpNorm
        (fun b => tensorChartComponentScalar (I := I) (M := M)
            g r s (S (φ i)).toCcTensor α Idx Jdx b -
          tensorChartComponentScalar (I := I) (M := M)
            g r s (S (φ j)).toCcTensor α Idx Jdx b) 2
        (riemannianVolumeMeasure (I := I) (M := M) g)).toReal :=
      ENNReal.toReal_nonneg
    nlinarith [h_toReal_le, h_toReal_nn, hδ_pos.le, sq_nonneg δ]
  have h_norm_sq_le' :
      ‖((S (φ i)).toCcTensor - (S (φ j)).toCcTensor :
          SmoothCcTensor g r s)‖ ^ 2 ≤ C * ((K : ℝ) * δ ^ 2) := by
    refine h_norm_sq_le.trans ?_
    exact mul_le_mul_of_nonneg_left h_sum_le hC_nn
  have h_norm_lt : ‖((S (φ i)).toCcTensor - (S (φ j)).toCcTensor :
      SmoothCcTensor g r s)‖ < ε := by
    have h_norm_nn : 0 ≤ ‖((S (φ i)).toCcTensor - (S (φ j)).toCcTensor :
        SmoothCcTensor g r s)‖ := norm_nonneg _
    have h_eps_sq_pos : 0 < ε ^ 2 := sq_pos_of_pos hε
    have h_target_sq : C * ((K : ℝ) * δ ^ 2) ≤ (ε / 2) ^ 2 := by
      have hδ_sq : δ ^ 2 = (ε / 2) ^ 2 / ((C + 1) * (K + 1 : ℝ)) := by
        change ((ε / 2) / Real.sqrt ((C + 1) * (K + 1 : ℝ))) ^ 2 =
          (ε / 2) ^ 2 / ((C + 1) * (K + 1 : ℝ))
        rw [div_pow, Real.sq_sqrt hCK_pos.le]
      rw [hδ_sq]
      have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      have h_C_K_le : C * (K : ℝ) ≤ (C + 1) * (K + 1 : ℝ) := by
        nlinarith [hC_nn, hK_nn]
      have h_C_step : C * ((K : ℝ) * ((ε / 2) ^ 2 / ((C + 1) * (K + 1 : ℝ)))) =
          (C * (K : ℝ) / ((C + 1) * (K + 1 : ℝ))) * (ε / 2) ^ 2 := by ring
      rw [h_C_step]
      have h_ratio_le : C * (K : ℝ) / ((C + 1) * (K + 1 : ℝ)) ≤ 1 :=
        (div_le_one hCK_pos).mpr h_C_K_le
      have hε_half_sq_nn : 0 ≤ (ε / 2) ^ 2 := sq_nonneg _
      nlinarith [h_ratio_le, hε_half_sq_nn,
        mul_le_mul_of_nonneg_right h_ratio_le hε_half_sq_nn]
    have h_sq_le : ‖((S (φ i)).toCcTensor - (S (φ j)).toCcTensor :
        SmoothCcTensor g r s)‖ ^ 2 ≤ (ε / 2) ^ 2 :=
      h_norm_sq_le'.trans h_target_sq
    have h_norm_le : ‖((S (φ i)).toCcTensor - (S (φ j)).toCcTensor :
        SmoothCcTensor g r s)‖ ≤ ε / 2 :=
      abs_le_of_sq_le_sq' h_sq_le hε_half_pos.le |>.2
    linarith [h_norm_le, hε.le]
  exact h_norm_lt

theorem tensorH1Compl_to_tensorL2_relatively_compact
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    {S : ℕ → SmoothCcTensorH1 g r s} {R : ℝ}
    (hu_bdd : ∀ (α : M)
        (Idx : Fin r → Fin (Module.finrank ℝ E))
        (Jdx : Fin s → Fin (Module.finrank ℝ E)) (n : ℕ),
      wkpNormChart (I := I) (M := M) 1 2
          (tensorChartComponentScalar (I := I) (M := M)
            g r s (S n).toCcTensor α Idx Jdx) ≤
        ENNReal.ofReal R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ T_lim : TensorL2 r s g,
        Filter.Tendsto
          (fun j =>
            ‖TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                (smoothToTensorH1Compl (I := I) (M := M) g r s
                  (S (φ j))) - T_lim‖)
          Filter.atTop (𝓝 0) := by
  classical
  obtain ⟨φ, hφ_mono, h_cauchy⟩ :=
    cauchySeq_tensorL2_of_componentBounded
      (I := I) (M := M) g r s (S := S) (R := R) hu_bdd
  obtain ⟨T_lim, h_tendsto_T⟩ := cauchySeq_tendsto_of_complete h_cauchy
  refine ⟨φ, hφ_mono, T_lim, ?_⟩
  have h_norm_tendsto : Filter.Tendsto
      (fun j => ‖((S (φ j)).toCcTensor : TensorL2 r s g) - T_lim‖)
      Filter.atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp h_tendsto_T
  refine Filter.Tendsto.congr (fun j => ?_) h_norm_tendsto
  rw [TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe
    (I := I) (M := M) g r s (S (φ j))]

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/Rellich/TensorL2SubsequenceExtraction.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/Spectrum/CompactInclusion.lean ======
section


noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev.Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma norm_TensorH1ComplToTensorL2_apply_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (v : TensorH1Compl g r s) :
    ‖TensorH1ComplToTensorL2 (I := I) (M := M) g r s v‖ ≤ ‖v‖ := by
  refine UniformSpace.Completion.induction_on (α := SmoothCcTensorH1 g r s) v ?_ ?_
  · have h_cont_lhs : Continuous (fun w : TensorH1Compl g r s =>
        ‖TensorH1ComplToTensorL2 (I := I) (M := M) g r s w‖) :=
      (TensorH1ComplToTensorL2 (I := I) (M := M) g r s).continuous.norm
    have h_cont_rhs : Continuous (fun w : TensorH1Compl g r s => ‖w‖) :=
      continuous_norm
    exact isClosed_le h_cont_lhs h_cont_rhs
  · intro a
    have h_eq : TensorH1ComplToTensorL2 (I := I) (M := M) g r s
          ((a : TensorH1Compl g r s)) =
        (a.toCcTensor : TensorL2 r s g) := by
      have h := TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe
        (I := I) (M := M) g r s a
      simpa using h
    have h_norm : ‖((a : TensorH1Compl g r s) : TensorH1Compl g r s)‖ = ‖a‖ :=
      UniformSpace.Completion.norm_coe a
    rw [h_eq, h_norm]
    have h_coe_norm :
        ‖(a.toCcTensor : TensorL2 r s g)‖ = ‖a.toCcTensor‖ :=
      UniformSpace.Completion.norm_coe _
    rw [h_coe_norm]
    exact SmoothCcTensorH1.l2Norm_le_h1Norm (I := I) (M := M) a


omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma denseRange_smoothToTensorH1Compl
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    DenseRange (smoothToTensorH1Compl (I := I) (M := M) g r s) := by
  change DenseRange (UniformSpace.Completion.toComplL :
      SmoothCcTensorH1 g r s →L[ℝ] TensorH1Compl g r s)
  rw [show (UniformSpace.Completion.toComplL :
        SmoothCcTensorH1 g r s → TensorH1Compl g r s) =
      ((↑) : SmoothCcTensorH1 g r s →
        UniformSpace.Completion (SmoothCcTensorH1 g r s)) from
      UniformSpace.Completion.coe_toComplL]
  exact UniformSpace.Completion.denseRange_coe


omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma exists_smooth_close_to_TensorH1
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (v : TensorH1Compl g r s) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : SmoothCcTensorH1 g r s,
      ‖v - smoothToTensorH1Compl (I := I) (M := M) g r s S‖ < δ := by
  have h_dense : DenseRange (smoothToTensorH1Compl (I := I) (M := M) g r s) :=
    denseRange_smoothToTensorH1Compl (I := I) (M := M) g r s
  rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall] at h_dense
  have hv_in : v ∈ closure
      (Set.range (smoothToTensorH1Compl (I := I) (M := M) g r s)) :=
    h_dense v
  rw [Metric.mem_closure_iff] at hv_in
  obtain ⟨q, ⟨S, hS_eq⟩, hS_close⟩ := hv_in δ hδ
  refine ⟨S, ?_⟩
  rw [show smoothToTensorH1Compl (I := I) (M := M) g r s S = q from hS_eq]
  rw [dist_eq_norm] at hS_close
  exact hS_close

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/Spectrum/CompactInclusion.lean ======
