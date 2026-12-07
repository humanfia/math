-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Sobolev/Chart/BanachCompleteness/BanachManifold.lean, DifferentialGeometry/Analysis/Sobolev/Approximation/Density/FirstOrder.lean, DifferentialGeometry/Analysis/Sobolev/Manifold/Morrey/Basic.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.UniformSpace.UniformEmbedding
import Submission.DG.Analysis.Sobolev.Chart.AtlasNorm.Atlas
import Submission.DG.Analysis.Sobolev.Chart.BanachCompleteness.CompletenessLp
import Submission.DG.Analysis.Sobolev.Chart.ChartTransition.MeasurablePullback
import Submission.DG.Analysis.Sobolev.Euclidean.Completeness.IteratedSobolevBanach
import Submission.DG.Analysis.Integration.Measure.Chart.MeasureComparison
import Submission.DG.Analysis.Sobolev.Manifold.Measure.UniformChartComparison
import Submission.DG.Analysis.Sobolev.Approximation.Density.Smooth
import Submission.DG.Analysis.Sobolev.Tools.StrictStrongSupport
import Submission.DG.Analysis.Sobolev.Euclidean.SupportAndDomain.CrossChartBoundStrictMemWkp
import Submission.DG.Analysis.Sobolev.Euclidean.Embedding.Morrey.Basic
import Submission.DG.Analysis.Sobolev.Intrinsic.Equivalence.Basic
import Submission.DG.Analysis.Sobolev.Manifold.Embedding.Basic
import Submission.DG.Analysis.Sobolev.Manifold.Embedding.Subcritical
import Submission.DG.Analysis.Sobolev.Manifold.Rellich.Compactness
import Submission.DG.Analysis.Integration.Measure.Family.Basic
import Submission.DG.Analysis.Integration.Measure.Riemannian.Basic

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Chart/BanachCompleteness/BanachManifold.lean ======
section


noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold Function
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

section
variable [NeZero (Module.finrank ℝ E)]

omit [NeZero (Module.finrank ℝ E)] in
theorem wkpNormChart_cauchy_of_seminormCauchySeq
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    {k : ℕ} {p : ℝ≥0∞} {hp : 1 ≤ p}
    {f : ℕ → WkpChart (I := I) (M := M) k p hp}
    (hf : CauchySeq f) :
    ∀ ε > 0, ∃ N, ∀ m n, N ≤ m → N ≤ n →
      wkpNormChart (I := I) (M := M) k p
        (fun x => wkpChartFun (f m) x - wkpChartFun (f n) x) ≤
        ENNReal.ofReal ε := by
  intro ε hε_pos
  rw [Metric.cauchySeq_iff] at hf
  obtain ⟨N, hN⟩ := hf ε hε_pos
  refine ⟨N, ?_⟩
  intro m n hm hn
  have hdist := hN m hm n hn
  rw [dist_eq_norm] at hdist
  have h_norm_eq : ‖f m - f n‖ =
      (wkpNormChart (I := I) (M := M) k p (wkpChartFun (f m - f n))).toReal := rfl
  rw [h_norm_eq] at hdist
  have h_sub_val :
      wkpChartFun (f m - f n) =
        fun x => wkpChartFun (f m) x - wkpChartFun (f n) x := by
    ext x; rfl
  rw [h_sub_val] at hdist
  have h_lt_top : wkpNormChart (I := I) (M := M) k p
      (fun x => wkpChartFun (f m) x - wkpChartFun (f n) x) < ⊤ :=
    wkpNormChart_lt_top_of_memWkpChart (I := I) (M := M) hp
      (MemWkpChart_sub (I := I) (M := M) hp
        (wkpChartFun_memWkpChart (f m)) (wkpChartFun_memWkpChart (f n)))
  have h_ne_top : wkpNormChart (I := I) (M := M) k p
      (fun x => wkpChartFun (f m) x - wkpChartFun (f n) x) ≠ ⊤ := h_lt_top.ne
  rw [← ENNReal.ofReal_toReal h_ne_top]
  exact ENNReal.ofReal_le_ofReal hdist.le

omit [NeZero (Module.finrank ℝ E)] in
theorem chartPushed_cauchy_of_wkpNormChart_cauchy
    [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    {k : ℕ} {p : ℝ≥0∞} {hp : 1 ≤ p}
    {f : ℕ → WkpChart (I := I) (M := M) k p hp}
    (h_cauchy : ∀ ε > 0, ∃ N, ∀ m n, N ≤ m → N ≤ n →
      wkpNormChart (I := I) (M := M) k p
        (fun x => wkpChartFun (f m) x - wkpChartFun (f n) x) ≤
        ENNReal.ofReal ε)
    (α : M) :
    ∀ ε > 0, ∃ N, ∀ m n, N ≤ m → N ≤ n →
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) k p
        (fun y => chartPushed (I := I) (M := M)
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α
          (wkpChartFun (f m)) y -
          chartPushed (I := I) (M := M)
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α
            (wkpChartFun (f n)) y)
        (chartTargetEuclid (I := I) (M := M) α) ≤ ENNReal.ofReal ε := by
  intro ε hε_pos
  obtain ⟨N, hN⟩ := h_cauchy ε hε_pos
  refine ⟨N, ?_⟩
  intro m n hm hn
  have h_le := hN m n hm hn
  have h_chartPushed_eq : (fun y => chartPushed (I := I) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α
        (wkpChartFun (f m)) y -
        chartPushed (I := I) (M := M)
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α
          (wkpChartFun (f n)) y) =
      chartPushed (I := I) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α
        (fun x => wkpChartFun (f m) x - wkpChartFun (f n) x) := by
    funext y
    unfold chartPushed
    ring
  rw [h_chartPushed_eq]
  unfold wkpNormChart at h_le
  have h_summand_le_tsum :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) k p
        (chartPushed (I := I) (M := M)
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α
          (fun x => wkpChartFun (f m) x - wkpChartFun (f n) x))
        (chartTargetEuclid (I := I) (M := M) α) ≤
      ∑' α' : M,
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) k p
          (chartPushed (I := I) (M := M)
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α'
            (fun x => wkpChartFun (f m) x - wkpChartFun (f n) x))
          (chartTargetEuclid (I := I) (M := M) α') :=
    ENNReal.le_tsum (f := fun α' : M =>
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) k p
        (chartPushed (I := I) (M := M)
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α'
          (fun x => wkpChartFun (f m) x - wkpChartFun (f n) x))
        (chartTargetEuclid (I := I) (M := M) α')) α
  exact le_trans h_summand_le_tsum h_le

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_chart_limit
    [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    {k : ℕ} {p : ℝ≥0∞} (hp_one : 1 ≤ p)
    {hp : 1 ≤ p}
    {f : ℕ → WkpChart (I := I) (M := M) k p hp}
    (h_cauchy : ∀ ε > 0, ∃ N, ∀ m n, N ≤ m → N ≤ n →
      wkpNormChart (I := I) (M := M) k p
        (fun x => wkpChartFun (f m) x - wkpChartFun (f n) x) ≤
        ENNReal.ofReal ε)
    (α : M) :
    ∃ v_α : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ,
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) k p v_α
        (chartTargetEuclid (I := I) (M := M) α) ∧
      Tendsto
        (fun n =>
          DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
            (d := Module.finrank ℝ E) k p
            (fun y => chartPushed (I := I) (M := M)
              (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α
              (wkpChartFun (f n)) y - v_α y)
            (chartTargetEuclid (I := I) (M := M) α))
        atTop (𝓝 0) := by
  have h_chart_cauchy := chartPushed_cauchy_of_wkpNormChart_cauchy
    (I := I) (M := M) (hp := hp) h_cauchy α
  have h_chart_mem : ∀ n,
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) k p
        (chartPushed (I := I) (M := M)
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α
          (wkpChartFun (f n)))
        (chartTargetEuclid (I := I) (M := M) α) := fun n =>
    (wkpChartFun_memWkpChart (f n)) α
  exact DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.exists_limit_of_wkpNorm_cauchy
    (chartTargetEuclid_isOpen (I := I) (M := M) α)
    k p hp_one h_chart_mem h_chart_cauchy

noncomputable def chartLimit
    [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    {k : ℕ} {p : ℝ≥0∞} (hp_one : 1 ≤ p)
    {hp : 1 ≤ p}
    {f : ℕ → WkpChart (I := I) (M := M) k p hp}
    (h_cauchy : ∀ ε > 0, ∃ N, ∀ m n, N ≤ m → N ≤ n →
      wkpNormChart (I := I) (M := M) k p
        (fun x => wkpChartFun (f m) x - wkpChartFun (f n) x) ≤
        ENNReal.ofReal ε)
    (α : M) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  (exists_chart_limit (I := I) (M := M) hp_one h_cauchy α).choose

omit [NeZero (Module.finrank ℝ E)] in
lemma chartLimit_memWkp
    [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    {k : ℕ} {p : ℝ≥0∞} (hp_one : 1 ≤ p)
    {hp : 1 ≤ p}
    {f : ℕ → WkpChart (I := I) (M := M) k p hp}
    (h_cauchy : ∀ ε > 0, ∃ N, ∀ m n, N ≤ m → N ≤ n →
      wkpNormChart (I := I) (M := M) k p
        (fun x => wkpChartFun (f m) x - wkpChartFun (f n) x) ≤
        ENNReal.ofReal ε)
    (α : M) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) k p
      (chartLimit (I := I) (M := M) hp_one h_cauchy α)
      (chartTargetEuclid (I := I) (M := M) α) :=
  (exists_chart_limit (I := I) (M := M) hp_one h_cauchy α).choose_spec.1

omit [NeZero (Module.finrank ℝ E)] in
lemma chartLimit_tendsto
    [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    {k : ℕ} {p : ℝ≥0∞} (hp_one : 1 ≤ p)
    {hp : 1 ≤ p}
    {f : ℕ → WkpChart (I := I) (M := M) k p hp}
    (h_cauchy : ∀ ε > 0, ∃ N, ∀ m n, N ≤ m → N ≤ n →
      wkpNormChart (I := I) (M := M) k p
        (fun x => wkpChartFun (f m) x - wkpChartFun (f n) x) ≤
        ENNReal.ofReal ε)
    (α : M) :
    Tendsto
      (fun n =>
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) k p
          (fun y => chartPushed (I := I) (M := M)
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α
            (wkpChartFun (f n)) y -
            chartLimit (I := I) (M := M) hp_one h_cauchy α y)
          (chartTargetEuclid (I := I) (M := M) α))
      atTop (𝓝 0) :=
  (exists_chart_limit (I := I) (M := M) hp_one h_cauchy α).choose_spec.2

omit [NeZero (Module.finrank ℝ E)] in
lemma chartLimit_ae_zero
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    {k : ℕ} {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    {hp : 1 ≤ p}
    {f : ℕ → WkpChart (I := I) (M := M) k p hp}
    (h_cauchy : ∀ ε > 0, ∃ N, ∀ m n, N ≤ m → N ≤ n →
      wkpNormChart (I := I) (M := M) k p
        (fun x => wkpChartFun (f m) x - wkpChartFun (f n) x) ≤
        ENNReal.ofReal ε)
    (α : M) :
    chartLimit (I := I) (M := M) hp_one h_cauchy α
      =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).restrict
        (chartTargetEuclid (I := I) (M := M) α \
          toEuclidean ''
            ((extChartAt I α) ''
              (tsupport
                ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α : M → ℝ))))]
        0 := by
  classical
  have h_v := chartLimit_tendsto (I := I) (M := M)
    hp_one h_cauchy α
  have h_eLp : Tendsto
      (fun n => eLpNorm
        (fun y => chartPushed (I := I) (M := M)
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α
          (wkpChartFun (f n)) y -
          chartLimit (I := I) (M := M) hp_one h_cauchy α y)
        p (volume.restrict (chartTargetEuclid (I := I) (M := M) α)))
      atTop (𝓝 0) := by
    rw [ENNReal.tendsto_atTop_zero]
    intro ε hε_pos
    rw [ENNReal.tendsto_atTop_zero] at h_v
    obtain ⟨N, hN⟩ := h_v ε hε_pos
    refine ⟨N, ?_⟩
    intro n hn
    have h_eLp_le_wkp :=
      DifferentialGeometry.Analysis.Sobolev.Euclidean.eLpNorm_iterWeakPartial_le_wkpNorm
        (d := Module.finrank ℝ E) (k := k) p
        (fun y => chartPushed (I := I) (M := M)
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α
          (wkpChartFun (f n)) y -
          chartLimit (I := I) (M := M) hp_one h_cauchy α y)
        (chartTargetEuclid (I := I) (M := M) α) 0 (Nat.zero_le _) ![]
    rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.iterWeakPartial_zero]
      at h_eLp_le_wkp
    exact le_trans h_eLp_le_wkp (hN n hn)
  have hp_zero : p ≠ 0 := by
    intro h
    rw [h] at hp_one
    exact absurd hp_one (by norm_num : ¬ ((1 : ℝ≥0∞) ≤ 0))
  have h_meas : TendstoInMeasure
      (volume.restrict (chartTargetEuclid (I := I) (M := M) α))
      (fun n => chartPushed (I := I) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α
        (wkpChartFun (f n)))
      atTop (chartLimit (I := I) (M := M) hp_one h_cauchy α) :=
    tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top hp_zero hp_top h_eLp
  obtain ⟨ns, _hns, h_ae⟩ := h_meas.exists_seq_tendsto_ae
  have hK_compact : IsCompact
      (toEuclidean ''
        ((extChartAt I α) ''
          (tsupport
            ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α : M → ℝ)))) := by
    have h_tsupport : IsCompact
        (tsupport
          ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α : M → ℝ)) :=
      (isClosed_tsupport _).isCompact
    have h_sub :
        tsupport
            ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α : M → ℝ) ⊆
          (extChartAt I α).source := by
      intro x hx
      have hx_source : x ∈ (chartAt H α).source :=
        DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I M α hx
      rwa [extChartAt_source]
    have h_chart_image : IsCompact
        ((extChartAt I α) ''
          (tsupport
            ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α : M → ℝ))) :=
      h_tsupport.image_of_continuousOn ((continuousOn_extChartAt α).mono h_sub)
    exact h_chart_image.image toEuclidean.continuous
  have h_off_meas : MeasurableSet
      (chartTargetEuclid (I := I) (M := M) α \
        toEuclidean ''
          ((extChartAt I α) ''
            (tsupport
              ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α : M → ℝ)))) :=
    (chartTargetEuclid_measurableSet (I := I) (M := M) α).diff
      hK_compact.measurableSet
  have h_ae_off :
      ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).restrict
        (chartTargetEuclid (I := I) (M := M) α \
          toEuclidean ''
            ((extChartAt I α) ''
              (tsupport
                ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α : M → ℝ)))),
        Tendsto
          (fun i => chartPushed (I := I) (M := M)
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α
            (wkpChartFun (f (ns i))) y)
          atTop
          (𝓝 (chartLimit (I := I) (M := M) hp_one h_cauchy α y)) :=
    h_ae.filter_mono
      (ae_mono (Measure.restrict_mono_set volume Set.sdiff_subset))
  filter_upwards [h_ae_off, ae_restrict_mem h_off_meas] with y hy_tendsto hy_off
  have hzero : ∀ i, chartPushed (I := I) (M := M)
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α
      (wkpChartFun (f (ns i))) y = 0 := by
    intro i
    exact chartPushed_support_subset_compact_in_target (I := I) (M := M)
      α (wkpChartFun (f (ns i))) y hy_off.1 hy_off.2
  exact tendsto_nhds_unique hy_tendsto
    (by
      simp only [hzero]
      change Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (0 : ℝ))
      exact tendsto_const_nhds)

noncomputable def manifoldLimitFun
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    {k : ℕ} {p : ℝ≥0∞} (hp_one : 1 ≤ p)
    {hp : 1 ≤ p}
    {f : ℕ → WkpChart (I := I) (M := M) k p hp}
    (h_cauchy : ∀ ε > 0, ∃ N, ∀ m n, N ≤ m → N ≤ n →
      wkpNormChart (I := I) (M := M) k p
        (fun x => wkpChartFun (f m) x - wkpChartFun (f n) x) ≤
        ENNReal.ofReal ε) : M → ℝ :=
  fun x =>
    ∑ β ∈ DifferentialGeometry.Integral.Measure.chartAtlasPOUFinset (I := I) (M := M),
      pullbackToManifold (I := I) β
        (chartLimit (I := I) (M := M) hp_one h_cauchy β) x

omit [NeZero (Module.finrank ℝ E)] in
lemma wkpChartFun_eq_finset_sum_pullback
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    {k : ℕ} {p : ℝ≥0∞} {hp : 1 ≤ p}
    (u : WkpChart (I := I) (M := M) k p hp) :
    (fun x : M => wkpChartFun u x) =
      fun x =>
        ∑ β ∈ DifferentialGeometry.Integral.Measure.chartAtlasPOUFinset
            (I := I) (M := M),
          pullbackToManifold (I := I) β
            (chartPushed (I := I) (M := M)
              (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) β
              (wkpChartFun u)) x := by
  classical
  funext x
  have h_eq : ∀ β ∈ DifferentialGeometry.Integral.Measure.chartAtlasPOUFinset
        (I := I) (M := M),
      pullbackToManifold (I := I) β
          (chartPushed (I := I) (M := M)
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) β
            (wkpChartFun u)) x =
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M β : M → ℝ) x *
          wkpChartFun u x := by
    intro β _
    classical
    by_cases hxβ : x ∈ (chartAt H β).source
    · exact pullbackToManifold_chartPushed_apply_of_mem (I := I) β (wkpChartFun u) hxβ
    · rw [pullbackToManifold_apply_of_notMem (I := I) (α := β) _ hxβ]
      have h_subord :=
        DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate (I := I) (M := M)
      have h_tsupp : tsupport ((DifferentialGeometry.Integral.Measure.chartAtlasPOU
          I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ) ⊆ (chartAt H β).source := h_subord β
      have h_x_notin : x ∉ tsupport ((DifferentialGeometry.Integral.Measure.chartAtlasPOU
          I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ) := fun h => hxβ (h_tsupp h)
      have h_rho_zero :
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M β : M → ℝ) x = 0 :=
        image_eq_zero_of_notMem_tsupport h_x_notin
      rw [h_rho_zero]; ring
  rw [Finset.sum_congr rfl h_eq]
  have h_factor :
      ∑ β ∈ DifferentialGeometry.Integral.Measure.chartAtlasPOUFinset
        (I := I) (M := M),
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M β : M → ℝ) x *
          wkpChartFun u x =
      (∑ β ∈ DifferentialGeometry.Integral.Measure.chartAtlasPOUFinset
        (I := I) (M := M),
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M β : M → ℝ) x) *
        wkpChartFun u x := by
    rw [Finset.sum_mul]
  rw [h_factor]
  rw [chartAtlasPOU_finset_sum_eq_one (I := I) (M := M) x, one_mul]

end

end Chart
end Sobolev
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Chart/BanachCompleteness/BanachManifold.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Approximation/Density/FirstOrder.lean ======
section


noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold Function
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Chart

variable {E H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [IsManifold I ∞ M] in
lemma chartPullback_sub (α : M)
    (ψ₁ ψ₂ : EuclN → ℝ) :
    chartPullback I α (fun y => ψ₁ y - ψ₂ y) =
      fun x => chartPullback I α ψ₁ x - chartPullback I α ψ₂ x := by
  classical
  funext x
  by_cases hx : x ∈ (chartAt H α).source
  · simp [chartPullback_apply_of_mem (I := I) (M := M) α _ hx]
  · simp [chartPullback_apply_of_notMem (I := I) (M := M) α _ hx]

omit [IsManifold I ∞ M] in
lemma chartPullback_finset_sum (α : M)
    {ι : Type*} (S : Finset ι) (ψ : ι → EuclN → ℝ) :
    chartPullback I α (fun y => ∑ i ∈ S, ψ i y) =
      fun x => ∑ i ∈ S, chartPullback I α (ψ i) x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      funext x
      simp only [Finset.sum_empty]
      by_cases hx : x ∈ (chartAt H α).source
      · simp [chartPullback_apply_of_mem (I := I) (M := M) α _ hx]
      · simp [chartPullback_apply_of_notMem (I := I) (M := M) α _ hx]
  | insert i S hiS ih =>
      have h_eq : (fun y => ∑ j ∈ insert i S, ψ j y) =
          (fun y => ψ i y + ∑ j ∈ S, ψ j y) := by
        funext y; rw [Finset.sum_insert hiS]
      rw [h_eq, chartPullback_add (I := I) (M := M) α _ _, ih]
      funext x
      rw [Finset.sum_insert hiS]

lemma fun_eq_finset_sum_chartPullback_chartPushed
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    (u : M → ℝ) :
    (fun x : M => u x) =
      fun x =>
        ∑ α ∈ DifferentialGeometry.Integral.Measure.chartAtlasPOUFinset
            (I := I) (M := M),
          chartPullback I α
            (chartPushed (I := I) (M := M)
              (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α u) x := by
  classical
  funext x
  have h_eq : ∀ α ∈ DifferentialGeometry.Integral.Measure.chartAtlasPOUFinset
        (I := I) (M := M),
      chartPullback I α
          (chartPushed (I := I) (M := M)
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α u) x =
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α : M → ℝ) x *
          u x := by
    intro α _
    by_cases hxα : x ∈ (chartAt H α).source
    · rw [chartPullback_apply_of_mem (I := I) (M := M) α _ hxα]
      have hx_extchartsource : x ∈ (extChartAt I α).source := by
        rw [DifferentialGeometry.Integral.Measure.extChartAt_source_eq_chartAt_source
          (I := I) (M := M)]
        exact hxα
      have h_symm_toEucl : (toEuclidean (E := E)).symm
          ((toEuclidean (E := E)) ((extChartAt I α) x)) = (extChartAt I α) x :=
        (toEuclidean (E := E)).symm_apply_apply _
      have h_symm_extChart : (extChartAt I α).symm ((extChartAt I α) x) = x :=
        (extChartAt I α).left_inv hx_extchartsource
      unfold chartPushed
      rw [h_symm_toEucl, h_symm_extChart]
    · rw [chartPullback_apply_of_notMem (I := I) (M := M) α _ hxα]
      have h_subord :=
        DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate (I := I) (M := M)
      have h_tsupp : tsupport ((DifferentialGeometry.Integral.Measure.chartAtlasPOU
          I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) ⊆ (chartAt H α).source := h_subord α
      have h_x_notin : x ∉ tsupport ((DifferentialGeometry.Integral.Measure.chartAtlasPOU
          I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) := fun h => hxα (h_tsupp h)
      have h_rho_zero :
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α : M → ℝ) x = 0 :=
        image_eq_zero_of_notMem_tsupport h_x_notin
      rw [h_rho_zero]; ring
  rw [Finset.sum_congr rfl h_eq]
  rw [show (∑ α ∈ DifferentialGeometry.Integral.Measure.chartAtlasPOUFinset
      (I := I) (M := M),
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α : M → ℝ) x * u x) =
      (∑ α ∈ DifferentialGeometry.Integral.Measure.chartAtlasPOUFinset
        (I := I) (M := M),
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α : M → ℝ) x) * u x
      from by rw [Finset.sum_mul]]
  rw [chartAtlasPOU_finset_sum_eq_one (I := I) (M := M) x, one_mul]

private lemma exists_strict_strong_support_approx_with_compact_neighborhood
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ (⊤ : ℝ≥0∞))
    {u : M → ℝ} (hu : MemWkpChart (I := I) (M := M) 1 p u)
    (α : M) :
    ∃ K_α : Set M, IsCompact K_α ∧ K_α ⊆ (chartAt H α).source ∧
      tsupport ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
        : C^∞⟮I, M; ℝ⟯) : M → ℝ) ⊆ interior K_α ∧
      ∀ ε_per > 0,
        ∃ χ : EuclN → ℝ,
          ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
          tsupport χ ⊆
            (fun x : M => (toEuclidean (E := E)) (extChartAt I α x)) '' K_α ∧
          DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
            (d := Module.finrank ℝ E) 1 p
            (fun y => chartPushed (I := I) (M := M)
                (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α u y - χ y)
            (chartTargetEuclid (I := I) (M := M) α) ≤
            ENNReal.ofReal ε_per := by
  obtain ⟨K_α, hK_compact, hK_chart, h_tsupp_in_int_K, hχ⟩ :=
    exists_strict_strong_support_approx (I := I) (M := M) hp_one hp_top α
  refine ⟨K_α, hK_compact, hK_chart, h_tsupp_in_int_K, ?_⟩
  intro ε_per hε_per
  exact hχ hu ε_per hε_per

def tightenedChartPushed
    [T2Space M] [SigmaCompactSpace M]
    (α : M) (η_M : M → ℝ) (u : M → ℝ) : EuclN → ℝ :=
  fun y =>
    chartCutoffEuclidean (I := I) (M := M) α η_M y *
      chartPushed (I := I) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α u y

lemma chartPullback_tightenedChartPushed_eq
    [T2Space M] [SigmaCompactSpace M] (α : M) {η_M : M → ℝ}
    (hη_one_on_tsupport :
      ∀ x ∈ tsupport ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
        : C^∞⟮I, M; ℝ⟯) : M → ℝ), η_M x = 1)
    (u : M → ℝ) :
    chartPullback I α
        (tightenedChartPushed (I := I) (M := M) α η_M u) =
      chartPullback I α
        (chartPushed (I := I) (M := M)
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α u) := by
  classical
  funext x
  by_cases hxα : x ∈ (chartAt H α).source
  · rw [chartPullback_apply_of_mem (I := I) (M := M) α _ hxα]
    rw [chartPullback_apply_of_mem (I := I) (M := M) α _ hxα]
    set y : EuclN := (toEuclidean (E := E)) ((extChartAt I α) x) with hy_def
    change tightenedChartPushed (I := I) (M := M) α η_M u y =
      chartPushed (I := I) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α u y
    unfold tightenedChartPushed
    have hx_extsource : x ∈ (extChartAt I α).source := by
      rw [DifferentialGeometry.Integral.Measure.extChartAt_source_eq_chartAt_source
        (I := I) (M := M)]
      exact hxα
    have hy_target : y ∈ chartTargetEuclid (I := I) (M := M) α := by
      rw [hy_def]
      exact ⟨extChartAt I α x, (extChartAt I α).map_source hx_extsource, rfl⟩
    have h_symm_toEucl : (toEuclidean (E := E)).symm y = (extChartAt I α) x := by
      rw [hy_def, (toEuclidean (E := E)).symm_apply_apply]
    have h_symm_extChart : (extChartAt I α).symm
        ((toEuclidean (E := E)).symm y) = x := by
      rw [h_symm_toEucl, (extChartAt I α).left_inv hx_extsource]
    have h_chartPushed_eq : chartPushed (I := I) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α u y =
        ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) : M → ℝ) x * u x := by
      unfold chartPushed
      rw [h_symm_extChart]
    rw [h_chartPushed_eq]
    by_cases h_rho_zero :
        ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) : M → ℝ) x * u x = 0
    · rw [h_rho_zero]; ring
    · have h_rho_ne : ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) : M → ℝ) x ≠ 0 := by
        intro h0
        apply h_rho_zero
        rw [h0]; ring
      have hx_in_support : x ∈ Function.support
          ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
            : C^∞⟮I, M; ℝ⟯) : M → ℝ) := by
        simp only [Function.mem_support, ne_eq]; exact h_rho_ne
      have hx_in_tsupp : x ∈ tsupport
          ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
            : C^∞⟮I, M; ℝ⟯) : M → ℝ) := subset_tsupport _ hx_in_support
      have hy_in_image :
          y ∈ (fun x : M => (toEuclidean (E := E)) (extChartAt I α x)) ''
            tsupport ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
              : C^∞⟮I, M; ℝ⟯) : M → ℝ) := by
        refine ⟨x, hx_in_tsupp, ?_⟩
        rw [hy_def]
      have hηE_y : chartCutoffEuclidean (I := I) (M := M) α η_M y = 1 :=
        etaEuclid_eq_one_of_eta_eq_one (I := I) (M := M) α η_M
          hη_one_on_tsupport hy_in_image
      rw [hηE_y]; ring
  · rw [chartPullback_apply_of_notMem (I := I) (M := M) α _ hxα]
    rw [chartPullback_apply_of_notMem (I := I) (M := M) α _ hxα]

lemma tsupport_tightenedChartPushed_subset
    [T2Space M] [SigmaCompactSpace M] (α : M) {η_M : M → ℝ}
    (hη_compact : HasCompactSupport η_M)
    (hη_tsupp_chart : tsupport η_M ⊆ (chartAt H α).source)
    {K_α : Set M} (hη_tsupp_K : tsupport η_M ⊆ K_α)
    (u : M → ℝ) :
    tsupport (tightenedChartPushed (I := I) (M := M) α η_M u) ⊆
      (fun x : M => (toEuclidean (E := E)) (extChartAt I α x)) '' K_α := by
  classical
  have h_support_in_etaEuclid :
      tsupport (tightenedChartPushed (I := I) (M := M) α η_M u) ⊆
        tsupport (chartCutoffEuclidean (I := I) (M := M) α η_M) := by
    refine closure_mono ?_
    intro y hy
    simp only [Function.mem_support, ne_eq] at hy
    have hηE_ne : chartCutoffEuclidean (I := I) (M := M) α η_M y ≠ 0 := by
      intro h0
      apply hy
      change chartCutoffEuclidean (I := I) (M := M) α η_M y *
        chartPushed (I := I) (M := M)
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α u y = 0
      rw [h0]; ring
    exact Function.mem_support.mpr hηE_ne
  have h_etaEuclid_support :
      tsupport (chartCutoffEuclidean (I := I) (M := M) α η_M) ⊆
        (fun x : M => (toEuclidean (E := E)) (extChartAt I α x)) '' tsupport η_M :=
    tsupport_etaEuclid_subset_chartImage (I := I) (M := M) α η_M hη_compact hη_tsupp_chart
  have h_image_mono :
      (fun x : M => (toEuclidean (E := E)) (extChartAt I α x)) '' tsupport η_M ⊆
        (fun x : M => (toEuclidean (E := E)) (extChartAt I α x)) '' K_α :=
    Set.image_mono hη_tsupp_K
  exact h_support_in_etaEuclid.trans (h_etaEuclid_support.trans h_image_mono)

lemma tightenedChartPushed_eq_chartPushed_on_target
    [T2Space M] [SigmaCompactSpace M] (α : M) {η_M : M → ℝ}
    (hη_one_on_tsupport :
      ∀ x ∈ tsupport ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
        : C^∞⟮I, M; ℝ⟯) : M → ℝ), η_M x = 1)
    (u : M → ℝ) :
    ∀ y ∈ chartTargetEuclid (I := I) (M := M) α,
      tightenedChartPushed (I := I) (M := M) α η_M u y =
        chartPushed (I := I) (M := M)
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α u y := by
  intro y hy_target
  unfold tightenedChartPushed
  by_cases hf_zero : chartPushed (I := I) (M := M)
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α u y = 0
  · rw [hf_zero]; ring
  · have hy_in_image' :
        y ∈ (fun x : M => (toEuclidean (E := E)) (extChartAt I α x)) ''
          tsupport ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
            : C^∞⟮I, M; ℝ⟯) : M → ℝ) := by
      by_contra hy_off
      apply hf_zero
      have hy_off' : y ∉ chartImagePOUTsupport (I := I) (M := M) α := by
        intro h_in
        apply hy_off
        unfold chartImagePOUTsupport at h_in
        rcases h_in with ⟨z, ⟨x, hx_support, hxz⟩, hzy⟩
        exact ⟨x, hx_support, by rw [← hzy, ← hxz]⟩
      exact chartPushed_eq_zero_off_chartImagePOUTsupport (I := I) (M := M)
        α u hy_target hy_off'
    have hηE_y : chartCutoffEuclidean (I := I) (M := M) α η_M y = 1 :=
      etaEuclid_eq_one_of_eta_eq_one (I := I) (M := M) α η_M
        hη_one_on_tsupport hy_in_image'
    rw [hηE_y]; ring

private lemma tightenedChartPushed_memWkp
    [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    {p : ℝ≥0∞} (hp_one : 1 ≤ p)
    {u : M → ℝ} (hu : MemWkpChart (I := I) (M := M) 1 p u) (α : M)
    {η_M : M → ℝ}
    (hη_M_smooth : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ η_M)
    (hη_M_compact : HasCompactSupport η_M)
    (hη_M_support_chart : tsupport η_M ⊆ (chartAt H α).source) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) 1 p
      (tightenedChartPushed (I := I) (M := M) α η_M u)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  set ηE : EuclN → ℝ := chartCutoffEuclidean (I := I) (M := M) α η_M with hηE_def
  have hηE_smooth : ContDiff ℝ (⊤ : ℕ∞) ηE :=
    contDiff_etaEuclid (I := I) (M := M) α η_M hη_M_smooth hη_M_compact hη_M_support_chart
  have hηE_compact : HasCompactSupport ηE :=
    hasCompactSupport_etaEuclid (I := I) (M := M) α η_M hη_M_compact hη_M_support_chart
  obtain ⟨C_grad, _hC_grad_pos, hC_grad⟩ :=
    exists_grad_bound_of_compactSupport_smooth hηE_smooth hηE_compact
  obtain ⟨C_norm, _hC_norm_pos, hC_norm⟩ :
      ∃ C : ℝ, 0 < C ∧ ∀ x : EuclN, ‖ηE x‖ ≤ C := by
    set f : EuclN → ℝ := fun x => ‖ηE x‖
    have hf_cont : Continuous f := hηE_smooth.continuous.norm
    have h_zero_off : ∀ x : EuclN, x ∉ tsupport ηE → f x = 0 := by
      intro x hx
      change ‖ηE x‖ = 0
      rw [image_eq_zero_of_notMem_tsupport hx]
      simp
    set K : Set EuclN := tsupport ηE with hK_def
    have hK_compact : IsCompact K := hηE_compact
    have h_bdd : ∃ C : ℝ, ∀ x ∈ K, f x ≤ C := by
      by_cases hKn : K.Nonempty
      · obtain ⟨x₀, _hx₀K, hx₀_max⟩ :=
          hK_compact.exists_isMaxOn hKn hf_cont.continuousOn
        exact ⟨f x₀, fun x hx => hx₀_max hx⟩
      · refine ⟨0, ?_⟩
        intro x hx
        exact (hKn ⟨x, hx⟩).elim
    obtain ⟨C₀, hC₀⟩ := h_bdd
    refine ⟨max C₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
    intro x
    by_cases hx : x ∈ K
    · exact (hC₀ x hx).trans (le_max_left _ _)
    · rw [show ‖ηE x‖ = f x from rfl, h_zero_off x hx]
      exact le_trans (le_refl 0) (le_trans zero_le_one (le_max_right _ _))
  set C : ℝ := max C_norm C_grad with hC_def
  have hC_norm_le : ∀ y : EuclN, ‖ηE y‖ ≤ C := fun y =>
    (hC_norm y).trans (le_max_left _ _)
  have hC_grad_le : ∀ y : EuclN, ‖fderiv ℝ ηE y‖ ≤ C := fun y =>
    (hC_grad y).trans (le_max_right _ _)
  have hC_norm_target : ∀ y ∈ chartTargetEuclid (I := I) (M := M) α, ‖ηE y‖ ≤ C :=
    fun y _ => hC_norm_le y
  have hC_grad_target : ∀ y ∈ chartTargetEuclid (I := I) (M := M) α,
      ‖fderiv ℝ ηE y‖ ≤ C := fun y _ => hC_grad_le y
  exact chartCutoff_smul_chartPushed_memWkp (I := I) (M := M) hp_one hu α
    hηE_smooth hC_norm_target hC_grad_target

private lemma wkpNorm_tightenedChartPushed_sub_eq
    [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    {p : ℝ≥0∞} (hp_one : 1 ≤ p)
    (α : M) {η_M : M → ℝ}
    (hη_one_on_tsupport :
      ∀ x ∈ tsupport ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
        : C^∞⟮I, M; ℝ⟯) : M → ℝ), η_M x = 1)
    (u : M → ℝ) (χ : EuclN → ℝ) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
      (d := Module.finrank ℝ E) 1 p
      (fun y => tightenedChartPushed (I := I) (M := M) α η_M u y - χ y)
      (chartTargetEuclid (I := I) (M := M) α) =
    DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
      (d := Module.finrank ℝ E) 1 p
      (fun y => chartPushed (I := I) (M := M)
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α u y - χ y)
      (chartTargetEuclid (I := I) (M := M) α) := by
  have h_target_meas : MeasurableSet (chartTargetEuclid (I := I) (M := M) α) :=
    (chartTargetEuclid_isOpen (I := I) (M := M) α).measurableSet
  have h_diff_eq : (fun y => tightenedChartPushed (I := I) (M := M) α η_M u y - χ y)
      =ᵐ[volume.restrict (chartTargetEuclid (I := I) (M := M) α)]
      (fun y => chartPushed (I := I) (M := M)
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α u y - χ y) := by
    refine (ae_restrict_iff' h_target_meas).mpr ?_
    refine Filter.Eventually.of_forall ?_
    intro y hy
    have h_eq := tightenedChartPushed_eq_chartPushed_on_target (I := I) (M := M)
      α hη_one_on_tsupport u y hy
    simp [h_eq]
  exact DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_congr_ae
    (d := Module.finrank ℝ E) hp_one
    (chartTargetEuclid_isOpen (I := I) (M := M) α) h_diff_eq

private theorem MemWkp_of_cross_chart_pushforward
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    [NeZero (Module.finrank ℝ E)]
    (γ α : M) {K_α : Set M} (hK_compact : IsCompact K_α)
    (hK_α_in_α : K_α ⊆ (chartAt H α).source)
    {v : EuclN → ℝ} {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ (⊤ : ℝ≥0∞))
    (hv : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) 1 p v
        (chartTargetEuclid (I := I) (M := M) α))
    (hv_support : tsupport v ⊆
      (fun x : M => (toEuclidean (E := E)) (extChartAt I α x)) '' K_α) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) 1 p
      (chartPushed (I := I) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) γ
        (chartPullback I α v))
      (chartTargetEuclid (I := I) (M := M) γ) := by
  classical
  set ρ_γ_M : M → ℝ :=
    ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M γ
      : C^∞⟮I, M; ℝ⟯) : M → ℝ) with hρ_γ_M_def
  have hρ_γ_M_smooth : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ ρ_γ_M :=
    (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M γ : C^∞⟮I, M; ℝ⟯).contMDiff
  have hρ_γ_M_support_in_chart : tsupport ρ_γ_M ⊆ (chartAt H γ).source :=
    DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I M γ
  have hρ_γ_M_compact : HasCompactSupport ρ_γ_M :=
    (isClosed_tsupport _).isCompact
  set K_M : Set M := K_α ∩ tsupport ρ_γ_M with hKM_def
  have hKM_compact : IsCompact K_M :=
    hK_compact.inter_right (isClosed_tsupport _)
  have hKM_in_α : K_M ⊆ (chartAt H α).source := fun x hx => hK_α_in_α hx.1
  have hKM_in_γ : K_M ⊆ (chartAt H γ).source := fun x hx =>
    hρ_γ_M_support_in_chart hx.2
  obtain ⟨Ω_γα, Ω_αγ, hΩγα_open, hΩαγ_open, hΩγα_subset_target, hΩαγ_subset_target,
    hΩγα_subset_overlap, hΩαγ_subset_overlap, hKM_image_in_Ωγα, Φ,
    hΦ_eq_on_Ωγα, hΦ_inv_eq_on_Ωαγ⟩ :=
    chartTransition_smoothDiffeoBoundedAtOrder_strict (I := I) (M := M) γ α
      hKM_compact hKM_in_γ hKM_in_α 1
  set K_E_γ : Set EuclN :=
    (fun x : M => (toEuclidean (E := E)) (extChartAt I γ x)) '' K_M with hKEγ_def
  set K_E_α : Set EuclN :=
    (fun x : M => (toEuclidean (E := E)) (extChartAt I α x)) '' K_M with hKEα_def
  have hKEγ_compact : IsCompact K_E_γ :=
    chartImage_isCompact_of_compact_in_source (I := I) (M := M) γ hKM_compact hKM_in_γ
  have hKEα_compact : IsCompact K_E_α :=
    chartImage_isCompact_of_compact_in_source (I := I) (M := M) α hKM_compact hKM_in_α
  have hKEγ_subset_target : K_E_γ ⊆ chartTargetEuclid (I := I) (M := M) γ := by
    intro y hy
    rcases hy with ⟨x, hxK, hxy⟩
    have hx_ext : x ∈ (extChartAt I γ).source := by rw [extChartAt_source]; exact hKM_in_γ hxK
    have h_target : extChartAt I γ x ∈ (extChartAt I γ).target :=
      (extChartAt I γ).map_source hx_ext
    rw [← hxy]; exact ⟨extChartAt I γ x, h_target, rfl⟩
  have hKEα_subset_target : K_E_α ⊆ chartTargetEuclid (I := I) (M := M) α := by
    intro y hy
    rcases hy with ⟨x, hxK, hxy⟩
    have hx_ext : x ∈ (extChartAt I α).source := by rw [extChartAt_source]; exact hKM_in_α hxK
    have h_target : extChartAt I α x ∈ (extChartAt I α).target :=
      (extChartAt I α).map_source hx_ext
    rw [← hxy]; exact ⟨extChartAt I α x, h_target, rfl⟩
  set Uγ : Set EuclN := Ω_γα ∩ chartTargetEuclid (I := I) (M := M) γ with hUγ_def
  have hUγ_open : IsOpen Uγ :=
    hΩγα_open.inter (chartTargetEuclid_isOpen (I := I) (M := M) γ)
  have hKEγ_in_Uγ : K_E_γ ⊆ Uγ :=
    Set.subset_inter hKM_image_in_Ωγα hKEγ_subset_target
  obtain ⟨δ_γ, η_γ_local, hδ_γ_pos, _hδγ_subset, hη_γ_local_smooth, hη_γ_local_compact,
    hη_γ_local_range, hη_γ_local_one, hη_γ_local_support⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.exists_smooth_cutoff_with_neighborhood
      (d := Module.finrank ℝ E) hKEγ_compact hUγ_open hKEγ_in_Uγ
  have hη_γ_local_support_Ωγα : tsupport η_γ_local ⊆ Ω_γα :=
    fun y hy => (hη_γ_local_support hy).1
  have hη_γ_local_support_target : tsupport η_γ_local ⊆ chartTargetEuclid (I := I) (M := M) γ :=
    fun y hy => (hη_γ_local_support hy).2
  have hη_γ_local_norm_one : ∀ x : EuclN, ‖η_γ_local x‖ ≤ 1 :=
    norm_le_one_of_range_Icc hη_γ_local_range
  obtain ⟨C_η_γ_grad, _hC_η_γ_pos, hC_η_γ_grad⟩ :=
    exists_grad_bound_of_compactSupport_smooth hη_γ_local_smooth hη_γ_local_compact
  have hΦ_eq_KM : ∀ x ∈ K_M, Φ.toFun ((toEuclidean (E := E)) (extChartAt I γ x)) =
      (toEuclidean (E := E)) (extChartAt I α x) := by
    intro x hxK
    set y := (toEuclidean (E := E)) (extChartAt I γ x) with hy_def
    have hy_in_KEγ : y ∈ K_E_γ := ⟨x, hxK, rfl⟩
    have hy_in_Ωγα : y ∈ Ω_γα := hKM_image_in_Ωγα hy_in_KEγ
    have h1 : Φ.toFun y = chartTransitionEuclid (I := I) (M := M) γ α y :=
      hΦ_eq_on_Ωγα y hy_in_Ωγα
    rw [h1]
    have hx_chart : x ∈ (chartAt H γ).source := hKM_in_γ hxK
    rw [hy_def]
    exact chartTransitionEuclid_eq_chartα_image (I := I) (M := M) γ α hx_chart
  have hKEα_eq_Φ_image : K_E_α = Φ.toFun '' K_E_γ := by
    ext z
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hxK, hxz⟩
      refine ⟨(toEuclidean (E := E)) (extChartAt I γ x), ⟨x, hxK, rfl⟩, ?_⟩
      rw [hΦ_eq_KM x hxK]
      simpa using hxz
    · rintro ⟨y, ⟨x, hxK, hxy⟩, hyz⟩
      refine ⟨x, hxK, ?_⟩
      rw [← hyz, ← hxy, hΦ_eq_KM x hxK]
  have hKEα_in_Ωαγ : K_E_α ⊆ Ω_αγ := by
    rw [hKEα_eq_Φ_image]
    intro z hz
    rcases hz with ⟨y, hy, hyz⟩
    have hy_in_Ωγα : y ∈ Ω_γα := hKM_image_in_Ωγα hy
    rw [← hyz]; exact Φ.bijOn.mapsTo hy_in_Ωγα
  set Uα : Set EuclN := Ω_αγ ∩ chartTargetEuclid (I := I) (M := M) α with hUα_def
  have hUα_open : IsOpen Uα :=
    hΩαγ_open.inter (chartTargetEuclid_isOpen (I := I) (M := M) α)
  have hKEα_in_Uα : K_E_α ⊆ Uα :=
    Set.subset_inter hKEα_in_Ωαγ hKEα_subset_target
  obtain ⟨_δα, η_α_local, _hδα_pos, _hδα_subset, hη_α_local_smooth, hη_α_local_compact,
    hη_α_local_range, hη_α_local_one, hη_α_local_support⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.exists_smooth_cutoff_with_neighborhood
      (d := Module.finrank ℝ E) hKEα_compact hUα_open hKEα_in_Uα
  have hη_α_local_support_Ωαγ : tsupport η_α_local ⊆ Ω_αγ :=
    fun y hy => (hη_α_local_support hy).1
  have hη_α_local_norm_one : ∀ x : EuclN, ‖η_α_local x‖ ≤ 1 :=
    norm_le_one_of_range_Icc hη_α_local_range
  obtain ⟨C_η_α_grad, _hC_η_α_pos, hC_η_α_grad⟩ :=
    exists_grad_bound_of_compactSupport_smooth hη_α_local_smooth hη_α_local_compact
  set ργE : EuclN → ℝ := chartCutoffEuclidean (I := I) (M := M) γ ρ_γ_M with hργE_def
  have hργE_smooth : ContDiff ℝ (⊤ : ℕ∞) ργE :=
    contDiff_etaEuclid (I := I) (M := M) γ ρ_γ_M hρ_γ_M_smooth hρ_γ_M_compact hρ_γ_M_support_in_chart
  have hργE_norm_one : ∀ y : EuclN, ‖ργE y‖ ≤ 1 := by
    intro y
    have h_range : Set.range (chartCutoffEuclidean (I := I) (M := M) γ ρ_γ_M) ⊆ Set.Icc (0 : ℝ) 1 :=
      etaEuclid_range_Icc (I := I) (M := M) γ ρ_γ_M
        (by
          rintro v ⟨x, hx⟩
          rw [← hx]
          refine ⟨(DifferentialGeometry.Integral.Measure.chartAtlasPOU I M).nonneg γ x,
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M).le_one γ x⟩)
    exact norm_le_one_of_range_Icc h_range y
  obtain ⟨C_ργE_grad, _hC_ργE_pos, hC_ργE_grad⟩ :=
    exists_grad_bound_etaEuclid (I := I) (M := M) γ ρ_γ_M hρ_γ_M_smooth hρ_γ_M_compact
      hρ_γ_M_support_in_chart
  set η_combined : EuclN → ℝ := fun y => η_γ_local y * ργE y with hη_combined_def
  have hη_combined_smooth : ContDiff ℝ (⊤ : ℕ∞) η_combined :=
    hη_γ_local_smooth.mul hργE_smooth
  have hη_combined_compact : HasCompactSupport η_combined := by
    refine hη_γ_local_compact.of_isClosed_subset (isClosed_tsupport _) ?_
    refine closure_mono ?_
    intro y hy
    simp only [hη_combined_def, Function.mem_support, ne_eq] at hy
    have hη_ne : η_γ_local y ≠ 0 := by
      intro h0; apply hy; rw [h0]; ring
    exact Function.mem_support.mpr hη_ne
  have hη_combined_support_Ωγα : tsupport η_combined ⊆ Ω_γα := by
    refine Set.Subset.trans ?_ hη_γ_local_support_Ωγα
    refine closure_mono ?_
    intro y hy
    simp only [hη_combined_def, Function.mem_support, ne_eq] at hy
    have hη_ne : η_γ_local y ≠ 0 := by
      intro h0; apply hy; rw [h0]; ring
    exact Function.mem_support.mpr hη_ne
  set C_η_comb : ℝ := max 1 (C_η_γ_grad + C_ργE_grad) with hC_η_comb_def
  have hη_combined_norm_one : ∀ y : EuclN, ‖η_combined y‖ ≤ 1 := by
    intro y
    rw [hη_combined_def, norm_mul]
    refine (mul_le_mul (hη_γ_local_norm_one y) (hργE_norm_one y) (norm_nonneg (ργE y))
      (by norm_num : (0 : ℝ) ≤ 1)).trans ?_
    norm_num
  have hη_combined_grad_bound : ∀ y : EuclN, ‖fderiv ℝ η_combined y‖ ≤ C_η_γ_grad + C_ργE_grad := by
    intro y
    have h_diff_η : DifferentiableAt ℝ η_γ_local y :=
      (hη_γ_local_smooth.differentiable (by simp)).differentiableAt
    have h_diff_ργE : DifferentiableAt ℝ ργE y :=
      (hργE_smooth.differentiable (by simp)).differentiableAt
    rw [hη_combined_def, fderiv_fun_mul h_diff_η h_diff_ργE]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖η_γ_local y • fderiv ℝ ργE y‖ ≤ C_ργE_grad := by
      rw [norm_smul]
      refine (mul_le_mul (hη_γ_local_norm_one y) (hC_ργE_grad y)
        (norm_nonneg (fderiv ℝ ργE y)) (by norm_num : (0 : ℝ) ≤ 1)).trans ?_
      simp
    have h2 : ‖ργE y • fderiv ℝ η_γ_local y‖ ≤ C_η_γ_grad := by
      rw [norm_smul]
      refine (mul_le_mul (hργE_norm_one y) (hC_η_γ_grad y)
        (norm_nonneg (fderiv ℝ η_γ_local y)) (by norm_num : (0 : ℝ) ≤ 1)).trans ?_
      simp
    linarith
  have hη_combined_bound : ∀ j ≤ 1, ∀ x ∈ Ω_γα, ‖iteratedFDeriv ℝ j η_combined x‖ ≤ C_η_comb := by
    intro j hj x _
    interval_cases j
    · rw [norm_iteratedFDeriv_zero]
      exact (hη_combined_norm_one x).trans (le_max_left _ _)
    · rw [norm_iteratedFDeriv_one]
      exact (hη_combined_grad_bound x).trans (le_max_right _ _)
  set C_η_α : ℝ := max 1 C_η_α_grad with hC_η_α_def
  have hη_α_local_bound_global : ∀ j ≤ 1, ∀ x : EuclN, ‖iteratedFDeriv ℝ j η_α_local x‖ ≤ C_η_α := by
    intro j hj x
    interval_cases j
    · rw [norm_iteratedFDeriv_zero]
      exact (hη_α_local_norm_one x).trans (le_max_left _ _)
    · rw [norm_iteratedFDeriv_one]
      exact (hC_η_α_grad x).trans (le_max_right _ _)
  have hη_α_local_bound : ∀ j ≤ 1, ∀ x ∈ chartTargetEuclid (I := I) (M := M) α,
      ‖iteratedFDeriv ℝ j η_α_local x‖ ≤ C_η_α :=
    fun j hj x _ => hη_α_local_bound_global j hj x
  set χ_local : EuclN → ℝ := fun y => η_α_local y * v y with hχ_local_def
  have hχ_local_mem_target : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) 1 p χ_local (chartTargetEuclid (I := I) (M := M) α) := by
    have : (fun y => η_α_local y * v y) = χ_local := rfl
    rw [← this]
    exact DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.smul_smooth_bounded
      (d := Module.finrank ℝ E) 1 hp_one (chartTargetEuclid_isOpen (I := I) (M := M) α)
      hη_α_local_smooth hη_α_local_bound hv
  have hχ_local_support : tsupport χ_local ⊆ Ω_αγ := by
    refine Set.Subset.trans ?_ hη_α_local_support_Ωαγ
    refine closure_mono ?_
    intro y hy
    simp only [hχ_local_def, Function.mem_support, ne_eq] at hy
    have hη_ne : η_α_local y ≠ 0 := by
      intro h0; apply hy; rw [h0]; ring
    exact Function.mem_support.mpr hη_ne
  have hχ_local_compact : HasCompactSupport χ_local := by
    have h_sub_tsupp : tsupport χ_local ⊆ tsupport η_α_local := by
      refine closure_mono ?_
      intro y hy
      have hy' : χ_local y ≠ 0 := by
        simpa [Function.mem_support] using hy
      have hη_ne : η_α_local y ≠ 0 := by
        intro h0; apply hy'; simp [hχ_local_def, h0]
      simpa [Function.mem_support]
    exact hη_α_local_compact.of_isClosed_subset (isClosed_tsupport _) h_sub_tsupp
  obtain ⟨hχ_local_mem_Ωαγ, _⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_eq_of_tsupport_subset_one
      (d := Module.finrank ℝ E) hp_one (chartTargetEuclid_isOpen (I := I) (M := M) α)
      hΩαγ_open hΩαγ_subset_target hχ_local_mem_target hχ_local_support
  have hχ_local_comp_mem : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) 1 p (fun y => χ_local (Φ.toFun y)) Ω_γα :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.comp_smoothDiffeoBoundedAtOrder
      (d := Module.finrank ℝ E) 1 (le_refl 1) hp_one hp_top hΩγα_open hΩαγ_open Φ
      hχ_local_mem_Ωαγ hχ_local_compact hχ_local_support
  set ψ : EuclN → ℝ := fun y => η_combined y * χ_local (Φ.toFun y) with hψ_def
  have hψ_mem_Ωγα : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) 1 p ψ Ω_γα :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.smul_smooth_bounded
      (d := Module.finrank ℝ E) 1 hp_one hΩγα_open hη_combined_smooth hη_combined_bound
        hχ_local_comp_mem
  have hψ_support_Ωγα : tsupport ψ ⊆ Ω_γα := by
    refine Set.Subset.trans ?_ hη_combined_support_Ωγα
    refine closure_mono ?_
    intro y hy
    simp only [hψ_def, Function.mem_support, ne_eq] at hy
    have hη_ne : η_combined y ≠ 0 := by
      intro h0; apply hy; rw [h0]; ring
    exact Function.mem_support.mpr hη_ne
  have hψ_compact : HasCompactSupport ψ :=
    hη_combined_compact.of_isClosed_subset (isClosed_tsupport _) (by
      refine closure_mono ?_
      intro y hy
      simp only [hψ_def, Function.mem_support, ne_eq] at hy
      have hη_ne : η_combined y ≠ 0 := by
        intro h0; apply hy; rw [h0]; ring
      exact Function.mem_support.mpr hη_ne)
  have hψ_mem_target : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) 1 p ψ (chartTargetEuclid (I := I) (M := M) γ) :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.extend_zero
      (d := Module.finrank ℝ E) hp_one hΩγα_open
      (chartTargetEuclid_isOpen (I := I) (M := M) γ) hΩγα_subset_target
      hψ_mem_Ωγα hψ_support_Ωγα hψ_compact
  have h_ae_eq : (chartPushed (I := I) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) γ
        (chartPullback I α v)) =ᵐ[volume.restrict
          (chartTargetEuclid (I := I) (M := M) γ)] ψ := by
    have h_target_meas : MeasurableSet (chartTargetEuclid (I := I) (M := M) γ) :=
      (chartTargetEuclid_isOpen (I := I) (M := M) γ).measurableSet
    refine (ae_restrict_iff' h_target_meas).mpr ?_
    refine Filter.Eventually.of_forall ?_
    intro y hy_target
    set z : M := (extChartAt I γ).symm ((toEuclidean (E := E)).symm y) with hz_def
    have hsymm_target : (toEuclidean (E := E)).symm y ∈ (extChartAt I γ).target := by
      rw [chartTargetEuclid_eq_preimage_symm (I := I) (M := M)] at hy_target; exact hy_target
    have hz_source : z ∈ (extChartAt I γ).source :=
      (extChartAt I γ).map_target hsymm_target
    have hz_chartγ : z ∈ (chartAt H γ).source := by
      rw [DifferentialGeometry.Integral.Measure.extChartAt_source_eq_chartAt_source
        (I := I) (M := M)] at hz_source; exact hz_source
    have h_pushed_eq : chartPushed (I := I) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) γ
        (chartPullback I α v) y = ρ_γ_M z * chartPullback I α v z := rfl
    rw [h_pushed_eq, hψ_def, hχ_local_def]
    have hργE_y : ργE y = ρ_γ_M z := by
      rw [hργE_def]
      exact etaEuclid_apply_of_mem (I := I) (M := M) γ ρ_γ_M hy_target
    simp only [hη_combined_def, hργE_y]
    by_cases hρ_zero : ρ_γ_M z = 0
    · rw [hρ_zero]; simp
    · have hz_in_tsupp_ρ : z ∈ tsupport ρ_γ_M :=
        subset_tsupport _ (by simp [Function.mem_support, hρ_zero])
      by_cases hy_in_support_η_γ : y ∈ tsupport η_γ_local
      · have hy_in_Ωγα : y ∈ Ω_γα := hη_γ_local_support_Ωγα hy_in_support_η_γ
        have hz_chartα : z ∈ (chartAt H α).source := by
          have h_overlap_subset : Ω_γα ⊆ chartOverlapEuclid (I := I) (M := M) γ α :=
            hΩγα_subset_overlap
          have hy_overlap : y ∈ chartOverlapEuclid (I := I) (M := M) γ α :=
            h_overlap_subset hy_in_Ωγα
          unfold chartOverlapEuclid at hy_overlap
          rcases hy_overlap with ⟨a, ⟨w, ⟨hw_γ, hw_α⟩, hwa⟩, hay⟩
          have hy_eq : (toEuclidean (E := E)) (extChartAt I γ w) = y := by
            rw [← hay, ← hwa]
          have hz_eq_w : z = w := by
            have h_w_chart_γ : w ∈ (extChartAt I γ).source := by
              rw [extChartAt_source]; exact hw_γ
            have hy_symm : (toEuclidean (E := E)).symm y = extChartAt I γ w := by
              rw [← hy_eq, (toEuclidean (E := E)).symm_apply_apply]
            have hz_val : z = (extChartAt I γ).symm (extChartAt I γ w) := by
              rw [hz_def, hy_symm]
            rw [hz_val, (extChartAt I γ).left_inv h_w_chart_γ]
          rw [hz_eq_w]; exact hw_α
        have hΦy_eq : Φ.toFun y = chartTransitionEuclid (I := I) (M := M) γ α y :=
          hΦ_eq_on_Ωγα y hy_in_Ωγα
        have h_ext_γ_z : extChartAt I γ z = (toEuclidean (E := E)).symm y := by
          rw [hz_def]
          exact (extChartAt I γ).right_inv hsymm_target
        have hy_eq_w : y = (toEuclidean (E := E)) (extChartAt I γ z) := by
          calc
            y = (toEuclidean (E := E)) ((toEuclidean (E := E)).symm y) := by simp
            _ = (toEuclidean (E := E)) (extChartAt I γ z) := by rw [h_ext_γ_z]
        have hΦy_chartα : Φ.toFun y = (toEuclidean (E := E)) (extChartAt I α z) := by
          rw [hΦy_eq, hy_eq_w]
          exact chartTransitionEuclid_eq_chartα_image (I := I) (M := M) γ α hz_chartγ
        rw [hΦy_chartα]
        rw [chartPullback_apply_of_mem (I := I) (M := M) α v hz_chartα]
        have h_nonzero : ρ_γ_M z ≠ 0 := hρ_zero
        by_cases hv_z : v ((toEuclidean (E := E)) (extChartAt I α z)) = 0
        · rw [hv_z, mul_zero, mul_zero, mul_zero]
        · have h_in_tsupp_v : (toEuclidean (E := E)) (extChartAt I α z) ∈ tsupport v :=
            subset_tsupport _ (by simpa using hv_z)
          have h_in_image_K_α : (toEuclidean (E := E)) (extChartAt I α z) ∈
              (fun x : M => (toEuclidean (E := E)) (extChartAt I α x)) '' K_α :=
            hv_support h_in_tsupp_v
          rcases h_in_image_K_α with ⟨x', hx'_K_α, hx'_eq⟩
          have hx'_chart : x' ∈ (chartAt H α).source := hK_α_in_α hx'_K_α
          have h_eq_chart : extChartAt I α x' = extChartAt I α z := by
            have h_eu : (toEuclidean (E := E)) (extChartAt I α x') =
                (toEuclidean (E := E)) (extChartAt I α z) := hx'_eq
            exact (toEuclidean (E := E)).injective h_eu
          have hz_in_α_ext : z ∈ (extChartAt I α).source := by
            rw [DifferentialGeometry.Integral.Measure.extChartAt_source_eq_chartAt_source
              (I := I) (M := M)]; exact hz_chartα
          have hx'_α_ext : x' ∈ (extChartAt I α).source := by
            rw [DifferentialGeometry.Integral.Measure.extChartAt_source_eq_chartAt_source
              (I := I) (M := M)]; exact hx'_chart
          have h_inj := (extChartAt I α).injOn hx'_α_ext hz_in_α_ext h_eq_chart
          have hz_in_K_α : z ∈ K_α := by rw [← h_inj]; exact hx'_K_α
          have hz_in_KM : z ∈ K_M := ⟨hz_in_K_α, hz_in_tsupp_ρ⟩
          have hy_in_KEγ : y ∈ K_E_γ := by
            refine ⟨z, hz_in_KM, ?_⟩
            change (toEuclidean (E := E)) (extChartAt I γ z) = y
            have h_z_chart : extChartAt I γ z = (toEuclidean (E := E)).symm y :=
              (extChartAt I γ).right_inv hsymm_target
            rw [h_z_chart]; exact (toEuclidean (E := E)).apply_symm_apply y
          have hη_γ_local_y_one : η_γ_local y = 1 :=
            hη_γ_local_one y (Metric.self_subset_cthickening K_E_γ hy_in_KEγ)
          have h_chartα_z_in_K_E_α :
              (toEuclidean (E := E)) (extChartAt I α z) ∈ K_E_α := ⟨z, hz_in_KM, rfl⟩
          have hη_α_local_eq_one : η_α_local ((toEuclidean (E := E)) (extChartAt I α z)) = 1 :=
            hη_α_local_one ((toEuclidean (E := E)) (extChartAt I α z))
              (Metric.self_subset_cthickening K_E_α h_chartα_z_in_K_E_α)
          rw [hη_γ_local_y_one, hη_α_local_eq_one]
          ring
      · have hη_γ_local_y_zero : η_γ_local y = 0 :=
          image_eq_zero_of_notMem_tsupport hy_in_support_η_γ
        have hz_not_Kα : z ∉ K_α := by
          intro hz_Kα
          apply hy_in_support_η_γ
          have hz_in_KM : z ∈ K_M := ⟨hz_Kα, hz_in_tsupp_ρ⟩
          have hy_in_KEγ : y ∈ K_E_γ := ⟨z, hz_in_KM, by
            have h_ext_γ_z : extChartAt I γ z = (toEuclidean (E := E)).symm y := by
              rw [hz_def]
              exact (extChartAt I γ).right_inv hsymm_target
            calc
              (toEuclidean (E := E)) (extChartAt I γ z)
                  = (toEuclidean (E := E)) ((toEuclidean (E := E)).symm y) := by rw [h_ext_γ_z]
              _ = y := by simp⟩
          have h_one : η_γ_local y = 1 :=
            hη_γ_local_one y (Metric.self_subset_cthickening K_E_γ hy_in_KEγ)
          have h_ne_zero : η_γ_local y ≠ 0 := by linarith
          have hy_support : y ∈ support η_γ_local := by
            simpa [Function.mem_support] using h_ne_zero
          exact subset_tsupport _ hy_support
        have h_cp_zero : chartPullback I α v z = 0 := by
          by_cases hz_α_source : z ∈ (chartAt H α).source
          · rw [chartPullback_apply_of_mem (I := I) (M := M) α v hz_α_source]
            have h_outside : (toEuclidean (E := E)) (extChartAt I α z) ∉ tsupport v := by
              intro h
              have h_image : (toEuclidean (E := E)) (extChartAt I α z) ∈
                  (fun x : M => (toEuclidean (E := E)) (extChartAt I α x)) '' K_α :=
                hv_support h
              rcases h_image with ⟨x, hx_Kα, hx_eq⟩
              have h_toEucl_inj : Function.Injective (toEuclidean (E := E)) :=
                (toEuclidean (E := E)).injective
              have hx_source : x ∈ (extChartAt I α).source := by
                rw [extChartAt_source (I := I)]
                exact hK_α_in_α hx_Kα
              have hz_ext_source : z ∈ (extChartAt I α).source := by
                rw [extChartAt_source (I := I)]
                exact hz_α_source
              have h_ext_eq : extChartAt I α x = extChartAt I α z :=
                h_toEucl_inj hx_eq
              have h_x_eq_z : x = z :=
                (extChartAt I α).injOn hx_source hz_ext_source h_ext_eq
              rw [h_x_eq_z] at hx_Kα
              exact hz_not_Kα hx_Kα
            exact image_eq_zero_of_notMem_tsupport h_outside
          · exact chartPullback_apply_of_notMem (I := I) (M := M) α v hz_α_source
        simp [hη_γ_local_y_zero, h_cp_zero]
  exact (DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp_congr_ae
    (d := Module.finrank ℝ E) hp_one (chartTargetEuclid_isOpen (I := I) (M := M) γ) h_ae_eq).mpr
      hψ_mem_target

theorem contMDiff_dense_in_WkpChart
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    [NeZero (Module.finrank ℝ E)]
    {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ (⊤ : ℝ≥0∞))
    {u : M → ℝ} (hu : MemWkpChart (I := I) (M := M) 1 p u)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ v ∧
      wkpNormChart (I := I) (M := M) 1 p (fun x => u x - v x) ≤
        ENNReal.ofReal ε := by
  classical
  set S : Finset M :=
    DifferentialGeometry.Integral.Measure.chartAtlasPOUFinset (I := I) (M := M)
    with hS_def
  have h_per_chart : ∀ α : S,
      ∃ K_α : Set M, IsCompact K_α ∧ K_α ⊆ (chartAt H (α : M)).source ∧
        tsupport ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M
          (α : M) : C^∞⟮I, M; ℝ⟯) : M → ℝ) ⊆ interior K_α ∧
        ∃ η_M : M → ℝ, ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ η_M ∧
          Set.range η_M ⊆ Set.Icc (0 : ℝ) 1 ∧
          (∀ x ∈ tsupport
            ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M (α : M)
              : C^∞⟮I, M; ℝ⟯) : M → ℝ), η_M x = 1) ∧
          tsupport η_M ⊆ K_α := by
    intro α
    obtain ⟨K_α, hK_compact, hK_chart, h_tsupp_in_int_K⟩ :=
      exists_compact_neighborhood_of_tsupport_pou (I := I) (M := M) (α : M)
    obtain ⟨η_M, hη_smooth, hη_range, _hη_support_eq, hη_one_M, hη_tsupp_K⟩ :=
      exists_manifold_cutoff_one_on_tsupport_pou (I := I) (M := M) (α : M)
        hK_compact h_tsupp_in_int_K
    exact ⟨K_α, hK_compact, hK_chart, h_tsupp_in_int_K,
      η_M, hη_smooth, hη_range, hη_one_M, hη_tsupp_K⟩
  let K_choose : S → Set M := fun α => (h_per_chart α).choose
  let K_α : S → Set M := K_choose
  have hK_compact : ∀ α : S, IsCompact (K_α α) := fun α =>
    (h_per_chart α).choose_spec.1
  have hK_chart : ∀ α : S, K_α α ⊆ (chartAt H (α : M)).source := fun α =>
    (h_per_chart α).choose_spec.2.1
  have hK_tsupp_in_int : ∀ α : S, tsupport
      ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M (α : M)
        : C^∞⟮I, M; ℝ⟯) : M → ℝ) ⊆ interior (K_α α) := fun α =>
    (h_per_chart α).choose_spec.2.2.1
  let η_choose : S → (M → ℝ) := fun α => (h_per_chart α).choose_spec.2.2.2.choose
  let η_M : S → (M → ℝ) := η_choose
  have hη_smooth : ∀ α : S, ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ (η_M α) :=
    fun α => (h_per_chart α).choose_spec.2.2.2.choose_spec.1
  have hη_one_on_tsupport : ∀ α : S, ∀ x ∈ tsupport
      ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M (α : M)
        : C^∞⟮I, M; ℝ⟯) : M → ℝ), η_M α x = 1 := fun α =>
    (h_per_chart α).choose_spec.2.2.2.choose_spec.2.2.1
  have hη_tsupp_K : ∀ α : S, tsupport (η_M α) ⊆ K_α α := fun α =>
    (h_per_chart α).choose_spec.2.2.2.choose_spec.2.2.2
  have hη_M_support_chart : ∀ α : S, tsupport (η_M α) ⊆ (chartAt H (α : M)).source :=
    fun α => (hη_tsupp_K α).trans (hK_chart α)
  have hη_M_compact : ∀ α : S, HasCompactSupport (η_M α) := fun α =>
    (hK_compact α).of_isClosed_subset (isClosed_tsupport _) (hη_tsupp_K α)
  have h_per_pair : ∀ γ α : S, ∃ K : ℝ, 0 < K ∧
      ∀ {v : EuclN → ℝ},
        DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
            (d := Module.finrank ℝ E) 1 p v
            (chartTargetEuclid (I := I) (M := M) (α : M)) →
        tsupport v ⊆
          (fun x : M => (toEuclidean (E := E)) (extChartAt I (α : M) x)) '' K_α α →
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) 1 p
          (chartPushed (I := I) (M := M)
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) (γ : M)
            (chartPullback I (α : M) v))
          (chartTargetEuclid (I := I) (M := M) (γ : M)) ≤
          ENNReal.ofReal K *
            DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
              (d := Module.finrank ℝ E) 1 p v
              (chartTargetEuclid (I := I) (M := M) (α : M)) := fun γ α =>
    cross_chart_bound_strict_strong_memWkp (I := I) (M := M) hp_one hp_top
      (γ : M) (α : M) (hK_compact α) (hK_chart α)
  let K_pair : S → S → ℝ := fun γ α => (h_per_pair γ α).choose
  have hK_pair_pos : ∀ γ α : S, 0 < K_pair γ α := fun γ α =>
    (h_per_pair γ α).choose_spec.1
  have hK_pair_bound : ∀ γ α : S, ∀ {v : EuclN → ℝ},
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
          (d := Module.finrank ℝ E) 1 p v
          (chartTargetEuclid (I := I) (M := M) (α : M)) →
      tsupport v ⊆
        (fun x : M => (toEuclidean (E := E)) (extChartAt I (α : M) x)) '' K_α α →
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) 1 p
        (chartPushed (I := I) (M := M)
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) (γ : M)
          (chartPullback I (α : M) v))
        (chartTargetEuclid (I := I) (M := M) (γ : M)) ≤
        ENNReal.ofReal (K_pair γ α) *
          DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
            (d := Module.finrank ℝ E) 1 p v
            (chartTargetEuclid (I := I) (M := M) (α : M)) := fun γ α =>
    (h_per_pair γ α).choose_spec.2
  set K_total : ℝ := (∑ γ : S, ∑ α : S, K_pair γ α) + 1 with hK_total_def
  have hK_total_pos : 0 < K_total := by
    rw [hK_total_def]
    have h_sum_nn : 0 ≤ ∑ γ : S, ∑ α : S, K_pair γ α := by
      refine Finset.sum_nonneg ?_
      intro γ _
      refine Finset.sum_nonneg ?_
      intro α _
      exact (hK_pair_pos γ α).le
    linarith
  set ε_per : ℝ := ε / K_total with hε_per_def
  have hε_per_pos : 0 < ε_per := div_pos hε hK_total_pos
  have hK_total_eps_le : K_total * ε_per ≤ ε := by
    rw [hε_per_def, mul_div_assoc']
    rw [div_le_iff₀ hK_total_pos]
    linarith [mul_comm K_total ε]
  have h_chi : ∀ α : S, ∃ χ : EuclN → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆
        (fun x : M => (toEuclidean (E := E)) (extChartAt I (α : M) x)) '' K_α α ∧
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) 1 p
        (fun y => chartPushed (I := I) (M := M)
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) (α : M) u y - χ y)
        (chartTargetEuclid (I := I) (M := M) (α : M)) ≤
        ENNReal.ofReal ε_per := by
    intro α
    obtain ⟨K_α', hK_compact', hK_chart', h_tsupp_in_int_K', hχ⟩ :=
      exists_strict_strong_support_approx (I := I) (M := M) hp_one hp_top (α : M)
    set ηE : EuclN → ℝ := chartCutoffEuclidean (I := I) (M := M) (α : M) (η_M α) with hηE_def
    have hηE_smooth : ContDiff ℝ (⊤ : ℕ∞) ηE :=
      contDiff_etaEuclid (I := I) (M := M) (α : M) (η_M α) (hη_smooth α)
        (hη_M_compact α) (hη_M_support_chart α)
    have hηE_compact : HasCompactSupport ηE :=
      hasCompactSupport_etaEuclid (I := I) (M := M) (α : M) (η_M α)
        (hη_M_compact α) (hη_M_support_chart α)
    have hηE_range : Set.range ηE ⊆ Set.Icc (0 : ℝ) 1 := by
      have hη_range_M : Set.range (η_M α) ⊆ Set.Icc (0 : ℝ) 1 :=
        (h_per_chart α).choose_spec.2.2.2.choose_spec.2.1
      exact etaEuclid_range_Icc (I := I) (M := M) (α : M) (η_M α) hη_range_M
    have hηE_norm_one : ∀ y : EuclN, ‖ηE y‖ ≤ 1 :=
      norm_le_one_of_range_Icc hηE_range
    have hηE_tsupp_in_image_K : tsupport ηE ⊆
        (fun x : M => (toEuclidean (E := E)) (extChartAt I (α : M) x)) '' K_α α := by
      refine subset_trans
        (tsupport_etaEuclid_subset_chartImage (I := I) (M := M) (α : M) (η_M α)
          (hη_M_compact α) (hη_M_support_chart α)) ?_
      exact Set.image_mono (hη_tsupp_K α)
    have hηE_one_on_pou_image :
        ∀ y ∈ (fun x : M => (toEuclidean (E := E)) (extChartAt I (α : M) x)) ''
          tsupport ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M (α : M)
            : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ηE y = 1 := fun y hy =>
      etaEuclid_eq_one_of_eta_eq_one (I := I) (M := M) (α : M) (η_M α)
        (hη_one_on_tsupport α) hy
    obtain ⟨Cη, _hCη_pos, hCη_grad⟩ :=
      exists_grad_bound_etaEuclid (I := I) (M := M) (α : M) (η_M α)
        (hη_smooth α) (hη_M_compact α) (hη_M_support_chart α)
    set C : ℝ := max Cη 1 with hC_def
    have hC_one : ∀ y : EuclN, ‖ηE y‖ ≤ C :=
      fun y => (hηE_norm_one y).trans (le_max_right _ _)
    have hC_grad : ∀ y : EuclN, ‖fderiv ℝ ηE y‖ ≤ C :=
      fun y => (hCη_grad y).trans (le_max_left _ _)
    set Ωα : Set EuclN := chartTargetEuclid (I := I) (M := M) (α : M) with hΩα_def
    have hΩα_open : IsOpen Ωα := chartTargetEuclid_isOpen (I := I) (M := M) (α : M)
    have hC_one_on_Ωα : ∀ y ∈ Ωα, ‖ηE y‖ ≤ C := fun y _ => hC_one y
    have hC_grad_on_Ωα : ∀ y ∈ Ωα, ‖fderiv ℝ ηE y‖ ≤ C := fun y _ => hC_grad y
    have hC_nonneg : 0 ≤ C := le_trans zero_le_one (le_max_right _ _)
    have hηE_iter_bound :
        ∀ j ≤ 1, ∀ y ∈ Ωα, ‖iteratedFDeriv ℝ j ηE y‖ ≤ C := by
      intro j hj y hy
      interval_cases j
      · rw [norm_iteratedFDeriv_zero]; exact hC_one_on_Ωα y hy
      · rw [norm_iteratedFDeriv_one]; exact hC_grad_on_Ωα y hy
    obtain ⟨K_leib, hK_leib_pos, hK_leib_bound⟩ :=
      DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_smul_smooth_bounded_le_one
        1 (le_refl _) (d := Module.finrank ℝ E) hp_one hp_top hΩα_open hηE_smooth
        hC_nonneg hηE_iter_bound
    set ε_inner : ℝ := ε_per / (K_leib + 1) with hε_inner_def
    have hε_inner_pos : 0 < ε_inner := by
      apply div_pos hε_per_pos
      linarith
    obtain ⟨ψ, hψ_smooth, hψ_compact, hψ_support, hψ_close⟩ :=
      exists_smooth_strong_support_approx (I := I) (M := M) hp_one hp_top hu (α : M)
        ε_inner hε_inner_pos
    set χ : EuclN → ℝ := fun y => ηE y * ψ y with hχ_def
    have hχ_smooth : ContDiff ℝ (⊤ : ℕ∞) χ := hηE_smooth.mul hψ_smooth
    have hχ_support_in : tsupport χ ⊆ tsupport ηE := by
      change tsupport (fun y => ηE y * ψ y) ⊆ tsupport ηE
      refine closure_mono ?_
      intro y hy
      simp only [Function.mem_support, ne_eq] at hy
      have hηE_ne : ηE y ≠ 0 := by
        intro h0; apply hy; rw [h0]; ring
      exact Function.mem_support.mpr hηE_ne
    have hχ_compact : HasCompactSupport χ :=
      hηE_compact.of_isClosed_subset (isClosed_tsupport _) hχ_support_in
    have hχ_support_image_K : tsupport χ ⊆
        (fun x : M => (toEuclidean (E := E)) (extChartAt I (α : M) x)) '' K_α α :=
      hχ_support_in.trans hηE_tsupp_in_image_K
    refine ⟨χ, hχ_smooth, hχ_compact, hχ_support_image_K, ?_⟩
    set f : EuclN → ℝ := chartPushed (I := I) (M := M)
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) (α : M) u with hf_def
    have h_one_minus_ηE_f_zero : ∀ y ∈ Ωα, (1 - ηE y) * f y = 0 := by
      intro y hy
      by_cases hf_zero : f y = 0
      · rw [hf_zero]; ring
      · have hy_in_image : y ∈ chartImagePOUTsupport (I := I) (M := M) (α : M) := by
          by_contra hy_off
          apply hf_zero
          exact chartPushed_eq_zero_off_chartImagePOUTsupport (I := I) (M := M)
            (α : M) u hy hy_off
        have hy_in_image' :
            y ∈ (fun x : M => (toEuclidean (E := E)) (extChartAt I (α : M) x)) ''
              tsupport ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M (α : M)
                : C^∞⟮I, M; ℝ⟯) : M → ℝ) := by
          unfold chartImagePOUTsupport at hy_in_image
          rcases hy_in_image with ⟨z, ⟨x, hx_support, hxz⟩, hzy⟩
          exact ⟨x, hx_support, by rw [← hzy, ← hxz]⟩
        have hηEy : ηE y = 1 := hηE_one_on_pou_image y hy_in_image'
        rw [hηEy]; ring
    have h_decomp : ∀ y ∈ Ωα, f y - χ y = ηE y * (f y - ψ y) := by
      intro y hy
      have h0 : (1 - ηE y) * f y = 0 := h_one_minus_ηE_f_zero y hy
      change f y - ηE y * ψ y = ηE y * (f y - ψ y)
      have : f y - ηE y * ψ y = ηE y * (f y - ψ y) + (1 - ηE y) * f y := by ring
      rw [this, h0, add_zero]
    have h_target_meas : MeasurableSet Ωα := hΩα_open.measurableSet
    have h_diff_eq : (fun y => f y - χ y) =ᵐ[volume.restrict Ωα]
        (fun y => ηE y * (f y - ψ y)) := by
      refine (ae_restrict_iff' h_target_meas).mpr ?_
      refine Filter.Eventually.of_forall ?_
      intro y hy
      exact h_decomp y hy
    have h_norm_eq :
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) 1 p (fun y => f y - χ y) Ωα =
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) 1 p (fun y => ηE y * (f y - ψ y)) Ωα :=
      DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_congr_ae
        (d := Module.finrank ℝ E) hp_one hΩα_open h_diff_eq
    have hf_mem :
        DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
          (d := Module.finrank ℝ E) 1 p f Ωα := hu (α : M)
    have hψ_mem :
        DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
          (d := Module.finrank ℝ E) 1 p ψ Ωα :=
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp_of_smooth_compactSupport
        (d := Module.finrank ℝ E) hΩα_open hψ_smooth hψ_compact hψ_support hp_one 1
    have hfψ_mem :
        DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
          (d := Module.finrank ℝ E) 1 p (fun y => f y - ψ y) Ωα :=
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.sub
        (d := Module.finrank ℝ E) hp_one hΩα_open hf_mem hψ_mem
    have h_leib_bound :
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) 1 p (fun y => ηE y * (f y - ψ y)) Ωα ≤
        ENNReal.ofReal K_leib *
          DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
            (d := Module.finrank ℝ E) 1 p (fun y => f y - ψ y) Ωα :=
      hK_leib_bound hfψ_mem
    rw [h_norm_eq]
    refine h_leib_bound.trans ?_
    have h_step : ENNReal.ofReal K_leib *
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) 1 p (fun y => f y - ψ y) Ωα ≤
        ENNReal.ofReal K_leib * ENNReal.ofReal ε_inner :=
      mul_le_mul_of_nonneg_left hψ_close (by simp : (0 : ℝ≥0∞) ≤ ENNReal.ofReal K_leib)
    refine h_step.trans ?_
    have hK_leib_nn : 0 ≤ K_leib := hK_leib_pos.le
    have hε_inner_nn : 0 ≤ ε_inner := hε_inner_pos.le
    rw [← ENNReal.ofReal_mul hK_leib_nn]
    apply ENNReal.ofReal_le_ofReal
    rw [hε_inner_def]
    rw [mul_div_assoc']
    have hK1_pos : 0 < K_leib + 1 := by linarith
    rw [div_le_iff₀ hK1_pos]
    have : K_leib * ε_per ≤ (K_leib + 1) * ε_per := by
      refine mul_le_mul_of_nonneg_right ?_ hε_per_pos.le
      linarith
    linarith
  let χ : S → (EuclN → ℝ) := fun α => (h_chi α).choose
  have hχ_smooth : ∀ α : S, ContDiff ℝ (⊤ : ℕ∞) (χ α) := fun α =>
    (h_chi α).choose_spec.1
  have hχ_compact : ∀ α : S, HasCompactSupport (χ α) := fun α =>
    (h_chi α).choose_spec.2.1
  have hχ_support : ∀ α : S, tsupport (χ α) ⊆
      (fun x : M => (toEuclidean (E := E)) (extChartAt I (α : M) x)) '' K_α α :=
    fun α => (h_chi α).choose_spec.2.2.1
  have hχ_close : ∀ α : S,
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) 1 p
        (fun y => chartPushed (I := I) (M := M)
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) (α : M) u y -
            χ α y)
        (chartTargetEuclid (I := I) (M := M) (α : M)) ≤
        ENNReal.ofReal ε_per := fun α => (h_chi α).choose_spec.2.2.2
  have hχ_support_target : ∀ α : S, tsupport (χ α) ⊆
      chartTargetEuclid (I := I) (M := M) (α : M) := by
    intro α
    refine (hχ_support α).trans ?_
    intro y hy
    rcases hy with ⟨x, hxK, hxy⟩
    have hx_chart : x ∈ (chartAt H (α : M)).source := hK_chart α hxK
    have hx_ext : x ∈ (extChartAt I (α : M)).source := by
      rw [extChartAt_source]; exact hx_chart
    have h_target : extChartAt I (α : M) x ∈ (extChartAt I (α : M)).target :=
      (extChartAt I (α : M)).map_source hx_ext
    rw [← hxy]
    exact ⟨extChartAt I (α : M) x, h_target, rfl⟩
  set v : M → ℝ := fun x =>
    ∑ α ∈ S.attach, chartPullback I (α : M) (χ α) x with hv_def
  have hv_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ v := by
    refine contMDiff_finsetSum_chartPullback (I := I) (M := M)
      (S := S.attach) (α := fun α : S => (α : M)) (ψ := fun α => χ α) ?_ ?_ ?_
    · intro α _; exact hχ_smooth α
    · intro α _; exact hχ_compact α
    · intro α _; exact hχ_support_target α
  refine ⟨v, hv_smooth, ?_⟩
  rw [wkpNormChart_eq_finset_sum (I := I) (M := M) 1 hp_one (fun x => u x - v x)]
  have h_per_gamma : ∀ (γ : M), (hγS : γ ∈ S) →
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) 1 p
        (chartPushed (I := I) (M := M)
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) γ
          (fun x => u x - v x))
        (chartTargetEuclid (I := I) (M := M) γ) ≤
        ∑ α ∈ S.attach, ENNReal.ofReal (K_pair ⟨γ, hγS⟩ α) * ENNReal.ofReal ε_per := by
    intro γ hγS
    have h_u_decomp : (fun x : M => u x) =
        fun x =>
          ∑ α ∈ S.attach,
            chartPullback I (α : M)
              (chartPushed (I := I) (M := M)
                (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) (α : M) u) x := by
      have h_decomp := fun_eq_finset_sum_chartPullback_chartPushed
        (I := I) (M := M) u
      rw [h_decomp]
      funext x
      rw [show (∑ α ∈ S, chartPullback I α
            (chartPushed (I := I) (M := M)
              (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α u) x) =
          (∑ α ∈ S.attach, chartPullback I (α : M)
            (chartPushed (I := I) (M := M)
              (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) (α : M) u) x)
          from by rw [Finset.sum_attach S (fun α => chartPullback I α
            (chartPushed (I := I) (M := M)
              (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α u) x)]]
    have h_uv_decomp : (fun x : M => u x - v x) =
        fun x =>
          ∑ α ∈ S.attach,
            chartPullback I (α : M)
              (fun y => chartPushed (I := I) (M := M)
                (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) (α : M) u y -
                χ α y) x := by
      funext x
      have h1 := congrFun h_u_decomp x
      change u x - v x = _
      rw [hv_def]
      simp only
      rw [h1]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro α _
      classical
      by_cases hxα : x ∈ (chartAt H (α : M)).source
      · rw [chartPullback_apply_of_mem (I := I) (M := M) (α : M) _ hxα]
        rw [chartPullback_apply_of_mem (I := I) (M := M) (α : M) _ hxα]
        rw [chartPullback_apply_of_mem (I := I) (M := M) (α : M) _ hxα]
      · rw [chartPullback_apply_of_notMem (I := I) (M := M) (α : M) _ hxα]
        rw [chartPullback_apply_of_notMem (I := I) (M := M) (α : M) _ hxα]
        rw [chartPullback_apply_of_notMem (I := I) (M := M) (α : M) _ hxα]
        ring
    have h_chartPushed_decomp : chartPushed (I := I) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) γ
        (fun x => u x - v x) =
        fun y => ∑ α ∈ S.attach,
          chartPushed (I := I) (M := M)
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) γ
            (chartPullback I (α : M)
              (fun z => chartPushed (I := I) (M := M)
                (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) (α : M) u z -
                χ α z)) y := by
      rw [h_uv_decomp]
      exact chartPushed_finset_sum
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) γ S.attach
        (fun α x => chartPullback I (α : M)
          (fun y => chartPushed (I := I) (M := M)
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) (α : M) u y -
            χ α y) x)
    rw [h_chartPushed_decomp]
    have h_per_alpha : ∀ α ∈ S.attach,
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) 1 p
          (chartPushed (I := I) (M := M)
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) γ
            (chartPullback I (α : M)
              (fun y => chartPushed (I := I) (M := M)
                (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) (α : M) u y -
                χ α y)))
          (chartTargetEuclid (I := I) (M := M) γ) ≤
          ENNReal.ofReal (K_pair ⟨γ, hγS⟩ α) * ENNReal.ofReal ε_per := by
      intro α _hα_mem
      set f_α : EuclN → ℝ :=
        tightenedChartPushed (I := I) (M := M) (α : M) (η_M α) u with hf_α_def
      have h_chartPullback_eq : chartPullback I (α : M)
          (fun y => chartPushed (I := I) (M := M)
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) (α : M) u y -
            χ α y) =
          chartPullback I (α : M) (fun y => f_α y - χ α y) := by
        rw [chartPullback_sub, chartPullback_sub, hf_α_def,
          chartPullback_tightenedChartPushed_eq (I := I) (M := M)
            (α : M) (hη_one_on_tsupport α) u]
      rw [h_chartPullback_eq]
      have hf_α_mem : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
          (d := Module.finrank ℝ E) 1 p f_α
          (chartTargetEuclid (I := I) (M := M) (α : M)) :=
        tightenedChartPushed_memWkp (I := I) (M := M) hp_one hu (α : M)
          (hη_smooth α) (hη_M_compact α) (hη_M_support_chart α)
      have hχ_α_mem : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
          (d := Module.finrank ℝ E) 1 p (χ α)
          (chartTargetEuclid (I := I) (M := M) (α : M)) :=
        DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp_of_smooth_compactSupport
          (d := Module.finrank ℝ E)
          (chartTargetEuclid_isOpen (I := I) (M := M) (α : M))
          (hχ_smooth α) (hχ_compact α) (hχ_support_target α) hp_one 1
      have h_diff_mem : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
          (d := Module.finrank ℝ E) 1 p (fun y => f_α y - χ α y)
          (chartTargetEuclid (I := I) (M := M) (α : M)) :=
        DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.sub
          (d := Module.finrank ℝ E) hp_one
          (chartTargetEuclid_isOpen (I := I) (M := M) (α : M))
          hf_α_mem hχ_α_mem
      have h_diff_support : tsupport (fun y => f_α y - χ α y) ⊆
          (fun x : M => (toEuclidean (E := E)) (extChartAt I (α : M) x)) '' K_α α := by
        have h_support_sub : Function.support (fun y => f_α y - χ α y) ⊆
            Function.support f_α ∪ Function.support (χ α) := by
          intro y hy
          by_cases hyf : y ∈ Function.support f_α
          · exact Or.inl hyf
          · right
            change χ α y ≠ 0
            intro h0
            apply hy
            change f_α y - χ α y = 0
            have : f_α y = 0 := Function.notMem_support.mp hyf
            rw [this, h0, sub_self]
        have h_tsupp_sub : tsupport (fun y => f_α y - χ α y) ⊆
            tsupport f_α ∪ tsupport (χ α) := by
          unfold tsupport
          refine (closure_mono h_support_sub).trans ?_
          rw [closure_union]
        have hf_α_support : tsupport f_α ⊆
            (fun x : M => (toEuclidean (E := E)) (extChartAt I (α : M) x)) '' K_α α :=
          tsupport_tightenedChartPushed_subset (I := I) (M := M) (α : M)
            (hη_M_compact α) (hη_M_support_chart α) (hη_tsupp_K α) u
        exact h_tsupp_sub.trans (Set.union_subset hf_α_support (hχ_support α))
      have h_bd := hK_pair_bound ⟨γ, hγS⟩ α h_diff_mem h_diff_support
      have h_diff_close :
          DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
            (d := Module.finrank ℝ E) 1 p
            (fun y => f_α y - χ α y)
            (chartTargetEuclid (I := I) (M := M) (α : M)) ≤
          ENNReal.ofReal ε_per := by
        rw [hf_α_def]
        rw [wkpNorm_tightenedChartPushed_sub_eq (I := I) (M := M) hp_one (α : M)
          (hη_one_on_tsupport α) u (χ α)]
        exact hχ_close α
      refine h_bd.trans ?_
      exact mul_le_mul_of_nonneg_left h_diff_close (zero_le)
    have h_summand_mem : ∀ α ∈ S.attach,
        DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
          (d := Module.finrank ℝ E) 1 p
          (chartPushed (I := I) (M := M)
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) γ
            (chartPullback I (α : M)
              (fun y => chartPushed (I := I) (M := M)
                (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) (α : M) u y -
                χ α y)))
          (chartTargetEuclid (I := I) (M := M) γ) := by
      intro α _hα_mem
      set f_α : EuclN → ℝ :=
        tightenedChartPushed (I := I) (M := M) (α : M) (η_M α) u with hf_α_def'
      have hf_α_mem : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
          (d := Module.finrank ℝ E) 1 p f_α
          (chartTargetEuclid (I := I) (M := M) (α : M)) :=
        tightenedChartPushed_memWkp (I := I) (M := M) hp_one hu (α : M)
          (hη_smooth α) (hη_M_compact α) (hη_M_support_chart α)
      have hχ_α_mem : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
          (d := Module.finrank ℝ E) 1 p (χ α)
          (chartTargetEuclid (I := I) (M := M) (α : M)) :=
        DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp_of_smooth_compactSupport
          (d := Module.finrank ℝ E)
          (chartTargetEuclid_isOpen (I := I) (M := M) (α : M))
          (hχ_smooth α) (hχ_compact α) (hχ_support_target α) hp_one 1
      have h_diff_mem : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
          (d := Module.finrank ℝ E) 1 p (fun y => f_α y - χ α y)
          (chartTargetEuclid (I := I) (M := M) (α : M)) :=
        DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.sub
          (d := Module.finrank ℝ E) hp_one
          (chartTargetEuclid_isOpen (I := I) (M := M) (α : M))
          hf_α_mem hχ_α_mem
      have h_diff_support : tsupport (fun y => f_α y - χ α y) ⊆
          (fun x : M => (toEuclidean (E := E)) (extChartAt I (α : M) x)) '' K_α α := by
        have h_support_sub : Function.support (fun y => f_α y - χ α y) ⊆
            Function.support f_α ∪ Function.support (χ α) := by
          intro y hy
          by_cases hyf : y ∈ Function.support f_α
          · exact Or.inl hyf
          · right
            change χ α y ≠ 0
            intro h0
            apply hy
            change f_α y - χ α y = 0
            have : f_α y = 0 := Function.notMem_support.mp hyf
            rw [this, h0, sub_self]
        have h_tsupp_sub : tsupport (fun y => f_α y - χ α y) ⊆
            tsupport f_α ∪ tsupport (χ α) := by
          unfold tsupport
          refine (closure_mono h_support_sub).trans ?_
          rw [closure_union]
        have hf_α_support : tsupport f_α ⊆
            (fun x : M => (toEuclidean (E := E)) (extChartAt I (α : M) x)) '' K_α α :=
          tsupport_tightenedChartPushed_subset (I := I) (M := M) (α : M)
            (hη_M_compact α) (hη_M_support_chart α) (hη_tsupp_K α) u
        exact h_tsupp_sub.trans (Set.union_subset hf_α_support (hχ_support α))
      have h_mem_cross : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
          (d := Module.finrank ℝ E) 1 p
          (chartPushed (I := I) (M := M)
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) γ
            (chartPullback I (α : M) (fun y => f_α y - χ α y)))
          (chartTargetEuclid (I := I) (M := M) γ) :=
        MemWkp_of_cross_chart_pushforward (I := I) (M := M) γ (α : M)
          (hK_compact α) (hK_chart α) hp_one hp_top h_diff_mem h_diff_support
      have h_eq : chartPullback I (α : M)
          (fun y => chartPushed (I := I) (M := M)
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) (α : M) u y -
            χ α y) =
          chartPullback I (α : M) (fun y => f_α y - χ α y) := by
        rw [chartPullback_sub, chartPullback_sub, hf_α_def',
          chartPullback_tightenedChartPushed_eq (I := I) (M := M)
            (α : M) (hη_one_on_tsupport α) u]
      simpa [h_eq] using h_mem_cross
    set Ωγ := chartTargetEuclid (I := I) (M := M) γ with hΩγ_def
    have hΩγ_open : IsOpen Ωγ := chartTargetEuclid_isOpen (I := I) (M := M) γ
    have h_total_bound : DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) 1 p
        (fun y => ∑ α ∈ S.attach,
          chartPushed (I := I) (M := M)
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) γ
            (chartPullback I (α : M)
              (fun z => chartPushed (I := I) (M := M)
                (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) (α : M) u z -
                χ α z)) y)
        Ωγ ≤
      ∑ α ∈ S.attach, ENNReal.ofReal (K_pair ⟨γ, hγS⟩ α) * ENNReal.ofReal ε_per := by
      set F : (↥S) → EuclN → ℝ := fun (α' : S) y =>
        chartPushed (I := I) (M := M)
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) γ
          (chartPullback I (α' : M)
            (fun z => chartPushed (I := I) (M := M)
              (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) (α' : M) u z -
              χ α' z)) y with hF_def
      have hF_mem : ∀ (α' : S) (h : α' ∈ S.attach),
          DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
            (d := Module.finrank ℝ E) 1 p (F α') Ωγ := by
        intro α' hα'
        simpa [hF_def] using h_summand_mem α' hα'
      induction S.attach using Finset.induction_on with
      | empty =>
          simp [DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_zero_fun_zero
            (d := Module.finrank ℝ E) hp_one hΩγ_open]
      | insert α T hαT ih =>
          have hsum_eq : (fun y => ∑ α' ∈ insert α T, F α' y) =
              (fun y => F α y + ∑ α' ∈ T, F α' y) := by
            ext y; simp [Finset.sum_insert hαT]
          rw [hsum_eq]
          have h_mem_α : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
              (d := Module.finrank ℝ E) 1 p (F α) Ωγ :=
            hF_mem α (Finset.mem_attach _ _)
          have h_mem_sum : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
              (d := Module.finrank ℝ E) 1 p (fun y => ∑ α' ∈ T, F α' y) Ωγ := by
            refine Finset.induction_on T ?_ ?_
            · exact DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp_zero_fun
                (d := Module.finrank ℝ E) hp_one hΩγ_open
            · intro β T' hβT' ih_sum
              have hsum_eq' : (fun y => ∑ β' ∈ insert β T', F β' y) =
                  (fun y => F β y + ∑ β' ∈ T', F β' y) := by
                ext y; simp [Finset.sum_insert hβT']
              rw [hsum_eq']
              exact DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.add
                (d := Module.finrank ℝ E) hp_one hΩγ_open
                (hF_mem β (Finset.mem_attach _ _)) ih_sum
          refine (DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_add_le
            (d := Module.finrank ℝ E) hp_one hΩγ_open h_mem_α h_mem_sum).trans ?_
          rw [Finset.sum_insert hαT]
          refine add_le_add ?_ ?_
          · exact h_per_alpha α (Finset.mem_attach _ _)
          · exact ih
    exact h_total_bound
  let f : S → ENNReal := fun (γ : S) =>
    DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
      (d := Module.finrank ℝ E) 1 p
      (chartPushed (I := I) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) γ.val
        (fun x => u x - v x))
      (chartTargetEuclid (I := I) (M := M) γ.val)
  have h_f_bound : ∀ (γ : S), f γ ≤ ∑ α : S, ENNReal.ofReal (K_pair γ α) * ENNReal.ofReal
    ε_per := by
    intro γ
    dsimp [f]
    simpa [Finset.sum_attach (s := Integral.Measure.chartAtlasPOUFinset), hS_def] using
      h_per_gamma γ.val γ.property
  rw [← Finset.sum_attach (s := S)]
  calc
    (∑ γ : S, f γ) ≤ (∑ γ : S, ∑ α : S, ENNReal.ofReal (K_pair γ α) * ENNReal.ofReal ε_per) :=
      Finset.sum_le_sum (fun γ _ => h_f_bound γ)
    _ ≤ ENNReal.ofReal ε := by
      calc
        (∑ γ : S, ∑ α : S, ENNReal.ofReal (K_pair γ α) * ENNReal.ofReal ε_per)
            = (∑ γ : S, ∑ α : S, ENNReal.ofReal (K_pair γ α * ε_per)) := by
          refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun α _ => ?_
          rw [ENNReal.ofReal_mul ((hK_pair_pos γ α).le)]
        _ = ENNReal.ofReal (∑ γ : S, ∑ α : S, (K_pair γ α * ε_per)) := by
          calc
            (∑ γ : S, ∑ α : S, ENNReal.ofReal (K_pair γ α * ε_per))
                = (∑ γ : S, ENNReal.ofReal (∑ α : S, (K_pair γ α * ε_per))) := by
              refine Finset.sum_congr rfl (fun γ _ => ?_)
              rw [ENNReal.ofReal_sum_of_nonneg (fun α hα =>
                mul_nonneg ((hK_pair_pos γ α).le) hε_per_pos.le)]
            _ = ENNReal.ofReal (∑ γ : S, ∑ α : S, (K_pair γ α * ε_per)) := by
              rw [ENNReal.ofReal_sum_of_nonneg (fun γ hγ =>
                Finset.sum_nonneg (fun α hα =>
                  mul_nonneg ((hK_pair_pos γ α).le) hε_per_pos.le))]
        _ = ENNReal.ofReal ((∑ γ : S, ∑ α : S, K_pair γ α) * ε_per) := by
          simp [Finset.sum_mul]
        _ = ENNReal.ofReal ((K_total - 1) * ε_per) := by
          rw [hK_total_def]
          ring_nf
        _ ≤ ENNReal.ofReal (K_total * ε_per) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by
            have : 0 ≤ 1 := by norm_num
            linarith) hε_per_pos.le)
        _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hK_total_eps_le

end Chart
end Sobolev
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Approximation/Density/FirstOrder.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Manifold/Morrey/Basic.lean ======
section



noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold Function
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

def chartSmoothExt (α : M) (f : M → ℝ) : EuclN → ℝ := by
  classical
  exact fun y =>
    if (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target then
      f ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
    else 0

omit [IsManifold I ∞ M] in
private lemma chartSmoothExt_apply_of_mem_target
    (α : M) (f : M → ℝ) {y : EuclN}
    (hy : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target) :
    chartSmoothExt (I := I) (M := M) α f y =
      f ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) := by
  classical
  change (if (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target then
      f ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
    else 0) = f ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
  rw [ite_eq_left hy]

omit [IsManifold I ∞ M] in
private lemma chartSmoothExt_apply_of_notMem_target
    (α : M) (f : M → ℝ) {y : EuclN}
    (hy : (toEuclidean (E := E)).symm y ∉ (extChartAt I α).target) :
    chartSmoothExt (I := I) (M := M) α f y = 0 := by
  classical
  change (if (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target then
      f ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
    else 0) = 0
  rw [ite_eq_right hy]

omit [IsManifold I ∞ M] in
private lemma chartSmoothExt_apply_of_mem_chartTargetEuclid
    (α : M) (f : M → ℝ) {y : EuclN}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    chartSmoothExt (I := I) (M := M) α f y =
      f ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) := by
  classical
  apply chartSmoothExt_apply_of_mem_target
  rw [chartTargetEuclid_eq_preimage_symm (I := I) (M := M)] at hy
  exact hy

omit [IsManifold I ∞ M] in
private lemma chartSmoothExt_apply_of_notMem_chartTargetEuclid
    (α : M) (f : M → ℝ) {y : EuclN}
    (hy : y ∉ chartTargetEuclid (I := I) (M := M) α) :
    chartSmoothExt (I := I) (M := M) α f y = 0 := by
  classical
  apply chartSmoothExt_apply_of_notMem_target
  rw [chartTargetEuclid_eq_preimage_symm (I := I) (M := M)] at hy
  exact hy

omit [IsManifold I ∞ M] in
private lemma chartSmoothExt_eq_chartPushed_on_target
    (ρ : SmoothPartitionOfUnity M I M Set.univ)
    (α : M) (u : M → ℝ) {y : EuclN}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    chartSmoothExt (I := I) (M := M) α
        (fun x : M => (ρ α : C^∞⟮I, M; ℝ⟯) x * u x) y =
      chartPushed (I := I) (M := M) ρ α u y := by
  classical
  rw [chartSmoothExt_apply_of_mem_chartTargetEuclid (I := I) (M := M) α _ hy]
  unfold chartPushed
  rfl

omit [IsManifold I ∞ M] in
private lemma image_toEuclidean_chart_tsupport_isCompact
    [CompactSpace M] {f : M → ℝ} {α : M}
    (hf_support : tsupport f ⊆ (chartAt H α).source) :
    IsCompact ((toEuclidean (E := E)) ''
      ((extChartAt I α) '' (tsupport f))) := by
  have hKE := image_extChartAt_tsupport_compact_subset_target
    (I := I) (M := M) (u := f) (α := α) hf_support
  exact hKE.1.image (toEuclidean (E := E)).continuous

omit [IsManifold I ∞ M] in
private lemma image_toEuclidean_chart_tsupport_subset_chartTargetEuclid
    {f : M → ℝ} {α : M}
    (hf_support : tsupport f ⊆ (chartAt H α).source) :
    (toEuclidean (E := E)) ''
        ((extChartAt I α) '' (tsupport f)) ⊆
      chartTargetEuclid (I := I) (M := M) α :=
  image_toEuclidean_extChartAt_tsupport_subset_chartTargetEuclid
    (I := I) (M := M) (u := f) (α := α) hf_support

omit [IsManifold I ∞ M] in
private lemma chartSmoothExt_eq_zero_off_image_tsupport
    (α : M) {f : M → ℝ}
    (_hf_support : tsupport f ⊆ (chartAt H α).source) {y : EuclN}
    (hy_off : y ∉ (toEuclidean (E := E)) ''
        ((extChartAt I α) '' (tsupport f))) :
    chartSmoothExt (I := I) (M := M) α f y = 0 := by
  classical
  by_cases hy_target : y ∈ chartTargetEuclid (I := I) (M := M) α
  · obtain ⟨z, hz_target, hzy⟩ := hy_target
    have hy_target' : y ∈ chartTargetEuclid (I := I) (M := M) α := ⟨z, hz_target, hzy⟩
    have hy_symm : (toEuclidean (E := E)).symm y = z := by
      rw [← hzy]; exact (toEuclidean (E := E)).symm_apply_apply z
    rw [chartSmoothExt_apply_of_mem_chartTargetEuclid (I := I) (M := M) α f hy_target',
      hy_symm]
    by_contra hne
    apply hy_off
    have hsymm_in_support : (extChartAt I α).symm z ∈ tsupport f :=
      subset_tsupport _ (Function.mem_support.mpr hne)
    have hz_eq : (extChartAt I α) ((extChartAt I α).symm z) = z :=
      (extChartAt I α).right_inv hz_target
    refine ⟨z, ⟨(extChartAt I α).symm z, hsymm_in_support, hz_eq⟩, hzy⟩
  · exact chartSmoothExt_apply_of_notMem_chartTargetEuclid (I := I) (M := M) α f hy_target

omit [IsManifold I ∞ M] in
private lemma hasCompactSupport_chartSmoothExt
    [CompactSpace M] (α : M) {f : M → ℝ}
    (hf_support : tsupport f ⊆ (chartAt H α).source) :
    HasCompactSupport (chartSmoothExt (I := I) (M := M) α f) := by
  classical
  set K : Set EuclN :=
    (toEuclidean (E := E)) '' ((extChartAt I α) '' (tsupport f)) with hK_def
  have hK_compact : IsCompact K :=
    image_toEuclidean_chart_tsupport_isCompact
      (I := I) (M := M) (f := f) (α := α) hf_support
  apply HasCompactSupport.of_support_subset_isCompact hK_compact
  intro y hy_support
  by_contra hyK
  apply hy_support
  exact chartSmoothExt_eq_zero_off_image_tsupport
    (I := I) (M := M) α (f := f) hf_support hyK

omit [IsManifold I ∞ M] in
private lemma tsupport_chartSmoothExt_subset
    [CompactSpace M] (α : M) {f : M → ℝ}
    (hf_support : tsupport f ⊆ (chartAt H α).source) :
    tsupport (chartSmoothExt (I := I) (M := M) α f) ⊆
      (toEuclidean (E := E)) '' ((extChartAt I α) '' (tsupport f)) := by
  classical
  set K : Set EuclN :=
    (toEuclidean (E := E)) '' ((extChartAt I α) '' (tsupport f)) with hK_def
  have hK_compact : IsCompact K :=
    image_toEuclidean_chart_tsupport_isCompact
      (I := I) (M := M) (f := f) (α := α) hf_support
  have hK_closed : IsClosed K := hK_compact.isClosed
  have h_support_sub : Function.support (chartSmoothExt (I := I) (M := M) α f) ⊆ K := by
    intro y hy
    by_contra hyK
    apply hy
    exact chartSmoothExt_eq_zero_off_image_tsupport
      (I := I) (M := M) α (f := f) hf_support hyK
  rw [tsupport]
  exact hK_closed.closure_subset_iff.mpr h_support_sub

private lemma contDiffOn_chartSmoothExt_formula
    (α : M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    ContDiffOn ℝ ∞
        (fun y : EuclN =>
          f ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))
        (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have hscalar : ContDiffOn ℝ ∞
      (fun y : E => f ((extChartAt I α).symm y))
      (extChartAt I α).target := by
    exact DifferentialGeometry.Integral.DivergenceTheorem.scalarOnE_contDiffOn (I := I) α hf
  have htoEuc_symm_smooth : ContDiff ℝ ∞ ((toEuclidean (E := E)).symm) :=
    ContinuousLinearEquiv.contDiff _
  have hmaps : Set.MapsTo ((toEuclidean (E := E)).symm)
      (chartTargetEuclid (I := I) (M := M) α) (extChartAt I α).target := by
    intro y hy
    rw [chartTargetEuclid_eq_preimage_symm (I := I) (M := M)] at hy
    exact hy
  exact hscalar.comp htoEuc_symm_smooth.contDiffOn hmaps

private lemma contDiffAt_chartSmoothExt_of_mem_target
    (α : M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    [I.Boundaryless] {y : EuclN}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    ContDiffAt ℝ ∞ (chartSmoothExt (I := I) (M := M) α f) y := by
  classical
  have hOpen : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  have hContDiffOn := contDiffOn_chartSmoothExt_formula (I := I) (M := M) α hf
  have hContDiffAt_formula : ContDiffAt ℝ ∞
      (fun y : EuclN => f ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) y := by
    have hwithin : ContDiffWithinAt ℝ ∞
        (fun y : EuclN => f ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))
        (chartTargetEuclid (I := I) (M := M) α) y := hContDiffOn y hy
    exact hwithin.contDiffAt (hOpen.mem_nhds hy)
  apply hContDiffAt_formula.congr_of_eventuallyEq
  filter_upwards [hOpen.mem_nhds hy] with z hz
  rw [chartSmoothExt_apply_of_mem_chartTargetEuclid (I := I) (M := M) α f hz]

omit [IsManifold I ∞ M] in
private lemma contDiffAt_chartSmoothExt_of_notMem_image_tsupport
    (α : M) {f : M → ℝ}
    (hf_support : tsupport f ⊆ (chartAt H α).source)
    (hf_compact : IsCompact (tsupport f)) {y : EuclN}
    (hy_off : y ∉ (toEuclidean (E := E)) ''
        ((extChartAt I α) '' (tsupport f))) :
    ContDiffAt ℝ ∞ (chartSmoothExt (I := I) (M := M) α f) y := by
  classical
  set K : Set EuclN :=
    (toEuclidean (E := E)) '' ((extChartAt I α) '' (tsupport f)) with hK_def
  have hK_compact : IsCompact K := by
    have hsub : tsupport f ⊆ (extChartAt I α).source := by
      intro x hx
      rw [DifferentialGeometry.Integral.Measure.extChartAt_source_eq_chartAt_source
        (I := I) (M := M)]
      exact hf_support hx
    have hcont : ContinuousOn (extChartAt I α) (tsupport f) :=
      (continuousOn_extChartAt α).mono hsub
    have h1 : IsCompact ((extChartAt I α) '' (tsupport f)) :=
      hf_compact.image_of_continuousOn hcont
    exact h1.image (toEuclidean (E := E)).continuous
  have hK_closed : IsClosed K := hK_compact.isClosed
  have hK_compl_open : IsOpen Kᶜ := hK_closed.isOpen_compl
  have hy_compl : y ∈ Kᶜ := hy_off
  apply ContDiffAt.congr_of_eventuallyEq (f := fun _ : EuclN => (0 : ℝ)) contDiffAt_const
  filter_upwards [hK_compl_open.mem_nhds hy_compl] with z hz
  exact chartSmoothExt_eq_zero_off_image_tsupport
    (I := I) (M := M) α (f := f) hf_support hz

private lemma contDiff_chartSmoothExt
    (α : M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    [I.Boundaryless]
    (hf_support : tsupport f ⊆ (chartAt H α).source)
    (hf_compact : IsCompact (tsupport f)) :
    ContDiff ℝ ∞ (chartSmoothExt (I := I) (M := M) α f) := by
  classical
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy_target : y ∈ chartTargetEuclid (I := I) (M := M) α
  · exact contDiffAt_chartSmoothExt_of_mem_target (I := I) (M := M) α hf hy_target
  · have hy_off : y ∉ (toEuclidean (E := E)) ''
        ((extChartAt I α) '' (tsupport f)) := by
      intro hy_in
      apply hy_target
      exact image_toEuclidean_chart_tsupport_subset_chartTargetEuclid
        (I := I) (M := M) (f := f) (α := α) hf_support hy_in
    exact contDiffAt_chartSmoothExt_of_notMem_image_tsupport
      (I := I) (M := M) α (f := f) hf_support hf_compact hy_off

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma tsupport_pou_mul_subset_chart_source
    (ρ : SmoothPartitionOfUnity M I M Set.univ)
    (hρ : ρ.IsSubordinate (fun β : M => (chartAt H β).source))
    (α : M) (u : M → ℝ) :
    tsupport (fun x : M => (ρ α : C^∞⟮I, M; ℝ⟯) x * u x) ⊆
      (chartAt H α).source := by
  have h1 : tsupport (fun x : M => (ρ α : C^∞⟮I, M; ℝ⟯) x * u x) ⊆
      tsupport ((ρ α : C^∞⟮I, M; ℝ⟯) : M → ℝ) := by
    have h_eq : (fun x : M => (ρ α : C^∞⟮I, M; ℝ⟯) x * u x) =
        (fun x : M => (ρ α : C^∞⟮I, M; ℝ⟯) x • u x) := by funext x; rfl
    rw [h_eq]
    exact tsupport_smul_subset_left
      (f := fun x : M => ((ρ α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) (g := u)
  exact h1.trans (hρ α)

lemma contDiff_chartSmoothExt_pou_mul
    [CompactSpace M] [I.Boundaryless]
    (α : M) (ρ : SmoothPartitionOfUnity M I M Set.univ)
    (hρ : ρ.IsSubordinate (fun β : M => (chartAt H β).source))
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) :
    ContDiff ℝ ∞ (chartSmoothExt (I := I) (M := M) α
      (fun x : M => (ρ α : C^∞⟮I, M; ℝ⟯) x * u x)) := by
  set f : M → ℝ := fun x : M => (ρ α : C^∞⟮I, M; ℝ⟯) x * u x with hf_def
  have hf_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ f :=
    ((ρ α : C^∞⟮I, M; ℝ⟯).contMDiff).mul hu
  have hf_support : tsupport f ⊆ (chartAt H α).source :=
    tsupport_pou_mul_subset_chart_source (I := I) (M := M) ρ hρ α u
  have hf_compact : IsCompact (tsupport f) := (isClosed_tsupport _).isCompact
  exact contDiff_chartSmoothExt (I := I) (M := M) α hf_smooth hf_support hf_compact

omit [IsManifold I ∞ M] in
lemma hasCompactSupport_chartSmoothExt_pou_mul
    [CompactSpace M] (α : M) (ρ : SmoothPartitionOfUnity M I M Set.univ)
    (hρ : ρ.IsSubordinate (fun β : M => (chartAt H β).source)) (u : M → ℝ) :
    HasCompactSupport (chartSmoothExt (I := I) (M := M) α
      (fun x : M => (ρ α : C^∞⟮I, M; ℝ⟯) x * u x)) := by
  set f : M → ℝ := fun x : M => (ρ α : C^∞⟮I, M; ℝ⟯) x * u x with hf_def
  have hf_support : tsupport f ⊆ (chartAt H α).source :=
    tsupport_pou_mul_subset_chart_source (I := I) (M := M) ρ hρ α u
  exact hasCompactSupport_chartSmoothExt (I := I) (M := M) α hf_support

omit [IsManifold I ∞ M] in
private lemma tsupport_chartSmoothExt_pou_mul_subset_chart_image
    [CompactSpace M] (α : M) (ρ : SmoothPartitionOfUnity M I M Set.univ)
    (hρ : ρ.IsSubordinate (fun β : M => (chartAt H β).source)) (u : M → ℝ) :
    tsupport (chartSmoothExt (I := I) (M := M) α
      (fun x : M => (ρ α : C^∞⟮I, M; ℝ⟯) x * u x)) ⊆
      (toEuclidean (E := E)) ''
        ((extChartAt I α) ''
          (tsupport ((ρ α : C^∞⟮I, M; ℝ⟯) : M → ℝ))) := by
  have hsupp_pou_mul : tsupport (fun x : M => (ρ α : C^∞⟮I, M; ℝ⟯) x * u x) ⊆
      (chartAt H α).source :=
    tsupport_pou_mul_subset_chart_source (I := I) (M := M) ρ hρ α u
  have hsubset_tsupport : tsupport (fun x : M => (ρ α : C^∞⟮I, M; ℝ⟯) x * u x) ⊆
      tsupport ((ρ α : C^∞⟮I, M; ℝ⟯) : M → ℝ) := by
    have h_eq : (fun x : M => (ρ α : C^∞⟮I, M; ℝ⟯) x * u x) =
        (fun x : M => (ρ α : C^∞⟮I, M; ℝ⟯) x • u x) := by funext x; rfl
    rw [h_eq]
    exact tsupport_smul_subset_left
      (f := fun x : M => ((ρ α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) (g := u)
  have hstep := tsupport_chartSmoothExt_subset (I := I) (M := M) α (f :=
    fun x : M => (ρ α : C^∞⟮I, M; ℝ⟯) x * u x) hsupp_pou_mul
  refine hstep.trans ?_
  intro y ⟨z, ⟨x, hx_support, hxz⟩, hzy⟩
  refine ⟨z, ⟨x, hsubset_tsupport hx_support, hxz⟩, hzy⟩

variable [T2Space M] [CompactSpace M] [I.Boundaryless]

def chartCarrier (α : M) : Set EuclN :=
  (toEuclidean (E := E)) ''
    ((extChartAt I α) ''
      (tsupport ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
        : C^∞⟮I, M; ℝ⟯) : M → ℝ)))

omit [I.Boundaryless] in
lemma chartCarrier_isCompact (α : M) :
    IsCompact (chartCarrier (I := I) (M := M) α) := by
  unfold chartCarrier
  set Tα : Set M := tsupport
    ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
      : C^∞⟮I, M; ℝ⟯) : M → ℝ) with hTα_def
  have hTα_compact : IsCompact Tα := (isClosed_tsupport _).isCompact
  have hTα_chart_source : Tα ⊆ (chartAt H α).source :=
    DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I M α
  have hTα_ext_source : Tα ⊆ (extChartAt I α).source := by
    intro x hx
    rw [DifferentialGeometry.Integral.Measure.extChartAt_source_eq_chartAt_source
      (I := I) (M := M)]
    exact hTα_chart_source hx
  have hcont_ext : ContinuousOn (extChartAt I α) Tα :=
    (continuousOn_extChartAt α).mono hTα_ext_source
  have hImage_ext_compact : IsCompact ((extChartAt I α) '' Tα) :=
    hTα_compact.image_of_continuousOn hcont_ext
  exact hImage_ext_compact.image (toEuclidean (E := E)).continuous

omit [I.Boundaryless] in
lemma chartCarrier_subset_chartTargetEuclid (α : M) :
    chartCarrier (I := I) (M := M) α ⊆ chartTargetEuclid (I := I) (M := M) α := by
  unfold chartCarrier
  set Tα : Set M := tsupport
    ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
      : C^∞⟮I, M; ℝ⟯) : M → ℝ) with hTα_def
  have hTα_chart_source : Tα ⊆ (chartAt H α).source :=
    DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I M α
  have hTα_ext_source : Tα ⊆ (extChartAt I α).source := by
    intro x hx
    rw [DifferentialGeometry.Integral.Measure.extChartAt_source_eq_chartAt_source
      (I := I) (M := M)]
    exact hTα_chart_source hx
  rintro y ⟨z, ⟨x, hx_support, hxz⟩, hzy⟩
  refine ⟨z, ?_, hzy⟩
  rw [← hxz]
  exact (extChartAt I α).map_source (hTα_ext_source hx_support)

noncomputable def chartRadius (α : M) : ℝ :=
  (((chartCarrier_isCompact (I := I) (M := M) α).isBounded.subset_ball_lt
      0 (0 : EuclN)).choose) * 2 + 1

omit [I.Boundaryless] in
lemma chartRadius_pos (α : M) : 0 < chartRadius (I := I) (M := M) α := by
  unfold chartRadius
  have h := ((chartCarrier_isCompact (I := I) (M := M) α).isBounded.subset_ball_lt
    0 (0 : EuclN)).choose_spec
  linarith [h.1]

omit [I.Boundaryless] in
lemma chartCarrier_subset_half_ball (α : M) :
    chartCarrier (I := I) (M := M) α ⊆
      Metric.ball (0 : EuclN) (chartRadius (I := I) (M := M) α / 2) := by
  unfold chartRadius
  have h := ((chartCarrier_isCompact (I := I) (M := M) α).isBounded.subset_ball_lt
    0 (0 : EuclN)).choose_spec
  have h1 : 0 < (((chartCarrier_isCompact (I := I) (M := M) α).isBounded.subset_ball_lt
      0 (0 : EuclN)).choose) := h.1
  have h2 : chartCarrier (I := I) (M := M) α ⊆
      Metric.ball (0 : EuclN)
        (((chartCarrier_isCompact (I := I) (M := M) α).isBounded.subset_ball_lt
          0 (0 : EuclN)).choose) := h.2
  refine h2.trans ?_
  intro y hy
  rw [Metric.mem_ball] at hy ⊢
  have h_ineq : (((chartCarrier_isCompact (I := I) (M := M) α).isBounded.subset_ball_lt
      0 (0 : EuclN)).choose) ≤
      (((chartCarrier_isCompact (I := I) (M := M) α).isBounded.subset_ball_lt
        0 (0 : EuclN)).choose * 2 + 1) / 2 := by
    linarith
  linarith

omit [I.Boundaryless] in
lemma chartCarrier_subset_radius_ball (α : M) :
    chartCarrier (I := I) (M := M) α ⊆
      Metric.ball (0 : EuclN) (chartRadius (I := I) (M := M) α) := by
  refine (chartCarrier_subset_half_ball (I := I) (M := M) α).trans ?_
  intro y hy
  rw [Metric.mem_ball] at hy ⊢
  have h := chartRadius_pos (I := I) (M := M) α
  linarith

omit [I.Boundaryless] in
lemma tsupport_chartSmoothExt_pou_mul_subset_chartCarrier
    (α : M) (u : M → ℝ) :
    tsupport (chartSmoothExt (I := I) (M := M) α
      (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
        : C^∞⟮I, M; ℝ⟯) x * u x)) ⊆
      chartCarrier (I := I) (M := M) α := by
  unfold chartCarrier
  exact tsupport_chartSmoothExt_pou_mul_subset_chart_image
    (I := I) (M := M) α (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M)
    (DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I M) u

omit [I.Boundaryless] in
private lemma chartSmoothExt_pou_mul_eq_zero_off_half_ball
    (α : M) (u : M → ℝ) {y : EuclN}
    (hy : y ∉ Metric.ball (0 : EuclN) (chartRadius (I := I) (M := M) α / 2)) :
    chartSmoothExt (I := I) (M := M) α
      (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
        : C^∞⟮I, M; ℝ⟯) x * u x) y = 0 := by
  by_contra hne
  apply hy
  have h_in_support : y ∈ Function.support (chartSmoothExt (I := I) (M := M) α
      (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
        : C^∞⟮I, M; ℝ⟯) x * u x)) := Function.mem_support.mpr hne
  have h_in_tsupport := subset_tsupport _ h_in_support
  exact chartCarrier_subset_half_ball (I := I) (M := M) α
    (tsupport_chartSmoothExt_pou_mul_subset_chartCarrier (I := I) (M := M) α u
      h_in_tsupport)

private lemma chartSmoothExt_morrey_sup_uniform
    (α : M) {p : ℝ} (hp : (Module.finrank ℝ E : ℝ) < p)
    [NeZero (Module.finrank ℝ E)] :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {u : M → ℝ}, ContMDiff I 𝓘(ℝ, ℝ) ∞ u →
        ∀ y : EuclN, ‖chartSmoothExt (I := I) (M := M) α
          (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
            : C^∞⟮I, M; ℝ⟯) x * u x) y‖ ≤ C *
          ((eLpNorm (chartSmoothExt (I := I) (M := M) α
              (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
                : C^∞⟮I, M; ℝ⟯) x * u x)) (ENNReal.ofReal p)
              (volume.restrict (Metric.ball (0 : EuclN) (chartRadius (I := I) (M := M) α)))).toReal
                +
           (eLpNorm (fun z => ‖fderiv ℝ (chartSmoothExt (I := I) (M := M) α
              (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
                : C^∞⟮I, M; ℝ⟯) x * u x)) z‖) (ENNReal.ofReal p)
             (volume.restrict (Metric.ball (0 : EuclN)
               (chartRadius (I := I) (M := M) α)))).toReal) := by
  classical
  have hR_pos : 0 < chartRadius (I := I) (M := M) α := chartRadius_pos (I := I) (M := M) α
  obtain ⟨C, hC_nn, hbound⟩ :=
    DifferentialGeometry.Analysis.Sobolev.EuclideanMorrey.smooth_morrey_sup_bound_uniform
      (d := Module.finrank ℝ E) hp
      (x₀ := (0 : EuclN)) (R := chartRadius (I := I) (M := M) α) hR_pos
  refine ⟨C, hC_nn, ?_⟩
  intro u hu y
  set f : EuclN → ℝ := chartSmoothExt (I := I) (M := M) α
    (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
      : C^∞⟮I, M; ℝ⟯) x * u x) with hf_def
  have hf_smooth : ContDiff ℝ ∞ f := by
    rw [hf_def]
    exact contDiff_chartSmoothExt_pou_mul (I := I) (M := M) α
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M)
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I M) hu
  have hf_smooth_top : ContDiff ℝ (⊤ : ℕ∞) f := by
    have : ContDiff ℝ ∞ f := hf_smooth
    exact this
  by_cases hy_half : y ∈ Metric.ball (0 : EuclN) (chartRadius (I := I) (M := M) α / 2)
  · exact hbound hf_smooth_top y hy_half
  · have hf_y_zero : f y = 0 :=
      chartSmoothExt_pou_mul_eq_zero_off_half_ball (I := I) (M := M) α u hy_half
    rw [hf_y_zero, norm_zero]
    have h_nn1 : 0 ≤ (eLpNorm f (ENNReal.ofReal p)
        (volume.restrict (Metric.ball (0 : EuclN) (chartRadius (I := I) (M := M) α)))).toReal :=
      ENNReal.toReal_nonneg
    have h_nn2 : 0 ≤ (eLpNorm (fun z => ‖fderiv ℝ f z‖) (ENNReal.ofReal p)
        (volume.restrict (Metric.ball (0 : EuclN) (chartRadius (I := I) (M := M) α)))).toReal :=
      ENNReal.toReal_nonneg
    have h_RHS_nn : 0 ≤ C *
        ((eLpNorm f (ENNReal.ofReal p)
            (volume.restrict (Metric.ball (0 : EuclN) (chartRadius (I := I) (M := M) α)))).toReal +
         (eLpNorm (fun z => ‖fderiv ℝ f z‖) (ENNReal.ofReal p)
            (volume.restrict (Metric.ball (0 : EuclN)
              (chartRadius (I := I) (M := M) α)))).toReal) := by
      apply mul_nonneg hC_nn
      linarith
    exact h_RHS_nn

omit [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless] in
private lemma chartSmoothExt_eq_zero_off_target
    (α : M) (f : M → ℝ) {y : EuclN}
    (hy : y ∉ chartTargetEuclid (I := I) (M := M) α) :
    chartSmoothExt (I := I) (M := M) α f y = 0 :=
  chartSmoothExt_apply_of_notMem_chartTargetEuclid (I := I) (M := M) α f hy

omit [FiniteDimensional ℝ E] in
private lemma fderiv_eq_zero_off_tsupport_subset_closed
    {h : EuclN → ℝ} {K : Set EuclN} (hK_closed : IsClosed K)
    (hh_support : tsupport h ⊆ K) {y : EuclN} (hy : y ∉ K) :
    fderiv ℝ h y = 0 := by
  have hy_off_tsupp : y ∉ tsupport h := fun hyt => hy (hh_support hyt)
  have h_compl : Kᶜ ∈ 𝓝 y := hK_closed.isOpen_compl.mem_nhds hy
  have hh_zero_eventually : h =ᶠ[𝓝 y] (fun _ : EuclN => (0 : ℝ)) := by
    refine Filter.eventuallyEq_of_mem h_compl ?_
    intro z hz
    have hz_off_tsupp : z ∉ tsupport h := fun hzt => hz (hh_support hzt)
    exact image_eq_zero_of_notMem_tsupport hz_off_tsupp
  rw [Filter.EventuallyEq.fderiv_eq hh_zero_eventually]
  simp

omit [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless] in
private lemma eLpNorm_chartSmoothExt_eq_restrict_target
    (α : M) (f : M → ℝ) (q : ℝ≥0∞) :
    eLpNorm (chartSmoothExt (I := I) (M := M) α f) q volume =
      eLpNorm (chartSmoothExt (I := I) (M := M) α f) q
        (volume.restrict (chartTargetEuclid (I := I) (M := M) α)) := by
  classical
  set Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) α with hΩ_def
  set h : EuclN → ℝ := chartSmoothExt (I := I) (M := M) α f with hh_def
  have hΩ_meas : MeasurableSet Ω :=
    chartTargetEuclid_measurableSet (I := I) (M := M) α
  have h_eq : h = Ω.indicator h := by
    funext y
    by_cases hy : y ∈ Ω
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy]
      exact chartSmoothExt_eq_zero_off_target (I := I) (M := M) α f hy
  calc eLpNorm h q volume
      = eLpNorm (Ω.indicator h) q volume := by rw [← h_eq]
    _ = eLpNorm h q (volume.restrict Ω) :=
        eLpNorm_indicator_eq_eLpNorm_restrict hΩ_meas.nullMeasurableSet

omit [I.Boundaryless] in
private lemma eLpNorm_norm_fderiv_chartSmoothExt_pou_mul_eq_restrict_target
    (α : M) (u : M → ℝ) (q : ℝ≥0∞) :
    eLpNorm (fun z => ‖fderiv ℝ (chartSmoothExt (I := I) (M := M) α
        (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) x * u x)) z‖) q volume =
      eLpNorm (fun z => ‖fderiv ℝ (chartSmoothExt (I := I) (M := M) α
          (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
            : C^∞⟮I, M; ℝ⟯) x * u x)) z‖) q
        (volume.restrict (chartTargetEuclid (I := I) (M := M) α)) := by
  classical
  set Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) α with hΩ_def
  set h : EuclN → ℝ := chartSmoothExt (I := I) (M := M) α
    (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
      : C^∞⟮I, M; ℝ⟯) x * u x) with hh_def
  set K : Set EuclN := chartCarrier (I := I) (M := M) α with hK_def
  have hK_closed : IsClosed K := (chartCarrier_isCompact (I := I) (M := M) α).isClosed
  have hK_support : tsupport h ⊆ K :=
    tsupport_chartSmoothExt_pou_mul_subset_chartCarrier (I := I) (M := M) α u
  have hK_subset_Ω : K ⊆ Ω :=
    chartCarrier_subset_chartTargetEuclid (I := I) (M := M) α
  have hΩ_meas : MeasurableSet Ω :=
    chartTargetEuclid_measurableSet (I := I) (M := M) α
  set fnNorm : EuclN → ℝ := fun z => ‖fderiv ℝ h z‖ with hfnNorm_def
  have h_eq : fnNorm = Ω.indicator fnNorm := by
    funext y
    by_cases hy : y ∈ Ω
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy]
      have hyK : y ∉ K := fun h2 => hy (hK_subset_Ω h2)
      have h_fderiv_zero : fderiv ℝ h y = 0 :=
        fderiv_eq_zero_off_tsupport_subset_closed hK_closed hK_support hyK
      change ‖fderiv ℝ h y‖ = 0
      rw [h_fderiv_zero, norm_zero]
  calc eLpNorm fnNorm q volume
      = eLpNorm (Ω.indicator fnNorm) q volume := by rw [← h_eq]
    _ = eLpNorm fnNorm q (volume.restrict Ω) :=
        eLpNorm_indicator_eq_eLpNorm_restrict hΩ_meas.nullMeasurableSet

omit [I.Boundaryless] in
private lemma eLpNorm_chartSmoothExt_pou_mul_restrict_ball_eq_restrict_target
    (α : M) (u : M → ℝ) (q : ℝ≥0∞) :
    eLpNorm (chartSmoothExt (I := I) (M := M) α
        (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) x * u x)) q
      (volume.restrict (Metric.ball (0 : EuclN) (chartRadius (I := I) (M := M) α))) =
      eLpNorm (chartSmoothExt (I := I) (M := M) α
        (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) x * u x)) q
        (volume.restrict (chartTargetEuclid (I := I) (M := M) α)) := by
  classical
  set h : EuclN → ℝ := chartSmoothExt (I := I) (M := M) α
    (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
      : C^∞⟮I, M; ℝ⟯) x * u x) with hh_def
  set K : Set EuclN := chartCarrier (I := I) (M := M) α with hK_def
  set BR : Set EuclN := Metric.ball (0 : EuclN) (chartRadius (I := I) (M := M) α)
    with hBR_def
  set Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) α with hΩ_def
  have hK_closed : IsClosed K := (chartCarrier_isCompact (I := I) (M := M) α).isClosed
  have hK_support : tsupport h ⊆ K :=
    tsupport_chartSmoothExt_pou_mul_subset_chartCarrier (I := I) (M := M) α u
  have hK_BR : K ⊆ BR :=
    chartCarrier_subset_radius_ball (I := I) (M := M) α
  have hK_Ω : K ⊆ Ω :=
    chartCarrier_subset_chartTargetEuclid (I := I) (M := M) α
  have hBR_meas : MeasurableSet BR := measurableSet_ball
  have hΩ_meas : MeasurableSet Ω :=
    chartTargetEuclid_measurableSet (I := I) (M := M) α
  have h_eq_BR : h = BR.indicator h := by
    funext y
    by_cases hy : y ∈ BR
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy]
      have hyK : y ∉ K := fun h2 => hy (hK_BR h2)
      have hy_off_tsupp : y ∉ tsupport h := fun hyt => hyK (hK_support hyt)
      exact image_eq_zero_of_notMem_tsupport hy_off_tsupp
  have h_eq_Ω : h = Ω.indicator h := by
    funext y
    by_cases hy : y ∈ Ω
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy]
      exact chartSmoothExt_eq_zero_off_target (I := I) (M := M) α _ hy
  calc eLpNorm h q (volume.restrict BR)
      = eLpNorm (BR.indicator h) q volume :=
        (eLpNorm_indicator_eq_eLpNorm_restrict hBR_meas.nullMeasurableSet).symm
    _ = eLpNorm h q volume := by rw [← h_eq_BR]
    _ = eLpNorm (Ω.indicator h) q volume := by rw [← h_eq_Ω]
    _ = eLpNorm h q (volume.restrict Ω) :=
        eLpNorm_indicator_eq_eLpNorm_restrict hΩ_meas.nullMeasurableSet

omit [I.Boundaryless] in
private lemma eLpNorm_norm_fderiv_chartSmoothExt_pou_mul_restrict_ball_eq_restrict_target
    (α : M) (u : M → ℝ) (q : ℝ≥0∞) :
    eLpNorm (fun z : EuclN => ‖fderiv ℝ (chartSmoothExt (I := I) (M := M) α
        (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) x * u x)) z‖) q
      (volume.restrict (Metric.ball (0 : EuclN) (chartRadius (I := I) (M := M) α))) =
      eLpNorm (fun z : EuclN => ‖fderiv ℝ (chartSmoothExt (I := I) (M := M) α
        (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) x * u x)) z‖) q
        (volume.restrict (chartTargetEuclid (I := I) (M := M) α)) := by
  classical
  set h : EuclN → ℝ := chartSmoothExt (I := I) (M := M) α
    (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
      : C^∞⟮I, M; ℝ⟯) x * u x) with hh_def
  set K : Set EuclN := chartCarrier (I := I) (M := M) α with hK_def
  set BR : Set EuclN := Metric.ball (0 : EuclN) (chartRadius (I := I) (M := M) α)
    with hBR_def
  set Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) α with hΩ_def
  have hK_closed : IsClosed K := (chartCarrier_isCompact (I := I) (M := M) α).isClosed
  have hK_support : tsupport h ⊆ K :=
    tsupport_chartSmoothExt_pou_mul_subset_chartCarrier (I := I) (M := M) α u
  have hK_BR : K ⊆ BR :=
    chartCarrier_subset_radius_ball (I := I) (M := M) α
  have hK_Ω : K ⊆ Ω :=
    chartCarrier_subset_chartTargetEuclid (I := I) (M := M) α
  have hBR_meas : MeasurableSet BR := measurableSet_ball
  have hΩ_meas : MeasurableSet Ω :=
    chartTargetEuclid_measurableSet (I := I) (M := M) α
  set fnNorm : EuclN → ℝ := fun z => ‖fderiv ℝ h z‖ with hfnNorm_def
  have h_eq_BR : fnNorm = BR.indicator fnNorm := by
    funext y
    by_cases hy : y ∈ BR
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy]
      have hyK : y ∉ K := fun h2 => hy (hK_BR h2)
      have h_fderiv_zero : fderiv ℝ h y = 0 :=
        fderiv_eq_zero_off_tsupport_subset_closed hK_closed hK_support hyK
      change ‖fderiv ℝ h y‖ = 0
      rw [h_fderiv_zero, norm_zero]
  have h_eq_Ω : fnNorm = Ω.indicator fnNorm := by
    funext y
    by_cases hy : y ∈ Ω
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy]
      have hyK : y ∉ K := fun h2 => hy (hK_Ω h2)
      have h_fderiv_zero : fderiv ℝ h y = 0 :=
        fderiv_eq_zero_off_tsupport_subset_closed hK_closed hK_support hyK
      change ‖fderiv ℝ h y‖ = 0
      rw [h_fderiv_zero, norm_zero]
  calc eLpNorm fnNorm q (volume.restrict BR)
      = eLpNorm (BR.indicator fnNorm) q volume :=
        (eLpNorm_indicator_eq_eLpNorm_restrict hBR_meas.nullMeasurableSet).symm
    _ = eLpNorm fnNorm q volume := by rw [← h_eq_BR]
    _ = eLpNorm (Ω.indicator fnNorm) q volume := by rw [← h_eq_Ω]
    _ = eLpNorm fnNorm q (volume.restrict Ω) :=
        eLpNorm_indicator_eq_eLpNorm_restrict hΩ_meas.nullMeasurableSet

omit [I.Boundaryless] in
lemma chartSmoothExt_ae_eq_chartPushed
    (α : M) (u : M → ℝ) :
    chartSmoothExt (I := I) (M := M) α
        (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) x * u x) =ᵐ[volume.restrict
        (chartTargetEuclid (I := I) (M := M) α)]
      chartPushed (I := I) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α u := by
  refine (MeasureTheory.ae_restrict_iff' (chartTargetEuclid_measurableSet
    (I := I) (M := M) α)).mpr ?_
  refine Filter.Eventually.of_forall ?_
  intro y hy
  exact chartSmoothExt_eq_chartPushed_on_target
    (I := I) (M := M) (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α u hy

omit [I.Boundaryless] in
private lemma eLpNorm_chartSmoothExt_target_eq_eLpNorm_chartPushed_target
    (α : M) (u : M → ℝ) (q : ℝ≥0∞) :
    eLpNorm (chartSmoothExt (I := I) (M := M) α
        (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) x * u x)) q
      (volume.restrict (chartTargetEuclid (I := I) (M := M) α)) =
      eLpNorm (chartPushed (I := I) (M := M)
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α u) q
        (volume.restrict (chartTargetEuclid (I := I) (M := M) α)) :=
  eLpNorm_congr_ae (chartSmoothExt_ae_eq_chartPushed (I := I) (M := M) α u)

omit [I.Boundaryless] in
private lemma eLpNorm_chartSmoothExt_ball_le_wkpNormChart
    (α : M) (u : M → ℝ) (q : ℝ≥0∞) :
    eLpNorm (chartSmoothExt (I := I) (M := M) α
        (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) x * u x)) q
      (volume.restrict (Metric.ball (0 : EuclN) (chartRadius (I := I) (M := M) α))) ≤
      wkpNormChart (I := I) (M := M) 1 q u := by
  classical
  rw [eLpNorm_chartSmoothExt_pou_mul_restrict_ball_eq_restrict_target
    (I := I) (M := M) α u q]
  rw [eLpNorm_chartSmoothExt_target_eq_eLpNorm_chartPushed_target
    (I := I) (M := M) α u q]
  exact eLpNorm_chartPushed_p_le_wkpNorm_one (I := I) (M := M) (p := q) u α

omit [FiniteDimensional ℝ E] in
private lemma euclN_norm_le_sum_components_norms (w : EuclN) :
    ‖w‖ ≤ ∑ i : Fin (Module.finrank ℝ E), ‖w i‖ := by
  classical
  have h_w_sum :
      w = ∑ i : Fin (Module.finrank ℝ E), EuclideanSpace.single i (w i) := by
    ext j
    simp [Finset.sum_apply]
  conv_lhs => rw [h_w_sum]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  simp

omit [FiniteDimensional ℝ E] in
private lemma norm_fderiv_eq_norm_partials_local
    {ψ : EuclN → ℝ} (y : EuclN) :
    ‖fderiv ℝ ψ y‖ =
      ‖(WithLp.toLp 2
        (fun i : Fin (Module.finrank ℝ E) =>
          (fderiv ℝ ψ y) (EuclideanSpace.single i 1)) : EuclN)‖ := by
  classical
  set v : EuclN :=
    (InnerProductSpace.toDual ℝ EuclN).symm (fderiv ℝ ψ y) with hv_def
  have hv_map : (InnerProductSpace.toDual ℝ EuclN) v = fderiv ℝ ψ y := by simp [v]
  have h_fderiv_norm_eq_v : ‖fderiv ℝ ψ y‖ = ‖v‖ := by simp [v]
  have h_v_eq_components : v =
      WithLp.toLp 2
        (fun i : Fin (Module.finrank ℝ E) =>
          (fderiv ℝ ψ y) (EuclideanSpace.single i 1)) := by
    ext i
    calc
      v i = inner ℝ v (EuclideanSpace.single i (1 : ℝ)) := by
        simpa using
          (EuclideanSpace.inner_single_right (i := i) (a := (1 : ℝ)) v).symm
      _ = ((InnerProductSpace.toDual ℝ EuclN) v) (EuclideanSpace.single i (1 : ℝ)) := by
        rw [InnerProductSpace.toDual_apply_apply]
      _ = (fderiv ℝ ψ y) (EuclideanSpace.single i (1 : ℝ)) := by rw [hv_map]
      _ = (WithLp.toLp 2
            (fun j : Fin (Module.finrank ℝ E) =>
              (fderiv ℝ ψ y) (EuclideanSpace.single j 1))) i := by simp
  rw [h_fderiv_norm_eq_v, h_v_eq_components]

omit [FiniteDimensional ℝ E] in
private lemma norm_fderiv_le_sum_partials_local
    (ψ : EuclN → ℝ) (y : EuclN) :
    ‖fderiv ℝ ψ y‖ ≤
      ∑ i : Fin (Module.finrank ℝ E), ‖(fderiv ℝ ψ y) (EuclideanSpace.single i 1)‖ := by
  rw [norm_fderiv_eq_norm_partials_local (ψ := ψ) y]
  refine (euclN_norm_le_sum_components_norms _).trans ?_
  apply le_of_eq
  refine Finset.sum_congr rfl ?_
  intro i _
  simp

omit [FiniteDimensional ℝ E] in
private lemma eLpNorm_norm_fderiv_le_sum_eLpNorm_partials
    {q : ℝ≥0∞} (hq_one : 1 ≤ q) {μ : Measure EuclN}
    {f : EuclN → ℝ} (hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f) :
    eLpNorm (fun z : EuclN => ‖fderiv ℝ f z‖) q μ ≤
      ∑ i : Fin (Module.finrank ℝ E),
        eLpNorm (fun z : EuclN => (fderiv ℝ f z) (EuclideanSpace.single i 1)) q μ := by
  classical
  have h_aesm_comp : ∀ i : Fin (Module.finrank ℝ E),
      AEStronglyMeasurable
        (fun z : EuclN => (fderiv ℝ f z) (EuclideanSpace.single i 1)) μ := by
    intro i
    have h_cont : Continuous
        (fun z : EuclN => (fderiv ℝ f z) (EuclideanSpace.single i 1)) :=
      ((hf_smooth.continuous_fderiv (by simp)).clm_apply continuous_const)
    exact h_cont.aestronglyMeasurable
  have h_pt : ∀ z : EuclN,
      ‖fderiv ℝ f z‖ ≤ ∑ i : Fin (Module.finrank ℝ E),
        ‖(fderiv ℝ f z) (EuclideanSpace.single i 1)‖ :=
    fun z => norm_fderiv_le_sum_partials_local f z
  have h_aesm_fderiv :
      AEStronglyMeasurable (fun z : EuclN => ‖fderiv ℝ f z‖) μ :=
    ((hf_smooth.continuous_fderiv (by simp)).norm).aestronglyMeasurable
  have h_step1 : eLpNorm (fun z : EuclN => ‖fderiv ℝ f z‖) q μ ≤
      eLpNorm (fun z : EuclN =>
        ∑ i : Fin (Module.finrank ℝ E),
          ‖(fderiv ℝ f z) (EuclideanSpace.single i 1)‖) q μ := by
    apply eLpNorm_mono_real h_aesm_fderiv
    intro z
    have hh := h_pt z
    have h_norm : ‖‖fderiv ℝ f z‖‖ = ‖fderiv ℝ f z‖ :=
      Real.norm_of_nonneg (norm_nonneg _)
    rw [h_norm]
    exact hh
  refine h_step1.trans ?_
  have h_sum_le := eLpNorm_sum_le (μ := μ) (p := q)
    (s := (Finset.univ : Finset (Fin (Module.finrank ℝ E))))
    (f := fun i => fun z : EuclN => ‖(fderiv ℝ f z) (EuclideanSpace.single i 1)‖)
    hq_one
  have h_lhs_eq :
      (fun z : EuclN =>
        ∑ i : Fin (Module.finrank ℝ E),
          ‖(fderiv ℝ f z) (EuclideanSpace.single i 1)‖) =
        ∑ i : Fin (Module.finrank ℝ E),
          fun z : EuclN => ‖(fderiv ℝ f z) (EuclideanSpace.single i 1)‖ := by
    funext z
    simp [Finset.sum_apply]
  rw [h_lhs_eq]
  refine h_sum_le.trans ?_
  apply Finset.sum_le_sum
  intro i _
  rw [eLpNorm_norm _ (h_aesm_comp i)]

omit [FiniteDimensional ℝ E] in
private lemma classical_partial_ae_eq_chosenWeakPartial_local
    {q : ℝ≥0∞} (hq_one : 1 ≤ q) {Ω : Set EuclN} (hΩ_open : IsOpen Ω)
    {f : EuclN → ℝ} (hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f)
    (hf_compact : HasCompactSupport f) (hf_support : tsupport f ⊆ Ω)
    (i : Fin (Module.finrank ℝ E)) :
    (fun z : EuclN => (fderiv ℝ f z) (EuclideanSpace.single i 1))
      =ᵐ[volume.restrict Ω]
      DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero q i f Ω := by
  classical
  have hf_mem : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) 1 q f Ω :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp_of_smooth_compactSupport
      (d := Module.finrank ℝ E) hΩ_open hf_smooth hf_compact hf_support hq_one 1
  have hf_W1p : DeGiorgi.MemW1p (d := Module.finrank ℝ E) q f Ω :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.one_iff_memW1p.mp hf_mem
  have h_classical_isWeak :
      DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) i
        (fun z : EuclN => (fderiv ℝ f z) (EuclideanSpace.single i 1)) f Ω :=
    DeGiorgi.HasWeakPartialDeriv.of_contDiff (Ω := Ω) (i := i) (f := f)
      hΩ_open (hf_smooth.of_le (by norm_cast))
  have h_chosen_isWeak :
      DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) i
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero q i f Ω) f Ω :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero_isWeakPartial_of_mem
      hf_W1p i
  have h_classical_local : LocallyIntegrable
      (fun z : EuclN => (fderiv ℝ f z) (EuclideanSpace.single i 1))
      (volume.restrict Ω) := by
    have h_cont : Continuous
        (fun z : EuclN => (fderiv ℝ f z) (EuclideanSpace.single i 1)) :=
      ((hf_smooth.continuous_fderiv (by simp)).clm_apply continuous_const)
    exact h_cont.locallyIntegrable.mono_measure Measure.restrict_le_self
  have h_chosen_local : LocallyIntegrable
      (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero q i f Ω)
      (volume.restrict Ω) :=
    (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero_memLp_of_mem
      hf_W1p i).locallyIntegrable hq_one
  exact DeGiorgi.HasWeakPartialDeriv.ae_eq (Ω := Ω) hΩ_open
    h_classical_isWeak h_chosen_isWeak h_classical_local h_chosen_local

omit [FiniteDimensional ℝ E] in
private lemma eLpNorm_norm_fderiv_le_d_mul_wkpNorm
    [NeZero (Module.finrank ℝ E)]
    {q : ℝ≥0∞} (hq_one : 1 ≤ q) {Ω : Set EuclN} (hΩ_open : IsOpen Ω)
    {f : EuclN → ℝ} (hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f)
    (hf_compact : HasCompactSupport f) (hf_support : tsupport f ⊆ Ω) :
    eLpNorm (fun z : EuclN => ‖fderiv ℝ f z‖) q (volume.restrict Ω) ≤
      ((Module.finrank ℝ E : ℕ) : ℝ≥0∞) *
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) 1 q f Ω := by
  classical
  have h_grad_le := eLpNorm_norm_fderiv_le_sum_eLpNorm_partials
    (q := q) hq_one (μ := volume.restrict Ω) hf_smooth
  refine h_grad_le.trans ?_
  have h_each_eq : ∀ i : Fin (Module.finrank ℝ E),
      eLpNorm (fun z : EuclN => (fderiv ℝ f z) (EuclideanSpace.single i 1)) q
        (volume.restrict Ω) =
      eLpNorm
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero q i f Ω)
        q (volume.restrict Ω) := fun i =>
    eLpNorm_congr_ae (classical_partial_ae_eq_chosenWeakPartial_local
      hq_one hΩ_open hf_smooth hf_compact hf_support i)
  have h_step1 :
      ∑ i : Fin (Module.finrank ℝ E),
        eLpNorm (fun z : EuclN => (fderiv ℝ f z) (EuclideanSpace.single i 1)) q
          (volume.restrict Ω)
        = ∑ i : Fin (Module.finrank ℝ E),
          eLpNorm
            (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero q i f Ω)
            q (volume.restrict Ω) :=
    Finset.sum_congr rfl (fun i _ => h_each_eq i)
  rw [h_step1]
  have hWkpEq :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) 1 q f Ω =
        ∑ j ∈ Finset.range 2,
          ∑ β : Fin j → Fin (Module.finrank ℝ E),
            eLpNorm
              (DifferentialGeometry.Analysis.Sobolev.Euclidean.iterWeakPartial
                (d := Module.finrank ℝ E) q j β f Ω)
              q (volume.restrict Ω) :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_eq_sum 1 q f Ω
  have h_j1_term :
      (∑ β : Fin 1 → Fin (Module.finrank ℝ E),
          eLpNorm
            (DifferentialGeometry.Analysis.Sobolev.Euclidean.iterWeakPartial
              (d := Module.finrank ℝ E) q 1 β f Ω) q (volume.restrict Ω)) =
        ∑ i : Fin (Module.finrank ℝ E),
          eLpNorm
            (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero q i f Ω)
            q (volume.restrict Ω) := by
    have h_unfold : ∀ β : Fin 1 → Fin (Module.finrank ℝ E),
        eLpNorm
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.iterWeakPartial
            (d := Module.finrank ℝ E) q 1 β f Ω) q (volume.restrict Ω) =
          eLpNorm
            (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero q (β 0) f Ω)
            q (volume.restrict Ω) := by
      intro β
      have hit :
          DifferentialGeometry.Analysis.Sobolev.Euclidean.iterWeakPartial
              (d := Module.finrank ℝ E) q 1 β f Ω =
            DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero q (β 0) f Ω := by
        rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.iterWeakPartial_succ]
        simp [DifferentialGeometry.Analysis.Sobolev.Euclidean.iterWeakPartial_zero]
      rw [hit]
    rw [Finset.sum_congr rfl (fun β _ => h_unfold β)]
    let e : (Fin 1 → Fin (Module.finrank ℝ E)) ≃ Fin (Module.finrank ℝ E) :=
      { toFun := fun β => β 0
        invFun := fun i _ => i
        left_inv := fun β => by
          funext j
          have hj : j = 0 := Subsingleton.elim _ _
          rw [hj]
        right_inv := fun _ => rfl }
    exact Fintype.sum_equiv e
      (fun β =>
        eLpNorm
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero q (β 0) f Ω)
          q (volume.restrict Ω))
      (fun i =>
        eLpNorm
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero q i f Ω)
          q (volume.restrict Ω))
      (fun _ => rfl)
  have h_le_wkp :
      (∑ i : Fin (Module.finrank ℝ E),
          eLpNorm
            (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero q i f Ω)
            q (volume.restrict Ω)) ≤
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) 1 q f Ω := by
    rw [hWkpEq, Finset.sum_range_succ, Finset.sum_range_one, ← h_j1_term]
    refine le_add_of_nonneg_left ?_
    exact zero_le
  refine h_le_wkp.trans ?_
  have hd_pos : 0 < Module.finrank ℝ E := NeZero.pos _
  have hd_one_le : (1 : ℝ≥0∞) ≤ ((Module.finrank ℝ E : ℕ) : ℝ≥0∞) := by
    exact_mod_cast hd_pos
  conv_lhs => rw [show DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
    (d := Module.finrank ℝ E) 1 q f Ω = 1 *
    DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
      (d := Module.finrank ℝ E) 1 q f Ω from
    (one_mul _).symm]
  gcongr

private lemma eLpNorm_norm_fderiv_chartSmoothExt_target_le_wkpNormChart
    [NeZero (Module.finrank ℝ E)]
    (α : M) {q : ℝ≥0∞} (hq_one : 1 ≤ q) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) :
    eLpNorm (fun z : EuclN => ‖fderiv ℝ (chartSmoothExt (I := I) (M := M) α
        (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) x * u x)) z‖) q
      (volume.restrict (chartTargetEuclid (I := I) (M := M) α)) ≤
      ((Module.finrank ℝ E : ℕ) : ℝ≥0∞) *
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) 1 q
          (chartSmoothExt (I := I) (M := M) α
            (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
              : C^∞⟮I, M; ℝ⟯) x * u x))
          (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  set f : EuclN → ℝ := chartSmoothExt (I := I) (M := M) α
    (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
      : C^∞⟮I, M; ℝ⟯) x * u x) with hf_def
  set Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) α with hΩ_def
  have hΩ_open : IsOpen Ω := chartTargetEuclid_isOpen (I := I) (M := M) α
  have hf_smooth : ContDiff ℝ ∞ f := by
    rw [hf_def]
    exact contDiff_chartSmoothExt_pou_mul (I := I) (M := M) α
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M)
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I M) hu
  have hf_smooth_top : ContDiff ℝ (⊤ : ℕ∞) f := hf_smooth
  have hf_compact : HasCompactSupport f := by
    rw [hf_def]
    exact hasCompactSupport_chartSmoothExt_pou_mul (I := I) (M := M) α
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M)
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I M) u
  have hf_support : tsupport f ⊆ Ω := by
    rw [hf_def, hΩ_def]
    have h1 : tsupport (chartSmoothExt (I := I) (M := M) α
        (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) x * u x)) ⊆ chartCarrier (I := I) (M := M) α :=
      tsupport_chartSmoothExt_pou_mul_subset_chartCarrier (I := I) (M := M) α u
    exact h1.trans (chartCarrier_subset_chartTargetEuclid (I := I) (M := M) α)
  exact eLpNorm_norm_fderiv_le_d_mul_wkpNorm hq_one hΩ_open hf_smooth_top hf_compact hf_support

private lemma wkpNorm_chartSmoothExt_target_eq_wkpNorm_chartPushed_target
    {q : ℝ≥0∞} (hq_one : 1 ≤ q) (α : M) (u : M → ℝ) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) 1 q
        (chartSmoothExt (I := I) (M := M) α
          (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
            : C^∞⟮I, M; ℝ⟯) x * u x))
        (chartTargetEuclid (I := I) (M := M) α) =
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) 1 q
        (chartPushed (I := I) (M := M)
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α u)
        (chartTargetEuclid (I := I) (M := M) α) :=
  DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_congr_ae
    (d := Module.finrank ℝ E) hq_one
    (chartTargetEuclid_isOpen (I := I) (M := M) α)
    (chartSmoothExt_ae_eq_chartPushed (I := I) (M := M) α u)

omit [I.Boundaryless] in
private lemma wkpNorm_chartPushed_target_le_wkpNormChart
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    {q : ℝ≥0∞} (α : M) (u : M → ℝ) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) 1 q
        (chartPushed (I := I) (M := M)
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α u)
        (chartTargetEuclid (I := I) (M := M) α) ≤
      wkpNormChart (I := I) (M := M) 1 q u := by
  classical
  let _ := g
  unfold wkpNormChart
  exact ENNReal.le_tsum (f := fun β : M =>
    DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
      (d := Module.finrank ℝ E) 1 q
      (chartPushed (I := I) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) β u)
      (chartTargetEuclid (I := I) (M := M) β)) α

private lemma eLpNorm_norm_fderiv_chartSmoothExt_ball_le_wkpNormChart
    [NeZero (Module.finrank ℝ E)]
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (α : M) {q : ℝ≥0∞} (hq_one : 1 ≤ q) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) :
    eLpNorm (fun z : EuclN => ‖fderiv ℝ (chartSmoothExt (I := I) (M := M) α
        (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) x * u x)) z‖) q
      (volume.restrict (Metric.ball (0 : EuclN) (chartRadius (I := I) (M := M) α))) ≤
      ((Module.finrank ℝ E : ℕ) : ℝ≥0∞) *
        wkpNormChart (I := I) (M := M) 1 q u := by
  classical
  rw [eLpNorm_norm_fderiv_chartSmoothExt_pou_mul_restrict_ball_eq_restrict_target
    (I := I) (M := M) α u q]
  refine (eLpNorm_norm_fderiv_chartSmoothExt_target_le_wkpNormChart
    (I := I) (M := M) α hq_one hu).trans ?_
  rw [wkpNorm_chartSmoothExt_target_eq_wkpNorm_chartPushed_target
    (I := I) (M := M) hq_one α u]
  gcongr
  exact wkpNorm_chartPushed_target_le_wkpNormChart (I := I) (M := M) g α u

private lemma per_chart_smooth_sup_bound
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    {p : ℝ} (hp : (Module.finrank ℝ E : ℝ) < p)
    [NeZero (Module.finrank ℝ E)] (α : M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {u : M → ℝ}, ContMDiff I 𝓘(ℝ, ℝ) ∞ u →
        ∀ y : EuclN, ‖chartSmoothExt (I := I) (M := M) α
          (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
            : C^∞⟮I, M; ℝ⟯) x * u x) y‖ ≤ C *
          (wkpNormChart (I := I) (M := M) 1 (ENNReal.ofReal p) u).toReal := by
  classical
  have hp_pos : 0 < p := lt_of_le_of_lt (Nat.cast_nonneg _) hp
  have hp_one : 1 ≤ p := by
    have hd_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := by
      exact_mod_cast NeZero.pos (Module.finrank ℝ E)
    have hd_one_le : (1 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by
      have : 1 ≤ Module.finrank ℝ E := NeZero.one_le
      exact_mod_cast this
    linarith
  have hp_enn_one : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 from by simp]
    exact ENNReal.ofReal_le_ofReal hp_one
  obtain ⟨Cmorrey, hCmorrey_nn, hbound⟩ :=
    chartSmoothExt_morrey_sup_uniform (I := I) (M := M) α hp
  set d : ℕ := Module.finrank ℝ E
  refine ⟨Cmorrey * (1 + (d : ℝ)), ?_, ?_⟩
  · have hd_nn : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
    positivity
  · intro u hu y
    have hbound_y := hbound hu y
    set f : EuclN → ℝ := chartSmoothExt (I := I) (M := M) α
      (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
        : C^∞⟮I, M; ℝ⟯) x * u x) with hf_def
    have hLp_bd := eLpNorm_chartSmoothExt_ball_le_wkpNormChart
      (I := I) (M := M) α u (ENNReal.ofReal p)
    have hgrad_bd := eLpNorm_norm_fderiv_chartSmoothExt_ball_le_wkpNormChart
      (I := I) (M := M) g α hp_enn_one hu
    have hwkp_lt_top : wkpNormChart (I := I) (M := M) 1 (ENNReal.ofReal p) u < ⊤ :=
      wkpNormChart_lt_top_of_memWkpChart (I := I) (M := M) hp_enn_one
        (DifferentialGeometry.Analysis.Sobolev.Equivalence.MemWkpChart_of_contMDiff
          (I := I) (M := M) hp_enn_one hu)
    have hwkp_ne_top : wkpNormChart (I := I) (M := M) 1 (ENNReal.ofReal p) u ≠ ⊤ :=
      hwkp_lt_top.ne
    set N : ℝ := (wkpNormChart (I := I) (M := M) 1 (ENNReal.ofReal p) u).toReal with hN_def
    have hN_nn : 0 ≤ N := ENNReal.toReal_nonneg
    have hLp_real : (eLpNorm f (ENNReal.ofReal p)
        (volume.restrict (Metric.ball (0 : EuclN) (chartRadius (I := I) (M := M) α)))).toReal
        ≤ N := by
      apply ENNReal.toReal_mono hwkp_ne_top
      exact hLp_bd
    have hgrad_real : (eLpNorm (fun z : EuclN => ‖fderiv ℝ f z‖) (ENNReal.ofReal p)
        (volume.restrict (Metric.ball (0 : EuclN) (chartRadius (I := I) (M := M) α)))).toReal
        ≤ (d : ℝ) * N := by
      have h_ne_top : ((d : ℕ) : ℝ≥0∞) *
          wkpNormChart (I := I) (M := M) 1 (ENNReal.ofReal p) u ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hwkp_ne_top
      have h_le := ENNReal.toReal_mono h_ne_top hgrad_bd
      rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h_le
    have h_combined : (eLpNorm f (ENNReal.ofReal p)
        (volume.restrict (Metric.ball (0 : EuclN) (chartRadius (I := I) (M := M) α)))).toReal +
      (eLpNorm (fun z : EuclN => ‖fderiv ℝ f z‖) (ENNReal.ofReal p)
        (volume.restrict (Metric.ball (0 : EuclN) (chartRadius (I := I) (M := M) α)))).toReal ≤
      N + (d : ℝ) * N := by
      linarith
    have h_final : Cmorrey * ((eLpNorm f (ENNReal.ofReal p)
        (volume.restrict (Metric.ball (0 : EuclN) (chartRadius (I := I) (M := M) α)))).toReal +
      (eLpNorm (fun z : EuclN => ‖fderiv ℝ f z‖) (ENNReal.ofReal p)
        (volume.restrict (Metric.ball (0 : EuclN) (chartRadius (I := I) (M := M) α)))).toReal) ≤
      Cmorrey * (1 + (d : ℝ)) * N := by
      have h1 : Cmorrey * (N + (d : ℝ) * N) = Cmorrey * (1 + (d : ℝ)) * N := by ring
      calc Cmorrey * ((eLpNorm f (ENNReal.ofReal p)
          (volume.restrict (Metric.ball (0 : EuclN) (chartRadius (I := I) (M := M) α)))).toReal +
        (eLpNorm (fun z : EuclN => ‖fderiv ℝ f z‖) (ENNReal.ofReal p)
          (volume.restrict (Metric.ball (0 : EuclN) (chartRadius (I := I) (M := M) α)))).toReal)
          ≤ Cmorrey * (N + (d : ℝ) * N) :=
            mul_le_mul_of_nonneg_left h_combined hCmorrey_nn
        _ = Cmorrey * (1 + (d : ℝ)) * N := h1
    rw [hf_def] at h_final
    exact le_trans hbound_y h_final

omit [I.Boundaryless] in
private lemma chartSmoothExt_pou_mul_apply_at_chart_image
    (α : M) (u : M → ℝ) {x : M} (hx : x ∈ (chartAt H α).source) :
    chartSmoothExt (I := I) (M := M) α
        (fun y : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) y * u y)
        ((toEuclidean : E ≃L[ℝ] EuclN) (extChartAt I α x)) =
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
        : C^∞⟮I, M; ℝ⟯) x * u x := by
  classical
  have hx_target : extChartAt I α x ∈ (extChartAt I α).target :=
    (extChartAt I α).map_source (by
      rw [DifferentialGeometry.Integral.Measure.extChartAt_source_eq_chartAt_source
        (I := I) (M := M)]
      exact hx)
  have h_symm_eq : (toEuclidean (E := E)).symm
      ((toEuclidean : E ≃L[ℝ] EuclN) (extChartAt I α x)) = extChartAt I α x :=
    (toEuclidean (E := E)).symm_apply_apply _
  have hsub : (toEuclidean (E := E)).symm
      ((toEuclidean : E ≃L[ℝ] EuclN) (extChartAt I α x)) ∈ (extChartAt I α).target := by
    rw [h_symm_eq]; exact hx_target
  rw [chartSmoothExt_apply_of_mem_target (I := I) (M := M) α _ hsub]
  rw [h_symm_eq]
  rw [(extChartAt I α).left_inv (by
    rw [DifferentialGeometry.Integral.Measure.extChartAt_source_eq_chartAt_source
      (I := I) (M := M)]
    exact hx)]

omit [I.Boundaryless] in
private lemma norm_pou_mul_le_norm_chartSmoothExt_at_some_point
    (α : M) (u : M → ℝ) (x : M) {Cmod : ℝ}
    (hbound : ∀ y : EuclN, ‖chartSmoothExt (I := I) (M := M) α
      (fun z : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
        : C^∞⟮I, M; ℝ⟯) z * u z) y‖ ≤ Cmod) (hCmod : 0 ≤ Cmod) :
    ‖(DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
      : C^∞⟮I, M; ℝ⟯) x * u x‖ ≤ Cmod := by
  classical
  by_cases hx : x ∈ (chartAt H α).source
  · have h_eq := chartSmoothExt_pou_mul_apply_at_chart_image (I := I) (M := M) α u hx
    rw [← h_eq]
    exact hbound _
  · have hρ_zero : (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
        : C^∞⟮I, M; ℝ⟯) x = 0 := by
      have hsubord :
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M).IsSubordinate
            (fun α : M => (chartAt H α).source) :=
        DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I M
      have h_support := hsubord α
      by_contra hne
      apply hx
      apply h_support
      apply subset_tsupport
      exact Function.mem_support.mpr hne
    rw [hρ_zero, zero_mul, norm_zero]
    exact hCmod

private noncomputable def perChartMorreyConst
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    {p : ℝ} (hp : (Module.finrank ℝ E : ℝ) < p)
    [NeZero (Module.finrank ℝ E)] (α : M) : ℝ :=
  Classical.choose (per_chart_smooth_sup_bound (I := I) (M := M) g hp α)

private lemma perChartMorreyConst_nn
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    {p : ℝ} (hp : (Module.finrank ℝ E : ℝ) < p)
    [NeZero (Module.finrank ℝ E)] (α : M) :
    0 ≤ perChartMorreyConst (I := I) (M := M) g hp α :=
  (Classical.choose_spec
    (per_chart_smooth_sup_bound (I := I) (M := M) g hp α)).1

private lemma perChartMorreyConst_bound
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    {p : ℝ} (hp : (Module.finrank ℝ E : ℝ) < p)
    [NeZero (Module.finrank ℝ E)] (α : M)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (y : EuclN) :
    ‖chartSmoothExt (I := I) (M := M) α
        (fun z : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) z * u z) y‖ ≤
      perChartMorreyConst (I := I) (M := M) g hp α *
        (wkpNormChart (I := I) (M := M) 1 (ENNReal.ofReal p) u).toReal :=
  (Classical.choose_spec
    (per_chart_smooth_sup_bound (I := I) (M := M) g hp α)).2 hu y

theorem smooth_manifold_morrey_sup_bound_uniform
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] [I.Boundaryless]
    [NeZero (Module.finrank ℝ E)]
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    {p : ℝ} (hp : (Module.finrank ℝ E : ℝ) < p) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {u : M → ℝ}, ContMDiff I 𝓘(ℝ, ℝ) ∞ u →
        ∀ x : M, ‖u x‖ ≤ C *
          (wkpNormChart (I := I) (M := M) 1 (ENNReal.ofReal p) u).toReal := by
  classical
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  set S : Finset M :=
    DifferentialGeometry.Integral.Measure.chartAtlasPOUFinset (I := I) (M := M)
    with hS_def
  refine ⟨∑ α ∈ S, perChartMorreyConst (I := I) (M := M) g hp α, ?_, ?_⟩
  · exact Finset.sum_nonneg (fun α _ =>
      perChartMorreyConst_nn (I := I) (M := M) g hp α)
  intro u hu x
  have h_decomp : u x = ∑ α ∈ S,
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α : M → ℝ) x * u x := by
    have hsum : ∑ α ∈ S,
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α : M → ℝ) x = 1 :=
      DifferentialGeometry.Analysis.Sobolev.Chart.chartAtlasPOU_finset_sum_eq_one
        (I := I) (M := M) x
    rw [← Finset.sum_mul, hsum, one_mul]
  rw [h_decomp]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro α _
  have hC_α_nn : 0 ≤ perChartMorreyConst (I := I) (M := M) g hp α :=
    perChartMorreyConst_nn (I := I) (M := M) g hp α
  have hCN_nn : 0 ≤ perChartMorreyConst (I := I) (M := M) g hp α *
      (wkpNormChart (I := I) (M := M) 1 (ENNReal.ofReal p) u).toReal :=
    mul_nonneg hC_α_nn ENNReal.toReal_nonneg
  refine norm_pou_mul_le_norm_chartSmoothExt_at_some_point
    (I := I) (M := M) α u x ?_ hCN_nn
  intro y
  exact perChartMorreyConst_bound (I := I) (M := M) g hp α hu y

omit [I.Boundaryless] in
private lemma eLpNorm_riemannianMeasure_le_const_mul_wkpNormChart
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ (⊤ : ℝ≥0∞)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {u : M → ℝ}, Measurable u →
        eLpNorm u p
            (DifferentialGeometry.Integral.Measure.riemannianMeasure (I := I) g
              (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M)) ≤
          ENNReal.ofReal C * wkpNormChart (I := I) (M := M) 1 p u := by
  classical
  set S : Finset M :=
    DifferentialGeometry.Integral.Measure.chartAtlasPOUFinset (I := I) (M := M)
    with hS_def
  set ρ := DifferentialGeometry.Integral.Measure.chartAtlasPOU I M with hρ_def
  have h_bridge_α : ∀ α : M, ∃ C_α : ℝ, 0 < C_α ∧
      ∀ {u : M → ℝ}, Measurable u → tsupport u ⊆ tsupport (ρ α : M → ℝ) →
        eLpNorm u p
            (DifferentialGeometry.Integral.Measure.riemannianMeasure (I := I) g ρ)
          ≤ ENNReal.ofReal C_α *
              eLpNorm (chartPushedRaw I α u) p
                ((volume : Measure EuclN).restrict
                  (chartTargetEuclid (I := I) (M := M) α)) := by
    intro α
    set Kα : Set M := tsupport (ρ α : M → ℝ) with hKα_def
    have hKα_compact : IsCompact Kα := (isClosed_tsupport _).isCompact
    have hKα_sub : Kα ⊆ (chartAt H α).source :=
      DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I M α
    obtain ⟨C_α, hC_α_pos, hbound⟩ :=
      eLpNorm_riemannianMeasure_le_const_mul_eLpNorm_chartPushedRaw_uniform_of_subset
        (I := I) (M := M) g α hKα_compact hKα_sub hp_one hp_top
    exact ⟨C_α, hC_α_pos, hbound⟩
  set Cα : M → ℝ := fun α => Classical.choose (h_bridge_α α) with hCα_def
  have hCα_pos : ∀ α : M, 0 < Cα α := fun α => (Classical.choose_spec (h_bridge_α α)).1
  have hCα_bound : ∀ α : M, ∀ {u : M → ℝ}, Measurable u →
      tsupport u ⊆ tsupport (ρ α : M → ℝ) →
      eLpNorm u p
          (DifferentialGeometry.Integral.Measure.riemannianMeasure (I := I) g ρ)
        ≤ ENNReal.ofReal (Cα α) *
            eLpNorm (chartPushedRaw I α u) p
              ((volume : Measure EuclN).restrict
                (chartTargetEuclid (I := I) (M := M) α)) := fun α =>
    (Classical.choose_spec (h_bridge_α α)).2
  refine ⟨∑ α ∈ S, Cα α, Finset.sum_nonneg (fun α _ => (hCα_pos α).le), ?_⟩
  intro u hu_meas
  have h_eLpNorm_eq :
      eLpNorm u p (DifferentialGeometry.Integral.Measure.riemannianMeasure
          (I := I) g ρ) =
        eLpNorm (∑ α ∈ S, fun x : M => (ρ α : C^∞⟮I, M; ℝ⟯) x * u x) p
          (DifferentialGeometry.Integral.Measure.riemannianMeasure (I := I) g ρ) := by
    refine eLpNorm_congr_ae ?_
    refine Filter.Eventually.of_forall (fun x => ?_)
    rw [Finset.sum_apply]
    change u x = ∑ α ∈ S, (ρ α : M → ℝ) x * u x
    have hsum : ∑ α ∈ S, (ρ α : M → ℝ) x = 1 :=
      DifferentialGeometry.Analysis.Sobolev.Chart.chartAtlasPOU_finset_sum_eq_one
        (I := I) (M := M) x
    rw [← Finset.sum_mul, hsum, one_mul]
  rw [h_eLpNorm_eq]
  refine (eLpNorm_sum_le hp_one).trans ?_
  have h_per_α : ∀ α ∈ S,
      eLpNorm (fun x : M => (ρ α : C^∞⟮I, M; ℝ⟯) x * u x) p
        (DifferentialGeometry.Integral.Measure.riemannianMeasure (I := I) g ρ) ≤
      ENNReal.ofReal (Cα α) * wkpNormChart (I := I) (M := M) 1 p u := by
    intro α _
    have h_support : tsupport (fun x : M => (ρ α : C^∞⟮I, M; ℝ⟯) x * u x) ⊆
        tsupport (ρ α : M → ℝ) := by
      have h_eq : (fun x : M => (ρ α : C^∞⟮I, M; ℝ⟯) x * u x) =
          (fun x : M => (ρ α : C^∞⟮I, M; ℝ⟯) x • u x) := by funext x; rfl
      rw [h_eq]
      exact tsupport_smul_subset_left
        (f := fun x : M => ((ρ α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) (g := u)
    have h_meas : Measurable (fun x : M => (ρ α : C^∞⟮I, M; ℝ⟯) x * u x) :=
      (ρ α).contMDiff.continuous.measurable.mul hu_meas
    have h_bridge := hCα_bound α h_meas h_support
    refine h_bridge.trans ?_
    have h_ae := chartPushed_eq_chartPushedRaw_pou_ae (I := I) (M := M) ρ α u
    have h_eLpNorm_eq :
        eLpNorm (chartPushedRaw I α (fun x : M => (ρ α : C^∞⟮I, M; ℝ⟯) x * u x)) p
            ((volume : Measure EuclN).restrict
              (chartTargetEuclid (I := I) (M := M) α)) =
          eLpNorm (chartPushed (I := I) (M := M) ρ α u) p
            ((volume : Measure EuclN).restrict
              (chartTargetEuclid (I := I) (M := M) α)) :=
      eLpNorm_congr_ae h_ae.symm
    rw [h_eLpNorm_eq]
    have h1 := eLpNorm_chartPushed_p_le_wkpNorm_one (I := I) (M := M) (p := p) u α
    gcongr
  refine (Finset.sum_le_sum h_per_α).trans ?_
  rw [← Finset.sum_mul]
  gcongr
  rw [show (∑ α ∈ S, ENNReal.ofReal (Cα α)) = ENNReal.ofReal (∑ α ∈ S, Cα α) from ?_]
  refine (ENNReal.ofReal_sum_of_nonneg (fun α _ => (hCα_pos α).le)).symm

theorem morrey_C0_embedding_of_compact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] [I.Boundaryless]
    [NeZero (Module.finrank ℝ E)]
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    {p : ℝ} (hp : (Module.finrank ℝ E : ℝ) < p)
    {u : M → ℝ} (hu_meas : Measurable u)
    (hu : MemWkpChart (I := I) (M := M) 1 (ENNReal.ofReal p) u) :
    ∃ (ũ : M → ℝ) (C : ℝ),
      Continuous ũ ∧ 0 ≤ C ∧
      (∀ᵐ x ∂(DifferentialGeometry.Integral.Measure.riemannianMeasure (I := I) g
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M)),
        ũ x = u x) ∧
      (∀ x : M, ‖ũ x‖ ≤ C *
        (wkpNormChart (I := I) (M := M) 1 (ENNReal.ofReal p) u).toReal) := by
  classical
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have hp_pos : 0 < p := lt_of_le_of_lt (Nat.cast_nonneg _) hp
  have hp_one : 1 ≤ p := by
    have hd_one_le : (1 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by
      have : 1 ≤ Module.finrank ℝ E := NeZero.one_le
      exact_mod_cast this
    linarith
  have hp_enn_one : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 from by simp]
    exact ENNReal.ofReal_le_ofReal hp_one
  have hp_enn_top : ENNReal.ofReal p ≠ (⊤ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hp_enn_ne_zero : ENNReal.ofReal p ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr hp_pos
  obtain ⟨Cmorrey, hCmorrey_nn, hMorrey_bd⟩ :=
    smooth_manifold_morrey_sup_bound_uniform (I := I) (M := M) g hp
  have h_pick : ∀ n : ℕ, ∃ v : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ v ∧
      wkpNormChart (I := I) (M := M) 1 (ENNReal.ofReal p) (fun x => u x - v x) ≤
        ENNReal.ofReal (1 / (n + 1 : ℝ)) := by
    intro n
    have h_eps_pos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by
      apply div_pos one_pos
      exact_mod_cast Nat.succ_pos n
    exact contMDiff_dense_in_WkpChart (I := I) (M := M) hp_enn_one hp_enn_top hu h_eps_pos
  set v : ℕ → M → ℝ := fun n => (h_pick n).choose with hv_def
  have hv_smooth : ∀ n, ContMDiff I 𝓘(ℝ, ℝ) ∞ (v n) := fun n => (h_pick n).choose_spec.1
  have hv_close : ∀ n,
      wkpNormChart (I := I) (M := M) 1 (ENNReal.ofReal p) (fun x => u x - v n x) ≤
        ENNReal.ofReal (1 / (n + 1 : ℝ)) := fun n => (h_pick n).choose_spec.2
  have hv_mem : ∀ n, MemWkpChart (I := I) (M := M) 1 (ENNReal.ofReal p) (v n) := fun n =>
    DifferentialGeometry.Analysis.Sobolev.Equivalence.MemWkpChart_of_contMDiff
      (I := I) (M := M) hp_enn_one (hv_smooth n)
  have h_diff_smooth : ∀ n m, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => v n x - v m x) :=
    fun n m => (hv_smooth n).sub (hv_smooth m)
  have h_pair_sup : ∀ n m (x : M), ‖v n x - v m x‖ ≤
      Cmorrey * (wkpNormChart (I := I) (M := M) 1 (ENNReal.ofReal p)
        (fun y => v n y - v m y)).toReal := by
    intro n m x
    exact hMorrey_bd (h_diff_smooth n m) x
  have h_wkp_diff_bound : ∀ n m,
      wkpNormChart (I := I) (M := M) 1 (ENNReal.ofReal p)
          (fun x => v n x - v m x) ≤
        ENNReal.ofReal (1 / (n + 1 : ℝ)) + ENNReal.ofReal (1 / (m + 1 : ℝ)) := by
    intro n m
    have h_decomp : (fun x : M => v n x - v m x) =
        fun x : M => (u x - v m x) + (-(u x - v n x)) := by
      funext x; ring
    rw [h_decomp]
    have h_diff_n_mem : MemWkpChart (I := I) (M := M) 1 (ENNReal.ofReal p)
        (fun x => -(u x - v n x)) :=
      MemWkpChart_neg (I := I) (M := M) hp_enn_one
        (MemWkpChart_sub (I := I) (M := M) hp_enn_one hu (hv_mem n))
    have h_diff_m_mem : MemWkpChart (I := I) (M := M) 1 (ENNReal.ofReal p)
        (fun x => u x - v m x) :=
      MemWkpChart_sub (I := I) (M := M) hp_enn_one hu (hv_mem m)
    have h_tri := wkpNormChart_add_le (I := I) (M := M) hp_enn_one h_diff_m_mem h_diff_n_mem
    refine h_tri.trans ?_
    have h_neg_eq :
        wkpNormChart (I := I) (M := M) 1 (ENNReal.ofReal p)
          (fun x => -(u x - v n x)) =
        wkpNormChart (I := I) (M := M) 1 (ENNReal.ofReal p) (fun x => u x - v n x) := by
      have h := wkpNormChart_const_smul (I := I) (M := M) hp_enn_one (-1)
        (MemWkpChart_sub (I := I) (M := M) hp_enn_one hu (hv_mem n))
      have h_eq : (fun x : M => -1 * (u x - v n x)) = (fun x => -(u x - v n x)) := by
        funext x; ring
      rw [h_eq] at h
      rw [h]
      simp
    rw [h_neg_eq]
    rw [add_comm]
    exact add_le_add (hv_close n) (hv_close m)
  have h_decay_to_zero : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / (n + 1 : ℝ)))
      atTop (nhds 0) := by
    have hReal : Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ)) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop := by
        have h2 : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop
        exact h2.atTop_add tendsto_const_nhds
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop h1
    simpa [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hReal
  have h_pair_real : ∀ n m (x : M), ‖v n x - v m x‖ ≤
      Cmorrey * ((1 / (n + 1 : ℝ)) + (1 / (m + 1 : ℝ))) := by
    intro n m x
    refine (h_pair_sup n m x).trans ?_
    apply mul_le_mul_of_nonneg_left _ hCmorrey_nn
    have h_bd := h_wkp_diff_bound n m
    have h_ne_top : ENNReal.ofReal (1 / (n + 1 : ℝ)) +
        ENNReal.ofReal (1 / (m + 1 : ℝ)) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
    have h_le := ENNReal.toReal_mono h_ne_top h_bd
    have h_sum_eq : (ENNReal.ofReal (1 / (n + 1 : ℝ)) +
        ENNReal.ofReal (1 / (m + 1 : ℝ))).toReal = 1 / (n + 1 : ℝ) + 1 / (m + 1 : ℝ) := by
      rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
      rw [ENNReal.toReal_ofReal (by positivity)]
      rw [ENNReal.toReal_ofReal (by positivity)]
    rw [h_sum_eq] at h_le
    exact h_le
  have h_uniform_cauchy : UniformCauchySeqOn v atTop Set.univ := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    by_cases hCm_zero : Cmorrey = 0
    · refine ⟨0, ?_⟩
      intro n _ m _ x _
      have := h_pair_real n m x
      rw [hCm_zero, zero_mul] at this
      have hpos : 0 < ε := hε
      have hineq : dist (v n x) (v m x) = ‖v n x - v m x‖ := by
        rw [dist_eq_norm]
      rw [hineq]
      linarith
    · have hCm_pos : 0 < Cmorrey := lt_of_le_of_ne hCmorrey_nn (Ne.symm hCm_zero)
      have hε' : 0 < ε / (2 * Cmorrey) := by positivity
      obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n ≥ N, (1 / (n + 1 : ℝ)) < ε / (2 * Cmorrey) := by
        have hReal : Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ)) atTop (nhds 0) := by
          have h1 : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop := by
            have h2 : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
              tendsto_natCast_atTop_atTop
            exact h2.atTop_add tendsto_const_nhds
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop h1
        rw [Metric.tendsto_atTop] at hReal
        obtain ⟨N, hN⟩ := hReal _ hε'
        refine ⟨N, ?_⟩
        intro n hn
        have h := hN n hn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
        exact h
      refine ⟨N, ?_⟩
      intro n hn m hm x _
      have h_n_lt : (1 / (n + 1 : ℝ)) < ε / (2 * Cmorrey) := hN n hn
      have h_m_lt : (1 / (m + 1 : ℝ)) < ε / (2 * Cmorrey) := hN m hm
      have h_sum_lt : (1 / (n + 1 : ℝ)) + (1 / (m + 1 : ℝ)) < ε / Cmorrey := by
        have : ε / Cmorrey = ε / (2 * Cmorrey) + ε / (2 * Cmorrey) := by
          field_simp; ring
        rw [this]
        linarith
      have h_dist : dist (v n x) (v m x) = ‖v n x - v m x‖ := by rw [dist_eq_norm]
      rw [h_dist]
      have h_bd := h_pair_real n m x
      have h_step : Cmorrey * ((1 / (n + 1 : ℝ)) + (1 / (m + 1 : ℝ))) < Cmorrey * (ε / Cmorrey) :=
        mul_lt_mul_of_pos_left h_sum_lt hCm_pos
      have h_simp : Cmorrey * (ε / Cmorrey) = ε := by
        field_simp
      linarith
  have h_pw_cauchy : ∀ x : M, CauchySeq (fun n => v n x) := by
    intro x
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have h_uc := h_uniform_cauchy
    rw [Metric.uniformCauchySeqOn_iff] at h_uc
    obtain ⟨N, hN⟩ := h_uc ε hε
    refine ⟨N, ?_⟩
    intro n hn m hm
    exact hN n hn m hm x (Set.mem_univ _)
  have h_pw_limit : ∀ x : M, ∃ y : ℝ, Tendsto (fun n => v n x) atTop (nhds y) :=
    fun x => cauchySeq_tendsto_of_complete (h_pw_cauchy x)
  set ũ : M → ℝ := fun x => Classical.choose (h_pw_limit x) with hũ_def
  have hũ_tendsto : ∀ x : M, Tendsto (fun n => v n x) atTop (nhds (ũ x)) :=
    fun x => Classical.choose_spec (h_pw_limit x)
  have h_uniform_tendsto : TendstoUniformlyOn v ũ atTop Set.univ :=
    h_uniform_cauchy.tendstoUniformlyOn_of_tendsto (fun x _ => hũ_tendsto x)
  have h_uniform_tendsto' : TendstoUniformly v ũ atTop := by
    rw [show (TendstoUniformly v ũ atTop) ↔ TendstoUniformlyOn v ũ atTop Set.univ from
      tendstoUniformlyOn_univ.symm]
    exact h_uniform_tendsto
  have hũ_cont : Continuous ũ := by
    refine h_uniform_tendsto'.continuous ?_
    exact Filter.Eventually.frequently (Filter.Eventually.of_forall
      (fun n => (hv_smooth n).continuous))
  set μ_g : Measure M :=
    DifferentialGeometry.Integral.Measure.riemannianMeasure (I := I) g
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) with hμ_g_def
  have hμ_g_finite : IsFiniteMeasure μ_g := by
    rw [hμ_g_def]
    exact DifferentialGeometry.Integral.Measure.riemannianMeasure_isFiniteMeasure_of_compactSpace
      (I := I) (M := M) g _
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I M)
  obtain ⟨Cbridge, hCbridge_nn, hbridge⟩ :=
    eLpNorm_riemannianMeasure_le_const_mul_wkpNormChart (I := I) (M := M) g hp_enn_one hp_enn_top
  have h_meas_diff : ∀ n : ℕ, Measurable (fun x : M => u x - v n x) := by
    intro n
    exact hu_meas.sub (hv_smooth n).continuous.measurable
  have h_v_to_u_Lp : Tendsto (fun n => eLpNorm (fun x => u x - v n x) (ENNReal.ofReal p) μ_g)
      atTop (nhds 0) := by
    have h_C_decay : Tendsto (fun n : ℕ => ENNReal.ofReal Cbridge *
        ENNReal.ofReal (1 / (n + 1 : ℝ))) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal Cbridge * ENNReal.ofReal (1 / (n + 1 : ℝ)))
          atTop (nhds (ENNReal.ofReal Cbridge * 0)) := by
        refine ENNReal.Tendsto.const_mul h_decay_to_zero ?_
        exact Or.inr ENNReal.ofReal_ne_top
      simpa using h1
    have h_total_le : ∀ n,
        eLpNorm (fun x : M => u x - v n x) (ENNReal.ofReal p) μ_g ≤
          ENNReal.ofReal Cbridge * ENNReal.ofReal (1 / (n + 1 : ℝ)) := by
      intro n
      refine (hbridge (h_meas_diff n)).trans ?_
      gcongr
      exact hv_close n
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_C_decay
      (Filter.Eventually.of_forall (fun _ => zero_le))
      (Filter.Eventually.of_forall h_total_le)
  have h_tim : TendstoInMeasure μ_g v atTop u := by
    refine tendstoInMeasure_of_tendsto_eLpNorm hp_enn_ne_zero ?_
    have h_neg_eq : ∀ n,
        eLpNorm (fun x : M => v n x - u x) (ENNReal.ofReal p) μ_g =
          eLpNorm (fun x : M => u x - v n x) (ENNReal.ofReal p) μ_g := by
      intro n
      have h_eq : (fun x : M => v n x - u x) = (fun x : M => -(u x - v n x)) := by
        funext x; ring
      rw [h_eq]
      have h_neg_apply : (fun x : M => -(u x - v n x)) = -(fun x : M => u x - v n x) := by
        funext x; rfl
      rw [h_neg_apply, eLpNorm_neg]
    refine (Filter.tendsto_congr h_neg_eq).mpr h_v_to_u_Lp
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := h_tim.exists_seq_tendsto_ae
  have h_subseq_to_ũ : ∀ x : M, Tendsto (fun n => v (φ n) x) atTop (nhds (ũ x)) :=
    fun x => (hũ_tendsto x).comp hφ_mono.tendsto_atTop
  have h_ae_eq : ∀ᵐ x ∂μ_g, ũ x = u x := by
    filter_upwards [hφ_ae] with x hx
    exact tendsto_nhds_unique (h_subseq_to_ũ x) hx
  have hwkp_u_ne_top : wkpNormChart (I := I) (M := M) 1 (ENNReal.ofReal p) u ≠ ⊤ :=
    (wkpNormChart_lt_top_of_memWkpChart (I := I) (M := M) hp_enn_one hu).ne
  set Nu : ℝ := (wkpNormChart (I := I) (M := M) 1 (ENNReal.ofReal p) u).toReal with hNu_def
  have hNu_nn : 0 ≤ Nu := ENNReal.toReal_nonneg
  have h_wkp_vn_bound : ∀ n,
      wkpNormChart (I := I) (M := M) 1 (ENNReal.ofReal p) (v n) ≤
        wkpNormChart (I := I) (M := M) 1 (ENNReal.ofReal p) u +
          ENNReal.ofReal (1 / (n + 1 : ℝ)) := by
    intro n
    have h_decomp : v n = fun x => u x + (v n x - u x) := by funext x; ring
    have h_diff_n_mem : MemWkpChart (I := I) (M := M) 1 (ENNReal.ofReal p)
        (fun x => v n x - u x) := by
      have hneg : MemWkpChart (I := I) (M := M) 1 (ENNReal.ofReal p)
          (fun x => -(u x - v n x)) :=
        MemWkpChart_neg (I := I) (M := M) hp_enn_one
          (MemWkpChart_sub (I := I) (M := M) hp_enn_one hu (hv_mem n))
      have h_eq : (fun x : M => -(u x - v n x)) = (fun x : M => v n x - u x) := by
        funext x; ring
      rw [h_eq] at hneg
      exact hneg
    rw [h_decomp]
    have h_tri := wkpNormChart_add_le (I := I) (M := M) hp_enn_one hu h_diff_n_mem
    refine h_tri.trans ?_
    have h_neg_eq : wkpNormChart (I := I) (M := M) 1 (ENNReal.ofReal p)
        (fun x => v n x - u x) =
          wkpNormChart (I := I) (M := M) 1 (ENNReal.ofReal p)
            (fun x => u x - v n x) := by
      have h := wkpNormChart_const_smul (I := I) (M := M) hp_enn_one (-1)
        (MemWkpChart_sub (I := I) (M := M) hp_enn_one hu (hv_mem n))
      have h_eq1 : (fun x : M => -1 * (u x - v n x)) = (fun x => -(u x - v n x)) := by
        funext x; ring
      have h_eq2 : (fun x : M => -(u x - v n x)) = (fun x => v n x - u x) := by
        funext x; ring
      rw [h_eq1] at h
      have h_smul := h
      rw [h_eq2] at h_smul
      have h' := wkpNormChart_const_smul (I := I) (M := M) hp_enn_one (-1) hu
      have h_eq3 : (fun x : M => -1 * u x) = -u := by funext x; rw [neg_one_mul]; rfl
      rw [h_smul]; simp
    rw [h_neg_eq]
    gcongr
    exact hv_close n
  have h_wkp_vn_real : ∀ n,
      (wkpNormChart (I := I) (M := M) 1 (ENNReal.ofReal p) (v n)).toReal ≤
        Nu + 1 / (n + 1 : ℝ) := by
    intro n
    have h_bd := h_wkp_vn_bound n
    have h_ne_top : wkpNormChart (I := I) (M := M) 1 (ENNReal.ofReal p) u +
        ENNReal.ofReal (1 / (n + 1 : ℝ)) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hwkp_u_ne_top, ENNReal.ofReal_ne_top⟩
    have h_le := ENNReal.toReal_mono h_ne_top h_bd
    rw [ENNReal.toReal_add hwkp_u_ne_top ENNReal.ofReal_ne_top] at h_le
    rw [ENNReal.toReal_ofReal (by positivity)] at h_le
    rw [hNu_def]
    exact h_le
  refine ⟨ũ, Cmorrey, hũ_cont, hCmorrey_nn, h_ae_eq, ?_⟩
  intro x
  have h_v_bound : ∀ n, ‖v n x‖ ≤ Cmorrey * (Nu + 1 / (n + 1 : ℝ)) := by
    intro n
    have h := hMorrey_bd (hv_smooth n) x
    refine h.trans ?_
    apply mul_le_mul_of_nonneg_left _ hCmorrey_nn
    exact h_wkp_vn_real n
  have h_norm_tendsto : Tendsto (fun n => ‖v n x‖) atTop (nhds (‖ũ x‖)) :=
    (continuous_norm.tendsto _).comp (hũ_tendsto x)
  have h_rhs_tendsto : Tendsto (fun n : ℕ => Cmorrey * (Nu + 1 / (n + 1 : ℝ)))
      atTop (nhds (Cmorrey * Nu)) := by
    have h1 : Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ)) atTop (nhds 0) := by
      have h2 : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop := by
        have h3 : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop
        exact h3.atTop_add tendsto_const_nhds
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop h2
    have h2 : Tendsto (fun n : ℕ => Nu + 1 / (n + 1 : ℝ)) atTop (nhds (Nu + 0)) :=
      tendsto_const_nhds.add h1
    have h3 : Tendsto (fun n : ℕ => Cmorrey * (Nu + 1 / (n + 1 : ℝ)))
        atTop (nhds (Cmorrey * (Nu + 0))) :=
      tendsto_const_nhds.mul h2
    simpa using h3
  exact le_of_tendsto_of_tendsto' h_norm_tendsto h_rhs_tendsto h_v_bound

private lemma chartSmoothExt_holder_uniform_half_ball
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (α : M) {p : ℝ} (hp : (Module.finrank ℝ E : ℝ) < p)
    [NeZero (Module.finrank ℝ E)] :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {u : M → ℝ}, ContMDiff I 𝓘(ℝ, ℝ) ∞ u →
        ∀ y₁ y₂ : EuclN,
          y₁ ∈ Metric.ball (0 : EuclN) (chartRadius (I := I) (M := M) α / 2) →
          y₂ ∈ Metric.ball (0 : EuclN) (chartRadius (I := I) (M := M) α / 2) →
          ‖chartSmoothExt (I := I) (M := M) α
              (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
                : C^∞⟮I, M; ℝ⟯) x * u x) y₁ -
            chartSmoothExt (I := I) (M := M) α
              (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
                : C^∞⟮I, M; ℝ⟯) x * u x) y₂‖ ≤
            C * ‖y₁ - y₂‖ ^ (1 - (Module.finrank ℝ E : ℝ) / p) *
              (wkpNormChart (I := I) (M := M) 1 (ENNReal.ofReal p) u).toReal := by
  classical
  have hd_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := by
    exact_mod_cast NeZero.pos (Module.finrank ℝ E)
  have hd_one_le : (1 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by
    have : 1 ≤ Module.finrank ℝ E := NeZero.one_le
    exact_mod_cast this
  have hp_pos : 0 < p := lt_of_le_of_lt hd_pos.le hp
  have hp_one : 1 ≤ p := by linarith
  have hp_enn_one : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 from by simp]
    exact ENNReal.ofReal_le_ofReal hp_one
  set R : ℝ := chartRadius (I := I) (M := M) α with hR_def
  have hR_pos : 0 < R := chartRadius_pos (I := I) (M := M) α
  obtain ⟨C₀, hC₀_nn, hbound⟩ :=
    DifferentialGeometry.Analysis.Sobolev.EuclideanMorrey.smooth_morrey_pair_bound_uniform
      (d := Module.finrank ℝ E) hp
      (x₀ := (0 : EuclN)) (R := R) hR_pos
  set d : ℕ := Module.finrank ℝ E with hd_def
  refine ⟨C₀ * (d : ℝ), mul_nonneg hC₀_nn (Nat.cast_nonneg _), ?_⟩
  intro u hu y₁ y₂ hy₁ hy₂
  set f : EuclN → ℝ := chartSmoothExt (I := I) (M := M) α
    (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
      : C^∞⟮I, M; ℝ⟯) x * u x) with hf_def
  have hf_smooth_top : ContDiff ℝ (⊤ : ℕ∞) f := by
    rw [hf_def]
    exact contDiff_chartSmoothExt_pou_mul (I := I) (M := M) α
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M)
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I M) hu
  have h_pair := hbound (u := f) hf_smooth_top hy₁ hy₂
  have h_grad_bd := eLpNorm_norm_fderiv_chartSmoothExt_ball_le_wkpNormChart
    (I := I) (M := M) g α (q := ENNReal.ofReal p) hp_enn_one hu
  have hwkp_lt_top : wkpNormChart (I := I) (M := M) 1 (ENNReal.ofReal p) u < ⊤ :=
    wkpNormChart_lt_top_of_memWkpChart (I := I) (M := M) hp_enn_one
      (DifferentialGeometry.Analysis.Sobolev.Equivalence.MemWkpChart_of_contMDiff
        (I := I) (M := M) hp_enn_one hu)
  have hwkp_ne_top : wkpNormChart (I := I) (M := M) 1 (ENNReal.ofReal p) u ≠ ⊤ :=
    hwkp_lt_top.ne
  set N : ℝ := (wkpNormChart (I := I) (M := M) 1 (ENNReal.ofReal p) u).toReal with hN_def
  have hN_nn : 0 ≤ N := ENNReal.toReal_nonneg
  have h_d_wkp_ne_top : ((d : ℕ) : ℝ≥0∞) *
      wkpNormChart (I := I) (M := M) 1 (ENNReal.ofReal p) u ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hwkp_ne_top
  have h_grad_real :
      (eLpNorm (fun z : EuclN => ‖fderiv ℝ f z‖) (ENNReal.ofReal p)
        (volume.restrict (Metric.ball (0 : EuclN) R))).toReal ≤
        (d : ℝ) * N := by
    have h_le := ENNReal.toReal_mono h_d_wkp_ne_top h_grad_bd
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h_le
    exact h_le
  have h_dist_eq : dist y₁ y₂ = ‖y₁ - y₂‖ := dist_eq_norm y₁ y₂
  have h_dist_pow_nn : 0 ≤ dist y₁ y₂ ^ (1 - (d : ℝ) / p) :=
    Real.rpow_nonneg dist_nonneg _
  calc ‖f y₁ - f y₂‖
      ≤ C₀ * dist y₁ y₂ ^ (1 - (d : ℝ) / p) *
          (eLpNorm (fun z : EuclN => ‖fderiv ℝ f z‖) (ENNReal.ofReal p)
            (volume.restrict (Metric.ball (0 : EuclN) R))).toReal := h_pair
    _ ≤ C₀ * dist y₁ y₂ ^ (1 - (d : ℝ) / p) * ((d : ℝ) * N) := by
        apply mul_le_mul_of_nonneg_left h_grad_real
        exact mul_nonneg hC₀_nn h_dist_pow_nn
    _ = C₀ * (d : ℝ) * ‖y₁ - y₂‖ ^ (1 - (d : ℝ) / p) * N := by
        rw [h_dist_eq]; ring

omit [I.Boundaryless] in
private lemma toEuclidean_extChartAt_mem_half_ball_of_mem_tsupport_pou
    (α : M) {x : M}
    (hx : x ∈ tsupport ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
      : C^∞⟮I, M; ℝ⟯) : M → ℝ)) :
    (toEuclidean (E := E)) (extChartAt I α x) ∈
      Metric.ball (0 : EuclN) (chartRadius (I := I) (M := M) α / 2) := by
  classical
  have h_ext_in : extChartAt I α x ∈ (extChartAt I α) ''
      (tsupport ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
        : C^∞⟮I, M; ℝ⟯) : M → ℝ)) := ⟨x, hx, rfl⟩
  have h_toEuc_in : (toEuclidean (E := E)) (extChartAt I α x) ∈
      chartCarrier (I := I) (M := M) α :=
    ⟨extChartAt I α x, h_ext_in, rfl⟩
  exact chartCarrier_subset_half_ball (I := I) (M := M) α h_toEuc_in

private lemma pou_mul_holder_chart_uniform_tsupport
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (α : M) {p : ℝ} (hp : (Module.finrank ℝ E : ℝ) < p)
    [NeZero (Module.finrank ℝ E)] :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {u : M → ℝ}, ContMDiff I 𝓘(ℝ, ℝ) ∞ u →
        ∀ x ∈ tsupport ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ y ∈ tsupport ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) : M → ℝ),
          ‖(DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
              : C^∞⟮I, M; ℝ⟯) x * u x -
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
              : C^∞⟮I, M; ℝ⟯) y * u y‖ ≤
            C * ‖(toEuclidean (E := E)) (extChartAt I α x) -
                (toEuclidean (E := E)) (extChartAt I α y)‖ ^
                (1 - (Module.finrank ℝ E : ℝ) / p) *
              (wkpNormChart (I := I) (M := M) 1 (ENNReal.ofReal p) u).toReal := by
  classical
  obtain ⟨C, hC_nn, hbound⟩ :=
    chartSmoothExt_holder_uniform_half_ball (I := I) (M := M) g α hp
  refine ⟨C, hC_nn, ?_⟩
  intro u hu x hx y hy
  have h_subord :
      tsupport ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
        : C^∞⟮I, M; ℝ⟯) : M → ℝ) ⊆ (chartAt H α).source :=
    DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I M α
  have hx_source : x ∈ (chartAt H α).source := h_subord hx
  have hy_source : y ∈ (chartAt H α).source := h_subord hy
  set y₁ : EuclN := (toEuclidean (E := E)) (extChartAt I α x) with hy₁_def
  set y₂ : EuclN := (toEuclidean (E := E)) (extChartAt I α y) with hy₂_def
  have hy₁_R2 : y₁ ∈ Metric.ball (0 : EuclN)
      (chartRadius (I := I) (M := M) α / 2) :=
    toEuclidean_extChartAt_mem_half_ball_of_mem_tsupport_pou (I := I) (M := M) α hx
  have hy₂_R2 : y₂ ∈ Metric.ball (0 : EuclN)
      (chartRadius (I := I) (M := M) α / 2) :=
    toEuclidean_extChartAt_mem_half_ball_of_mem_tsupport_pou (I := I) (M := M) α hy
  have h_pair := hbound hu y₁ y₂ hy₁_R2 hy₂_R2
  have h_eq_x :
      chartSmoothExt (I := I) (M := M) α
          (fun z : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
            : C^∞⟮I, M; ℝ⟯) z * u z) y₁ =
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) x * u x := by
    rw [hy₁_def]
    exact chartSmoothExt_pou_mul_apply_at_chart_image (I := I) (M := M) α u hx_source
  have h_eq_y :
      chartSmoothExt (I := I) (M := M) α
          (fun z : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
            : C^∞⟮I, M; ℝ⟯) z * u z) y₂ =
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) y * u y := by
    rw [hy₂_def]
    exact chartSmoothExt_pou_mul_apply_at_chart_image (I := I) (M := M) α u hy_source
  rw [h_eq_x, h_eq_y] at h_pair
  exact h_pair

theorem smooth_manifold_morrey_holder_modulus_per_chart
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] [I.Boundaryless]
    [NeZero (Module.finrank ℝ E)]
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    {p : ℝ} (hp : (Module.finrank ℝ E : ℝ) < p) (α : M) :
    ∃ K : Set M, IsCompact K ∧ K ⊆ (chartAt H α).source ∧
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {u : M → ℝ}, ContMDiff I 𝓘(ℝ, ℝ) ∞ u →
        ∀ x ∈ K, ∀ y ∈ K,
          ‖(DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
              : C^∞⟮I, M; ℝ⟯) x * u x -
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
              : C^∞⟮I, M; ℝ⟯) y * u y‖ ≤
            C * ‖(toEuclidean (E := E)) (extChartAt I α x) -
                (toEuclidean (E := E)) (extChartAt I α y)‖ ^
                (1 - (Module.finrank ℝ E : ℝ) / p) *
              (wkpNormChart (I := I) (M := M) 1 (ENNReal.ofReal p) u).toReal := by
  classical
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  set Tα : Set M := tsupport
    ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
      : C^∞⟮I, M; ℝ⟯) : M → ℝ) with hTα_def
  refine ⟨Tα, (isClosed_tsupport _).isCompact, ?_, ?_⟩
  · exact DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I M α
  · obtain ⟨C, hC_nn, hbound⟩ :=
      pou_mul_holder_chart_uniform_tsupport (I := I) (M := M) g α hp
    exact ⟨C, hC_nn, fun {u} hu x hx y hy => hbound hu x hx y hy⟩

theorem norm_sub_le_sum_pou_diff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M]
    (u : M → ℝ) (x y : M) :
    ‖u x - u y‖ ≤
      ∑ α ∈ DifferentialGeometry.Integral.Measure.chartAtlasPOUFinset (I := I) (M := M),
        ‖(DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
            : C^∞⟮I, M; ℝ⟯) x * u x -
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
            : C^∞⟮I, M; ℝ⟯) y * u y‖ := by
  classical
  set S : Finset M :=
    DifferentialGeometry.Integral.Measure.chartAtlasPOUFinset (I := I) (M := M)
    with hS_def
  have hsum_x : ∑ α ∈ S,
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α : M → ℝ) x = 1 :=
    DifferentialGeometry.Analysis.Sobolev.Chart.chartAtlasPOU_finset_sum_eq_one
      (I := I) (M := M) x
  have hsum_y : ∑ α ∈ S,
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α : M → ℝ) y = 1 :=
    DifferentialGeometry.Analysis.Sobolev.Chart.chartAtlasPOU_finset_sum_eq_one
      (I := I) (M := M) y
  have h_diff_eq : u x - u y =
      ∑ α ∈ S,
        ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α : M → ℝ) x * u x -
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α : M → ℝ) y * u y) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hsum_x, hsum_y, one_mul,
      one_mul]
  rw [h_diff_eq]
  exact norm_sum_le (E := ℝ) S (fun α =>
    (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α : M → ℝ) x * u x -
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α : M → ℝ) y * u y)

end Chart
end Sobolev
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Manifold/Morrey/Basic.lean ======
