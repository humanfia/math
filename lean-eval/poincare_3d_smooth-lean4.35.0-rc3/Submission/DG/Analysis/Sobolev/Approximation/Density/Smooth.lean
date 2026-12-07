-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Sobolev/Chart/CrossChartBounds/CrossChartBound.lean, DifferentialGeometry/Analysis/Sobolev/Approximation/Density/Preliminaries.lean, DifferentialGeometry/Analysis/Sobolev/Approximation/Density/Smooth.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Sobolev.Chart.Defs
import Submission.DG.Analysis.Sobolev.Chart.AtlasNorm.Atlas
import Submission.DG.Analysis.Sobolev.Chart.SmoothDensity.Defs
import Submission.DG.Analysis.Sobolev.Chart.SmoothDensity.ChartSobolevDensity
import Submission.DG.Analysis.Sobolev.Chart.ChartTransition.ChartPullbackSmooth
import Submission.DG.Analysis.Sobolev.Euclidean.IteratedSobolevSpace.IteratedSobolev
import Submission.DG.Analysis.Sobolev.Euclidean.Multiplication.Multiply
import Submission.DG.Analysis.Integration.Measure.Chart.MeasureComparison
import Submission.DG.Analysis.Integration.Measure.Riemannian.Basic
import Submission.DG.Analysis.Sobolev.Euclidean.Density
import Submission.DG.Analysis.Integration.Measure.Family.Basic
import Submission.DG.Analysis.Sobolev.Euclidean.Multiplication.MultiplyQuant

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Chart/CrossChartBounds/CrossChartBound.lean ======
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

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

def crossChartCompact
    [T2Space M] [SigmaCompactSpace M] (γ α : M) : Set M :=
  tsupport
    ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M γ : C^∞⟮I, M; ℝ⟯) :
      M → ℝ) ∩
  tsupport
    ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) :
      M → ℝ)

lemma crossChartCompact_isClosed
    [T2Space M] [SigmaCompactSpace M] (γ α : M) :
    IsClosed (crossChartCompact (I := I) (M := M) γ α) :=
  IsClosed.inter (isClosed_tsupport _) (isClosed_tsupport _)

lemma crossChartCompact_subset_chartAt_source_γ
    [T2Space M] [SigmaCompactSpace M] (γ α : M) :
    crossChartCompact (I := I) (M := M) γ α ⊆ (chartAt H γ).source := by
  intro x hx
  exact DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I M γ hx.1

lemma crossChartCompact_subset_chartAt_source_α
    [T2Space M] [SigmaCompactSpace M] (γ α : M) :
    crossChartCompact (I := I) (M := M) γ α ⊆ (chartAt H α).source := by
  intro x hx
  exact DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I M α hx.2

lemma crossChartCompact_isCompact
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M] (γ α : M) :
    IsCompact (crossChartCompact (I := I) (M := M) γ α) :=
  (crossChartCompact_isClosed (I := I) (M := M) γ α).isCompact

theorem exists_cross_chart_diffeomorph
    [I.Boundaryless] [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    (γ α : M) :
    ∃ (Ω_γα Ω_αγ : Set EuclN)
      (_hΩ_γα : IsOpen Ω_γα) (_hΩ_αγ : IsOpen Ω_αγ),
      ((toEuclidean : E ≃L[ℝ] _) ∘ extChartAt I γ) ''
          (crossChartCompact (I := I) (M := M) γ α) ⊆ Ω_γα ∧
      ∃ (Φ : DifferentialGeometry.Analysis.Sobolev.Euclidean.SmoothDiffeoBoundedAtOrder
          (Module.finrank ℝ E) Ω_γα Ω_αγ 1),
        ∀ x ∈ crossChartCompact (I := I) (M := M) γ α,
          Φ.toFun ((toEuclidean ∘ extChartAt I γ) x) =
            (toEuclidean ∘ extChartAt I α) x := by
  have hK_compact : IsCompact (crossChartCompact (I := I) (M := M) γ α) :=
    crossChartCompact_isCompact (I := I) (M := M) γ α
  have hK_γ : crossChartCompact (I := I) (M := M) γ α ⊆ (chartAt H γ).source :=
    crossChartCompact_subset_chartAt_source_γ (I := I) (M := M) γ α
  have hK_α : crossChartCompact (I := I) (M := M) γ α ⊆ (chartAt H α).source :=
    crossChartCompact_subset_chartAt_source_α (I := I) (M := M) γ α
  exact chartTransition_smoothDiffeoBoundedAtOrder (I := I) (M := M)
    γ α hK_compact hK_γ hK_α 1

theorem cross_chart_bound_empty
    [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M]
    (γ α : M)
    (hempty : crossChartCompact (I := I) (M := M) γ α = ∅)
    {p : ℝ≥0∞} (hp_one : 1 ≤ p) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {χ : EuclN → ℝ},
        ContDiff ℝ ⊤ χ →
        HasCompactSupport χ →
        tsupport χ ⊆
          (fun x : M => (toEuclidean (E := E)) (extChartAt I α x)) ''
            tsupport
              ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
                : C^∞⟮I, M; ℝ⟯) : M → ℝ) →
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) 1 p
          (chartPushed (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) γ
            (chartPullback I α χ))
          (chartTargetEuclid (I := I) (M := M) γ) ≤
        ENNReal.ofReal K *
          DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
            (d := Module.finrank ℝ E) 1 p χ
            (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  refine ⟨1, one_pos, ?_⟩
  intro χ _hχ_smooth _hχ_compact hχ_support
  have h_pushed_zero : chartPushed (I := I) (M := M)
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) γ
      (chartPullback I α χ) =
      (fun _ : EuclN => (0 : ℝ)) := by
    funext y
    unfold chartPushed
    set z : M := (extChartAt I γ).symm ((toEuclidean (E := E)).symm y) with hz_def
    by_cases hρ_zero : (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M γ
        : C^∞⟮I, M; ℝ⟯) z = 0
    · rw [hρ_zero]; ring
    · have hz_in_support_γ : z ∈ tsupport
          ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M γ
            : C^∞⟮I, M; ℝ⟯) : M → ℝ) := by
        have h_in : z ∈ Function.support
            ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M γ
              : C^∞⟮I, M; ℝ⟯) : M → ℝ) := by
          simp only [Function.mem_support, ne_eq]; exact hρ_zero
        exact subset_tsupport _ h_in
      by_cases hpb_zero : chartPullback I α χ z = 0
      · rw [hpb_zero]; ring
      · exfalso
        have hz_chartα : z ∈ (chartAt H α).source := by
          by_contra hcontra
          apply hpb_zero
          exact chartPullback_apply_of_notMem (I := I) (M := M) α χ hcontra
        rw [chartPullback_apply_of_mem (I := I) (M := M) α χ hz_chartα] at hpb_zero
        have h_arg_in_tsupp : (toEuclidean (E := E)) (extChartAt I α z) ∈ tsupport χ := by
          have : (toEuclidean (E := E)) (extChartAt I α z) ∈ Function.support χ := by
            simp only [Function.mem_support, ne_eq]; exact hpb_zero
          exact subset_tsupport _ this
        have h_arg_in_chartα_image : (toEuclidean (E := E)) (extChartAt I α z) ∈
            (fun x : M => (toEuclidean (E := E)) (extChartAt I α x)) ''
              tsupport
                ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
                  : C^∞⟮I, M; ℝ⟯) : M → ℝ) :=
          hχ_support h_arg_in_tsupp
        obtain ⟨x', hx'_in_support_α, hx'_eq⟩ := h_arg_in_chartα_image
        have hx'_chartα : x' ∈ (chartAt H α).source :=
          DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I M α
            hx'_in_support_α
        have h_eq_chart_α : extChartAt I α x' = extChartAt I α z := by
          have : (toEuclidean (E := E)) (extChartAt I α x') =
              (toEuclidean (E := E)) (extChartAt I α z) := hx'_eq
          exact (toEuclidean (E := E)).injective this
        have hz_eq_x' : z = x' := by
          have hz_extChart_source : z ∈ (extChartAt I α).source := by
            rw [DifferentialGeometry.Integral.Measure.extChartAt_source_eq_chartAt_source
              (I := I) (M := M)]
            exact hz_chartα
          have hx'_extChart_source : x' ∈ (extChartAt I α).source := by
            rw [DifferentialGeometry.Integral.Measure.extChartAt_source_eq_chartAt_source
              (I := I) (M := M)]
            exact hx'_chartα
          have h_inj := (extChartAt I α).injOn hx'_extChart_source hz_extChart_source
            h_eq_chart_α
          exact h_inj.symm
        have hz_in_support_α : z ∈ tsupport
            ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
              : C^∞⟮I, M; ℝ⟯) : M → ℝ) := by
          rw [hz_eq_x']; exact hx'_in_support_α
        have hz_in_K : z ∈ crossChartCompact (I := I) (M := M) γ α :=
          ⟨hz_in_support_γ, hz_in_support_α⟩
        rw [hempty] at hz_in_K
        exact Set.notMem_empty z hz_in_K
  rw [h_pushed_zero]
  rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_zero_fun_zero
    (d := Module.finrank ℝ E) hp_one
    (chartTargetEuclid_isOpen (I := I) (M := M) γ)]
  exact zero_le

end Chart
end Sobolev
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Chart/CrossChartBounds/CrossChartBound.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Approximation/Density/Preliminaries.lean ======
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

theorem contMDiff_finsetSum_chartPullback
    [T2Space M]
    {ι : Type*} (S : Finset ι) (α : ι → M)
    (ψ : ι → EuclN → ℝ)
    (hψ_smooth : ∀ i ∈ S, ContDiff ℝ (⊤ : ℕ∞) (ψ i))
    (hψ_compact : ∀ i ∈ S, HasCompactSupport (ψ i))
    (hψ_support : ∀ i ∈ S,
      tsupport (ψ i) ⊆ chartTargetEuclid (I := I) (M := M) (α i)) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun x : M => ∑ i ∈ S, chartPullback I (α i) (ψ i) x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact contMDiff_const
  | insert i S hiS ih =>
      have h_smooth_i : ContMDiff I 𝓘(ℝ, ℝ) ∞ (chartPullback I (α i) (ψ i)) :=
        chartPullback_contMDiff (I := I) (M := M) (α i)
          (hψ_smooth i (Finset.mem_insert_self i S))
          (hψ_compact i (Finset.mem_insert_self i S))
          (hψ_support i (Finset.mem_insert_self i S))
      have ih' : ContMDiff I 𝓘(ℝ, ℝ) ∞
          (fun x : M => ∑ j ∈ S, chartPullback I (α j) (ψ j) x) := by
        refine ih ?_ ?_ ?_
        · intro j hj
          exact hψ_smooth j (Finset.mem_insert.mpr (Or.inr hj))
        · intro j hj
          exact hψ_compact j (Finset.mem_insert.mpr (Or.inr hj))
        · intro j hj
          exact hψ_support j (Finset.mem_insert.mpr (Or.inr hj))
      have h_eq : (fun x : M => ∑ j ∈ insert i S, chartPullback I (α j) (ψ j) x) =
          (fun x : M => chartPullback I (α i) (ψ i) x +
            ∑ j ∈ S, chartPullback I (α j) (ψ j) x) := by
        funext x
        rw [Finset.sum_insert hiS]
      rw [h_eq]
      exact h_smooth_i.add ih'

omit [IsManifold I ∞ M] in
lemma chartPushed_finset_sum
    (ρ : SmoothPartitionOfUnity M I M Set.univ) (α : M)
    {ι : Type*} (S : Finset ι) (f : ι → M → ℝ) :
    chartPushed (I := I) (M := M) ρ α (fun x => ∑ i ∈ S, f i x) =
      (fun y => ∑ i ∈ S,
        chartPushed (I := I) (M := M) ρ α (f i) y) := by
  classical
  funext y
  unfold chartPushed
  rw [Finset.mul_sum]

omit [IsManifold I ∞ M] in
lemma chartPushed_sub
    (ρ : SmoothPartitionOfUnity M I M Set.univ) (α : M)
    (u v : M → ℝ) :
    chartPushed (I := I) (M := M) ρ α (fun x => u x - v x) =
      (fun y =>
        chartPushed (I := I) (M := M) ρ α u y -
          chartPushed (I := I) (M := M) ρ α v y) := by
  funext y
  unfold chartPushed
  ring

theorem MemWkpChart_finset_sum
    [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {ι : Type*} (S : Finset ι) (f : ι → M → ℝ)
    (hf : ∀ i ∈ S, MemWkpChart (I := I) (M := M) k p (f i)) :
    MemWkpChart (I := I) (M := M) k p (fun x => ∑ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact MemWkpChart_zero_fun (I := I) (M := M) hp
  | insert i S hiS ih =>
      have hi : MemWkpChart (I := I) (M := M) k p (f i) :=
        hf i (Finset.mem_insert_self i S)
      have ih' : MemWkpChart (I := I) (M := M) k p
          (fun x : M => ∑ j ∈ S, f j x) :=
        ih (fun j hj => hf j (Finset.mem_insert.mpr (Or.inr hj)))
      have h_eq : (fun x : M => ∑ j ∈ insert i S, f j x) =
          (fun x : M => f i x + ∑ j ∈ S, f j x) := by
        funext x
        rw [Finset.sum_insert hiS]
      rw [h_eq]
      exact MemWkpChart_add (I := I) (M := M) hp hi ih'

theorem wkpNormChart_finset_sum_le
    [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {ι : Type*} (S : Finset ι) (f : ι → M → ℝ)
    (hf : ∀ i ∈ S, MemWkpChart (I := I) (M := M) k p (f i)) :
    wkpNormChart (I := I) (M := M) k p (fun x => ∑ i ∈ S, f i x) ≤
      ∑ i ∈ S, wkpNormChart (I := I) (M := M) k p (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      rw [wkpNormChart_zero_fun (I := I) (M := M) hp]
  | insert i S hiS ih =>
      have hi : MemWkpChart (I := I) (M := M) k p (f i) :=
        hf i (Finset.mem_insert_self i S)
      have hS_mem : ∀ j ∈ S, MemWkpChart (I := I) (M := M) k p (f j) :=
        fun j hj => hf j (Finset.mem_insert.mpr (Or.inr hj))
      have hS_sum_mem : MemWkpChart (I := I) (M := M) k p
          (fun x : M => ∑ j ∈ S, f j x) :=
        MemWkpChart_finset_sum (I := I) (M := M) hp S f hS_mem
      have h_eq : (fun x : M => ∑ j ∈ insert i S, f j x) =
          (fun x : M => f i x + ∑ j ∈ S, f j x) := by
        funext x
        rw [Finset.sum_insert hiS]
      rw [h_eq, Finset.sum_insert hiS]
      have h_tri := wkpNormChart_add_le (I := I) (M := M) hp hi hS_sum_mem
      refine h_tri.trans ?_
      gcongr
      exact ih hS_mem

theorem chartPushed_eq_zero_off_compact
    [T2Space M] [SigmaCompactSpace M] (α : M) (u : M → ℝ) {y : EuclN}
    (hy_target : y ∈ chartTargetEuclid (I := I) (M := M) α)
    (hy_off : y ∉ toEuclidean '' ((extChartAt I α) ''
      (tsupport ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α) :
        M → ℝ)))) :
    chartPushed (I := I) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α u y = 0 :=
  DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed_support_subset_compact_in_target
    (I := I) (M := M) α u y hy_target hy_off

theorem wkpNormChart_eq_finset_sum
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    (k : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) (u : M → ℝ) :
    wkpNormChart (I := I) (M := M) k p u =
      ∑ α ∈ DifferentialGeometry.Integral.Measure.chartAtlasPOUFinset
              (I := I) (M := M),
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) k p
          (chartPushed (I := I) (M := M)
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α u)
          (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  unfold wkpNormChart
  set f : M → ℝ≥0∞ := fun α =>
    DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
      (d := Module.finrank ℝ E) k p
      (chartPushed (I := I) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α u)
      (chartTargetEuclid (I := I) (M := M) α) with hf_def
  have hf_zero_off : ∀ α : M, α ∉
      DifferentialGeometry.Integral.Measure.chartAtlasPOUFinset
        (I := I) (M := M) → f α = 0 := by
    intro α hα
    have hρ_zero : ∀ x : M, (DifferentialGeometry.Integral.Measure.chartAtlasPOU
        I M α : M → ℝ) x = 0 := by
      intro x
      exact DifferentialGeometry.Integral.Measure.chartAtlasPOU_weight_zero_of_notMem
        (I := I) (M := M) hα x
    have hChartPushed_zero : chartPushed (I := I) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α u =
        (fun _ => (0 : ℝ)) := by
      funext y
      unfold chartPushed
      rw [hρ_zero]
      ring
    change DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
      (d := Module.finrank ℝ E) k p
      (chartPushed (I := I) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α u)
      (chartTargetEuclid (I := I) (M := M) α) = 0
    rw [hChartPushed_zero]
    exact DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_zero_fun_zero
      (d := Module.finrank ℝ E) hp
      (chartTargetEuclid_isOpen (I := I) (M := M) α)
  rw [tsum_eq_sum hf_zero_off]

end Chart
end Sobolev
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Approximation/Density/Preliminaries.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Approximation/Density/Smooth.lean ======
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

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

def chartImagePOUTsupport
    [T2Space M] [SigmaCompactSpace M] (α : M) : Set EuclN :=
  toEuclidean '' ((extChartAt I α) ''
    (tsupport ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
      : C^∞⟮I, M; ℝ⟯) : M → ℝ)))

lemma chartImagePOUTsupport_isCompact
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M] (α : M) :
    IsCompact (chartImagePOUTsupport (I := I) (M := M) α) := by
  set Tα : Set M := tsupport
    ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
      : C^∞⟮I, M; ℝ⟯) : M → ℝ) with hTα_def
  have hTα_compact : IsCompact Tα := (isClosed_tsupport _).isCompact
  have hTα_chart_source : Tα ⊆ (chartAt H α).source :=
    DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I M α
  have hTα_ext_source : Tα ⊆ (extChartAt I α).source := by
    intro x hx
    rw [extChartAt_source]
    exact hTα_chart_source hx
  have hcont_ext : ContinuousOn (extChartAt I α) Tα :=
    (continuousOn_extChartAt α).mono hTα_ext_source
  have hImage_ext_compact : IsCompact ((extChartAt I α) '' Tα) :=
    hTα_compact.image_of_continuousOn hcont_ext
  exact hImage_ext_compact.image (toEuclidean (E := E)).continuous

lemma chartImagePOUTsupport_subset_target
    [T2Space M] [SigmaCompactSpace M] (α : M) :
    chartImagePOUTsupport (I := I) (M := M) α ⊆
      chartTargetEuclid (I := I) (M := M) α := by
  intro y hy
  unfold chartImagePOUTsupport at hy
  obtain ⟨z, ⟨x, hx_support, hxz⟩, hzy⟩ := hy
  have hx_chart : x ∈ (chartAt H α).source :=
    DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I M α hx_support
  have hx_ext : x ∈ (extChartAt I α).source := by
    rw [extChartAt_source]; exact hx_chart
  have hz_target : z ∈ (extChartAt I α).target := by
    rw [← hxz]; exact (extChartAt I α).map_source hx_ext
  exact ⟨z, hz_target, hzy⟩

lemma chartPushed_eq_zero_off_chartImagePOUTsupport
    [T2Space M] [SigmaCompactSpace M] (α : M) (u : M → ℝ) {y : EuclN}
    (hy_target : y ∈ chartTargetEuclid (I := I) (M := M) α)
    (hy_off : y ∉ chartImagePOUTsupport (I := I) (M := M) α) :
    chartPushed (I := I) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α u y = 0 :=
  chartPushed_support_subset_compact_in_target (I := I) (M := M) α u y
    hy_target hy_off

theorem exists_chartCutoff
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    (α : M) :
    ∃ (δ : ℝ) (η : EuclN → ℝ),
      0 < δ ∧
      Metric.cthickening δ (chartImagePOUTsupport (I := I) (M := M) α) ⊆
        chartTargetEuclid (I := I) (M := M) α ∧
      ContDiff ℝ (⊤ : ℕ∞) η ∧
      HasCompactSupport η ∧
      Set.range η ⊆ Set.Icc (0 : ℝ) 1 ∧
      (∀ y ∈ Metric.cthickening δ
        (chartImagePOUTsupport (I := I) (M := M) α), η y = 1) ∧
      tsupport η ⊆ chartTargetEuclid (I := I) (M := M) α := by
  exact DifferentialGeometry.Analysis.Sobolev.Euclidean.exists_smooth_cutoff_with_neighborhood
    (d := Module.finrank ℝ E)
    (chartImagePOUTsupport_isCompact (I := I) (M := M) α)
    (chartTargetEuclid_isOpen (I := I) (M := M) α)
    (chartImagePOUTsupport_subset_target (I := I) (M := M) α)

omit [FiniteDimensional ℝ E] in
lemma norm_le_one_of_range_Icc
    {η : EuclN → ℝ}
    (hη_range : Set.range η ⊆ Set.Icc (0 : ℝ) 1) (x : EuclN) :
    ‖η x‖ ≤ 1 := by
  have hx : η x ∈ Set.Icc (0 : ℝ) 1 :=
    hη_range (Set.mem_range_self x)
  have h1 : 0 ≤ η x := hx.1
  have h2 : η x ≤ 1 := hx.2
  rw [Real.norm_of_nonneg h1]
  exact h2

omit [FiniteDimensional ℝ E] in
lemma exists_grad_bound_of_compactSupport_smooth
    {η : EuclN → ℝ}
    (hη_smooth : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_compact : HasCompactSupport η) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : EuclN, ‖fderiv ℝ η x‖ ≤ C := by
  classical
  have h_ne_zero : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  have h_cont_fderiv : Continuous (fun x : EuclN => fderiv ℝ η x) :=
    hη_smooth.continuous_fderiv h_ne_zero
  have h_cont_norm : Continuous (fun x : EuclN => ‖fderiv ℝ η x‖) :=
    h_cont_fderiv.norm
  have h_zero_off : ∀ x : EuclN, x ∉ tsupport η → fderiv ℝ η x = 0 := by
    intro x hx
    have h_mem : (tsupport η)ᶜ ∈ 𝓝 x :=
      (isClosed_tsupport η).isOpen_compl.mem_nhds hx
    have h_eq : (η =ᶠ[𝓝 x] fun _ => (0 : ℝ)) :=
      Filter.eventuallyEq_of_mem h_mem
        (fun y hy => image_eq_zero_of_notMem_tsupport hy)
    rw [Filter.EventuallyEq.fderiv_eq h_eq]
    simp
  set K : Set EuclN := tsupport η with hK_def
  have hK_compact : IsCompact K := hη_compact
  have h_bdd : ∃ C : ℝ, ∀ x ∈ K, ‖fderiv ℝ η x‖ ≤ C := by
    by_cases hKn : K.Nonempty
    · obtain ⟨x₀, _hx₀K, hx₀_max⟩ :=
        hK_compact.exists_isMaxOn hKn h_cont_norm.continuousOn
      exact ⟨‖fderiv ℝ η x₀‖, fun x hx => hx₀_max hx⟩
    · refine ⟨0, ?_⟩
      intro x hx
      exact (hKn ⟨x, hx⟩).elim
  obtain ⟨C₀, hC₀⟩ := h_bdd
  refine ⟨max C₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro x
  by_cases hx : x ∈ K
  · exact (hC₀ x hx).trans (le_max_left _ _)
  · rw [h_zero_off x hx]
    simp only [norm_zero]
    exact le_trans zero_le_one (le_max_right _ _)

lemma chartCutoff_smul_chartPushed_eq_chartPushed
    [T2Space M] [SigmaCompactSpace M] (α : M) (u : M → ℝ)
    {δ : ℝ}
    {η : EuclN → ℝ}
    (hη_one : ∀ y ∈ Metric.cthickening δ
      (chartImagePOUTsupport (I := I) (M := M) α), η y = 1) :
    ∀ y ∈ chartTargetEuclid (I := I) (M := M) α,
      η y * chartPushed (I := I) (M := M)
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α u y =
        chartPushed (I := I) (M := M)
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α u y := by
  intro y hy
  by_cases hyKα : y ∈ chartImagePOUTsupport (I := I) (M := M) α
  · have hy_cthick : y ∈ Metric.cthickening δ
        (chartImagePOUTsupport (I := I) (M := M) α) :=
      Metric.self_subset_cthickening _ hyKα
    have hηy : η y = 1 := hη_one y hy_cthick
    rw [hηy]; ring
  · have hf_zero : chartPushed (I := I) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α u y = 0 :=
      chartPushed_eq_zero_off_chartImagePOUTsupport (I := I) (M := M)
        α u hy hyKα
    rw [hf_zero]; ring

lemma chartCutoff_smul_chartPushed_memWkp
    [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    {p : ℝ≥0∞} (hp_one : 1 ≤ p)
    {u : M → ℝ} (hu : MemWkpChart (I := I) (M := M) 1 p u) (α : M)
    {η : EuclN → ℝ}
    (hη_smooth : ContDiff ℝ (⊤ : ℕ∞) η)
    {C : ℝ}
    (hη_bound_zero : ∀ x ∈ chartTargetEuclid (I := I) (M := M) α, ‖η x‖ ≤ C)
    (hη_bound_one : ∀ x ∈ chartTargetEuclid (I := I) (M := M) α,
      ‖fderiv ℝ η x‖ ≤ C) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) 1 p
      (fun y => η y * chartPushed (I := I) (M := M)
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α u y)
      (chartTargetEuclid (I := I) (M := M) α) := by
  have hu_α := hu α
  refine DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.smul_smooth_bounded
    (d := Module.finrank ℝ E) 1 hp_one
    (chartTargetEuclid_isOpen (I := I) (M := M) α)
    hη_smooth (C := C) ?_ hu_α
  intro j hj x hx
  interval_cases j
  · rw [norm_iteratedFDeriv_zero]
    exact hη_bound_zero x hx
  · rw [norm_iteratedFDeriv_one]
    exact hη_bound_one x hx

theorem exists_smooth_strong_support_approx
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ (⊤ : ℝ≥0∞))
    {u : M → ℝ} (hu : MemWkpChart (I := I) (M := M) 1 p u)
    (α : M) (ε_per : ℝ) (hε_per : 0 < ε_per) :
    ∃ (χ : EuclN → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) χ ∧
      HasCompactSupport χ ∧
      tsupport χ ⊆ chartTargetEuclid (I := I) (M := M) α ∧
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) 1 p
        (fun y =>
          chartPushed (I := I) (M := M)
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α u y -
            χ y)
        (chartTargetEuclid (I := I) (M := M) α) ≤
        ENNReal.ofReal ε_per := by
  classical
  obtain ⟨δ, η, hδ_pos, _hδ_subset, hη_smooth, hη_compact, hη_range, hη_one,
    hη_support⟩ :=
    exists_chartCutoff (I := I) (M := M) α
  have hη_norm_one : ∀ x : EuclN, ‖η x‖ ≤ 1 :=
    norm_le_one_of_range_Icc hη_range
  obtain ⟨Cη, _hCη_pos, hCη_grad⟩ :=
    exists_grad_bound_of_compactSupport_smooth hη_smooth hη_compact
  set C : ℝ := max Cη 1 with hC_def
  have hη_norm_C : ∀ x ∈ chartTargetEuclid (I := I) (M := M) α, ‖η x‖ ≤ C :=
    fun x _ => (hη_norm_one x).trans (le_max_right _ _)
  have hη_grad_C : ∀ x ∈ chartTargetEuclid (I := I) (M := M) α,
      ‖fderiv ℝ η x‖ ≤ C := fun x _ => (hCη_grad x).trans (le_max_left _ _)
  set ρ_α := DifferentialGeometry.Integral.Measure.chartAtlasPOU I M with hρα_def
  set f_orig : EuclN → ℝ :=
    chartPushed (I := I) (M := M) ρ_α α u with hf_orig_def
  set f : EuclN → ℝ := fun y => η y * f_orig y with hf_def
  have hf_mem_W1p :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) 1 p f
        (chartTargetEuclid (I := I) (M := M) α) :=
    chartCutoff_smul_chartPushed_memWkp (I := I) (M := M) hp_one hu α
      hη_smooth hη_norm_C hη_grad_C
  have hf_support_subset : tsupport f ⊆ tsupport η :=
    tsupport_smul_subset_left η f_orig
  have hf_compact : HasCompactSupport f :=
    HasCompactSupport.intro hη_compact (fun y hy => by
      change η y * f_orig y = 0
      have hy_off : y ∉ tsupport η := hy
      rw [image_eq_zero_of_notMem_tsupport hy_off]
      ring)
  have hf_support_target : tsupport f ⊆ chartTargetEuclid (I := I) (M := M) α :=
    hf_support_subset.trans hη_support
  have hf_eq_forig_on_target : ∀ y ∈ chartTargetEuclid (I := I) (M := M) α,
      f y = f_orig y :=
    chartCutoff_smul_chartPushed_eq_chartPushed (I := I) (M := M) α u
      hη_one
  obtain ⟨χ, hχ_smooth, hχ_compact, hχ_support, hχ_close⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.exists_smooth_compactSupport_approx
      (d := Module.finrank ℝ E)
      (chartTargetEuclid_isOpen (I := I) (M := M) α)
      1 p hp_one hp_top
      hf_mem_W1p hf_compact hf_support_target
      ε_per hε_per
  refine ⟨χ, hχ_smooth, hχ_compact, hχ_support, ?_⟩
  have h_target_meas : MeasurableSet (chartTargetEuclid (I := I) (M := M) α) :=
    (chartTargetEuclid_isOpen (I := I) (M := M) α).measurableSet
  have h_diff_eq : (fun y => f_orig y - χ y) =ᵐ[volume.restrict
      (chartTargetEuclid (I := I) (M := M) α)] (fun y => f y - χ y) := by
    refine (ae_restrict_iff' h_target_meas).mpr ?_
    refine Filter.Eventually.of_forall ?_
    intro y hy
    have h_eq := hf_eq_forig_on_target y hy
    change f_orig y - χ y = f y - χ y
    rw [h_eq]
  have h_norm_eq : DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
      (d := Module.finrank ℝ E) 1 p
      (fun y => f_orig y - χ y) (chartTargetEuclid (I := I) (M := M) α) =
    DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
      (d := Module.finrank ℝ E) 1 p
      (fun y => f y - χ y) (chartTargetEuclid (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_congr_ae
      (d := Module.finrank ℝ E) hp_one
      (chartTargetEuclid_isOpen (I := I) (M := M) α)
      h_diff_eq
  change DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
      (d := Module.finrank ℝ E) 1 p
      (fun y => f_orig y - χ y) (chartTargetEuclid (I := I) (M := M) α) ≤
    ENNReal.ofReal ε_per
  rw [h_norm_eq]
  exact hχ_close

end Chart
end Sobolev
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Approximation/Density/Smooth.lean ======
