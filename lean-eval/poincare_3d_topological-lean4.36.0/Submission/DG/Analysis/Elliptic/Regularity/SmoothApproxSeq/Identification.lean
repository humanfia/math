-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Sobolev/Approximation/Density/HigherOrder.lean, DifferentialGeometry/Analysis/Elliptic/Regularity/FChartResidual/MemW1pResidual.lean, DifferentialGeometry/Analysis/Elliptic/Regularity/FChartResidual/DensityIdentification.lean, DifferentialGeometry/Analysis/Elliptic/Regularity/SmoothApproxSeq/H1ComplTendsto.lean, DifferentialGeometry/Analysis/Elliptic/Regularity/SmoothApproxSeq/Identification.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Sobolev.Manifold.Morrey.Basic
import Submission.DG.Analysis.Sobolev.Chart.CrossChartBounds.CrossChartBoundStrictMemWkpHigherOrder
import Submission.DG.Analysis.Sobolev.Euclidean.Multiplication.MultiplyQuantK
import Submission.DG.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity.BilinearH1ComplResidual
import Submission.DG.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity.BilinearH1ComplFromDomainPow
import Submission.DG.Analysis.Elliptic.Regularity.LaplacianDomain.Chart.VariationalData
import Submission.DG.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity.BilinearH1ComplFromDomainPow2
import Submission.DG.Analysis.Sobolev.Manifold.Rellich.Compactness
import Submission.DG.Analysis.Sobolev.Manifold.Morrey.HigherOrder
import Submission.DG.Analysis.Elliptic.Regularity.Iterated.Defs
import Submission.DG.Analysis.Elliptic.Operator.VariationalLaplacian
import Submission.DG.Analysis.Sobolev.Intrinsic.Equivalence.NormEquivalence

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Approximation/Density/HigherOrder.lean ======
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

private lemma chartCutoff_smul_chartPushed_memWkp_k
    [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    (k : ℕ) {p : ℝ≥0∞} (hp_one : 1 ≤ p)
    {u : M → ℝ} (hu : MemWkpChart (I := I) (M := M) k p u) (α : M)
    {η : EuclN → ℝ}
    (hη_smooth : ContDiff ℝ (⊤ : ℕ∞) η)
    {C : ℝ}
    (hη_bound : ∀ j ≤ k, ∀ x ∈ chartTargetEuclid (I := I) (M := M) α,
      ‖iteratedFDeriv ℝ j η x‖ ≤ C) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) k p
      (fun y => η y * chartPushed (I := I) (M := M)
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α u y)
      (chartTargetEuclid (I := I) (M := M) α) := by
  have hu_α := hu α
  exact DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.smul_smooth_bounded
    (d := Module.finrank ℝ E) k hp_one
    (chartTargetEuclid_isOpen (I := I) (M := M) α)
    hη_smooth (C := C) hη_bound hu_α

private theorem exists_smooth_strong_support_approx_k
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    (k : ℕ) {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ (⊤ : ℝ≥0∞))
    {u : M → ℝ} (hu : MemWkpChart (I := I) (M := M) k p u)
    (α : M) (ε_per : ℝ) (hε_per : 0 < ε_per) :
    ∃ (χ : EuclN → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) χ ∧
      HasCompactSupport χ ∧
      tsupport χ ⊆ chartTargetEuclid (I := I) (M := M) α ∧
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) k p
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
  obtain ⟨C, hC_nn, hC_bound⟩ :=
    Analysis.Sobolev.Euclidean.exists_uniform_iteratedFDeriv_bound_of_smooth_compactSupport
      hη_smooth hη_compact k
  set ρ_α := DifferentialGeometry.Integral.Measure.chartAtlasPOU I M with hρα_def
  set f_orig : EuclN → ℝ :=
    chartPushed (I := I) (M := M) ρ_α α u with hf_orig_def
  set f : EuclN → ℝ := fun y => η y * f_orig y with hf_def
  have hη_bound_global : ∀ j ≤ k, ∀ x ∈ chartTargetEuclid (I := I) (M := M) α,
      ‖iteratedFDeriv ℝ j η x‖ ≤ C := fun j hj x _ => hC_bound x j hj
  have hf_mem_Wkp :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) k p f
        (chartTargetEuclid (I := I) (M := M) α) :=
    chartCutoff_smul_chartPushed_memWkp_k (I := I) (M := M) k hp_one hu α
      hη_smooth hη_bound_global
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
      k p hp_one hp_top
      hf_mem_Wkp hf_compact hf_support_target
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
      (d := Module.finrank ℝ E) k p
      (fun y => f_orig y - χ y) (chartTargetEuclid (I := I) (M := M) α) =
    DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
      (d := Module.finrank ℝ E) k p
      (fun y => f y - χ y) (chartTargetEuclid (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_congr_ae
      (d := Module.finrank ℝ E) hp_one
      (chartTargetEuclid_isOpen (I := I) (M := M) α)
      h_diff_eq
  change DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
      (d := Module.finrank ℝ E) k p
      (fun y => f_orig y - χ y) (chartTargetEuclid (I := I) (M := M) α) ≤
    ENNReal.ofReal ε_per
  rw [h_norm_eq]
  exact hχ_close

private lemma tightenedChartPushed_memWkp_k
    [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    (k : ℕ) {p : ℝ≥0∞} (hp_one : 1 ≤ p)
    {u : M → ℝ} (hu : MemWkpChart (I := I) (M := M) k p u) (α : M)
    {η_M : M → ℝ}
    (hη_M_smooth : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ η_M)
    (hη_M_compact : HasCompactSupport η_M)
    (hη_M_support_chart : tsupport η_M ⊆ (chartAt H α).source) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) k p
      (tightenedChartPushed (I := I) (M := M) α η_M u)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  set ηE : EuclN → ℝ := chartCutoffEuclidean (I := I) (M := M) α η_M with hηE_def
  have hηE_smooth : ContDiff ℝ (⊤ : ℕ∞) ηE :=
    contDiff_etaEuclid (I := I) (M := M) α η_M hη_M_smooth hη_M_compact hη_M_support_chart
  have hηE_compact : HasCompactSupport ηE :=
    hasCompactSupport_etaEuclid (I := I) (M := M) α η_M hη_M_compact hη_M_support_chart
  obtain ⟨C, hC_nn, hC_bound⟩ :=
    Analysis.Sobolev.Euclidean.exists_uniform_iteratedFDeriv_bound_of_smooth_compactSupport
      hηE_smooth hηE_compact k
  have hC_target : ∀ j ≤ k, ∀ y ∈ chartTargetEuclid (I := I) (M := M) α,
      ‖iteratedFDeriv ℝ j ηE y‖ ≤ C := fun j hj y _ => hC_bound y j hj
  exact chartCutoff_smul_chartPushed_memWkp_k (I := I) (M := M) k hp_one hu α
    hηE_smooth hC_target

private lemma wkpNorm_tightenedChartPushed_sub_eq_k
    [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    (k : ℕ) {p : ℝ≥0∞} (hp_one : 1 ≤ p)
    (α : M) {η_M : M → ℝ}
    (hη_one_on_tsupport :
      ∀ x ∈ tsupport ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
        : C^∞⟮I, M; ℝ⟯) : M → ℝ), η_M x = 1)
    (u : M → ℝ) (χ : EuclN → ℝ) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
      (d := Module.finrank ℝ E) k p
      (fun y => tightenedChartPushed (I := I) (M := M) α η_M u y - χ y)
      (chartTargetEuclid (I := I) (M := M) α) =
    DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
      (d := Module.finrank ℝ E) k p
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

private theorem MemWkp_of_cross_chart_pushforward_k
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    [NeZero (Module.finrank ℝ E)]
    (γ α : M) {K_α : Set M} (hK_compact : IsCompact K_α)
    (hK_α_in_α : K_α ⊆ (chartAt H α).source)
    (k : ℕ) {v : EuclN → ℝ} {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ (⊤ : ℝ≥0∞))
    (hv : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) k p v
        (chartTargetEuclid (I := I) (M := M) α))
    (hv_support : tsupport v ⊆
      (fun x : M => (toEuclidean (E := E)) (extChartAt I α x)) '' K_α) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) k p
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
      hKM_compact hKM_in_γ hKM_in_α k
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
      rw [hΦ_eq_KM x hxK]; simpa using hxz
    · rintro ⟨y, ⟨x, hxK, hxy⟩, hyz⟩
      refine ⟨x, hxK, ?_⟩
      rw [← hyz, ← hxy, hΦ_eq_KM x hxK]
  have hKEα_in_Ωαγ : K_E_α ⊆ Ω_αγ := by
    rw [hKEα_eq_Φ_image]
    intro z hz
    rcases hz with ⟨y, hy, hyz⟩
    have hy_in_Ωγα : y ∈ Ω_γα := hKM_image_in_Ωγα hy
    rw [← hyz]; exact Φ.bijOn.mapsTo hy_in_Ωγα
  set Uγ : Set EuclN := Ω_γα ∩ chartTargetEuclid (I := I) (M := M) γ with hUγ_def
  have hUγ_open : IsOpen Uγ :=
    hΩγα_open.inter (chartTargetEuclid_isOpen (I := I) (M := M) γ)
  have hKEγ_in_Uγ : K_E_γ ⊆ Uγ :=
    Set.subset_inter hKM_image_in_Ωγα hKEγ_subset_target
  obtain ⟨_δ_γ, η_γ_local, _hδ_γ_pos, _hδγ_subset, hη_γ_local_smooth, hη_γ_local_compact,
    hη_γ_local_range, hη_γ_local_one, hη_γ_local_support⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.exists_smooth_cutoff_with_neighborhood
      (d := Module.finrank ℝ E) hKEγ_compact hUγ_open hKEγ_in_Uγ
  have hη_γ_local_support_Ωγα : tsupport η_γ_local ⊆ Ω_γα :=
    fun y hy => (hη_γ_local_support hy).1
  have hη_γ_local_support_target : tsupport η_γ_local ⊆ chartTargetEuclid (I := I) (M := M) γ :=
    fun y hy => (hη_γ_local_support hy).2
  set Uα : Set EuclN := Ω_αγ ∩ chartTargetEuclid (I := I) (M := M) α with hUα_def
  have hUα_open : IsOpen Uα :=
    hΩαγ_open.inter (chartTargetEuclid_isOpen (I := I) (M := M) α)
  have hKEα_in_Uα : K_E_α ⊆ Uα :=
    Set.subset_inter hKEα_in_Ωαγ hKEα_subset_target
  obtain ⟨_δ_α, η_α_local, _hδα_pos, _hδα_subset, hη_α_local_smooth, hη_α_local_compact,
    hη_α_local_range, hη_α_local_one, hη_α_local_support⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.exists_smooth_cutoff_with_neighborhood
      (d := Module.finrank ℝ E) hKEα_compact hUα_open hKEα_in_Uα
  have hη_α_local_support_Ωαγ : tsupport η_α_local ⊆ Ω_αγ :=
    fun y hy => (hη_α_local_support hy).1
  set ργE : EuclN → ℝ := chartCutoffEuclidean (I := I) (M := M) γ ρ_γ_M with hργE_def
  have hργE_smooth : ContDiff ℝ (⊤ : ℕ∞) ργE :=
    contDiff_etaEuclid (I := I) (M := M) γ ρ_γ_M hρ_γ_M_smooth hρ_γ_M_compact
      hρ_γ_M_support_in_chart
  have hργE_compact : HasCompactSupport ργE :=
    hasCompactSupport_etaEuclid (I := I) (M := M) γ ρ_γ_M hρ_γ_M_compact
      hρ_γ_M_support_in_chart
  set η_combined : EuclN → ℝ := fun y => η_γ_local y * ργE y with hη_combined_def
  have hη_combined_smooth : ContDiff ℝ (⊤ : ℕ∞) η_combined :=
    hη_γ_local_smooth.mul hργE_smooth
  have hη_combined_compact : HasCompactSupport η_combined := by
    refine hη_γ_local_compact.of_isClosed_subset (isClosed_tsupport _) ?_
    refine closure_mono ?_
    intro y hy
    simp only [hη_combined_def, Function.mem_support, ne_eq] at hy
    have hη_ne : η_γ_local y ≠ 0 := by intro h0; apply hy; rw [h0]; ring
    exact Function.mem_support.mpr hη_ne
  have hη_combined_support_Ωγα : tsupport η_combined ⊆ Ω_γα := by
    refine Set.Subset.trans ?_ hη_γ_local_support_Ωγα
    refine closure_mono ?_
    intro y hy
    simp only [hη_combined_def, Function.mem_support, ne_eq] at hy
    have hη_ne : η_γ_local y ≠ 0 := by intro h0; apply hy; rw [h0]; ring
    exact Function.mem_support.mpr hη_ne
  obtain ⟨C_combined, hC_combined_nn, hC_combined_bound⟩ :=
    Analysis.Sobolev.Euclidean.exists_uniform_iteratedFDeriv_bound_of_smooth_compactSupport
      hη_combined_smooth hη_combined_compact k
  obtain ⟨C_α, hC_α_nn, hC_α_bound⟩ :=
    Analysis.Sobolev.Euclidean.exists_uniform_iteratedFDeriv_bound_of_smooth_compactSupport
      hη_α_local_smooth hη_α_local_compact k
  have hη_α_local_iter_bound :
      ∀ j ≤ k, ∀ x ∈ chartTargetEuclid (I := I) (M := M) α,
        ‖iteratedFDeriv ℝ j η_α_local x‖ ≤ C_α :=
    fun j hj x _ => hC_α_bound x j hj
  have hη_combined_iter_bound :
      ∀ j ≤ k, ∀ x ∈ Ω_γα, ‖iteratedFDeriv ℝ j η_combined x‖ ≤ C_combined :=
    fun j hj x _ => hC_combined_bound x j hj
  set χ_local : EuclN → ℝ := fun y => η_α_local y * v y with hχ_local_def
  have hχ_local_mem_target : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) k p χ_local (chartTargetEuclid (I := I) (M := M) α) := by
    have : (fun y => η_α_local y * v y) = χ_local := rfl
    rw [← this]
    exact DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.smul_smooth_bounded
      (d := Module.finrank ℝ E) k hp_one (chartTargetEuclid_isOpen (I := I) (M := M) α)
      hη_α_local_smooth hη_α_local_iter_bound hv
  have hχ_local_support : tsupport χ_local ⊆ Ω_αγ := by
    refine Set.Subset.trans ?_ hη_α_local_support_Ωαγ
    refine closure_mono ?_
    intro y hy
    simp only [hχ_local_def, Function.mem_support, ne_eq] at hy
    have hη_ne : η_α_local y ≠ 0 := by intro h0; apply hy; rw [h0]; ring
    exact Function.mem_support.mpr hη_ne
  have hχ_local_compact : HasCompactSupport χ_local := by
    have h_sub_tsupp : tsupport χ_local ⊆ tsupport η_α_local := by
      refine closure_mono ?_
      intro y hy
      have hy' : χ_local y ≠ 0 := by simpa [Function.mem_support] using hy
      have hη_ne : η_α_local y ≠ 0 := by intro h0; apply hy'; simp [hχ_local_def, h0]
      simpa [Function.mem_support]
    exact hη_α_local_compact.of_isClosed_subset (isClosed_tsupport _) h_sub_tsupp
  obtain ⟨hχ_local_mem_Ωαγ, _⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_eq_of_tsupport_subset
      (d := Module.finrank ℝ E) k hp_one (chartTargetEuclid_isOpen (I := I) (M := M) α)
      hΩαγ_open hΩαγ_subset_target hχ_local_mem_target hχ_local_support
  have hχ_local_comp_mem : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) k p (fun y => χ_local (Φ.toFun y)) Ω_γα :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.comp_smoothDiffeoBoundedAtOrder
      (d := Module.finrank ℝ E) k (le_refl k) hp_one hp_top hΩγα_open hΩαγ_open Φ
      hχ_local_mem_Ωαγ hχ_local_compact hχ_local_support
  set ψ : EuclN → ℝ := fun y => η_combined y * χ_local (Φ.toFun y) with hψ_def
  have hψ_mem_Ωγα : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) k p ψ Ω_γα :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.smul_smooth_bounded
      (d := Module.finrank ℝ E) k hp_one hΩγα_open hη_combined_smooth
      hη_combined_iter_bound hχ_local_comp_mem
  have hψ_support_Ωγα : tsupport ψ ⊆ Ω_γα := by
    refine Set.Subset.trans ?_ hη_combined_support_Ωγα
    refine closure_mono ?_
    intro y hy
    simp only [hψ_def, Function.mem_support, ne_eq] at hy
    have hη_ne : η_combined y ≠ 0 := by intro h0; apply hy; rw [h0]; ring
    exact Function.mem_support.mpr hη_ne
  have hψ_compact : HasCompactSupport ψ :=
    hη_combined_compact.of_isClosed_subset (isClosed_tsupport _) (by
      refine closure_mono ?_
      intro y hy
      simp only [hψ_def, Function.mem_support, ne_eq] at hy
      have hη_ne : η_combined y ≠ 0 := by intro h0; apply hy; rw [h0]; ring
      exact Function.mem_support.mpr hη_ne)
  have hψ_mem_target : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) k p ψ (chartTargetEuclid (I := I) (M := M) γ) :=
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
          exact subset_tsupport _ (by simpa [Function.mem_support] using h_ne_zero)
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
                rw [extChartAt_source (I := I)]; exact hK_α_in_α hx_Kα
              have hz_ext_source : z ∈ (extChartAt I α).source := by
                rw [extChartAt_source (I := I)]; exact hz_α_source
              have h_ext_eq : extChartAt I α x = extChartAt I α z := h_toEucl_inj hx_eq
              have h_x_eq_z : x = z :=
                (extChartAt I α).injOn hx_source hz_ext_source h_ext_eq
              rw [h_x_eq_z] at hx_Kα
              exact hz_not_Kα hx_Kα
            exact image_eq_zero_of_notMem_tsupport h_outside
          · exact chartPullback_apply_of_notMem (I := I) (M := M) α v hz_α_source
        simp [hη_γ_local_y_zero, h_cp_zero]
  exact (DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp_congr_ae
    (d := Module.finrank ℝ E) hp_one
    (chartTargetEuclid_isOpen (I := I) (M := M) γ) h_ae_eq).mpr hψ_mem_target

theorem contMDiff_dense_in_WkpChart_k
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    [NeZero (Module.finrank ℝ E)]
    (k : ℕ) {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ (⊤ : ℝ≥0∞))
    {u : M → ℝ} (hu : MemWkpChart (I := I) (M := M) k p u)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ v ∧
      wkpNormChart (I := I) (M := M) k p (fun x => u x - v x) ≤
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
            (d := Module.finrank ℝ E) k p v
            (chartTargetEuclid (I := I) (M := M) (α : M)) →
        tsupport v ⊆
          (fun x : M => (toEuclidean (E := E)) (extChartAt I (α : M) x)) '' K_α α →
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) k p
          (chartPushed (I := I) (M := M)
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) (γ : M)
            (chartPullback I (α : M) v))
          (chartTargetEuclid (I := I) (M := M) (γ : M)) ≤
          ENNReal.ofReal K *
            DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
              (d := Module.finrank ℝ E) k p v
              (chartTargetEuclid (I := I) (M := M) (α : M)) := fun γ α =>
    cross_chart_bound_strict_strong_memWkp_k (I := I) (M := M) k hp_one hp_top
      (γ : M) (α : M) (hK_compact α) (hK_chart α)
  let K_pair : S → S → ℝ := fun γ α => (h_per_pair γ α).choose
  have hK_pair_pos : ∀ γ α : S, 0 < K_pair γ α := fun γ α =>
    (h_per_pair γ α).choose_spec.1
  have hK_pair_bound : ∀ γ α : S, ∀ {v : EuclN → ℝ},
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
          (d := Module.finrank ℝ E) k p v
          (chartTargetEuclid (I := I) (M := M) (α : M)) →
      tsupport v ⊆
        (fun x : M => (toEuclidean (E := E)) (extChartAt I (α : M) x)) '' K_α α →
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) k p
        (chartPushed (I := I) (M := M)
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) (γ : M)
          (chartPullback I (α : M) v))
        (chartTargetEuclid (I := I) (M := M) (γ : M)) ≤
        ENNReal.ofReal (K_pair γ α) *
          DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
            (d := Module.finrank ℝ E) k p v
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
        (d := Module.finrank ℝ E) k p
        (fun y => chartPushed (I := I) (M := M)
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) (α : M) u y - χ y)
        (chartTargetEuclid (I := I) (M := M) (α : M)) ≤
        ENNReal.ofReal ε_per := by
    intro α
    set ηE : EuclN → ℝ := chartCutoffEuclidean (I := I) (M := M) (α : M) (η_M α) with hηE_def
    have hηE_smooth : ContDiff ℝ (⊤ : ℕ∞) ηE :=
      contDiff_etaEuclid (I := I) (M := M) (α : M) (η_M α) (hη_smooth α)
        (hη_M_compact α) (hη_M_support_chart α)
    have hηE_compact : HasCompactSupport ηE :=
      hasCompactSupport_etaEuclid (I := I) (M := M) (α : M) (η_M α)
        (hη_M_compact α) (hη_M_support_chart α)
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
    obtain ⟨C, hC_nn, hC_bound⟩ :=
      Analysis.Sobolev.Euclidean.exists_uniform_iteratedFDeriv_bound_of_smooth_compactSupport
        hηE_smooth hηE_compact k
    set Ωα : Set EuclN := chartTargetEuclid (I := I) (M := M) (α : M) with hΩα_def
    have hΩα_open : IsOpen Ωα := chartTargetEuclid_isOpen (I := I) (M := M) (α : M)
    have hηE_iter_bound : ∀ j ≤ k, ∀ y ∈ Ωα, ‖iteratedFDeriv ℝ j ηE y‖ ≤ C :=
      fun j hj y _ => hC_bound y j hj
    obtain ⟨K_leib, hK_leib_pos, hK_leib_bound⟩ :=
      DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_smul_smooth_bounded_le
        k hp_one hp_top hΩα_open hηE_smooth hC_nn hηE_iter_bound
    set ε_inner : ℝ := ε_per / (K_leib + 1) with hε_inner_def
    have hε_inner_pos : 0 < ε_inner := by
      apply div_pos hε_per_pos; linarith
    obtain ⟨ψ, hψ_smooth, hψ_compact, hψ_support, hψ_close⟩ :=
      exists_smooth_strong_support_approx_k (I := I) (M := M) k hp_one hp_top hu (α : M)
        ε_inner hε_inner_pos
    set χ : EuclN → ℝ := fun y => ηE y * ψ y with hχ_def
    have hχ_smooth : ContDiff ℝ (⊤ : ℕ∞) χ := hηE_smooth.mul hψ_smooth
    have hχ_support_in : tsupport χ ⊆ tsupport ηE := by
      change tsupport (fun y => ηE y * ψ y) ⊆ tsupport ηE
      refine closure_mono ?_
      intro y hy
      simp only [Function.mem_support, ne_eq] at hy
      have hηE_ne : ηE y ≠ 0 := by intro h0; apply hy; rw [h0]; ring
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
      intro y hy; exact h_decomp y hy
    have h_norm_eq :
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) k p (fun y => f y - χ y) Ωα =
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) k p (fun y => ηE y * (f y - ψ y)) Ωα :=
      DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_congr_ae
        (d := Module.finrank ℝ E) hp_one hΩα_open h_diff_eq
    have hf_mem :
        DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
          (d := Module.finrank ℝ E) k p f Ωα := hu (α : M)
    have hψ_mem :
        DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
          (d := Module.finrank ℝ E) k p ψ Ωα :=
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp_of_smooth_compactSupport
        (d := Module.finrank ℝ E) hΩα_open hψ_smooth hψ_compact hψ_support hp_one k
    have hfψ_mem :
        DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
          (d := Module.finrank ℝ E) k p (fun y => f y - ψ y) Ωα :=
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.sub
        (d := Module.finrank ℝ E) hp_one hΩα_open hf_mem hψ_mem
    have h_leib_bound :
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) k p (fun y => ηE y * (f y - ψ y)) Ωα ≤
        ENNReal.ofReal K_leib *
          DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
            (d := Module.finrank ℝ E) k p (fun y => f y - ψ y) Ωα :=
      hK_leib_bound hfψ_mem
    rw [h_norm_eq]
    refine h_leib_bound.trans ?_
    have h_step : ENNReal.ofReal K_leib *
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) k p (fun y => f y - ψ y) Ωα ≤
        ENNReal.ofReal K_leib * ENNReal.ofReal ε_inner :=
      mul_le_mul_of_nonneg_left hψ_close (by simp : (0 : ℝ≥0∞) ≤ ENNReal.ofReal K_leib)
    refine h_step.trans ?_
    have hK_leib_nn : 0 ≤ K_leib := hK_leib_pos.le
    have hε_inner_nn : 0 ≤ ε_inner := hε_inner_pos.le
    rw [← ENNReal.ofReal_mul hK_leib_nn]
    apply ENNReal.ofReal_le_ofReal
    rw [hε_inner_def, mul_div_assoc']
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
        (d := Module.finrank ℝ E) k p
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
  rw [wkpNormChart_eq_finset_sum (I := I) (M := M) k hp_one (fun x => u x - v x)]
  have h_per_gamma : ∀ (γ : M), (hγS : γ ∈ S) →
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) k p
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
          (d := Module.finrank ℝ E) k p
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
          (d := Module.finrank ℝ E) k p f_α
          (chartTargetEuclid (I := I) (M := M) (α : M)) :=
        tightenedChartPushed_memWkp_k (I := I) (M := M) k hp_one hu (α : M)
          (hη_smooth α) (hη_M_compact α) (hη_M_support_chart α)
      have hχ_α_mem : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
          (d := Module.finrank ℝ E) k p (χ α)
          (chartTargetEuclid (I := I) (M := M) (α : M)) :=
        DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp_of_smooth_compactSupport
          (d := Module.finrank ℝ E)
          (chartTargetEuclid_isOpen (I := I) (M := M) (α : M))
          (hχ_smooth α) (hχ_compact α) (hχ_support_target α) hp_one k
      have h_diff_mem : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
          (d := Module.finrank ℝ E) k p (fun y => f_α y - χ α y)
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
            (d := Module.finrank ℝ E) k p
            (fun y => f_α y - χ α y)
            (chartTargetEuclid (I := I) (M := M) (α : M)) ≤
          ENNReal.ofReal ε_per := by
        rw [hf_α_def]
        rw [wkpNorm_tightenedChartPushed_sub_eq_k (I := I) (M := M) k hp_one (α : M)
          (hη_one_on_tsupport α) u (χ α)]
        exact hχ_close α
      refine h_bd.trans ?_
      exact mul_le_mul_of_nonneg_left h_diff_close (zero_le)
    have h_summand_mem : ∀ α ∈ S.attach,
        DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
          (d := Module.finrank ℝ E) k p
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
          (d := Module.finrank ℝ E) k p f_α
          (chartTargetEuclid (I := I) (M := M) (α : M)) :=
        tightenedChartPushed_memWkp_k (I := I) (M := M) k hp_one hu (α : M)
          (hη_smooth α) (hη_M_compact α) (hη_M_support_chart α)
      have hχ_α_mem : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
          (d := Module.finrank ℝ E) k p (χ α)
          (chartTargetEuclid (I := I) (M := M) (α : M)) :=
        DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp_of_smooth_compactSupport
          (d := Module.finrank ℝ E)
          (chartTargetEuclid_isOpen (I := I) (M := M) (α : M))
          (hχ_smooth α) (hχ_compact α) (hχ_support_target α) hp_one k
      have h_diff_mem : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
          (d := Module.finrank ℝ E) k p (fun y => f_α y - χ α y)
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
          (d := Module.finrank ℝ E) k p
          (chartPushed (I := I) (M := M)
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) γ
            (chartPullback I (α : M) (fun y => f_α y - χ α y)))
          (chartTargetEuclid (I := I) (M := M) γ) :=
        MemWkp_of_cross_chart_pushforward_k (I := I) (M := M) γ (α : M)
          (hK_compact α) (hK_chart α) k hp_one hp_top h_diff_mem h_diff_support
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
        (d := Module.finrank ℝ E) k p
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
            (d := Module.finrank ℝ E) k p (F α') Ωγ := by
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
              (d := Module.finrank ℝ E) k p (F α) Ωγ :=
            hF_mem α (Finset.mem_attach _ _)
          have h_mem_sum : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
              (d := Module.finrank ℝ E) k p (fun y => ∑ α' ∈ T, F α' y) Ωγ := by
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
      (d := Module.finrank ℝ E) k p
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
          rw [hK_total_def]; ring_nf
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
-- ====== end DifferentialGeometry/Analysis/Sobolev/Approximation/Density/HigherOrder.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Regularity/FChartResidual/MemW1pResidual.lean ======
section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace MemW1pFChartResidual

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
  hiding chartTargetEuclid chartTargetEuclid_isOpen
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl
open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainChartData
open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainSmoothMul
open DifferentialGeometry.Analysis.Laplacian.GradInnerLpIdentity
open DifferentialGeometry.Analysis.Laplacian.ResidualLpDecomposition
open DifferentialGeometry.Analysis.Laplacian.DiffChartBilinearH1Compl
open DifferentialGeometry.Analysis.Laplacian.DiffChartBilinearH1ComplResidual
open DifferentialGeometry.Analysis.Sobolev.Chart

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private noncomputable def preimageFun
    (g : SmoothRiemannianMetric I M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) : M → ℝ :=
  fun x =>
    ((laplacianDomain.preimage (I := I) (M := M) g
        ⟨u_h, laplacianDomainPow_succ_subset_laplacianDomain
          (I := I) (M := M) g 1 hu_h⟩ :
      Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x

private noncomputable def preimageSmoothMulH1ComplFun
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) : M → ℝ :=
  fun x =>
    ((laplacianDomain.preimage (I := I) (M := M) g
        ⟨smoothMulH1Compl (I := I) (M := M) g
            (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) u_h,
          smoothMulH1Compl_mem_laplacianDomain (I := I) (M := M) g
            (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
            (laplacianDomainPow_succ_subset_laplacianDomain
              (I := I) (M := M) g 1 hu_h)⟩ :
      Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x

private noncomputable def rhoAlphaFun (α : M) : M → ℝ :=
  fun x => (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x

private lemma memW1p_chartPushedRaw_rhoAlpha_mul_preimage
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) :
    DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
      (chartPushedRaw (I := I) (M := M) α
        (fun x : M => rhoAlphaFun (I := I) (M := M) α x *
          preimageFun (I := I) (M := M) g hu_h x))
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have h_preimage_h2 : MemWkpChart (I := I) (M := M) 2 2
      (preimageFun (I := I) (M := M) g hu_h) := by
    unfold preimageFun
    exact (laplacianDomainPow_two_h2_plus_rhs_h2 (I := I) (M := M) g hu_h).2.1
  have h_preimage_h1 : MemWkpChart (I := I) (M := M) 1 2
      (preimageFun (I := I) (M := M) g hu_h) := by
    intro β
    have h_β := h_preimage_h2 β
    exact DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.le_of_le
      (k := 1) (k' := 2) (by norm_num : 1 ≤ 2) h_β
  have h_bridge :=
    DifferentialGeometry.Analysis.Sobolev.Chart.memW1p_chartPushedRaw_pou_mul_of_memWkpChart
      (I := I) (M := M) (p := 2) (u := preimageFun (I := I) (M := M) g hu_h)
      h_preimage_h1 α
  simpa only [rhoAlphaFun] using h_bridge

private lemma memW1p_chartPushedRaw_rhoAlpha_mul_preimage_smoothMulH1Compl
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (h_mem : smoothMulH1Compl (I := I) (M := M) g
        (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) u_h ∈
      laplacianDomainPow (I := I) (M := M) g 2) :
    DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
      (chartPushedRaw (I := I) (M := M) α
        (fun x : M => rhoAlphaFun (I := I) (M := M) α x *
          preimageSmoothMulH1ComplFun (I := I) (M := M) g α hu_h x))
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have h_mem_dom : smoothMulH1Compl (I := I) (M := M) g
      (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) u_h ∈
        laplacianDomain (I := I) (M := M) g :=
    laplacianDomainPow_succ_subset_laplacianDomain (I := I) (M := M) g 1 h_mem
  have h_smHC_h2 : MemWkpChart (I := I) (M := M) 2 2
      (preimageSmoothMulH1ComplFun (I := I) (M := M) g α hu_h) := by
    have h := (laplacianDomainPow_two_h2_plus_rhs_h2
      (I := I) (M := M) g h_mem).2.1
    unfold preimageSmoothMulH1ComplFun
    convert h using 0
  have h_smHC_h1 : MemWkpChart (I := I) (M := M) 1 2
      (preimageSmoothMulH1ComplFun (I := I) (M := M) g α hu_h) := by
    intro β
    have h_β := h_smHC_h2 β
    exact DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.le_of_le
      (k := 1) (k' := 2) (by norm_num : 1 ≤ 2) h_β
  have h_bridge :=
    DifferentialGeometry.Analysis.Sobolev.Chart.memW1p_chartPushedRaw_pou_mul_of_memWkpChart
      (I := I) (M := M) (p := 2)
      (u := preimageSmoothMulH1ComplFun (I := I) (M := M) g α hu_h) h_smHC_h1 α
  simpa only [rhoAlphaFun] using h_bridge

omit [NeZero (Module.finrank ℝ E)] in
private lemma fChartResidual_aeEq_chartPushedRaw_diff
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) :
    fChartResidual (I := I) (M := M) g α u_h =ᵐ[
        (chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α)]
      fun y =>
        chartPushedRaw (I := I) α
          (preimageSmoothMulH1ComplFun (I := I) (M := M) g α hu_h) y -
        chartPushedRaw (I := I) α
          (fun x : M => rhoAlphaFun (I := I) (M := M) α x *
            preimageFun (I := I) (M := M) g hu_h x) y := by
  classical
  have hu_dom : u_h ∈ laplacianDomain (I := I) (M := M) g :=
    laplacianDomainPow_succ_subset_laplacianDomain (I := I) (M := M) g 1 hu_h
  have h_lp_id := leibnizCompensatedSourceResidualCLMOfSmoothFactor_eq_preimageDiff
    (I := I) (M := M) g α hu_dom
  have h_clm_eq := leibnizCompensatedSourceResidualCLMOfSmoothFactor_eq_fHLeibnizResidualLp
    (I := I) (M := M) g α u_h
  set ρα : C^∞⟮I, M; ℝ⟯ := chartAtlasPOU I M α with hρα_def
  have h_residual_eq :
      fHLeibnizResidualLp (I := I) (M := M) g α u_h =
        laplacianDomain.preimage (I := I) (M := M) g
            ⟨smoothMulH1Compl (I := I) (M := M) g ρα u_h,
              smoothMulH1Compl_mem_laplacianDomain (I := I) (M := M) g ρα hu_dom⟩ -
          smoothMulLp (I := I) (M := M) g ρα
            (laplacianDomain.preimage (I := I) (M := M) g ⟨u_h, hu_dom⟩) := by
    have h_def : fHLeibnizResidualLp (I := I) (M := M) g α u_h =
        leibnizCompensatedSourceResidualCLMOfSmoothFactor (I := I) (M := M) g ρα u_h := by
      rw [h_clm_eq]; rfl
    rw [h_def]
    exact h_lp_id
  set preimage_smHC_Lp :
      Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
    laplacianDomain.preimage (I := I) (M := M) g
      ⟨smoothMulH1Compl (I := I) (M := M) g ρα u_h,
        smoothMulH1Compl_mem_laplacianDomain (I := I) (M := M) g ρα hu_dom⟩
    with hpreimage_smHC_def
  set preimage_Lp : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
    laplacianDomain.preimage (I := I) (M := M) g ⟨u_h, hu_dom⟩
    with hpreimage_Lp_def
  set smoothMul_Lp : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
    smoothMulLp (I := I) (M := M) g ρα preimage_Lp
    with hsmoothMul_def
  have h_chartPushed_eq :
      chartPushedRawLpFromLp (I := I) (M := M) g α
          (fHLeibnizResidualLp (I := I) (M := M) g α u_h) =
        chartPushedRawLpFromLp (I := I) (M := M) g α
          (preimage_smHC_Lp - smoothMul_Lp) := by
    rw [h_residual_eq]
  have h_coeFn_sub :=
    DifferentialGeometry.Analysis.Laplacian.GradInnerCLMLeibniz.chartPushedRawLpFromLp_coeFn_sub
    (I := I) (M := M) g α preimage_smHC_Lp smoothMul_Lp
  have h_coeFn_eq :
      ((chartPushedRawLpFromLp (I := I) (M := M) g α
          (fHLeibnizResidualLp (I := I) (M := M) g α u_h) :
          Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
            (chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) =ᵐ[
          (chartPulledWeightedMeasure (I := I) g α).restrict
            (chartTargetEuclid (I := I) (M := M) α)]
        fun y =>
          ((chartPushedRawLpFromLp (I := I) (M := M) g α preimage_smHC_Lp :
              Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
                (chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) y -
          ((chartPushedRawLpFromLp (I := I) (M := M) g α smoothMul_Lp :
              Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
                (chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) y := by
    rw [h_chartPushed_eq]
    exact h_coeFn_sub
  have h_preimage_smHC_aeEq :=
    chartPushedRawLpFromLp_coeFn (I := I) (M := M) g α preimage_smHC_Lp
  have h_smoothMul_aeEq :
      ((smoothMul_Lp : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) =ᵐ[
        riemannianVolumeMeasure (I := I) (M := M) g]
      fun x : M => (ρα : M → ℝ) x * ((preimage_Lp : Lp ℝ 2 _) : M → ℝ) x :=
    smoothMulLp_apply_coeFn (I := I) (M := M) g ρα preimage_Lp
  have h_smoothMul_meas : Measurable
      ((smoothMul_Lp : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) :=
    (Lp.stronglyMeasurable _).measurable
  have h_prod_meas : Measurable
      (fun x : M => (ρα : M → ℝ) x * ((preimage_Lp : Lp ℝ 2 _) : M → ℝ) x) :=
    (ρα.contMDiff.continuous).measurable.mul (Lp.stronglyMeasurable _).measurable
  have h_chartPushedRaw_smoothMul_aeEq :=
    chartPushedRaw_aeEq_of_aeEq (I := I) (M := M) g α
      h_smoothMul_meas h_prod_meas h_smoothMul_aeEq
  have h_smoothMul_coeFn_aeEq :=
    chartPushedRawLpFromLp_coeFn (I := I) (M := M) g α smoothMul_Lp
  unfold fChartResidual
  filter_upwards [h_coeFn_eq, h_preimage_smHC_aeEq, h_smoothMul_coeFn_aeEq,
    h_chartPushedRaw_smoothMul_aeEq] with y h_lhs h_pre_smHC h_smMul_coeFn h_smMul_aeEq
  rw [h_lhs, h_pre_smHC, h_smMul_coeFn, h_smMul_aeEq]
  rfl

theorem fChartResidual_memW1p_of_iteratedClosure
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (h_mem : smoothMulH1Compl (I := I) (M := M) g
        (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) u_h ∈
      laplacianDomainPow (I := I) (M := M) g 2)
    (h_support : preimageSmoothMulH1ComplFun (I := I) (M := M) g α hu_h
      =ᵐ[riemannianVolumeMeasure (I := I) (M := M) g]
      fun x => rhoAlphaFun (I := I) (M := M) α x *
        preimageSmoothMulH1ComplFun (I := I) (M := M) g α hu_h x) :
    DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
      (fChartResidual (I := I) (M := M) g α u_h)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have h_preimage_meas : Measurable
      (preimageSmoothMulH1ComplFun (I := I) (M := M) g α hu_h) := by
    unfold preimageSmoothMulH1ComplFun
    exact (Lp.stronglyMeasurable _).measurable
  have h_prod_meas : Measurable
      (fun x => rhoAlphaFun (I := I) (M := M) α x *
        preimageSmoothMulH1ComplFun (I := I) (M := M) g α hu_h x) := by
    refine Measurable.mul ?_ h_preimage_meas
    exact ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯).contMDiff.continuous).measurable
  have h_chartPushed_aeEq :=
    chartPushedRaw_aeEq_of_aeEq (I := I) (M := M) g α
      h_preimage_meas h_prod_meas h_support
  have h_decomp_weighted := fChartResidual_aeEq_chartPushedRaw_diff
    (I := I) (M := M) g α hu_h
  have h_residual_rewritten :
      fChartResidual (I := I) (M := M) g α u_h =ᵐ[
        (chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α)]
      fun y =>
        chartPushedRaw (I := I) α
          (fun x => rhoAlphaFun (I := I) (M := M) α x *
            preimageSmoothMulH1ComplFun (I := I) (M := M) g α hu_h x) y -
        chartPushedRaw (I := I) α
          (fun x : M => rhoAlphaFun (I := I) (M := M) α x *
            preimageFun (I := I) (M := M) g hu_h x) y := by
    filter_upwards [h_decomp_weighted, h_chartPushed_aeEq] with y hy hyEq
    rw [hy, hyEq]
  have h_vol_abs : (volume : Measure EuclN).restrict
      (chartTargetEuclid (I := I) (M := M) α) ≪
        (chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α) := by
    intro A hA
    have h_chartTarget_meas : MeasurableSet
        (chartTargetEuclid (I := I) (M := M) α) :=
      (chartTargetEuclid_isOpen (I := I) (M := M) α).measurableSet
    unfold chartPulledWeightedMeasure at hA
    rw [show ((volume : Measure EuclN).withDensity
          (fun y => ENNReal.ofReal (densityOnEuclid (I := I) g α y))).restrict
          (chartTargetEuclid (I := I) (M := M) α) =
        ((volume : Measure EuclN).restrict
            (chartTargetEuclid (I := I) (M := M) α)).withDensity
          (fun y => ENNReal.ofReal (densityOnEuclid (I := I) g α y))
      from MeasureTheory.restrict_withDensity h_chartTarget_meas _] at hA
    rw [MeasureTheory.withDensity_apply_eq_zero'
      (μ := (volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α))
      (f := fun y : EuclN => ENNReal.ofReal (densityOnEuclid (I := I) g α y))
      (ENNReal.measurable_ofReal.comp_aemeasurable
        ((densityOnEuclid_continuousOn (I := I) g α).aemeasurable h_chartTarget_meas))]
      at hA
    rw [Measure.restrict_apply' h_chartTarget_meas]
    rw [Measure.restrict_apply' h_chartTarget_meas] at hA
    refine MeasureTheory.measure_mono_null ?_ hA
    intro y ⟨hy_A, hy_chart⟩
    refine ⟨⟨?_, hy_A⟩, hy_chart⟩
    have h_pos : 0 < densityOnEuclid (I := I) g α y :=
      densityOnEuclid_pos (I := I) g α hy_chart
    exact (ENNReal.ofReal_pos.mpr h_pos).ne'
  have h_residual_rewritten_vol :
      fChartResidual (I := I) (M := M) g α u_h =ᵐ[
        (volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α)]
      fun y =>
        chartPushedRaw (I := I) α
          (fun x => rhoAlphaFun (I := I) (M := M) α x *
            preimageSmoothMulH1ComplFun (I := I) (M := M) g α hu_h x) y -
        chartPushedRaw (I := I) α
          (fun x : M => rhoAlphaFun (I := I) (M := M) α x *
            preimageFun (I := I) (M := M) g hu_h x) y :=
    h_vol_abs.ae_le h_residual_rewritten
  have h_piece1 := memW1p_chartPushedRaw_rhoAlpha_mul_preimage_smoothMulH1Compl
    (I := I) (M := M) g α hu_h h_mem
  have h_piece2 := memW1p_chartPushedRaw_rhoAlpha_mul_preimage
    (I := I) (M := M) g α hu_h
  have h_piece2_neg :
      DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
        (fun y => (-1 : ℝ) * chartPushedRaw (I := I) α
          (fun x : M => rhoAlphaFun (I := I) (M := M) α x *
            preimageFun (I := I) (M := M) g hu_h x) y)
        (chartTargetEuclid (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemW1p.const_smul
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) h_piece2 (-1 : ℝ)
  have h_diff : DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
      (fun y =>
        chartPushedRaw (I := I) α
          (fun x => rhoAlphaFun (I := I) (M := M) α x *
            preimageSmoothMulH1ComplFun (I := I) (M := M) g α hu_h x) y -
        chartPushedRaw (I := I) α
          (fun x : M => rhoAlphaFun (I := I) (M := M) α x *
            preimageFun (I := I) (M := M) g hu_h x) y)
      (chartTargetEuclid (I := I) (M := M) α) := by
    have h_add := DifferentialGeometry.Analysis.Sobolev.Euclidean.MemW1p.add
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) h_piece1 h_piece2_neg
    have h_eq : (fun y =>
        chartPushedRaw (I := I) α
          (fun x => rhoAlphaFun (I := I) (M := M) α x *
            preimageSmoothMulH1ComplFun (I := I) (M := M) g α hu_h x) y +
        (-1 : ℝ) * chartPushedRaw (I := I) α
          (fun x : M => rhoAlphaFun (I := I) (M := M) α x *
            preimageFun (I := I) (M := M) g hu_h x) y) =
      (fun y =>
        chartPushedRaw (I := I) α
          (fun x => rhoAlphaFun (I := I) (M := M) α x *
            preimageSmoothMulH1ComplFun (I := I) (M := M) g α hu_h x) y -
        chartPushedRaw (I := I) α
          (fun x : M => rhoAlphaFun (I := I) (M := M) α x *
            preimageFun (I := I) (M := M) g hu_h x) y) := by
      funext y; ring
    rw [h_eq] at h_add
    exact h_add
  have hΩ : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  exact (DifferentialGeometry.Analysis.Sobolev.Euclidean.MemW1p_congr_ae
    (d := Module.finrank ℝ E) (p := 2) hΩ h_residual_rewritten_vol.symm).mp h_diff

end MemW1pFChartResidual
end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Regularity/FChartResidual/MemW1pResidual.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Regularity/FChartResidual/DensityIdentification.lean ======
section


noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace FChartResidualDensityIdentification

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
  hiding chartTargetEuclid chartTargetEuclid_isOpen
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl
open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainChartData
open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainSmoothMul
open DifferentialGeometry.Analysis.Laplacian.DiffChartBilinearH1Compl
open DifferentialGeometry.Analysis.Laplacian.DiffChartBilinearH1ComplResidualMemW1p
open DifferentialGeometry.Analysis.Laplacian.DiffChartBilinearH1ComplResidual
open DifferentialGeometry.Analysis.Sobolev.Chart

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

theorem exists_smoothApprox_chartW22
    (g : SmoothRiemannianMetric I M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : SmoothScalar g, wkpNormChart (I := I) (M := M) 2 2
      (fun x => ((H1ComplToLp (I := I) (M := M) g u_h :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x -
        v.toFun x) ≤ ENNReal.ofReal ε := by
  classical
  set u : M → ℝ := ((H1ComplToLp (I := I) (M := M) g u_h :
      Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) with hu_def
  have h_u_mem : MemWkpChart (I := I) (M := M) 2 2 u :=
    (DifferentialGeometry.Analysis.Laplacian.laplacianDomainPow_two_h2_plus_rhs_h2
      (I := I) (M := M) g hu_h).1.1
  obtain ⟨w, hw_smooth, hw_le⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Chart.contMDiff_dense_in_WkpChart_k
      (I := I) (M := M) 2 (p := 2) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) h_u_mem hε
  refine ⟨⟨w, hw_smooth⟩, ?_⟩
  exact hw_le

noncomputable def smoothApproxSeq
    (g : SmoothRiemannianMetric I M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (n : ℕ) : SmoothScalar g :=
  (exists_smoothApprox_chartW22 (I := I) (M := M) g hu_h
    (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))).choose

theorem smoothApproxSeq_wkpNormChart_le
    (g : SmoothRiemannianMetric I M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (n : ℕ) :
    wkpNormChart (I := I) (M := M) 2 2
      (fun x => ((H1ComplToLp (I := I) (M := M) g u_h :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x -
        (smoothApproxSeq (I := I) (M := M) g hu_h n).toFun x) ≤
      ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
  (exists_smoothApprox_chartW22 (I := I) (M := M) g hu_h
    (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))).choose_spec

theorem smoothApproxSeq_wkpNormChart_diff_le
    (g : SmoothRiemannianMetric I M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (m n : ℕ) :
    wkpNormChart (I := I) (M := M) 2 2
      (fun x => (smoothApproxSeq (I := I) (M := M) g hu_h m).toFun x -
        (smoothApproxSeq (I := I) (M := M) g hu_h n).toFun x) ≤
      ENNReal.ofReal (1 / ((m : ℝ) + 1)) + ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
  classical
  set u : M → ℝ := ((H1ComplToLp (I := I) (M := M) g u_h :
      Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) with hu_def
  set vm : SmoothScalar g := smoothApproxSeq (I := I) (M := M) g hu_h m
  set vn : SmoothScalar g := smoothApproxSeq (I := I) (M := M) g hu_h n
  have h_decomp : (fun x => vm.toFun x - vn.toFun x) =
      (fun x => (u x - vn.toFun x) - (u x - vm.toFun x)) := by
    funext x; ring
  rw [h_decomp]
  have h_u_mem : MemWkpChart (I := I) (M := M) 2 2 u :=
    (DifferentialGeometry.Analysis.Laplacian.laplacianDomainPow_two_h2_plus_rhs_h2
      (I := I) (M := M) g hu_h).1.1
  have hp_one : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have h_smooth_vm : MemWkpChart (I := I) (M := M) 2 2 vm.toFun :=
    DifferentialGeometry.Analysis.Sobolev.Chart.memWkpChart_of_contMDiff_k
      (I := I) (M := M) hp_one 2 vm.smooth
  have h_smooth_vn : MemWkpChart (I := I) (M := M) 2 2 vn.toFun :=
    DifferentialGeometry.Analysis.Sobolev.Chart.memWkpChart_of_contMDiff_k
      (I := I) (M := M) hp_one 2 vn.smooth
  have h_u_diff_vm : MemWkpChart (I := I) (M := M) 2 2 (fun x => u x - vm.toFun x) :=
    DifferentialGeometry.Analysis.Sobolev.Chart.MemWkpChart_sub
      (I := I) (M := M) hp_one h_u_mem h_smooth_vm
  have h_u_diff_vn : MemWkpChart (I := I) (M := M) 2 2 (fun x => u x - vn.toFun x) :=
    DifferentialGeometry.Analysis.Sobolev.Chart.MemWkpChart_sub
      (I := I) (M := M) hp_one h_u_mem h_smooth_vn
  have h_split : (fun x : M => (u x - vn.toFun x) - (u x - vm.toFun x)) =
      (fun x : M => (u x - vn.toFun x) + (-1 : ℝ) * (u x - vm.toFun x)) := by
    funext x; ring
  rw [h_split]
  have h_neg_smul :
      wkpNormChart (I := I) (M := M) 2 2
        (fun x => (-1 : ℝ) * (u x - vm.toFun x)) =
      ‖(-1 : ℝ)‖ₑ * wkpNormChart (I := I) (M := M) 2 2 (fun x => u x - vm.toFun x) :=
    DifferentialGeometry.Analysis.Sobolev.Chart.wkpNormChart_const_smul
      (I := I) (M := M) hp_one (-1 : ℝ) h_u_diff_vm
  have h_neg_one_norm : ‖(-1 : ℝ)‖ₑ = 1 := by
    simp [enorm]
  rw [h_neg_one_norm, one_mul] at h_neg_smul
  have h_u_diff_vm_neg : MemWkpChart (I := I) (M := M) 2 2
      (fun x => (-1 : ℝ) * (u x - vm.toFun x)) := by
    have h_eq : (fun x : M => (-1 : ℝ) * (u x - vm.toFun x)) =
        (fun x => -(u x - vm.toFun x)) := by funext x; ring
    rw [h_eq]
    exact DifferentialGeometry.Analysis.Sobolev.Chart.MemWkpChart_neg
      (I := I) (M := M) hp_one h_u_diff_vm
  have h_add :=
    DifferentialGeometry.Analysis.Sobolev.Chart.wkpNormChart_add_le (I := I) (M := M)
      (k := 2) (p := 2) hp_one h_u_diff_vn h_u_diff_vm_neg
  rw [h_neg_smul] at h_add
  have h_bound1 : wkpNormChart (I := I) (M := M) 2 2 (fun x => u x - vn.toFun x) +
        wkpNormChart (I := I) (M := M) 2 2 (fun x => u x - vm.toFun x) ≤
      ENNReal.ofReal (1 / ((n : ℝ) + 1)) + ENNReal.ofReal (1 / ((m : ℝ) + 1)) :=
    add_le_add
      (smoothApproxSeq_wkpNormChart_le (I := I) (M := M) g hu_h n)
      (smoothApproxSeq_wkpNormChart_le (I := I) (M := M) g hu_h m)
  have h_comm : ENNReal.ofReal (1 / ((n : ℝ) + 1)) + ENNReal.ofReal (1 / ((m : ℝ) + 1)) =
      ENNReal.ofReal (1 / ((m : ℝ) + 1)) + ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    rw [add_comm]
  exact le_trans h_add (le_of_le_of_eq h_bound1 h_comm)

theorem fChartResidual_memW1p_of_cauchy_identification
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (h_cauchy : ∀ ε > 0, ∃ N, ∀ m n, N ≤ m → N ≤ n →
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) 1 2
        (fun y =>
          smoothFChartResidual
            (I := I) (M := M) g α (smoothApproxSeq (I := I) (M := M) g hu_h m) y -
          smoothFChartResidual
            (I := I) (M := M) g α (smoothApproxSeq (I := I) (M := M) g hu_h n) y)
        (chartTargetEuclid (I := I) (M := M) α) ≤ ENNReal.ofReal ε)
    (h_identification : ∀ F_lim : EuclN → ℝ,
      DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2 F_lim
        (chartTargetEuclid (I := I) (M := M) α) →
      Tendsto (fun n =>
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) 1 2
          (fun y =>
            smoothFChartResidual
              (I := I) (M := M) g α (smoothApproxSeq (I := I) (M := M) g hu_h n) y -
            F_lim y)
          (chartTargetEuclid (I := I) (M := M) α))
        atTop (𝓝 0) →
      F_lim =ᵐ[(volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)]
        DifferentialGeometry.Analysis.Laplacian.DiffChartBilinearH1Compl.fChartResidual
          (I := I) (M := M) g α u_h) :
    DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
      (DifferentialGeometry.Analysis.Laplacian.DiffChartBilinearH1Compl.fChartResidual
        (I := I) (M := M) g α u_h)
      (chartTargetEuclid (I := I) (M := M) α) :=
  memW1p_fChartResidual_of_wkpNorm_cauchy_identification
    (I := I) (M := M) g α (smoothApproxSeq (I := I) (M := M) g hu_h)
    h_cauchy h_identification

end FChartResidualDensityIdentification
end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Regularity/FChartResidual/DensityIdentification.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Regularity/SmoothApproxSeq/H1ComplTendsto.lean ======
section



open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator


noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace SmoothApproxSeqH1ComplTendsto

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Laplacian.FChartResidualDensityIdentification
open Analysis.Sobolev.Equivalence

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private lemma wkpNorm_succ_ge
    (d : ℕ) (k : ℕ) (p : ℝ≥0∞)
    (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := d) k p u Ω ≤
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := d) (k + 1) p u Ω := by
  classical
  unfold DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj ⊢
    omega
  · intro _ _ _; exact zero_le

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
omit [I.Boundaryless] in
lemma wkpNormChart_le_succ
    (k : ℕ) (p : ℝ≥0∞) (u : M → ℝ) :
    wkpNormChart (I := I) (M := M) k p u ≤
      wkpNormChart (I := I) (M := M) (k + 1) p u := by
  classical
  unfold wkpNormChart
  refine ENNReal.tsum_le_tsum (fun α => ?_)
  exact wkpNorm_succ_ge (d := Module.finrank ℝ E) k p _ _

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
omit [I.Boundaryless] in
lemma wkpNormChart_one_le_two
    (p : ℝ≥0∞) (u : M → ℝ) :
    wkpNormChart (I := I) (M := M) 1 p u ≤
      wkpNormChart (I := I) (M := M) 2 p u := by
  exact wkpNormChart_le_succ (I := I) (M := M) 1 p u

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
private lemma eLpNorm_smoothScalar_le_const_mul_wkpNormChart_one
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ f : SmoothScalar g,
        eLpNorm f.toFun 2 (riemannianVolumeMeasure (I := I) (M := M) g) ≤
          ENNReal.ofReal C *
            wkpNormChart (I := I) (M := M) 1 2 f.toFun := by
  classical
  obtain ⟨C, hC_nn, hbound⟩ :=
    eLpNorm_riemannianVolumeMeasure_le_const_mul_wkpNormChart_uniform
      (I := I) (M := M) g (p := 2) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  refine ⟨C, hC_nn, ?_⟩
  intro f
  exact hbound f.smooth.continuous.measurable

private lemma eLpNorm_gNormGrad_smoothScalar_le_const_mul_wkpNormChart_one
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ f : SmoothScalar g,
        eLpNorm (fun x : M => Real.sqrt
            (g.inner x (gradFun (I := I) g f.toFun x)
              (gradFun (I := I) g f.toFun x))) 2
            (riemannianVolumeMeasure (I := I) (M := M) g) ≤
          ENNReal.ofReal C *
            wkpNormChart (I := I) (M := M) 1 2 f.toFun := by
  classical
  obtain ⟨C, hC_nn, hbound⟩ :=
    Analysis.Sobolev.Equivalence.eLpNorm_g_norm_gradFun_le_const_mul_wkpNormChart_smooth_uniform
      (I := I) (M := M) g (p := 2) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  refine ⟨C, hC_nn, ?_⟩
  intro f
  exact hbound f.smooth

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
private lemma eLpNorm_sq_toReal_eq_integral_sq
    (g : SmoothRiemannianMetric I M) (f : SmoothScalar g) :
    (eLpNorm f.toFun 2
        (riemannianVolumeMeasure (I := I) (M := M) g)).toReal ^ 2 =
      ∫ x, f.toFun x * f.toFun x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  have h := f.norm_smoothToLp_sq
  have h_norm :
      ‖smoothToLpLin (I := I) (M := M) g f‖ =
        (eLpNorm f.toFun 2 (riemannianVolumeMeasure (I := I) (M := M) g)).toReal := by
    change ‖f.memLp_two.toLp f.toFun‖ = _
    exact MeasureTheory.Lp.norm_toLp _ _
  rw [← h_norm]
  exact h

omit [NeZero (Module.finrank ℝ E)] in
private lemma eLpNorm_gNormGrad_sq_toReal_eq_integral_inner_grad
    (g : SmoothRiemannianMetric I M) (f : SmoothScalar g) :
    (eLpNorm (fun x : M => Real.sqrt
          (g.inner x (gradFun (I := I) g f.toFun x)
            (gradFun (I := I) g f.toFun x))) 2
          (riemannianVolumeMeasure (I := I) (M := M) g)).toReal ^ 2 =
      ∫ x, g.inner x
            ((gradG (I := I) g ⟨f.toFun, f.smooth⟩ :
                Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
            ((gradG (I := I) g ⟨f.toFun, f.smooth⟩ :
                Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  classical
  have : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  let fMap : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨f.toFun, f.smooth⟩
  set ψ : M → ℝ := fun x : M => Real.sqrt
    (g.inner x (gradFun (I := I) g f.toFun x)
      (gradFun (I := I) g f.toFun x)) with hψ_def
  have hψ_sq : ∀ x : M, ψ x ^ 2 =
      g.inner x ((gradG (I := I) g fMap :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
            ((gradG (I := I) g fMap :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x) := by
    intro x
    rw [hψ_def]
    rw [sq]
    rw [Real.mul_self_sqrt (SmoothRiemannianMetric_inner_self_nonneg g x _)]
    rw [grad_g_apply]
    congr 1
  have hψ_cont : Continuous ψ := by
    have h_inner_cont : Continuous (fun x : M =>
        g.inner x (gradFun (I := I) g f.toFun x) (gradFun (I := I) g f.toFun x)) := by
      have h1 : (fun x : M =>
          g.inner x (gradFun (I := I) g f.toFun x) (gradFun (I := I) g f.toFun x)) =
          (fun x : M =>
            g.inner x ((gradG (I := I) g fMap :
                Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
              ((gradG (I := I) g fMap :
                Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)) := by
        funext x
        rw [grad_g_apply]
        congr 1
      rw [h1]
      exact f.continuous_inner_grad f
    exact h_inner_cont.sqrt
  have hψ_memLp : MemLp ψ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
    hψ_cont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set ψ_Lp : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
    hψ_memLp.toLp ψ
  have h_inner := real_inner_self_eq_norm_sq ψ_Lp
  rw [L2.inner_def (𝕜 := ℝ)] at h_inner
  have h_norm_eq : ‖ψ_Lp‖ = (eLpNorm ψ 2
        (riemannianVolumeMeasure (I := I) (M := M) g)).toReal :=
    MeasureTheory.Lp.norm_toLp _ _
  rw [h_norm_eq] at h_inner
  have hae : (fun a : M =>
      @inner ℝ _ _
        ((ψ_Lp : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) a)
        ((ψ_Lp : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) a)) =ᵐ[
        riemannianVolumeMeasure (I := I) (M := M) g]
        (fun a : M => ψ a * ψ a) := by
    have hae_coe : (ψ_Lp : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) =ᵐ[
        riemannianVolumeMeasure (I := I) (M := M) g] ψ := MemLp.coeFn_toLp _
    filter_upwards [hae_coe] with a ha
    rw [ha]; rfl
  rw [integral_congr_ae hae] at h_inner
  have h_integrand_eq :
      (fun a : M => ψ a * ψ a) = (fun a : M =>
        g.inner a ((gradG (I := I) g ⟨f.toFun, f.smooth⟩ :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) a)
            ((gradG (I := I) g ⟨f.toFun, f.smooth⟩ :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) a)) := by
    funext a
    rw [← sq]
    exact hψ_sq a
  rw [h_integrand_eq] at h_inner
  exact h_inner.symm

lemma norm_smoothScalar_le_const_mul_wkpNormChart_one
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ f : SmoothScalar g,
        wkpNormChart (I := I) (M := M) 1 2 f.toFun ≠ ⊤ →
          ‖f‖ ≤ C *
            (wkpNormChart (I := I) (M := M) 1 2 f.toFun).toReal := by
  classical
  obtain ⟨C₀, hC₀_nn, hC₀_bnd⟩ :=
    eLpNorm_smoothScalar_le_const_mul_wkpNormChart_one (I := I) (M := M) g
  obtain ⟨C₁, hC₁_nn, hC₁_bnd⟩ :=
    eLpNorm_gNormGrad_smoothScalar_le_const_mul_wkpNormChart_one (I := I) (M := M) g
  refine ⟨C₀ + C₁, add_nonneg hC₀_nn hC₁_nn, ?_⟩
  intro f h_wkpNorm_ne_top
  have h_sq : ‖f‖ ^ 2 = smoothScalarH1Inner (I := I) (M := M) f f :=
    f.norm_sq_eq_inner_self
  set L : ℝ := (eLpNorm f.toFun 2
    (riemannianVolumeMeasure (I := I) (M := M) g)).toReal with hL_def
  set Gnorm : ℝ := (eLpNorm (fun x : M => Real.sqrt
          (g.inner x (gradFun (I := I) g f.toFun x)
            (gradFun (I := I) g f.toFun x))) 2
        (riemannianVolumeMeasure (I := I) (M := M) g)).toReal with hGnorm_def
  have h_L_nn : 0 ≤ L := ENNReal.toReal_nonneg
  have h_Gnorm_nn : 0 ≤ Gnorm := ENNReal.toReal_nonneg
  have h_int_f_sq : ∫ x, f.toFun x * f.toFun x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) = L ^ 2 := by
    rw [hL_def]
    exact (eLpNorm_sq_toReal_eq_integral_sq (I := I) (M := M) g f).symm
  have h_int_g_grad : ∫ x, g.inner x
        ((gradG (I := I) g ⟨f.toFun, f.smooth⟩ :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
          ((gradG (I := I) g ⟨f.toFun, f.smooth⟩ :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) = Gnorm ^ 2 := by
    rw [hGnorm_def]
    exact (eLpNorm_gNormGrad_sq_toReal_eq_integral_inner_grad (I := I) (M := M) g f).symm
  have h_norm_sq_eq : ‖f‖ ^ 2 = L ^ 2 + Gnorm ^ 2 := by
    rw [h_sq]
    unfold smoothScalarH1Inner
    rw [h_int_f_sq, h_int_g_grad]
  have h_norm_le_sum : ‖f‖ ≤ L + Gnorm := by
    have hnn : 0 ≤ L + Gnorm := add_nonneg h_L_nn h_Gnorm_nn
    have h_sq_le : ‖f‖ ^ 2 ≤ (L + Gnorm) ^ 2 := by
      rw [h_norm_sq_eq]
      have h_2lg : 0 ≤ 2 * L * Gnorm := by positivity
      nlinarith [h_2lg]
    exact abs_le_of_sq_le_sq' h_sq_le hnn |>.2
  set N : ℝ := (wkpNormChart (I := I) (M := M) 1 2 f.toFun).toReal with hN_def
  have hN_nn : 0 ≤ N := ENNReal.toReal_nonneg
  have h_L_le_C0N : L ≤ C₀ * N := by
    have h_bd := hC₀_bnd f
    have h_toReal_bd : L ≤ (ENNReal.ofReal C₀ *
        wkpNormChart (I := I) (M := M) 1 2 f.toFun).toReal := by
      rw [hL_def]
      apply ENNReal.toReal_mono _ h_bd
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top h_wkpNorm_ne_top
    have h_eq :
        (ENNReal.ofReal C₀ *
            wkpNormChart (I := I) (M := M) 1 2 f.toFun).toReal =
          C₀ * N := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC₀_nn, hN_def]
    rw [← h_eq]
    exact h_toReal_bd
  have h_Gnorm_le_C1N : Gnorm ≤ C₁ * N := by
    have h_bd := hC₁_bnd f
    have h_toReal_bd : Gnorm ≤ (ENNReal.ofReal C₁ *
        wkpNormChart (I := I) (M := M) 1 2 f.toFun).toReal := by
      rw [hGnorm_def]
      apply ENNReal.toReal_mono _ h_bd
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top h_wkpNorm_ne_top
    have h_eq :
        (ENNReal.ofReal C₁ *
            wkpNormChart (I := I) (M := M) 1 2 f.toFun).toReal =
          C₁ * N := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC₁_nn, hN_def]
    rw [← h_eq]
    exact h_toReal_bd
  calc ‖f‖ ≤ L + Gnorm := h_norm_le_sum
    _ ≤ C₀ * N + C₁ * N := add_le_add h_L_le_C0N h_Gnorm_le_C1N
    _ = (C₀ + C₁) * N := by ring

omit [NeZero (Module.finrank ℝ E)] in
lemma wkpNormChart_one_two_smoothScalar_diff_ne_top
    (g : SmoothRiemannianMetric I M)
    (v w : SmoothScalar g) :
    wkpNormChart (I := I) (M := M) 1 2
        (fun x : M => v.toFun x - w.toFun x) ≠ ⊤ := by
  classical
  have hp_one : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hv_mem : MemWkpChart (I := I) (M := M) 1 2 v.toFun :=
    DifferentialGeometry.Analysis.Sobolev.Chart.memWkpChart_of_contMDiff_k
      (I := I) (M := M) hp_one 1 v.smooth
  have hw_mem : MemWkpChart (I := I) (M := M) 1 2 w.toFun :=
    DifferentialGeometry.Analysis.Sobolev.Chart.memWkpChart_of_contMDiff_k
      (I := I) (M := M) hp_one 1 w.smooth
  have h_diff_mem : MemWkpChart (I := I) (M := M) 1 2
      (fun x : M => v.toFun x - w.toFun x) :=
    DifferentialGeometry.Analysis.Sobolev.Chart.MemWkpChart_sub
      (I := I) (M := M) hp_one hv_mem hw_mem
  exact (wkpNormChart_lt_top_of_memWkpChart (I := I) (M := M) hp_one h_diff_mem).ne

theorem smoothApproxSeq_cauchy_smoothScalar
    (g : SmoothRiemannianMetric I M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) :
    CauchySeq (fun n =>
      smoothApproxSeq (I := I) (M := M) g hu_h n) := by
  classical
  obtain ⟨C, hC_nn, hC_bnd⟩ :=
    norm_smoothScalar_le_const_mul_wkpNormChart_one (I := I) (M := M) g
  rw [Metric.cauchySeq_iff]
  intro ε hε_pos
  set Cp1 : ℝ := C + 1 with hCp1_def
  have hCp1_pos : 0 < Cp1 := by linarith
  set ε' : ℝ := ε / (2 * Cp1) with hε'_def
  have hε'_pos : 0 < ε' := by positivity
  obtain ⟨N0, hN0_real⟩ := exists_nat_gt (1 / ε' - 1)
  have hN1_pos : (0 : ℝ) < (N0 : ℝ) + 1 := by
    have h_pos : 0 < 1 / ε' := by positivity
    linarith
  have hN0_inv_le : (1 : ℝ) / ((N0 : ℝ) + 1) ≤ ε' := by
    rw [div_le_iff₀ hN1_pos]
    have h1 : (1 : ℝ) = ε' * (1 / ε') := by
      rw [mul_one_div, div_self hε'_pos.ne']
    rw [h1]
    apply mul_le_mul_of_nonneg_left _ hε'_pos.le
    linarith
  refine ⟨N0, ?_⟩
  intro m hm n hn
  set vm : SmoothScalar g := smoothApproxSeq (I := I) (M := M) g hu_h m with hvm_def
  set vn : SmoothScalar g := smoothApproxSeq (I := I) (M := M) g hu_h n with hvn_def
  rw [dist_eq_norm]
  set vdiff : SmoothScalar g := vm - vn with hvdiff_def
  have hvdiff_toFun : vdiff.toFun = fun x => vm.toFun x - vn.toFun x := by
    rw [hvdiff_def]; rfl
  have h_wkpNormChart_finite :
      wkpNormChart (I := I) (M := M) 1 2 vdiff.toFun ≠ ⊤ := by
    rw [hvdiff_toFun]
    exact wkpNormChart_one_two_smoothScalar_diff_ne_top (I := I) (M := M) g vm vn
  have h_norm_bd : ‖vdiff‖ ≤ C *
      (wkpNormChart (I := I) (M := M) 1 2 vdiff.toFun).toReal :=
    hC_bnd vdiff h_wkpNormChart_finite
  have h_wkp_chart_2_2 :
      wkpNormChart (I := I) (M := M) 2 2 vdiff.toFun ≤
        ENNReal.ofReal (1 / ((m : ℝ) + 1)) +
          ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    rw [hvdiff_toFun]
    exact smoothApproxSeq_wkpNormChart_diff_le (I := I) (M := M) g hu_h m n
  have h_wkp_chart_1_2 :
      wkpNormChart (I := I) (M := M) 1 2 vdiff.toFun ≤
        ENNReal.ofReal (1 / ((m : ℝ) + 1)) +
          ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
    (wkpNormChart_one_le_two (I := I) (M := M) 2 vdiff.toFun).trans h_wkp_chart_2_2
  have h_sum_finite :
      ENNReal.ofReal (1 / ((m : ℝ) + 1)) +
        ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≠ ⊤ := by
    apply ENNReal.add_ne_top.mpr
    exact ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
  have h_inv_m_nn : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
  have h_inv_n_nn : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  have h_sum_toReal :
      (ENNReal.ofReal (1 / ((m : ℝ) + 1)) +
            ENNReal.ofReal (1 / ((n : ℝ) + 1))).toReal =
        1 / ((m : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
    rw [ENNReal.toReal_ofReal h_inv_m_nn, ENNReal.toReal_ofReal h_inv_n_nn]
  have h_wkp_toReal_le :
      (wkpNormChart (I := I) (M := M) 1 2 vdiff.toFun).toReal ≤
        1 / ((m : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by
    have h_mono := ENNReal.toReal_mono h_sum_finite h_wkp_chart_1_2
    rwa [h_sum_toReal] at h_mono
  have hN0m : (N0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hN0n : (N0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hm_inv_le : (1 : ℝ) / ((m : ℝ) + 1) ≤ (1 : ℝ) / ((N0 : ℝ) + 1) := by
    apply div_le_div_of_nonneg_left zero_le_one hN1_pos
    linarith
  have hn_inv_le : (1 : ℝ) / ((n : ℝ) + 1) ≤ (1 : ℝ) / ((N0 : ℝ) + 1) := by
    apply div_le_div_of_nonneg_left zero_le_one hN1_pos
    linarith
  have h_sum_le : 1 / ((m : ℝ) + 1) + 1 / ((n : ℝ) + 1) ≤ 2 * (1 / ((N0 : ℝ) + 1)) := by
    linarith
  have h_wkp_toReal_le_2N : (wkpNormChart (I := I) (M := M) 1 2 vdiff.toFun).toReal ≤
        2 * (1 / ((N0 : ℝ) + 1)) :=
    h_wkp_toReal_le.trans h_sum_le
  have h_final : C * (wkpNormChart (I := I) (M := M) 1 2 vdiff.toFun).toReal ≤
      C * (2 * (1 / ((N0 : ℝ) + 1))) := by
    apply mul_le_mul_of_nonneg_left h_wkp_toReal_le_2N hC_nn
  have h_2N_le : 2 * (1 / ((N0 : ℝ) + 1)) ≤ 2 * ε' := by
    apply mul_le_mul_of_nonneg_left hN0_inv_le (by norm_num : (0 : ℝ) ≤ 2)
  have h_step1 : C * (wkpNormChart (I := I) (M := M) 1 2 vdiff.toFun).toReal ≤
      C * (2 * ε') := by
    refine h_final.trans ?_
    exact mul_le_mul_of_nonneg_left h_2N_le hC_nn
  refine lt_of_le_of_lt (h_norm_bd.trans h_step1) ?_
  rw [hε'_def]
  have h1 : C * (2 * (ε / (2 * Cp1))) = C * ε / Cp1 := by
    field_simp
  rw [h1]
  rw [div_lt_iff₀ hCp1_pos]
  have hC_lt_Cp1 : C < Cp1 := by rw [hCp1_def]; linarith
  simpa only [mul_comm] using mul_lt_mul_of_pos_right hC_lt_Cp1 hε_pos

theorem smoothToH1Compl_smoothApproxSeq_cauchy
    (g : SmoothRiemannianMetric I M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) :
    CauchySeq (fun n =>
      smoothToH1Compl (I := I) (M := M) g
        (smoothApproxSeq (I := I) (M := M) g hu_h n)) := by
  have h_cauchy_smooth :=
    smoothApproxSeq_cauchy_smoothScalar (I := I) (M := M) g hu_h
  exact h_cauchy_smooth.map
    (smoothToH1Compl (I := I) (M := M) g).uniformContinuous

private theorem smoothToH1Compl_smoothApproxSeq_has_limit
    (g : SmoothRiemannianMetric I M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) :
    ∃ u_star : H1Compl g,
      Tendsto (fun n => smoothToH1Compl (I := I) (M := M) g
        (smoothApproxSeq (I := I) (M := M) g hu_h n)) atTop (𝓝 u_star) :=
  cauchySeq_tendsto_of_complete
    (smoothToH1Compl_smoothApproxSeq_cauchy (I := I) (M := M) g hu_h)

private theorem eLpNorm_diff_smoothApproxSeq_tendsto_zero
    (g : SmoothRiemannianMetric I M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) :
    Tendsto (fun n => eLpNorm (fun x =>
        ((H1ComplToLp (I := I) (M := M) g u_h :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x -
          (smoothApproxSeq (I := I) (M := M) g hu_h n).toFun x) 2
        (riemannianVolumeMeasure (I := I) (M := M) g))
      atTop (𝓝 0) := by
  classical
  obtain ⟨C, hC_nn, hC_bnd⟩ :=
    eLpNorm_riemannianVolumeMeasure_le_const_mul_wkpNormChart_uniform
      (I := I) (M := M) g (p := 2) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  set u : M → ℝ := ((H1ComplToLp (I := I) (M := M) g u_h :
      Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) with hu_def
  have hu_meas : Measurable u := by
    rw [hu_def]
    exact (Lp.stronglyMeasurable _).measurable
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε_pos
  by_cases hC_zero : C = 0
  · refine ⟨0, ?_⟩
    intro n _
    have h_bnd := hC_bnd (u := fun x => u x - (smoothApproxSeq (I := I) (M := M) g hu_h n).toFun x)
        (hu_meas.sub
          (smoothApproxSeq (I := I) (M := M) g hu_h n).smooth.continuous.measurable)
    rw [hC_zero, ENNReal.ofReal_zero, zero_mul] at h_bnd
    exact h_bnd.trans (zero_le)
  have hC_pos : 0 < C := lt_of_le_of_ne hC_nn (Ne.symm hC_zero)
  by_cases hε_top : ε = ⊤
  · refine ⟨0, ?_⟩
    intro n _
    rw [hε_top]
    exact le_top
  have hε_real_pos : 0 < ε.toReal := ENNReal.toReal_pos hε_pos.ne' hε_top
  set ε_C : ℝ := ε.toReal / C with hε_C_def
  have hε_C_pos : 0 < ε_C := by positivity
  obtain ⟨N, hN_real⟩ := exists_nat_gt (1 / ε_C - 1)
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by
    have h_pos : 0 < 1 / ε_C := by positivity
    linarith
  have hN_inv_le : (1 : ℝ) / ((N : ℝ) + 1) ≤ ε_C := by
    rw [div_le_iff₀ hN1_pos]
    have h1 : (1 : ℝ) = ε_C * (1 / ε_C) := by
      rw [mul_one_div, div_self hε_C_pos.ne']
    rw [h1]
    apply mul_le_mul_of_nonneg_left _ hε_C_pos.le
    linarith
  refine ⟨N, ?_⟩
  intro n hn
  have h_meas : Measurable (fun x : M => u x -
      (smoothApproxSeq (I := I) (M := M) g hu_h n).toFun x) :=
    hu_meas.sub
      (smoothApproxSeq (I := I) (M := M) g hu_h n).smooth.continuous.measurable
  have h_bnd := hC_bnd h_meas
  have h_chart_2_2 :
      wkpNormChart (I := I) (M := M) 2 2
          (fun x : M => u x -
            (smoothApproxSeq (I := I) (M := M) g hu_h n).toFun x) ≤
        ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
    smoothApproxSeq_wkpNormChart_le (I := I) (M := M) g hu_h n
  have h_chart_1_2 :
      wkpNormChart (I := I) (M := M) 1 2
          (fun x : M => u x -
            (smoothApproxSeq (I := I) (M := M) g hu_h n).toFun x) ≤
        ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
    (wkpNormChart_one_le_two (I := I) (M := M) 2 _).trans h_chart_2_2
  have h_chain : eLpNorm
        (fun x => u x -
          (smoothApproxSeq (I := I) (M := M) g hu_h n).toFun x) 2
        (riemannianVolumeMeasure (I := I) (M := M) g) ≤
      ENNReal.ofReal C * ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    refine h_bnd.trans ?_
    gcongr
  refine h_chain.trans ?_
  have h_inv_n_nn : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  have h_prod_eq : ENNReal.ofReal C * ENNReal.ofReal (1 / ((n : ℝ) + 1)) =
      ENNReal.ofReal (C * (1 / ((n : ℝ) + 1))) := by
    rw [← ENNReal.ofReal_mul hC_nn]
  rw [h_prod_eq]
  have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hn_inv_le_N_inv : (1 : ℝ) / ((n : ℝ) + 1) ≤ (1 : ℝ) / ((N : ℝ) + 1) := by
    apply div_le_div_of_nonneg_left zero_le_one hN1_pos
    linarith
  have h_C_step : C * (1 / ((n : ℝ) + 1)) ≤ C * (1 / ((N : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left hn_inv_le_N_inv hC_nn
  have h_C_ε_C : C * (1 / ((N : ℝ) + 1)) ≤ C * ε_C :=
    mul_le_mul_of_nonneg_left hN_inv_le hC_nn
  have h_C_ε_C_eq : C * ε_C = ε.toReal := by
    rw [hε_C_def]
    field_simp
  have h_final_real : C * (1 / ((n : ℝ) + 1)) ≤ ε.toReal := by
    calc C * (1 / ((n : ℝ) + 1))
        ≤ C * (1 / ((N : ℝ) + 1)) := h_C_step
      _ ≤ C * ε_C := h_C_ε_C
      _ = ε.toReal := h_C_ε_C_eq
  have h_ε_eq : ε = ENNReal.ofReal ε.toReal := (ENNReal.ofReal_toReal hε_top).symm
  rw [h_ε_eq]
  exact ENNReal.ofReal_le_ofReal h_final_real


private theorem smoothToLp_smoothApproxSeq_tendsto
    (g : SmoothRiemannianMetric I M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) :
    Tendsto (fun n => smoothToLp (I := I) (M := M) g
        (smoothApproxSeq (I := I) (M := M) g hu_h n))
      atTop (𝓝 (H1ComplToLp (I := I) (M := M) g u_h)) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε_pos
  have h_eLpNorm_tendsto :=
    eLpNorm_diff_smoothApproxSeq_tendsto_zero (I := I) (M := M) g hu_h
  rw [ENNReal.tendsto_atTop_zero] at h_eLpNorm_tendsto
  have hε_half_pos : 0 < ε / 2 := by linarith
  obtain ⟨N, hN⟩ := h_eLpNorm_tendsto (ENNReal.ofReal (ε / 2))
    (ENNReal.ofReal_pos.mpr hε_half_pos)
  refine ⟨N, ?_⟩
  intro n hn
  have h_eLpNorm_le := hN n hn
  set u : M → ℝ := ((H1ComplToLp (I := I) (M := M) g u_h :
      Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) with hu_def
  rw [dist_eq_norm]
  have h_norm_sub_comm :
      ‖smoothToLp (I := I) (M := M) g
            (smoothApproxSeq (I := I) (M := M) g hu_h n) -
          H1ComplToLp (I := I) (M := M) g u_h‖ =
      ‖H1ComplToLp (I := I) (M := M) g u_h -
          smoothToLp (I := I) (M := M) g
            (smoothApproxSeq (I := I) (M := M) g hu_h n)‖ :=
    norm_sub_rev _ _
  rw [h_norm_sub_comm]
  set Δ : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
    H1ComplToLp (I := I) (M := M) g u_h -
      smoothToLp (I := I) (M := M) g
        (smoothApproxSeq (I := I) (M := M) g hu_h n) with hΔ_def
  have h_Δ_coe_ae : (Δ : M → ℝ) =ᵐ[
      riemannianVolumeMeasure (I := I) (M := M) g]
      (fun x => u x -
        (smoothApproxSeq (I := I) (M := M) g hu_h n).toFun x) := by
    have h_sub := MeasureTheory.Lp.coeFn_sub
      (H1ComplToLp (I := I) (M := M) g u_h)
      (smoothToLp (I := I) (M := M) g
        (smoothApproxSeq (I := I) (M := M) g hu_h n))
    have h_smoothToLp_coe :
        (smoothToLp (I := I) (M := M) g
            (smoothApproxSeq (I := I) (M := M) g hu_h n) :
            Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) =ᵐ[
          riemannianVolumeMeasure (I := I) (M := M) g]
        (smoothApproxSeq (I := I) (M := M) g hu_h n).toFun :=
      MemLp.coeFn_toLp (smoothApproxSeq (I := I) (M := M) g hu_h n).memLp_two
    filter_upwards [h_sub, h_smoothToLp_coe] with x hx_sub hx_smoothToLp
    rw [hΔ_def, hx_sub, Pi.sub_apply, hx_smoothToLp]
  have h_norm_Δ : ‖Δ‖ = (eLpNorm (fun x => u x -
        (smoothApproxSeq (I := I) (M := M) g hu_h n).toFun x) 2
        (riemannianVolumeMeasure (I := I) (M := M) g)).toReal := by
    rw [Lp.norm_def]
    rw [eLpNorm_congr_ae h_Δ_coe_ae]
  rw [h_norm_Δ]
  have h_eLpNorm_finite : eLpNorm (fun x => u x -
      (smoothApproxSeq (I := I) (M := M) g hu_h n).toFun x) 2
      (riemannianVolumeMeasure (I := I) (M := M) g) ≠ ⊤ := by
    have h_le_half : eLpNorm (fun x => u x -
        (smoothApproxSeq (I := I) (M := M) g hu_h n).toFun x) 2
        (riemannianVolumeMeasure (I := I) (M := M) g) ≤
        ENNReal.ofReal (ε / 2) := h_eLpNorm_le
    refine ne_of_lt ?_
    exact lt_of_le_of_lt h_le_half ENNReal.ofReal_lt_top
  have h_toReal_le : (eLpNorm (fun x => u x -
      (smoothApproxSeq (I := I) (M := M) g hu_h n).toFun x) 2
      (riemannianVolumeMeasure (I := I) (M := M) g)).toReal ≤ ε / 2 := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_eLpNorm_le
    rw [ENNReal.toReal_ofReal hε_half_pos.le] at this
    exact this
  linarith

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma smoothScalarH1Inner_eq_lpInner_oneSubLap_right
    (g : SmoothRiemannianMetric I M) (v f : SmoothScalar g) :
    smoothScalarH1Inner (I := I) (M := M) v f =
      ⟪smoothToLp (I := I) (M := M) g f.oneSubLapClassical,
        smoothToLp (I := I) (M := M) g v⟫_ℝ := by
  rw [smoothScalarH1Inner_symm]
  exact smoothScalarH1Inner_eq_lpInner_oneSubLap f v

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma inner_h1Compl_smoothToH1Compl_eq_lpInner
    (g : SmoothRiemannianMetric I M)
    (u_h : H1Compl (I := I) (M := M) g) (f : SmoothScalar g) :
    ⟪u_h, smoothToH1Compl (I := I) (M := M) g f⟫_ℝ =
      ⟪smoothToLp (I := I) (M := M) g f.oneSubLapClassical,
        H1ComplToLp (I := I) (M := M) g u_h⟫_ℝ := by
  rw [real_inner_comm]
  have h_bilin :
      H1ComplBilin (I := I) (M := M) g
          (smoothToH1Compl (I := I) (M := M) g f) u_h =
        lpFunctionalCLM (I := I) (M := M) g
          (smoothToLp (I := I) (M := M) g f.oneSubLapClassical) u_h :=
    smoothToH1Compl_bilin_eq_lpFunctional f u_h
  have h_LHS : ⟪smoothToH1Compl (I := I) (M := M) g f, u_h⟫_ℝ =
      H1ComplBilin (I := I) (M := M) g
        (smoothToH1Compl (I := I) (M := M) g f) u_h := rfl
  rw [h_LHS, h_bilin]
  rw [lpFunctionalCLM_apply]
  exact real_inner_comm _ _


private lemma inner_smoothToH1Compl_limit_eq_u_h
    (g : SmoothRiemannianMetric I M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    {u_star : H1Compl g}
    (h_tendsto_star : Tendsto (fun n => smoothToH1Compl (I := I) (M := M) g
        (smoothApproxSeq (I := I) (M := M) g hu_h n)) atTop (𝓝 u_star))
    (f : SmoothScalar g) :
    ⟪smoothToH1Compl (I := I) (M := M) g f, u_star⟫_ℝ =
      ⟪smoothToH1Compl (I := I) (M := M) g f, u_h⟫_ℝ := by
  classical
  have h_inner_star_lim : Tendsto (fun n =>
      ⟪smoothToH1Compl (I := I) (M := M) g f,
        smoothToH1Compl (I := I) (M := M) g
          (smoothApproxSeq (I := I) (M := M) g hu_h n)⟫_ℝ) atTop
        (𝓝 ⟪smoothToH1Compl (I := I) (M := M) g f, u_star⟫_ℝ) :=
    Tendsto.inner tendsto_const_nhds h_tendsto_star
  have h_rewrite : ∀ n,
      ⟪smoothToH1Compl (I := I) (M := M) g f,
        smoothToH1Compl (I := I) (M := M) g
          (smoothApproxSeq (I := I) (M := M) g hu_h n)⟫_ℝ =
      ⟪smoothToLp (I := I) (M := M) g f.oneSubLapClassical,
        smoothToLp (I := I) (M := M) g
          (smoothApproxSeq (I := I) (M := M) g hu_h n)⟫_ℝ := by
    intro n
    rw [inner_smoothToH1Compl_smoothToH1Compl]
    rw [smoothScalarH1Inner_symm]
    exact smoothScalarH1Inner_eq_lpInner_oneSubLap_right (I := I) (M := M) g
      (smoothApproxSeq (I := I) (M := M) g hu_h n) f
  have h_lp_tendsto :=
    smoothToLp_smoothApproxSeq_tendsto (I := I) (M := M) g hu_h
  have h_inner_lp_lim : Tendsto (fun n =>
      ⟪smoothToLp (I := I) (M := M) g f.oneSubLapClassical,
        smoothToLp (I := I) (M := M) g
          (smoothApproxSeq (I := I) (M := M) g hu_h n)⟫_ℝ) atTop
        (𝓝 ⟪smoothToLp (I := I) (M := M) g f.oneSubLapClassical,
          H1ComplToLp (I := I) (M := M) g u_h⟫_ℝ) :=
    Tendsto.inner tendsto_const_nhds h_lp_tendsto
  have h_rewrite_func : (fun n =>
      ⟪smoothToH1Compl (I := I) (M := M) g f,
        smoothToH1Compl (I := I) (M := M) g
          (smoothApproxSeq (I := I) (M := M) g hu_h n)⟫_ℝ) =
      (fun n =>
        ⟪smoothToLp (I := I) (M := M) g f.oneSubLapClassical,
          smoothToLp (I := I) (M := M) g
            (smoothApproxSeq (I := I) (M := M) g hu_h n)⟫_ℝ) := by
    funext n; exact h_rewrite n
  rw [h_rewrite_func] at h_inner_star_lim
  have h_LHS_eq : ⟪smoothToH1Compl (I := I) (M := M) g f, u_star⟫_ℝ =
      ⟪smoothToLp (I := I) (M := M) g f.oneSubLapClassical,
        H1ComplToLp (I := I) (M := M) g u_h⟫_ℝ :=
    tendsto_nhds_unique h_inner_star_lim h_inner_lp_lim
  have h_RHS_eq : ⟪smoothToH1Compl (I := I) (M := M) g f, u_h⟫_ℝ =
      ⟪smoothToLp (I := I) (M := M) g f.oneSubLapClassical,
        H1ComplToLp (I := I) (M := M) g u_h⟫_ℝ := by
    have h_uh_f := inner_h1Compl_smoothToH1Compl_eq_lpInner (I := I) (M := M) g u_h f
    rw [← h_uh_f]
    exact real_inner_comm _ _
  rw [h_LHS_eq, h_RHS_eq]

theorem smoothApproxSeq_tendsto_h1Compl
    (g : SmoothRiemannianMetric I M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) :
    Tendsto (fun n =>
      smoothToH1Compl (I := I) (M := M) g
        (FChartResidualDensityIdentification.smoothApproxSeq
          (I := I) (M := M) g hu_h n))
      atTop (𝓝 u_h) := by
  classical
  obtain ⟨u_star, h_tendsto_star⟩ :=
    smoothToH1Compl_smoothApproxSeq_has_limit (I := I) (M := M) g hu_h
  suffices h_eq : u_star = u_h by
    convert h_tendsto_star using 2
    exact h_eq.symm
  apply ext_inner_left ℝ
  intro w
  have hL_cont : Continuous (fun w => ⟪w, u_star⟫_ℝ) :=
    ((innerSL ℝ (E := H1Compl g)).flip u_star).continuous
  have hR_cont : Continuous (fun w => ⟪w, u_h⟫_ℝ) :=
    ((innerSL ℝ (E := H1Compl g)).flip u_h).continuous
  have hLR_smooth :
      (fun w => ⟪w, u_star⟫_ℝ) ∘ (smoothToH1Compl (I := I) (M := M) g) =
        (fun w => ⟪w, u_h⟫_ℝ) ∘ (smoothToH1Compl (I := I) (M := M) g) := by
    funext f
    exact inner_smoothToH1Compl_limit_eq_u_h (I := I) (M := M) g hu_h h_tendsto_star f
  exact congrFun
    ((denseRange_smoothToH1Compl (I := I) (M := M) g).equalizer
      hL_cont hR_cont hLR_smooth) w

end SmoothApproxSeqH1ComplTendsto
end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Regularity/SmoothApproxSeq/H1ComplTendsto.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Regularity/SmoothApproxSeq/Identification.lean ======
section



noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace SmoothApproxSeqIdentification

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
  hiding chartTargetEuclid chartTargetEuclid_isOpen
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl
open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainChartData
open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainSmoothMul
open DifferentialGeometry.Analysis.Laplacian.DiffChartBilinearH1Compl
open DifferentialGeometry.Analysis.Laplacian.DiffChartBilinearH1ComplResidual
open DifferentialGeometry.Analysis.Laplacian.FChartResidualDensityIdentification
open DifferentialGeometry.Analysis.Laplacian.SmoothApproxSeqH1ComplTendsto
open DifferentialGeometry.Analysis.Sobolev.Chart

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma eLpNorm_le_wkpNorm_one_two
    (u : EuclN → ℝ) (Ω : Set EuclN) :
    eLpNorm u 2 ((volume : Measure EuclN).restrict Ω) ≤
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) 1 2 u Ω := by
  classical
  have h_iter_eq :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iterWeakPartial
        (d := Module.finrank ℝ E) (p := 2) 0 (fun i : Fin 0 => i.elim0) u Ω = u :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.iterWeakPartial_zero
      (d := Module.finrank ℝ E) (p := 2) (fun i : Fin 0 => i.elim0) u Ω
  have h_zero_le :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.eLpNorm_iterWeakPartial_le_wkpNorm
      (d := Module.finrank ℝ E) (k := 1) (p := 2) u Ω 0 (by norm_num : (0 : ℕ) ≤ 1)
      (fun i : Fin 0 => i.elim0)
  rw [h_iter_eq] at h_zero_le
  exact h_zero_le

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma eLpNorm_tendsto_zero_of_wkpNorm_one_two_tendsto_zero
    {u : ℕ → EuclN → ℝ} {F_lim : EuclN → ℝ} {Ω : Set EuclN}
    (h_tendsto : Tendsto (fun n =>
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) 1 2
          (fun y => u n y - F_lim y) Ω)
      atTop (𝓝 0)) :
    Tendsto (fun n =>
      eLpNorm (fun y => u n y - F_lim y) 2
        ((volume : Measure EuclN).restrict Ω))
      atTop (𝓝 0) := by
  classical
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun _ => (0 : ℝ≥0∞)) (h := fun n =>
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) 1 2
        (fun y => u n y - F_lim y) Ω)
    tendsto_const_nhds h_tendsto
    (fun _ => zero_le)
    (fun n => eLpNorm_le_wkpNorm_one_two (fun y => u n y - F_lim y) Ω)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
private lemma volume_restrict_chartTarget_absolutelyContinuous_weighted
    (g : SmoothRiemannianMetric I M) (α : M) :
    (volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α) ≪
      (chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  intro A hA
  have h_chartTarget_meas : MeasurableSet
      (chartTargetEuclid (I := I) (M := M) α) :=
    (chartTargetEuclid_isOpen (I := I) (M := M) α).measurableSet
  unfold chartPulledWeightedMeasure at hA
  rw [show ((volume : Measure EuclN).withDensity
        (fun y => ENNReal.ofReal (densityOnEuclid (I := I) g α y))).restrict
        (chartTargetEuclid (I := I) (M := M) α) =
      ((volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α)).withDensity
        (fun y => ENNReal.ofReal (densityOnEuclid (I := I) g α y))
    from MeasureTheory.restrict_withDensity h_chartTarget_meas _] at hA
  rw [MeasureTheory.withDensity_apply_eq_zero'
    (μ := (volume : Measure EuclN).restrict
      (chartTargetEuclid (I := I) (M := M) α))
    (f := fun y : EuclN => ENNReal.ofReal (densityOnEuclid (I := I) g α y))
    (ENNReal.measurable_ofReal.comp_aemeasurable
      ((densityOnEuclid_continuousOn (I := I) g α).aemeasurable h_chartTarget_meas))]
    at hA
  rw [Measure.restrict_apply' h_chartTarget_meas]
  rw [Measure.restrict_apply' h_chartTarget_meas] at hA
  refine MeasureTheory.measure_mono_null ?_ hA
  intro y ⟨hy_A, hy_chart⟩
  refine ⟨⟨?_, hy_A⟩, hy_chart⟩
  have h_pos : 0 < densityOnEuclid (I := I) g α y :=
    densityOnEuclid_pos (I := I) g α hy_chart
  exact (ENNReal.ofReal_pos.mpr h_pos).ne'

omit [NeZero (Module.finrank ℝ E)] in
private lemma exists_subseq_ae_volume_restrict
    (g : SmoothRiemannianMetric I M) (α : M)
    {v : ℕ → SmoothScalar g} {F_lim : EuclN → ℝ}
    (h_tendsto : Tendsto (fun n =>
      eLpNorm (fun y =>
          smoothFChartResidual (I := I) (M := M) g α (v n) y - F_lim y) 2
        ((volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α)))
      atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ᵐ y ∂((volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)),
        Tendsto (fun n =>
          smoothFChartResidual (I := I) (M := M) g α (v (σ n)) y) atTop
          (𝓝 (F_lim y)) := by
  classical
  have h_tim : TendstoInMeasure
      ((volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α))
      (fun n => smoothFChartResidual (I := I) (M := M) g α (v n))
      atTop F_lim :=
    MeasureTheory.tendstoInMeasure_of_tendsto_eLpNorm
      (μ := (volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α))
      (p := 2) (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      h_tendsto
  exact h_tim.exists_seq_tendsto_ae

omit [NeZero (Module.finrank ℝ E)] in
private lemma exists_subseq_ae_weighted_restrict
    (g : SmoothRiemannianMetric I M) (α : M)
    {v : ℕ → SmoothScalar g} {F : EuclN → ℝ}
    (h_tendsto : Tendsto (fun n =>
      eLpNorm (fun y =>
          smoothFChartResidual (I := I) (M := M) g α (v n) y - F y) 2
        ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α)))
      atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ᵐ y ∂((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)),
        Tendsto (fun n =>
          smoothFChartResidual (I := I) (M := M) g α (v (σ n)) y) atTop
          (𝓝 (F y)) := by
  classical
  have h_tim : TendstoInMeasure
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α))
      (fun n => smoothFChartResidual (I := I) (M := M) g α (v n))
      atTop F :=
    MeasureTheory.tendstoInMeasure_of_tendsto_eLpNorm
      (μ := (chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α))
      (p := 2) (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      h_tendsto
  exact h_tim.exists_seq_tendsto_ae

theorem smoothApproxSeq_smoothFChartResidual_limit_eq_fChartResidual
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) :
    ∀ F_lim : EuclN → ℝ,
      Tendsto (fun n =>
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) 1 2
          (fun y =>
            smoothFChartResidual (I := I) (M := M) g α
              (smoothApproxSeq (I := I) (M := M) g hu_h n) y -
            F_lim y)
          (chartTargetEuclid (I := I) (M := M) α))
        atTop (𝓝 0) →
      F_lim =ᵐ[(volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)]
        DifferentialGeometry.Analysis.Laplacian.DiffChartBilinearH1Compl.fChartResidual
          (I := I) (M := M) g α u_h := by
  classical
  intro F_lim h_wkp_tendsto
  set v : ℕ → SmoothScalar g := fun n =>
    smoothApproxSeq (I := I) (M := M) g hu_h n with hv_def
  have h_eLpNorm_volume_tendsto :
      Tendsto (fun n =>
        eLpNorm (fun y =>
            smoothFChartResidual (I := I) (M := M) g α (v n) y - F_lim y) 2
          ((volume : Measure EuclN).restrict
            (chartTargetEuclid (I := I) (M := M) α)))
        atTop (𝓝 0) :=
    eLpNorm_tendsto_zero_of_wkpNorm_one_two_tendsto_zero
      (u := fun n => smoothFChartResidual (I := I) (M := M) g α (v n))
      (F_lim := F_lim)
      (Ω := chartTargetEuclid (I := I) (M := M) α)
      h_wkp_tendsto
  have h_h1Compl_tendsto : Tendsto (fun n =>
      smoothToH1Compl (I := I) (M := M) g (v n))
      atTop (𝓝 u_h) :=
    smoothApproxSeq_tendsto_h1Compl (I := I) (M := M) g hu_h
  have h_eLpNorm_weighted_tendsto :
      Tendsto (fun n =>
        eLpNorm (fun y =>
            smoothFChartResidual (I := I) (M := M) g α (v n) y -
            DifferentialGeometry.Analysis.Laplacian.DiffChartBilinearH1Compl.fChartResidual
              (I := I) (M := M) g α u_h y) 2
          ((chartPulledWeightedMeasure (I := I) g α).restrict
            (chartTargetEuclid (I := I) (M := M) α)))
        atTop (𝓝 0) :=
    smoothFChartResidual_tendsto_fChartResidual_lp_weighted
      (I := I) (M := M) g α v h_h1Compl_tendsto
  obtain ⟨σ, hσ_strict, hσ_ae⟩ :=
    exists_subseq_ae_volume_restrict (I := I) (M := M) g α
      (v := v) (F_lim := F_lim) h_eLpNorm_volume_tendsto
  have h_eLpNorm_weighted_subseq :
      Tendsto (fun n =>
        eLpNorm (fun y =>
            smoothFChartResidual (I := I) (M := M) g α (v (σ n)) y -
            DifferentialGeometry.Analysis.Laplacian.DiffChartBilinearH1Compl.fChartResidual
              (I := I) (M := M) g α u_h y) 2
          ((chartPulledWeightedMeasure (I := I) g α).restrict
            (chartTargetEuclid (I := I) (M := M) α)))
        atTop (𝓝 0) :=
    h_eLpNorm_weighted_tendsto.comp hσ_strict.tendsto_atTop
  obtain ⟨τ, hτ_strict, hτ_ae⟩ :=
    exists_subseq_ae_weighted_restrict (I := I) (M := M) g α
      (v := fun n => v (σ n))
      (F := DifferentialGeometry.Analysis.Laplacian.DiffChartBilinearH1Compl.fChartResidual
        (I := I) (M := M) g α u_h)
      h_eLpNorm_weighted_subseq
  have h_volume_ae_σ_τ :
      ∀ᵐ y ∂((volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)),
        Tendsto (fun n =>
          smoothFChartResidual (I := I) (M := M) g α (v (σ (τ n))) y) atTop
          (𝓝 (F_lim y)) := by
    filter_upwards [hσ_ae] with y hy
    exact hy.comp hτ_strict.tendsto_atTop
  have h_vol_abs : (volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α) ≪
      (chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α) :=
    volume_restrict_chartTarget_absolutelyContinuous_weighted
      (I := I) (M := M) g α
  have h_volume_ae_σ_τ_fChart :
      ∀ᵐ y ∂((volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)),
        Tendsto (fun n =>
          smoothFChartResidual (I := I) (M := M) g α (v (σ (τ n))) y) atTop
          (𝓝 ((DifferentialGeometry.Analysis.Laplacian.DiffChartBilinearH1Compl.fChartResidual
              (I := I) (M := M) g α u_h) y)) :=
    h_vol_abs.ae_le hτ_ae
  filter_upwards [h_volume_ae_σ_τ, h_volume_ae_σ_τ_fChart]
    with y h_to_Flim h_to_fChart
  exact tendsto_nhds_unique h_to_Flim h_to_fChart

end SmoothApproxSeqIdentification
end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Regularity/SmoothApproxSeq/Identification.lean ======
