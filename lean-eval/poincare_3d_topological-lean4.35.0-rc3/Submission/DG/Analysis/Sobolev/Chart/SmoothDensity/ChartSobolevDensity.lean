-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Sobolev/Chart/ChartTransition/Transition.lean, DifferentialGeometry/Analysis/Sobolev/Chart/SmoothDensity/ChartSobolevDensity.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Sobolev.Chart.ChartTransition.ChartPullbackSmooth
import Submission.DG.Analysis.Sobolev.Euclidean.Density
import Submission.DG.Analysis.Sobolev.Chart.SmoothDensity.Defs
import Submission.DG.Analysis.Sobolev.Chart.BanachCompleteness.CompletenessLp
import Submission.DG.Analysis.Sobolev.Euclidean.Multiplication.Multiply
import Submission.DG.Analysis.Sobolev.Euclidean.ChainRule.CompChainRuleK

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Chart/ChartTransition/Transition.lean ======
section



noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold Function Metric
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

omit [IsManifold I ∞ M] in
private lemma chartTransitionEuclid_comp_eq_id_on_overlap
    (γ α : M) {y : EuclN}
    (hy : y ∈ chartOverlapEuclid (I := I) (M := M) γ α) :
    (fun z => chartTransitionEuclid (I := I) (M := M) α γ
        (chartTransitionEuclid (I := I) (M := M) γ α z)) y = y :=
  chartTransitionEuclid_left_inv (I := I) (M := M) γ α hy

omit [IsManifold I ∞ M] in
private lemma chartTransitionEuclid_comp_eventuallyEq_id
    [I.Boundaryless]
    (γ α : M) {y : EuclN}
    (hy : y ∈ chartOverlapEuclid (I := I) (M := M) γ α) :
    (fun z => chartTransitionEuclid (I := I) (M := M) α γ
        (chartTransitionEuclid (I := I) (M := M) γ α z))
      =ᶠ[𝓝 y] (fun z : EuclN => z) := by
  have h_open : IsOpen (chartOverlapEuclid (I := I) (M := M) γ α) :=
    chartOverlapEuclid_isOpen (I := I) (M := M) γ α
  refine Filter.eventually_of_mem (h_open.mem_nhds hy) ?_
  intro z hz
  exact chartTransitionEuclid_left_inv (I := I) (M := M) γ α hz

private lemma chartTransitionEuclid_differentiableAt_of_mem
    [I.Boundaryless]
    (γ α : M) {y : EuclN}
    (hy : y ∈ chartOverlapEuclid (I := I) (M := M) γ α) :
    DifferentiableAt ℝ (chartTransitionEuclid (I := I) (M := M) γ α) y := by
  have h_open : IsOpen (chartOverlapEuclid (I := I) (M := M) γ α) :=
    chartOverlapEuclid_isOpen (I := I) (M := M) γ α
  have h_smooth : ContDiffOn ℝ (⊤ : ℕ∞)
      (chartTransitionEuclid (I := I) (M := M) γ α)
      (chartOverlapEuclid (I := I) (M := M) γ α) :=
    chartTransitionEuclid_contDiffOn_overlap (I := I) (M := M) γ α
  have h_diffOn : DifferentiableOn ℝ
      (chartTransitionEuclid (I := I) (M := M) γ α)
      (chartOverlapEuclid (I := I) (M := M) γ α) :=
    h_smooth.differentiableOn (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)
  have h_diffWithin : DifferentiableWithinAt ℝ
      (chartTransitionEuclid (I := I) (M := M) γ α)
      (chartOverlapEuclid (I := I) (M := M) γ α) y :=
    h_diffOn y hy
  exact h_diffWithin.differentiableAt (h_open.mem_nhds hy)

private lemma chartTransitionEuclid_det_fderiv_ne_zero
    [I.Boundaryless]
    (γ α : M) {y : EuclN}
    (hy : y ∈ chartOverlapEuclid (I := I) (M := M) γ α) :
    (fderiv ℝ (chartTransitionEuclid (I := I) (M := M) γ α) y).det ≠ 0 := by
  classical
  have h_T_in : chartTransitionEuclid (I := I) (M := M) γ α y ∈
      chartOverlapEuclid (I := I) (M := M) α γ :=
    chartTransitionEuclid_mapsTo_overlap (I := I) (M := M) γ α hy
  have h_diff_T_γα : DifferentiableAt ℝ
      (chartTransitionEuclid (I := I) (M := M) γ α) y :=
    chartTransitionEuclid_differentiableAt_of_mem (I := I) (M := M) γ α hy
  have h_diff_T_αγ : DifferentiableAt ℝ
      (chartTransitionEuclid (I := I) (M := M) α γ)
      (chartTransitionEuclid (I := I) (M := M) γ α y) :=
    chartTransitionEuclid_differentiableAt_of_mem (I := I) (M := M) α γ h_T_in
  have h_fderiv_comp :
      fderiv ℝ (fun z => chartTransitionEuclid (I := I) (M := M) α γ
          (chartTransitionEuclid (I := I) (M := M) γ α z)) y =
        (fderiv ℝ (chartTransitionEuclid (I := I) (M := M) α γ)
            (chartTransitionEuclid (I := I) (M := M) γ α y)).comp
          (fderiv ℝ (chartTransitionEuclid (I := I) (M := M) γ α) y) :=
    fderiv_comp y h_diff_T_αγ h_diff_T_γα
  have h_evt : (fun z => chartTransitionEuclid (I := I) (M := M) α γ
        (chartTransitionEuclid (I := I) (M := M) γ α z))
      =ᶠ[𝓝 y] (fun z : EuclN => z) :=
    chartTransitionEuclid_comp_eventuallyEq_id (I := I) (M := M) γ α hy
  have h_fderiv_id :
      fderiv ℝ (fun z => chartTransitionEuclid (I := I) (M := M) α γ
          (chartTransitionEuclid (I := I) (M := M) γ α z)) y =
        ContinuousLinearMap.id ℝ EuclN := by
    rw [h_evt.fderiv_eq]
    exact fderiv_fun_id
  have h_comp_eq :
      (fderiv ℝ (chartTransitionEuclid (I := I) (M := M) α γ)
          (chartTransitionEuclid (I := I) (M := M) γ α y)).comp
        (fderiv ℝ (chartTransitionEuclid (I := I) (M := M) γ α) y) =
      ContinuousLinearMap.id ℝ EuclN := by
    rw [← h_fderiv_comp]; exact h_fderiv_id
  have h_det_comp : (fderiv ℝ (chartTransitionEuclid (I := I) (M := M) α γ)
          (chartTransitionEuclid (I := I) (M := M) γ α y)).det *
      (fderiv ℝ (chartTransitionEuclid (I := I) (M := M) γ α) y).det = 1 := by
    have h_lin :
        ((fderiv ℝ (chartTransitionEuclid (I := I) (M := M) α γ)
            (chartTransitionEuclid (I := I) (M := M) γ α y)).comp
          (fderiv ℝ (chartTransitionEuclid (I := I) (M := M) γ α) y) :
              EuclN →ₗ[ℝ] EuclN) =
        ((fderiv ℝ (chartTransitionEuclid (I := I) (M := M) α γ)
            (chartTransitionEuclid (I := I) (M := M) γ α y) :
              EuclN →ₗ[ℝ] EuclN)).comp
          ((fderiv ℝ (chartTransitionEuclid (I := I) (M := M) γ α) y) :
              EuclN →ₗ[ℝ] EuclN) := rfl
    have h_det_id : ((ContinuousLinearMap.id ℝ EuclN) : EuclN →ₗ[ℝ] EuclN).det = 1 := by
      change LinearMap.det (LinearMap.id : EuclN →ₗ[ℝ] EuclN) = 1
      exact LinearMap.det_id
    have h_det_comp_lin :
        LinearMap.det
          (((fderiv ℝ (chartTransitionEuclid (I := I) (M := M) α γ)
              (chartTransitionEuclid (I := I) (M := M) γ α y)) :
                EuclN →ₗ[ℝ] EuclN).comp
            ((fderiv ℝ (chartTransitionEuclid (I := I) (M := M) γ α) y) :
                EuclN →ₗ[ℝ] EuclN)) =
          LinearMap.det
            ((fderiv ℝ (chartTransitionEuclid (I := I) (M := M) α γ)
              (chartTransitionEuclid (I := I) (M := M) γ α y)) :
                EuclN →ₗ[ℝ] EuclN) *
          LinearMap.det
            ((fderiv ℝ (chartTransitionEuclid (I := I) (M := M) γ α) y) :
                EuclN →ₗ[ℝ] EuclN) :=
      LinearMap.det_comp _ _
    have hcomp_det :
        LinearMap.det
          (((fderiv ℝ (chartTransitionEuclid (I := I) (M := M) α γ)
              (chartTransitionEuclid (I := I) (M := M) γ α y)).comp
            (fderiv ℝ (chartTransitionEuclid (I := I) (M := M) γ α) y)) :
              EuclN →ₗ[ℝ] EuclN) =
          LinearMap.det ((ContinuousLinearMap.id ℝ EuclN) : EuclN →ₗ[ℝ] EuclN) := by
      rw [h_comp_eq]
    rw [h_lin, h_det_comp_lin, h_det_id] at hcomp_det
    change (fderiv ℝ (chartTransitionEuclid (I := I) (M := M) α γ)
        (chartTransitionEuclid (I := I) (M := M) γ α y)).det *
        (fderiv ℝ (chartTransitionEuclid (I := I) (M := M) γ α) y).det = 1
    exact hcomp_det
  intro h_zero
  rw [h_zero, mul_zero] at h_det_comp
  exact zero_ne_one h_det_comp

private lemma abs_det_fderiv_chartTransitionEuclid_continuousOn
    [I.Boundaryless]
    (γ α : M) :
    ContinuousOn (fun y => |(fderiv ℝ (chartTransitionEuclid (I := I) (M := M) γ α) y).det|)
      (chartOverlapEuclid (I := I) (M := M) γ α) := by
  have h_open : IsOpen (chartOverlapEuclid (I := I) (M := M) γ α) :=
    chartOverlapEuclid_isOpen (I := I) (M := M) γ α
  have h_smooth : ContDiffOn ℝ (⊤ : ℕ∞)
      (chartTransitionEuclid (I := I) (M := M) γ α)
      (chartOverlapEuclid (I := I) (M := M) γ α) :=
    chartTransitionEuclid_contDiffOn_overlap (I := I) (M := M) γ α
  have h_cont_fderiv : ContinuousOn
      (fderiv ℝ (chartTransitionEuclid (I := I) (M := M) γ α))
      (chartOverlapEuclid (I := I) (M := M) γ α) :=
    h_smooth.continuousOn_fderiv_of_isOpen h_open
      (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  have h_cont_det : Continuous (fun A : EuclN →L[ℝ] EuclN => A.det) :=
    ContinuousLinearMap.continuous_det
  have h_cont_abs : Continuous (fun r : ℝ => |r|) := continuous_abs
  exact (h_cont_abs.comp h_cont_det).continuousOn.comp h_cont_fderiv (Set.mapsTo_univ _ _)

private lemma chartTransitionEuclid_continuousOn_overlap
    (γ α : M) :
    ContinuousOn (chartTransitionEuclid (I := I) (M := M) γ α)
      (chartOverlapEuclid (I := I) (M := M) γ α) :=
  (chartTransitionEuclid_contDiffOn_overlap (I := I) (M := M) γ α).continuousOn

theorem chartTransition_smoothDiffeoBoundedAtOrder
    [I.Boundaryless]
    (γ α : M)
    {K : Set M} (hK_compact : IsCompact K)
    (hK_γ : K ⊆ (chartAt H γ).source)
    (hK_α : K ⊆ (chartAt H α).source)
    (kmax : ℕ) :
    ∃ (Ω_γα Ω_αγ : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
      (_hΩ_γα : IsOpen Ω_γα) (_hΩ_αγ : IsOpen Ω_αγ),
      ((toEuclidean : E ≃L[ℝ] _) ∘ extChartAt I γ) '' K ⊆ Ω_γα ∧
      ∃ (Φ : DifferentialGeometry.Analysis.Sobolev.Euclidean.SmoothDiffeoBoundedAtOrder
          (Module.finrank ℝ E) Ω_γα Ω_αγ kmax),
        ∀ x ∈ K,
          Φ.toFun ((toEuclidean ∘ extChartAt I γ) x) =
            (toEuclidean ∘ extChartAt I α) x := by
  classical
  set K_E_γ : Set EuclN :=
    (fun x : M => (toEuclidean (E := E)) (extChartAt I γ x)) '' K with hKEγ_def
  set K_E_α : Set EuclN :=
    (fun x : M => (toEuclidean (E := E)) (extChartAt I α x)) '' K with hKEα_def
  have hKEγ_compact : IsCompact K_E_γ :=
    kEuclid_compact (I := I) (M := M) γ hK_compact hK_γ
  have hKEγ_subset_overlap_γα : K_E_γ ⊆ chartOverlapEuclid (I := I) (M := M) γ α :=
    kEuclid_subset_overlap (I := I) (M := M) γ α hK_γ hK_α
  have hOverlap_γα_open : IsOpen (chartOverlapEuclid (I := I) (M := M) γ α) :=
    chartOverlapEuclid_isOpen (I := I) (M := M) γ α
  have hKEα_compact : IsCompact K_E_α :=
    kEuclid_compact (I := I) (M := M) α hK_compact hK_α
  have hKEα_subset_overlap_αγ : K_E_α ⊆ chartOverlapEuclid (I := I) (M := M) α γ :=
    kEuclid_subset_overlap (I := I) (M := M) α γ hK_α hK_γ
  have hOverlap_αγ_open : IsOpen (chartOverlapEuclid (I := I) (M := M) α γ) :=
    chartOverlapEuclid_isOpen (I := I) (M := M) α γ
  obtain ⟨δ_γ, η_γ, hδ_γ_pos, hδγ_subset, hη_γ_smooth, hη_γ_compact, hη_γ_range,
      hη_γ_one, hη_γ_support⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.exists_smooth_cutoff_with_neighborhood
      (d := Module.finrank ℝ E)
      hKEγ_compact hOverlap_γα_open hKEγ_subset_overlap_γα
  have hδ_γ_half_pos : 0 < δ_γ / 2 := by linarith
  set Ω_γα : Set EuclN := Metric.thickening (δ_γ / 2) K_E_γ with hΩγα_def
  have hΩγα_open : IsOpen Ω_γα := Metric.isOpen_thickening
  have hKEγ_subset_Ωγα : K_E_γ ⊆ Ω_γα := Metric.self_subset_thickening hδ_γ_half_pos K_E_γ
  have hΩγα_closure_subset_cthick_half :
      closure Ω_γα ⊆ Metric.cthickening (δ_γ / 2) K_E_γ :=
    Metric.closure_thickening_subset_cthickening (δ_γ / 2) K_E_γ
  have hcthick_half_subset_full :
      Metric.cthickening (δ_γ / 2) K_E_γ ⊆ Metric.cthickening δ_γ K_E_γ :=
    Metric.cthickening_mono (by linarith : δ_γ / 2 ≤ δ_γ) K_E_γ
  have hΩγα_closure_subset_cthick :
      closure Ω_γα ⊆ Metric.cthickening δ_γ K_E_γ :=
    hΩγα_closure_subset_cthick_half.trans hcthick_half_subset_full
  have hΩγα_closure_subset_overlap : closure Ω_γα ⊆ chartOverlapEuclid (I := I) (M := M) γ α :=
    hΩγα_closure_subset_cthick.trans hδγ_subset
  have hcthick_compact : IsCompact (Metric.cthickening (δ_γ / 2) K_E_γ) :=
    hKEγ_compact.cthickening
  have hΩγα_closure_compact : IsCompact (closure Ω_γα) :=
    hcthick_compact.of_isClosed_subset isClosed_closure hΩγα_closure_subset_cthick_half
  have hΩγα_subset_cthick : Ω_γα ⊆ Metric.cthickening δ_γ K_E_γ := by
    refine subset_trans (Metric.thickening_subset_cthickening (δ_γ / 2) K_E_γ) ?_
    exact hcthick_half_subset_full
  set c_γ : EuclN := chartCenterEuclid (I := I) (M := M) α with hcγ_def
  set T_γα : EuclN → EuclN :=
    chartTransitionExtended (I := I) (M := M) γ α η_γ c_γ with hTγα_def
  have hT_γα_smooth : ContDiff ℝ (⊤ : ℕ∞) T_γα :=
    chartTransitionExtended_contDiff (I := I) (M := M) γ α
      hη_γ_smooth hη_γ_support c_γ
  have hT_γα_eq_on_Ωγα : ∀ y ∈ Ω_γα,
      T_γα y = chartTransitionEuclid (I := I) (M := M) γ α y := by
    intro y hy
    have hy_cthick : y ∈ Metric.cthickening δ_γ K_E_γ := hΩγα_subset_cthick hy
    have hηy : η_γ y = 1 := hη_γ_one y hy_cthick
    exact chartTransitionExtended_eq_chartTransition_on_eta_eq_one
      (I := I) (M := M) γ α c_γ hηy
  have hT_γα_image_eq :
      T_γα '' Ω_γα = (chartTransitionEuclid (I := I) (M := M) γ α) '' Ω_γα := by
    apply Set.image_congr
    exact hT_γα_eq_on_Ωγα
  set Ω_αγ : Set EuclN :=
    (chartTransitionEuclid (I := I) (M := M) γ α) '' Ω_γα with hΩαγ_def
  have hΩαγ_subset_overlap_αγ : Ω_αγ ⊆ chartOverlapEuclid (I := I) (M := M) α γ := by
    intro z hz
    rcases hz with ⟨y, hy_Ωγα, hyz⟩
    have hy_overlap : y ∈ chartOverlapEuclid (I := I) (M := M) γ α := by
      have : y ∈ closure Ω_γα := subset_closure hy_Ωγα
      exact hΩγα_closure_subset_overlap this
    rw [← hyz]
    exact chartTransitionEuclid_mapsTo_overlap (I := I) (M := M) γ α hy_overlap
  have hΩαγ_eq_preimage :
      Ω_αγ = (chartTransitionEuclid (I := I) (M := M) α γ ⁻¹' Ω_γα) ∩
              chartOverlapEuclid (I := I) (M := M) α γ := by
    ext z
    refine ⟨?_, ?_⟩
    · intro hz
      rcases hz with ⟨y, hy_Ωγα, hyz⟩
      have hy_overlap : y ∈ chartOverlapEuclid (I := I) (M := M) γ α := by
        have hy_cl : y ∈ closure Ω_γα := subset_closure hy_Ωγα
        exact hΩγα_closure_subset_overlap hy_cl
      have hz_overlap : z ∈ chartOverlapEuclid (I := I) (M := M) α γ := by
        rw [← hyz]
        exact chartTransitionEuclid_mapsTo_overlap (I := I) (M := M) γ α hy_overlap
      refine ⟨?_, hz_overlap⟩
      have h_inv : chartTransitionEuclid (I := I) (M := M) α γ z = y := by
        rw [← hyz]
        exact chartTransitionEuclid_left_inv (I := I) (M := M) γ α hy_overlap
      simp only [Set.mem_preimage, h_inv]
      exact hy_Ωγα
    · rintro ⟨hz_pre, hz_overlap⟩
      simp only [Set.mem_preimage] at hz_pre
      have h_T_αγ_z_overlap : chartTransitionEuclid (I := I) (M := M) α γ z ∈
          chartOverlapEuclid (I := I) (M := M) γ α := by
        have : chartTransitionEuclid (I := I) (M := M) α γ z ∈ closure Ω_γα :=
          subset_closure hz_pre
        exact hΩγα_closure_subset_overlap this
      have h_left_inv :
          chartTransitionEuclid (I := I) (M := M) γ α
            (chartTransitionEuclid (I := I) (M := M) α γ z) = z :=
        chartTransitionEuclid_left_inv (I := I) (M := M) α γ hz_overlap
      refine ⟨chartTransitionEuclid (I := I) (M := M) α γ z, hz_pre, h_left_inv⟩
  have hT_αγ_continuousOn :
      ContinuousOn (chartTransitionEuclid (I := I) (M := M) α γ)
        (chartOverlapEuclid (I := I) (M := M) α γ) :=
    chartTransitionEuclid_continuousOn_overlap (I := I) (M := M) α γ
  have hΩαγ_open : IsOpen Ω_αγ := by
    rw [hΩαγ_eq_preimage]
    rw [Set.inter_comm]
    exact hT_αγ_continuousOn.isOpen_inter_preimage hOverlap_αγ_open hΩγα_open
  set L_αγ : Set EuclN :=
    (chartTransitionEuclid (I := I) (M := M) γ α) '' (closure Ω_γα) with hLαγ_def
  have hL_αγ_compact : IsCompact L_αγ :=
    hΩγα_closure_compact.image_of_continuousOn
      ((chartTransitionEuclid_continuousOn_overlap (I := I) (M := M) γ α).mono
        hΩγα_closure_subset_overlap)
  have hL_αγ_subset_overlap_αγ : L_αγ ⊆ chartOverlapEuclid (I := I) (M := M) α γ := by
    intro z hz
    rcases hz with ⟨y, hy_cl, hyz⟩
    rw [← hyz]
    exact chartTransitionEuclid_mapsTo_overlap (I := I) (M := M) γ α
      (hΩγα_closure_subset_overlap hy_cl)
  have hΩαγ_subset_Lαγ : Ω_αγ ⊆ L_αγ := by
    intro z hz
    rcases hz with ⟨y, hy_Ωγα, hyz⟩
    refine ⟨y, subset_closure hy_Ωγα, hyz⟩
  obtain ⟨δ_α, η_α, hδ_α_pos, hδα_subset, hη_α_smooth, hη_α_compact, hη_α_range,
      hη_α_one, hη_α_support⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.exists_smooth_cutoff_with_neighborhood
      (d := Module.finrank ℝ E)
      hL_αγ_compact hOverlap_αγ_open hL_αγ_subset_overlap_αγ
  have hL_αγ_subset_cthick_α : L_αγ ⊆ Metric.cthickening δ_α L_αγ :=
    Metric.self_subset_cthickening L_αγ
  have hΩαγ_subset_cthick_α : Ω_αγ ⊆ Metric.cthickening δ_α L_αγ :=
    hΩαγ_subset_Lαγ.trans hL_αγ_subset_cthick_α
  set c_α : EuclN := chartCenterEuclid (I := I) (M := M) γ with hcα_def
  set T_αγ : EuclN → EuclN :=
    chartTransitionExtended (I := I) (M := M) α γ η_α c_α with hTαγ_def
  have hT_αγ_smooth : ContDiff ℝ (⊤ : ℕ∞) T_αγ :=
    chartTransitionExtended_contDiff (I := I) (M := M) α γ
      hη_α_smooth hη_α_support c_α
  have hT_αγ_eq_on_Ωαγ : ∀ z ∈ Ω_αγ,
      T_αγ z = chartTransitionEuclid (I := I) (M := M) α γ z := by
    intro z hz
    have hz_cthick : z ∈ Metric.cthickening δ_α L_αγ := hΩαγ_subset_cthick_α hz
    have hηz : η_α z = 1 := hη_α_one z hz_cthick
    exact chartTransitionExtended_eq_chartTransition_on_eta_eq_one
      (I := I) (M := M) α γ c_α hηz
  have hBijOn_T_γα : Set.BijOn T_γα Ω_γα Ω_αγ := by
    refine ⟨?_, ?_, ?_⟩
    · intro y hy
      rw [hT_γα_eq_on_Ωγα y hy]
      exact ⟨y, hy, rfl⟩
    · intro y₁ hy₁ y₂ hy₂ heq
      rw [hT_γα_eq_on_Ωγα y₁ hy₁, hT_γα_eq_on_Ωγα y₂ hy₂] at heq
      have hy₁_overlap : y₁ ∈ chartOverlapEuclid (I := I) (M := M) γ α :=
        hΩγα_closure_subset_overlap (subset_closure hy₁)
      have hy₂_overlap : y₂ ∈ chartOverlapEuclid (I := I) (M := M) γ α :=
        hΩγα_closure_subset_overlap (subset_closure hy₂)
      exact chartTransitionEuclid_injOn_overlap (I := I) (M := M) γ α
        hy₁_overlap hy₂_overlap heq
    · intro z hz
      rcases hz with ⟨y, hy_Ωγα, hyz⟩
      refine ⟨y, hy_Ωγα, ?_⟩
      rw [hT_γα_eq_on_Ωγα y hy_Ωγα]; exact hyz
  have hBijOn_T_αγ : Set.BijOn T_αγ Ω_αγ Ω_γα := by
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      rw [hT_αγ_eq_on_Ωαγ z hz]
      rcases hz with ⟨y, hy_Ωγα, hyz⟩
      have hy_overlap : y ∈ chartOverlapEuclid (I := I) (M := M) γ α :=
        hΩγα_closure_subset_overlap (subset_closure hy_Ωγα)
      have h_inv : chartTransitionEuclid (I := I) (M := M) α γ z = y := by
        rw [← hyz]
        exact chartTransitionEuclid_left_inv (I := I) (M := M) γ α hy_overlap
      rw [h_inv]; exact hy_Ωγα
    · intro z₁ hz₁ z₂ hz₂ heq
      rw [hT_αγ_eq_on_Ωαγ z₁ hz₁, hT_αγ_eq_on_Ωαγ z₂ hz₂] at heq
      have hz₁_overlap : z₁ ∈ chartOverlapEuclid (I := I) (M := M) α γ :=
        hΩαγ_subset_overlap_αγ hz₁
      have hz₂_overlap : z₂ ∈ chartOverlapEuclid (I := I) (M := M) α γ :=
        hΩαγ_subset_overlap_αγ hz₂
      exact chartTransitionEuclid_injOn_overlap (I := I) (M := M) α γ
        hz₁_overlap hz₂_overlap heq
    · intro y hy_Ωγα
      have hy_overlap : y ∈ chartOverlapEuclid (I := I) (M := M) γ α :=
        hΩγα_closure_subset_overlap (subset_closure hy_Ωγα)
      refine ⟨chartTransitionEuclid (I := I) (M := M) γ α y, ?_, ?_⟩
      · exact ⟨y, hy_Ωγα, rfl⟩
      · have h_z_in_Ωαγ : chartTransitionEuclid (I := I) (M := M) γ α y ∈ Ω_αγ :=
          ⟨y, hy_Ωγα, rfl⟩
        rw [hT_αγ_eq_on_Ωαγ _ h_z_in_Ωαγ]
        exact chartTransitionEuclid_left_inv (I := I) (M := M) γ α hy_overlap
  have hLeft_inv : Set.LeftInvOn T_αγ T_γα Ω_γα := by
    intro y hy
    rw [hT_γα_eq_on_Ωγα y hy]
    have hy_overlap : y ∈ chartOverlapEuclid (I := I) (M := M) γ α :=
      hΩγα_closure_subset_overlap (subset_closure hy)
    have h_T_γα_y_in_Ωαγ : chartTransitionEuclid (I := I) (M := M) γ α y ∈ Ω_αγ :=
      ⟨y, hy, rfl⟩
    rw [hT_αγ_eq_on_Ωαγ _ h_T_γα_y_in_Ωαγ]
    exact chartTransitionEuclid_left_inv (I := I) (M := M) γ α hy_overlap
  have hRight_inv : Set.RightInvOn T_αγ T_γα Ω_αγ := by
    intro z hz
    have hz_orig : z ∈ Ω_αγ := hz
    rcases hz with ⟨y, hy_Ωγα, hyz⟩
    have hy_overlap : y ∈ chartOverlapEuclid (I := I) (M := M) γ α :=
      hΩγα_closure_subset_overlap (subset_closure hy_Ωγα)
    rw [hT_αγ_eq_on_Ωαγ _ hz_orig]
    have h_T_αγ_z_eq_y : chartTransitionEuclid (I := I) (M := M) α γ z = y := by
      rw [← hyz]
      exact chartTransitionEuclid_left_inv (I := I) (M := M) γ α hy_overlap
    rw [h_T_αγ_z_eq_y]
    rw [hT_γα_eq_on_Ωγα y hy_Ωγα]
    exact hyz
  obtain ⟨B_γ, hBγ_pos, hBγ_bound⟩ :=
    chartTransitionExtended_iter_deriv_bound (I := I) (M := M) γ α
      hη_γ_smooth hη_γ_compact hη_γ_support c_γ kmax
  obtain ⟨B_α, hBα_pos, hBα_bound⟩ :=
    chartTransitionExtended_iter_deriv_bound (I := I) (M := M) α γ
      hη_α_smooth hη_α_compact hη_α_support c_α kmax
  set B : ℝ := max B_γ B_α with hB_def
  have hB_pos : 0 < B := lt_of_lt_of_le hBγ_pos (le_max_left _ _)
  have hB_γ_bound : ∀ i, i ≤ kmax → ∀ x : EuclN,
      ‖iteratedFDeriv ℝ i T_γα x‖ ≤ B := by
    intro i hi x
    exact (hBγ_bound i hi x).trans (le_max_left _ _)
  have hB_α_bound : ∀ i, i ≤ kmax → ∀ x : EuclN,
      ‖iteratedFDeriv ℝ i T_αγ x‖ ≤ B := by
    intro i hi x
    exact (hBα_bound i hi x).trans (le_max_right _ _)
  have hη_γ_eq_one_on_thick : ∀ y ∈ Metric.thickening δ_γ K_E_γ, η_γ y = 1 := by
    intro y hy
    have hy_cthick : y ∈ Metric.cthickening δ_γ K_E_γ :=
      Metric.thickening_subset_cthickening δ_γ K_E_γ hy
    exact hη_γ_one y hy_cthick
  have hΩγα_subset_thick_γ : Ω_γα ⊆ Metric.thickening δ_γ K_E_γ := by
    refine subset_trans ?_ (Metric.thickening_mono (by linarith : δ_γ / 2 ≤ δ_γ) K_E_γ)
    rfl
  have hT_γα_fderiv_eq : ∀ y ∈ Ω_γα,
      fderiv ℝ T_γα y = fderiv ℝ (chartTransitionEuclid (I := I) (M := M) γ α) y := by
    intro y hy
    have h_evt : T_γα =ᶠ[𝓝 y] (chartTransitionEuclid (I := I) (M := M) γ α) := by
      have h_open_thick : IsOpen (Metric.thickening δ_γ K_E_γ) := Metric.isOpen_thickening
      have hy_thick : y ∈ Metric.thickening δ_γ K_E_γ := hΩγα_subset_thick_γ hy
      refine Filter.eventually_of_mem (h_open_thick.mem_nhds hy_thick) ?_
      intro y' hy'
      have hηy' : η_γ y' = 1 := hη_γ_eq_one_on_thick y' hy'
      exact chartTransitionExtended_eq_chartTransition_on_eta_eq_one
        (I := I) (M := M) γ α c_γ hηy'
    exact h_evt.fderiv_eq
  have h_abs_det_pos_on_overlap : ∀ y ∈ chartOverlapEuclid (I := I) (M := M) γ α,
      0 < |(fderiv ℝ (chartTransitionEuclid (I := I) (M := M) γ α) y).det| := by
    intro y hy
    have h_ne_zero : (fderiv ℝ (chartTransitionEuclid (I := I) (M := M) γ α) y).det ≠ 0 :=
      chartTransitionEuclid_det_fderiv_ne_zero (I := I) (M := M) γ α hy
    exact abs_pos.mpr h_ne_zero
  have h_abs_det_continuousOn :
      ContinuousOn
        (fun y => |(fderiv ℝ (chartTransitionEuclid (I := I) (M := M) γ α) y).det|)
        (closure Ω_γα) :=
    (abs_det_fderiv_chartTransitionEuclid_continuousOn (I := I) (M := M) γ α).mono
      hΩγα_closure_subset_overlap
  have h_abs_det_pos_on_closure : ∀ y ∈ closure Ω_γα,
      0 < |(fderiv ℝ (chartTransitionEuclid (I := I) (M := M) γ α) y).det| := by
    intro y hy
    exact h_abs_det_pos_on_overlap y (hΩγα_closure_subset_overlap hy)
  by_cases hK_E_γ_empty : Ω_γα = ∅
  · refine ⟨Ω_γα, Ω_αγ, hΩγα_open, hΩαγ_open, ?_, ?_⟩
    · intro z hz
      rcases hz with ⟨x, hx, hxz⟩
      simp only [Function.comp_apply] at hxz
      have hx_in : (toEuclidean (E := E)) (extChartAt I γ x) ∈ K_E_γ := ⟨x, hx, rfl⟩
      have : (toEuclidean (E := E)) (extChartAt I γ x) ∈ Ω_γα := hKEγ_subset_Ωγα hx_in
      rw [hxz] at this
      exact this
    refine ⟨{
      toFun := T_γα,
      invFun := T_αγ,
      toFun_smooth := hT_γα_smooth,
      invFun_smooth := hT_αγ_smooth,
      bijOn := hBijOn_T_γα,
      invFun_bijOn := hBijOn_T_αγ,
      left_inv := hLeft_inv,
      right_inv := hRight_inv,
      derivBound := B,
      deriv_bound_pos := hB_pos,
      iter_deriv_bounded_at := hB_γ_bound,
      iter_deriv_invFun_bounded_at := hB_α_bound,
      jacobianLowerBound := 1,
      jacobian_lower_bound_pos := one_pos,
      jacobian_lower := ?_
    }, ?_⟩
    · intro x hx
      rw [hK_E_γ_empty] at hx
      exact (Set.notMem_empty x hx).elim
    · intro x hx
      simp only [Function.comp_apply]
      have hx_in_KEγ : (toEuclidean (E := E)) (extChartAt I γ x) ∈ K_E_γ := ⟨x, hx, rfl⟩
      have hx_in_Ωγα : (toEuclidean (E := E)) (extChartAt I γ x) ∈ Ω_γα :=
        hKEγ_subset_Ωγα hx_in_KEγ
      rw [hK_E_γ_empty] at hx_in_Ωγα
      exact (Set.notMem_empty _ hx_in_Ωγα).elim
  · have hΩγα_nonempty : Ω_γα.Nonempty := Set.nonempty_iff_ne_empty.mpr hK_E_γ_empty
    have hclosure_nonempty : (closure Ω_γα).Nonempty := hΩγα_nonempty.mono subset_closure
    obtain ⟨y₀, hy₀_cl, hy₀_min⟩ :=
      hΩγα_closure_compact.exists_isMinOn hclosure_nonempty h_abs_det_continuousOn
    set J : ℝ := |(fderiv ℝ (chartTransitionEuclid (I := I) (M := M) γ α) y₀).det| with hJ_def
    have hJ_pos : 0 < J := h_abs_det_pos_on_closure y₀ hy₀_cl
    have hJ_lower : ∀ y ∈ Ω_γα, J ≤
        |(fderiv ℝ (chartTransitionEuclid (I := I) (M := M) γ α) y).det| := by
      intro y hy
      have hy_cl : y ∈ closure Ω_γα := subset_closure hy
      exact hy₀_min hy_cl
    have hJ_lower_T_γα : ∀ y ∈ Ω_γα, J ≤ |(fderiv ℝ T_γα y).det| := by
      intro y hy
      rw [hT_γα_fderiv_eq y hy]
      exact hJ_lower y hy
    refine ⟨Ω_γα, Ω_αγ, hΩγα_open, hΩαγ_open, ?_, ?_⟩
    · intro z hz
      rcases hz with ⟨x, hx, hxz⟩
      simp only [Function.comp_apply] at hxz
      have hx_in : (toEuclidean (E := E)) (extChartAt I γ x) ∈ K_E_γ := ⟨x, hx, rfl⟩
      have h_in_Ωγα : (toEuclidean (E := E)) (extChartAt I γ x) ∈ Ω_γα :=
        hKEγ_subset_Ωγα hx_in
      rw [hxz] at h_in_Ωγα
      exact h_in_Ωγα
    refine ⟨{
      toFun := T_γα,
      invFun := T_αγ,
      toFun_smooth := hT_γα_smooth,
      invFun_smooth := hT_αγ_smooth,
      bijOn := hBijOn_T_γα,
      invFun_bijOn := hBijOn_T_αγ,
      left_inv := hLeft_inv,
      right_inv := hRight_inv,
      derivBound := B,
      deriv_bound_pos := hB_pos,
      iter_deriv_bounded_at := hB_γ_bound,
      iter_deriv_invFun_bounded_at := hB_α_bound,
      jacobianLowerBound := J,
      jacobian_lower_bound_pos := hJ_pos,
      jacobian_lower := hJ_lower_T_γα
    }, ?_⟩
    intro x hx
    simp only [Function.comp_apply]
    have hx_in_KEγ : (toEuclidean (E := E)) (extChartAt I γ x) ∈ K_E_γ := ⟨x, hx, rfl⟩
    have hx_in_Ωγα : (toEuclidean (E := E)) (extChartAt I γ x) ∈ Ω_γα :=
      hKEγ_subset_Ωγα hx_in_KEγ
    rw [hT_γα_eq_on_Ωγα _ hx_in_Ωγα]
    exact chartTransitionEuclid_eq_chartα_image (I := I) (M := M) γ α (hK_γ hx)

end Chart
end Sobolev
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Chart/ChartTransition/Transition.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Chart/SmoothDensity/ChartSobolevDensity.lean ======
section


noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold Function
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev

namespace Euclidean

variable {d : ℕ}

local notation "EucD" => EuclideanSpace ℝ (Fin d)

variable [NeZero d]

theorem SmoothDiffeoBoundedAtOrder.wkpNorm_comp_le
    {kmax : ℕ}
    {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ (⊤ : ℝ≥0∞))
    {Ω Ω' : Set EucD} (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (Φ : SmoothDiffeoBoundedAtOrder d Ω Ω' kmax)
    (k : ℕ) (hk : k ≤ kmax)
    {u : EucD → ℝ} (hu : MemWkp (d := d) k p u Ω')
    (hu_compactSupport : HasCompactSupport u)
    (hu_support : tsupport u ⊆ Ω') :
    iteratedWeakSobolevNorm (d := d) k p (fun x => u (Φ.toFun x)) Ω ≤
      ENNReal.ofReal (Φ.wkpCompositionConstant k p) *
        iteratedWeakSobolevNorm (d := d) k p u Ω' := by
  classical
  set K_const : ℝ := Φ.wkpCompositionConstant k p with hK_def
  have hK_pos : 0 < K_const := by
    have hp_zero : p ≠ 0 := by
      intro hpz; rw [hpz] at hp_one
      exact absurd hp_one (by norm_num)
    have hq_pos : 0 < p.toReal := ENNReal.toReal_pos hp_zero hp_top
    have hjLB_pos : 0 < Φ.jacobianLowerBound := Φ.jacobian_lower_bound_pos
    have hjLB_inv_pos : 0 < 1 / Φ.jacobianLowerBound := by positivity
    have hKchg_pos : 0 < (1 / Φ.jacobianLowerBound) ^ (1 / p.toReal) :=
      Real.rpow_pos_of_pos hjLB_inv_pos _
    rw [hK_def]
    unfold DifferentialGeometry.Analysis.Sobolev.Euclidean.SmoothDiffeoBoundedAtOrder.wkpCompositionConstant
    have h_zero_in : (0 : ℕ) ∈ Finset.range (k + 1) :=
      Finset.mem_range.mpr (Nat.zero_lt_succ _)
    have h_at_zero : (Fintype.card (Fin 0 → Fin d) : ℝ) = 1 := by
      have h_card : Fintype.card (Fin 0 → Fin d) = 1 := by
        rw [Fintype.card_fun]; simp
      exact_mod_cast h_card
    have h_card_pos : 0 < (Finset.range (k + 1)).sum
        (fun j => (Fintype.card (Fin j → Fin d) : ℝ)) := by
      have h_le := Finset.single_le_sum (s := Finset.range (k + 1))
        (f := fun j => (Fintype.card (Fin j → Fin d) : ℝ))
        (fun j _ => by positivity) h_zero_in
      rw [h_at_zero] at h_le
      linarith
    have h_kfact_D_pos : 0 < (k.factorial : ℝ) * Φ.derivBoundMaxOne ^ k := by
      refine mul_pos ?_ ?_
      · exact_mod_cast Nat.factorial_pos k
      · exact pow_pos Φ.derivBoundMaxOne_pos k
    have h_k1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.zero_lt_succ k
    positivity
  have hK_nonneg : 0 ≤ K_const := hK_pos.le
  have h_approx : ∀ n : ℕ, ∃ ψ : EucD → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ω' ∧
      iteratedWeakSobolevNorm (d := d) k p (fun x => u x - ψ x) Ω' ≤
        ENNReal.ofReal ((1 : ℝ) / (n + 1 : ℝ)) := by
    intro n
    have h_pos : 0 < (1 : ℝ) / (n + 1 : ℝ) := by positivity
    exact MemWkp.exists_smooth_compactSupport_approx
      (d := d) hΩ' k p hp_one hp_top hu hu_compactSupport hu_support _ h_pos
  let ψ : ℕ → EucD → ℝ := fun n => (h_approx n).choose
  have hψ_smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (ψ n) := fun n =>
    (h_approx n).choose_spec.1
  have hψ_compact : ∀ n, HasCompactSupport (ψ n) := fun n =>
    (h_approx n).choose_spec.2.1
  have hψ_support : ∀ n, tsupport (ψ n) ⊆ Ω' := fun n =>
    (h_approx n).choose_spec.2.2.1
  have hψ_close : ∀ n,
      iteratedWeakSobolevNorm (d := d) k p (fun x => u x - ψ n x) Ω' ≤
        ENNReal.ofReal ((1 : ℝ) / (n + 1 : ℝ)) := fun n =>
    (h_approx n).choose_spec.2.2.2
  have hψ_mem : ∀ n, MemWkp (d := d) k p (ψ n) Ω' := fun n =>
    MemWkp_of_smooth_compactSupport (d := d) hΩ' (hψ_smooth n) (hψ_compact n)
      (hψ_support n) hp_one k
  have hψ_comp_mem : ∀ n, MemWkp (d := d) k p (fun x => ψ n (Φ.toFun x)) Ω :=
    fun n => MemWkp.comp_smoothDiffeoBoundedAtOrder
      (d := d) k hk hp_one hp_top hΩ hΩ' Φ (hψ_mem n) (hψ_compact n) (hψ_support n)
  have h_cauchy : ∀ ε > 0, ∃ N : ℕ, ∀ m n, N ≤ m → N ≤ n →
      iteratedWeakSobolevNorm (d := d) k p
        (fun x => (ψ m (Φ.toFun x)) - (ψ n (Φ.toFun x))) Ω ≤
        ENNReal.ofReal ε := by
    intro ε hε
    have hε_K_pos : 0 < ε / (2 * K_const) := by positivity
    obtain ⟨N0, hN0_real⟩ := exists_nat_gt (1 / (ε / (2 * K_const)) - 1)
    have hN1_pos : (0 : ℝ) < (N0 : ℝ) + 1 := by
      have : 0 < 1 / (ε / (2 * K_const)) := by positivity
      linarith
    have hN0_inv : (1 : ℝ) / (N0 + 1 : ℝ) ≤ ε / (2 * K_const) := by
      rw [div_le_iff₀ hN1_pos]
      have h1 : (1 : ℝ) = (ε / (2 * K_const)) * (1 / (ε / (2 * K_const))) := by
        rw [mul_one_div, div_self hε_K_pos.ne']
      rw [h1]
      apply mul_le_mul_of_nonneg_left _ hε_K_pos.le
      linarith
    refine ⟨N0, ?_⟩
    intro m n hm hn
    let δ : EucD → ℝ := fun x => ψ m x - ψ n x
    have hδ_smooth : ContDiff ℝ (⊤ : ℕ∞) δ := (hψ_smooth m).sub (hψ_smooth n)
    have hδ_compact : HasCompactSupport δ := (hψ_compact m).sub (hψ_compact n)
    have hδ_support : tsupport δ ⊆ Ω' := by
      have h_support_sub : Function.support δ ⊆
          Function.support (ψ m) ∪ Function.support (ψ n) := by
        intro x hx
        by_cases hxm : x ∈ Function.support (ψ m)
        · exact Or.inl hxm
        · right
          change ψ n x ≠ 0
          intro hxn
          apply hx
          change ψ m x - ψ n x = 0
          rw [Function.notMem_support.mp hxm, hxn, sub_zero]
      have h_tsupp_sub : tsupport δ ⊆ tsupport (ψ m) ∪ tsupport (ψ n) := by
        unfold tsupport
        refine (closure_mono h_support_sub).trans ?_
        rw [closure_union]
      exact h_tsupp_sub.trans (Set.union_subset (hψ_support m) (hψ_support n))
    have hS1 := Φ.wkpNorm_comp_smooth_le hp_one hp_top hΩ hΩ'
      k hk hδ_smooth hδ_compact hδ_support
    have h_uψn_mem : MemWkp (d := d) k p (fun x => u x - ψ n x) Ω' :=
      MemWkp.sub (d := d) hp_one hΩ' hu (hψ_mem n)
    have h_uψm_mem : MemWkp (d := d) k p (fun x => u x - ψ m x) Ω' :=
      MemWkp.sub (d := d) hp_one hΩ' hu (hψ_mem m)
    have h_δ_alg : δ = (fun x => (u x - ψ n x) - (u x - ψ m x)) := by
      funext x
      change ψ m x - ψ n x = u x - ψ n x - (u x - ψ m x)
      ring
    have h_δ_wkp_le :
        iteratedWeakSobolevNorm (d := d) k p δ Ω' ≤
          iteratedWeakSobolevNorm (d := d) k p (fun x => u x - ψ n x) Ω' +
            iteratedWeakSobolevNorm (d := d) k p (fun x => u x - ψ m x) Ω' := by
      rw [h_δ_alg]
      have hneg : MemWkp (d := d) k p (fun x => -(u x - ψ m x)) Ω' :=
        MemWkp.neg (d := d) hp_one hΩ' h_uψm_mem
      have h_eq :
          (fun x => u x - ψ n x - (u x - ψ m x)) =
            (fun x => (u x - ψ n x) + (-(u x - ψ m x))) := by
        funext x; ring
      rw [h_eq]
      have h_add := wkpNorm_add_le (d := d) hp_one hΩ' h_uψn_mem hneg
      refine h_add.trans ?_
      have h_neg_eq :
          iteratedWeakSobolevNorm (d := d) k p (fun x => -(u x - ψ m x)) Ω' =
            iteratedWeakSobolevNorm (d := d) k p (fun x => u x - ψ m x) Ω' := by
        have h_eq_smul : (fun x => -(u x - ψ m x)) =
            (fun x => (-1 : ℝ) * (u x - ψ m x)) := by funext x; ring
        rw [h_eq_smul, wkpNorm_const_smul (d := d) hp_one hΩ' h_uψm_mem (-1)]
        simp
      rw [h_neg_eq]
    have hψm_close := hψ_close m
    have hψn_close := hψ_close n
    have h_n_le : ENNReal.ofReal ((1 : ℝ) / (n + 1 : ℝ)) ≤
        ENNReal.ofReal ((1 : ℝ) / (N0 + 1 : ℝ)) := by
      refine ENNReal.ofReal_le_ofReal ?_
      apply div_le_div_of_nonneg_left zero_le_one hN1_pos
      have hN0n : (N0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have h_m_le : ENNReal.ofReal ((1 : ℝ) / (m + 1 : ℝ)) ≤
        ENNReal.ofReal ((1 : ℝ) / (N0 + 1 : ℝ)) := by
      refine ENNReal.ofReal_le_ofReal ?_
      apply div_le_div_of_nonneg_left zero_le_one hN1_pos
      have hN0m : (N0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have h_δ_le_2N0 :
        iteratedWeakSobolevNorm (d := d) k p δ Ω' ≤
          ENNReal.ofReal (2 * ((1 : ℝ) / (N0 + 1 : ℝ))) := by
      refine h_δ_wkp_le.trans ?_
      refine (add_le_add hψn_close hψm_close).trans ?_
      refine (add_le_add h_n_le h_m_le).trans ?_
      have h2 : (2 * ((1 : ℝ) / (N0 + 1 : ℝ))) =
          ((1 : ℝ) / (N0 + 1 : ℝ)) + ((1 : ℝ) / (N0 + 1 : ℝ)) := by ring
      rw [h2]
      have h_pos : 0 ≤ (1 : ℝ) / (N0 + 1 : ℝ) := by positivity
      rw [ENNReal.ofReal_add h_pos h_pos]
    have h_δcomp_eq : (fun x => δ (Φ.toFun x)) =
        (fun x => ψ m (Φ.toFun x) - ψ n (Φ.toFun x)) := by
      funext x; rfl
    rw [h_δcomp_eq] at hS1
    refine hS1.trans ?_
    refine (mul_le_mul_of_nonneg_left h_δ_le_2N0 (zero_le)).trans ?_
    rw [← ENNReal.ofReal_mul hK_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    calc K_const * (2 * ((1 : ℝ) / (N0 + 1 : ℝ)))
        = (2 * K_const) * ((1 : ℝ) / (N0 + 1 : ℝ)) := by ring
      _ ≤ (2 * K_const) * (ε / (2 * K_const)) := by
            apply mul_le_mul_of_nonneg_left hN0_inv
            positivity
      _ = ε := by
            have h_pos : 0 < 2 * K_const := by positivity
            field_simp
  obtain ⟨vΦ, hvΦ_mem, hvΦ_tendsto⟩ :=
    MemWkp.exists_limit_of_wkpNorm_cauchy (d := d) hΩ k p hp_one
      hψ_comp_mem h_cauchy
  have h_Lp_close : ∀ n,
      eLpNorm (fun x => u (Φ.toFun x) - ψ n (Φ.toFun x)) p
        (volume.restrict Ω) ≤
        ENNReal.ofReal
            ((1 / Φ.jacobianLowerBound) ^ (1 / p.toReal)) *
          ENNReal.ofReal ((1 : ℝ) / (n + 1 : ℝ)) := by
    intro n
    have h_chg := Φ.eLpNorm_comp_toFun_le_const hp_one hp_top hΩ
      (fun x => u x - ψ n x)
    have h_uψn_mem : MemWkp (d := d) k p (fun x => u x - ψ n x) Ω' :=
      MemWkp.sub (d := d) hp_one hΩ' hu (hψ_mem n)
    have h_eLp_le_wkp :
        eLpNorm (fun x => u x - ψ n x) p (volume.restrict Ω') ≤
          iteratedWeakSobolevNorm (d := d) k p (fun x => u x - ψ n x) Ω' := by
      have h_zero_le :
          eLpNorm (fun x => u x - ψ n x) p (volume.restrict Ω') =
            iteratedWeakSobolevNorm (d := d) 0 p (fun x => u x - ψ n x) Ω' := by
        rw [wkpNorm_zero]
      rw [h_zero_le]
      unfold iteratedWeakSobolevNorm
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro j hj
        rw [Finset.mem_range] at hj ⊢; omega
      · intros _ _ _; exact zero_le
    have h_arg_eq : (fun x => u (Φ.toFun x) - ψ n (Φ.toFun x)) =
        (fun x => (fun y => u y - ψ n y) (Φ.toFun x)) := by funext x; rfl
    rw [h_arg_eq]
    refine h_chg.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (zero_le)
    exact h_eLp_le_wkp.trans (hψ_close n)
  have h_uΦ_aestrong :
      AEStronglyMeasurable (fun x => u (Φ.toFun x)) (volume.restrict Ω) := by
    have hu_aestrong : AEStronglyMeasurable u (volume.restrict Ω') :=
      hu.memLp.aestronglyMeasurable
    exact hu_aestrong.comp_quasiMeasurePreserving Φ.toFun_quasiMeasurePreserving
  have h_vΦ_eq_uΦ : vΦ =ᵐ[volume.restrict Ω] (fun x => u (Φ.toFun x)) := by
    have h_v_aestrong : AEStronglyMeasurable vΦ (volume.restrict Ω) :=
      hvΦ_mem.memLp.aestronglyMeasurable
    have hp_zero_ne : p ≠ 0 := by
      intro hpz; rw [hpz] at hp_one
      exact absurd hp_one (by norm_num)
    have h_zero :
        eLpNorm (fun x => vΦ x - u (Φ.toFun x)) p (volume.restrict Ω) = 0 := by
      have h_bound : ∀ n,
          eLpNorm (fun x => vΦ x - u (Φ.toFun x)) p (volume.restrict Ω) ≤
            iteratedWeakSobolevNorm (d := d) k p (fun x => vΦ x - ψ n (Φ.toFun x)) Ω +
            ENNReal.ofReal
                ((1 / Φ.jacobianLowerBound) ^ (1 / p.toReal)) *
              ENNReal.ofReal ((1 : ℝ) / (n + 1 : ℝ)) := by
        intro n
        have h_ψn_comp_aestrong : AEStronglyMeasurable
            (fun x => ψ n (Φ.toFun x)) (volume.restrict Ω) :=
          (hψ_smooth n).continuous.aestronglyMeasurable.comp_quasiMeasurePreserving
            Φ.toFun_quasiMeasurePreserving
        have h_decomp :
            (fun x => vΦ x - u (Φ.toFun x)) = (fun x =>
              (vΦ x - ψ n (Φ.toFun x)) + (ψ n (Φ.toFun x) - u (Φ.toFun x))) := by
          funext x; ring
        rw [h_decomp]
        have h_tri := eLpNorm_add_le
          (f := fun x => vΦ x - ψ n (Φ.toFun x))
          (g := fun x => ψ n (Φ.toFun x) - u (Φ.toFun x))
          (μ := volume.restrict Ω) hp_one
        refine h_tri.trans ?_
        have h_first :
            eLpNorm (fun x => vΦ x - ψ n (Φ.toFun x)) p (volume.restrict Ω) ≤
              iteratedWeakSobolevNorm (d := d) k p (fun x => vΦ x - ψ n (Φ.toFun x)) Ω := by
          rw [show eLpNorm (fun x => vΦ x - ψ n (Φ.toFun x)) p (volume.restrict Ω) =
            iteratedWeakSobolevNorm (d := d) 0 p (fun x => vΦ x - ψ n (Φ.toFun x)) Ω from
            (wkpNorm_zero p _ _).symm]
          unfold iteratedWeakSobolevNorm
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
          · intros _ _ _; exact zero_le
        have h_second :
            eLpNorm (fun x => ψ n (Φ.toFun x) - u (Φ.toFun x)) p
                (volume.restrict Ω) ≤
              ENNReal.ofReal
                  ((1 / Φ.jacobianLowerBound) ^ (1 / p.toReal)) *
                ENNReal.ofReal ((1 : ℝ) / (n + 1 : ℝ)) := by
          have h_eq :
              (fun x => ψ n (Φ.toFun x) - u (Φ.toFun x)) =
                (fun x => -(u (Φ.toFun x) - ψ n (Φ.toFun x))) := by
            funext x; ring
          rw [h_eq]
          have h_neg :
              eLpNorm (fun x => -(u (Φ.toFun x) - ψ n (Φ.toFun x))) p
                  (volume.restrict Ω) =
                eLpNorm (fun x => u (Φ.toFun x) - ψ n (Φ.toFun x)) p
                  (volume.restrict Ω) := by
            rw [show (fun x => -(u (Φ.toFun x) - ψ n (Φ.toFun x))) =
                fun x => -1 * (u (Φ.toFun x) - ψ n (Φ.toFun x)) from by
              funext x; ring]
            rw [show (fun x => -1 * (u (Φ.toFun x) - ψ n (Φ.toFun x))) =
                ((-1 : ℝ) • fun x => u (Φ.toFun x) - ψ n (Φ.toFun x)) from by
              funext x; simp [Pi.smul_apply, smul_eq_mul]]
            rw [eLpNorm_const_smul]
            simp
          rw [h_neg]
          exact h_Lp_close n
        exact add_le_add h_first h_second
      apply le_antisymm _ (zero_le)
      have h_tendsto_first :
          Filter.Tendsto
            (fun n => iteratedWeakSobolevNorm (d := d) k p (fun x => vΦ x - ψ n (Φ.toFun x)) Ω)
            atTop (𝓝 0) := by
        have h_eq : ∀ n, (fun x => vΦ x - ψ n (Φ.toFun x)) =
            (fun x => -(ψ n (Φ.toFun x) - vΦ x)) := by
          intro n; funext x; ring
        have h_norm_eq : ∀ n,
            iteratedWeakSobolevNorm (d := d) k p (fun x => vΦ x - ψ n (Φ.toFun x)) Ω =
              iteratedWeakSobolevNorm (d := d) k p (fun x => ψ n (Φ.toFun x) - vΦ x) Ω := by
          intro n
          rw [h_eq n]
          have hf_mem : MemWkp (d := d) k p
              (fun x => ψ n (Φ.toFun x) - vΦ x) Ω :=
            MemWkp.sub (d := d) hp_one hΩ (hψ_comp_mem n) hvΦ_mem
          rw [show (fun x => -(ψ n (Φ.toFun x) - vΦ x)) =
              (fun x => (-1 : ℝ) * (ψ n (Φ.toFun x) - vΦ x)) from by
            funext x; ring]
          rw [wkpNorm_const_smul (d := d) hp_one hΩ hf_mem (-1)]
          simp
        rw [show (fun n => iteratedWeakSobolevNorm (d := d) k p
              (fun x => vΦ x - ψ n (Φ.toFun x)) Ω) =
            (fun n => iteratedWeakSobolevNorm (d := d) k p
              (fun x => ψ n (Φ.toFun x) - vΦ x) Ω) from funext h_norm_eq]
        exact hvΦ_tendsto
      have h_tendsto_second :
          Filter.Tendsto
            (fun n : ℕ => ENNReal.ofReal
                ((1 / Φ.jacobianLowerBound) ^ (1 / p.toReal)) *
              ENNReal.ofReal ((1 : ℝ) / (n + 1 : ℝ)))
            atTop (𝓝 0) := by
        have h_inner_tendsto :
            Filter.Tendsto
              (fun n : ℕ => ENNReal.ofReal ((1 : ℝ) / (n + 1 : ℝ)))
              atTop (𝓝 0) := by
          have h_real : Filter.Tendsto
              (fun n : ℕ => (1 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
          have h_ofReal := (ENNReal.continuous_ofReal.tendsto 0).comp h_real
          rw [ENNReal.ofReal_zero] at h_ofReal
          exact h_ofReal
        set C : ℝ≥0∞ := ENNReal.ofReal
            ((1 / Φ.jacobianLowerBound) ^ (1 / p.toReal)) with hC_def
        have hC_ne_top : C ≠ ⊤ := by rw [hC_def]; exact ENNReal.ofReal_ne_top
        have h_const_mul := ENNReal.Tendsto.const_mul (a := C) (b := 0)
          h_inner_tendsto (Or.inr hC_ne_top)
        simpa using h_const_mul
      have h_tendsto_sum :
          Filter.Tendsto
            (fun n => iteratedWeakSobolevNorm (d := d) k p (fun x => vΦ x - ψ n (Φ.toFun x)) Ω +
              ENNReal.ofReal
                  ((1 / Φ.jacobianLowerBound) ^ (1 / p.toReal)) *
                ENNReal.ofReal ((1 : ℝ) / (n + 1 : ℝ)))
            atTop (𝓝 0) := by
        have := h_tendsto_first.add h_tendsto_second
        simpa using this
      exact ge_of_tendsto h_tendsto_sum (Filter.Eventually.of_forall h_bound)
    have h_diff_zero : (fun x => vΦ x - u (Φ.toFun x)) =ᵐ[volume.restrict Ω]
        0 := by
      exact (eLpNorm_eq_zero_iff hp_zero_ne).mp h_zero
    filter_upwards [h_diff_zero] with x hx
    have : vΦ x - u (Φ.toFun x) = 0 := hx
    linarith
  have h_uΦ_eq_vΦ : (fun x => u (Φ.toFun x)) =ᵐ[volume.restrict Ω] vΦ :=
    h_vΦ_eq_uΦ.symm
  have h_norm_eq :
      iteratedWeakSobolevNorm (d := d) k p (fun x => u (Φ.toFun x)) Ω =
        iteratedWeakSobolevNorm (d := d) k p vΦ Ω :=
    wkpNorm_congr_ae (d := d) hp_one hΩ h_uΦ_eq_vΦ
  rw [h_norm_eq]
  set RHS : ℝ≥0∞ := ENNReal.ofReal K_const * iteratedWeakSobolevNorm (d := d) k p u Ω' with hRHS_def
  have h_bound2 : ∀ n,
      iteratedWeakSobolevNorm (d := d) k p vΦ Ω ≤
        iteratedWeakSobolevNorm (d := d) k p (fun x => vΦ x - ψ n (Φ.toFun x)) Ω +
        ENNReal.ofReal K_const * ENNReal.ofReal ((1 : ℝ) / (n + 1 : ℝ)) +
        RHS := by
    intro n
    have h_decomp : (fun x => vΦ x) =
        (fun x => (vΦ x - ψ n (Φ.toFun x)) + ψ n (Φ.toFun x)) := by
      funext x; ring
    have h_ψcomp_mem : MemWkp (d := d) k p (fun x => ψ n (Φ.toFun x)) Ω :=
      hψ_comp_mem n
    have h_diff_mem : MemWkp (d := d) k p (fun x => vΦ x - ψ n (Φ.toFun x)) Ω :=
      MemWkp.sub (d := d) hp_one hΩ hvΦ_mem h_ψcomp_mem
    have h_fun_eq : vΦ = fun x => (vΦ x - ψ n (Φ.toFun x)) + ψ n (Φ.toFun x) := by
      funext x; ring
    conv_lhs => rw [h_fun_eq]
    have h_tri := wkpNorm_add_le (d := d) hp_one hΩ h_diff_mem h_ψcomp_mem
    refine h_tri.trans ?_
    have h_smooth_bound := Φ.wkpNorm_comp_smooth_le hp_one hp_top hΩ hΩ' k hk
      (hψ_smooth n) (hψ_compact n) (hψ_support n)
    have h_ψn_le_u : iteratedWeakSobolevNorm (d := d) k p (ψ n) Ω' ≤
        iteratedWeakSobolevNorm (d := d) k p u Ω' + ENNReal.ofReal ((1 : ℝ) / (n + 1 : ℝ)) := by
      have h_neg_uψn_mem : MemWkp (d := d) k p (fun x => ψ n x - u x) Ω' := by
        have h_uψn_mem : MemWkp (d := d) k p (fun x => u x - ψ n x) Ω' :=
          MemWkp.sub (d := d) hp_one hΩ' hu (hψ_mem n)
        have h_neg : MemWkp (d := d) k p (fun x => -(u x - ψ n x)) Ω' :=
          MemWkp.neg (d := d) hp_one hΩ' h_uψn_mem
        have h_eq : (fun x => -(u x - ψ n x)) = (fun x => ψ n x - u x) := by
          funext x; ring
        rw [h_eq] at h_neg; exact h_neg
      have h_eq_norm' : iteratedWeakSobolevNorm (d := d) k p (ψ n) Ω' =
          iteratedWeakSobolevNorm (d := d) k p (fun x => u x + (ψ n x - u x)) Ω' := by
        congr 1
        funext x; ring
      rw [h_eq_norm']
      have h_tri' := wkpNorm_add_le (d := d) hp_one hΩ' hu h_neg_uψn_mem
      refine h_tri'.trans ?_
      have h_diff_norm_eq :
          iteratedWeakSobolevNorm (d := d) k p (fun x => ψ n x - u x) Ω' =
            iteratedWeakSobolevNorm (d := d) k p (fun x => u x - ψ n x) Ω' := by
        have h_uψn_mem : MemWkp (d := d) k p (fun x => u x - ψ n x) Ω' :=
          MemWkp.sub (d := d) hp_one hΩ' hu (hψ_mem n)
        have h_eq : (fun x => ψ n x - u x) =
            (fun x => (-1 : ℝ) * (u x - ψ n x)) := by funext x; ring
        rw [h_eq, wkpNorm_const_smul (d := d) hp_one hΩ' h_uψn_mem (-1)]
        simp
      rw [h_diff_norm_eq]
      exact add_le_add (le_refl _) (hψ_close n)
    have h_bound_ψn :
        iteratedWeakSobolevNorm (d := d) k p (fun x => ψ n (Φ.toFun x)) Ω ≤
          ENNReal.ofReal K_const *
            (iteratedWeakSobolevNorm (d := d) k p u Ω' + ENNReal.ofReal
              ((1 : ℝ) / (n + 1 : ℝ))) := by
      refine h_smooth_bound.trans ?_
      exact mul_le_mul_of_nonneg_left h_ψn_le_u (zero_le)
    refine le_trans (add_le_add (le_refl _) h_bound_ψn) ?_
    rw [mul_add]
    have h_eq_RHS : ENNReal.ofReal K_const * iteratedWeakSobolevNorm (d := d) k p u Ω' = RHS := rfl
    rw [h_eq_RHS]
    have h_rearr :
        iteratedWeakSobolevNorm (d := d) k p (fun x => vΦ x - ψ n (Φ.toFun x)) Ω +
            (RHS + ENNReal.ofReal K_const * ENNReal.ofReal ((1 : ℝ) / (n + 1 : ℝ))) =
          iteratedWeakSobolevNorm (d := d) k p (fun x => vΦ x - ψ n (Φ.toFun x)) Ω +
            ENNReal.ofReal K_const * ENNReal.ofReal ((1 : ℝ) / (n + 1 : ℝ)) +
            RHS := by ring
    rw [h_rearr]
  have h_tendsto_first :
      Filter.Tendsto
        (fun n => iteratedWeakSobolevNorm (d := d) k p (fun x => vΦ x - ψ n (Φ.toFun x)) Ω)
        atTop (𝓝 0) := by
    have h_eq : ∀ n, (fun x => vΦ x - ψ n (Φ.toFun x)) =
        (fun x => -(ψ n (Φ.toFun x) - vΦ x)) := by
      intro n; funext x; ring
    have h_norm_eq2 : ∀ n,
        iteratedWeakSobolevNorm (d := d) k p (fun x => vΦ x - ψ n (Φ.toFun x)) Ω =
          iteratedWeakSobolevNorm (d := d) k p (fun x => ψ n (Φ.toFun x) - vΦ x) Ω := by
      intro n
      rw [h_eq n]
      have hf_mem : MemWkp (d := d) k p
          (fun x => ψ n (Φ.toFun x) - vΦ x) Ω :=
        MemWkp.sub (d := d) hp_one hΩ (hψ_comp_mem n) hvΦ_mem
      rw [show (fun x => -(ψ n (Φ.toFun x) - vΦ x)) =
          (fun x => (-1 : ℝ) * (ψ n (Φ.toFun x) - vΦ x)) from by
        funext x; ring]
      rw [wkpNorm_const_smul (d := d) hp_one hΩ hf_mem (-1)]
      simp
    rw [show (fun n => iteratedWeakSobolevNorm (d := d) k p
          (fun x => vΦ x - ψ n (Φ.toFun x)) Ω) =
        (fun n => iteratedWeakSobolevNorm (d := d) k p
          (fun x => ψ n (Φ.toFun x) - vΦ x) Ω) from funext h_norm_eq2]
    exact hvΦ_tendsto
  have h_tendsto_second :
      Filter.Tendsto
        (fun n : ℕ => ENNReal.ofReal K_const *
          ENNReal.ofReal ((1 : ℝ) / (n + 1 : ℝ)))
        atTop (𝓝 0) := by
    have h_inner_tendsto :
        Filter.Tendsto
          (fun n : ℕ => ENNReal.ofReal ((1 : ℝ) / (n + 1 : ℝ)))
          atTop (𝓝 0) := by
      have h_real : Filter.Tendsto
          (fun n : ℕ => (1 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have h_ofReal := (ENNReal.continuous_ofReal.tendsto 0).comp h_real
      rw [ENNReal.ofReal_zero] at h_ofReal
      exact h_ofReal
    set C : ℝ≥0∞ := ENNReal.ofReal K_const with hC_def
    have hC_ne_top : C ≠ ⊤ := by rw [hC_def]; exact ENNReal.ofReal_ne_top
    have h_const_mul := ENNReal.Tendsto.const_mul (a := C) (b := 0)
      h_inner_tendsto (Or.inr hC_ne_top)
    simpa using h_const_mul
  have h_tendsto_zero :
      Filter.Tendsto
        (fun n =>
          iteratedWeakSobolevNorm (d := d) k p (fun x => vΦ x - ψ n (Φ.toFun x)) Ω +
          ENNReal.ofReal K_const * ENNReal.ofReal ((1 : ℝ) / (n + 1 : ℝ)))
        atTop (𝓝 0) := by
    have := h_tendsto_first.add h_tendsto_second
    simpa using this
  have h_tendsto_rhs :
      Filter.Tendsto
        (fun n =>
          (iteratedWeakSobolevNorm (d := d) k p (fun x => vΦ x - ψ n (Φ.toFun x)) Ω +
           ENNReal.ofReal K_const * ENNReal.ofReal ((1 : ℝ) / (n + 1 : ℝ))) +
          RHS)
        atTop (𝓝 (0 + RHS)) :=
    h_tendsto_zero.add tendsto_const_nhds
  rw [zero_add] at h_tendsto_rhs
  exact ge_of_tendsto h_tendsto_rhs (Filter.Eventually.of_forall h_bound2)

end Euclidean

namespace Chart

variable {E H : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private lemma chartPushed_chartPullback_self
    [T2Space M] [SigmaCompactSpace M]
    (α : M) (χ : EuclN → ℝ) {y : EuclN}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    chartPushed (I := I) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α
        (chartPullback I α χ) y =
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
        : C^∞⟮I, M; ℝ⟯) ((extChartAt I α).symm (toEuclidean.symm y)) *
      χ y :=
  chartPushed_chartPullback_apply_of_mem (I := I) (M := M)
    (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α χ hy

end Chart
end Sobolev
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Chart/SmoothDensity/ChartSobolevDensity.lean ======
