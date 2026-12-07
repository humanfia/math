-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/RightHandSide/Differentiated/Sobolev/IteratedStepBound.lean, DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/RightHandSide/Differentiated/Sobolev/Bounds.lean, DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/RightHandSide/Differentiated/Energy/OrderDependentBound.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Sobolev.NumeratorBound
import Submission.DG.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Sobolev.Regularity
import Submission.DG.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Chart.Sobolev.Bound
import Submission.DG.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.IteratedRegularity.VariationalData
import Submission.DG.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Defs
import Submission.DG.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Regularity.ArbitraryOrderChartSobolev
import Submission.DG.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Chart.Sobolev.EnergyBound
import Submission.DG.Analysis.Sobolev.Euclidean.IteratedSobolevSpace.IteratedSobolevQuant

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/RightHandSide/Differentiated/Sobolev/IteratedStepBound.lean ======
section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Tensor.TensorRSRiemannian
open DifferentialGeometry.TensorRSNabla
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl
open DifferentialGeometry.Analysis.Laplacian.DiffChartBilinearH1Compl
open DifferentialGeometry.Analysis.Sobolev.Chart
  hiding chartTargetEuclid chartTargetEuclid_isOpen
open DifferentialGeometry.Analysis.Sobolev.Euclidean

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [CompleteSpace E] in
private lemma wkpNorm_coef_mul_factor_le
    (α : M) (K : ℕ)
    {coef factor : EuclN → ℝ}
    (hcoef_chart : ContDiffOn ℝ (⊤ : ℕ∞) coef
      (chartTargetEuclid (I := I) (M := M) α))
    (hfactor_memWkp : MemWkp (d := Module.finrank ℝ E) K 2 factor
      (chartTargetEuclid (I := I) (M := M) α))
    (hfactor_ae_zero : factor =ᵐ[(volume : Measure EuclN).restrict
      (chartTargetEuclid (I := I) (M := M) α \
        chartPouKernel (I := I) (M := M) α)] (fun _ => (0 : ℝ))) :
    MemWkp (d := Module.finrank ℝ E) K 2
        (fun y => coef y * factor y) (chartTargetEuclid (I := I) (M := M) α) ∧
      ∃ C : ℝ, 0 ≤ C ∧
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (fun y => coef y * factor y)
            (chartTargetEuclid (I := I) (M := M) α)
          ≤ ENNReal.ofReal C *
            iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 factor
              (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  set Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) α with hΩ_def
  set Kα : Set EuclN := chartPouKernel (I := I) (M := M) α with hKα_def
  have hΩ_open : IsOpen Ω := chartTargetEuclid_isOpen (I := I) (M := M) α
  have hΩ_meas : MeasurableSet Ω := hΩ_open.measurableSet
  have hKα_compact : IsCompact Kα := chartPouKernel_isCompact (I := I) (M := M) α
  have hKα_in : Kα ⊆ Ω :=
    chartPouKernel_subset_chartTargetEuclid (I := I) (M := M) α
  obtain ⟨δ, χ, hδ_pos, hδ_in, hχ_smooth, hχ_cs, _hχ_range, hχ_one, hχ_tsupp⟩ :=
    exists_smooth_cutoff_with_neighborhood (d := Module.finrank ℝ E)
      hKα_compact hΩ_open hKα_in
  have hχ_coef_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun y => χ y * coef y) := by
    have h_open_compl : IsOpen ((tsupport χ)ᶜ) :=
      (isClosed_tsupport _).isOpen_compl
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy_support : y ∈ tsupport χ
    · have hy_chart : y ∈ Ω := hχ_tsupp hy_support
      exact hχ_smooth.contDiffAt.mul
        ((hcoef_chart y hy_chart).contDiffAt (hΩ_open.mem_nhds hy_chart))
    · have h_eq_zero : (fun y => χ y * coef y)
          =ᶠ[𝓝 y] (fun _ : EuclN => (0 : ℝ)) := by
        filter_upwards [h_open_compl.mem_nhds hy_support] with z hz
        rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq h_eq_zero
  have hχ_coef_cs : HasCompactSupport (fun y => χ y * coef y) :=
    HasCompactSupport.mul_right hχ_cs
  obtain ⟨C₀, hC₀_nn, hC₀_bd⟩ :=
    exists_uniform_iteratedFDeriv_bound_of_smooth_compactSupport
      (d := Module.finrank ℝ E) hχ_coef_smooth hχ_coef_cs K
  have h_prod_memWkp : MemWkp (d := Module.finrank ℝ E) K 2
      (fun y => (χ y * coef y) * factor y) Ω :=
    MemWkp.smul_smooth_bounded (d := Module.finrank ℝ E) K
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ_open hχ_coef_smooth
      (fun j _hj y _hy => hC₀_bd y j _hj) hfactor_memWkp
  obtain ⟨Kc, _hKc_pos, hKc_bd⟩ :=
    wkpNorm_smul_smooth_bounded_le (d := Module.finrank ℝ E) K
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num) hΩ_open hχ_coef_smooth
      hC₀_nn (fun j _hj y _hy => hC₀_bd y j _hj)
  set Cδ : Set EuclN := Metric.cthickening δ Kα with hCδ_def
  have hCδ_closed : IsClosed Cδ := Metric.isClosed_cthickening
  have hCδ_meas : MeasurableSet Cδ := hCδ_closed.measurableSet
  have h_ae_eq : (fun y => (χ y * coef y) * factor y)
      =ᵐ[(volume : Measure EuclN).restrict Ω]
      (fun y => coef y * factor y) := by
    have h_eq_on_Cδ : (fun y => (χ y * coef y) * factor y)
        =ᵐ[(volume : Measure EuclN).restrict Cδ]
        (fun y => coef y * factor y) := by
      refine (ae_restrict_iff' hCδ_meas).mpr ?_
      refine Filter.Eventually.of_forall fun y hy => ?_
      have hχy : χ y = 1 := hχ_one y hy
      change (χ y * coef y) * factor y = coef y * factor y
      rw [hχy]; ring
    have hKα_in_Cδ : Kα ⊆ Cδ := Metric.self_subset_cthickening _
    have h_diff_sub : Ω \ Cδ ⊆ Ω \ Kα := fun y hy =>
      ⟨hy.1, fun hyK => hy.2 (hKα_in_Cδ hyK)⟩
    have h_factor_ae_zero_diff : factor =ᵐ[(volume : Measure EuclN).restrict
        (Ω \ Cδ)] (fun _ => (0 : ℝ)) := by
      have h_abs : (volume : Measure EuclN).restrict (Ω \ Cδ) ≪
          (volume : Measure EuclN).restrict (Ω \ Kα) :=
        MeasureTheory.Measure.absolutelyContinuous_of_le
          (MeasureTheory.Measure.restrict_mono h_diff_sub le_rfl)
      exact h_abs.ae_le hfactor_ae_zero
    have h_eq_on_diff : (fun y => (χ y * coef y) * factor y)
        =ᵐ[(volume : Measure EuclN).restrict (Ω \ Cδ)]
        (fun y => coef y * factor y) := by
      filter_upwards [h_factor_ae_zero_diff] with y hy
      show (χ y * coef y) * factor y = coef y * factor y
      rw [hy]; ring
    have h_eq_on_inter : (fun y => (χ y * coef y) * factor y)
        =ᵐ[(volume : Measure EuclN).restrict (Ω ∩ Cδ)]
        (fun y => coef y * factor y) := by
      have h_abs : (volume : Measure EuclN).restrict (Ω ∩ Cδ) ≪
          (volume : Measure EuclN).restrict Cδ :=
        MeasureTheory.Measure.absolutelyContinuous_of_le
          (MeasureTheory.Measure.restrict_mono Set.inter_subset_right le_rfl)
      exact h_abs.ae_le h_eq_on_Cδ
    have h_diff_meas : MeasurableSet (Ω \ Cδ) := hΩ_meas.diff hCδ_meas
    have h_cover : Ω = (Ω ∩ Cδ) ∪ (Ω \ Cδ) := by
      ext y; constructor
      · intro hy
        by_cases h : y ∈ Cδ
        · exact Or.inl ⟨hy, h⟩
        · exact Or.inr ⟨hy, h⟩
      · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
    have h_disj : Disjoint (Ω ∩ Cδ) (Ω \ Cδ) :=
      Set.disjoint_left.mpr fun y hy hy' => hy'.2 hy.2
    have hΩ_restrict_eq : (volume : Measure EuclN).restrict Ω =
        (volume : Measure EuclN).restrict ((Ω ∩ Cδ) ∪ (Ω \ Cδ)) := by
      rw [← h_cover]
    rw [hΩ_restrict_eq, MeasureTheory.Measure.restrict_union h_disj h_diff_meas]
    exact (MeasureTheory.ae_add_measure_iff).mpr ⟨h_eq_on_inter, h_eq_on_diff⟩
  have h_memWkp : MemWkp (d := Module.finrank ℝ E) K 2
      (fun y => coef y * factor y) Ω :=
    (MemWkp_congr_ae (d := Module.finrank ℝ E)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ_open h_ae_eq).mp h_prod_memWkp
  refine ⟨h_memWkp, Kc, le_of_lt _hKc_pos, ?_⟩
  have h_norm_eq : iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
      (fun y => coef y * factor y) Ω =
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
        (fun y => (χ y * coef y) * factor y) Ω :=
    (wkpNorm_congr_ae (d := Module.finrank ℝ E)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ_open h_ae_eq).symm
  rw [h_norm_eq]
  exact hKc_bd hfactor_memWkp

omit [CompleteSpace E] in
private lemma wkpNorm_coef_mul_factor_le_uniform
    (α : M) (K : ℕ)
    {coef : EuclN → ℝ}
    (hcoef_chart : ContDiffOn ℝ (⊤ : ℕ∞) coef
      (chartTargetEuclid (I := I) (M := M) α)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ factor : EuclN → ℝ,
      MemWkp (d := Module.finrank ℝ E) K 2 factor
          (chartTargetEuclid (I := I) (M := M) α) →
      (factor =ᵐ[(volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α \
          chartPouKernel (I := I) (M := M) α)] (fun _ => (0 : ℝ))) →
      MemWkp (d := Module.finrank ℝ E) K 2
          (fun y => coef y * factor y)
          (chartTargetEuclid (I := I) (M := M) α) ∧
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (fun y => coef y * factor y)
            (chartTargetEuclid (I := I) (M := M) α)
          ≤ ENNReal.ofReal C *
            iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 factor
              (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  set Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) α with hΩ_def
  set Kα : Set EuclN := chartPouKernel (I := I) (M := M) α with hKα_def
  have hΩ_open : IsOpen Ω := chartTargetEuclid_isOpen (I := I) (M := M) α
  have hΩ_meas : MeasurableSet Ω := hΩ_open.measurableSet
  have hKα_compact : IsCompact Kα := chartPouKernel_isCompact (I := I) (M := M) α
  have hKα_in : Kα ⊆ Ω :=
    chartPouKernel_subset_chartTargetEuclid (I := I) (M := M) α
  obtain ⟨δ, χ, hδ_pos, hδ_in, hχ_smooth, hχ_cs, _hχ_range, hχ_one, hχ_tsupp⟩ :=
    exists_smooth_cutoff_with_neighborhood (d := Module.finrank ℝ E)
      hKα_compact hΩ_open hKα_in
  have hχ_coef_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun y => χ y * coef y) := by
    have h_open_compl : IsOpen ((tsupport χ)ᶜ) :=
      (isClosed_tsupport _).isOpen_compl
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy_support : y ∈ tsupport χ
    · have hy_chart : y ∈ Ω := hχ_tsupp hy_support
      exact hχ_smooth.contDiffAt.mul
        ((hcoef_chart y hy_chart).contDiffAt (hΩ_open.mem_nhds hy_chart))
    · have h_eq_zero : (fun y => χ y * coef y)
          =ᶠ[𝓝 y] (fun _ : EuclN => (0 : ℝ)) := by
        filter_upwards [h_open_compl.mem_nhds hy_support] with z hz
        rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq h_eq_zero
  have hχ_coef_cs : HasCompactSupport (fun y => χ y * coef y) :=
    HasCompactSupport.mul_right hχ_cs
  obtain ⟨C₀, hC₀_nn, hC₀_bd⟩ :=
    exists_uniform_iteratedFDeriv_bound_of_smooth_compactSupport
      (d := Module.finrank ℝ E) hχ_coef_smooth hχ_coef_cs K
  obtain ⟨Kc, _hKc_pos, hKc_bd⟩ :=
    wkpNorm_smul_smooth_bounded_le (d := Module.finrank ℝ E) K
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num) hΩ_open hχ_coef_smooth
      hC₀_nn (fun j _hj y _hy => hC₀_bd y j _hj)
  set Cδ : Set EuclN := Metric.cthickening δ Kα with hCδ_def
  have hCδ_closed : IsClosed Cδ := Metric.isClosed_cthickening
  have hCδ_meas : MeasurableSet Cδ := hCδ_closed.measurableSet
  refine ⟨Kc, le_of_lt _hKc_pos, fun factor hfactor_memWkp hfactor_ae_zero => ?_⟩
  have h_prod_memWkp : MemWkp (d := Module.finrank ℝ E) K 2
      (fun y => (χ y * coef y) * factor y) Ω :=
    MemWkp.smul_smooth_bounded (d := Module.finrank ℝ E) K
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ_open hχ_coef_smooth
      (fun j _hj y _hy => hC₀_bd y j _hj) hfactor_memWkp
  have h_ae_eq : (fun y => (χ y * coef y) * factor y)
      =ᵐ[(volume : Measure EuclN).restrict Ω]
      (fun y => coef y * factor y) := by
    have h_eq_on_Cδ : (fun y => (χ y * coef y) * factor y)
        =ᵐ[(volume : Measure EuclN).restrict Cδ]
        (fun y => coef y * factor y) := by
      refine (ae_restrict_iff' hCδ_meas).mpr ?_
      refine Filter.Eventually.of_forall fun y hy => ?_
      have hχy : χ y = 1 := hχ_one y hy
      change (χ y * coef y) * factor y = coef y * factor y
      rw [hχy]; ring
    have hKα_in_Cδ : Kα ⊆ Cδ := Metric.self_subset_cthickening _
    have h_diff_sub : Ω \ Cδ ⊆ Ω \ Kα := fun y hy =>
      ⟨hy.1, fun hyK => hy.2 (hKα_in_Cδ hyK)⟩
    have h_factor_ae_zero_diff : factor =ᵐ[(volume : Measure EuclN).restrict
        (Ω \ Cδ)] (fun _ => (0 : ℝ)) := by
      have h_abs : (volume : Measure EuclN).restrict (Ω \ Cδ) ≪
          (volume : Measure EuclN).restrict (Ω \ Kα) :=
        MeasureTheory.Measure.absolutelyContinuous_of_le
          (MeasureTheory.Measure.restrict_mono h_diff_sub le_rfl)
      exact h_abs.ae_le hfactor_ae_zero
    have h_eq_on_diff : (fun y => (χ y * coef y) * factor y)
        =ᵐ[(volume : Measure EuclN).restrict (Ω \ Cδ)]
        (fun y => coef y * factor y) := by
      filter_upwards [h_factor_ae_zero_diff] with y hy
      show (χ y * coef y) * factor y = coef y * factor y
      rw [hy]; ring
    have h_eq_on_inter : (fun y => (χ y * coef y) * factor y)
        =ᵐ[(volume : Measure EuclN).restrict (Ω ∩ Cδ)]
        (fun y => coef y * factor y) := by
      have h_abs : (volume : Measure EuclN).restrict (Ω ∩ Cδ) ≪
          (volume : Measure EuclN).restrict Cδ :=
        MeasureTheory.Measure.absolutelyContinuous_of_le
          (MeasureTheory.Measure.restrict_mono Set.inter_subset_right le_rfl)
      exact h_abs.ae_le h_eq_on_Cδ
    have h_diff_meas : MeasurableSet (Ω \ Cδ) := hΩ_meas.diff hCδ_meas
    have h_cover : Ω = (Ω ∩ Cδ) ∪ (Ω \ Cδ) := by
      ext y; constructor
      · intro hy
        by_cases h : y ∈ Cδ
        · exact Or.inl ⟨hy, h⟩
        · exact Or.inr ⟨hy, h⟩
      · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
    have h_disj : Disjoint (Ω ∩ Cδ) (Ω \ Cδ) :=
      Set.disjoint_left.mpr fun y hy hy' => hy'.2 hy.2
    have hΩ_restrict_eq : (volume : Measure EuclN).restrict Ω =
        (volume : Measure EuclN).restrict ((Ω ∩ Cδ) ∪ (Ω \ Cδ)) := by
      rw [← h_cover]
    rw [hΩ_restrict_eq, MeasureTheory.Measure.restrict_union h_disj h_diff_meas]
    exact (MeasureTheory.ae_add_measure_iff).mpr ⟨h_eq_on_inter, h_eq_on_diff⟩
  have h_memWkp : MemWkp (d := Module.finrank ℝ E) K 2
      (fun y => coef y * factor y) Ω :=
    (MemWkp_congr_ae (d := Module.finrank ℝ E)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ_open h_ae_eq).mp h_prod_memWkp
  refine ⟨h_memWkp, ?_⟩
  have h_norm_eq : iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
      (fun y => coef y * factor y) Ω =
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
        (fun y => (χ y * coef y) * factor y) Ω :=
    (wkpNorm_congr_ae (d := Module.finrank ℝ E)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ_open h_ae_eq).symm
  rw [h_norm_eq]
  exact hKc_bd hfactor_memWkp

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    [SigmaCompactSpace M] in
private lemma memWkp_finset_sum
    {α : M} {K : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → EuclN → ℝ}
    (hf : ∀ i ∈ s, MemWkp (d := Module.finrank ℝ E) K 2 (f i)
      (chartTargetEuclid (I := I) (M := M) α)) :
    MemWkp (d := Module.finrank ℝ E) K 2
      (fun y => ∑ i ∈ s, f i y) (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have h_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact MemWkp_zero_fun (d := Module.finrank ℝ E)
        (by norm_num : (1 : ℝ≥0∞) ≤ 2) h_open
  | insert i s his ih =>
      have hi : MemWkp (d := Module.finrank ℝ E) K 2 (f i)
          (chartTargetEuclid (I := I) (M := M) α) :=
        hf i (Finset.mem_insert_self _ _)
      have hsum := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      have h_eq : (fun y => ∑ j ∈ insert i s, f j y) =
          (fun y => f i y + ∑ j ∈ s, f j y) := by
        funext y; rw [Finset.sum_insert his]
      rw [h_eq]
      exact MemWkp.add (d := Module.finrank ℝ E)
        (by norm_num : (1 : ℝ≥0∞) ≤ 2) h_open hi hsum

omit [CompleteSpace E] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma layerA_coeff_contDiffOn_chartTargetEuclid
    (g : SmoothRiemannianMetric I M) (α : M)
    (lₙ : Fin (Module.finrank ℝ E)) (a b : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α a b lₙ) y)
          (EuclideanSpace.single b 1))
      (chartTargetEuclid (I := I) (M := M) α) := by
  have h_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  have h_diffOn : ContDiffOn ℝ (⊤ : ℕ∞)
      (weightedInvGramDerivOnEuclid (I := I) g α a b lₙ)
      (chartTargetEuclid (I := I) (M := M) α) :=
    weightedInvGramDerivOnEuclid_contDiffOn (I := I) g α a b lₙ
  have h_fderiv : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α a b lₙ) y)
      (chartTargetEuclid (I := I) (M := M) α) :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen h_open).1 h_diffOn).2
  have h_eval : ContDiff ℝ (⊤ : ℕ∞)
      (fun (L : EuclN →L[ℝ] ℝ) => L (EuclideanSpace.single b 1)) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b (1 : ℝ))).contDiff
  exact h_eval.contDiffOn.comp h_fderiv (mapsTo_univ _ _)

omit [CompleteSpace E] in
lemma eigenvectorChartRHSDiffNumerator_ae_zero_off_chartPouKernel
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) (m : ℕ)
    (l : Fin (m + 1) → Fin (Module.finrank ℝ E))
    {fChartEffectivePrev : EuclN → ℝ}
    (h_prev_zero : fChartEffectivePrev =ᵐ[(volume : Measure EuclN).restrict
      (chartTargetEuclid (I := I) (M := M) α \
        chartPouKernel (I := I) (M := M) α)]
      (fun _ => (0 : ℝ))) :
    eigenvectorChartRHSDiffNumerator (I := I) (M := M)
        g r s i α P₀ m l fChartEffectivePrev
      =ᵐ[(volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α \
          chartPouKernel (I := I) (M := M) α)]
      (fun _ : EuclN => (0 : ℝ)) := by
  classical
  have hA_ae : ∀ a : Fin (Module.finrank ℝ E),
      eigenvectorChartIteratedPartial (I := I) (M := M)
        g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l))
        =ᵐ[(volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α \
            chartPouKernel (I := I) (M := M) α)]
        (fun _ => (0 : ℝ)) := fun a =>
    eigenvectorChartIteratedPartial_ae_zero_off_chartPouKernel
      (I := I) (M := M) g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l))
  have hB_ae : ∀ a b : Fin (Module.finrank ℝ E),
      chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 b
        (eigenvectorChartIteratedPartial (I := I) (M := M)
          g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)))
        (chartTargetEuclid (I := I) (M := M) α)
        =ᵐ[(volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α \
            chartPouKernel (I := I) (M := M) α)]
        (fun _ => (0 : ℝ)) := fun a b =>
    chosenWeakPartialOrZero_ae_zero_off_chartPouKernel_of_ae_zero
      (I := I) (M := M) α (hA_ae a) b
  have hC_ae := eigenvectorChartIteratedPartial_ae_zero_off_chartPouKernel
    (I := I) (M := M) g r s i α P₀ m (Fin.init l)
  have hE_ae := chosenWeakPartialOrZero_ae_zero_off_chartPouKernel_of_ae_zero
    (I := I) (M := M) α h_prev_zero (l (Fin.last m))
  have hA_sum_ae : (fun y => ∑ a : Fin (Module.finrank ℝ E),
      ∑ b : Fin (Module.finrank ℝ E),
        (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α a b
              (l (Fin.last m))) y)
            (EuclideanSpace.single b 1) *
          eigenvectorChartIteratedPartial (I := I) (M := M)
            g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)) y)
      =ᵐ[(volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α \
          chartPouKernel (I := I) (M := M) α)]
      (fun _ => (0 : ℝ)) := by
    have h_all : ∀ᵐ y ∂((volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α \
          chartPouKernel (I := I) (M := M) α)),
        ∀ a : Fin (Module.finrank ℝ E),
          eigenvectorChartIteratedPartial (I := I) (M := M)
            g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)) y = 0 := by
      rw [Filter.eventually_all]
      intro a
      exact hA_ae a
    filter_upwards [h_all] with y hy
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    change (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α a b
          (l (Fin.last m))) y)
        (EuclideanSpace.single b 1) *
      eigenvectorChartIteratedPartial (I := I) (M := M)
        g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)) y = 0
    rw [hy a]; ring
  have hB_sum_ae : (fun y => ∑ a : Fin (Module.finrank ℝ E),
      ∑ b : Fin (Module.finrank ℝ E),
        weightedInvGramDerivOnEuclid (I := I) g α a b (l (Fin.last m)) y *
          chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 b
            (eigenvectorChartIteratedPartial (I := I) (M := M)
              g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)))
            (chartTargetEuclid (I := I) (M := M) α) y)
      =ᵐ[(volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α \
          chartPouKernel (I := I) (M := M) α)]
      (fun _ => (0 : ℝ)) := by
    have h_all : ∀ᵐ y ∂((volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α \
          chartPouKernel (I := I) (M := M) α)),
        ∀ a : Fin (Module.finrank ℝ E), ∀ b : Fin (Module.finrank ℝ E),
          chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 b
            (eigenvectorChartIteratedPartial (I := I) (M := M)
              g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)))
            (chartTargetEuclid (I := I) (M := M) α) y = 0 := by
      rw [Filter.eventually_all]
      intro a
      rw [Filter.eventually_all]
      intro b
      exact hB_ae a b
    filter_upwards [h_all] with y hy
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    change weightedInvGramDerivOnEuclid (I := I) g α a b (l (Fin.last m)) y *
      chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 b
        (eigenvectorChartIteratedPartial (I := I) (M := M)
          g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)))
        (chartTargetEuclid (I := I) (M := M) α) y = 0
    rw [hy a b]; ring
  have hC_term_ae : (fun y =>
      densityDerivOnEuclid (I := I) g α (l (Fin.last m)) y *
        eigenvectorChartIteratedPartial (I := I) (M := M)
          g r s i α P₀ m (Fin.init l) y)
      =ᵐ[(volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α \
          chartPouKernel (I := I) (M := M) α)]
      (fun _ => (0 : ℝ)) := by
    filter_upwards [hC_ae] with y hy
    show densityDerivOnEuclid (I := I) g α (l (Fin.last m)) y *
      eigenvectorChartIteratedPartial (I := I) (M := M)
        g r s i α P₀ m (Fin.init l) y = 0
    rw [hy]; ring
  have hD_term_ae : (fun y =>
      densityDerivOnEuclid (I := I) g α (l (Fin.last m)) y * fChartEffectivePrev y)
      =ᵐ[(volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α \
          chartPouKernel (I := I) (M := M) α)]
      (fun _ => (0 : ℝ)) := by
    filter_upwards [h_prev_zero] with y hy
    show densityDerivOnEuclid (I := I) g α (l (Fin.last m)) y *
      fChartEffectivePrev y = 0
    rw [hy]; ring
  have hE_term_ae : (fun y =>
      densityOnEuclid (I := I) g α y *
        chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 (l (Fin.last m))
          fChartEffectivePrev (chartTargetEuclid (I := I) (M := M) α) y)
      =ᵐ[(volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α \
          chartPouKernel (I := I) (M := M) α)]
      (fun _ => (0 : ℝ)) := by
    filter_upwards [hE_ae] with y hy
    show densityOnEuclid (I := I) g α y *
      chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 (l (Fin.last m))
        fChartEffectivePrev (chartTargetEuclid (I := I) (M := M) α) y = 0
    rw [hy]; ring
  filter_upwards [hA_sum_ae, hB_sum_ae, hC_term_ae, hD_term_ae, hE_term_ae]
    with y hA hB hC hD hE
  show eigenvectorChartRHSDiffNumerator (I := I) (M := M)
      g r s i α P₀ m l fChartEffectivePrev y = 0
  unfold eigenvectorChartRHSDiffNumerator
  rw [hA, hB, hC, hD, hE]; ring

omit [CompleteSpace E] in
lemma eigenvectorChartRHSDiffNumerator_memWkp_of_iter
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) (m K : ℕ)
    (l : Fin (m + 1) → Fin (Module.finrank ℝ E))
    {fChartEffectivePrev : EuclN → ℝ}
    (h_iter : ∀ (j : ℕ) (idx : Fin j → Fin (Module.finrank ℝ E)),
      MemWkp (d := Module.finrank ℝ E) (2 + K) 2
        (eigenvectorChartIteratedPartial (I := I) (M := M)
          g r s i α P₀ j idx)
        (chartTargetEuclid (I := I) (M := M) α))
    (h_prev : MemWkp (d := Module.finrank ℝ E) (K + 1) 2 fChartEffectivePrev
      (chartTargetEuclid (I := I) (M := M) α))
    (h_prev_zero : fChartEffectivePrev =ᵐ[(volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α \
          chartPouKernel (I := I) (M := M) α)] (fun _ => (0 : ℝ))) :
    MemWkp (d := Module.finrank ℝ E) K 2
      (eigenvectorChartRHSDiffNumerator (I := I) (M := M)
        g r s i α P₀ m l fChartEffectivePrev)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have h_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  have hA : MemWkp (d := Module.finrank ℝ E) K 2
      (fun y => ∑ a : Fin (Module.finrank ℝ E),
        ∑ b : Fin (Module.finrank ℝ E),
          (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α a b
                (l (Fin.last m))) y)
              (EuclideanSpace.single b 1) *
            eigenvectorChartIteratedPartial (I := I) (M := M)
              g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)) y)
      (chartTargetEuclid (I := I) (M := M) α) := by
    have h_pair : ∀ a b : Fin (Module.finrank ℝ E),
        MemWkp (d := Module.finrank ℝ E) K 2
          (fun y =>
            (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α a b
                  (l (Fin.last m))) y)
                (EuclideanSpace.single b 1) *
              eigenvectorChartIteratedPartial (I := I) (M := M)
                g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)) y)
          (chartTargetEuclid (I := I) (M := M) α) := by
      intro a b
      have h_factor_memWkp : MemWkp (d := Module.finrank ℝ E) K 2
          (eigenvectorChartIteratedPartial (I := I) (M := M)
            g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)))
          (chartTargetEuclid (I := I) (M := M) α) :=
        (h_iter (m + 1) (Fin.cons a (Fin.init l))).le_of_le (by omega)
      have h_factor_ae_zero :=
        eigenvectorChartIteratedPartial_ae_zero_off_chartPouKernel
          (I := I) (M := M) g r s i α P₀ (m + 1)
          (Fin.cons a (Fin.init l))
      exact (wkpNorm_coef_mul_factor_le (I := I) (M := M) α K
        (layerA_coeff_contDiffOn_chartTargetEuclid (I := I) (M := M)
          g α (l (Fin.last m)) a b) h_factor_memWkp h_factor_ae_zero).1
    have h_inner : ∀ a : Fin (Module.finrank ℝ E),
        MemWkp (d := Module.finrank ℝ E) K 2
          (fun y => ∑ b : Fin (Module.finrank ℝ E),
            (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α a b
                  (l (Fin.last m))) y)
                (EuclideanSpace.single b 1) *
              eigenvectorChartIteratedPartial (I := I) (M := M)
                g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)) y)
          (chartTargetEuclid (I := I) (M := M) α) := fun a =>
      memWkp_finset_sum (I := I) (M := M) (α := α) (K := K) Finset.univ
        (fun b _hb => h_pair a b)
    exact memWkp_finset_sum (I := I) (M := M) (α := α) (K := K) Finset.univ
      (fun a _ha => h_inner a)
  have hB : MemWkp (d := Module.finrank ℝ E) K 2
      (fun y => ∑ a : Fin (Module.finrank ℝ E),
        ∑ b : Fin (Module.finrank ℝ E),
          weightedInvGramDerivOnEuclid (I := I) g α a b (l (Fin.last m)) y *
            chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 b
              (eigenvectorChartIteratedPartial (I := I) (M := M)
                g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)))
              (chartTargetEuclid (I := I) (M := M) α) y)
      (chartTargetEuclid (I := I) (M := M) α) := by
    have h_pair : ∀ a b : Fin (Module.finrank ℝ E),
        MemWkp (d := Module.finrank ℝ E) K 2
          (fun y =>
            weightedInvGramDerivOnEuclid (I := I) g α a b (l (Fin.last m)) y *
              chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 b
                (eigenvectorChartIteratedPartial (I := I) (M := M)
                  g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)))
                (chartTargetEuclid (I := I) (M := M) α) y)
          (chartTargetEuclid (I := I) (M := M) α) := by
      intro a b
      have h_inner_memWkp_succ : MemWkp (d := Module.finrank ℝ E) (K + 1) 2
          (eigenvectorChartIteratedPartial (I := I) (M := M)
            g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)))
          (chartTargetEuclid (I := I) (M := M) α) :=
        (h_iter (m + 1) (Fin.cons a (Fin.init l))).le_of_le (by omega)
      have h_factor_memWkp : MemWkp (d := Module.finrank ℝ E) K 2
          (chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 b
            (eigenvectorChartIteratedPartial (I := I) (M := M)
              g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)))
            (chartTargetEuclid (I := I) (M := M) α))
          (chartTargetEuclid (I := I) (M := M) α) :=
        h_inner_memWkp_succ.chosenWeakPartial_mem b
      have h_inner_ae :=
        eigenvectorChartIteratedPartial_ae_zero_off_chartPouKernel
          (I := I) (M := M) g r s i α P₀ (m + 1)
          (Fin.cons a (Fin.init l))
      have h_factor_ae_zero :=
        chosenWeakPartialOrZero_ae_zero_off_chartPouKernel_of_ae_zero
          (I := I) (M := M) α h_inner_ae b
      exact (wkpNorm_coef_mul_factor_le (I := I) (M := M) α K
        (weightedInvGramDerivOnEuclid_contDiffOn (I := I) g α a b
          (l (Fin.last m))) h_factor_memWkp h_factor_ae_zero).1
    have h_inner : ∀ a : Fin (Module.finrank ℝ E),
        MemWkp (d := Module.finrank ℝ E) K 2
          (fun y => ∑ b : Fin (Module.finrank ℝ E),
            weightedInvGramDerivOnEuclid (I := I) g α a b (l (Fin.last m)) y *
              chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 b
                (eigenvectorChartIteratedPartial (I := I) (M := M)
                  g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)))
                (chartTargetEuclid (I := I) (M := M) α) y)
          (chartTargetEuclid (I := I) (M := M) α) := fun a =>
      memWkp_finset_sum (I := I) (M := M) (α := α) (K := K) Finset.univ
        (fun b _hb => h_pair a b)
    exact memWkp_finset_sum (I := I) (M := M) (α := α) (K := K) Finset.univ
      (fun a _ha => h_inner a)
  have hC : MemWkp (d := Module.finrank ℝ E) K 2
      (fun y =>
        densityDerivOnEuclid (I := I) g α (l (Fin.last m)) y *
          eigenvectorChartIteratedPartial (I := I) (M := M)
            g r s i α P₀ m (Fin.init l) y)
      (chartTargetEuclid (I := I) (M := M) α) := by
    have h_factor_memWkp : MemWkp (d := Module.finrank ℝ E) K 2
        (eigenvectorChartIteratedPartial (I := I) (M := M)
          g r s i α P₀ m (Fin.init l))
        (chartTargetEuclid (I := I) (M := M) α) :=
      (h_iter m (Fin.init l)).le_of_le (by omega)
    have h_factor_ae_zero :=
      eigenvectorChartIteratedPartial_ae_zero_off_chartPouKernel
        (I := I) (M := M) g r s i α P₀ m (Fin.init l)
    exact (wkpNorm_coef_mul_factor_le (I := I) (M := M) α K
      (densityDerivOnEuclid_contDiffOn (I := I) g α (l (Fin.last m)))
      h_factor_memWkp h_factor_ae_zero).1
  have hD : MemWkp (d := Module.finrank ℝ E) K 2
      (fun y =>
        densityDerivOnEuclid (I := I) g α (l (Fin.last m)) y * fChartEffectivePrev y)
      (chartTargetEuclid (I := I) (M := M) α) :=
    (wkpNorm_coef_mul_factor_le (I := I) (M := M) α K
      (densityDerivOnEuclid_contDiffOn (I := I) g α (l (Fin.last m)))
      (h_prev.le_of_le (by omega)) h_prev_zero).1
  have hE : MemWkp (d := Module.finrank ℝ E) K 2
      (fun y =>
        densityOnEuclid (I := I) g α y *
          chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 (l (Fin.last m))
            fChartEffectivePrev (chartTargetEuclid (I := I) (M := M) α) y)
      (chartTargetEuclid (I := I) (M := M) α) := by
    have h_factor_memWkp : MemWkp (d := Module.finrank ℝ E) K 2
        (chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 (l (Fin.last m))
          fChartEffectivePrev (chartTargetEuclid (I := I) (M := M) α))
        (chartTargetEuclid (I := I) (M := M) α) :=
      h_prev.chosenWeakPartial_mem (l (Fin.last m))
    have h_factor_ae_zero :=
      chosenWeakPartialOrZero_ae_zero_off_chartPouKernel_of_ae_zero
        (I := I) (M := M) α h_prev_zero (l (Fin.last m))
    exact (wkpNorm_coef_mul_factor_le (I := I) (M := M) α K
      (densityOnEuclid_contDiffOn (I := I) g α)
      h_factor_memWkp h_factor_ae_zero).1
  have h_step1 := MemWkp.add (d := Module.finrank ℝ E)
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) h_open hA hB
  have h_step2 := MemWkp.sub (d := Module.finrank ℝ E)
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) h_open h_step1 hC
  have h_step3 := MemWkp.add (d := Module.finrank ℝ E)
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) h_open h_step2 hD
  have h_step4 := MemWkp.add (d := Module.finrank ℝ E)
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) h_open h_step3 hE
  have h_eq : (fun y =>
      ((((∑ a : Fin (Module.finrank ℝ E),
        ∑ b : Fin (Module.finrank ℝ E),
          (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α a b
                (l (Fin.last m))) y)
              (EuclideanSpace.single b 1) *
            eigenvectorChartIteratedPartial (I := I) (M := M)
              g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)) y) +
        (∑ a : Fin (Module.finrank ℝ E),
          ∑ b : Fin (Module.finrank ℝ E),
            weightedInvGramDerivOnEuclid (I := I) g α a b (l (Fin.last m)) y *
              chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 b
                (eigenvectorChartIteratedPartial (I := I) (M := M)
                  g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)))
                (chartTargetEuclid (I := I) (M := M) α) y)) -
        densityDerivOnEuclid (I := I) g α (l (Fin.last m)) y *
          eigenvectorChartIteratedPartial (I := I) (M := M)
            g r s i α P₀ m (Fin.init l) y) +
        densityDerivOnEuclid (I := I) g α (l (Fin.last m)) y *
          fChartEffectivePrev y) +
        densityOnEuclid (I := I) g α y *
          chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 (l (Fin.last m))
            fChartEffectivePrev (chartTargetEuclid (I := I) (M := M) α) y) =
      eigenvectorChartRHSDiffNumerator (I := I) (M := M)
        g r s i α P₀ m l fChartEffectivePrev := by
    funext y
    rfl
  rw [← h_eq]
  exact h_step4

section DivDensityBound

omit [CompleteSpace E] in
theorem eigenvectorChartRHSDiffNumerator_div_density_wkpNorm_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) (m K : ℕ)
    (l : Fin (m + 1) → Fin (Module.finrank ℝ E))
    (fChartEffectivePrev : EuclN → ℝ)
    (h_iter : ∀ (j : ℕ) (idx : Fin j → Fin (Module.finrank ℝ E)),
      MemWkp (d := Module.finrank ℝ E) (2 + K) 2
        (eigenvectorChartIteratedPartial (I := I) (M := M)
          g r s i α P₀ j idx)
        (chartTargetEuclid (I := I) (M := M) α))
    (h_prev : MemWkp (d := Module.finrank ℝ E) (K + 1) 2 fChartEffectivePrev
      (chartTargetEuclid (I := I) (M := M) α))
    (h_prev_zero : fChartEffectivePrev =ᵐ[(volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α \
          chartPouKernel (I := I) (M := M) α)] (fun _ => (0 : ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (fun y =>
            eigenvectorChartRHSDiffNumerator (I := I) (M := M)
              g r s i α P₀ m l fChartEffectivePrev y /
            densityOnEuclid (I := I) g α y)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal C *
          diffNumeratorAggregateK (I := I) (M := M)
            g r s i α P₀ m K l fChartEffectivePrev := by
  classical
  set Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) α with hΩ_def
  set A := diffNumeratorAggregateK (I := I) (M := M)
    g r s i α P₀ m K l fChartEffectivePrev with hA_def
  set numFun : EuclN → ℝ := eigenvectorChartRHSDiffNumerator
    (I := I) (M := M) g r s i α P₀ m l fChartEffectivePrev with hnumFun_def
  have h_eq : (fun y => numFun y / densityOnEuclid (I := I) g α y) =
      (fun y => (1 / densityOnEuclid (I := I) g α y) * numFun y) := by
    funext y
    rw [one_div, mul_comm, ← div_eq_mul_inv]
  rw [h_eq]
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := eigenvectorChartRHSDiffNumerator_wkpNorm_le
    (I := I) (M := M) g r s i α P₀ m K l fChartEffectivePrev
    h_iter h_prev h_prev_zero
  rw [← hΩ_def, ← hA_def, ← hnumFun_def] at hC₁
  have h_num_memWkp : MemWkp (d := Module.finrank ℝ E) K 2 numFun Ω := by
    rw [hnumFun_def, ← hΩ_def] at *
    exact eigenvectorChartRHSDiffNumerator_memWkp_of_iter
      (I := I) (M := M) g r s i α P₀ m K l
      h_iter h_prev h_prev_zero
  have h_num_ae_zero :
      numFun =ᵐ[(volume : Measure EuclN).restrict
        (Ω \ chartPouKernel (I := I) (M := M) α)] (fun _ : EuclN => (0 : ℝ)) := by
    rw [hnumFun_def, hΩ_def]
    exact eigenvectorChartRHSDiffNumerator_ae_zero_off_chartPouKernel
      (I := I) (M := M) g r s i α P₀ m l h_prev_zero
  obtain ⟨_h_prod_mem, C₂, hC₂_nn, hC₂⟩ := wkpNorm_coef_mul_factor_le
    (I := I) (M := M) α K
    (one_div_densityOnEuclid_contDiffOn (I := I) (M := M) g α)
    h_num_memWkp h_num_ae_zero
  rw [← hΩ_def] at hC₂
  refine ⟨C₂ * C₁, mul_nonneg hC₂_nn hC₁_nn, ?_⟩
  calc
    iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
        (fun y => (1 / densityOnEuclid (I := I) g α y) * numFun y) Ω
        ≤ ENNReal.ofReal C₂ * iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 numFun Ω :=
          hC₂
    _ ≤ ENNReal.ofReal C₂ * (ENNReal.ofReal C₁ * A) := by
          gcongr
    _ = ENNReal.ofReal (C₂ * C₁) * A := by
          rw [ENNReal.ofReal_mul hC₂_nn, mul_assoc]

omit [CompleteSpace E] in
theorem eigenvectorChartRHSDiffNumerator_div_density_wkpNorm_le_uniform
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) (m K : ℕ)
    (l : Fin (m + 1) → Fin (Module.finrank ℝ E))
    (fChartEffectivePrev : TensorEigenIdx (I := I) (M := M) g r s → EuclN → ℝ)
    (h_iter : ∀ (i : TensorEigenIdx (I := I) (M := M) g r s)
        (j : ℕ) (idx : Fin j → Fin (Module.finrank ℝ E)),
      MemWkp (d := Module.finrank ℝ E) (2 + K) 2
        (eigenvectorChartIteratedPartial (I := I) (M := M)
          g r s i α P₀ j idx)
        (chartTargetEuclid (I := I) (M := M) α))
    (h_prev : ∀ i : TensorEigenIdx (I := I) (M := M) g r s,
      MemWkp (d := Module.finrank ℝ E) (K + 1) 2 (fChartEffectivePrev i)
        (chartTargetEuclid (I := I) (M := M) α))
    (h_prev_zero : ∀ i : TensorEigenIdx (I := I) (M := M) g r s,
      (fChartEffectivePrev i) =ᵐ[(volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α \
            chartPouKernel (I := I) (M := M) α)] (fun _ => (0 : ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ i : TensorEigenIdx (I := I) (M := M) g r s,
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (fun y =>
              eigenvectorChartRHSDiffNumerator (I := I) (M := M)
                g r s i α P₀ m l (fChartEffectivePrev i) y /
              densityOnEuclid (I := I) g α y)
            (chartTargetEuclid (I := I) (M := M) α)
          ≤ ENNReal.ofReal C *
            diffNumeratorAggregateK (I := I) (M := M)
              g r s i α P₀ m K l (fChartEffectivePrev i) := by
  classical
  set Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) α with hΩ_def
  obtain ⟨C₁, hC₁_nn, hC₁⟩ :=
    eigenvectorChartRHSDiffNumerator_wkpNorm_le_uniform
      (I := I) (M := M) g r s α P₀ m K l fChartEffectivePrev
      h_iter h_prev h_prev_zero
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := wkpNorm_coef_mul_factor_le_uniform
    (I := I) (M := M) α K
    (one_div_densityOnEuclid_contDiffOn (I := I) (M := M) g α)
  refine ⟨C₂ * C₁, mul_nonneg hC₂_nn hC₁_nn, fun i => ?_⟩
  set A := diffNumeratorAggregateK (I := I) (M := M)
    g r s i α P₀ m K l (fChartEffectivePrev i) with hA_def
  set numFun : EuclN → ℝ := eigenvectorChartRHSDiffNumerator
    (I := I) (M := M) g r s i α P₀ m l (fChartEffectivePrev i) with hnumFun_def
  have h_eq : (fun y => numFun y / densityOnEuclid (I := I) g α y) =
      (fun y => (1 / densityOnEuclid (I := I) g α y) * numFun y) := by
    funext y
    rw [one_div, mul_comm, ← div_eq_mul_inv]
  rw [h_eq]
  have hC₁_i : iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 numFun Ω
      ≤ ENNReal.ofReal C₁ * A := by
    have := hC₁ i
    rw [← hnumFun_def, ← hΩ_def, ← hA_def] at this
    exact this
  have h_num_memWkp : MemWkp (d := Module.finrank ℝ E) K 2 numFun Ω := by
    rw [hnumFun_def, hΩ_def]
    exact eigenvectorChartRHSDiffNumerator_memWkp_of_iter
      (I := I) (M := M) g r s i α P₀ m K l
      (h_iter i) (h_prev i) (h_prev_zero i)
  have h_num_ae_zero :
      numFun =ᵐ[(volume : Measure EuclN).restrict
        (Ω \ chartPouKernel (I := I) (M := M) α)] (fun _ : EuclN => (0 : ℝ)) := by
    rw [hnumFun_def, hΩ_def]
    exact eigenvectorChartRHSDiffNumerator_ae_zero_off_chartPouKernel
      (I := I) (M := M) g r s i α P₀ m l (h_prev_zero i)
  have hC₂_i := (hC₂ numFun h_num_memWkp h_num_ae_zero).2
  rw [← hΩ_def] at hC₂_i
  calc
    iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
        (fun y => (1 / densityOnEuclid (I := I) g α y) * numFun y) Ω
        ≤ ENNReal.ofReal C₂ * iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 numFun Ω :=
          hC₂_i
    _ ≤ ENNReal.ofReal C₂ * (ENNReal.ofReal C₁ * A) := by
          gcongr
    _ = ENNReal.ofReal (C₂ * C₁) * A := by
          rw [ENNReal.ofReal_mul hC₂_nn, mul_assoc]

end DivDensityBound

section IteratedStepBound

omit [CompleteSpace E] in
theorem eigenvectorChartIteratedStep_wkpNorm_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) (m K : ℕ)
    (dirs : Fin m → Fin (Module.finrank ℝ E))
    {fChartEffectivePrev : EuclN → ℝ}
    (l : Fin (Module.finrank ℝ E))
    (h_iter : ∀ (j : ℕ) (idx : Fin j → Fin (Module.finrank ℝ E)),
      MemWkp (d := Module.finrank ℝ E) (2 + K) 2
        (eigenvectorChartIteratedPartial (I := I) (M := M)
          g r s i α P₀ j idx)
        (chartTargetEuclid (I := I) (M := M) α))
    (h_prev : MemWkp (d := Module.finrank ℝ E) (K + 1) 2 fChartEffectivePrev
      (chartTargetEuclid (I := I) (M := M) α))
    (h_prev_zero : fChartEffectivePrev =ᵐ[(volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α \
          chartPouKernel (I := I) (M := M) α)] (fun _ => (0 : ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (eigenvectorChartIteratedStep (I := I) (M := M)
            g r s i α P₀ m dirs fChartEffectivePrev l)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal C *
          diffNumeratorAggregateK (I := I) (M := M)
            g r s i α P₀ m K (Fin.snoc dirs l) fChartEffectivePrev := by
  classical
  set Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) α with hΩ_def
  set Q : EuclN → ℝ := fun y =>
    eigenvectorChartRHSDiffNumerator (I := I) (M := M)
      g r s i α P₀ m (Fin.snoc dirs l) fChartEffectivePrev y /
    densityOnEuclid (I := I) g α y with hQ_def
  have h_step_eq :
      eigenvectorChartIteratedStep (I := I) (M := M)
        g r s i α P₀ m dirs fChartEffectivePrev l =
      Set.indicator (chartPouKernel (I := I) (M := M) α) Q := by
    unfold eigenvectorChartIteratedStep
    have h_num := eigenvectorChartIteratedStepNumerator_eq_rhsDiffNumerator
      (I := I) (M := M) g r s i α P₀ m dirs fChartEffectivePrev l
    funext y
    simp only [hQ_def]
    rw [h_num]
  have hQ_ae_zero : Q =ᵐ[(volume : Measure EuclN).restrict
      (Ω \ chartPouKernel (I := I) (M := M) α)]
      (fun _ : EuclN => (0 : ℝ)) := by
    rw [hQ_def, hΩ_def]
    exact eigenvectorChartRHSDiffNumerator_div_density_ae_zero_off_chartPouKernel
      (I := I) (M := M) g r s i α P₀ m (Fin.snoc dirs l) h_prev_zero
  have h_indicator_ae_eq_Q :
      Set.indicator (chartPouKernel (I := I) (M := M) α) Q =ᵐ[
        (volume : Measure EuclN).restrict Ω] Q := by
    set Kα : Set EuclN := chartPouKernel (I := I) (M := M) α with hKα_def
    have hΩ_meas : MeasurableSet Ω :=
      (chartTargetEuclid_isOpen (I := I) (M := M) α).measurableSet
    have hKα_meas : MeasurableSet Kα :=
      chartPouKernel_measurableSet (I := I) (M := M) α
    have h_inter_meas : MeasurableSet (Ω ∩ Kα) := hΩ_meas.inter hKα_meas
    have h_eq_on_inter : Set.indicator Kα Q =ᵐ[
        (volume : Measure EuclN).restrict (Ω ∩ Kα)] Q := by
      refine (ae_restrict_iff' h_inter_meas).mpr ?_
      refine Filter.Eventually.of_forall fun y hy => ?_
      exact Set.indicator_of_mem hy.2 _
    have h_diff_meas : MeasurableSet (Ω \ Kα) := hΩ_meas.diff hKα_meas
    have h_indicator_ae_zero : Set.indicator Kα Q =ᵐ[
        (volume : Measure EuclN).restrict (Ω \ Kα)]
        (fun _ : EuclN => (0 : ℝ)) := by
      refine (ae_restrict_iff' h_diff_meas).mpr ?_
      refine Filter.Eventually.of_forall fun y hy => ?_
      exact Set.indicator_of_notMem hy.2 _
    have h_eq_on_diff : Set.indicator Kα Q =ᵐ[
        (volume : Measure EuclN).restrict (Ω \ Kα)] Q := by
      filter_upwards [h_indicator_ae_zero, hQ_ae_zero] with y h0 hQ0
      rw [h0, hQ0]
    have h_cover : Ω = (Ω ∩ Kα) ∪ (Ω \ Kα) := by
      ext y; constructor
      · intro hy
        by_cases h : y ∈ Kα
        · exact Or.inl ⟨hy, h⟩
        · exact Or.inr ⟨hy, h⟩
      · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
    have h_disj : Disjoint (Ω ∩ Kα) (Ω \ Kα) :=
      Set.disjoint_left.mpr fun y hy hy' => hy'.2 hy.2
    have hΩ_restrict_eq : (volume : Measure EuclN).restrict Ω =
        (volume : Measure EuclN).restrict ((Ω ∩ Kα) ∪ (Ω \ Kα)) := by
      rw [← h_cover]
    rw [hΩ_restrict_eq, MeasureTheory.Measure.restrict_union h_disj h_diff_meas]
    exact (MeasureTheory.ae_add_measure_iff).mpr ⟨h_eq_on_inter, h_eq_on_diff⟩
  have h_norm_eq : iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
      (eigenvectorChartIteratedStep (I := I) (M := M)
        g r s i α P₀ m dirs fChartEffectivePrev l) Ω =
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 Q Ω := by
    rw [h_step_eq]
    exact wkpNorm_congr_ae (d := Module.finrank ℝ E)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (chartTargetEuclid_isOpen (I := I) (M := M) α) h_indicator_ae_eq_Q
  obtain ⟨C, hC_nn, hC⟩ :=
    eigenvectorChartRHSDiffNumerator_div_density_wkpNorm_le
      (I := I) (M := M) g r s i α P₀ m K (Fin.snoc dirs l) fChartEffectivePrev
      h_iter h_prev h_prev_zero
  refine ⟨C, hC_nn, ?_⟩
  rw [← hΩ_def] at hC
  rw [h_norm_eq, hQ_def]
  exact hC

omit [CompleteSpace E] in
theorem eigenvectorChartIteratedStep_wkpNorm_le_uniform
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) (m K : ℕ)
    (dirs : Fin m → Fin (Module.finrank ℝ E))
    (l : Fin (Module.finrank ℝ E))
    (fChartEffectivePrev : TensorEigenIdx (I := I) (M := M) g r s → EuclN → ℝ)
    (h_iter : ∀ (i : TensorEigenIdx (I := I) (M := M) g r s)
        (j : ℕ) (idx : Fin j → Fin (Module.finrank ℝ E)),
      MemWkp (d := Module.finrank ℝ E) (2 + K) 2
        (eigenvectorChartIteratedPartial (I := I) (M := M)
          g r s i α P₀ j idx)
        (chartTargetEuclid (I := I) (M := M) α))
    (h_prev : ∀ i : TensorEigenIdx (I := I) (M := M) g r s,
      MemWkp (d := Module.finrank ℝ E) (K + 1) 2 (fChartEffectivePrev i)
        (chartTargetEuclid (I := I) (M := M) α))
    (h_prev_zero : ∀ i : TensorEigenIdx (I := I) (M := M) g r s,
      (fChartEffectivePrev i) =ᵐ[(volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α \
            chartPouKernel (I := I) (M := M) α)] (fun _ => (0 : ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ i : TensorEigenIdx (I := I) (M := M) g r s,
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (eigenvectorChartIteratedStep (I := I) (M := M)
              g r s i α P₀ m dirs (fChartEffectivePrev i) l)
            (chartTargetEuclid (I := I) (M := M) α)
          ≤ ENNReal.ofReal C *
            diffNumeratorAggregateK (I := I) (M := M)
              g r s i α P₀ m K (Fin.snoc dirs l) (fChartEffectivePrev i) := by
  classical
  set Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) α with hΩ_def
  obtain ⟨C, hC_nn, hC⟩ :=
    eigenvectorChartRHSDiffNumerator_div_density_wkpNorm_le_uniform
      (I := I) (M := M) g r s α P₀ m K (Fin.snoc dirs l) fChartEffectivePrev
      h_iter h_prev h_prev_zero
  refine ⟨C, hC_nn, fun i => ?_⟩
  set Q : EuclN → ℝ := fun y =>
    eigenvectorChartRHSDiffNumerator (I := I) (M := M)
      g r s i α P₀ m (Fin.snoc dirs l) (fChartEffectivePrev i) y /
    densityOnEuclid (I := I) g α y with hQ_def
  have h_step_eq :
      eigenvectorChartIteratedStep (I := I) (M := M)
        g r s i α P₀ m dirs (fChartEffectivePrev i) l =
      Set.indicator (chartPouKernel (I := I) (M := M) α) Q := by
    unfold eigenvectorChartIteratedStep
    have h_num := eigenvectorChartIteratedStepNumerator_eq_rhsDiffNumerator
      (I := I) (M := M) g r s i α P₀ m dirs (fChartEffectivePrev i) l
    funext y
    simp only [hQ_def]
    rw [h_num]
  have hQ_ae_zero : Q =ᵐ[(volume : Measure EuclN).restrict
      (Ω \ chartPouKernel (I := I) (M := M) α)]
      (fun _ : EuclN => (0 : ℝ)) := by
    rw [hQ_def, hΩ_def]
    exact eigenvectorChartRHSDiffNumerator_div_density_ae_zero_off_chartPouKernel
      (I := I) (M := M) g r s i α P₀ m (Fin.snoc dirs l)
      (h_prev_zero i)
  have h_indicator_ae_eq_Q :
      Set.indicator (chartPouKernel (I := I) (M := M) α) Q =ᵐ[
        (volume : Measure EuclN).restrict Ω] Q := by
    set Kα : Set EuclN := chartPouKernel (I := I) (M := M) α with hKα_def
    have hΩ_meas : MeasurableSet Ω :=
      (chartTargetEuclid_isOpen (I := I) (M := M) α).measurableSet
    have hKα_meas : MeasurableSet Kα :=
      chartPouKernel_measurableSet (I := I) (M := M) α
    have h_inter_meas : MeasurableSet (Ω ∩ Kα) := hΩ_meas.inter hKα_meas
    have h_eq_on_inter : Set.indicator Kα Q =ᵐ[
        (volume : Measure EuclN).restrict (Ω ∩ Kα)] Q := by
      refine (ae_restrict_iff' h_inter_meas).mpr ?_
      refine Filter.Eventually.of_forall fun y hy => ?_
      exact Set.indicator_of_mem hy.2 _
    have h_diff_meas : MeasurableSet (Ω \ Kα) := hΩ_meas.diff hKα_meas
    have h_indicator_ae_zero : Set.indicator Kα Q =ᵐ[
        (volume : Measure EuclN).restrict (Ω \ Kα)]
        (fun _ : EuclN => (0 : ℝ)) := by
      refine (ae_restrict_iff' h_diff_meas).mpr ?_
      refine Filter.Eventually.of_forall fun y hy => ?_
      exact Set.indicator_of_notMem hy.2 _
    have h_eq_on_diff : Set.indicator Kα Q =ᵐ[
        (volume : Measure EuclN).restrict (Ω \ Kα)] Q := by
      filter_upwards [h_indicator_ae_zero, hQ_ae_zero] with y h0 hQ0
      rw [h0, hQ0]
    have h_cover : Ω = (Ω ∩ Kα) ∪ (Ω \ Kα) := by
      ext y; constructor
      · intro hy
        by_cases h : y ∈ Kα
        · exact Or.inl ⟨hy, h⟩
        · exact Or.inr ⟨hy, h⟩
      · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
    have h_disj : Disjoint (Ω ∩ Kα) (Ω \ Kα) :=
      Set.disjoint_left.mpr fun y hy hy' => hy'.2 hy.2
    have hΩ_restrict_eq : (volume : Measure EuclN).restrict Ω =
        (volume : Measure EuclN).restrict ((Ω ∩ Kα) ∪ (Ω \ Kα)) := by
      rw [← h_cover]
    rw [hΩ_restrict_eq, MeasureTheory.Measure.restrict_union h_disj h_diff_meas]
    exact (MeasureTheory.ae_add_measure_iff).mpr ⟨h_eq_on_inter, h_eq_on_diff⟩
  have h_norm_eq : iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
      (eigenvectorChartIteratedStep (I := I) (M := M)
        g r s i α P₀ m dirs (fChartEffectivePrev i) l) Ω =
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 Q Ω := by
    rw [h_step_eq]
    exact wkpNorm_congr_ae (d := Module.finrank ℝ E)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (chartTargetEuclid_isOpen (I := I) (M := M) α) h_indicator_ae_eq_Q
  have hC_i := hC i
  rw [← hΩ_def] at hC_i
  rw [h_norm_eq, hQ_def]
  exact hC_i

end IteratedStepBound

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/RightHandSide/Differentiated/Sobolev/IteratedStepBound.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/RightHandSide/Differentiated/Sobolev/Bounds.lean ======
section

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature


noncomputable section


open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Tensor.TensorRSRiemannian
open DifferentialGeometry.TensorRSNabla
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
  hiding chartTargetEuclid chartTargetEuclid_isOpen
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

section MainBound


omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma eigenIdx_val_pos
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    0 < i.fst.val := by
  obtain ⟨u, hu_mem, hu_ne⟩ := i.fst.hasEigenvalue.exists_hasEigenvector
  have hu_in : u ∈ tensorResolventEigenspace
      (I := I) (M := M) g r s i.fst.val := hu_mem
  exact (tensorResolvent_eigenvalue_mem_unit_interval
    (I := I) (M := M) g r s hu_in hu_ne).1


omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma eigenIdx_val_le_one
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    i.fst.val ≤ 1 := by
  obtain ⟨u, hu_mem, hu_ne⟩ := i.fst.hasEigenvalue.exists_hasEigenvector
  have hu_in : u ∈ tensorResolventEigenspace
      (I := I) (M := M) g r s i.fst.val := hu_mem
  exact (tensorResolvent_eigenvalue_mem_unit_interval
    (I := I) (M := M) g r s hu_in hu_ne).2

end MainBound

open DifferentialGeometry.Analysis.Spectral in
def rhsZeroAggregate
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) (K : ℕ) : ℝ≥0∞ :=
  iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
      (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
          (tensorResolventEigenbasisVec (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M)
              g r s) i) α P₀ :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y)
      (chartTargetEuclid (I := I) (M := M) α)
    + (∑ β ∈ transportChartCenters (I := I) (M := M) α,
        ((∑ Q : TensorCompIdx (E := E) r s,
            iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (K + 1) 2
              (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
                  (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                    (eigenvectorResolvent (I := I) (M := M)
                      g r s i))
                  β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
                  EuclN → ℝ) y)
              (chartTargetEuclid (I := I) (M := M) β))
          + ∑ β' ∈ transportChartCenters (I := I) (M := M) β,
              ∑ Q : TensorCompIdx (E := E) r s,
                iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (K + 1) 2
                  (fun y => ((tensorL2ChartComponent (I := I) (M := M)
                      g r s
                      (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                        (eigenvectorResolvent (I := I) (M := M)
                          g r s i))
                      β' Q :
                      Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β')) :
                      EuclN → ℝ) y)
                  (chartTargetEuclid (I := I) (M := M) β')))
    + (∑ β ∈ transportChartCenters (I := I) (M := M) α,
        ∑ Q : TensorCompIdx (E := E) r s,
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
                (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                  (eigenvectorResolvent (I := I) (M := M)
                    g r s i))
                β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
                EuclN → ℝ) y)
            (chartTargetEuclid (I := I) (M := M) β))
    + (∑ P : TensorCompIdx (E := E) r s,
        ∑ k : Fin (Module.finrank ℝ E),
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (fun y => ((partialLpLimit (I := I) (M := M)
                g r s i α P k :
              Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
              EuclN → ℝ) y)
            (chartTargetEuclid (I := I) (M := M) α))
    + (∑ p : TensorCompIdx (E := E) r s,
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (fun y => ((componentLpLimit (I := I) (M := M)
              g r s i α p :
            Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
            EuclN → ℝ) y)
          (chartTargetEuclid (I := I) (M := M) α))
    + (∑ P : TensorCompIdx (E := E) r s,
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (fun y => ((crossRightLimitComponent (I := I) (M := M)
              g r s i α P :
            Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
            EuclN → ℝ) y)
          (chartTargetEuclid (I := I) (M := M) α))
    + (∑ P : TensorCompIdx (E := E) r s,
        ∑ l : Fin (Module.finrank ℝ E),
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (fun y => ((cutoffPartialLpLimit (I := I) (M := M)
                g r s i α P l :
              Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
              EuclN → ℝ) y)
            (chartTargetEuclid (I := I) (M := M) α))

def diffRHSHead
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) (m K : ℕ)
    (l : Fin (m + 1) → Fin (Module.finrank ℝ E)) : ℝ≥0∞ :=
  (∑ a : Fin (Module.finrank ℝ E),
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (2 + K) 2
        (eigenvectorChartIteratedPartial (I := I) (M := M)
          g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)))
        (chartTargetEuclid (I := I) (M := M) α))
    + iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (2 + K) 2
        (eigenvectorChartIteratedPartial (I := I) (M := M)
          g r s i α P₀ m (Fin.init l))
        (chartTargetEuclid (I := I) (M := M) α)

def diffRHSAggregate
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) (m K : ℕ)
    (l : Fin m → Fin (Module.finrank ℝ E)) : ℝ≥0∞ :=
  match m, l with
  | 0, _ => rhsZeroAggregate (I := I) (M := M) g r s i α P₀ K
  | m + 1, l =>
      diffRHSHead (I := I) (M := M) g r s i α P₀ m K l +
        diffRHSAggregate g r s i α P₀ m (K + 1) (Fin.init l)

omit [CompleteSpace E] in
private theorem diffRHSAggregate_zero
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) (K : ℕ)
    (l : Fin 0 → Fin (Module.finrank ℝ E)) :
    diffRHSAggregate (I := I) (M := M) g r s i α P₀ 0 K l =
      rhsZeroAggregate (I := I) (M := M) g r s i α P₀ K := rfl

omit [CompleteSpace E] in
private theorem diffRHSAggregate_succ
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) (m K : ℕ)
    (l : Fin (m + 1) → Fin (Module.finrank ℝ E)) :
    diffRHSAggregate (I := I) (M := M) g r s i α P₀ (m + 1) K l =
      diffRHSHead (I := I) (M := M) g r s i α P₀ m K l +
        diffRHSAggregate (I := I) (M := M) g r s i α P₀ m (K + 1)
          (Fin.init l) := rfl

omit [CompleteSpace E] in
lemma rhsDiff_ae_zero_off_chartPouKernel
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s)
    (m : ℕ) (l : Fin m → Fin (Module.finrank ℝ E)) :
    eigenvectorChartRHSDiff (I := I) (M := M) g r s i α P₀ m l
      =ᵐ[(volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α \
          chartPouKernel (I := I) (M := M) α)] (fun _ : EuclN => (0 : ℝ)) := by
  cases m with
  | zero =>
      rw [eigenvectorChartRHSDiff_zero]
      exact eigenvectorChartRHS_ae_zero_off_chartPouKernel
        (I := I) (M := M) g r s i α P₀
  | succ m =>
      have hV_meas : MeasurableSet (chartTargetEuclid (I := I) (M := M) α \
          chartPouKernel (I := I) (M := M) α) :=
        (chartTargetEuclid_isOpen (I := I) (M := M) α).measurableSet.diff
          (chartPouKernel_measurableSet (I := I) (M := M) α)
      rw [Filter.EventuallyEq, ae_restrict_iff' hV_meas]
      refine Filter.Eventually.of_forall (fun y hy => ?_)
      exact eigenvectorChartRHSDiff_succ_eq_zero_off_chartPouKernel
        (I := I) (M := M) g r s i α P₀ m l hy.2

omit [CompleteSpace E] in
private lemma iteratedPartial_memWkp_two_add
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) (K : ℕ) :
    ∀ (j : ℕ) (idx : Fin j → Fin (Module.finrank ℝ E)),
      MemWkp (d := Module.finrank ℝ E) (2 + K) 2
        (eigenvectorChartIteratedPartial (I := I) (M := M)
          g r s i α P₀ j idx)
        (chartTargetEuclid (I := I) (M := M) α) := by
  intro j idx
  have h_comp : MemWkp (d := Module.finrank ℝ E) ((2 + K) + j) 2
      (eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀)
      (chartTargetEuclid (I := I) (M := M) α) :=
    eigenvector_chartComponent_memWkp_arbitrary (I := I) (M := M)
      g r s i ((2 + K) + j) α P₀
  exact eigenvectorChartIteratedPartial_memWkp_of_memWkp (I := I)
    (M := M) g r s i α P₀ j (2 + K) h_comp idx

omit [CompleteSpace E] in
theorem eigenvectorChartRHSDiff_wkpNorm_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) (m K : ℕ)
    (l : Fin m → Fin (Module.finrank ℝ E))
    (h_pou : ∀ (β : M) (Q : TensorCompIdx (E := E) r s),
      MemWkp (d := Module.finrank ℝ E) (m + 1 + K) 2
        (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
            (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
              (eigenvectorResolvent (I := I) (M := M) g r s i))
            β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y)
        (chartTargetEuclid (I := I) (M := M) β)) :
    ∃ C : ℝ, 0 ≤ C ∧
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (eigenvectorChartRHSDiff (I := I) (M := M)
            g r s i α P₀ m l)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal ((i.fst.val)⁻¹ * C) *
          diffRHSAggregate (I := I) (M := M)
            g r s i α P₀ m K l := by
  classical
  have hμ_pos : 0 < i.fst.val := eigenIdx_val_pos (I := I) (M := M) g r s i
  have hμ_le_one : i.fst.val ≤ 1 := eigenIdx_val_le_one (I := I) (M := M) g r s i
  have hμ_inv_nn : 0 ≤ (i.fst.val)⁻¹ := le_of_lt (inv_pos.mpr hμ_pos)
  have hμ_inv_ge_one : (1 : ℝ) ≤ (i.fst.val)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hμ_pos]; simpa using hμ_le_one
  induction m generalizing K with
  | zero =>
      rw [eigenvectorChartRHSDiff_zero]
      have h_pou' : ∀ (β : M) (Q : TensorCompIdx (E := E) r s),
          MemWkp (d := Module.finrank ℝ E) (K + 1) 2
            (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
                (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                  (eigenvectorResolvent (I := I) (M := M) g r s i))
                β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
              EuclN → ℝ) y)
            (chartTargetEuclid (I := I) (M := M) β) := by
        intro β Q
        have h_idx : (0 : ℕ) + 1 + K = K + 1 := by omega
        rw [← h_idx]
        exact h_pou β Q
      obtain ⟨C, hC_nn, hC_bd⟩ := eigenvectorChartRHS_wkpNorm_le
        (I := I) (M := M) g r s i α P₀ K h_pou'
      refine ⟨C, hC_nn, ?_⟩
      rw [diffRHSAggregate_zero]
      show iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (eigenvectorChartRHS (I := I) (M := M) g r s i α P₀)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal ((i.fst.val)⁻¹ * C) *
          rhsZeroAggregate (I := I) (M := M) g r s i α P₀ K
      exact hC_bd
  | succ m ih =>
      have h_snoc :
          eigenvectorChartRHSDiff (I := I) (M := M)
              g r s i α P₀ (m + 1) l =
            eigenvectorChartRHSDiff (I := I) (M := M)
              g r s i α P₀ (m + 1)
              (Fin.snoc (Fin.init l) (l (Fin.last m))) := by
        rw [Fin.snoc_init_self]
      rw [h_snoc]
      rw [← eigenvectorChartIteratedStep_eq_rhsDiff_succ (I := I)
        (M := M) g r s i α P₀ m (Fin.init l) (l (Fin.last m))]
      have h_iter : ∀ (j : ℕ) (idx : Fin j → Fin (Module.finrank ℝ E)),
          MemWkp (d := Module.finrank ℝ E) (2 + K) 2
            (eigenvectorChartIteratedPartial (I := I) (M := M)
              g r s i α P₀ j idx)
            (chartTargetEuclid (I := I) (M := M) α) :=
        iteratedPartial_memWkp_two_add (I := I) (M := M)
          g r s i α P₀ K
      have h_pou_prev : ∀ (β : M) (Q : TensorCompIdx (E := E) r s),
          MemWkp (d := Module.finrank ℝ E) (m + 1 + (K + 1)) 2
            (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
                (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                  (eigenvectorResolvent (I := I) (M := M) g r s i))
                β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
              EuclN → ℝ) y)
            (chartTargetEuclid (I := I) (M := M) β) := by
        intro β Q
        have h_idx : m + 1 + (K + 1) = m + 1 + 1 + K := by omega
        rw [h_idx]
        exact h_pou β Q
      have h_prev : MemWkp (d := Module.finrank ℝ E) (K + 1) 2
          (eigenvectorChartRHSDiff (I := I) (M := M)
            g r s i α P₀ m (Fin.init l))
          (chartTargetEuclid (I := I) (M := M) α) :=
        eigenvectorChartRHSDiff_memWkp (I := I) (M := M)
          g r s i α P₀ m (K + 1) (Fin.init l) h_pou_prev
      have h_prev_zero :
          eigenvectorChartRHSDiff (I := I) (M := M)
              g r s i α P₀ m (Fin.init l)
            =ᵐ[(volume : Measure EuclN).restrict
              (chartTargetEuclid (I := I) (M := M) α \
                chartPouKernel (I := I) (M := M) α)]
            (fun _ : EuclN => (0 : ℝ)) :=
        rhsDiff_ae_zero_off_chartPouKernel (I := I) (M := M)
          g r s i α P₀ m (Fin.init l)
      obtain ⟨Cstep, hCstep_nn, hCstep_bd⟩ :=
        eigenvectorChartIteratedStep_wkpNorm_le (I := I) (M := M)
          g r s i α P₀ m K (Fin.init l)
          (fChartEffectivePrev := eigenvectorChartRHSDiff (I := I) (M := M)
            g r s i α P₀ m (Fin.init l))
          (l (Fin.last m)) h_iter h_prev h_prev_zero
      obtain ⟨Cih, hCih_nn, hCih_bd⟩ := ih (K + 1) (Fin.init l) h_pou_prev
      refine ⟨max Cstep (2 * Cstep * Cih), le_max_of_le_left hCstep_nn, ?_⟩
      set H := diffRHSHead (I := I) (M := M) g r s i α P₀ m K
        (Fin.snoc (Fin.init l) (l (Fin.last m))) with hH_def
      set D := diffRHSAggregate (I := I) (M := M)
        g r s i α P₀ m (K + 1) (Fin.init l) with hD_def
      set Pprev := eigenvectorChartRHSDiff (I := I) (M := M)
        g r s i α P₀ m (Fin.init l) with hPprev_def
      have h_num_split :
          diffNumeratorAggregateK (I := I) (M := M)
              g r s i α P₀ m K
              (Fin.snoc (Fin.init l) (l (Fin.last m))) Pprev =
            H
              + iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (K + 1) 2 Pprev
                  (chartTargetEuclid (I := I) (M := M) α)
              + iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 Pprev
                  (chartTargetEuclid (I := I) (M := M) α) := by
        rw [hH_def]; rfl
      rw [h_num_split] at hCstep_bd
      have h_prev_mono :
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 Pprev
              (chartTargetEuclid (I := I) (M := M) α)
            ≤ iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (K + 1) 2 Pprev
                (chartTargetEuclid (I := I) (M := M) α) :=
        wkpNorm_mono_order (d := Module.finrank ℝ E) (Nat.le_succ K) _ _
      have h_ih_bd :
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (K + 1) 2 Pprev
              (chartTargetEuclid (I := I) (M := M) α)
            ≤ ENNReal.ofReal ((i.fst.val)⁻¹ * Cih) * D := hCih_bd
      have h_prev_succ_le :
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (K + 1) 2 Pprev
              (chartTargetEuclid (I := I) (M := M) α)
            ≤ ENNReal.ofReal ((i.fst.val)⁻¹ * Cih) * D := h_ih_bd
      have h_prev_K_le :
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 Pprev
              (chartTargetEuclid (I := I) (M := M) α)
            ≤ ENNReal.ofReal ((i.fst.val)⁻¹ * Cih) * D :=
        le_trans h_prev_mono h_ih_bd
      have h_aggr_le :
          H
              + iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (K + 1) 2 Pprev
                  (chartTargetEuclid (I := I) (M := M) α)
              + iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 Pprev
                  (chartTargetEuclid (I := I) (M := M) α)
            ≤ H + ENNReal.ofReal ((i.fst.val)⁻¹ * Cih) * D
                + ENNReal.ofReal ((i.fst.val)⁻¹ * Cih) * D :=
        add_le_add (add_le_add (le_refl H) h_prev_succ_le) h_prev_K_le
      have h_step_chained :
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
              (eigenvectorChartIteratedStep (I := I) (M := M)
                g r s i α P₀ m (Fin.init l) Pprev (l (Fin.last m)))
              (chartTargetEuclid (I := I) (M := M) α)
            ≤ ENNReal.ofReal Cstep *
              (H + ENNReal.ofReal ((i.fst.val)⁻¹ * Cih) * D
                + ENNReal.ofReal ((i.fst.val)⁻¹ * Cih) * D) :=
        le_trans hCstep_bd (mul_le_mul' (le_refl _) h_aggr_le)
      refine le_trans h_step_chained ?_
      have h_target_aggr :
          diffRHSAggregate (I := I) (M := M)
              g r s i α P₀ (m + 1) K l
            = H + D := by
        rw [diffRHSAggregate_succ, hH_def, hD_def, Fin.snoc_init_self]
      rw [h_target_aggr]
      set C' : ℝ := max Cstep (2 * Cstep * Cih) with hC'_def
      have hCih_nn' : 0 ≤ Cih := hCih_nn
      have hC'_nn : 0 ≤ C' := le_max_of_le_left hCstep_nn
      rw [mul_add, mul_add, mul_add, add_assoc]
      have h_head_le :
          ENNReal.ofReal Cstep * H
            ≤ ENNReal.ofReal ((i.fst.val)⁻¹ * C') * H := by
        gcongr
        have h1 : Cstep ≤ C' := le_max_left _ _
        nlinarith [h1, hμ_inv_ge_one, hC'_nn, hCstep_nn]
      have h_tail_one :
          ENNReal.ofReal Cstep * (ENNReal.ofReal ((i.fst.val)⁻¹ * Cih) * D)
            ≤ ENNReal.ofReal ((i.fst.val)⁻¹ * C' / 2) * D := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hCstep_nn]
        gcongr
        have h2C : 2 * Cstep * Cih ≤ C' := le_max_right _ _
        have h_cs_ci_nn : 0 ≤ Cstep * Cih := mul_nonneg hCstep_nn hCih_nn'
        nlinarith [h2C, hμ_inv_ge_one, hμ_inv_nn, h_cs_ci_nn]
      have h_tail_combine :
          ENNReal.ofReal ((i.fst.val)⁻¹ * C' / 2) * D
              + ENNReal.ofReal ((i.fst.val)⁻¹ * C' / 2) * D
            = ENNReal.ofReal ((i.fst.val)⁻¹ * C') * D := by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2
        ring
      have h_tail_le :
          ENNReal.ofReal Cstep * (ENNReal.ofReal ((i.fst.val)⁻¹ * Cih) * D)
              + ENNReal.ofReal Cstep *
                  (ENNReal.ofReal ((i.fst.val)⁻¹ * Cih) * D)
            ≤ ENNReal.ofReal ((i.fst.val)⁻¹ * C') * D := by
        rw [← h_tail_combine]
        exact add_le_add h_tail_one h_tail_one
      exact add_le_add h_head_le h_tail_le


omit [CompleteSpace E] in
theorem eigenvectorChartRHSDiff_wkpNorm_le_uniform
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) (m K : ℕ)
    (l : Fin m → Fin (Module.finrank ℝ E))
    (h_pou : ∀ (i : TensorEigenIdx (I := I) (M := M) g r s)
      (β : M) (Q : TensorCompIdx (E := E) r s),
      MemWkp (d := Module.finrank ℝ E) (m + 1 + K) 2
        (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
            (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
              (eigenvectorResolvent (I := I) (M := M) g r s i))
            β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y)
        (chartTargetEuclid (I := I) (M := M) β)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ i : TensorEigenIdx (I := I) (M := M) g r s,
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (eigenvectorChartRHSDiff (I := I) (M := M)
              g r s i α P₀ m l)
            (chartTargetEuclid (I := I) (M := M) α)
          ≤ ENNReal.ofReal ((i.fst.val)⁻¹ * C) *
            diffRHSAggregate (I := I) (M := M)
              g r s i α P₀ m K l := by
  classical
  induction m generalizing K with
  | zero =>
      have h_pou' : ∀ (i : TensorEigenIdx (I := I) (M := M) g r s)
          (β : M) (Q : TensorCompIdx (E := E) r s),
          MemWkp (d := Module.finrank ℝ E) (K + 1) 2
            (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
                (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                  (eigenvectorResolvent (I := I) (M := M) g r s i))
                β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
              EuclN → ℝ) y)
            (chartTargetEuclid (I := I) (M := M) β) := by
        intro i β Q
        have h_idx : (0 : ℕ) + 1 + K = K + 1 := by omega
        rw [← h_idx]
        exact h_pou i β Q
      obtain ⟨C, hC_nn, hC_bd⟩ := eigenvectorChartRHS_wkpNorm_le_uniform
        (I := I) (M := M) g r s α P₀ K h_pou'
      refine ⟨C, hC_nn, fun i => ?_⟩
      rw [eigenvectorChartRHSDiff_zero,
        diffRHSAggregate_zero]
      show iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (eigenvectorChartRHS (I := I) (M := M) g r s i α P₀)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal ((i.fst.val)⁻¹ * C) *
          rhsZeroAggregate (I := I) (M := M) g r s i α P₀ K
      exact hC_bd i
  | succ m ih =>
      set fPrev : TensorEigenIdx (I := I) (M := M) g r s → EuclN → ℝ :=
        fun i => eigenvectorChartRHSDiff (I := I) (M := M)
          g r s i α P₀ m (Fin.init l) with hfPrev_def
      have h_pou_prev : ∀ (i : TensorEigenIdx (I := I) (M := M) g r s)
          (β : M) (Q : TensorCompIdx (E := E) r s),
          MemWkp (d := Module.finrank ℝ E) (m + 1 + (K + 1)) 2
            (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
                (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                  (eigenvectorResolvent (I := I) (M := M) g r s i))
                β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
              EuclN → ℝ) y)
            (chartTargetEuclid (I := I) (M := M) β) := by
        intro i β Q
        have h_idx : m + 1 + (K + 1) = m + 1 + 1 + K := by omega
        rw [h_idx]
        exact h_pou i β Q
      have h_iter : ∀ (i : TensorEigenIdx (I := I) (M := M) g r s)
          (j : ℕ) (idx : Fin j → Fin (Module.finrank ℝ E)),
          MemWkp (d := Module.finrank ℝ E) (2 + K) 2
            (eigenvectorChartIteratedPartial (I := I) (M := M)
              g r s i α P₀ j idx)
            (chartTargetEuclid (I := I) (M := M) α) :=
        fun i => iteratedPartial_memWkp_two_add (I := I) (M := M)
          g r s i α P₀ K
      have h_prev : ∀ i : TensorEigenIdx (I := I) (M := M) g r s,
          MemWkp (d := Module.finrank ℝ E) (K + 1) 2 (fPrev i)
            (chartTargetEuclid (I := I) (M := M) α) := by
        intro i
        rw [hfPrev_def]
        exact eigenvectorChartRHSDiff_memWkp (I := I) (M := M)
          g r s i α P₀ m (K + 1) (Fin.init l) (h_pou_prev i)
      have h_prev_zero : ∀ i : TensorEigenIdx (I := I) (M := M) g r s,
          (fPrev i) =ᵐ[(volume : Measure EuclN).restrict
              (chartTargetEuclid (I := I) (M := M) α \
                chartPouKernel (I := I) (M := M) α)]
            (fun _ : EuclN => (0 : ℝ)) := by
        intro i
        rw [hfPrev_def]
        exact rhsDiff_ae_zero_off_chartPouKernel (I := I) (M := M)
          g r s i α P₀ m (Fin.init l)
      obtain ⟨Cstep, hCstep_nn, hCstep_bd⟩ :=
        eigenvectorChartIteratedStep_wkpNorm_le_uniform (I := I)
          (M := M) g r s α P₀ m K (Fin.init l) (l (Fin.last m))
          (fChartEffectivePrev := fPrev) h_iter h_prev h_prev_zero
      obtain ⟨Cih, hCih_nn, hCih_bd⟩ := ih (K + 1) (Fin.init l) h_pou_prev
      refine ⟨max Cstep (2 * Cstep * Cih), le_max_of_le_left hCstep_nn,
        fun i => ?_⟩
      have hμ_pos : 0 < i.fst.val := eigenIdx_val_pos (I := I) (M := M) g r s i
      have hμ_le_one : i.fst.val ≤ 1 :=
        eigenIdx_val_le_one (I := I) (M := M) g r s i
      have hμ_inv_nn : 0 ≤ (i.fst.val)⁻¹ := le_of_lt (inv_pos.mpr hμ_pos)
      have hμ_inv_ge_one : (1 : ℝ) ≤ (i.fst.val)⁻¹ := by
        rw [le_inv_comm₀ (by norm_num) hμ_pos]; simpa using hμ_le_one
      have h_snoc :
          eigenvectorChartRHSDiff (I := I) (M := M)
              g r s i α P₀ (m + 1) l =
            eigenvectorChartRHSDiff (I := I) (M := M)
              g r s i α P₀ (m + 1)
              (Fin.snoc (Fin.init l) (l (Fin.last m))) := by
        rw [Fin.snoc_init_self]
      rw [h_snoc]
      rw [← eigenvectorChartIteratedStep_eq_rhsDiff_succ (I := I)
        (M := M) g r s i α P₀ m (Fin.init l) (l (Fin.last m))]
      set H := diffRHSHead (I := I) (M := M) g r s i α P₀ m K
        (Fin.snoc (Fin.init l) (l (Fin.last m))) with hH_def
      set D := diffRHSAggregate (I := I) (M := M)
        g r s i α P₀ m (K + 1) (Fin.init l) with hD_def
      set Pprev := eigenvectorChartRHSDiff (I := I) (M := M)
        g r s i α P₀ m (Fin.init l) with hPprev_def
      have hCstep_bd_i := hCstep_bd i
      have hfPrev_i : fPrev i = Pprev := by rw [hfPrev_def, hPprev_def]
      rw [hfPrev_i] at hCstep_bd_i
      have h_num_split :
          diffNumeratorAggregateK (I := I) (M := M)
              g r s i α P₀ m K
              (Fin.snoc (Fin.init l) (l (Fin.last m))) Pprev =
            H
              + iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (K + 1) 2 Pprev
                  (chartTargetEuclid (I := I) (M := M) α)
              + iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 Pprev
                  (chartTargetEuclid (I := I) (M := M) α) := by
        rw [hH_def]; rfl
      rw [h_num_split] at hCstep_bd_i
      have h_prev_mono :
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 Pprev
              (chartTargetEuclid (I := I) (M := M) α)
            ≤ iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (K + 1) 2 Pprev
                (chartTargetEuclid (I := I) (M := M) α) :=
        wkpNorm_mono_order (d := Module.finrank ℝ E) (Nat.le_succ K) _ _
      have h_ih_bd :
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (K + 1) 2 Pprev
              (chartTargetEuclid (I := I) (M := M) α)
            ≤ ENNReal.ofReal ((i.fst.val)⁻¹ * Cih) * D := hCih_bd i
      have h_prev_K_le :
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 Pprev
              (chartTargetEuclid (I := I) (M := M) α)
            ≤ ENNReal.ofReal ((i.fst.val)⁻¹ * Cih) * D :=
        le_trans h_prev_mono h_ih_bd
      have h_aggr_le :
          H
              + iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (K + 1) 2 Pprev
                  (chartTargetEuclid (I := I) (M := M) α)
              + iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 Pprev
                  (chartTargetEuclid (I := I) (M := M) α)
            ≤ H + ENNReal.ofReal ((i.fst.val)⁻¹ * Cih) * D
                + ENNReal.ofReal ((i.fst.val)⁻¹ * Cih) * D :=
        add_le_add (add_le_add (le_refl H) h_ih_bd) h_prev_K_le
      have h_step_chained :
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
              (eigenvectorChartIteratedStep (I := I) (M := M)
                g r s i α P₀ m (Fin.init l) Pprev (l (Fin.last m)))
              (chartTargetEuclid (I := I) (M := M) α)
            ≤ ENNReal.ofReal Cstep *
              (H + ENNReal.ofReal ((i.fst.val)⁻¹ * Cih) * D
                + ENNReal.ofReal ((i.fst.val)⁻¹ * Cih) * D) :=
        le_trans hCstep_bd_i (mul_le_mul' (le_refl _) h_aggr_le)
      refine le_trans h_step_chained ?_
      have h_target_aggr :
          diffRHSAggregate (I := I) (M := M)
              g r s i α P₀ (m + 1) K l
            = H + D := by
        rw [diffRHSAggregate_succ, hH_def, hD_def, Fin.snoc_init_self]
      rw [h_target_aggr]
      set C' : ℝ := max Cstep (2 * Cstep * Cih) with hC'_def
      have hCih_nn' : 0 ≤ Cih := hCih_nn
      have hC'_nn : 0 ≤ C' := le_max_of_le_left hCstep_nn
      rw [mul_add, mul_add, mul_add, add_assoc]
      have h_head_le :
          ENNReal.ofReal Cstep * H
            ≤ ENNReal.ofReal ((i.fst.val)⁻¹ * C') * H := by
        gcongr
        have h1 : Cstep ≤ C' := le_max_left _ _
        nlinarith [h1, hμ_inv_ge_one, hC'_nn, hCstep_nn]
      have h_tail_one :
          ENNReal.ofReal Cstep * (ENNReal.ofReal ((i.fst.val)⁻¹ * Cih) * D)
            ≤ ENNReal.ofReal ((i.fst.val)⁻¹ * C' / 2) * D := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hCstep_nn]
        gcongr
        have h2C : 2 * Cstep * Cih ≤ C' := le_max_right _ _
        have h_cs_ci_nn : 0 ≤ Cstep * Cih := mul_nonneg hCstep_nn hCih_nn'
        nlinarith [h2C, hμ_inv_ge_one, hμ_inv_nn, h_cs_ci_nn]
      have h_tail_combine :
          ENNReal.ofReal ((i.fst.val)⁻¹ * C' / 2) * D
              + ENNReal.ofReal ((i.fst.val)⁻¹ * C' / 2) * D
            = ENNReal.ofReal ((i.fst.val)⁻¹ * C') * D := by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2
        ring
      have h_tail_le :
          ENNReal.ofReal Cstep * (ENNReal.ofReal ((i.fst.val)⁻¹ * Cih) * D)
              + ENNReal.ofReal Cstep *
                  (ENNReal.ofReal ((i.fst.val)⁻¹ * Cih) * D)
            ≤ ENNReal.ofReal ((i.fst.val)⁻¹ * C') * D := by
        rw [← h_tail_combine]
        exact add_le_add h_tail_one h_tail_one
      exact add_le_add h_head_le h_tail_le

omit [CompleteSpace E] in
theorem eigenvectorChartRHSDiff_eLpNorm_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) (m : ℕ)
    (l : Fin m → Fin (Module.finrank ℝ E))
    (h_pou : ∀ (β : M) (Q : TensorCompIdx (E := E) r s),
      MemWkp (d := Module.finrank ℝ E) (m + 1 + 0) 2
        (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
            (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
              (eigenvectorResolvent (I := I) (M := M) g r s i))
            β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y)
        (chartTargetEuclid (I := I) (M := M) β)) :
    ∃ C : ℝ, 0 ≤ C ∧
      eLpNorm (eigenvectorChartRHSDiff (I := I) (M := M)
          g r s i α P₀ m l)
          2 ((volume : Measure EuclN).restrict
            (chartTargetEuclid (I := I) (M := M) α))
        ≤ ENNReal.ofReal ((i.fst.val)⁻¹ * C) *
          diffRHSAggregate (I := I) (M := M) g r s i α P₀ m 0 l := by
  obtain ⟨C, hC_nn, hC_bd⟩ := eigenvectorChartRHSDiff_wkpNorm_le
    (I := I) (M := M) g r s i α P₀ m 0 l h_pou
  refine ⟨C, hC_nn, ?_⟩
  rwa [wkpNorm_zero (d := Module.finrank ℝ E)] at hC_bd

omit [CompleteSpace E] in
theorem eigenvectorChartRHSDiff_eLpNorm_le_uniform
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) (m : ℕ)
    (l : Fin m → Fin (Module.finrank ℝ E))
    (h_pou : ∀ (i : TensorEigenIdx (I := I) (M := M) g r s)
      (β : M) (Q : TensorCompIdx (E := E) r s),
      MemWkp (d := Module.finrank ℝ E) (m + 1 + 0) 2
        (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
            (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
              (eigenvectorResolvent (I := I) (M := M) g r s i))
            β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y)
        (chartTargetEuclid (I := I) (M := M) β)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ i : TensorEigenIdx (I := I) (M := M) g r s,
        eLpNorm (eigenvectorChartRHSDiff (I := I) (M := M)
            g r s i α P₀ m l)
            2 ((volume : Measure EuclN).restrict
              (chartTargetEuclid (I := I) (M := M) α))
          ≤ ENNReal.ofReal ((i.fst.val)⁻¹ * C) *
            diffRHSAggregate (I := I) (M := M)
              g r s i α P₀ m 0 l := by
  obtain ⟨C, hC_nn, hC_bd⟩ := eigenvectorChartRHSDiff_wkpNorm_le_uniform
    (I := I) (M := M) g r s α P₀ m 0 l h_pou
  refine ⟨C, hC_nn, fun i => ?_⟩
  have hC_bd_i := hC_bd i
  rwa [wkpNorm_zero (d := Module.finrank ℝ E)] at hC_bd_i

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/RightHandSide/Differentiated/Sobolev/Bounds.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/RightHandSide/Differentiated/Energy/OrderDependentBound.lean ======
section

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Estimates (sum_le_of_le_ofReal_mul)
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
  hiding chartTargetEuclid chartTargetEuclid_isOpen
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))


omit [CompleteSpace E] in
private lemma vec_norm_eq_one
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    ‖tensorResolventEigenbasisVec (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M)
          g r s) i‖ = 1 :=
  (tensorResolventEigenbasisVec_orthonormal (I := I) (M := M)
    (g := g) (r := r) (s := s)
    (tensorResolventL2_isCompactOperator (I := I) (M := M)
      g r s)).norm_eq_one i

omit [CompleteSpace E] in
private lemma eigenvalue_pos
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    0 < i.fst.val :=
  (tensorResolvent_eigenvalue_mem_unit_interval (I := I) (M := M) g r s
    (tensorResolventEigenbasisVec_mem (I := I) (M := M)
      (tensorResolventL2_isCompactOperator (I := I) (M := M)
        g r s) i)
    (by
      intro h_zero
      have h_norm := vec_norm_eq_one (I := I) (M := M) g r s i
      rw [h_zero, norm_zero] at h_norm
      exact one_ne_zero h_norm.symm)).1

omit [CompleteSpace E] in
private lemma eigenvalue_le_one
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    i.fst.val ≤ 1 :=
  (tensorResolvent_eigenvalue_mem_unit_interval (I := I) (M := M) g r s
    (tensorResolventEigenbasisVec_mem (I := I) (M := M)
      (tensorResolventL2_isCompactOperator (I := I) (M := M)
        g r s) i)
    (by
      intro h_zero
      have h_norm := vec_norm_eq_one (I := I) (M := M) g r s i
      rw [h_zero, norm_zero] at h_norm
      exact one_ne_zero h_norm.symm)).2

omit [CompleteSpace E] in
lemma rhsZeroAggregate_le_energy_perK
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) (K : ℕ)
    (eigenvectorConstant : ℕ → ℝ) (eigenvectorExponent : ℕ → ℕ) (eigenvectorConstant_nonneg : ∀ K', 0 ≤ eigenvectorConstant K')
    (eigenvector_bound : ∀ (i : TensorEigenIdx (I := I) (M := M) g r s) (K' : ℕ),
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K' 2
          (eigenvectorChartComponentFun (I := I) (M := M)
            g r s i α P₀)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal (eigenvectorConstant K' * (i.fst.val)⁻¹ ^ (eigenvectorExponent K')) *
          ENNReal.ofReal
            ‖tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖)
    (highResolventConstant : ℕ → ℝ) (highResolventExponent : ℕ → ℕ) (highResolventConstant_nonneg : ∀ K', 0 ≤ highResolventConstant K')
    (highResolvent_bound : ∀ (i : TensorEigenIdx (I := I) (M := M) g r s)
      (β : M) (Q : TensorCompIdx (E := E) r s) (K' : ℕ),
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (K' + 1) 2
          (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
              (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                (eigenvectorResolvent (I := I) (M := M) g r s i))
              β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
              EuclN → ℝ) y)
          (chartTargetEuclid (I := I) (M := M) β)
        ≤ ENNReal.ofReal (highResolventConstant K' * (i.fst.val)⁻¹ ^ (highResolventExponent K')) *
          ENNReal.ofReal
            ‖tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖)
    (lowResolventConstant : ℕ → ℝ) (lowResolventExponent : ℕ → ℕ) (lowResolventConstant_nonneg : ∀ K', 0 ≤ lowResolventConstant K')
    (lowResolvent_bound : ∀ (i : TensorEigenIdx (I := I) (M := M) g r s)
      (β : M) (Q : TensorCompIdx (E := E) r s) (K' : ℕ),
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K' 2
          (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
              (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                (eigenvectorResolvent (I := I) (M := M) g r s i))
              β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
              EuclN → ℝ) y)
          (chartTargetEuclid (I := I) (M := M) β)
        ≤ ENNReal.ofReal (lowResolventConstant K' * (i.fst.val)⁻¹ ^ (lowResolventExponent K')) *
          ENNReal.ofReal
            ‖tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖)
    (partialConstant : ℕ → ℝ) (partialExponent : ℕ → ℕ) (partialConstant_nonneg : ∀ K', 0 ≤ partialConstant K')
    (partial_bound : ∀ (i : TensorEigenIdx (I := I) (M := M) g r s)
      (P : TensorCompIdx (E := E) r s) (k : Fin (Module.finrank ℝ E)) (K' : ℕ),
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K' 2
          (fun y => ((partialLpLimit (I := I) (M := M)
              g r s i α P k :
              Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
              EuclN → ℝ) y)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal (partialConstant K' * (i.fst.val)⁻¹ ^ (partialExponent K')) *
          ENNReal.ofReal
            ‖tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖)
    (componentConstant : ℕ → ℝ) (componentExponent : ℕ → ℕ) (componentConstant_nonneg : ∀ K', 0 ≤ componentConstant K')
    (component_bound : ∀ (i : TensorEigenIdx (I := I) (M := M) g r s)
      (p : TensorCompIdx (E := E) r s) (K' : ℕ),
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K' 2
          (fun y => ((componentLpLimit (I := I) (M := M)
              g r s i α p :
              Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
              EuclN → ℝ) y)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal (componentConstant K' * (i.fst.val)⁻¹ ^ (componentExponent K')) *
          ENNReal.ofReal
            ‖tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖)
    (crossRightConstant : ℕ → ℝ) (crossRightExponent : ℕ → ℕ) (crossRightConstant_nonneg : ∀ K', 0 ≤ crossRightConstant K')
    (crossRight_bound : ∀ (i : TensorEigenIdx (I := I) (M := M) g r s)
      (P : TensorCompIdx (E := E) r s) (K' : ℕ),
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K' 2
          (fun y => ((crossRightLimitComponent (I := I) (M := M)
              g r s i α P :
              Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
              EuclN → ℝ) y)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal (crossRightConstant K' * (i.fst.val)⁻¹ ^ (crossRightExponent K')) *
          ENNReal.ofReal
            ‖tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖)
    (cutoffConstant : ℕ → ℝ) (cutoffExponent : ℕ → ℕ) (cutoffConstant_nonneg : ∀ K', 0 ≤ cutoffConstant K')
    (cutoff_bound : ∀ (i : TensorEigenIdx (I := I) (M := M) g r s)
      (P : TensorCompIdx (E := E) r s) (l : Fin (Module.finrank ℝ E)) (K' : ℕ),
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K' 2
          (fun y => ((cutoffPartialLpLimit (I := I) (M := M)
              g r s i α P l :
              Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
              EuclN → ℝ) y)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal (cutoffConstant K' * (i.fst.val)⁻¹ ^ (cutoffExponent K')) *
          ENNReal.ofReal
            ‖tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖) :
    ∃ (C : ℝ) (e : ℕ), 0 ≤ C ∧
      ∀ i : TensorEigenIdx (I := I) (M := M) g r s,
        rhsZeroAggregate (I := I) (M := M) g r s i α P₀ K
          ≤ ENNReal.ofReal (C * (i.fst.val)⁻¹ ^ e) *
            ENNReal.ofReal
              ‖tensorResolventEigenbasisVec (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i‖ := by
  classical
  set e_max : ℕ :=
    max (max (max (max (max (max (max
      (eigenvectorExponent K) (highResolventExponent K)) (highResolventExponent (K + 1))) (lowResolventExponent K)) (partialExponent K))
      (componentExponent K)) (crossRightExponent K)) (cutoffExponent K) with he_max_def
  set Cqtot : ℝ := (Fintype.card (TensorCompIdx (E := E) r s) : ℝ) * highResolventConstant K
    with hCqtot_def
  set Cmid_α : ℝ := (transportChartCenters (I := I) (M := M) α).sum fun β =>
        Cqtot + ((transportChartCenters (I := I) (M := M) β).card : ℝ) * Cqtot
    with hCmid_α_def
  set Clow_α : ℝ :=
    ((transportChartCenters (I := I) (M := M) α).card : ℝ) *
      ((Fintype.card (TensorCompIdx (E := E) r s) : ℝ) * lowResolventConstant K) with hClow_α_def
  set partialConstant' : ℝ := (Fintype.card (TensorCompIdx (E := E) r s) : ℝ) *
        ((Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) * partialConstant K) with hCpar'_def
  set componentConstant' : ℝ := (Fintype.card (TensorCompIdx (E := E) r s) : ℝ) * componentConstant K
    with hCcom'_def
  set crossRightConstant' : ℝ := (Fintype.card (TensorCompIdx (E := E) r s) : ℝ) * crossRightConstant K
    with hCcR'_def
  set cutoffConstant' : ℝ := (Fintype.card (TensorCompIdx (E := E) r s) : ℝ) *
        ((Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) * cutoffConstant K) with hCcut'_def
  set Cagg : ℝ := eigenvectorConstant K + Cmid_α + Clow_α + partialConstant' + componentConstant' + crossRightConstant' + cutoffConstant'
    with hCagg_def
  have hCqtot_nn : 0 ≤ Cqtot := by
    have : (0 : ℝ) ≤ (Fintype.card (TensorCompIdx (E := E) r s) : ℝ) := by
      exact_mod_cast Nat.zero_le _
    exact mul_nonneg this (highResolventConstant_nonneg K)
  have hCmid_α_nn : 0 ≤ Cmid_α := by
    refine Finset.sum_nonneg (fun β _ => ?_)
    have h1 : (0 : ℝ) ≤ ((transportChartCenters (I := I) (M := M) β).card : ℝ) := by
      exact_mod_cast Nat.zero_le _
    exact add_nonneg hCqtot_nn (mul_nonneg h1 hCqtot_nn)
  have hClow_α_nn : 0 ≤ Clow_α := by
    have hT : (0 : ℝ) ≤ ((transportChartCenters (I := I) (M := M) α).card : ℝ) := by
      exact_mod_cast Nat.zero_le _
    have hQ : (0 : ℝ) ≤ (Fintype.card (TensorCompIdx (E := E) r s) : ℝ) := by
      exact_mod_cast Nat.zero_le _
    exact mul_nonneg hT (mul_nonneg hQ (lowResolventConstant_nonneg K))
  have hCpar'_nn : 0 ≤ partialConstant' := by
    have hQ : (0 : ℝ) ≤ (Fintype.card (TensorCompIdx (E := E) r s) : ℝ) := by
      exact_mod_cast Nat.zero_le _
    have hk : (0 : ℝ) ≤ (Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) := by
      exact_mod_cast Nat.zero_le _
    exact mul_nonneg hQ (mul_nonneg hk (partialConstant_nonneg K))
  have hCcom'_nn : 0 ≤ componentConstant' := by
    have hQ : (0 : ℝ) ≤ (Fintype.card (TensorCompIdx (E := E) r s) : ℝ) := by
      exact_mod_cast Nat.zero_le _
    exact mul_nonneg hQ (componentConstant_nonneg K)
  have hCcR'_nn : 0 ≤ crossRightConstant' := by
    have hQ : (0 : ℝ) ≤ (Fintype.card (TensorCompIdx (E := E) r s) : ℝ) := by
      exact_mod_cast Nat.zero_le _
    exact mul_nonneg hQ (crossRightConstant_nonneg K)
  have hCcut'_nn : 0 ≤ cutoffConstant' := by
    have hQ : (0 : ℝ) ≤ (Fintype.card (TensorCompIdx (E := E) r s) : ℝ) := by
      exact_mod_cast Nat.zero_le _
    have hk : (0 : ℝ) ≤ (Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) := by
      exact_mod_cast Nat.zero_le _
    exact mul_nonneg hQ (mul_nonneg hk (cutoffConstant_nonneg K))
  have hCagg_nn : 0 ≤ Cagg := by
    refine add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (add_nonneg ?_ hCmid_α_nn) hClow_α_nn) hCpar'_nn) hCcom'_nn) hCcR'_nn) hCcut'_nn
    exact eigenvectorConstant_nonneg K
  refine ⟨Cagg, e_max, hCagg_nn, fun i => ?_⟩
  have hμ_pos : 0 < i.fst.val :=
    eigenvalue_pos (I := I) (M := M) g r s i
  have hμ_le_one : i.fst.val ≤ 1 :=
    eigenvalue_le_one (I := I) (M := M) g r s i
  have hμ_inv_nn : 0 ≤ (i.fst.val)⁻¹ := le_of_lt (inv_pos.mpr hμ_pos)
  have hμ_inv_ge_one : (1 : ℝ) ≤ (i.fst.val)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hμ_pos]; simpa using hμ_le_one
  have hpow_e_max_pos : 0 < (i.fst.val)⁻¹ ^ e_max :=
    pow_pos (inv_pos.mpr hμ_pos) _
  have hpow_e_max_nn : 0 ≤ (i.fst.val)⁻¹ ^ e_max := hpow_e_max_pos.le
  have hEig_le : eigenvectorExponent K ≤ e_max := by
    refine le_trans ?_ (le_max_left _ _)
    refine le_trans ?_ (le_max_left _ _); refine le_trans ?_ (le_max_left _ _)
    refine le_trans ?_ (le_max_left _ _); refine le_trans ?_ (le_max_left _ _)
    refine le_trans ?_ (le_max_left _ _); exact le_max_left _ _
  have hResH_le : highResolventExponent K ≤ e_max := by
    refine le_trans ?_ (le_max_left _ _)
    refine le_trans ?_ (le_max_left _ _); refine le_trans ?_ (le_max_left _ _)
    refine le_trans ?_ (le_max_left _ _); refine le_trans ?_ (le_max_left _ _)
    refine le_trans ?_ (le_max_left _ _); exact le_max_right _ _
  have hResH1_le : highResolventExponent (K + 1) ≤ e_max := by
    refine le_trans ?_ (le_max_left _ _)
    refine le_trans ?_ (le_max_left _ _); refine le_trans ?_ (le_max_left _ _)
    refine le_trans ?_ (le_max_left _ _); refine le_trans ?_ (le_max_left _ _)
    exact le_max_right _ _
  have hResL_le : lowResolventExponent K ≤ e_max := by
    refine le_trans ?_ (le_max_left _ _)
    refine le_trans ?_ (le_max_left _ _); refine le_trans ?_ (le_max_left _ _)
    refine le_trans ?_ (le_max_left _ _); exact le_max_right _ _
  have hPar_le : partialExponent K ≤ e_max := by
    refine le_trans ?_ (le_max_left _ _)
    refine le_trans ?_ (le_max_left _ _); refine le_trans ?_ (le_max_left _ _)
    exact le_max_right _ _
  have hCom_le : componentExponent K ≤ e_max := by
    refine le_trans ?_ (le_max_left _ _)
    refine le_trans ?_ (le_max_left _ _); exact le_max_right _ _
  have hCcR_le : crossRightExponent K ≤ e_max := by
    refine le_trans ?_ (le_max_left _ _); exact le_max_right _ _
  have hCcut_le : cutoffExponent K ≤ e_max := le_max_right _ _
  have hpow_dom : ∀ a, a ≤ e_max → (i.fst.val)⁻¹ ^ a ≤ (i.fst.val)⁻¹ ^ e_max :=
    fun _a ha => pow_le_pow_right₀ hμ_inv_ge_one ha
  set Rhs : ℝ≥0∞ := ENNReal.ofReal
      ‖tensorResolventEigenbasisVec (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M)
          g r s) i‖ with hRhs_def
  set Rhs_effective : ℝ≥0∞ := ENNReal.ofReal ((i.fst.val)⁻¹ ^ e_max) * Rhs
    with hRhs_effective_def
  have h_bridge : ∀ (w : ℝ≥0∞) (Cval : ℝ) (a : ℕ),
      0 ≤ Cval → a ≤ e_max →
      w ≤ ENNReal.ofReal (Cval * (i.fst.val)⁻¹ ^ a) * Rhs →
      w ≤ ENNReal.ofReal Cval * Rhs_effective := by
    intro w Cval a hCval_nn ha hw
    have hpow_le : (i.fst.val)⁻¹ ^ a ≤ (i.fst.val)⁻¹ ^ e_max := hpow_dom a ha
    have hCmul_le : Cval * (i.fst.val)⁻¹ ^ a ≤ Cval * (i.fst.val)⁻¹ ^ e_max :=
      mul_le_mul_of_nonneg_left hpow_le hCval_nn
    have h_eNN_le : ENNReal.ofReal (Cval * (i.fst.val)⁻¹ ^ a)
          ≤ ENNReal.ofReal (Cval * (i.fst.val)⁻¹ ^ e_max) :=
      ENNReal.ofReal_le_ofReal hCmul_le
    have h_step : w ≤ ENNReal.ofReal (Cval * (i.fst.val)⁻¹ ^ e_max) * Rhs := by
      refine hw.trans ?_
      exact mul_le_mul_of_nonneg_right h_eNN_le (by exact zero_le)
    have h_rw : ENNReal.ofReal (Cval * (i.fst.val)⁻¹ ^ e_max) * Rhs
          = ENNReal.ofReal Cval * Rhs_effective := by
      rw [hRhs_effective_def, ENNReal.ofReal_mul hCval_nn, mul_assoc]
    exact h_step.trans_eq h_rw
  have hS1 :
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (eigenvectorChartComponentFun (I := I) (M := M)
            g r s i α P₀)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal (eigenvectorConstant K) * Rhs_effective :=
    h_bridge _ (eigenvectorConstant K) (eigenvectorExponent K) (eigenvectorConstant_nonneg K) hEig_le (eigenvector_bound i K)
  have hS2_inner : ∀ β ∈ transportChartCenters (I := I) (M := M) α,
      ((∑ Q : TensorCompIdx (E := E) r s,
            iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (K + 1) 2
              (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
                  (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                    (eigenvectorResolvent (I := I) (M := M) g r s i))
                  β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
                  EuclN → ℝ) y)
              (chartTargetEuclid (I := I) (M := M) β))
        + ∑ β' ∈ transportChartCenters (I := I) (M := M) β,
            ∑ Q : TensorCompIdx (E := E) r s,
              iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (K + 1) 2
                (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
                    (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                      (eigenvectorResolvent (I := I) (M := M) g r s i))
                    β' Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β')) :
                    EuclN → ℝ) y)
                (chartTargetEuclid (I := I) (M := M) β'))
        ≤ ENNReal.ofReal
            (Cqtot + ((transportChartCenters (I := I) (M := M) β).card : ℝ) *
              Cqtot) * Rhs_effective := by
    intro β _hβ
    have h_inner_β :
        (∑ Q : TensorCompIdx (E := E) r s,
            iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (K + 1) 2
              (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
                  (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                    (eigenvectorResolvent (I := I) (M := M) g r s i))
                  β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
                  EuclN → ℝ) y)
              (chartTargetEuclid (I := I) (M := M) β))
          ≤ ENNReal.ofReal Cqtot * Rhs_effective := by
      have h_each : ∀ Q ∈ (Finset.univ : Finset (TensorCompIdx (E := E) r s)),
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (K + 1) 2
              (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
                  (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                    (eigenvectorResolvent (I := I) (M := M) g r s i))
                  β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
                  EuclN → ℝ) y)
              (chartTargetEuclid (I := I) (M := M) β)
            ≤ ENNReal.ofReal (highResolventConstant K) * Rhs_effective := fun Q _hQ =>
        h_bridge _ (highResolventConstant K) (highResolventExponent K) (highResolventConstant_nonneg K) hResH_le
          (highResolvent_bound i β Q K)
      have h_sum := sum_le_of_le_ofReal_mul
        (Finset.univ : Finset (TensorCompIdx (E := E) r s))
        (fun Q => iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (K + 1) 2
            (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
                (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                  (eigenvectorResolvent (I := I) (M := M) g r s i))
                β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
                EuclN → ℝ) y)
            (chartTargetEuclid (I := I) (M := M) β))
        (fun _Q => highResolventConstant K) Rhs_effective (fun _ _ => highResolventConstant_nonneg K) h_each
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at h_sum
      exact h_sum.trans_eq (by rw [hCqtot_def])
    have h_inner_β' :
        (∑ β' ∈ transportChartCenters (I := I) (M := M) β,
          ∑ Q : TensorCompIdx (E := E) r s,
            iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (K + 1) 2
              (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
                  (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                    (eigenvectorResolvent (I := I) (M := M) g r s i))
                  β' Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β')) :
                  EuclN → ℝ) y)
              (chartTargetEuclid (I := I) (M := M) β'))
        ≤ ENNReal.ofReal
            (((transportChartCenters (I := I) (M := M) β).card : ℝ) * Cqtot) *
            Rhs_effective := by
      have h_perβ' : ∀ β' ∈ transportChartCenters (I := I) (M := M) β,
          (∑ Q : TensorCompIdx (E := E) r s,
              iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (K + 1) 2
                (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
                    (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                      (eigenvectorResolvent (I := I) (M := M) g r s i))
                    β' Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β')) :
                    EuclN → ℝ) y)
                (chartTargetEuclid (I := I) (M := M) β'))
            ≤ ENNReal.ofReal Cqtot * Rhs_effective := by
        intro β' _hβ'
        have h_each : ∀ Q ∈ (Finset.univ : Finset (TensorCompIdx (E := E) r s)),
            iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (K + 1) 2
                (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
                    (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                      (eigenvectorResolvent (I := I) (M := M) g r s i))
                    β' Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β')) :
                    EuclN → ℝ) y)
                (chartTargetEuclid (I := I) (M := M) β')
              ≤ ENNReal.ofReal (highResolventConstant K) * Rhs_effective := fun Q _hQ =>
          h_bridge _ (highResolventConstant K) (highResolventExponent K) (highResolventConstant_nonneg K) hResH_le
            (highResolvent_bound i β' Q K)
        have h_sum := sum_le_of_le_ofReal_mul
          (Finset.univ : Finset (TensorCompIdx (E := E) r s))
          (fun Q => iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (K + 1) 2
              (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
                  (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                    (eigenvectorResolvent (I := I) (M := M) g r s i))
                  β' Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β')) :
                  EuclN → ℝ) y)
              (chartTargetEuclid (I := I) (M := M) β'))
          (fun _Q => highResolventConstant K) Rhs_effective (fun _ _ => highResolventConstant_nonneg K) h_each
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at h_sum
        exact h_sum.trans_eq (by rw [hCqtot_def])
      have h_sum := sum_le_of_le_ofReal_mul
        (transportChartCenters (I := I) (M := M) β)
        (fun β' => ∑ Q : TensorCompIdx (E := E) r s,
            iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (K + 1) 2
              (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
                  (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                    (eigenvectorResolvent (I := I) (M := M) g r s i))
                  β' Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β')) :
                  EuclN → ℝ) y)
              (chartTargetEuclid (I := I) (M := M) β'))
        (fun _β' => Cqtot) Rhs_effective (fun _ _ => hCqtot_nn) h_perβ'
      rw [Finset.sum_const, nsmul_eq_mul] at h_sum
      exact h_sum
    have h_total :=
      add_le_add h_inner_β h_inner_β'
    refine h_total.trans (le_of_eq ?_)
    have hN : 0 ≤ ((transportChartCenters (I := I) (M := M) β).card : ℝ) := by
      exact_mod_cast Nat.zero_le _
    rw [ENNReal.ofReal_add hCqtot_nn (mul_nonneg hN hCqtot_nn), add_mul]
  have hS2 :
      (∑ β ∈ transportChartCenters (I := I) (M := M) α,
        ((∑ Q : TensorCompIdx (E := E) r s,
              iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (K + 1) 2
                (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
                    (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                      (eigenvectorResolvent (I := I) (M := M) g r s i))
                    β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
                    EuclN → ℝ) y)
                (chartTargetEuclid (I := I) (M := M) β))
          + ∑ β' ∈ transportChartCenters (I := I) (M := M) β,
              ∑ Q : TensorCompIdx (E := E) r s,
                iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (K + 1) 2
                  (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
                      (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                        (eigenvectorResolvent (I := I) (M := M)
                          g r s i))
                      β' Q :
                      Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β')) :
                      EuclN → ℝ) y)
                  (chartTargetEuclid (I := I) (M := M) β')))
      ≤ ENNReal.ofReal Cmid_α * Rhs_effective := by
    have h_perβ_nn :
        ∀ β ∈ transportChartCenters (I := I) (M := M) α,
          0 ≤ Cqtot +
              ((transportChartCenters (I := I) (M := M) β).card : ℝ) * Cqtot := by
      intro β _hβ
      have hN : (0 : ℝ) ≤
          ((transportChartCenters (I := I) (M := M) β).card : ℝ) := by
        exact_mod_cast Nat.zero_le _
      exact add_nonneg hCqtot_nn (mul_nonneg hN hCqtot_nn)
    have h_sum := sum_le_of_le_ofReal_mul
      (transportChartCenters (I := I) (M := M) α)
      (fun β => (∑ Q : TensorCompIdx (E := E) r s,
            iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (K + 1) 2
              (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
                  (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                    (eigenvectorResolvent (I := I) (M := M) g r s i))
                  β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
                  EuclN → ℝ) y)
              (chartTargetEuclid (I := I) (M := M) β))
        + ∑ β' ∈ transportChartCenters (I := I) (M := M) β,
            ∑ Q : TensorCompIdx (E := E) r s,
              iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (K + 1) 2
                (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
                    (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                      (eigenvectorResolvent (I := I) (M := M)
                        g r s i))
                    β' Q :
                    Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β')) :
                    EuclN → ℝ) y)
                (chartTargetEuclid (I := I) (M := M) β'))
      (fun β => Cqtot +
        ((transportChartCenters (I := I) (M := M) β).card : ℝ) * Cqtot)
      Rhs_effective h_perβ_nn hS2_inner
    exact h_sum.trans_eq (by rw [hCmid_α_def])
  have hS3 :
      (∑ β ∈ transportChartCenters (I := I) (M := M) α,
        ∑ Q : TensorCompIdx (E := E) r s,
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
                (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                  (eigenvectorResolvent (I := I) (M := M) g r s i))
                β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
                EuclN → ℝ) y)
            (chartTargetEuclid (I := I) (M := M) β))
      ≤ ENNReal.ofReal Clow_α * Rhs_effective := by
    have h_perβ : ∀ β ∈ transportChartCenters (I := I) (M := M) α,
        (∑ Q : TensorCompIdx (E := E) r s,
            iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
              (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
                  (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                    (eigenvectorResolvent (I := I) (M := M) g r s i))
                  β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
                  EuclN → ℝ) y)
              (chartTargetEuclid (I := I) (M := M) β))
          ≤ ENNReal.ofReal
              ((Fintype.card (TensorCompIdx (E := E) r s) : ℝ) * lowResolventConstant K) *
            Rhs_effective := by
      intro β _hβ
      have h_each : ∀ Q ∈ (Finset.univ : Finset (TensorCompIdx (E := E) r s)),
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
              (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
                  (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                    (eigenvectorResolvent (I := I) (M := M) g r s i))
                  β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
                  EuclN → ℝ) y)
              (chartTargetEuclid (I := I) (M := M) β)
            ≤ ENNReal.ofReal (lowResolventConstant K) * Rhs_effective := fun Q _hQ =>
        h_bridge _ (lowResolventConstant K) (lowResolventExponent K) (lowResolventConstant_nonneg K) hResL_le
          (lowResolvent_bound i β Q K)
      have h_sum := sum_le_of_le_ofReal_mul
        (Finset.univ : Finset (TensorCompIdx (E := E) r s))
        (fun Q => iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
                (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                  (eigenvectorResolvent (I := I) (M := M) g r s i))
                β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
                EuclN → ℝ) y)
            (chartTargetEuclid (I := I) (M := M) β))
        (fun _Q => lowResolventConstant K) Rhs_effective (fun _ _ => lowResolventConstant_nonneg K) h_each
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at h_sum
      exact h_sum
    have hQ_nn : (0 : ℝ) ≤
        (Fintype.card (TensorCompIdx (E := E) r s) : ℝ) * lowResolventConstant K := by
      have hQ : (0 : ℝ) ≤ (Fintype.card (TensorCompIdx (E := E) r s) : ℝ) := by
        exact_mod_cast Nat.zero_le _
      exact mul_nonneg hQ (lowResolventConstant_nonneg K)
    have h_sum := sum_le_of_le_ofReal_mul
      (transportChartCenters (I := I) (M := M) α)
      (fun β => ∑ Q : TensorCompIdx (E := E) r s,
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
                (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                  (eigenvectorResolvent (I := I) (M := M) g r s i))
                β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
                EuclN → ℝ) y)
            (chartTargetEuclid (I := I) (M := M) β))
      (fun _β => (Fintype.card (TensorCompIdx (E := E) r s) : ℝ) * lowResolventConstant K)
      Rhs_effective (fun _ _ => hQ_nn) h_perβ
    rw [Finset.sum_const, nsmul_eq_mul] at h_sum
    exact h_sum.trans_eq (by rw [hClow_α_def])
  have hS4 :
      (∑ P : TensorCompIdx (E := E) r s,
        ∑ k : Fin (Module.finrank ℝ E),
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (fun y => ((partialLpLimit (I := I) (M := M)
                g r s i α P k :
              Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
              EuclN → ℝ) y)
            (chartTargetEuclid (I := I) (M := M) α))
      ≤ ENNReal.ofReal partialConstant' * Rhs_effective := by
    have h_perP : ∀ P ∈ (Finset.univ : Finset (TensorCompIdx (E := E) r s)),
        (∑ k : Fin (Module.finrank ℝ E),
            iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
              (fun y => ((partialLpLimit (I := I) (M := M)
                  g r s i α P k :
                Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
                EuclN → ℝ) y)
              (chartTargetEuclid (I := I) (M := M) α))
          ≤ ENNReal.ofReal
              ((Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) * partialConstant K) *
            Rhs_effective := by
      intro P _hP
      have h_each : ∀ k ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ E))),
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
              (fun y => ((partialLpLimit (I := I) (M := M)
                  g r s i α P k :
                Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
                EuclN → ℝ) y)
              (chartTargetEuclid (I := I) (M := M) α)
            ≤ ENNReal.ofReal (partialConstant K) * Rhs_effective := fun k _hk =>
        h_bridge _ (partialConstant K) (partialExponent K) (partialConstant_nonneg K) hPar_le (partial_bound i P k K)
      have h_sum := sum_le_of_le_ofReal_mul
        (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
        (fun k => iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (fun y => ((partialLpLimit (I := I) (M := M)
                g r s i α P k :
              Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
              EuclN → ℝ) y)
            (chartTargetEuclid (I := I) (M := M) α))
        (fun _k => partialConstant K) Rhs_effective (fun _ _ => partialConstant_nonneg K) h_each
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at h_sum
      exact h_sum
    have hk_nn : (0 : ℝ) ≤
        (Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) * partialConstant K := by
      have hk : (0 : ℝ) ≤ (Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) := by
        exact_mod_cast Nat.zero_le _
      exact mul_nonneg hk (partialConstant_nonneg K)
    have h_sum := sum_le_of_le_ofReal_mul
      (Finset.univ : Finset (TensorCompIdx (E := E) r s))
      (fun P => ∑ k : Fin (Module.finrank ℝ E),
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (fun y => ((partialLpLimit (I := I) (M := M)
                g r s i α P k :
              Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
              EuclN → ℝ) y)
            (chartTargetEuclid (I := I) (M := M) α))
      (fun _P => (Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) * partialConstant K)
      Rhs_effective (fun _ _ => hk_nn) h_perP
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at h_sum
    exact h_sum.trans_eq (by rw [hCpar'_def])
  have hS5 :
      (∑ p : TensorCompIdx (E := E) r s,
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (fun y => ((componentLpLimit (I := I) (M := M)
              g r s i α p :
            Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
            EuclN → ℝ) y)
          (chartTargetEuclid (I := I) (M := M) α))
      ≤ ENNReal.ofReal componentConstant' * Rhs_effective := by
    have h_each : ∀ p ∈ (Finset.univ : Finset (TensorCompIdx (E := E) r s)),
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (fun y => ((componentLpLimit (I := I) (M := M)
                g r s i α p :
              Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
              EuclN → ℝ) y)
            (chartTargetEuclid (I := I) (M := M) α)
          ≤ ENNReal.ofReal (componentConstant K) * Rhs_effective := fun p _hp =>
      h_bridge _ (componentConstant K) (componentExponent K) (componentConstant_nonneg K) hCom_le (component_bound i p K)
    have h_sum := sum_le_of_le_ofReal_mul
      (Finset.univ : Finset (TensorCompIdx (E := E) r s))
      (fun p => iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (fun y => ((componentLpLimit (I := I) (M := M)
              g r s i α p :
            Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
            EuclN → ℝ) y)
          (chartTargetEuclid (I := I) (M := M) α))
      (fun _p => componentConstant K) Rhs_effective (fun _ _ => componentConstant_nonneg K) h_each
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at h_sum
    exact h_sum.trans_eq (by rw [hCcom'_def])
  have hS6 :
      (∑ P : TensorCompIdx (E := E) r s,
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (fun y => ((crossRightLimitComponent (I := I) (M := M)
              g r s i α P :
            Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
            EuclN → ℝ) y)
          (chartTargetEuclid (I := I) (M := M) α))
      ≤ ENNReal.ofReal crossRightConstant' * Rhs_effective := by
    have h_each : ∀ P ∈ (Finset.univ : Finset (TensorCompIdx (E := E) r s)),
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (fun y => ((crossRightLimitComponent (I := I) (M := M)
                g r s i α P :
              Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
              EuclN → ℝ) y)
            (chartTargetEuclid (I := I) (M := M) α)
          ≤ ENNReal.ofReal (crossRightConstant K) * Rhs_effective := fun P _hP =>
      h_bridge _ (crossRightConstant K) (crossRightExponent K) (crossRightConstant_nonneg K) hCcR_le (crossRight_bound i P K)
    have h_sum := sum_le_of_le_ofReal_mul
      (Finset.univ : Finset (TensorCompIdx (E := E) r s))
      (fun P => iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (fun y => ((crossRightLimitComponent (I := I) (M := M)
              g r s i α P :
            Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
            EuclN → ℝ) y)
          (chartTargetEuclid (I := I) (M := M) α))
      (fun _P => crossRightConstant K) Rhs_effective (fun _ _ => crossRightConstant_nonneg K) h_each
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at h_sum
    exact h_sum.trans_eq (by rw [hCcR'_def])
  have hS7 :
      (∑ P : TensorCompIdx (E := E) r s,
        ∑ l : Fin (Module.finrank ℝ E),
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (fun y => ((cutoffPartialLpLimit (I := I) (M := M)
                g r s i α P l :
              Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
              EuclN → ℝ) y)
            (chartTargetEuclid (I := I) (M := M) α))
      ≤ ENNReal.ofReal cutoffConstant' * Rhs_effective := by
    have h_perP : ∀ P ∈ (Finset.univ : Finset (TensorCompIdx (E := E) r s)),
        (∑ l : Fin (Module.finrank ℝ E),
            iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
              (fun y => ((cutoffPartialLpLimit (I := I) (M := M)
                  g r s i α P l :
                Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
                EuclN → ℝ) y)
              (chartTargetEuclid (I := I) (M := M) α))
          ≤ ENNReal.ofReal
              ((Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) * cutoffConstant K) *
            Rhs_effective := by
      intro P _hP
      have h_each : ∀ l ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ E))),
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
              (fun y => ((cutoffPartialLpLimit (I := I) (M := M)
                  g r s i α P l :
                Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
                EuclN → ℝ) y)
              (chartTargetEuclid (I := I) (M := M) α)
            ≤ ENNReal.ofReal (cutoffConstant K) * Rhs_effective := fun l _hl =>
        h_bridge _ (cutoffConstant K) (cutoffExponent K) (cutoffConstant_nonneg K) hCcut_le (cutoff_bound i P l K)
      have h_sum := sum_le_of_le_ofReal_mul
        (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
        (fun l => iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (fun y => ((cutoffPartialLpLimit (I := I) (M := M)
                g r s i α P l :
              Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
              EuclN → ℝ) y)
            (chartTargetEuclid (I := I) (M := M) α))
        (fun _l => cutoffConstant K) Rhs_effective (fun _ _ => cutoffConstant_nonneg K) h_each
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at h_sum
      exact h_sum
    have hk_nn : (0 : ℝ) ≤
        (Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) * cutoffConstant K := by
      have hk : (0 : ℝ) ≤ (Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) := by
        exact_mod_cast Nat.zero_le _
      exact mul_nonneg hk (cutoffConstant_nonneg K)
    have h_sum := sum_le_of_le_ofReal_mul
      (Finset.univ : Finset (TensorCompIdx (E := E) r s))
      (fun P => ∑ l : Fin (Module.finrank ℝ E),
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (fun y => ((cutoffPartialLpLimit (I := I) (M := M)
                g r s i α P l :
              Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
              EuclN → ℝ) y)
            (chartTargetEuclid (I := I) (M := M) α))
      (fun _P => (Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) * cutoffConstant K)
      Rhs_effective (fun _ _ => hk_nn) h_perP
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at h_sum
    exact h_sum.trans_eq (by rw [hCcut'_def])
  rw [rhsZeroAggregate]
  have hp1 : 0 ≤ eigenvectorConstant K + Cmid_α := add_nonneg (eigenvectorConstant_nonneg K) hCmid_α_nn
  have hp2 : 0 ≤ eigenvectorConstant K + Cmid_α + Clow_α := add_nonneg hp1 hClow_α_nn
  have hp3 : 0 ≤ eigenvectorConstant K + Cmid_α + Clow_α + partialConstant' := add_nonneg hp2 hCpar'_nn
  have hp4 : 0 ≤ eigenvectorConstant K + Cmid_α + Clow_α + partialConstant' + componentConstant' :=
    add_nonneg hp3 hCcom'_nn
  have hp5 : 0 ≤ eigenvectorConstant K + Cmid_α + Clow_α + partialConstant' + componentConstant' + crossRightConstant' :=
    add_nonneg hp4 hCcR'_nn
  have h_expand :
      ENNReal.ofReal Cagg
        = ENNReal.ofReal (eigenvectorConstant K) + ENNReal.ofReal Cmid_α + ENNReal.ofReal Clow_α
          + ENNReal.ofReal partialConstant' + ENNReal.ofReal componentConstant' + ENNReal.ofReal crossRightConstant'
          + ENNReal.ofReal cutoffConstant' := by
    rw [hCagg_def, ENNReal.ofReal_add hp5 hCcut'_nn,
      ENNReal.ofReal_add hp4 hCcR'_nn,
      ENNReal.ofReal_add hp3 hCcom'_nn,
      ENNReal.ofReal_add hp2 hCpar'_nn,
      ENNReal.ofReal_add hp1 hClow_α_nn,
      ENNReal.ofReal_add (eigenvectorConstant_nonneg K) hCmid_α_nn]
  have h_sum_bound :
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (eigenvectorChartComponentFun (I := I) (M := M)
            g r s i α P₀)
          (chartTargetEuclid (I := I) (M := M) α)
        + (∑ β ∈ transportChartCenters (I := I) (M := M) α,
          ((∑ Q : TensorCompIdx (E := E) r s,
                iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (K + 1) 2
                  (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
                      (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                        (eigenvectorResolvent (I := I) (M := M)
                          g r s i))
                      β Q :
                      Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
                      EuclN → ℝ) y)
                  (chartTargetEuclid (I := I) (M := M) β))
            + ∑ β' ∈ transportChartCenters (I := I) (M := M) β,
                ∑ Q : TensorCompIdx (E := E) r s,
                  iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (K + 1) 2
                    (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
                        (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                          (eigenvectorResolvent (I := I) (M := M)
                            g r s i))
                        β' Q :
                        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β')) :
                        EuclN → ℝ) y)
                    (chartTargetEuclid (I := I) (M := M) β')))
        + (∑ β ∈ transportChartCenters (I := I) (M := M) α,
          ∑ Q : TensorCompIdx (E := E) r s,
            iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
              (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
                  (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                    (eigenvectorResolvent (I := I) (M := M) g r s i))
                  β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
                  EuclN → ℝ) y)
              (chartTargetEuclid (I := I) (M := M) β))
        + (∑ P : TensorCompIdx (E := E) r s,
          ∑ k : Fin (Module.finrank ℝ E),
            iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
              (fun y => ((partialLpLimit (I := I) (M := M)
                  g r s i α P k :
                Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
                EuclN → ℝ) y)
              (chartTargetEuclid (I := I) (M := M) α))
        + (∑ p : TensorCompIdx (E := E) r s,
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (fun y => ((componentLpLimit (I := I) (M := M)
                g r s i α p :
              Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
              EuclN → ℝ) y)
            (chartTargetEuclid (I := I) (M := M) α))
        + (∑ P : TensorCompIdx (E := E) r s,
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (fun y => ((crossRightLimitComponent (I := I) (M := M)
                g r s i α P :
              Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
              EuclN → ℝ) y)
            (chartTargetEuclid (I := I) (M := M) α))
        + (∑ P : TensorCompIdx (E := E) r s,
          ∑ l : Fin (Module.finrank ℝ E),
            iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
              (fun y => ((cutoffPartialLpLimit (I := I) (M := M)
                  g r s i α P l :
                Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
                EuclN → ℝ) y)
              (chartTargetEuclid (I := I) (M := M) α))
        ≤ ENNReal.ofReal Cagg * Rhs_effective := by
    rw [h_expand, add_mul, add_mul, add_mul, add_mul, add_mul, add_mul]
    refine add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
      (add_le_add ?_ hS2) hS3) hS4) hS5) hS6) hS7
    exact hS1
  refine h_sum_bound.trans (le_of_eq ?_)
  rw [hRhs_effective_def, ← mul_assoc, ← ENNReal.ofReal_mul hCagg_nn]

omit [CompleteSpace E] in
theorem diffRHSAggregate_le_energy_perK
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) (m K : ℕ)
    (l : Fin m → Fin (Module.finrank ℝ E))
    (eigenvectorConstant : ℕ → ℝ) (eigenvectorExponent : ℕ → ℕ) (eigenvectorConstant_nonneg : ∀ K', 0 ≤ eigenvectorConstant K')
    (eigenvector_bound : ∀ (i : TensorEigenIdx (I := I) (M := M) g r s) (K' : ℕ),
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K' 2
          (eigenvectorChartComponentFun (I := I) (M := M)
            g r s i α P₀)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal (eigenvectorConstant K' * (i.fst.val)⁻¹ ^ (eigenvectorExponent K')) *
          ENNReal.ofReal
            ‖tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖)
    (highResolventConstant : ℕ → ℝ) (highResolventExponent : ℕ → ℕ) (highResolventConstant_nonneg : ∀ K', 0 ≤ highResolventConstant K')
    (highResolvent_bound : ∀ (i : TensorEigenIdx (I := I) (M := M) g r s)
      (β : M) (Q : TensorCompIdx (E := E) r s) (K' : ℕ),
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (K' + 1) 2
          (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
              (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                (eigenvectorResolvent (I := I) (M := M) g r s i))
              β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
              EuclN → ℝ) y)
          (chartTargetEuclid (I := I) (M := M) β)
        ≤ ENNReal.ofReal (highResolventConstant K' * (i.fst.val)⁻¹ ^ (highResolventExponent K')) *
          ENNReal.ofReal
            ‖tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖)
    (lowResolventConstant : ℕ → ℝ) (lowResolventExponent : ℕ → ℕ) (lowResolventConstant_nonneg : ∀ K', 0 ≤ lowResolventConstant K')
    (lowResolvent_bound : ∀ (i : TensorEigenIdx (I := I) (M := M) g r s)
      (β : M) (Q : TensorCompIdx (E := E) r s) (K' : ℕ),
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K' 2
          (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
              (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                (eigenvectorResolvent (I := I) (M := M) g r s i))
              β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
              EuclN → ℝ) y)
          (chartTargetEuclid (I := I) (M := M) β)
        ≤ ENNReal.ofReal (lowResolventConstant K' * (i.fst.val)⁻¹ ^ (lowResolventExponent K')) *
          ENNReal.ofReal
            ‖tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖)
    (partialConstant : ℕ → ℝ) (partialExponent : ℕ → ℕ) (partialConstant_nonneg : ∀ K', 0 ≤ partialConstant K')
    (partial_bound : ∀ (i : TensorEigenIdx (I := I) (M := M) g r s)
      (P : TensorCompIdx (E := E) r s) (k : Fin (Module.finrank ℝ E)) (K' : ℕ),
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K' 2
          (fun y => ((partialLpLimit (I := I) (M := M)
              g r s i α P k :
              Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
              EuclN → ℝ) y)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal (partialConstant K' * (i.fst.val)⁻¹ ^ (partialExponent K')) *
          ENNReal.ofReal
            ‖tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖)
    (componentConstant : ℕ → ℝ) (componentExponent : ℕ → ℕ) (componentConstant_nonneg : ∀ K', 0 ≤ componentConstant K')
    (component_bound : ∀ (i : TensorEigenIdx (I := I) (M := M) g r s)
      (p : TensorCompIdx (E := E) r s) (K' : ℕ),
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K' 2
          (fun y => ((componentLpLimit (I := I) (M := M)
              g r s i α p :
              Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
              EuclN → ℝ) y)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal (componentConstant K' * (i.fst.val)⁻¹ ^ (componentExponent K')) *
          ENNReal.ofReal
            ‖tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖)
    (crossRightConstant : ℕ → ℝ) (crossRightExponent : ℕ → ℕ) (crossRightConstant_nonneg : ∀ K', 0 ≤ crossRightConstant K')
    (crossRight_bound : ∀ (i : TensorEigenIdx (I := I) (M := M) g r s)
      (P : TensorCompIdx (E := E) r s) (K' : ℕ),
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K' 2
          (fun y => ((crossRightLimitComponent (I := I) (M := M)
              g r s i α P :
              Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
              EuclN → ℝ) y)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal (crossRightConstant K' * (i.fst.val)⁻¹ ^ (crossRightExponent K')) *
          ENNReal.ofReal
            ‖tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖)
    (cutoffConstant : ℕ → ℝ) (cutoffExponent : ℕ → ℕ) (cutoffConstant_nonneg : ∀ K', 0 ≤ cutoffConstant K')
    (cutoff_bound : ∀ (i : TensorEigenIdx (I := I) (M := M) g r s)
      (P : TensorCompIdx (E := E) r s) (l : Fin (Module.finrank ℝ E)) (K' : ℕ),
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K' 2
          (fun y => ((cutoffPartialLpLimit (I := I) (M := M)
              g r s i α P l :
              Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
              EuclN → ℝ) y)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal (cutoffConstant K' * (i.fst.val)⁻¹ ^ (cutoffExponent K')) *
          ENNReal.ofReal
            ‖tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖)
    (Citer : ℕ → ℝ) (eIter : ℕ → ℕ) (hCiter_nn : ∀ K', 0 ≤ Citer K')
    (hCiter_bd : ∀ (i : TensorEigenIdx (I := I) (M := M) g r s) (j : ℕ),
      j ≤ m + 1 → ∀ (idx : Fin j → Fin (Module.finrank ℝ E)) (K' : ℕ),
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (2 + K') 2
          (eigenvectorChartIteratedPartial (I := I) (M := M)
            g r s i α P₀ j idx)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal (Citer K' * (i.fst.val)⁻¹ ^ (eIter K')) *
          ENNReal.ofReal
            ‖tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖) :
    ∃ (C : ℝ) (e : ℕ), 0 ≤ C ∧
      ∀ i : TensorEigenIdx (I := I) (M := M) g r s,
        diffRHSAggregate (I := I) (M := M)
            g r s i α P₀ m K l
          ≤ ENNReal.ofReal (C * (i.fst.val)⁻¹ ^ e) *
            ENNReal.ofReal
              ‖tensorResolventEigenbasisVec (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i‖ := by
  classical
  set e_max : ℕ := (Finset.range (m + 2)).sup (fun j =>
      max (max (max (max (max (max (max (max
        (eigenvectorExponent (K + j)) (highResolventExponent (K + j))) (highResolventExponent (K + j + 1)))
        (lowResolventExponent (K + j))) (partialExponent (K + j))) (componentExponent (K + j))) (crossRightExponent (K + j)))
        (cutoffExponent (K + j))) (eIter (K + j))) with he_max_def
  have hEig_le : ∀ j ≤ m + 1, eigenvectorExponent (K + j) ≤ e_max := by
    intro j hj
    have hj_mem : j ∈ Finset.range (m + 2) := Finset.mem_range.mpr (by omega)
    refine le_trans ?_ (Finset.le_sup (f := fun j' =>
      max (max (max (max (max (max (max (max
        (eigenvectorExponent (K + j')) (highResolventExponent (K + j'))) (highResolventExponent (K + j' + 1)))
        (lowResolventExponent (K + j'))) (partialExponent (K + j'))) (componentExponent (K + j'))) (crossRightExponent (K + j')))
        (cutoffExponent (K + j'))) (eIter (K + j'))) hj_mem)
    refine le_trans ?_ (le_max_left _ _)
    refine le_trans ?_ (le_max_left _ _); refine le_trans ?_ (le_max_left _ _)
    refine le_trans ?_ (le_max_left _ _); refine le_trans ?_ (le_max_left _ _)
    refine le_trans ?_ (le_max_left _ _); refine le_trans ?_ (le_max_left _ _)
    exact le_max_left _ _
  have hResH_le : ∀ j ≤ m + 1, highResolventExponent (K + j) ≤ e_max := by
    intro j hj
    have hj_mem : j ∈ Finset.range (m + 2) := Finset.mem_range.mpr (by omega)
    refine le_trans ?_ (Finset.le_sup (f := fun j' =>
      max (max (max (max (max (max (max (max
        (eigenvectorExponent (K + j')) (highResolventExponent (K + j'))) (highResolventExponent (K + j' + 1)))
        (lowResolventExponent (K + j'))) (partialExponent (K + j'))) (componentExponent (K + j'))) (crossRightExponent (K + j')))
        (cutoffExponent (K + j'))) (eIter (K + j'))) hj_mem)
    refine le_trans ?_ (le_max_left _ _)
    refine le_trans ?_ (le_max_left _ _); refine le_trans ?_ (le_max_left _ _)
    refine le_trans ?_ (le_max_left _ _); refine le_trans ?_ (le_max_left _ _)
    refine le_trans ?_ (le_max_left _ _); refine le_trans ?_ (le_max_left _ _)
    exact le_max_right _ _
  have hResH1_le : ∀ j ≤ m + 1, highResolventExponent (K + j + 1) ≤ e_max := by
    intro j hj
    have hj_mem : j ∈ Finset.range (m + 2) := Finset.mem_range.mpr (by omega)
    refine le_trans ?_ (Finset.le_sup (f := fun j' =>
      max (max (max (max (max (max (max (max
        (eigenvectorExponent (K + j')) (highResolventExponent (K + j'))) (highResolventExponent (K + j' + 1)))
        (lowResolventExponent (K + j'))) (partialExponent (K + j'))) (componentExponent (K + j'))) (crossRightExponent (K + j')))
        (cutoffExponent (K + j'))) (eIter (K + j'))) hj_mem)
    refine le_trans ?_ (le_max_left _ _)
    refine le_trans ?_ (le_max_left _ _); refine le_trans ?_ (le_max_left _ _)
    refine le_trans ?_ (le_max_left _ _); refine le_trans ?_ (le_max_left _ _)
    refine le_trans ?_ (le_max_left _ _); exact le_max_right _ _
  have hResL_le : ∀ j ≤ m + 1, lowResolventExponent (K + j) ≤ e_max := by
    intro j hj
    have hj_mem : j ∈ Finset.range (m + 2) := Finset.mem_range.mpr (by omega)
    refine le_trans ?_ (Finset.le_sup (f := fun j' =>
      max (max (max (max (max (max (max (max
        (eigenvectorExponent (K + j')) (highResolventExponent (K + j'))) (highResolventExponent (K + j' + 1)))
        (lowResolventExponent (K + j'))) (partialExponent (K + j'))) (componentExponent (K + j'))) (crossRightExponent (K + j')))
        (cutoffExponent (K + j'))) (eIter (K + j'))) hj_mem)
    refine le_trans ?_ (le_max_left _ _)
    refine le_trans ?_ (le_max_left _ _); refine le_trans ?_ (le_max_left _ _)
    refine le_trans ?_ (le_max_left _ _); refine le_trans ?_ (le_max_left _ _)
    exact le_max_right _ _
  have hPar_le : ∀ j ≤ m + 1, partialExponent (K + j) ≤ e_max := by
    intro j hj
    have hj_mem : j ∈ Finset.range (m + 2) := Finset.mem_range.mpr (by omega)
    refine le_trans ?_ (Finset.le_sup (f := fun j' =>
      max (max (max (max (max (max (max (max
        (eigenvectorExponent (K + j')) (highResolventExponent (K + j'))) (highResolventExponent (K + j' + 1)))
        (lowResolventExponent (K + j'))) (partialExponent (K + j'))) (componentExponent (K + j'))) (crossRightExponent (K + j')))
        (cutoffExponent (K + j'))) (eIter (K + j'))) hj_mem)
    refine le_trans ?_ (le_max_left _ _)
    refine le_trans ?_ (le_max_left _ _); refine le_trans ?_ (le_max_left _ _)
    refine le_trans ?_ (le_max_left _ _); exact le_max_right _ _
  have hCom_le : ∀ j ≤ m + 1, componentExponent (K + j) ≤ e_max := by
    intro j hj
    have hj_mem : j ∈ Finset.range (m + 2) := Finset.mem_range.mpr (by omega)
    refine le_trans ?_ (Finset.le_sup (f := fun j' =>
      max (max (max (max (max (max (max (max
        (eigenvectorExponent (K + j')) (highResolventExponent (K + j'))) (highResolventExponent (K + j' + 1)))
        (lowResolventExponent (K + j'))) (partialExponent (K + j'))) (componentExponent (K + j'))) (crossRightExponent (K + j')))
        (cutoffExponent (K + j'))) (eIter (K + j'))) hj_mem)
    refine le_trans ?_ (le_max_left _ _)
    refine le_trans ?_ (le_max_left _ _); refine le_trans ?_ (le_max_left _ _)
    exact le_max_right _ _
  have hCcR_le : ∀ j ≤ m + 1, crossRightExponent (K + j) ≤ e_max := by
    intro j hj
    have hj_mem : j ∈ Finset.range (m + 2) := Finset.mem_range.mpr (by omega)
    refine le_trans ?_ (Finset.le_sup (f := fun j' =>
      max (max (max (max (max (max (max (max
        (eigenvectorExponent (K + j')) (highResolventExponent (K + j'))) (highResolventExponent (K + j' + 1)))
        (lowResolventExponent (K + j'))) (partialExponent (K + j'))) (componentExponent (K + j'))) (crossRightExponent (K + j')))
        (cutoffExponent (K + j'))) (eIter (K + j'))) hj_mem)
    refine le_trans ?_ (le_max_left _ _)
    refine le_trans ?_ (le_max_left _ _); exact le_max_right _ _
  have hCcut_le : ∀ j ≤ m + 1, cutoffExponent (K + j) ≤ e_max := by
    intro j hj
    have hj_mem : j ∈ Finset.range (m + 2) := Finset.mem_range.mpr (by omega)
    refine le_trans ?_ (Finset.le_sup (f := fun j' =>
      max (max (max (max (max (max (max (max
        (eigenvectorExponent (K + j')) (highResolventExponent (K + j'))) (highResolventExponent (K + j' + 1)))
        (lowResolventExponent (K + j'))) (partialExponent (K + j'))) (componentExponent (K + j'))) (crossRightExponent (K + j')))
        (cutoffExponent (K + j'))) (eIter (K + j'))) hj_mem)
    refine le_trans ?_ (le_max_left _ _); exact le_max_right _ _
  have hIter_le : ∀ j ≤ m + 1, eIter (K + j) ≤ e_max := by
    intro j hj
    have hj_mem : j ∈ Finset.range (m + 2) := Finset.mem_range.mpr (by omega)
    refine le_trans ?_ (Finset.le_sup (f := fun j' =>
      max (max (max (max (max (max (max (max
        (eigenvectorExponent (K + j')) (highResolventExponent (K + j'))) (highResolventExponent (K + j' + 1)))
        (lowResolventExponent (K + j'))) (partialExponent (K + j'))) (componentExponent (K + j'))) (crossRightExponent (K + j')))
        (cutoffExponent (K + j'))) (eIter (K + j'))) hj_mem)
    exact le_max_right _ _
  obtain ⟨Cbase_m, eBase_m, hCbase_m_nn, hCbase_m_bd⟩ :=
    rhsZeroAggregate_le_energy_perK (I := I) (M := M)
      g r s α P₀ (K + m)
      eigenvectorConstant eigenvectorExponent eigenvectorConstant_nonneg eigenvector_bound
      highResolventConstant highResolventExponent highResolventConstant_nonneg highResolvent_bound
      lowResolventConstant lowResolventExponent lowResolventConstant_nonneg lowResolvent_bound
      partialConstant partialExponent partialConstant_nonneg partial_bound
      componentConstant componentExponent componentConstant_nonneg component_bound
      crossRightConstant crossRightExponent crossRightConstant_nonneg crossRight_bound
      cutoffConstant cutoffExponent cutoffConstant_nonneg cutoff_bound
  refine ⟨Cbase_m + (m : ℝ) *
      (((Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) + 1) *
        (Finset.range (m + 1)).sup' ⟨0, by simp⟩ (fun j => Citer (K + j))),
    max eBase_m e_max, ?_, fun i => ?_⟩
  · have h0 : 0 ≤ (m : ℝ) := by exact_mod_cast Nat.zero_le _
    have h1 : (0 : ℝ) ≤ (Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) + 1 := by
      have : (0 : ℝ) ≤ (Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) := by
        exact_mod_cast Nat.zero_le _
      linarith
    have h2 : 0 ≤ (Finset.range (m + 1)).sup' ⟨0, by simp⟩
        (fun j => Citer (K + j)) := by
      have h_mem : (0 : ℕ) ∈ Finset.range (m + 1) :=
        Finset.mem_range.mpr (by omega)
      have h_at_zero :
          Citer (K + 0) ≤ (Finset.range (m + 1)).sup'
              ⟨0, by simp⟩ (fun j => Citer (K + j)) :=
        Finset.le_sup' (fun j => Citer (K + j)) h_mem
      exact (hCiter_nn (K + 0)).trans h_at_zero
    exact add_nonneg hCbase_m_nn (mul_nonneg h0 (mul_nonneg h1 h2))
  have hμ_pos : 0 < i.fst.val :=
    eigenvalue_pos (I := I) (M := M) g r s i
  have hμ_le_one : i.fst.val ≤ 1 :=
    eigenvalue_le_one (I := I) (M := M) g r s i
  have hμ_inv_nn : 0 ≤ (i.fst.val)⁻¹ := le_of_lt (inv_pos.mpr hμ_pos)
  have hμ_inv_ge_one : (1 : ℝ) ≤ (i.fst.val)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hμ_pos]; simpa using hμ_le_one
  have hpow_dom : ∀ a b, a ≤ b → (i.fst.val)⁻¹ ^ a ≤ (i.fst.val)⁻¹ ^ b :=
    fun _a _b hab => pow_le_pow_right₀ hμ_inv_ge_one hab
  set e_out : ℕ := max eBase_m e_max with he_out_def
  set Rhs : ℝ≥0∞ := ENNReal.ofReal
      ‖tensorResolventEigenbasisVec (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M)
          g r s) i‖ with hRhs_def
  set Rhs_effective : ℝ≥0∞ := ENNReal.ofReal ((i.fst.val)⁻¹ ^ e_out) * Rhs
    with hRhs_effective_def
  have h_bridge : ∀ (w : ℝ≥0∞) (Cval : ℝ) (a : ℕ),
      0 ≤ Cval → a ≤ e_out →
      w ≤ ENNReal.ofReal (Cval * (i.fst.val)⁻¹ ^ a) * Rhs →
      w ≤ ENNReal.ofReal Cval * Rhs_effective := by
    intro w Cval a hCval_nn ha hw
    have hpow_le : (i.fst.val)⁻¹ ^ a ≤ (i.fst.val)⁻¹ ^ e_out := hpow_dom a e_out ha
    have hCmul_le : Cval * (i.fst.val)⁻¹ ^ a ≤ Cval * (i.fst.val)⁻¹ ^ e_out :=
      mul_le_mul_of_nonneg_left hpow_le hCval_nn
    have h_eNN_le : ENNReal.ofReal (Cval * (i.fst.val)⁻¹ ^ a)
          ≤ ENNReal.ofReal (Cval * (i.fst.val)⁻¹ ^ e_out) :=
      ENNReal.ofReal_le_ofReal hCmul_le
    have h_step : w ≤ ENNReal.ofReal (Cval * (i.fst.val)⁻¹ ^ e_out) * Rhs := by
      refine hw.trans ?_
      exact mul_le_mul_of_nonneg_right h_eNN_le (by exact zero_le)
    have h_rw : ENNReal.ofReal (Cval * (i.fst.val)⁻¹ ^ e_out) * Rhs
          = ENNReal.ofReal Cval * Rhs_effective := by
      rw [hRhs_effective_def, ENNReal.ofReal_mul hCval_nn, mul_assoc]
    exact h_step.trans_eq h_rw
  have h_head_bound :
      ∀ (m'' K' : ℕ) (l' : Fin (m'' + 1) → Fin (Module.finrank ℝ E)),
        m'' + 1 ≤ m + 1 → eIter K' ≤ e_out →
        diffRHSHead (I := I) (M := M) g r s i α P₀ m'' K' l'
          ≤ ENNReal.ofReal
              (((Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) + 1) *
                Citer K') * Rhs_effective := by
    intro m'' K' l' hm''_le_succ h_eIter_le
    rw [diffRHSHead]
    have hm''_le : m'' ≤ m + 1 := Nat.le_of_succ_le hm''_le_succ
    have h_first_each : ∀ a ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ E))),
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (2 + K') 2
            (eigenvectorChartIteratedPartial (I := I) (M := M)
              g r s i α P₀ (m'' + 1) (Fin.cons a (Fin.init l')))
            (chartTargetEuclid (I := I) (M := M) α)
          ≤ ENNReal.ofReal (Citer K') * Rhs_effective := fun a _ha =>
      h_bridge _ (Citer K') (eIter K') (hCiter_nn K') h_eIter_le
        (hCiter_bd i (m'' + 1) hm''_le_succ (Fin.cons a (Fin.init l')) K')
    have h_first :
        (∑ a : Fin (Module.finrank ℝ E),
            iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (2 + K') 2
              (eigenvectorChartIteratedPartial (I := I) (M := M)
                g r s i α P₀ (m'' + 1) (Fin.cons a (Fin.init l')))
              (chartTargetEuclid (I := I) (M := M) α))
          ≤ ENNReal.ofReal
              ((Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) * Citer K') *
            Rhs_effective := by
      have h_sum := sum_le_of_le_ofReal_mul
        (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
        (fun a => iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (2 + K') 2
            (eigenvectorChartIteratedPartial (I := I) (M := M)
              g r s i α P₀ (m'' + 1) (Fin.cons a (Fin.init l')))
            (chartTargetEuclid (I := I) (M := M) α))
        (fun _ => Citer K') Rhs_effective (fun _ _ => hCiter_nn K') h_first_each
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at h_sum
      exact h_sum
    have h_second :
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (2 + K') 2
            (eigenvectorChartIteratedPartial (I := I) (M := M)
              g r s i α P₀ m'' (Fin.init l'))
            (chartTargetEuclid (I := I) (M := M) α)
          ≤ ENNReal.ofReal (Citer K') * Rhs_effective :=
      h_bridge _ (Citer K') (eIter K') (hCiter_nn K') h_eIter_le
        (hCiter_bd i m'' hm''_le (Fin.init l') K')
    have h_total :
        (∑ a : Fin (Module.finrank ℝ E),
            iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (2 + K') 2
              (eigenvectorChartIteratedPartial (I := I) (M := M)
                g r s i α P₀ (m'' + 1) (Fin.cons a (Fin.init l')))
              (chartTargetEuclid (I := I) (M := M) α))
          + iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (2 + K') 2
              (eigenvectorChartIteratedPartial (I := I) (M := M)
                g r s i α P₀ m'' (Fin.init l'))
              (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal
            ((Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) * Citer K') * Rhs_effective
          + ENNReal.ofReal (Citer K') * Rhs_effective := add_le_add h_first h_second
    refine h_total.trans (le_of_eq ?_)
    have hQ_nn : (0 : ℝ) ≤
        (Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) * Citer K' := by
      have hQ : (0 : ℝ) ≤ (Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) := by
        exact_mod_cast Nat.zero_le _
      exact mul_nonneg hQ (hCiter_nn K')
    rw [← add_mul, ← ENNReal.ofReal_add hQ_nn (hCiter_nn K')]
    congr 2
    ring
  have h_base_at_Km :
      rhsZeroAggregate (I := I) (M := M) g r s i α P₀ (K + m)
        ≤ ENNReal.ofReal Cbase_m * Rhs_effective :=
    h_bridge _ Cbase_m eBase_m hCbase_m_nn (le_max_left _ _)
      (hCbase_m_bd i)
  set Chead_max : ℝ :=
      ((Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) + 1) *
        (Finset.range (m + 1)).sup' ⟨0, by simp⟩ (fun j => Citer (K + j))
    with hChead_max_def
  have hChead_max_nn : 0 ≤ Chead_max := by
    have h1 : (0 : ℝ) ≤ (Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) + 1 := by
      have : (0 : ℝ) ≤ (Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) := by
        exact_mod_cast Nat.zero_le _
      linarith
    have h2 : 0 ≤ (Finset.range (m + 1)).sup' ⟨0, by simp⟩
        (fun j => Citer (K + j)) := by
      have h_at_zero :
          Citer (K + 0) ≤ (Finset.range (m + 1)).sup'
              ⟨0, by simp⟩ (fun j => Citer (K + j)) :=
        Finset.le_sup' (fun j => Citer (K + j))
          (Finset.mem_range.mpr (by omega))
      exact (hCiter_nn (K + 0)).trans h_at_zero
    exact mul_nonneg h1 h2
  have h_bare :
      ∀ (m'' : ℕ), m'' ≤ m → ∀ (l' : Fin m'' → Fin (Module.finrank ℝ E)),
        diffRHSAggregate (I := I) (M := M) g r s i α P₀
            m'' (K + (m - m'')) l'
          ≤ ENNReal.ofReal (Cbase_m + (m'' : ℝ) * Chead_max) * Rhs_effective := by
    intro m'' hm''_le l'
    induction m'' with
    | zero =>
        have : K + (m - 0) = K + m := by simp
        rw [this]
        rw [show diffRHSAggregate (I := I) (M := M)
              g r s i α P₀ 0 (K + m) l' =
            rhsZeroAggregate (I := I) (M := M)
              g r s i α P₀ (K + m) from rfl]
        have : ((0 : ℕ) : ℝ) * Chead_max = 0 := by simp
        rw [show (Cbase_m + ((0 : ℕ) : ℝ) * Chead_max) = Cbase_m from by
          rw [this]; ring]
        exact h_base_at_Km
    | succ m''' ih =>
        have hm'''_le : m''' ≤ m := Nat.le_of_succ_le hm''_le
        have h_pos : 1 ≤ m - m''' := by omega
        have h_shift : K + (m - (m''' + 1)) + 1 = K + (m - m''') := by
          have : m - (m''' + 1) + 1 = m - m''' := by omega
          omega
        rw [show diffRHSAggregate (I := I) (M := M)
              g r s i α P₀ (m''' + 1) (K + (m - (m''' + 1))) l' =
            diffRHSHead (I := I) (M := M)
              g r s i α P₀ m''' (K + (m - (m''' + 1))) l' +
              diffRHSAggregate (I := I) (M := M)
                g r s i α P₀ m''' (K + (m - (m''' + 1)) + 1)
                (Fin.init l') from rfl]
        have h_rec_eq :
            diffRHSAggregate (I := I) (M := M)
                g r s i α P₀ m''' (K + (m - (m''' + 1)) + 1)
                (Fin.init l')
              = diffRHSAggregate (I := I) (M := M)
                g r s i α P₀ m''' (K + (m - m''')) (Fin.init l') := by
          rw [h_shift]
        rw [h_rec_eq]
        have h_rec := ih hm'''_le (Fin.init l')
        have h_eIter_le_local : eIter (K + (m - (m''' + 1))) ≤ e_out := by
          have h_idx : m - (m''' + 1) ≤ m + 1 := by omega
          have h_in := hIter_le (m - (m''' + 1)) h_idx
          exact h_in.trans (le_max_right _ _)
        have hm'''_succ_le : m''' + 1 ≤ m + 1 := by omega
        have h_head := h_head_bound m''' (K + (m - (m''' + 1))) l'
          hm'''_succ_le h_eIter_le_local
        have h_in_range : m - (m''' + 1) ∈ Finset.range (m + 1) :=
          Finset.mem_range.mpr (by omega)
        have h_Citer_le :
            Citer (K + (m - (m''' + 1)))
              ≤ (Finset.range (m + 1)).sup' ⟨0, by simp⟩
                  (fun j => Citer (K + j)) :=
          Finset.le_sup' (fun j => Citer (K + j)) h_in_range
        have h_card_nn : (0 : ℝ) ≤
            (Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) + 1 := by
          have : (0 : ℝ) ≤ (Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) := by
            exact_mod_cast Nat.zero_le _
          linarith
        have h_upgrade_real :
            ((Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) + 1) *
                Citer (K + (m - (m''' + 1)))
              ≤ Chead_max := by
          rw [hChead_max_def]
          exact mul_le_mul_of_nonneg_left h_Citer_le h_card_nn
        have h_upgrade :
            ENNReal.ofReal
                (((Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) + 1) *
                  Citer (K + (m - (m''' + 1))))
              ≤ ENNReal.ofReal Chead_max := ENNReal.ofReal_le_ofReal h_upgrade_real
        have h_head_up :
            diffRHSHead (I := I) (M := M) g r s i α P₀
                m''' (K + (m - (m''' + 1))) l'
              ≤ ENNReal.ofReal Chead_max * Rhs_effective := by
          refine h_head.trans ?_
          exact mul_le_mul_of_nonneg_right h_upgrade (by exact zero_le)
        have h_combine :
            diffRHSHead (I := I) (M := M) g r s i α P₀
                m''' (K + (m - (m''' + 1))) l'
              + diffRHSAggregate (I := I) (M := M)
                  g r s i α P₀ m''' (K + (m - m''')) (Fin.init l')
            ≤ ENNReal.ofReal Chead_max * Rhs_effective
                + ENNReal.ofReal (Cbase_m + (m''' : ℝ) * Chead_max) * Rhs_effective :=
          add_le_add h_head_up h_rec
        refine h_combine.trans (le_of_eq ?_)
        have hCprev_nn : 0 ≤ Cbase_m + (m''' : ℝ) * Chead_max := by
          have hm''' : (0 : ℝ) ≤ (m''' : ℝ) := by exact_mod_cast Nat.zero_le _
          exact add_nonneg hCbase_m_nn (mul_nonneg hm''' hChead_max_nn)
        rw [← add_mul, ← ENNReal.ofReal_add hChead_max_nn hCprev_nn]
        congr 2
        push_cast
        ring
  have h_at_m := h_bare m (le_refl _) l
  have h_K_eq : K + (m - m) = K := by simp
  rw [h_K_eq] at h_at_m
  have hCtotal_nn : 0 ≤ Cbase_m + (m : ℝ) * Chead_max := by
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.zero_le _
    exact add_nonneg hCbase_m_nn (mul_nonneg hm_nn hChead_max_nn)
  have h_rw_back :
      ENNReal.ofReal (Cbase_m + (m : ℝ) * Chead_max) * Rhs_effective
        = ENNReal.ofReal ((Cbase_m + (m : ℝ) * Chead_max) *
              (i.fst.val)⁻¹ ^ e_out) * Rhs := by
    rw [hRhs_effective_def, ← mul_assoc, ← ENNReal.ofReal_mul hCtotal_nn]
  exact h_at_m.trans_eq h_rw_back

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/RightHandSide/Differentiated/Energy/OrderDependentBound.lean ======
