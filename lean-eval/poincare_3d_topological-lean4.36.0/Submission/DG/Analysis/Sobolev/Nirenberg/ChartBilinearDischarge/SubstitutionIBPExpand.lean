-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Elliptic/Regularity/ChartBilinear/ZeroBoundaryH1.lean, DifferentialGeometry/Analysis/Sobolev/Nirenberg/SubstitutionIdentity/SubstitutionNonSmoothChartBilinear.lean, DifferentialGeometry/Analysis/Sobolev/Nirenberg/ChartBilinearDischarge/SubstitutionSmoothApprox.lean, DifferentialGeometry/Analysis/Sobolev/Nirenberg/ChartBilinearDischarge/SubstitutionIBPExpand.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Elliptic.Regularity.ChartBilinear.H1Compl
import Submission.DG.Analysis.Sobolev.Nirenberg.MasterInequality.CrossBounds
import Submission.DG.Analysis.Sobolev.Nirenberg.TestFunction.WeakRegularity
import Submission.DG.Analysis.Sobolev.Nirenberg.SubstitutionIdentity.SubstitutionNonSmooth
import Submission.DG.Analysis.Sobolev.Tools.Mollification.Basic
import Submission.DG.Analysis.Sobolev.Euclidean.Density
import Submission.DG.External.DeGiorgi.SobolevSpace.Approximation

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Regularity/ChartBilinear/ZeroBoundaryH1.lean ======
section



noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace ChartBilinearH1Compl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Laplacian.ChartLocalLaplacian
open DifferentialGeometry.Analysis.Laplacian.ChartMeasureEquiv

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [NeZero (Module.finrank ℝ E)] in
private lemma weightedInvGramOnEuclid_bounded_on_compact
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E))
    {K : Set EuclN} (hK : IsCompact K)
    (hK_in : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, |weightedInvGramOnEuclid (I := I) g α i j y| ≤ C := by
  classical
  by_cases hK_empty : K = ∅
  · refine ⟨0, le_refl _, ?_⟩
    intro y hy
    rw [hK_empty] at hy
    exact absurd hy (Set.notMem_empty y)
  have h_pull : ContinuousOn (weightedInvGramOnEuclid (I := I) g α i j)
      (chartTargetEuclid (I := I) (M := M) α) :=
    (weightedInvGramOnEuclid_contDiffOn (I := I) g α i j).continuousOn
  have h_pull_K : ContinuousOn (weightedInvGramOnEuclid (I := I) g α i j) K :=
    h_pull.mono hK_in
  have h_abs_K : ContinuousOn
      (fun y => |weightedInvGramOnEuclid (I := I) g α i j y|) K :=
    continuous_abs.comp_continuousOn h_pull_K
  have hKne : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hK_empty
  obtain ⟨y_max, hy_max, h_max_eq⟩ := hK.exists_isMaxOn hKne h_abs_K
  refine ⟨|weightedInvGramOnEuclid (I := I) g α i j y_max|, abs_nonneg _, ?_⟩
  intro y hy
  exact h_max_eq hy

omit [NeZero (Module.finrank ℝ E)] in
private lemma densityOnEuclid_bounded_above_on_compact
    (g : SmoothRiemannianMetric I M) (α : M)
    {K : Set EuclN} (hK : IsCompact K)
    (hK_in : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, densityOnEuclid (I := I) g α y ≤ C := by
  classical
  by_cases hK_empty : K = ∅
  · refine ⟨0, le_refl _, ?_⟩
    intro y hy
    rw [hK_empty] at hy
    exact absurd hy (Set.notMem_empty y)
  have h_cont : ContinuousOn (densityOnEuclid (I := I) g α)
      (chartTargetEuclid (I := I) (M := M) α) :=
    (densityOnEuclid_contDiffOn (I := I) g α).continuousOn
  have h_cont_K : ContinuousOn (densityOnEuclid (I := I) g α) K :=
    h_cont.mono hK_in
  have hKne : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hK_empty
  obtain ⟨y_max, hy_max, h_max_eq⟩ := hK.exists_isMaxOn hKne h_cont_K
  set C : ℝ := densityOnEuclid (I := I) g α y_max with hC_def
  have hC_nn : 0 ≤ C :=
    le_of_lt (densityOnEuclid_pos (I := I) g α (hK_in hy_max))
  refine ⟨C, hC_nn, ?_⟩
  intro y hy
  exact h_max_eq hy

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma tendsto_setIntegral_mul_of_eLpNorm_tendsto_zero_l2
    {μ : Measure EuclN} {Y : EuclN → ℝ} {ψ_n : ℕ → EuclN → ℝ} {ψ : EuclN → ℝ}
    (hY : MemLp Y 2 μ)
    (hψ_n_lp : ∀ n, MemLp (ψ_n n) 2 μ)
    (hψ_lp : MemLp ψ 2 μ)
    (h_tendsto :
      Tendsto (fun n => eLpNorm (fun x => ψ_n n x - ψ x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, Y x * ψ_n n x ∂μ) atTop
      (𝓝 (∫ x, Y x * ψ x ∂μ)) := by
  classical
  have hpqT : ENNReal.HolderTriple (2 : ℝ≥0∞) (2 : ℝ≥0∞) 1 := by
    refine ⟨?_⟩
    rw [inv_one]
    rw [show ((2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹) = 2 * (2 : ℝ≥0∞)⁻¹ from by ring]
    rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  have h_diff_lp : ∀ n, MemLp (fun x => ψ_n n x - ψ x) 2 μ := fun n =>
    (hψ_n_lp n).sub hψ_lp
  have h_bound_pointwise : ∀ n,
      ENNReal.ofReal |∫ x, Y x * (ψ_n n x - ψ x) ∂μ|
        ≤ eLpNorm Y 2 μ * eLpNorm (fun x => ψ_n n x - ψ x) 2 μ := by
    intro n
    have h_abs_le_lintegral :
        ENNReal.ofReal |∫ x, Y x * (ψ_n n x - ψ x) ∂μ| ≤
          ∫⁻ x, ‖Y x * (ψ_n n x - ψ x)‖ₑ ∂μ := by
      rw [← Real.norm_eq_abs]
      have hint : ‖∫ x, Y x * (ψ_n n x - ψ x) ∂μ‖ₑ ≤
          ∫⁻ x, ‖Y x * (ψ_n n x - ψ x)‖ₑ ∂μ :=
        enorm_integral_le_lintegral_enorm _
      have hofreal :
          ENNReal.ofReal ‖∫ x, Y x * (ψ_n n x - ψ x) ∂μ‖ =
            ‖∫ x, Y x * (ψ_n n x - ψ x) ∂μ‖ₑ :=
        ofReal_norm _
      rw [hofreal]
      exact hint
    have h_lintegral_eq :
        ∫⁻ x, ‖Y x * (ψ_n n x - ψ x)‖ₑ ∂μ =
          eLpNorm (fun x => (ψ_n n x - ψ x) * Y x) 1 μ := by
      rw [eLpNorm_one_eq_lintegral_enorm (f := fun x => (ψ_n n x - ψ x) * Y x)
        (by exact (h_diff_lp n).aestronglyMeasurable.mul hY.aestronglyMeasurable)]
      refine lintegral_congr (fun x => ?_)
      simp [enorm_mul, mul_comm]
    have h_smul_bound :
        eLpNorm (fun x => (ψ_n n x - ψ x) * Y x) 1 μ ≤
          eLpNorm (fun x => ψ_n n x - ψ x) 2 μ * eLpNorm Y 2 μ := by
      have h_mul_eq :
          (fun x => (ψ_n n x - ψ x) * Y x) =
            (fun x => ψ_n n x - ψ x) • (Y : EuclN → ℝ) := by
        funext x
        simp [smul_eq_mul]
      rw [h_mul_eq]
      exact eLpNorm_smul_le_mul_eLpNorm (h_diff_lp n).aestronglyMeasurable
        hY.aestronglyMeasurable
    calc
      ENNReal.ofReal |∫ x, Y x * (ψ_n n x - ψ x) ∂μ|
          ≤ ∫⁻ x, ‖Y x * (ψ_n n x - ψ x)‖ₑ ∂μ := h_abs_le_lintegral
      _ = eLpNorm (fun x => (ψ_n n x - ψ x) * Y x) 1 μ := h_lintegral_eq
      _ ≤ eLpNorm (fun x => ψ_n n x - ψ x) 2 μ * eLpNorm Y 2 μ := h_smul_bound
      _ = eLpNorm Y 2 μ * eLpNorm (fun x => ψ_n n x - ψ x) 2 μ := mul_comm _ _
  have h_diff_int_tendsto :
      Tendsto (fun n => ∫ x, Y x * (ψ_n n x - ψ x) ∂μ) atTop (𝓝 0) := by
    have h_eLpNorm_Y_lt_top : eLpNorm Y 2 μ < (∞ : ℝ≥0∞) := hY.eLpNorm_lt_top
    have h_rhs_tendsto :
        Tendsto (fun n => eLpNorm Y 2 μ *
            eLpNorm (fun x => ψ_n n x - ψ x) 2 μ) atTop (𝓝 0) := by
      have htm := ENNReal.Tendsto.const_mul (a := eLpNorm Y 2 μ) h_tendsto
        (Or.inr h_eLpNorm_Y_lt_top.ne)
      simpa using htm
    have h_le_real : ∀ n,
        |∫ x, Y x * (ψ_n n x - ψ x) ∂μ| ≤
          (eLpNorm Y 2 μ * eLpNorm (fun x => ψ_n n x - ψ x) 2 μ).toReal := by
      intro n
      have h_finite : eLpNorm Y 2 μ * eLpNorm (fun x => ψ_n n x - ψ x) 2 μ ≠ (∞ : ℝ≥0∞) :=
        ENNReal.mul_ne_top h_eLpNorm_Y_lt_top.ne (h_diff_lp n).eLpNorm_lt_top.ne
      have h_ofreal := h_bound_pointwise n
      have h_toReal : (ENNReal.ofReal |∫ x, Y x * (ψ_n n x - ψ x) ∂μ|).toReal ≤
          (eLpNorm Y 2 μ * eLpNorm (fun x => ψ_n n x - ψ x) 2 μ).toReal :=
        ENNReal.toReal_mono h_finite h_ofreal
      have hnn : 0 ≤ |∫ x, Y x * (ψ_n n x - ψ x) ∂μ| := abs_nonneg _
      simpa [ENNReal.toReal_ofReal hnn] using h_toReal
    have h_ge : ∀ n, 0 ≤ |∫ x, Y x * (ψ_n n x - ψ x) ∂μ| := fun _ => abs_nonneg _
    have h_rhs_real_tendsto :
        Tendsto (fun n => (eLpNorm Y 2 μ *
            eLpNorm (fun x => ψ_n n x - ψ x) 2 μ).toReal) atTop (𝓝 0) := by
      have hcomp := (ENNReal.tendsto_toReal_zero_iff (f := fun n =>
        eLpNorm Y 2 μ * eLpNorm (fun x => ψ_n n x - ψ x) 2 μ)
        (fun n => ENNReal.mul_ne_top h_eLpNorm_Y_lt_top.ne
          (h_diff_lp n).eLpNorm_lt_top.ne)).mpr h_rhs_tendsto
      exact hcomp
    have h_abs_tendsto :
        Tendsto (fun n => |∫ x, Y x * (ψ_n n x - ψ x) ∂μ|) atTop (𝓝 0) :=
      squeeze_zero h_ge h_le_real h_rhs_real_tendsto
    exact (tendsto_zero_iff_abs_tendsto_zero _).2 h_abs_tendsto
  have h_eq : ∀ n,
      ∫ x, Y x * ψ_n n x ∂μ =
        (∫ x, Y x * ψ x ∂μ) + ∫ x, Y x * (ψ_n n x - ψ x) ∂μ := by
    intro n
    have hY_psi : Integrable (fun x => Y x * ψ x) μ := by
      have h := MemLp.integrable_mul (μ := μ) (p := (2 : ℝ≥0∞)) (q := (2 : ℝ≥0∞))
        hY hψ_lp
      have heq : (Y * ψ) = (fun x => Y x * ψ x) := rfl
      rw [heq] at h
      exact h
    have hY_diff : Integrable (fun x => Y x * (ψ_n n x - ψ x)) μ := by
      have h := MemLp.integrable_mul (μ := μ) (p := (2 : ℝ≥0∞)) (q := (2 : ℝ≥0∞))
        hY (h_diff_lp n)
      have heq : (Y * (fun x => ψ_n n x - ψ x)) =
          (fun x => Y x * (ψ_n n x - ψ x)) := rfl
      rw [heq] at h
      exact h
    calc
      ∫ x, Y x * ψ_n n x ∂μ
          = ∫ x, (Y x * ψ x) + Y x * (ψ_n n x - ψ x) ∂μ := by
              congr with x
              ring
      _ = (∫ x, Y x * ψ x ∂μ) + ∫ x, Y x * (ψ_n n x - ψ x) ∂μ :=
            integral_add hY_psi hY_diff
  have h_aux :
      Tendsto
        (fun n => (∫ x, Y x * ψ x ∂μ) + ∫ x, Y x * (ψ_n n x - ψ x) ∂μ)
        atTop (𝓝 ((∫ x, Y x * ψ x ∂μ) + 0)) :=
    Tendsto.const_add _ h_diff_int_tendsto
  have h_aux' :
      Tendsto (fun n => ∫ x, Y x * ψ_n n x ∂μ) atTop
        (𝓝 ((∫ x, Y x * ψ x ∂μ) + 0)) := by
    simpa [h_eq] using h_aux
  simpa [add_zero] using h_aux'

omit [NeZero (Module.finrank ℝ E)] in
private lemma uChart_memLp_volume_restrict_compact
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {K : Set EuclN} (hK_compact : IsCompact K)
    (hK_meas : MeasurableSet K)
    (hK_in : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    MemLp D.uChart 2 ((volume : Measure EuclN).restrict K) :=
  memLp_volume_restrict_of_memLp_chartPulledWeightedMeasure (I := I) (M := M)
    (D.u_chart_memLp_weighted) hK_compact hK_meas hK_in

omit [NeZero (Module.finrank ℝ E)] in
private lemma fChart_memLp_volume_restrict_compact
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {K : Set EuclN} (hK_compact : IsCompact K)
    (hK_meas : MeasurableSet K)
    (hK_in : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    MemLp D.fChart 2 ((volume : Measure EuclN).restrict K) :=
  memLp_volume_restrict_of_memLp_chartPulledWeightedMeasure (I := I) (M := M)
    (D.f_chart_memLp_weighted) hK_compact hK_meas hK_in

omit [NeZero (Module.finrank ℝ E)] in
theorem chart_bilinear_identity_h1_0
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {K_0 : Set EuclN} (hK_0_compact : IsCompact K_0)
    (hK_0_in : K_0 ⊆ chartTargetEuclid (I := I) (M := M) α)
    (ψ : EuclN → ℝ)
    (weak_partial_ψ : Fin (Module.finrank ℝ E) → EuclN → ℝ)
    (hψ_l2 : MemLp ψ 2 ((volume : Measure EuclN).restrict K_0))
    (hψ_grad_l2 : ∀ j : Fin (Module.finrank ℝ E),
      MemLp (weak_partial_ψ j) 2 ((volume : Measure EuclN).restrict K_0))
    (ψ_seq : ℕ → EuclN → ℝ)
    (hψ_seq_smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (ψ_seq n))
    (hψ_seq_cs : ∀ n, HasCompactSupport (ψ_seq n))
    (hψ_seq_support : ∀ n, tsupport (ψ_seq n) ⊆ K_0)
    (hψ_seq_l2 :
      Tendsto (fun n => eLpNorm (fun x => ψ_seq n x - ψ x) 2
        ((volume : Measure EuclN).restrict K_0)) atTop (𝓝 0))
    (hψ_seq_grad_l2 : ∀ j : Fin (Module.finrank ℝ E),
      Tendsto (fun n => eLpNorm
        (fun x => (fderiv ℝ (ψ_seq n) x) (EuclideanSpace.single j 1) -
          weak_partial_ψ j x) 2
        ((volume : Measure EuclN).restrict K_0)) atTop (𝓝 0)) :
    (∫ y in K_0,
      (∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          weightedInvGramOnEuclid (I := I) g α i j y *
            D.weakPartial i y *
            weak_partial_ψ j y)
      ∂(volume : Measure EuclN)) +
    (∫ y in K_0,
      densityOnEuclid (I := I) g α y * D.uChart y * ψ y
      ∂(volume : Measure EuclN)) =
    ∫ y in K_0,
      densityOnEuclid (I := I) g α y * D.fChart y * ψ y
      ∂(volume : Measure EuclN) := by
  classical
  have hpqT : ENNReal.HolderTriple (2 : ℝ≥0∞) (2 : ℝ≥0∞) 1 := by
    refine ⟨?_⟩
    rw [inv_one]
    rw [show ((2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹) = 2 * (2 : ℝ≥0∞)⁻¹ from by ring]
    rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  have hK_0_meas : MeasurableSet K_0 := hK_0_compact.isClosed.measurableSet
  set μ : Measure EuclN := (volume : Measure EuclN).restrict K_0 with hμ_def
  have h_dens_cont : ContinuousOn (densityOnEuclid (I := I) g α)
      (chartTargetEuclid (I := I) (M := M) α) :=
    (densityOnEuclid_contDiffOn (I := I) g α).continuousOn
  have h_dens_cont_K : ContinuousOn (densityOnEuclid (I := I) g α) K_0 :=
    h_dens_cont.mono hK_0_in
  have h_wig_cont : ∀ i j, ContinuousOn (weightedInvGramOnEuclid (I := I) g α i j)
      (chartTargetEuclid (I := I) (M := M) α) := by
    intro i j
    exact (weightedInvGramOnEuclid_contDiffOn (I := I) g α i j).continuousOn
  have h_wig_cont_K : ∀ i j, ContinuousOn
      (weightedInvGramOnEuclid (I := I) g α i j) K_0 := by
    intro i j
    exact (h_wig_cont i j).mono hK_0_in
  obtain ⟨C_dens, hC_dens_nn, h_dens_bd⟩ :=
    densityOnEuclid_bounded_above_on_compact (I := I) (M := M) g α
      hK_0_compact hK_0_in
  have hD_u_lp : MemLp D.uChart 2 μ :=
    uChart_memLp_volume_restrict_compact (I := I) (M := M) D
      hK_0_compact hK_0_meas hK_0_in
  have hD_f_lp : MemLp D.fChart 2 μ :=
    fChart_memLp_volume_restrict_compact (I := I) (M := M) D
      hK_0_compact hK_0_meas hK_0_in
  have hD_wp_lp : ∀ i, MemLp (D.weakPartial i) 2 μ := fun i =>
    D.weak_partial_locally_memLp i K_0 hK_0_compact hK_0_in
  have hψ_lp : MemLp ψ 2 μ := hψ_l2
  have hψ_grad_lp : ∀ j, MemLp (weak_partial_ψ j) 2 μ := hψ_grad_l2
  have hψ_seq_lp : ∀ n, MemLp (ψ_seq n) 2 μ := by
    intro n
    have h_cont : Continuous (ψ_seq n) := (hψ_seq_smooth n).continuous
    exact (h_cont.memLp_of_hasCompactSupport (hψ_seq_cs n)).restrict _
  have hψ_seq_grad_lp : ∀ n j,
      MemLp (fun x => (fderiv ℝ (ψ_seq n) x) (EuclideanSpace.single j 1)) 2 μ := by
    intro n j
    have h_top_ne_zero : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by
      decide
    have h_cont : Continuous
        (fun x => (fderiv ℝ (ψ_seq n) x) (EuclideanSpace.single j 1)) := by
      have h_fderiv_cont : Continuous (fderiv ℝ (ψ_seq n)) :=
        (hψ_seq_smooth n).continuous_fderiv h_top_ne_zero
      exact h_fderiv_cont.clm_apply continuous_const
    have h_cs : HasCompactSupport
        (fun x => (fderiv ℝ (ψ_seq n) x) (EuclideanSpace.single j 1)) :=
      (hψ_seq_cs n).fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single j 1)
    exact (h_cont.memLp_of_hasCompactSupport h_cs).restrict _
  have h_dens_K_aestronglyMeasurable :
      AEStronglyMeasurable (densityOnEuclid (I := I) g α) μ := by
    have h_cont' := h_dens_cont_K
    exact h_cont'.aestronglyMeasurable hK_0_meas
  have h_wig_K_aestronglyMeasurable : ∀ i j,
      AEStronglyMeasurable (weightedInvGramOnEuclid (I := I) g α i j) μ := by
    intro i j
    have h_cont' := h_wig_cont_K i j
    exact h_cont'.aestronglyMeasurable hK_0_meas
  have hY_dens_u_lp :
      MemLp (fun y => densityOnEuclid (I := I) g α y * D.uChart y) 2 μ := by
    have h_aestronglyMeasurable :
        AEStronglyMeasurable
          (fun y => densityOnEuclid (I := I) g α y * D.uChart y) μ :=
      h_dens_K_aestronglyMeasurable.mul hD_u_lp.aestronglyMeasurable
    have h_pt_bd : ∀ᵐ y ∂μ,
        ‖densityOnEuclid (I := I) g α y * D.uChart y‖ ≤
          ‖C_dens * D.uChart y‖ := by
      rw [hμ_def, ae_restrict_iff' hK_0_meas]
      refine Filter.Eventually.of_forall ?_
      intro y hy
      have h_dens_le : densityOnEuclid (I := I) g α y ≤ C_dens := h_dens_bd y hy
      have h_dens_nn : 0 ≤ densityOnEuclid (I := I) g α y :=
        le_of_lt (densityOnEuclid_pos (I := I) g α (hK_0_in hy))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h_dens_nn]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hC_dens_nn]
      exact mul_le_mul_of_nonneg_right h_dens_le (abs_nonneg _)
    refine MemLp.mono (hD_u_lp.const_mul C_dens) h_aestronglyMeasurable h_pt_bd
  have hY_dens_f_lp :
      MemLp (fun y => densityOnEuclid (I := I) g α y * D.fChart y) 2 μ := by
    have h_aestronglyMeasurable :
        AEStronglyMeasurable
          (fun y => densityOnEuclid (I := I) g α y * D.fChart y) μ :=
      h_dens_K_aestronglyMeasurable.mul hD_f_lp.aestronglyMeasurable
    have h_pt_bd : ∀ᵐ y ∂μ,
        ‖densityOnEuclid (I := I) g α y * D.fChart y‖ ≤
          ‖C_dens * D.fChart y‖ := by
      rw [hμ_def, ae_restrict_iff' hK_0_meas]
      refine Filter.Eventually.of_forall ?_
      intro y hy
      have h_dens_le : densityOnEuclid (I := I) g α y ≤ C_dens := h_dens_bd y hy
      have h_dens_nn : 0 ≤ densityOnEuclid (I := I) g α y :=
        le_of_lt (densityOnEuclid_pos (I := I) g α (hK_0_in hy))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h_dens_nn]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hC_dens_nn]
      exact mul_le_mul_of_nonneg_right h_dens_le (abs_nonneg _)
    refine MemLp.mono (hD_f_lp.const_mul C_dens) h_aestronglyMeasurable h_pt_bd
  have hY_ij_lp : ∀ i j, MemLp
      (fun y => weightedInvGramOnEuclid (I := I) g α i j y * D.weakPartial i y) 2 μ := by
    intro i j
    obtain ⟨C_ij, hC_ij_nn, h_wig_bd⟩ :=
      weightedInvGramOnEuclid_bounded_on_compact (I := I) (M := M) g α i j
        hK_0_compact hK_0_in
    have h_aestronglyMeasurable :
        AEStronglyMeasurable
          (fun y => weightedInvGramOnEuclid (I := I) g α i j y *
            D.weakPartial i y) μ :=
      (h_wig_K_aestronglyMeasurable i j).mul (hD_wp_lp i).aestronglyMeasurable
    have h_pt_bd : ∀ᵐ y ∂μ,
        ‖weightedInvGramOnEuclid (I := I) g α i j y * D.weakPartial i y‖ ≤
          ‖C_ij * D.weakPartial i y‖ := by
      rw [hμ_def, ae_restrict_iff' hK_0_meas]
      refine Filter.Eventually.of_forall ?_
      intro y hy
      rw [Real.norm_eq_abs, abs_mul]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hC_ij_nn]
      have h_wig_abs := h_wig_bd y hy
      exact mul_le_mul_of_nonneg_right h_wig_abs (abs_nonneg _)
    refine MemLp.mono ((hD_wp_lp i).const_mul C_ij) h_aestronglyMeasurable h_pt_bd
  have h_id_seq :
      ∀ n, (∫ y in K_0,
              (∑ i : Fin (Module.finrank ℝ E),
                ∑ j : Fin (Module.finrank ℝ E),
                  weightedInvGramOnEuclid (I := I) g α i j y *
                    D.weakPartial i y *
                    (fderiv ℝ (ψ_seq n) y) (EuclideanSpace.single j 1))
              ∂(volume : Measure EuclN)) +
            (∫ y in K_0,
              densityOnEuclid (I := I) g α y * D.uChart y * ψ_seq n y
              ∂(volume : Measure EuclN)) =
            ∫ y in K_0,
              densityOnEuclid (I := I) g α y * D.fChart y * ψ_seq n y
              ∂(volume : Measure EuclN) := by
    intro n
    have hψ_seq_support_chart : tsupport (ψ_seq n) ⊆
        chartTargetEuclid (I := I) (M := M) α :=
      (hψ_seq_support n).trans hK_0_in
    have h_id_chart :=
      chart_bilinear_identity_h1Compl (I := I) (M := M) D
        (hψ_seq_smooth n) (hψ_seq_cs n) hψ_seq_support_chart
    have hChart_meas : MeasurableSet
        (chartTargetEuclid (I := I) (M := M) α) :=
      (chartTargetEuclid_isOpen (I := I) (M := M) α).measurableSet
    have h_int_lhs1_chart_to_K0 :
        ∫ y in chartTargetEuclid (I := I) (M := M) α,
          (∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
              weightedInvGramOnEuclid (I := I) g α i j y *
                D.weakPartial i y *
                (fderiv ℝ (ψ_seq n) y) (EuclideanSpace.single j 1))
          ∂(volume : Measure EuclN) =
        ∫ y in K_0,
          (∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
              weightedInvGramOnEuclid (I := I) g α i j y *
                D.weakPartial i y *
                (fderiv ℝ (ψ_seq n) y) (EuclideanSpace.single j 1))
          ∂(volume : Measure EuclN) := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hChart_meas
        (hK_0_in.trans (subset_refl _))
      intro y hy
      have hy_notin_support : y ∉ tsupport (ψ_seq n) := fun hin =>
        hy.2 ((hψ_seq_support n) hin)
      have h_fderiv_zero :
          ∀ v : EuclN, (fderiv ℝ (ψ_seq n) y) v = 0 := by
        have h_fderiv_eq_zero : fderiv ℝ (ψ_seq n) y = 0 := by
          have h_open_compl : IsOpen (tsupport (ψ_seq n))ᶜ :=
            (isClosed_tsupport (ψ_seq n)).isOpen_compl
          have hpsi_eq_zero : ψ_seq n =ᶠ[𝓝 y] (0 : EuclN → ℝ) := by
            refine (h_open_compl.eventually_mem hy_notin_support).mono ?_
            intro z hz
            exact image_eq_zero_of_notMem_tsupport hz
          have hf_eq : fderiv ℝ (ψ_seq n) y = fderiv ℝ (0 : EuclN → ℝ) y :=
            hpsi_eq_zero.fderiv_eq
          rw [hf_eq, fderiv_zero]
          rfl
        intro v
        rw [h_fderiv_eq_zero]; rfl
      have hsum_zero : (∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
              weightedInvGramOnEuclid (I := I) g α i j y *
                D.weakPartial i y *
                (fderiv ℝ (ψ_seq n) y) (EuclideanSpace.single j 1)) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        apply Finset.sum_eq_zero
        intro j _
        rw [h_fderiv_zero (EuclideanSpace.single j 1)]
        ring
      exact hsum_zero
    have h_int_lhs2_chart_to_K0 :
        ∫ y in chartTargetEuclid (I := I) (M := M) α,
          densityOnEuclid (I := I) g α y * D.uChart y * ψ_seq n y
          ∂(volume : Measure EuclN) =
        ∫ y in K_0,
          densityOnEuclid (I := I) g α y * D.uChart y * ψ_seq n y
          ∂(volume : Measure EuclN) := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hChart_meas
        (hK_0_in.trans (subset_refl _))
      intro y hy
      have hy_notin_support : y ∉ tsupport (ψ_seq n) := fun hin =>
        hy.2 ((hψ_seq_support n) hin)
      have hpsi_y : ψ_seq n y = 0 :=
        image_eq_zero_of_notMem_tsupport hy_notin_support
      rw [hpsi_y]; ring
    have h_int_rhs_chart_to_K0 :
        ∫ y in chartTargetEuclid (I := I) (M := M) α,
          densityOnEuclid (I := I) g α y * D.fChart y * ψ_seq n y
          ∂(volume : Measure EuclN) =
        ∫ y in K_0,
          densityOnEuclid (I := I) g α y * D.fChart y * ψ_seq n y
          ∂(volume : Measure EuclN) := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hChart_meas
        (hK_0_in.trans (subset_refl _))
      intro y hy
      have hy_notin_support : y ∉ tsupport (ψ_seq n) := fun hin =>
        hy.2 ((hψ_seq_support n) hin)
      have hpsi_y : ψ_seq n y = 0 :=
        image_eq_zero_of_notMem_tsupport hy_notin_support
      rw [hpsi_y]; ring
    rw [← h_int_lhs1_chart_to_K0, ← h_int_lhs2_chart_to_K0,
      ← h_int_rhs_chart_to_K0]
    exact h_id_chart
  have h_lhs_principal_n_converges : ∀ i j,
      Tendsto
        (fun n => ∫ y in K_0,
          weightedInvGramOnEuclid (I := I) g α i j y *
            D.weakPartial i y *
            (fderiv ℝ (ψ_seq n) y) (EuclideanSpace.single j 1)
          ∂(volume : Measure EuclN))
        atTop
        (𝓝 (∫ y in K_0,
          weightedInvGramOnEuclid (I := I) g α i j y *
            D.weakPartial i y *
            weak_partial_ψ j y
          ∂(volume : Measure EuclN))) := by
    intro i j
    have h_int_n :
        ∀ n, ∫ y in K_0,
              weightedInvGramOnEuclid (I := I) g α i j y *
                D.weakPartial i y *
                (fderiv ℝ (ψ_seq n) y) (EuclideanSpace.single j 1)
              ∂(volume : Measure EuclN) =
            ∫ y, (weightedInvGramOnEuclid (I := I) g α i j y *
                D.weakPartial i y) *
                (fderiv ℝ (ψ_seq n) y) (EuclideanSpace.single j 1) ∂μ := by
      intro n
      rfl
    have h_int_lim :
        ∫ y in K_0,
          weightedInvGramOnEuclid (I := I) g α i j y *
            D.weakPartial i y *
            weak_partial_ψ j y
          ∂(volume : Measure EuclN) =
        ∫ y, (weightedInvGramOnEuclid (I := I) g α i j y *
            D.weakPartial i y) *
            weak_partial_ψ j y ∂μ := by
      rfl
    rw [h_int_lim]
    have h_helper :=
      tendsto_setIntegral_mul_of_eLpNorm_tendsto_zero_l2 (μ := μ)
        (Y := fun y => weightedInvGramOnEuclid (I := I) g α i j y *
          D.weakPartial i y)
        (ψ_n := fun n y => (fderiv ℝ (ψ_seq n) y) (EuclideanSpace.single j 1))
        (ψ := weak_partial_ψ j)
        (hY_ij_lp i j)
        (fun n => hψ_seq_grad_lp n j)
        (hψ_grad_lp j)
        (hψ_seq_grad_l2 j)
    have h_tendsto_match :
        (fun n => ∫ y in K_0,
          weightedInvGramOnEuclid (I := I) g α i j y *
            D.weakPartial i y *
            (fderiv ℝ (ψ_seq n) y) (EuclideanSpace.single j 1)
          ∂(volume : Measure EuclN)) =
        (fun n => ∫ y, (weightedInvGramOnEuclid (I := I) g α i j y *
            D.weakPartial i y) *
            (fderiv ℝ (ψ_seq n) y) (EuclideanSpace.single j 1) ∂μ) := by
      funext n; exact h_int_n n
    rw [h_tendsto_match]
    exact h_helper
  have h_lhs_principal_converges :
      Tendsto
        (fun n => ∫ y in K_0,
          (∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
              weightedInvGramOnEuclid (I := I) g α i j y *
                D.weakPartial i y *
                (fderiv ℝ (ψ_seq n) y) (EuclideanSpace.single j 1))
          ∂(volume : Measure EuclN))
        atTop
        (𝓝 (∫ y in K_0,
          (∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
              weightedInvGramOnEuclid (I := I) g α i j y *
                D.weakPartial i y *
                weak_partial_ψ j y)
          ∂(volume : Measure EuclN))) := by
    have h_summand_int_n : ∀ n i j,
        Integrable
          (fun y => weightedInvGramOnEuclid (I := I) g α i j y *
            D.weakPartial i y *
            (fderiv ℝ (ψ_seq n) y) (EuclideanSpace.single j 1)) μ := by
      intro n i j
      have h_factored :
          (fun y => weightedInvGramOnEuclid (I := I) g α i j y *
            D.weakPartial i y *
            (fderiv ℝ (ψ_seq n) y) (EuclideanSpace.single j 1)) =
          (fun y => (weightedInvGramOnEuclid (I := I) g α i j y *
            D.weakPartial i y) *
            (fderiv ℝ (ψ_seq n) y) (EuclideanSpace.single j 1)) := by
        funext y; ring
      rw [h_factored]
      have h := MemLp.integrable_mul (μ := μ) (p := (2 : ℝ≥0∞)) (q := (2 : ℝ≥0∞))
        (hY_ij_lp i j) (hψ_seq_grad_lp n j)
      have h_eq :
          ((fun y => weightedInvGramOnEuclid (I := I) g α i j y *
            D.weakPartial i y) *
            (fun y => (fderiv ℝ (ψ_seq n) y) (EuclideanSpace.single j 1))) =
          (fun y => (weightedInvGramOnEuclid (I := I) g α i j y *
            D.weakPartial i y) *
            (fderiv ℝ (ψ_seq n) y) (EuclideanSpace.single j 1)) := rfl
      rw [h_eq] at h
      exact h
    have h_summand_int_lim : ∀ i j,
        Integrable
          (fun y => weightedInvGramOnEuclid (I := I) g α i j y *
            D.weakPartial i y *
            weak_partial_ψ j y) μ := by
      intro i j
      have h_factored :
          (fun y => weightedInvGramOnEuclid (I := I) g α i j y *
            D.weakPartial i y *
            weak_partial_ψ j y) =
          (fun y => (weightedInvGramOnEuclid (I := I) g α i j y *
            D.weakPartial i y) *
            weak_partial_ψ j y) := by
        funext y; ring
      rw [h_factored]
      have h := MemLp.integrable_mul (μ := μ) (p := (2 : ℝ≥0∞)) (q := (2 : ℝ≥0∞))
        (hY_ij_lp i j) (hψ_grad_lp j)
      have h_eq :
          ((fun y => weightedInvGramOnEuclid (I := I) g α i j y *
            D.weakPartial i y) *
            (fun y => weak_partial_ψ j y)) =
          (fun y => (weightedInvGramOnEuclid (I := I) g α i j y *
            D.weakPartial i y) *
            weak_partial_ψ j y) := rfl
      rw [h_eq] at h
      exact h
    have h_int_swap_n : ∀ n,
        ∫ y in K_0, (∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
              weightedInvGramOnEuclid (I := I) g α i j y *
                D.weakPartial i y *
                (fderiv ℝ (ψ_seq n) y) (EuclideanSpace.single j 1))
          ∂(volume : Measure EuclN) =
        ∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E),
            ∫ y in K_0,
              weightedInvGramOnEuclid (I := I) g α i j y *
                D.weakPartial i y *
                (fderiv ℝ (ψ_seq n) y) (EuclideanSpace.single j 1)
              ∂(volume : Measure EuclN) := by
      intro n
      simp only [hμ_def] at h_summand_int_n
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum]
        intro j _
        exact h_summand_int_n n i j
      · intro i _
        exact integrable_finsetSum _ (fun j _ => h_summand_int_n n i j)
    have h_int_swap_lim :
        ∫ y in K_0, (∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
              weightedInvGramOnEuclid (I := I) g α i j y *
                D.weakPartial i y *
                weak_partial_ψ j y)
          ∂(volume : Measure EuclN) =
        ∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E),
            ∫ y in K_0,
              weightedInvGramOnEuclid (I := I) g α i j y *
                D.weakPartial i y *
                weak_partial_ψ j y
              ∂(volume : Measure EuclN) := by
      simp only [hμ_def] at h_summand_int_lim
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum]
        intro j _
        exact h_summand_int_lim i j
      · intro i _
        exact integrable_finsetSum _ (fun j _ => h_summand_int_lim i j)
    have h_per_ij_tendsto :
        Tendsto
          (fun n => ∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
              ∫ y in K_0,
                weightedInvGramOnEuclid (I := I) g α i j y *
                  D.weakPartial i y *
                  (fderiv ℝ (ψ_seq n) y) (EuclideanSpace.single j 1)
                ∂(volume : Measure EuclN))
          atTop
          (𝓝 (∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
              ∫ y in K_0,
                weightedInvGramOnEuclid (I := I) g α i j y *
                  D.weakPartial i y *
                  weak_partial_ψ j y
                ∂(volume : Measure EuclN))) := by
      apply tendsto_finsetSum
      intro i _
      apply tendsto_finsetSum
      intro j _
      exact h_lhs_principal_n_converges i j
    have h_eq_n :
        (fun n => ∫ y in K_0,
            (∑ i : Fin (Module.finrank ℝ E),
              ∑ j : Fin (Module.finrank ℝ E),
                weightedInvGramOnEuclid (I := I) g α i j y *
                  D.weakPartial i y *
                  (fderiv ℝ (ψ_seq n) y) (EuclideanSpace.single j 1))
            ∂(volume : Measure EuclN)) =
          (fun n => ∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
              ∫ y in K_0,
                weightedInvGramOnEuclid (I := I) g α i j y *
                  D.weakPartial i y *
                  (fderiv ℝ (ψ_seq n) y) (EuclideanSpace.single j 1)
                ∂(volume : Measure EuclN)) := by
      funext n; exact h_int_swap_n n
    rw [h_eq_n]
    rw [h_int_swap_lim]
    exact h_per_ij_tendsto
  have h_lhs_lower_converges :
      Tendsto
        (fun n => ∫ y in K_0,
          densityOnEuclid (I := I) g α y * D.uChart y * ψ_seq n y
          ∂(volume : Measure EuclN))
        atTop
        (𝓝 (∫ y in K_0,
          densityOnEuclid (I := I) g α y * D.uChart y * ψ y
          ∂(volume : Measure EuclN))) := by
    have h_int_n : ∀ n,
        ∫ y in K_0,
          densityOnEuclid (I := I) g α y * D.uChart y * ψ_seq n y
          ∂(volume : Measure EuclN) =
        ∫ y, (densityOnEuclid (I := I) g α y * D.uChart y) * ψ_seq n y ∂μ := by
      intro n; rfl
    have h_int_lim :
        ∫ y in K_0,
          densityOnEuclid (I := I) g α y * D.uChart y * ψ y
          ∂(volume : Measure EuclN) =
        ∫ y, (densityOnEuclid (I := I) g α y * D.uChart y) * ψ y ∂μ := by
      rfl
    rw [h_int_lim]
    have h_helper :=
      tendsto_setIntegral_mul_of_eLpNorm_tendsto_zero_l2 (μ := μ)
        (Y := fun y => densityOnEuclid (I := I) g α y * D.uChart y)
        (ψ_n := ψ_seq) (ψ := ψ)
        hY_dens_u_lp
        hψ_seq_lp
        hψ_lp
        hψ_seq_l2
    have h_tendsto_match :
        (fun n => ∫ y in K_0,
          densityOnEuclid (I := I) g α y * D.uChart y * ψ_seq n y
          ∂(volume : Measure EuclN)) =
        (fun n => ∫ y, (densityOnEuclid (I := I) g α y * D.uChart y) *
          ψ_seq n y ∂μ) := by
      funext n; exact h_int_n n
    rw [h_tendsto_match]
    exact h_helper
  have h_rhs_converges :
      Tendsto
        (fun n => ∫ y in K_0,
          densityOnEuclid (I := I) g α y * D.fChart y * ψ_seq n y
          ∂(volume : Measure EuclN))
        atTop
        (𝓝 (∫ y in K_0,
          densityOnEuclid (I := I) g α y * D.fChart y * ψ y
          ∂(volume : Measure EuclN))) := by
    have h_int_n : ∀ n,
        ∫ y in K_0,
          densityOnEuclid (I := I) g α y * D.fChart y * ψ_seq n y
          ∂(volume : Measure EuclN) =
        ∫ y, (densityOnEuclid (I := I) g α y * D.fChart y) * ψ_seq n y ∂μ := by
      intro n; rfl
    have h_int_lim :
        ∫ y in K_0,
          densityOnEuclid (I := I) g α y * D.fChart y * ψ y
          ∂(volume : Measure EuclN) =
        ∫ y, (densityOnEuclid (I := I) g α y * D.fChart y) * ψ y ∂μ := by
      rfl
    rw [h_int_lim]
    have h_helper :=
      tendsto_setIntegral_mul_of_eLpNorm_tendsto_zero_l2 (μ := μ)
        (Y := fun y => densityOnEuclid (I := I) g α y * D.fChart y)
        (ψ_n := ψ_seq) (ψ := ψ)
        hY_dens_f_lp
        hψ_seq_lp
        hψ_lp
        hψ_seq_l2
    have h_tendsto_match :
        (fun n => ∫ y in K_0,
          densityOnEuclid (I := I) g α y * D.fChart y * ψ_seq n y
          ∂(volume : Measure EuclN)) =
        (fun n => ∫ y, (densityOnEuclid (I := I) g α y * D.fChart y) *
          ψ_seq n y ∂μ) := by
      funext n; exact h_int_n n
    rw [h_tendsto_match]
    exact h_helper
  have h_lhs_converges :
      Tendsto
        (fun n => (∫ y in K_0,
            (∑ i : Fin (Module.finrank ℝ E),
              ∑ j : Fin (Module.finrank ℝ E),
                weightedInvGramOnEuclid (I := I) g α i j y *
                  D.weakPartial i y *
                  (fderiv ℝ (ψ_seq n) y) (EuclideanSpace.single j 1))
            ∂(volume : Measure EuclN)) +
          ∫ y in K_0,
            densityOnEuclid (I := I) g α y * D.uChart y * ψ_seq n y
            ∂(volume : Measure EuclN))
        atTop
        (𝓝 ((∫ y in K_0,
            (∑ i : Fin (Module.finrank ℝ E),
              ∑ j : Fin (Module.finrank ℝ E),
                weightedInvGramOnEuclid (I := I) g α i j y *
                  D.weakPartial i y *
                  weak_partial_ψ j y)
            ∂(volume : Measure EuclN)) +
          ∫ y in K_0,
            densityOnEuclid (I := I) g α y * D.uChart y * ψ y
            ∂(volume : Measure EuclN))) :=
    h_lhs_principal_converges.add h_lhs_lower_converges
  have h_lhs_eq_rhs_n :
      (fun n => (∫ y in K_0,
          (∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
              weightedInvGramOnEuclid (I := I) g α i j y *
                D.weakPartial i y *
                (fderiv ℝ (ψ_seq n) y) (EuclideanSpace.single j 1))
          ∂(volume : Measure EuclN)) +
        ∫ y in K_0,
          densityOnEuclid (I := I) g α y * D.uChart y * ψ_seq n y
          ∂(volume : Measure EuclN)) =
      (fun n => ∫ y in K_0,
          densityOnEuclid (I := I) g α y * D.fChart y * ψ_seq n y
          ∂(volume : Measure EuclN)) := by
    funext n
    exact h_id_seq n
  rw [h_lhs_eq_rhs_n] at h_lhs_converges
  exact tendsto_nhds_unique h_lhs_converges h_rhs_converges

end ChartBilinearH1Compl
end Laplacian
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Regularity/ChartBilinear/ZeroBoundaryH1.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Nirenberg/SubstitutionIdentity/SubstitutionNonSmoothChartBilinear.lean ======
section



noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal Pointwise

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace SubstitutionNonSmoothChartBilinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Laplacian.ChartLocalLaplacian
open DifferentialGeometry.Analysis.Laplacian.ChartMeasureEquiv
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl
open DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction
open DifferentialGeometry.Analysis.Sobolev.NirenbergTranslatedCutoffDiffQuot

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma nirenbergTestFunction_tsupport_in_thickening
    (k : Fin (Module.finrank ℝ E)) (h : ℝ) {η : EuclN → ℝ}
    {K_0 : Set EuclN} (hη_support_in_K_0 : tsupport η ⊆ K_0)
    (u : EuclN → ℝ) :
    tsupport (nirenbergTestFunction k h η u) ⊆
      Metric.cthickening |h| K_0 := by
  classical
  have h_support := nirenbergTestFunction_tsupport_subset
    (d := Module.finrank ℝ E) (η := η) k h u
  refine h_support.trans ?_
  intro x hx
  rcases hx with hx_in | hx_trans
  · have hx_K_0 : x ∈ K_0 := hη_support_in_K_0 hx_in
    exact Metric.self_subset_cthickening _ hx_K_0
  · have hy_K_0 : x + (-h) • EuclideanSpace.single k 1 ∈ K_0 :=
      hη_support_in_K_0 hx_trans
    have h_dist : dist x (x + (-h) • EuclideanSpace.single k 1) ≤ |h| := by
      have h_norm_eq : dist x (x + (-h) • EuclideanSpace.single k 1) = |h| := by
        rw [dist_eq_norm]
        have h_step : x - (x + (-h) • EuclideanSpace.single k 1) =
            h • EuclideanSpace.single k 1 := by
          rw [sub_add_eq_sub_sub, sub_self, zero_sub, ← neg_smul, neg_neg]
        rw [h_step]
        rw [norm_smul]
        simp [Real.norm_eq_abs]
      rw [h_norm_eq]
    refine Metric.mem_cthickening_of_dist_le _ _ |h| K_0 hy_K_0 ?_
    exact h_dist

omit [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] in
lemma nirenbergTestFunction_tsupport_in_chartTarget
    {α : M}
    (k : Fin (Module.finrank ℝ E)) (h : ℝ) {η : EuclN → ℝ}
    {K_0 : Set EuclN} (hη_support_in_K_0 : tsupport η ⊆ K_0)
    (h_thick :
      Metric.cthickening |h| K_0 ⊆ chartTargetEuclid (I := I) (M := M) α)
    (u : EuclN → ℝ) :
    tsupport (nirenbergTestFunction k h η u) ⊆
      chartTargetEuclid (I := I) (M := M) α :=
  (nirenbergTestFunction_tsupport_in_thickening (E := E) k h hη_support_in_K_0
      u).trans h_thick

omit [NeZero (Module.finrank ℝ E)] in
lemma weightedInvGramOnEuclid_bounded_on_compact
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E))
    {K : Set EuclN} (hK : IsCompact K)
    (hK_in : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, |weightedInvGramOnEuclid (I := I) g α i j y| ≤ C := by
  classical
  by_cases hK_empty : K = ∅
  · refine ⟨0, le_refl _, ?_⟩
    intro y hy
    rw [hK_empty] at hy
    exact absurd hy (Set.notMem_empty y)
  have h_pull : ContinuousOn (weightedInvGramOnEuclid (I := I) g α i j)
      (chartTargetEuclid (I := I) (M := M) α) :=
    (weightedInvGramOnEuclid_contDiffOn (I := I) g α i j).continuousOn
  have h_pull_K : ContinuousOn (weightedInvGramOnEuclid (I := I) g α i j) K :=
    h_pull.mono hK_in
  have h_abs_K : ContinuousOn
      (fun y => |weightedInvGramOnEuclid (I := I) g α i j y|) K :=
    continuous_abs.comp_continuousOn h_pull_K
  have hKne : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hK_empty
  obtain ⟨y_max, _hy_max, h_max_eq⟩ := hK.exists_isMaxOn hKne h_abs_K
  refine ⟨|weightedInvGramOnEuclid (I := I) g α i j y_max|, abs_nonneg _, ?_⟩
  intro y hy
  exact h_max_eq hy

omit [NeZero (Module.finrank ℝ E)] in
lemma densityOnEuclid_bounded_above_on_compact
    (g : SmoothRiemannianMetric I M) (α : M)
    {K : Set EuclN} (hK : IsCompact K)
    (hK_in : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, densityOnEuclid (I := I) g α y ≤ C := by
  classical
  by_cases hK_empty : K = ∅
  · refine ⟨0, le_refl _, ?_⟩
    intro y hy
    rw [hK_empty] at hy
    exact absurd hy (Set.notMem_empty y)
  have h_cont : ContinuousOn (densityOnEuclid (I := I) g α)
      (chartTargetEuclid (I := I) (M := M) α) :=
    (densityOnEuclid_contDiffOn (I := I) g α).continuousOn
  have h_cont_K : ContinuousOn (densityOnEuclid (I := I) g α) K :=
    h_cont.mono hK_in
  have hKne : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hK_empty
  obtain ⟨y_max, hy_max, h_max_eq⟩ := hK.exists_isMaxOn hKne h_cont_K
  set C : ℝ := densityOnEuclid (I := I) g α y_max with hC_def
  have hC_nn : 0 ≤ C :=
    le_of_lt (densityOnEuclid_pos (I := I) g α (hK_in hy_max))
  refine ⟨C, hC_nn, ?_⟩
  intro y hy
  exact h_max_eq hy

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma cthickening_compact_of_compact
    {h : ℝ} {K_0 : Set EuclN} (hK_0_compact : IsCompact K_0) :
    IsCompact (Metric.cthickening |h| K_0) := by
  classical
  have h_bdd : Bornology.IsBounded (Metric.cthickening |h| K_0) :=
    hK_0_compact.isBounded.cthickening
  have h_closed : IsClosed (Metric.cthickening |h| K_0) :=
    Metric.isClosed_cthickening
  exact (Metric.isCompact_iff_isClosed_bounded).mpr ⟨h_closed, h_bdd⟩

omit [NeZero (Module.finrank ℝ E)] in
lemma uChart_memLp_volume_restrict_K_0
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {K_0 : Set EuclN} (hK_0_compact : IsCompact K_0)
    (hK_0_in : K_0 ⊆ chartTargetEuclid (I := I) (M := M) α) :
    MemLp D.uChart 2 ((volume : Measure EuclN).restrict K_0) :=
  memLp_volume_restrict_of_memLp_chartPulledWeightedMeasure (I := I) (M := M)
    (D.u_chart_memLp_weighted) hK_0_compact
    hK_0_compact.isClosed.measurableSet hK_0_in

omit [NeZero (Module.finrank ℝ E)] in
lemma fChart_memLp_volume_restrict_K_0
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {K_0 : Set EuclN} (hK_0_compact : IsCompact K_0)
    (hK_0_in : K_0 ⊆ chartTargetEuclid (I := I) (M := M) α) :
    MemLp D.fChart 2 ((volume : Measure EuclN).restrict K_0) :=
  memLp_volume_restrict_of_memLp_chartPulledWeightedMeasure (I := I) (M := M)
    (D.f_chart_memLp_weighted) hK_0_compact
    hK_0_compact.isClosed.measurableSet hK_0_in

omit [NeZero (Module.finrank ℝ E)] in
lemma weakPartial_memLp_volume_restrict_compact
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    (i : Fin (Module.finrank ℝ E))
    {K : Set EuclN} (hK_compact : IsCompact K)
    (hK_in : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    MemLp (D.weakPartial i) 2 ((volume : Measure EuclN).restrict K) :=
  D.weak_partial_locally_memLp i K hK_compact hK_in

omit [NeZero (Module.finrank ℝ E)] in
lemma weakPartial_memLp_volume_restrict_cthickening
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    (i : Fin (Module.finrank ℝ E))
    {K_0 : Set EuclN} (hK_0_compact : IsCompact K_0)
    {h : ℝ}
    (h_thick :
      Metric.cthickening |h| K_0 ⊆ chartTargetEuclid (I := I) (M := M) α) :
    MemLp (D.weakPartial i) 2
      ((volume : Measure EuclN).restrict (Metric.cthickening |h| K_0)) :=
  D.weak_partial_locally_memLp i (Metric.cthickening |h| K_0)
    (cthickening_compact_of_compact (E := E) hK_0_compact) h_thick

omit [NeZero (Module.finrank ℝ E)] in
lemma weightedInvGramOnEuclid_bounded_on_cthickening
    {g : SmoothRiemannianMetric I M} (α : M)
    (i j : Fin (Module.finrank ℝ E))
    {K_0 : Set EuclN} (hK_0_compact : IsCompact K_0)
    {h : ℝ}
    (h_thick :
      Metric.cthickening |h| K_0 ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ y ∈ Metric.cthickening |h| K_0,
        |weightedInvGramOnEuclid (I := I) g α i j y| ≤ C :=
  weightedInvGramOnEuclid_bounded_on_compact (I := I) (M := M) g α i j
    (cthickening_compact_of_compact (E := E) hK_0_compact) h_thick

omit [NeZero (Module.finrank ℝ E)] in
lemma densityOnEuclid_bounded_above_on_cthickening
    {g : SmoothRiemannianMetric I M} (α : M)
    {K_0 : Set EuclN} (hK_0_compact : IsCompact K_0)
    {h : ℝ}
    (h_thick :
      Metric.cthickening |h| K_0 ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ y ∈ Metric.cthickening |h| K_0, densityOnEuclid (I := I) g α y ≤ C :=
  densityOnEuclid_bounded_above_on_compact (I := I) (M := M) g α
    (cthickening_compact_of_compact (E := E) hK_0_compact) h_thick

omit [NeZero (Module.finrank ℝ E)] in
lemma translate_weightedInvGramOnEuclid_bounded_on_K_0
    {g : SmoothRiemannianMetric I M} (α : M)
    (i j k : Fin (Module.finrank ℝ E))
    {K_0 : Set EuclN} (hK_0_compact : IsCompact K_0)
    {h : ℝ}
    (h_thick :
      Metric.cthickening |h| K_0 ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K_0,
      |DifferentialGeometry.Analysis.Sobolev.translate
        (d := Module.finrank ℝ E) k h
        (fun y => weightedInvGramOnEuclid (I := I) g α i j y) x| ≤ C := by
  classical
  obtain ⟨C, hC_nn, hC_bd⟩ :=
    weightedInvGramOnEuclid_bounded_on_cthickening (I := I) (M := M) α i j
      hK_0_compact h_thick
  refine ⟨C, hC_nn, ?_⟩
  intro x hx_K_0
  have h_shifted_in : x + h • EuclideanSpace.single k 1 ∈
      Metric.cthickening |h| K_0 := by
    refine Metric.mem_cthickening_of_dist_le _ x |h| K_0 hx_K_0 ?_
    have h_norm_eq : dist (x + h • EuclideanSpace.single k 1) x = |h| := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
      simp [Real.norm_eq_abs]
    rw [h_norm_eq]
  have h_translate_eq :
      DifferentialGeometry.Analysis.Sobolev.translate
        (d := Module.finrank ℝ E) k h
        (fun y => weightedInvGramOnEuclid (I := I) g α i j y) x =
      weightedInvGramOnEuclid (I := I) g α i j
        (x + h • EuclideanSpace.single k 1) := rfl
  rw [h_translate_eq]
  exact hC_bd _ h_shifted_in

def principalTermChartBilinear
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    (K_0 : Set EuclN) (η : EuclN → ℝ)
    (k : Fin (Module.finrank ℝ E)) (h : ℝ) : ℝ :=
  ∫ x in K_0,
    ∑ i : Fin (Module.finrank ℝ E),
      ∑ j : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Analysis.Sobolev.translate
          (d := Module.finrank ℝ E) k h
          (fun y => weightedInvGramOnEuclid (I := I) g α i j y) x *
        (η x) ^ 2 *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h (D.weakPartial i) x *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h (D.weakPartial j) x
    ∂(volume : Measure EuclN)

def cross1TermChartBilinear
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    (K_0 : Set EuclN) (η : EuclN → ℝ)
    (k : Fin (Module.finrank ℝ E)) (h : ℝ) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ E),
    ∑ j : Fin (Module.finrank ℝ E),
      ∫ x in K_0,
        2 *
          DifferentialGeometry.Analysis.Sobolev.translate
            (d := Module.finrank ℝ E) k h
            (fun y => weightedInvGramOnEuclid (I := I) g α i j y) x *
          (η x) *
          ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h (D.weakPartial i) x *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h D.uChart x
        ∂(volume : Measure EuclN)

def cross2TermChartBilinear
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    (K_0 : Set EuclN) (η : EuclN → ℝ)
    (k : Fin (Module.finrank ℝ E)) (h : ℝ) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ E),
    ∑ j : Fin (Module.finrank ℝ E),
      ∫ x in K_0,
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h
          (fun y => weightedInvGramOnEuclid (I := I) g α i j y) x *
        (η x) ^ 2 *
        D.weakPartial i x *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h (D.weakPartial j) x
      ∂(volume : Measure EuclN)

def cross3TermChartBilinear
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    (K_0 : Set EuclN) (η : EuclN → ℝ)
    (k : Fin (Module.finrank ℝ E)) (h : ℝ) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ E),
    ∑ j : Fin (Module.finrank ℝ E),
      ∫ x in K_0,
        2 *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h
            (fun y => weightedInvGramOnEuclid (I := I) g α i j y) x *
          (η x) *
          ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
          D.weakPartial i x *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h D.uChart x
        ∂(volume : Measure EuclN)

def cTermChartBilinear
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    (K_0 : Set EuclN) (η : EuclN → ℝ)
    (k : Fin (Module.finrank ℝ E)) (h : ℝ) : ℝ :=
  ∫ x in Metric.cthickening |h| K_0,
    densityOnEuclid (I := I) g α x * D.uChart x *
      nirenbergTestFunction
        (d := Module.finrank ℝ E) k h η D.uChart x
  ∂(volume : Measure EuclN)

def fTermChartBilinear
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    (K_0 : Set EuclN) (η : EuclN → ℝ)
    (k : Fin (Module.finrank ℝ E)) (h : ℝ) : ℝ :=
  ∫ x in Metric.cthickening |h| K_0,
    densityOnEuclid (I := I) g α x * D.fChart x *
      nirenbergTestFunction
        (d := Module.finrank ℝ E) k h η D.uChart x
  ∂(volume : Measure EuclN)

omit [NeZero (Module.finrank ℝ E)] in
lemma substitution_identity_explicit_eq_symbolic
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    (K_0 : Set EuclN) (η : EuclN → ℝ)
    (k : Fin (Module.finrank ℝ E)) (h : ℝ) :
    ((∫ x in K_0,
        ∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Analysis.Sobolev.translate
              (d := Module.finrank ℝ E) k h
              (fun y => weightedInvGramOnEuclid (I := I) g α i j y) x *
            (η x) ^ 2 *
            DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h (D.weakPartial i) x *
            DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h (D.weakPartial j) x
        ∂(volume : Measure EuclN))
      + (∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E),
            ∫ x in K_0,
              2 *
                DifferentialGeometry.Analysis.Sobolev.translate
                  (d := Module.finrank ℝ E) k h
                  (fun y => weightedInvGramOnEuclid (I := I) g α i j y) x *
                (η x) *
                ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
                DifferentialGeometry.Analysis.Sobolev.diffQuot
                  (d := Module.finrank ℝ E) k h (D.weakPartial i) x *
                DifferentialGeometry.Analysis.Sobolev.diffQuot
                  (d := Module.finrank ℝ E) k h D.uChart x
              ∂(volume : Measure EuclN))
      + (∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E),
            ∫ x in K_0,
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h
                (fun y => weightedInvGramOnEuclid (I := I) g α i j y) x *
              (η x) ^ 2 *
              D.weakPartial i x *
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h (D.weakPartial j) x
            ∂(volume : Measure EuclN))
      + (∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E),
            ∫ x in K_0,
              2 *
                DifferentialGeometry.Analysis.Sobolev.diffQuot
                  (d := Module.finrank ℝ E) k h
                  (fun y => weightedInvGramOnEuclid (I := I) g α i j y) x *
                (η x) *
                ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
                D.weakPartial i x *
                DifferentialGeometry.Analysis.Sobolev.diffQuot
                  (d := Module.finrank ℝ E) k h D.uChart x
              ∂(volume : Measure EuclN))
      + (∫ x in Metric.cthickening |h| K_0,
            densityOnEuclid (I := I) g α x * D.fChart x *
              nirenbergTestFunction
                (d := Module.finrank ℝ E) k h η D.uChart x
          ∂(volume : Measure EuclN))) =
    (principalTermChartBilinear (I := I) (M := M) D K_0 η k h
      + cross1TermChartBilinear (I := I) (M := M) D K_0 η k h
      + cross2TermChartBilinear (I := I) (M := M) D K_0 η k h
      + cross3TermChartBilinear (I := I) (M := M) D K_0 η k h
      + fTermChartBilinear (I := I) (M := M) D K_0 η k h) := by
  rfl

omit [NeZero (Module.finrank ℝ E)] in
lemma substitution_identity_RHS_explicit_eq_symbolic
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    (K_0 : Set EuclN) (η : EuclN → ℝ)
    (k : Fin (Module.finrank ℝ E)) (h : ℝ) :
    (∫ x in Metric.cthickening |h| K_0,
        densityOnEuclid (I := I) g α x * D.uChart x *
          nirenbergTestFunction
            (d := Module.finrank ℝ E) k h η D.uChart x
      ∂(volume : Measure EuclN)) =
    cTermChartBilinear (I := I) (M := M) D K_0 η k h := by
  rfl

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma K_0_measurableSet
    {K_0 : Set EuclN} (hK_0_compact : IsCompact K_0) :
    MeasurableSet K_0 :=
  hK_0_compact.isClosed.measurableSet

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma cthickening_measurableSet
    {h : ℝ} {K_0 : Set EuclN} :
    MeasurableSet (Metric.cthickening |h| K_0) :=
  Metric.isClosed_cthickening.measurableSet

omit [NeZero (Module.finrank ℝ E)] in
lemma weakPartial_aestronglyMeasurable_restrict
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    (i : Fin (Module.finrank ℝ E))
    {K : Set EuclN} (hK_compact : IsCompact K)
    (hK_in : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    AEStronglyMeasurable (D.weakPartial i)
      ((volume : Measure EuclN).restrict K) :=
  (weakPartial_memLp_volume_restrict_compact (I := I) (M := M) D i
    hK_compact hK_in).aestronglyMeasurable

omit [NeZero (Module.finrank ℝ E)] in
lemma uChart_aestronglyMeasurable_restrict_K_0
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {K_0 : Set EuclN} (hK_0_compact : IsCompact K_0)
    (hK_0_in : K_0 ⊆ chartTargetEuclid (I := I) (M := M) α) :
    AEStronglyMeasurable D.uChart ((volume : Measure EuclN).restrict K_0) :=
  (uChart_memLp_volume_restrict_K_0 (I := I) (M := M) D
    hK_0_compact hK_0_in).aestronglyMeasurable

omit [NeZero (Module.finrank ℝ E)] in
lemma fChart_aestronglyMeasurable_restrict_K_0
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {K_0 : Set EuclN} (hK_0_compact : IsCompact K_0)
    (hK_0_in : K_0 ⊆ chartTargetEuclid (I := I) (M := M) α) :
    AEStronglyMeasurable D.fChart ((volume : Measure EuclN).restrict K_0) :=
  (fChart_memLp_volume_restrict_K_0 (I := I) (M := M) D
    hK_0_compact hK_0_in).aestronglyMeasurable

omit [NeZero (Module.finrank ℝ E)] in
lemma densityOnEuclid_continuousOn_chartTarget
    (g : SmoothRiemannianMetric I M) (α : M) :
    ContinuousOn (densityOnEuclid (I := I) g α)
      (chartTargetEuclid (I := I) (M := M) α) :=
  (densityOnEuclid_contDiffOn (I := I) g α).continuousOn

omit [NeZero (Module.finrank ℝ E)] in
lemma weightedInvGramOnEuclid_continuousOn_chartTarget
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E)) :
    ContinuousOn (weightedInvGramOnEuclid (I := I) g α i j)
      (chartTargetEuclid (I := I) (M := M) α) :=
  (weightedInvGramOnEuclid_contDiffOn (I := I) g α i j).continuousOn

omit [NeZero (Module.finrank ℝ E)] in
lemma densityOnEuclid_continuousOn_K_0
    (g : SmoothRiemannianMetric I M) (α : M)
    {K_0 : Set EuclN} (hK_0_in : K_0 ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ContinuousOn (densityOnEuclid (I := I) g α) K_0 :=
  (densityOnEuclid_continuousOn_chartTarget (I := I) g α).mono hK_0_in

omit [NeZero (Module.finrank ℝ E)] in
lemma weightedInvGramOnEuclid_continuousOn_K_0
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E))
    {K_0 : Set EuclN} (hK_0_in : K_0 ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ContinuousOn (weightedInvGramOnEuclid (I := I) g α i j) K_0 :=
  (weightedInvGramOnEuclid_continuousOn_chartTarget (I := I) g α i j).mono hK_0_in

omit [NeZero (Module.finrank ℝ E)] in
lemma densityOnEuclid_aestronglyMeasurable_K_0
    (g : SmoothRiemannianMetric I M) (α : M)
    {K_0 : Set EuclN} (hK_0_compact : IsCompact K_0)
    (hK_0_in : K_0 ⊆ chartTargetEuclid (I := I) (M := M) α) :
    AEStronglyMeasurable (densityOnEuclid (I := I) g α)
      ((volume : Measure EuclN).restrict K_0) :=
  (densityOnEuclid_continuousOn_K_0 (I := I) g α hK_0_in).aestronglyMeasurable
    (K_0_measurableSet (E := E) hK_0_compact)

omit [NeZero (Module.finrank ℝ E)] in
lemma weightedInvGramOnEuclid_aestronglyMeasurable_K_0
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E))
    {K_0 : Set EuclN} (hK_0_compact : IsCompact K_0)
    (hK_0_in : K_0 ⊆ chartTargetEuclid (I := I) (M := M) α) :
    AEStronglyMeasurable (weightedInvGramOnEuclid (I := I) g α i j)
      ((volume : Measure EuclN).restrict K_0) :=
  (weightedInvGramOnEuclid_continuousOn_K_0 (I := I) g α i j hK_0_in).aestronglyMeasurable
    (K_0_measurableSet (E := E) hK_0_compact)

omit [NeZero (Module.finrank ℝ E)] in
lemma hasCompactSupport_nirenbergTestFunction_uChart
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    (k : Fin (Module.finrank ℝ E)) (h : ℝ)
    {η : EuclN → ℝ} (hη_cs : HasCompactSupport η) :
    HasCompactSupport (nirenbergTestFunction
      (d := Module.finrank ℝ E) k h η D.uChart) :=
  hasCompactSupport_nirenbergTestFunction
    (d := Module.finrank ℝ E) hη_cs k h

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma cthickening_K_0_isCompact
    {K_0 : Set EuclN} (hK_0_compact : IsCompact K_0) {h : ℝ} :
    IsCompact (Metric.cthickening |h| K_0) := by
  classical
  have h_bdd : Bornology.IsBounded (Metric.cthickening |h| K_0) :=
    hK_0_compact.isBounded.cthickening
  have h_closed : IsClosed (Metric.cthickening |h| K_0) :=
    Metric.isClosed_cthickening
  exact (Metric.isCompact_iff_isClosed_bounded).mpr ⟨h_closed, h_bdd⟩


omit [NeZero (Module.finrank ℝ E)] in
lemma nirenbergTestFunction_zero_h_uChart
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    (k : Fin (Module.finrank ℝ E)) (η : EuclN → ℝ) :
    nirenbergTestFunction (d := Module.finrank ℝ E) k 0 η D.uChart = 0 :=
  nirenbergTestFunction_zero_h (d := Module.finrank ℝ E) k η D.uChart

omit [NeZero (Module.finrank ℝ E)] in
lemma diffQuot_zero_h_uChart
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    (k : Fin (Module.finrank ℝ E)) :
    DifferentialGeometry.Analysis.Sobolev.diffQuot
      (d := Module.finrank ℝ E) k 0 D.uChart = 0 := by
  funext x
  simp [DifferentialGeometry.Analysis.Sobolev.diffQuot]

def chartBilinearLHS
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    (K_0 : Set EuclN) (η : EuclN → ℝ)
    (k : Fin (Module.finrank ℝ E)) (h : ℝ) : ℝ :=
  principalTermChartBilinear (I := I) (M := M) D K_0 η k h
    + cross1TermChartBilinear (I := I) (M := M) D K_0 η k h
    + cross2TermChartBilinear (I := I) (M := M) D K_0 η k h
    + cross3TermChartBilinear (I := I) (M := M) D K_0 η k h
    + fTermChartBilinear (I := I) (M := M) D K_0 η k h

def chartBilinearRHS
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    (K_0 : Set EuclN) (η : EuclN → ℝ)
    (k : Fin (Module.finrank ℝ E)) (h : ℝ) : ℝ :=
  cTermChartBilinear (I := I) (M := M) D K_0 η k h

omit [NeZero (Module.finrank ℝ E)] in
lemma nirenbergTestFunction_smooth_admissible
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    (hu_chart_smooth : ContDiff ℝ (⊤ : ℕ∞) D.uChart)
    {K_0 : Set EuclN}
    {η : EuclN → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_support : HasCompactSupport η)
    (hη_support_in_K_0 : tsupport η ⊆ K_0)
    (k : Fin (Module.finrank ℝ E))
    (h : ℝ)
    (h_thick : Metric.cthickening |h| K_0 ⊆
      chartTargetEuclid (I := I) (M := M) α) :
    ContDiff ℝ (⊤ : ℕ∞) (nirenbergTestFunction
      (d := Module.finrank ℝ E) k h η D.uChart) ∧
    HasCompactSupport (nirenbergTestFunction
      (d := Module.finrank ℝ E) k h η D.uChart) ∧
    tsupport (nirenbergTestFunction
      (d := Module.finrank ℝ E) k h η D.uChart) ⊆
        chartTargetEuclid (I := I) (M := M) α := by
  refine ⟨?_, ?_, ?_⟩
  · by_cases hh : h = 0
    · subst h
      rw [nirenbergTestFunction_zero_h]
      exact contDiff_const
    · exact NirenbergTestFunction.contDiff_nirenbergTestFunction
        (d := Module.finrank ℝ E) hη hu_chart_smooth k hh
  · exact hasCompactSupport_nirenbergTestFunction
      (d := Module.finrank ℝ E) hη_support k h
  · exact nirenbergTestFunction_tsupport_in_chartTarget (E := E) (I := I) (M := M)
      (α := α) k h hη_support_in_K_0 h_thick D.uChart

omit [NeZero (Module.finrank ℝ E)] in
lemma variational_identity_at_nirenbergTestFunction_smooth_uChart
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    (hu_chart_smooth : ContDiff ℝ (⊤ : ℕ∞) D.uChart)
    {K_0 : Set EuclN}
    {η : EuclN → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_support : HasCompactSupport η)
    (hη_support_in_K_0 : tsupport η ⊆ K_0)
    (k : Fin (Module.finrank ℝ E)) (h : ℝ)
    (h_thick : Metric.cthickening |h| K_0 ⊆
      chartTargetEuclid (I := I) (M := M) α) :
    (∫ y in chartTargetEuclid (I := I) (M := M) α,
        (∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E),
            weightedInvGramOnEuclid (I := I) g α i j y *
              D.weakPartial i y *
              (fderiv ℝ (nirenbergTestFunction
                (d := Module.finrank ℝ E) k h η D.uChart) y)
                (EuclideanSpace.single j 1))
        ∂(volume : Measure EuclN)) +
    (∫ y in chartTargetEuclid (I := I) (M := M) α,
        densityOnEuclid (I := I) g α y * D.uChart y *
          nirenbergTestFunction
            (d := Module.finrank ℝ E) k h η D.uChart y
        ∂(volume : Measure EuclN)) =
    ∫ y in chartTargetEuclid (I := I) (M := M) α,
        densityOnEuclid (I := I) g α y * D.fChart y *
          nirenbergTestFunction
            (d := Module.finrank ℝ E) k h η D.uChart y
        ∂(volume : Measure EuclN) := by
  obtain ⟨h_v_smooth, h_v_support, h_v_tsupp⟩ :=
    nirenbergTestFunction_smooth_admissible (I := I) (M := M) (α := α)
      D hu_chart_smooth hη hη_support hη_support_in_K_0 k h h_thick
  exact D.variational_identity (nirenbergTestFunction
    (d := Module.finrank ℝ E) k h η D.uChart) h_v_smooth h_v_support h_v_tsupp

omit [NeZero (Module.finrank ℝ E)] in
lemma smooth_uChart_variational_lhs_identity
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    (hu_chart_smooth : ContDiff ℝ (⊤ : ℕ∞) D.uChart)
    {K_0 : Set EuclN}
    {η : EuclN → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_support : HasCompactSupport η)
    (hη_support_in_K_0 : tsupport η ⊆ K_0)
    (k : Fin (Module.finrank ℝ E)) (h : ℝ)
    (h_thick : Metric.cthickening |h| K_0 ⊆
      chartTargetEuclid (I := I) (M := M) α) :
    (∫ y in chartTargetEuclid (I := I) (M := M) α,
        (∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E),
            weightedInvGramOnEuclid (I := I) g α i j y *
              D.weakPartial i y *
              (fderiv ℝ (nirenbergTestFunction
                (d := Module.finrank ℝ E) k h η D.uChart) y)
                (EuclideanSpace.single j 1))
        ∂(volume : Measure EuclN)) =
    ∫ y in chartTargetEuclid (I := I) (M := M) α,
        densityOnEuclid (I := I) g α y * D.fChart y *
          nirenbergTestFunction
            (d := Module.finrank ℝ E) k h η D.uChart y
        ∂(volume : Measure EuclN) -
    ∫ y in chartTargetEuclid (I := I) (M := M) α,
        densityOnEuclid (I := I) g α y * D.uChart y *
          nirenbergTestFunction
            (d := Module.finrank ℝ E) k h η D.uChart y
        ∂(volume : Measure EuclN) := by
  have h_var := variational_identity_at_nirenbergTestFunction_smooth_uChart
    (I := I) (M := M) (α := α) D hu_chart_smooth hη hη_support
    hη_support_in_K_0 k h h_thick
  linarith

omit [NeZero (Module.finrank ℝ E)] in
lemma nirenbergTestFunction_eq_diffQuot_neg_h
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    (k : Fin (Module.finrank ℝ E)) (h : ℝ) (η : EuclN → ℝ) :
    nirenbergTestFunction (d := Module.finrank ℝ E) k h η D.uChart =
    DifferentialGeometry.Analysis.Sobolev.diffQuot
      (d := Module.finrank ℝ E) k (-h)
      (fun y => (η y)^2 * DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h D.uChart y) := rfl



end SubstitutionNonSmoothChartBilinear
end Sobolev
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Nirenberg/SubstitutionIdentity/SubstitutionNonSmoothChartBilinear.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Nirenberg/ChartBilinearDischarge/SubstitutionSmoothApprox.lean ======
section



noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal Pointwise

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace SubstitutionDischargeSmoothApprox

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Laplacian.ChartLocalLaplacian
open DifferentialGeometry.Analysis.Laplacian.ChartMeasureEquiv
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl
open DifferentialGeometry.Analysis.Sobolev.NirenbergTranslatedCutoffDiffQuot
open DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))


omit [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] in
theorem exists_chart_target_cutoff
    [I.Boundaryless]
    {α : M}
    {K_0 : Set EuclN} (hK_0_compact : IsCompact K_0)
    {h : ℝ}
    (h_thick :
      Metric.cthickening |h| K_0 ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ∃ χ : EuclN → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
      (∀ x, 0 ≤ χ x) ∧ (∀ x, χ x ≤ 1) ∧
      (∀ x ∈ Metric.cthickening |h| K_0, χ x = 1) ∧
      tsupport χ ⊆ chartTargetEuclid (I := I) (M := M) α := by
  classical
  have h_cthick_compact : IsCompact (Metric.cthickening |h| K_0) := by
    have h_bdd : Bornology.IsBounded (Metric.cthickening |h| K_0) :=
      hK_0_compact.isBounded.cthickening
    have h_closed : IsClosed (Metric.cthickening |h| K_0) :=
      Metric.isClosed_cthickening
    exact (Metric.isCompact_iff_isClosed_bounded).mpr ⟨h_closed, h_bdd⟩
  have h_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  obtain ⟨δ, χ, hδ_pos, _hδΩ, hχ_smooth, hχ_compact, hχ_range, hχ_one,
    hχ_support⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.exists_smooth_cutoff_with_neighborhood
      (d := Module.finrank ℝ E) h_cthick_compact h_open h_thick
  refine ⟨χ, hχ_smooth, hχ_compact, ?_, ?_, ?_, hχ_support⟩
  · intro x
    have hx_range : χ x ∈ Set.range χ := Set.mem_range_self x
    have h_in_Icc : χ x ∈ Set.Icc (0 : ℝ) 1 := hχ_range hx_range
    exact h_in_Icc.1
  · intro x
    have hx_range : χ x ∈ Set.range χ := Set.mem_range_self x
    have h_in_Icc : χ x ∈ Set.Icc (0 : ℝ) 1 := hχ_range hx_range
    exact h_in_Icc.2
  · intro x hx
    apply hχ_one
    exact Metric.self_subset_cthickening _ hx

omit [NeZero (Module.finrank ℝ E)] in
lemma cutoff_uChart_memLp_two_univ
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {χ : EuclN → ℝ} (hχ_smooth : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχ_cs : HasCompactSupport χ)
    (hχ_support_in : tsupport χ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    MemLp (fun x => χ x * D.uChart x) 2 (volume : Measure EuclN) := by
  classical
  have hχ_cont : Continuous χ := hχ_smooth.continuous
  have hχ_abs_cont : Continuous (fun x => |χ x|) := hχ_cont.abs
  obtain ⟨M_χ, hM_χ_nn, hM_χ_bd⟩ : ∃ M_χ : ℝ, 0 ≤ M_χ ∧ ∀ x, |χ x| ≤ M_χ := by
    by_cases hSupport_empty : (tsupport χ).Nonempty
    · obtain ⟨xMax, hxMax_in, hxMax_max⟩ :=
        hχ_cs.exists_isMaxOn hSupport_empty hχ_abs_cont.continuousOn
      refine ⟨|χ xMax|, abs_nonneg _, ?_⟩
      intro x
      by_cases hx : x ∈ tsupport χ
      · exact hxMax_max hx
      · have hχx : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
        rw [hχx, abs_zero]
        exact abs_nonneg _
    · refine ⟨0, le_refl _, ?_⟩
      intro x
      by_cases hx : x ∈ tsupport χ
      · exact absurd ⟨x, hx⟩ hSupport_empty
      · have hχx : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
        rw [hχx, abs_zero]
  have h_support_compact : IsCompact (tsupport χ) := hχ_cs
  have h_support_meas : MeasurableSet (tsupport χ) := (isClosed_tsupport χ).measurableSet
  have hu_l2_support : MemLp D.uChart 2
      ((volume : Measure EuclN).restrict (tsupport χ)) :=
    memLp_volume_restrict_of_memLp_chartPulledWeightedMeasure (I := I) (M := M)
      D.u_chart_memLp_weighted h_support_compact h_support_meas hχ_support_in
  have h_u_aesm_restrict : AEStronglyMeasurable D.uChart
      ((volume : Measure EuclN).restrict (tsupport χ)) :=
    hu_l2_support.aestronglyMeasurable
  have h_pt_le : ∀ᵐ x ∂((volume : Measure EuclN).restrict (tsupport χ)),
      ‖χ x * D.uChart x‖ ≤ ‖M_χ * D.uChart x‖ := by
    refine Filter.Eventually.of_forall ?_
    intro x
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg hM_χ_nn]
    exact mul_le_mul_of_nonneg_right (hM_χ_bd x) (abs_nonneg _)
  have h_prod_aesm_restrict : AEStronglyMeasurable (fun x => χ x * D.uChart x)
      ((volume : Measure EuclN).restrict (tsupport χ)) :=
    hχ_cont.aestronglyMeasurable.restrict.mul h_u_aesm_restrict
  have h_restrict_lp : MemLp (fun x => χ x * D.uChart x) 2
      ((volume : Measure EuclN).restrict (tsupport χ)) :=
    MemLp.mono (hu_l2_support.const_mul M_χ) h_prod_aesm_restrict h_pt_le
  have h_indicator_eq : (tsupport χ).indicator (fun x => χ x * D.uChart x) =
      (fun x => χ x * D.uChart x) := by
    funext x
    by_cases hx : x ∈ tsupport χ
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      have hχx : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
      rw [hχx, zero_mul]
  have h_indicator_lp :
      MemLp ((tsupport χ).indicator (fun x => χ x * D.uChart x)) 2
        (volume : Measure EuclN) :=
    (MeasureTheory.memLp_indicator_iff_restrict h_support_meas.nullMeasurableSet).mpr h_restrict_lp
  rw [h_indicator_eq] at h_indicator_lp
  exact h_indicator_lp

omit [NeZero (Module.finrank ℝ E)] in
lemma cutoff_uChart_partial_memLp_two_univ
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {χ : EuclN → ℝ} (hχ_smooth : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχ_cs : HasCompactSupport χ)
    (hχ_support_in : tsupport χ ⊆ chartTargetEuclid (I := I) (M := M) α)
    (i : Fin (Module.finrank ℝ E)) :
    MemLp (fun x =>
        (fderiv ℝ χ x) (EuclideanSpace.single i 1) * D.uChart x +
        χ x * D.weakPartial i x) 2 (volume : Measure EuclN) := by
  classical
  have h_top_ne_zero : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by decide
  have hχ_partial_cont : Continuous
      (fun x => (fderiv ℝ χ x) (EuclideanSpace.single i 1)) :=
    (hχ_smooth.continuous_fderiv h_top_ne_zero).clm_apply continuous_const
  have h_support_compact : IsCompact (tsupport χ) := hχ_cs
  have h_support_meas : MeasurableSet (tsupport χ) := (isClosed_tsupport χ).measurableSet
  have hχ_cont : Continuous χ := hχ_smooth.continuous
  have hχ_abs_cont : Continuous (fun x => |χ x|) := hχ_cont.abs
  obtain ⟨M_χ, hM_χ_nn, hM_χ_bd⟩ : ∃ M_χ : ℝ, 0 ≤ M_χ ∧ ∀ x, |χ x| ≤ M_χ := by
    by_cases hSupport_empty : (tsupport χ).Nonempty
    · obtain ⟨xMax, _hxMax_in, hxMax_max⟩ :=
        hχ_cs.exists_isMaxOn hSupport_empty hχ_abs_cont.continuousOn
      refine ⟨|χ xMax|, abs_nonneg _, ?_⟩
      intro x
      by_cases hx : x ∈ tsupport χ
      · exact hxMax_max hx
      · have hχx : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
        rw [hχx, abs_zero]
        exact abs_nonneg _
    · refine ⟨0, le_refl _, ?_⟩
      intro x
      by_cases hx : x ∈ tsupport χ
      · exact absurd ⟨x, hx⟩ hSupport_empty
      · have hχx : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
        rw [hχx, abs_zero]
  have h_partial_χ_support : HasCompactSupport
      (fun x => (fderiv ℝ χ x) (EuclideanSpace.single i 1)) :=
    hχ_cs.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)
  have h_partial_χ_support_subset : tsupport
      (fun x => (fderiv ℝ χ x) (EuclideanSpace.single i 1)) ⊆ tsupport χ :=
    tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)
  obtain ⟨M_dχ, hM_dχ_nn, hM_dχ_bd⟩ : ∃ M_dχ : ℝ, 0 ≤ M_dχ ∧
      ∀ x, |(fderiv ℝ χ x) (EuclideanSpace.single i 1)| ≤ M_dχ := by
    by_cases hSupport_empty :
        (tsupport (fun x => (fderiv ℝ χ x) (EuclideanSpace.single i 1))).Nonempty
    · obtain ⟨xMax, _hxMax_in, hxMax_max⟩ :=
        h_partial_χ_support.exists_isMaxOn hSupport_empty
          (hχ_partial_cont.abs.continuousOn)
      refine ⟨|(fderiv ℝ χ xMax) (EuclideanSpace.single i 1)|,
        abs_nonneg _, ?_⟩
      intro x
      by_cases hx : x ∈ tsupport
          (fun x => (fderiv ℝ χ x) (EuclideanSpace.single i 1))
      · exact hxMax_max hx
      · have hdχx :
            (fun y : EuclN => (fderiv ℝ χ y) (EuclideanSpace.single i 1)) x = 0 :=
          image_eq_zero_of_notMem_tsupport
            (f := fun y : EuclN => (fderiv ℝ χ y) (EuclideanSpace.single i 1))
            hx
        rw [show (fderiv ℝ χ x) (EuclideanSpace.single i 1) = 0 from hdχx,
          abs_zero]
        exact abs_nonneg _
    · refine ⟨0, le_refl _, ?_⟩
      intro x
      by_cases hx : x ∈ tsupport
          (fun x => (fderiv ℝ χ x) (EuclideanSpace.single i 1))
      · exact absurd ⟨x, hx⟩ hSupport_empty
      · have hdχx :
            (fun y : EuclN => (fderiv ℝ χ y) (EuclideanSpace.single i 1)) x = 0 :=
          image_eq_zero_of_notMem_tsupport
            (f := fun y : EuclN => (fderiv ℝ χ y) (EuclideanSpace.single i 1))
            hx
        rw [show (fderiv ℝ χ x) (EuclideanSpace.single i 1) = 0 from hdχx,
          abs_zero]
  have hu_l2_support : MemLp D.uChart 2
      ((volume : Measure EuclN).restrict (tsupport χ)) :=
    memLp_volume_restrict_of_memLp_chartPulledWeightedMeasure (I := I) (M := M)
      D.u_chart_memLp_weighted h_support_compact h_support_meas hχ_support_in
  have hwp_l2_support : MemLp (D.weakPartial i) 2
      ((volume : Measure EuclN).restrict (tsupport χ)) :=
    D.weak_partial_locally_memLp i (tsupport χ) h_support_compact hχ_support_in
  have h_dχ_aesm_restrict : AEStronglyMeasurable
      (fun x => (fderiv ℝ χ x) (EuclideanSpace.single i 1))
      ((volume : Measure EuclN).restrict (tsupport χ)) :=
    hχ_partial_cont.aestronglyMeasurable.restrict
  have h_χ_aesm_restrict : AEStronglyMeasurable χ
      ((volume : Measure EuclN).restrict (tsupport χ)) :=
    hχ_cont.aestronglyMeasurable.restrict
  have h_term1_aesm_restrict : AEStronglyMeasurable
      (fun x => (fderiv ℝ χ x) (EuclideanSpace.single i 1) * D.uChart x)
      ((volume : Measure EuclN).restrict (tsupport χ)) :=
    h_dχ_aesm_restrict.mul hu_l2_support.aestronglyMeasurable
  have h_term2_aesm_restrict : AEStronglyMeasurable
      (fun x => χ x * D.weakPartial i x)
      ((volume : Measure EuclN).restrict (tsupport χ)) :=
    h_χ_aesm_restrict.mul hwp_l2_support.aestronglyMeasurable
  have h_pt_le_1 : ∀ᵐ x ∂((volume : Measure EuclN).restrict (tsupport χ)),
      ‖(fderiv ℝ χ x) (EuclideanSpace.single i 1) * D.uChart x‖ ≤
        ‖M_dχ * D.uChart x‖ := by
    refine Filter.Eventually.of_forall ?_
    intro x
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg hM_dχ_nn]
    exact mul_le_mul_of_nonneg_right (hM_dχ_bd x) (abs_nonneg _)
  have h_term1_lp : MemLp
      (fun x => (fderiv ℝ χ x) (EuclideanSpace.single i 1) * D.uChart x) 2
      ((volume : Measure EuclN).restrict (tsupport χ)) :=
    MemLp.mono (hu_l2_support.const_mul M_dχ) h_term1_aesm_restrict h_pt_le_1
  have h_pt_le_2 : ∀ᵐ x ∂((volume : Measure EuclN).restrict (tsupport χ)),
      ‖χ x * D.weakPartial i x‖ ≤ ‖M_χ * D.weakPartial i x‖ := by
    refine Filter.Eventually.of_forall ?_
    intro x
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg hM_χ_nn]
    exact mul_le_mul_of_nonneg_right (hM_χ_bd x) (abs_nonneg _)
  have h_term2_lp : MemLp
      (fun x => χ x * D.weakPartial i x) 2
      ((volume : Measure EuclN).restrict (tsupport χ)) :=
    MemLp.mono (hwp_l2_support.const_mul M_χ) h_term2_aesm_restrict h_pt_le_2
  have h_sum_lp : MemLp (fun x =>
      (fderiv ℝ χ x) (EuclideanSpace.single i 1) * D.uChart x +
      χ x * D.weakPartial i x) 2
      ((volume : Measure EuclN).restrict (tsupport χ)) :=
    h_term1_lp.add h_term2_lp
  have h_indicator_eq : (tsupport χ).indicator
      (fun x => (fderiv ℝ χ x) (EuclideanSpace.single i 1) * D.uChart x +
        χ x * D.weakPartial i x) =
      (fun x => (fderiv ℝ χ x) (EuclideanSpace.single i 1) * D.uChart x +
        χ x * D.weakPartial i x) := by
    funext x
    by_cases hx : x ∈ tsupport χ
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      have hχx : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
      have hx_notin :
          x ∉ tsupport (fun y : EuclN =>
            (fderiv ℝ χ y) (EuclideanSpace.single i 1)) :=
        fun h => hx (h_partial_χ_support_subset h)
      have hdχx :
          (fun y : EuclN => (fderiv ℝ χ y) (EuclideanSpace.single i 1)) x = 0 :=
        image_eq_zero_of_notMem_tsupport
          (f := fun y : EuclN => (fderiv ℝ χ y) (EuclideanSpace.single i 1))
          hx_notin
      rw [hχx,
        show (fderiv ℝ χ x) (EuclideanSpace.single i 1) = 0 from hdχx,
        zero_mul, zero_mul, add_zero]
  have h_indicator_lp :
      MemLp ((tsupport χ).indicator (fun x =>
          (fderiv ℝ χ x) (EuclideanSpace.single i 1) * D.uChart x +
          χ x * D.weakPartial i x)) 2 (volume : Measure EuclN) :=
    (MeasureTheory.memLp_indicator_iff_restrict h_support_meas.nullMeasurableSet).mpr h_sum_lp
  rw [h_indicator_eq] at h_indicator_lp
  exact h_indicator_lp

omit [NeZero (Module.finrank ℝ E)] in
lemma cutoff_uChart_hasWeakPartialDeriv_univ
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {χ : EuclN → ℝ} (hχ_smooth : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχ_cs : HasCompactSupport χ)
    (hχ_support_in : tsupport χ ⊆ chartTargetEuclid (I := I) (M := M) α)
    (i : Fin (Module.finrank ℝ E)) :
    DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) i
      (fun x => (fderiv ℝ χ x) (EuclideanSpace.single i 1) * D.uChart x +
        χ x * D.weakPartial i x)
      (fun x => χ x * D.uChart x) Set.univ := by
  classical
  intro ψ hψ_smooth hψ_support _hψ_sub
  set ei : EuclN := EuclideanSpace.single i (1 : ℝ) with hei_def
  have h_chart_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  have h_chart_meas : MeasurableSet (chartTargetEuclid (I := I) (M := M) α) :=
    h_chart_open.measurableSet
  have hχψ_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun x => χ x * ψ x) :=
    hχ_smooth.mul hψ_smooth
  have hχψ_cs : HasCompactSupport (fun x => χ x * ψ x) :=
    hχ_cs.mul_right
  have hχψ_support_in_χ : tsupport (fun x => χ x * ψ x) ⊆ tsupport χ :=
    tsupport_smul_subset_left χ ψ
  have hχψ_support : tsupport (fun x => χ x * ψ x) ⊆
      chartTargetEuclid (I := I) (M := M) α :=
    hχψ_support_in_χ.trans hχ_support_in
  have h_ibp_chart :=
    D.weak_partial_isWeakPartial i (fun y => χ y * ψ y)
      hχψ_smooth hχψ_cs hχψ_support
  have hχ_diff : Differentiable ℝ χ := hχ_smooth.differentiable (by simp)
  have hψ_diff : Differentiable ℝ ψ := hψ_smooth.differentiable (by simp)
  have h_fderiv_prod : ∀ x : EuclN,
      (fderiv ℝ (fun y => χ y * ψ y) x) ei =
        χ x * (fderiv ℝ ψ x) ei + ψ x * (fderiv ℝ χ x) ei := by
    intro x
    rw [fderiv_fun_mul (hχ_diff.differentiableAt) (hψ_diff.differentiableAt)]
    simp [add_apply, smul_apply,
      smul_eq_mul]
  have hχ_cont : Continuous χ := hχ_smooth.continuous
  have hψ_cont : Continuous ψ := hψ_smooth.continuous
  have h_top_ne_zero : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by decide
  have h_dχ_cont : Continuous (fun y : EuclN => (fderiv ℝ χ y) ei) :=
    (hχ_smooth.continuous_fderiv h_top_ne_zero).clm_apply continuous_const
  have h_dψ_cont : Continuous (fun y : EuclN => (fderiv ℝ ψ y) ei) :=
    (hψ_smooth.continuous_fderiv h_top_ne_zero).clm_apply continuous_const
  set G : EuclN → ℝ := fun x =>
    (fderiv ℝ χ x) ei * D.uChart x + χ x * D.weakPartial i x with hG_def
  have h_LHS_eq :
      ∫ x in (Set.univ : Set EuclN), χ x * D.uChart x * (fderiv ℝ ψ x) ei =
      ∫ x in chartTargetEuclid (I := I) (M := M) α,
        χ x * D.uChart x * (fderiv ℝ ψ x) ei := by
    rw [setIntegral_univ]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := chartTargetEuclid (I := I) (M := M) α)
      (f := fun x => χ x * D.uChart x * (fderiv ℝ ψ x) ei)
      (fun x hx => ?_)).symm
    have hx_notin_χ : x ∉ tsupport χ := fun h => hx (hχ_support_in h)
    have hχx : χ x = 0 := image_eq_zero_of_notMem_tsupport hx_notin_χ
    change χ x * D.uChart x * (fderiv ℝ ψ x) ei = 0
    simp [hχx]
  have h_RHS_eq :
      ∫ x in (Set.univ : Set EuclN), G x * ψ x =
      ∫ x in chartTargetEuclid (I := I) (M := M) α, G x * ψ x := by
    rw [setIntegral_univ]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := chartTargetEuclid (I := I) (M := M) α)
      (f := fun x => G x * ψ x) (fun x hx => ?_)).symm
    have hx_notin_χ : x ∉ tsupport χ := fun h => hx (hχ_support_in h)
    have hχx : χ x = 0 := image_eq_zero_of_notMem_tsupport hx_notin_χ
    have h_partial_χ_support_subset :
        tsupport (fun y : EuclN => (fderiv ℝ χ y) ei) ⊆ tsupport χ := by
      rw [hei_def]
      exact tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)
    have hx_notin_dχ : x ∉ tsupport (fun y : EuclN => (fderiv ℝ χ y) ei) :=
      fun h => hx_notin_χ (h_partial_χ_support_subset h)
    have hdχx :
        (fun y : EuclN => (fderiv ℝ χ y) ei) x = 0 :=
      image_eq_zero_of_notMem_tsupport
        (f := fun y : EuclN => (fderiv ℝ χ y) ei) hx_notin_dχ
    have hdχx' : (fderiv ℝ χ x) ei = 0 := hdχx
    simp [hG_def, hχx, hdχx']
  change ∫ x in (Set.univ : Set EuclN), χ x * D.uChart x * (fderiv ℝ ψ x) ei =
      -∫ x in (Set.univ : Set EuclN), G x * ψ x
  rw [h_LHS_eq, h_RHS_eq]
  have h_support_compact : IsCompact (tsupport χ) := hχ_cs
  have h_support_meas : MeasurableSet (tsupport χ) :=
    (isClosed_tsupport χ).measurableSet
  have hu_l2_support : MemLp D.uChart 2
      ((volume : Measure EuclN).restrict (tsupport χ)) :=
    memLp_volume_restrict_of_memLp_chartPulledWeightedMeasure (I := I) (M := M)
      D.u_chart_memLp_weighted h_support_compact h_support_meas hχ_support_in
  have hwp_l2_support : MemLp (D.weakPartial i) 2
      ((volume : Measure EuclN).restrict (tsupport χ)) :=
    D.weak_partial_locally_memLp i (tsupport χ) h_support_compact hχ_support_in
  have h_finite_meas_fact :
      Fact ((volume : Measure EuclN) (tsupport χ) < (⊤ : ℝ≥0∞)) :=
    Fact.mk h_support_compact.measure_lt_top
  have h_restrict_finite : IsFiniteMeasure
      ((volume : Measure EuclN).restrict (tsupport χ)) :=
    Restrict.isFiniteMeasure (volume : Measure EuclN)
  have hu_l1_support : Integrable D.uChart
      ((volume : Measure EuclN).restrict (tsupport χ)) :=
    hu_l2_support.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hwp_l1_support : Integrable (D.weakPartial i)
      ((volume : Measure EuclN).restrict (tsupport χ)) :=
    hwp_l2_support.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have h_χ_aesm_support : AEStronglyMeasurable χ
      ((volume : Measure EuclN).restrict (tsupport χ)) :=
    hχ_cont.aestronglyMeasurable.restrict
  have hψ_aesm_support : AEStronglyMeasurable ψ
      ((volume : Measure EuclN).restrict (tsupport χ)) :=
    hψ_cont.aestronglyMeasurable.restrict
  have h_dχ_aesm_support : AEStronglyMeasurable (fun x : EuclN => (fderiv ℝ χ x) ei)
      ((volume : Measure EuclN).restrict (tsupport χ)) :=
    h_dχ_cont.aestronglyMeasurable.restrict
  have h_dψ_aesm_support : AEStronglyMeasurable (fun x : EuclN => (fderiv ℝ ψ x) ei)
      ((volume : Measure EuclN).restrict (tsupport χ)) :=
    h_dψ_cont.aestronglyMeasurable.restrict
  obtain ⟨M_χ, hM_χ_nn, hM_χ_bd⟩ : ∃ M_χ : ℝ, 0 ≤ M_χ ∧ ∀ x, |χ x| ≤ M_χ := by
    by_cases hSupport_empty : (tsupport χ).Nonempty
    · obtain ⟨xMax, _hxMax_in, hxMax_max⟩ :=
        h_support_compact.exists_isMaxOn hSupport_empty hχ_cont.abs.continuousOn
      refine ⟨|χ xMax|, abs_nonneg _, ?_⟩
      intro x
      by_cases hx : x ∈ tsupport χ
      · exact hxMax_max hx
      · have hχx : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
        rw [hχx, abs_zero]; exact abs_nonneg _
    · refine ⟨0, le_refl _, ?_⟩
      intro x
      by_cases hx : x ∈ tsupport χ
      · exact absurd ⟨x, hx⟩ hSupport_empty
      · have hχx : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
        rw [hχx, abs_zero]
  obtain ⟨M_ψ, hM_ψ_nn, hM_ψ_bd⟩ : ∃ M_ψ : ℝ, 0 ≤ M_ψ ∧
      ∀ x ∈ tsupport χ, |ψ x| ≤ M_ψ := by
    by_cases hSupport_empty : (tsupport χ).Nonempty
    · obtain ⟨xMax, hxMax_in, hxMax_max⟩ :=
        h_support_compact.exists_isMaxOn hSupport_empty hψ_cont.abs.continuousOn
      refine ⟨|ψ xMax|, abs_nonneg _, ?_⟩
      intro x hx
      exact hxMax_max hx
    · refine ⟨0, le_refl _, ?_⟩
      intro x hx
      exact absurd ⟨x, hx⟩ hSupport_empty
  obtain ⟨M_dψ, hM_dψ_nn, hM_dψ_bd⟩ : ∃ M_dψ : ℝ, 0 ≤ M_dψ ∧
      ∀ x ∈ tsupport χ, |(fderiv ℝ ψ x) ei| ≤ M_dψ := by
    by_cases hSupport_empty : (tsupport χ).Nonempty
    · obtain ⟨xMax, hxMax_in, hxMax_max⟩ :=
        h_support_compact.exists_isMaxOn hSupport_empty h_dψ_cont.abs.continuousOn
      refine ⟨|(fderiv ℝ ψ xMax) ei|, abs_nonneg _, ?_⟩
      intro x hx
      exact hxMax_max hx
    · refine ⟨0, le_refl _, ?_⟩
      intro x hx
      exact absurd ⟨x, hx⟩ hSupport_empty
  obtain ⟨M_dχ, hM_dχ_nn, hM_dχ_bd⟩ : ∃ M_dχ : ℝ, 0 ≤ M_dχ ∧
      ∀ x ∈ tsupport χ, |(fderiv ℝ χ x) ei| ≤ M_dχ := by
    by_cases hSupport_empty : (tsupport χ).Nonempty
    · obtain ⟨xMax, hxMax_in, hxMax_max⟩ :=
        h_support_compact.exists_isMaxOn hSupport_empty h_dχ_cont.abs.continuousOn
      refine ⟨|(fderiv ℝ χ xMax) ei|, abs_nonneg _, ?_⟩
      intro x hx
      exact hxMax_max hx
    · refine ⟨0, le_refl _, ?_⟩
      intro x hx
      exact absurd ⟨x, hx⟩ hSupport_empty
  have h_χ_dψ_bdd : ∀ᵐ x ∂((volume : Measure EuclN).restrict (tsupport χ)),
      ‖χ x * (fderiv ℝ ψ x) ei‖ ≤ M_χ * M_dψ := by
    rw [ae_restrict_iff' h_support_meas]
    refine Filter.Eventually.of_forall ?_
    intro x hx
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hM_χ_bd x) (hM_dψ_bd x hx) (abs_nonneg _) hM_χ_nn
  have h_ψ_dχ_bdd : ∀ᵐ x ∂((volume : Measure EuclN).restrict (tsupport χ)),
      ‖ψ x * (fderiv ℝ χ x) ei‖ ≤ M_ψ * M_dχ := by
    rw [ae_restrict_iff' h_support_meas]
    refine Filter.Eventually.of_forall ?_
    intro x hx
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hM_ψ_bd x hx) (hM_dχ_bd x hx) (abs_nonneg _) hM_ψ_nn
  have h_χ_ψ_bdd : ∀ᵐ x ∂((volume : Measure EuclN).restrict (tsupport χ)),
      ‖χ x * ψ x‖ ≤ M_χ * M_ψ := by
    rw [ae_restrict_iff' h_support_meas]
    refine Filter.Eventually.of_forall ?_
    intro x hx
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hM_χ_bd x) (hM_ψ_bd x hx) (abs_nonneg _) hM_χ_nn
  have h_χ_dψ_aesm : AEStronglyMeasurable
      (fun x : EuclN => χ x * (fderiv ℝ ψ x) ei)
      ((volume : Measure EuclN).restrict (tsupport χ)) :=
    h_χ_aesm_support.mul h_dψ_aesm_support
  have h_term1_int : Integrable
      (fun x => D.uChart x * (χ x * (fderiv ℝ ψ x) ei))
      ((volume : Measure EuclN).restrict (tsupport χ)) :=
    hu_l1_support.mul_bdd h_χ_dψ_aesm h_χ_dψ_bdd
  have h_χ_ψ_aesm : AEStronglyMeasurable
      (fun x : EuclN => χ x * ψ x)
      ((volume : Measure EuclN).restrict (tsupport χ)) :=
    h_χ_aesm_support.mul hψ_aesm_support
  have h_term2_int : Integrable
      (fun x => D.weakPartial i x * (χ x * ψ x))
      ((volume : Measure EuclN).restrict (tsupport χ)) :=
    hwp_l1_support.mul_bdd h_χ_ψ_aesm h_χ_ψ_bdd
  have h_ψ_dχ_aesm : AEStronglyMeasurable
      (fun x : EuclN => ψ x * (fderiv ℝ χ x) ei)
      ((volume : Measure EuclN).restrict (tsupport χ)) :=
    hψ_aesm_support.mul h_dχ_aesm_support
  have h_term3_int : Integrable
      (fun x => D.uChart x * (ψ x * (fderiv ℝ χ x) ei))
      ((volume : Measure EuclN).restrict (tsupport χ)) :=
    hu_l1_support.mul_bdd h_ψ_dχ_aesm h_ψ_dχ_bdd
  have h_integrand_LHS_zero_outside :
      ∀ x, x ∉ tsupport χ → χ x * D.uChart x * (fderiv ℝ ψ x) ei = 0 := by
    intro x hx
    have hχx : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
    rw [hχx, zero_mul, zero_mul]
  have h_integrand_term1_zero_outside :
      ∀ x, x ∉ tsupport χ → D.uChart x * (χ x * (fderiv ℝ ψ x) ei) = 0 := by
    intro x hx
    have hχx : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
    rw [hχx, zero_mul, mul_zero]
  have h_integrand_term3_zero_outside :
      ∀ x, x ∉ tsupport χ → D.uChart x * (ψ x * (fderiv ℝ χ x) ei) = 0 := by
    intro x hx
    have h_partial_χ_support_subset :
        tsupport (fun y : EuclN => (fderiv ℝ χ y) ei) ⊆ tsupport χ := by
      rw [hei_def]
      exact tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)
    have hx_notin_dχ : x ∉ tsupport (fun y : EuclN => (fderiv ℝ χ y) ei) :=
      fun h => hx (h_partial_χ_support_subset h)
    have hdχx :
        (fun y : EuclN => (fderiv ℝ χ y) ei) x = 0 :=
      image_eq_zero_of_notMem_tsupport
        (f := fun y : EuclN => (fderiv ℝ χ y) ei) hx_notin_dχ
    have hdχx' : (fderiv ℝ χ x) ei = 0 := hdχx
    rw [hdχx', mul_zero, mul_zero]
  have h_integrand_term2_zero_outside :
      ∀ x, x ∉ tsupport χ → D.weakPartial i x * (χ x * ψ x) = 0 := by
    intro x hx
    have hχx : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
    rw [hχx, zero_mul, mul_zero]
  have h_integrand_RHS_zero_outside :
      ∀ x, x ∉ tsupport χ → G x * ψ x = 0 := by
    intro x hx
    have hχx : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
    have h_partial_χ_support_subset :
        tsupport (fun y : EuclN => (fderiv ℝ χ y) ei) ⊆ tsupport χ := by
      rw [hei_def]
      exact tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)
    have hx_notin_dχ : x ∉ tsupport (fun y : EuclN => (fderiv ℝ χ y) ei) :=
      fun h => hx (h_partial_χ_support_subset h)
    have hdχx :
        (fun y : EuclN => (fderiv ℝ χ y) ei) x = 0 :=
      image_eq_zero_of_notMem_tsupport
        (f := fun y : EuclN => (fderiv ℝ χ y) ei) hx_notin_dχ
    have hdχx' : (fderiv ℝ χ x) ei = 0 := hdχx
    rw [hG_def]
    simp [hχx, hdχx']
  have h_LHS_chart_to_support :
      ∫ x in chartTargetEuclid (I := I) (M := M) α,
        χ x * D.uChart x * (fderiv ℝ ψ x) ei =
      ∫ x in tsupport χ, χ x * D.uChart x * (fderiv ℝ ψ x) ei :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      h_chart_open.measurableSet hχ_support_in
      (fun x hx => h_integrand_LHS_zero_outside x hx.2)
  have h_RHS_chart_to_support :
      ∫ x in chartTargetEuclid (I := I) (M := M) α, G x * ψ x =
      ∫ x in tsupport χ, G x * ψ x :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      h_chart_open.measurableSet hχ_support_in
      (fun x hx => h_integrand_RHS_zero_outside x hx.2)
  have h_term1_chart_to_support :
      ∫ x in chartTargetEuclid (I := I) (M := M) α,
        D.uChart x * (χ x * (fderiv ℝ ψ x) ei) =
      ∫ x in tsupport χ, D.uChart x * (χ x * (fderiv ℝ ψ x) ei) :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      h_chart_open.measurableSet hχ_support_in
      (fun x hx => h_integrand_term1_zero_outside x hx.2)
  have h_term3_chart_to_support :
      ∫ x in chartTargetEuclid (I := I) (M := M) α,
        D.uChart x * (ψ x * (fderiv ℝ χ x) ei) =
      ∫ x in tsupport χ, D.uChart x * (ψ x * (fderiv ℝ χ x) ei) :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      h_chart_open.measurableSet hχ_support_in
      (fun x hx => h_integrand_term3_zero_outside x hx.2)
  have h_term2_chart_to_support :
      ∫ x in chartTargetEuclid (I := I) (M := M) α,
        D.weakPartial i x * (χ x * ψ x) =
      ∫ x in tsupport χ, D.weakPartial i x * (χ x * ψ x) :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      h_chart_open.measurableSet hχ_support_in
      (fun x hx => h_integrand_term2_zero_outside x hx.2)
  have h_ibp_chart_LHS_split :
      ∫ x in tsupport χ,
        D.uChart x * (fderiv ℝ (fun y => χ y * ψ y) x) ei =
      (∫ x in tsupport χ, D.uChart x * (χ x * (fderiv ℝ ψ x) ei)) +
      ∫ x in tsupport χ, D.uChart x * (ψ x * (fderiv ℝ χ x) ei) := by
    rw [← MeasureTheory.integral_add h_term1_int h_term3_int]
    refine MeasureTheory.integral_congr_ae ?_
    refine Filter.Eventually.of_forall ?_
    intro x
    have h_pt := h_fderiv_prod x
    calc D.uChart x * (fderiv ℝ (fun y => χ y * ψ y) x) ei
        = D.uChart x * (χ x * (fderiv ℝ ψ x) ei + ψ x * (fderiv ℝ χ x) ei) := by
          rw [h_pt]
      _ = D.uChart x * (χ x * (fderiv ℝ ψ x) ei) +
          D.uChart x * (ψ x * (fderiv ℝ χ x) ei) := by ring
  have h_ibp_chart_LHS_chart_to_support :
      ∫ x in chartTargetEuclid (I := I) (M := M) α,
        D.uChart x * (fderiv ℝ (fun y => χ y * ψ y) x) ei =
      ∫ x in tsupport χ,
        D.uChart x * (fderiv ℝ (fun y => χ y * ψ y) x) ei := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      h_chart_open.measurableSet hχ_support_in (fun x hx => ?_)
    have hx_notin_χψ : x ∉ tsupport (fun y => χ y * ψ y) :=
      fun h => hx.2 (hχψ_support_in_χ h)
    have hχψ_partial_support :
        tsupport (fun y : EuclN => (fderiv ℝ (fun z => χ z * ψ z) y) ei) ⊆
          tsupport χ :=
      (tsupport_fderiv_apply_subset ℝ ei).trans hχψ_support_in_χ
    have hx_notin :
        x ∉ tsupport (fun y : EuclN => (fderiv ℝ (fun z => χ z * ψ z) y) ei) :=
      fun h => hx.2 (hχψ_partial_support h)
    have hdχψx :
        (fun y : EuclN => (fderiv ℝ (fun z => χ z * ψ z) y) ei) x = 0 :=
      image_eq_zero_of_notMem_tsupport
        (f := fun y : EuclN => (fderiv ℝ (fun z => χ z * ψ z) y) ei) hx_notin
    have hdχψx' : (fderiv ℝ (fun z => χ z * ψ z) x) ei = 0 := hdχψx
    rw [hdχψx', mul_zero]
  rw [h_ibp_chart_LHS_chart_to_support, h_term2_chart_to_support] at h_ibp_chart
  rw [h_ibp_chart_LHS_split] at h_ibp_chart
  rw [h_LHS_chart_to_support, h_RHS_chart_to_support]
  have h_LHS_pt :
      ∫ x in tsupport χ, χ x * D.uChart x * (fderiv ℝ ψ x) ei =
      ∫ x in tsupport χ, D.uChart x * (χ x * (fderiv ℝ ψ x) ei) := by
    refine MeasureTheory.integral_congr_ae ?_
    refine Filter.Eventually.of_forall ?_
    intro x; ring
  have h_RHS_split :
      ∫ x in tsupport χ, G x * ψ x =
      (∫ x in tsupport χ, D.uChart x * (ψ x * (fderiv ℝ χ x) ei)) +
      ∫ x in tsupport χ, D.weakPartial i x * (χ x * ψ x) := by
    rw [← MeasureTheory.integral_add h_term3_int h_term2_int]
    refine MeasureTheory.integral_congr_ae ?_
    refine Filter.Eventually.of_forall ?_
    intro x
    rw [hG_def]; ring
  rw [h_LHS_pt, h_RHS_split]
  linarith [h_ibp_chart]

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_weak_partials_cutoff_uChart
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {χ : EuclN → ℝ} (hχ_smooth : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχ_cs : HasCompactSupport χ)
    (hχ_support_in : tsupport χ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ∃ G : Fin (Module.finrank ℝ E) → EuclN → ℝ,
      (∀ i, MemLp (G i) 2 (volume : Measure EuclN)) ∧
      (∀ i, DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) i (G i)
        (fun x => χ x * D.uChart x) Set.univ) ∧
      MemLp (fun x => χ x * D.uChart x) 2 (volume : Measure EuclN) := by
  classical
  refine ⟨fun i x =>
    (fderiv ℝ χ x) (EuclideanSpace.single i 1) * D.uChart x +
    χ x * D.weakPartial i x, ?_, ?_, ?_⟩
  · intro i
    exact cutoff_uChart_partial_memLp_two_univ (I := I) (M := M) D
      hχ_smooth hχ_cs hχ_support_in i
  · intro i
    exact cutoff_uChart_hasWeakPartialDeriv_univ (I := I) (M := M) D
      hχ_smooth hχ_cs hχ_support_in i
  · exact cutoff_uChart_memLp_two_univ (I := I) (M := M) D
      hχ_smooth hχ_cs hχ_support_in

private noncomputable def cutoff_uChart_witness
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {χ : EuclN → ℝ} (hχ_smooth : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχ_cs : HasCompactSupport χ)
    (hχ_support_in : tsupport χ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    DeGiorgi.MemW1pWitness (d := Module.finrank ℝ E) (ENNReal.ofReal 2)
      (fun x => χ x * D.uChart x) Set.univ where
  memLp := by
    have h_lp := cutoff_uChart_memLp_two_univ (I := I) (M := M) D
      hχ_smooth hχ_cs hχ_support_in
    rw [Measure.restrict_univ]
    have h_two_eq : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := by norm_num
    rw [h_two_eq]
    exact h_lp
  weakGrad := fun x =>
    WithLp.toLp 2 fun i =>
      (fderiv ℝ χ x) (EuclideanSpace.single i 1) * D.uChart x +
      χ x * D.weakPartial i x
  weakGrad_component_memLp := by
    intro i
    have h_lp := cutoff_uChart_partial_memLp_two_univ (I := I) (M := M) D
      hχ_smooth hχ_cs hχ_support_in i
    rw [Measure.restrict_univ]
    have h_eq :
        (fun x =>
          (WithLp.toLp 2 fun j =>
            (fderiv ℝ χ x) (EuclideanSpace.single j 1) * D.uChart x +
            χ x * D.weakPartial j x) i) =
        (fun x =>
          (fderiv ℝ χ x) (EuclideanSpace.single i 1) * D.uChart x +
          χ x * D.weakPartial i x) := by
      funext x
      simp
    rw [h_eq]
    have h_two_eq : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := by norm_num
    rw [h_two_eq]
    exact h_lp
  isWeakGrad := by
    intro i
    have h_eq :
        (fun x =>
          (WithLp.toLp 2 fun j =>
            (fderiv ℝ χ x) (EuclideanSpace.single j 1) * D.uChart x +
            χ x * D.weakPartial j x) i) =
        (fun x =>
          (fderiv ℝ χ x) (EuclideanSpace.single i 1) * D.uChart x +
          χ x * D.weakPartial i x) := by
      funext x
      simp
    rw [h_eq]
    exact cutoff_uChart_hasWeakPartialDeriv_univ (I := I) (M := M) D
      hχ_smooth hχ_cs hχ_support_in i

theorem exists_smooth_uChart_approx
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {χ : EuclN → ℝ} (hχ_smooth : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχ_cs : HasCompactSupport χ)
    (hχ_support_in : tsupport χ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ∃ uSeq : ℕ → EuclN → ℝ,
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (uSeq n)) ∧
      (∀ n, HasCompactSupport (uSeq n)) ∧
      Tendsto (fun n => eLpNorm
        (fun x => uSeq n x - χ x * D.uChart x) 2 (volume : Measure EuclN))
        atTop (𝓝 0) ∧
      ∀ i : Fin (Module.finrank ℝ E),
        Tendsto (fun n => eLpNorm
          (fun x => (fderiv ℝ (uSeq n) x) (EuclideanSpace.single i 1) -
            ((fderiv ℝ χ x) (EuclideanSpace.single i 1) * D.uChart x +
             χ x * D.weakPartial i x)) 2 (volume : Measure EuclN))
          atTop (𝓝 0) := by
  classical
  let hw :=
    cutoff_uChart_witness (I := I) (M := M) D hχ_smooth hχ_cs hχ_support_in
  have h_χu_cs : HasCompactSupport (fun x => χ x * D.uChart x) := by
    refine HasCompactSupport.intro' (K := tsupport χ)
      hχ_cs (isClosed_tsupport χ) ?_
    intro x hx
    have hχx : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
    rw [hχx, zero_mul]
  have hp : (1 : ℝ) < 2 := by norm_num
  obtain ⟨uSeq, hu_smooth, hu_cs, _hu_support_thicken, hu_tendsto, hu_grad_tendsto⟩ :=
    DeGiorgi.exists_smooth_compactSupport_W1p_approx_univ
      (d := Module.finrank ℝ E) hp hw h_χu_cs
  refine ⟨uSeq, hu_smooth, hu_cs, ?_, ?_⟩
  · have h_two_eq : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := by norm_num
    have h_eq_tendsto :
        (fun n => eLpNorm (fun x => uSeq n x - χ x * D.uChart x) 2
          (volume : Measure EuclN)) =
        (fun n => eLpNorm (fun x => uSeq n x - χ x * D.uChart x)
          (ENNReal.ofReal 2) (volume : Measure EuclN)) := by
      funext n
      rw [h_two_eq]
    rw [h_eq_tendsto]
    exact hu_tendsto
  · intro i
    have h_two_eq : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := by norm_num
    have h_eq_tendsto :
        (fun n => eLpNorm
          (fun x => (fderiv ℝ (uSeq n) x) (EuclideanSpace.single i 1) -
            ((fderiv ℝ χ x) (EuclideanSpace.single i 1) * D.uChart x +
             χ x * D.weakPartial i x)) 2 (volume : Measure EuclN)) =
        (fun n => eLpNorm
          (fun x => (fderiv ℝ (uSeq n) x) (EuclideanSpace.single i 1) -
            hw.weakGrad x i) (ENNReal.ofReal 2) (volume : Measure EuclN)) := by
      funext n
      have h_grad_pt : ∀ x : EuclN, hw.weakGrad x i =
          (fderiv ℝ χ x) (EuclideanSpace.single i 1) * D.uChart x +
          χ x * D.weakPartial i x := by
        intro x
        change (WithLp.toLp 2 fun j =>
            (fderiv ℝ χ x) (EuclideanSpace.single j 1) * D.uChart x +
            χ x * D.weakPartial j x) i = _
        simp
      have h_lhs_eq :
          (fun x => (fderiv ℝ (uSeq n) x) (EuclideanSpace.single i 1) -
            ((fderiv ℝ χ x) (EuclideanSpace.single i 1) * D.uChart x +
             χ x * D.weakPartial i x)) =
          (fun x => (fderiv ℝ (uSeq n) x) (EuclideanSpace.single i 1) -
            hw.weakGrad x i) := by
        funext x
        rw [h_grad_pt x]
      conv_lhs => rw [h_lhs_eq]
      congr 1
    rw [h_eq_tendsto]
    exact hu_grad_tendsto i

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
theorem nirenbergTestFunction_smooth_seq
    {η : EuclN → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_support : HasCompactSupport η)
    (k : Fin (Module.finrank ℝ E))
    {h : ℝ} (hh : h ≠ 0)
    {uSeq : ℕ → EuclN → ℝ}
    (hu_seq_smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (uSeq n))
    :
    ∀ n, ContDiff ℝ (⊤ : ℕ∞)
      (nirenbergTestFunction (d := Module.finrank ℝ E) k h η (uSeq n)) ∧
        HasCompactSupport
          (nirenbergTestFunction (d := Module.finrank ℝ E) k h η
            (uSeq n)) := by
  classical
  intro n
  refine ⟨?_, ?_⟩
  · exact contDiff_nirenbergTestFunction (d := Module.finrank ℝ E)
      hη (hu_seq_smooth n) k hh
  · exact hasCompactSupport_nirenbergTestFunction
      (d := Module.finrank ℝ E) hη_support k h

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma eLpNorm_translate_eq_local (k : Fin (Module.finrank ℝ E)) (h : ℝ)
    (F : EuclN → ℝ) :
    eLpNorm (DifferentialGeometry.Analysis.Sobolev.translate
      (d := Module.finrank ℝ E) k h F) 2 (volume : Measure EuclN) =
      eLpNorm F 2 (volume : Measure EuclN) := by
  set τ : EuclN ≃ₜ EuclN :=
    Homeomorph.addRight (h • EuclideanSpace.single k 1) with hτ_def
  have hMP : MeasurePreserving τ volume volume := by
    rw [show (τ : EuclN → EuclN) = fun x => x + h • EuclideanSpace.single k 1
      from rfl]
    exact measurePreserving_add_right volume _
  have hτ_emb : MeasurableEmbedding τ := τ.measurableEmbedding
  have h_eq :
      DifferentialGeometry.Analysis.Sobolev.translate
        (d := Module.finrank ℝ E) k h F = F ∘ (τ : EuclN → EuclN) := rfl
  rw [h_eq]
  rw [show eLpNorm F 2 (volume : Measure EuclN) =
      eLpNorm F 2 (Measure.map τ volume) from by rw [hMP.map_eq]]
  exact (hτ_emb.eLpNorm_map_measure (g := F) (p := 2)).symm

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma eLpNorm_diffQuot_le_local
    (k : Fin (Module.finrank ℝ E)) {h : ℝ} (hh : h ≠ 0) {F : EuclN → ℝ} :
    eLpNorm (DifferentialGeometry.Analysis.Sobolev.diffQuot
      (d := Module.finrank ℝ E) k h F) 2 (volume : Measure EuclN) ≤
      (2 / ENNReal.ofReal |h|) * eLpNorm F 2 (volume : Measure EuclN) := by
  have h_dq_eq : DifferentialGeometry.Analysis.Sobolev.diffQuot
      (d := Module.finrank ℝ E) k h F =
      fun x => h⁻¹ * (DifferentialGeometry.Analysis.Sobolev.translate
        (d := Module.finrank ℝ E) k h F x - F x) := by
    funext x
    rw [DifferentialGeometry.Analysis.Sobolev.diffQuot_apply_of_ne
      (d := Module.finrank ℝ E) k hh F x]
    change (F (x + h • EuclideanSpace.single k 1) - F x) / h =
      h⁻¹ * (F (x + h • EuclideanSpace.single k 1) - F x)
    field_simp
  rw [h_dq_eq]
  have h_eq_pi : (fun x => h⁻¹ * (DifferentialGeometry.Analysis.Sobolev.translate
        (d := Module.finrank ℝ E) k h F x - F x)) =
      h⁻¹ • (DifferentialGeometry.Analysis.Sobolev.translate
        (d := Module.finrank ℝ E) k h F - F) := by
    funext x
    simp [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [h_eq_pi]
  rw [eLpNorm_const_smul h⁻¹]
  have h_minkowski :
      eLpNorm (DifferentialGeometry.Analysis.Sobolev.translate
        (d := Module.finrank ℝ E) k h F - F) 2 (volume : Measure EuclN) ≤
        eLpNorm (DifferentialGeometry.Analysis.Sobolev.translate
          (d := Module.finrank ℝ E) k h F) 2 (volume : Measure EuclN) +
          eLpNorm F 2 (volume : Measure EuclN) :=
    eLpNorm_sub_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  rw [eLpNorm_translate_eq_local k h F] at h_minkowski
  have h_step : eLpNorm (DifferentialGeometry.Analysis.Sobolev.translate
      (d := Module.finrank ℝ E) k h F - F) 2 (volume : Measure EuclN) ≤
      2 * eLpNorm F 2 (volume : Measure EuclN) := by
    rw [two_mul]; exact h_minkowski
  have h_inv_abs : |h⁻¹| = |h|⁻¹ := abs_inv _
  have habs_h_pos : 0 < |h| := abs_pos.mpr hh
  have h_ofReal_inv :
      ENNReal.ofReal |h⁻¹| = (ENNReal.ofReal |h|)⁻¹ := by
    rw [h_inv_abs]
    exact ENNReal.ofReal_inv_of_pos habs_h_pos
  have h_enorm_abs : (‖(h⁻¹ : ℝ)‖ₑ : ℝ≥0∞) = ENNReal.ofReal |h⁻¹| := by
    rw [Real.enorm_eq_ofReal_abs]
  rw [h_enorm_abs, h_ofReal_inv]
  calc (ENNReal.ofReal |h|)⁻¹ *
        eLpNorm (DifferentialGeometry.Analysis.Sobolev.translate
          (d := Module.finrank ℝ E) k h F - F) 2 (volume : Measure EuclN)
      ≤ (ENNReal.ofReal |h|)⁻¹ *
          (2 * eLpNorm F 2 (volume : Measure EuclN)) := by gcongr
    _ = 2 / ENNReal.ofReal |h| * eLpNorm F 2 (volume : Measure EuclN) := by
        rw [← mul_assoc]
        congr 1
        rw [ENNReal.div_eq_inv_mul]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma nirenbergTestFunction_sub
    (k : Fin (Module.finrank ℝ E)) (h : ℝ) (η u₁ u₂ : EuclN → ℝ) :
    (nirenbergTestFunction (d := Module.finrank ℝ E) k h η u₁) -
        (nirenbergTestFunction (d := Module.finrank ℝ E) k h η u₂) =
      nirenbergTestFunction (d := Module.finrank ℝ E) k h η (u₁ - u₂) := by
  unfold nirenbergTestFunction
  have h_inner_sub :
      (fun y => (η y)^2 *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h (u₁ - u₂) y) =
      (fun y => (η y)^2 *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h u₁ y) -
      (fun y => (η y)^2 *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h u₂ y) := by
    funext y
    rw [DifferentialGeometry.Analysis.Sobolev.diffQuot_sub
      (d := Module.finrank ℝ E) k h]
    simp [Pi.sub_apply]
    ring
  rw [h_inner_sub]
  rw [DifferentialGeometry.Analysis.Sobolev.diffQuot_sub
    (d := Module.finrank ℝ E) k (-h)]

omit [NeZero (Module.finrank ℝ E)] in
theorem nirenbergTestFunction_seq_tendsto_eLpNorm
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {χ : EuclN → ℝ} (hχ_smooth : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχ_cs : HasCompactSupport χ)
    (hχ_support_in : tsupport χ ⊆ chartTargetEuclid (I := I) (M := M) α)
    {η : EuclN → ℝ} (hη_smooth : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_cs : HasCompactSupport η)
    (k : Fin (Module.finrank ℝ E))
    {h : ℝ} (hh : h ≠ 0)
    {K_0 : Set EuclN}
    (hχ_one : ∀ x ∈ Metric.cthickening |h| K_0, χ x = 1)
    (hη_support_in_K_0 : tsupport η ⊆ K_0)
    {uSeq : ℕ → EuclN → ℝ}
    (hu_seq_smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (uSeq n))
    (hu_seq_cs : ∀ n, HasCompactSupport (uSeq n))
    (hu_seq_l2_tendsto : Tendsto (fun n => eLpNorm
      (fun x => uSeq n x - χ x * D.uChart x) 2
      (volume : Measure EuclN)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm
      (fun x => nirenbergTestFunction (d := Module.finrank ℝ E) k h η (uSeq n) x -
        nirenbergTestFunction (d := Module.finrank ℝ E) k h η D.uChart x) 2
      ((volume : Measure EuclN).restrict
        (Metric.cthickening |h| K_0))) atTop (𝓝 0) := by
  classical
  have h_test_eq : nirenbergTestFunction (d := Module.finrank ℝ E) k h η
      (fun x => χ x * D.uChart x) =
      nirenbergTestFunction (d := Module.finrank ℝ E) k h η D.uChart := by
    funext x
    by_cases hh0 : h = 0
    · subst hh0
      simp [nirenbergTestFunction]
    have h_test_eq_pointwise : ∀ v : EuclN → ℝ,
        nirenbergTestFunction (d := Module.finrank ℝ E) k h η v x =
        ((η (x + (-h) • EuclideanSpace.single k 1))^2 *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h v
            (x + (-h) • EuclideanSpace.single k 1) -
          (η x)^2 * DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h v x) / (-h) := by
      intro v
      exact nirenbergTestFunction_apply (d := Module.finrank ℝ E) k h η v x hh0
    rw [h_test_eq_pointwise (fun x => χ x * D.uChart x),
      h_test_eq_pointwise D.uChart]
    have h_diff_apply : ∀ v y,
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h v y =
          (v (y + h • EuclideanSpace.single k 1) - v y) / h := fun v y =>
      DifferentialGeometry.Analysis.Sobolev.diffQuot_apply_of_ne
        (d := Module.finrank ℝ E) k hh0 v y
    rw [h_diff_apply, h_diff_apply, h_diff_apply, h_diff_apply]
    by_cases hxK0 : x ∈ Metric.cthickening |h| K_0
    · have h_prod_eq : ∀ z, (η z)^2 * (((χ (z + h • EuclideanSpace.single k 1)) *
            D.uChart (z + h • EuclideanSpace.single k 1) - χ z * D.uChart z) / h) =
          (η z)^2 * (((D.uChart (z + h • EuclideanSpace.single k 1)) -
            D.uChart z) / h) := by
        intro z
        by_cases hηz : η z = 0
        · rw [show (η z)^2 = 0 from by rw [hηz]; ring, zero_mul, zero_mul]
        have hz_in_support : z ∈ tsupport η := subset_tsupport η hηz
        have hz_in_K0 : z ∈ K_0 := hη_support_in_K_0 hz_in_support
        have hz_in_cthick : z ∈ Metric.cthickening |h| K_0 :=
          Metric.self_subset_cthickening _ hz_in_K0
        have hz_shift_in_cthick : z + h • EuclideanSpace.single k 1 ∈
            Metric.cthickening |h| K_0 := by
          refine Metric.mem_cthickening_of_dist_le _ z |h| K_0 hz_in_K0 ?_
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
          simp [Real.norm_eq_abs]
        have hχz : χ z = 1 := hχ_one z hz_in_cthick
        have hχz_shift : χ (z + h • EuclideanSpace.single k 1) = 1 :=
          hχ_one _ hz_shift_in_cthick
        rw [hχz, hχz_shift, one_mul, one_mul]
      rw [h_prod_eq x, h_prod_eq (x + (-h) • EuclideanSpace.single k 1)]
    · have hηx_zero : η x = 0 := by
        by_contra hηx
        have hx_in_support : x ∈ tsupport η := subset_tsupport η hηx
        have hx_in_K0 : x ∈ K_0 := hη_support_in_K_0 hx_in_support
        exact hxK0 (Metric.self_subset_cthickening _ hx_in_K0)
      have hηx_shift_zero : η (x + (-h) • EuclideanSpace.single k 1) = 0 := by
        by_contra hηxs
        have hxs_in_support : x + (-h) • EuclideanSpace.single k 1 ∈ tsupport η :=
          subset_tsupport η hηxs
        have hxs_in_K0 : x + (-h) • EuclideanSpace.single k 1 ∈ K_0 :=
          hη_support_in_K_0 hxs_in_support
        have hx_in_cthick : x ∈ Metric.cthickening |h| K_0 := by
          refine Metric.mem_cthickening_of_dist_le _
            (x + (-h) • EuclideanSpace.single k 1) |h| K_0 hxs_in_K0 ?_
          rw [dist_eq_norm]
          have h_calc : x - (x + (-h) • EuclideanSpace.single k 1) =
              h • EuclideanSpace.single k 1 := by
            rw [sub_add_eq_sub_sub, sub_self, zero_sub, ← neg_smul, neg_neg]
          rw [h_calc, norm_smul]
          simp [Real.norm_eq_abs]
        exact hxK0 hx_in_cthick
      rw [show (η x)^2 = 0 from by rw [hηx_zero]; ring,
        show (η (x + (-h) • EuclideanSpace.single k 1))^2 = 0 from by
          rw [hηx_shift_zero]; ring]
      simp
  have h_diff_eq : ∀ n,
      (fun x => nirenbergTestFunction (d := Module.finrank ℝ E) k h η (uSeq n) x -
        nirenbergTestFunction (d := Module.finrank ℝ E) k h η D.uChart x) =
      nirenbergTestFunction (d := Module.finrank ℝ E) k h η
        (uSeq n - fun x => χ x * D.uChart x) := by
    intro n
    rw [← h_test_eq]
    exact nirenbergTestFunction_sub k h η (uSeq n)
      (fun x => χ x * D.uChart x)
  have hη_cont : Continuous η := hη_smooth.continuous
  have hη_abs_cont : Continuous (fun x => |η x|) := hη_cont.abs
  obtain ⟨M_η, hM_η_nn, hM_η_bd⟩ : ∃ M_η : ℝ, 0 ≤ M_η ∧ ∀ x, |η x| ≤ M_η := by
    by_cases hSupport_empty : (tsupport η).Nonempty
    · obtain ⟨xMax, _hxMax_in, hxMax_max⟩ :=
        hη_cs.exists_isMaxOn hSupport_empty hη_abs_cont.continuousOn
      refine ⟨|η xMax|, abs_nonneg _, ?_⟩
      intro x
      by_cases hx : x ∈ tsupport η
      · exact hxMax_max hx
      · have hηx : η x = 0 := image_eq_zero_of_notMem_tsupport hx
        rw [hηx, abs_zero]; exact abs_nonneg _
    · refine ⟨0, le_refl _, ?_⟩
      intro x
      by_cases hx : x ∈ tsupport η
      · exact absurd ⟨x, hx⟩ hSupport_empty
      · have hηx : η x = 0 := image_eq_zero_of_notMem_tsupport hx
        rw [hηx, abs_zero]
  have h_univ_tendsto :
      Tendsto (fun n => eLpNorm
        (fun x => nirenbergTestFunction (d := Module.finrank ℝ E) k h η (uSeq n) x -
          nirenbergTestFunction (d := Module.finrank ℝ E) k h η D.uChart x) 2
        (volume : Measure EuclN)) atTop (𝓝 0) := by
    have h_eLp_eq : ∀ n,
        eLpNorm (fun x =>
          nirenbergTestFunction (d := Module.finrank ℝ E) k h η (uSeq n) x -
          nirenbergTestFunction (d := Module.finrank ℝ E) k h η D.uChart x) 2
        (volume : Measure EuclN) =
        eLpNorm (nirenbergTestFunction (d := Module.finrank ℝ E) k h η
          (uSeq n - fun x => χ x * D.uChart x)) 2
        (volume : Measure EuclN) := by
      intro n
      rw [h_diff_eq n]
    have h_χu_lp : MemLp (fun x => χ x * D.uChart x) 2
        (volume : Measure EuclN) :=
      cutoff_uChart_memLp_two_univ (I := I) (M := M) D
        hχ_smooth hχ_cs hχ_support_in
    have h_aesm_diff : ∀ n,
        AEStronglyMeasurable (uSeq n - fun x => χ x * D.uChart x)
          (volume : Measure EuclN) := by
      intro n
      have h_uSeq_aesm : AEStronglyMeasurable (uSeq n)
          (volume : Measure EuclN) :=
        (hu_seq_smooth n).continuous.aestronglyMeasurable
      exact h_uSeq_aesm.sub h_χu_lp.aestronglyMeasurable
    have h_diff_lp : ∀ n,
        MemLp (uSeq n - fun x => χ x * D.uChart x) 2
          (volume : Measure EuclN) := by
      intro n
      have h_uSeq_lp : MemLp (uSeq n) 2 (volume : Measure EuclN) :=
        (hu_seq_smooth n).continuous.memLp_of_hasCompactSupport (hu_seq_cs n)
      exact h_uSeq_lp.sub h_χu_lp
    have h_bound : ∀ n,
        eLpNorm (nirenbergTestFunction (d := Module.finrank ℝ E) k h η
          (uSeq n - fun x => χ x * D.uChart x)) 2
        (volume : Measure EuclN) ≤
        (2 / ENNReal.ofReal |h|) * ENNReal.ofReal (M_η^2) *
          ((2 / ENNReal.ofReal |h|) *
            eLpNorm (uSeq n - fun x => χ x * D.uChart x) 2
              (volume : Measure EuclN)) := by
      intro n
      have h_test_bound :=
        eLpNorm_nirenbergTestFunction_le (d := Module.finrank ℝ E)
          k hh hη_cont (h_aesm_diff n) hM_η_nn hM_η_bd
      have h_dq_bound :=
        eLpNorm_diffQuot_le_local k hh (F := uSeq n - fun x => χ x * D.uChart x)
      have h_step1 :
          eLpNorm (nirenbergTestFunction (d := Module.finrank ℝ E) k h η
            (uSeq n - fun x => χ x * D.uChart x)) 2
            (volume : Measure EuclN) ≤
          (2 / ENNReal.ofReal |h|) * ENNReal.ofReal (M_η^2) *
            eLpNorm (DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h
              (uSeq n - fun x => χ x * D.uChart x)) 2
            (volume : Measure EuclN) := h_test_bound
      have h_step2 :
          (2 / ENNReal.ofReal |h|) * ENNReal.ofReal (M_η^2) *
            eLpNorm (DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h
              (uSeq n - fun x => χ x * D.uChart x)) 2
            (volume : Measure EuclN) ≤
          (2 / ENNReal.ofReal |h|) * ENNReal.ofReal (M_η^2) *
            ((2 / ENNReal.ofReal |h|) *
              eLpNorm (uSeq n - fun x => χ x * D.uChart x) 2
                (volume : Measure EuclN)) := by gcongr
      exact h_step1.trans h_step2
    have h_diff_eLp_eq : ∀ n,
        eLpNorm (fun x => uSeq n x - χ x * D.uChart x) 2
          (volume : Measure EuclN) =
        eLpNorm (uSeq n - fun x => χ x * D.uChart x) 2
          (volume : Measure EuclN) := by
      intro n; rfl
    have hu_seq_l2_tendsto' :
        Tendsto (fun n => eLpNorm (uSeq n - fun x => χ x * D.uChart x) 2
          (volume : Measure EuclN)) atTop (𝓝 0) := by
      have h_eq : (fun n => eLpNorm (uSeq n - fun x => χ x * D.uChart x) 2
            (volume : Measure EuclN)) =
          (fun n => eLpNorm (fun x => uSeq n x - χ x * D.uChart x) 2
            (volume : Measure EuclN)) := by
        funext n; rfl
      rw [h_eq]
      exact hu_seq_l2_tendsto
    have h_const_tendsto :
        Tendsto (fun n =>
          (2 / ENNReal.ofReal |h|) * ENNReal.ofReal (M_η^2) *
            ((2 / ENNReal.ofReal |h|) *
              eLpNorm (uSeq n - fun x => χ x * D.uChart x) 2
                (volume : Measure EuclN))) atTop (𝓝 0) := by
      have hh_abs_pos : 0 < |h| := abs_pos.mpr hh
      have h_const_ne_top : (2 / ENNReal.ofReal |h|) * ENNReal.ofReal (M_η^2) *
          (2 / ENNReal.ofReal |h|) ≠ ⊤ := by
        refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_ ?_) ?_
        · exact ENNReal.div_ne_top ENNReal.ofNat_ne_top
            (ENNReal.ofReal_pos.mpr hh_abs_pos).ne'
        · exact ENNReal.ofReal_ne_top
        · exact ENNReal.div_ne_top ENNReal.ofNat_ne_top
            (ENNReal.ofReal_pos.mpr hh_abs_pos).ne'
      have h_eq_assoc : ∀ n,
          (2 / ENNReal.ofReal |h|) * ENNReal.ofReal (M_η^2) *
            ((2 / ENNReal.ofReal |h|) *
              eLpNorm (uSeq n - fun x => χ x * D.uChart x) 2
                (volume : Measure EuclN)) =
          ((2 / ENNReal.ofReal |h|) * ENNReal.ofReal (M_η^2) *
            (2 / ENNReal.ofReal |h|)) *
            eLpNorm (uSeq n - fun x => χ x * D.uChart x) 2
              (volume : Measure EuclN) := by
        intro n; ring
      simp only [h_eq_assoc]
      have h := ENNReal.Tendsto.const_mul (a :=
          (2 / ENNReal.ofReal |h|) * ENNReal.ofReal (M_η^2) *
            (2 / ENNReal.ofReal |h|)) hu_seq_l2_tendsto' (Or.inr h_const_ne_top)
      simpa using h
    rw [show (fun n => eLpNorm (fun x =>
          nirenbergTestFunction (d := Module.finrank ℝ E) k h η (uSeq n) x -
          nirenbergTestFunction (d := Module.finrank ℝ E) k h η D.uChart x) 2
        (volume : Measure EuclN)) = _ from funext h_eLp_eq]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_const_tendsto
      ?_ ?_
    · refine Filter.Eventually.of_forall (fun n => ?_)
      exact zero_le
    · exact Filter.Eventually.of_forall h_bound
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_univ_tendsto
    ?_ ?_
  · refine Filter.Eventually.of_forall (fun n => ?_)
    exact zero_le
  · refine Filter.Eventually.of_forall (fun n => ?_)
    exact MeasureTheory.eLpNorm_mono_measure
      (fun x =>
        nirenbergTestFunction (d := Module.finrank ℝ E) k h η (uSeq n) x -
        nirenbergTestFunction (d := Module.finrank ℝ E) k h η D.uChart x)
      Measure.restrict_le_self

end SubstitutionDischargeSmoothApprox
end Sobolev
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Nirenberg/ChartBilinearDischarge/SubstitutionSmoothApprox.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Nirenberg/ChartBilinearDischarge/SubstitutionIBPExpand.lean ======
section



noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal Pointwise

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace SubstitutionDischargeIBPExpand

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Laplacian.ChartLocalLaplacian
open DifferentialGeometry.Analysis.Laplacian.ChartMeasureEquiv
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl
open DifferentialGeometry.Analysis.Sobolev.NirenbergTranslatedCutoffDiffQuot
open DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction
open DifferentialGeometry.Analysis.Sobolev.SubstitutionDischargeSmoothApprox
open DifferentialGeometry.Analysis.Sobolev.SubstitutionNonSmoothChartBilinear

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [NeZero (Module.finrank ℝ E)] in
theorem chart_bilinear_identity_h1_0_smooth_seq
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {K_0 : Set EuclN} (hK_0_compact : IsCompact K_0)
    {η : EuclN → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_support : HasCompactSupport η)
    (hη_support_in_K_0 : tsupport η ⊆ K_0)
    (k : Fin (Module.finrank ℝ E))
    {h : ℝ} (hh : h ≠ 0)
    (h_thick : Metric.cthickening |h| K_0 ⊆
      chartTargetEuclid (I := I) (M := M) α)
    {uSeq : ℕ → EuclN → ℝ}
    (hu_seq_smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (uSeq n)) :
    ∀ n,
      (∫ y in Metric.cthickening |h| K_0,
          (∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
              weightedInvGramOnEuclid (I := I) g α i j y *
                D.weakPartial i y *
                (fderiv ℝ
                  (nirenbergTestFunction (d := Module.finrank ℝ E) k h η
                    (uSeq n)) y) (EuclideanSpace.single j 1))
          ∂(volume : Measure EuclN)) +
        (∫ y in Metric.cthickening |h| K_0,
          densityOnEuclid (I := I) g α y * D.uChart y *
            nirenbergTestFunction (d := Module.finrank ℝ E) k h η
              (uSeq n) y
          ∂(volume : Measure EuclN)) =
      ∫ y in Metric.cthickening |h| K_0,
        densityOnEuclid (I := I) g α y * D.fChart y *
          nirenbergTestFunction (d := Module.finrank ℝ E) k h η
            (uSeq n) y
        ∂(volume : Measure EuclN) := by
  classical
  have h_thick_compact : IsCompact (Metric.cthickening |h| K_0) :=
    cthickening_K_0_isCompact (E := E) hK_0_compact
  intro n
  obtain ⟨h_v_smooth, h_v_cs⟩ :=
    nirenbergTestFunction_smooth_seq hη hη_support k hh hu_seq_smooth n
  have h_v_support : tsupport (nirenbergTestFunction (d := Module.finrank ℝ E)
      k h η (uSeq n)) ⊆ Metric.cthickening |h| K_0 :=
    nirenbergTestFunction_tsupport_in_thickening (E := E) k h
      hη_support_in_K_0 (uSeq n)
  set ψ : EuclN → ℝ := nirenbergTestFunction (d := Module.finrank ℝ E)
    k h η (uSeq n) with hψ_def
  set weak_partial_ψ : Fin (Module.finrank ℝ E) → EuclN → ℝ :=
    fun j x => (fderiv ℝ ψ x) (EuclideanSpace.single j 1) with hwp_def
  have hψ_lp : MemLp ψ 2
      ((volume : Measure EuclN).restrict (Metric.cthickening |h| K_0)) :=
    (h_v_smooth.continuous.memLp_of_hasCompactSupport h_v_cs).restrict _
  have hψ_grad_lp : ∀ j : Fin (Module.finrank ℝ E),
      MemLp (weak_partial_ψ j) 2
        ((volume : Measure EuclN).restrict (Metric.cthickening |h| K_0)) := by
    intro j
    have h_top_ne_zero : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by decide
    have h_cont : Continuous (weak_partial_ψ j) := by
      have h_fderiv_cont : Continuous (fderiv ℝ ψ) :=
        h_v_smooth.continuous_fderiv h_top_ne_zero
      exact h_fderiv_cont.clm_apply continuous_const
    have h_cs : HasCompactSupport (weak_partial_ψ j) :=
      h_v_cs.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single j 1)
    exact (h_cont.memLp_of_hasCompactSupport h_cs).restrict _
  set ψ_seq : ℕ → EuclN → ℝ := fun _ => ψ with hψseq_def
  have hψ_seq_smooth : ∀ m, ContDiff ℝ (⊤ : ℕ∞) (ψ_seq m) := fun _ => h_v_smooth
  have hψ_seq_cs : ∀ m, HasCompactSupport (ψ_seq m) := fun _ => h_v_cs
  have hψ_seq_support : ∀ m, tsupport (ψ_seq m) ⊆ Metric.cthickening |h| K_0 :=
    fun _ => h_v_support
  have hψ_seq_l2 :
      Tendsto (fun m => eLpNorm (fun x => ψ_seq m x - ψ x) 2
        ((volume : Measure EuclN).restrict (Metric.cthickening |h| K_0)))
        atTop (𝓝 0) := by
    have h_eq : (fun m : ℕ => eLpNorm (fun x => ψ_seq m x - ψ x) 2
        ((volume : Measure EuclN).restrict (Metric.cthickening |h| K_0))) =
        (fun _ : ℕ => (0 : ℝ≥0∞)) := by
      funext m
      have h_fun_eq : (fun x => ψ_seq m x - ψ x) = (fun _ : EuclN => (0 : ℝ)) := by
        funext x
        change ψ x - ψ x = 0
        ring
      rw [h_fun_eq]
      simp
    rw [h_eq]
    exact tendsto_const_nhds
  have hψ_seq_grad_l2 : ∀ j : Fin (Module.finrank ℝ E),
      Tendsto (fun m => eLpNorm
        (fun x => (fderiv ℝ (ψ_seq m) x) (EuclideanSpace.single j 1) -
          weak_partial_ψ j x) 2
        ((volume : Measure EuclN).restrict (Metric.cthickening |h| K_0)))
        atTop (𝓝 0) := by
    intro j
    have h_eq : (fun m : ℕ => eLpNorm
        (fun x => (fderiv ℝ (ψ_seq m) x) (EuclideanSpace.single j 1) -
          weak_partial_ψ j x) 2
        ((volume : Measure EuclN).restrict (Metric.cthickening |h| K_0))) =
        (fun _ : ℕ => (0 : ℝ≥0∞)) := by
      funext m
      have h_fun_eq : (fun x => (fderiv ℝ (ψ_seq m) x)
          (EuclideanSpace.single j 1) - weak_partial_ψ j x) =
          (fun _ : EuclN => (0 : ℝ)) := by
        funext x
        change (fderiv ℝ ψ x) (EuclideanSpace.single j 1) -
          (fderiv ℝ ψ x) (EuclideanSpace.single j 1) = 0
        ring
      rw [h_fun_eq]
      simp
    rw [h_eq]
    exact tendsto_const_nhds
  exact chart_bilinear_identity_h1_0 (I := I) (M := M) D
    h_thick_compact h_thick ψ weak_partial_ψ hψ_lp hψ_grad_lp ψ_seq
    hψ_seq_smooth hψ_seq_cs hψ_seq_support hψ_seq_l2 hψ_seq_grad_l2


omit [NeZero (Module.finrank ℝ E)] in
theorem variational_identity_at_v_h
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {K_0 : Set EuclN} (hK_0_compact : IsCompact K_0)
    {η : EuclN → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_support : HasCompactSupport η)
    (k : Fin (Module.finrank ℝ E))
    {h : ℝ} (hh : h ≠ 0)
    (h_thick : Metric.cthickening |h| K_0 ⊆
      chartTargetEuclid (I := I) (M := M) α)
    (weak_partial_v_h : Fin (Module.finrank ℝ E) → EuclN → ℝ)
    (hv_h_lp : MemLp (nirenbergTestFunction (d := Module.finrank ℝ E)
        k h η D.uChart) 2
      ((volume : Measure EuclN).restrict (Metric.cthickening |h| K_0)))
    (hv_h_grad_lp : ∀ j : Fin (Module.finrank ℝ E),
      MemLp (weak_partial_v_h j) 2
        ((volume : Measure EuclN).restrict (Metric.cthickening |h| K_0)))
    (uSeq : ℕ → EuclN → ℝ)
    (hu_seq_smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (uSeq n))
    (h_v_seq_support : ∀ n,
      tsupport (nirenbergTestFunction (d := Module.finrank ℝ E)
        k h η (uSeq n)) ⊆ Metric.cthickening |h| K_0)
    (h_v_seq_l2 :
      Tendsto (fun n => eLpNorm (fun x =>
        nirenbergTestFunction (d := Module.finrank ℝ E) k h η (uSeq n) x -
        nirenbergTestFunction (d := Module.finrank ℝ E) k h η D.uChart x) 2
        ((volume : Measure EuclN).restrict (Metric.cthickening |h| K_0)))
        atTop (𝓝 0))
    (h_v_seq_grad_l2 : ∀ j : Fin (Module.finrank ℝ E),
      Tendsto (fun n => eLpNorm
        (fun x => (fderiv ℝ
          (nirenbergTestFunction (d := Module.finrank ℝ E) k h η
            (uSeq n)) x) (EuclideanSpace.single j 1) -
          weak_partial_v_h j x) 2
        ((volume : Measure EuclN).restrict (Metric.cthickening |h| K_0)))
        atTop (𝓝 0)) :
    (∫ y in Metric.cthickening |h| K_0,
        (∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E),
            weightedInvGramOnEuclid (I := I) g α i j y *
              D.weakPartial i y *
              weak_partial_v_h j y)
        ∂(volume : Measure EuclN)) +
      (∫ y in Metric.cthickening |h| K_0,
        densityOnEuclid (I := I) g α y * D.uChart y *
          nirenbergTestFunction (d := Module.finrank ℝ E) k h η D.uChart y
        ∂(volume : Measure EuclN)) =
      ∫ y in Metric.cthickening |h| K_0,
        densityOnEuclid (I := I) g α y * D.fChart y *
          nirenbergTestFunction (d := Module.finrank ℝ E) k h η D.uChart y
        ∂(volume : Measure EuclN) := by
  classical
  have h_thick_compact : IsCompact (Metric.cthickening |h| K_0) :=
    cthickening_K_0_isCompact (E := E) hK_0_compact
  set v_h : EuclN → ℝ := nirenbergTestFunction (d := Module.finrank ℝ E)
    k h η D.uChart with hvh_def
  set v_h_seq : ℕ → EuclN → ℝ := fun n =>
    nirenbergTestFunction (d := Module.finrank ℝ E) k h η (uSeq n)
    with hvhseq_def
  have h_v_seq_smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (v_h_seq n) := fun n =>
    (nirenbergTestFunction_smooth_seq hη hη_support k hh hu_seq_smooth n).1
  have h_v_seq_cs : ∀ n, HasCompactSupport (v_h_seq n) := fun n =>
    (nirenbergTestFunction_smooth_seq hη hη_support k hh hu_seq_smooth n).2
  exact chart_bilinear_identity_h1_0 (I := I) (M := M) D
    h_thick_compact h_thick v_h weak_partial_v_h hv_h_lp hv_h_grad_lp
    v_h_seq h_v_seq_smooth h_v_seq_cs h_v_seq_support h_v_seq_l2
    h_v_seq_grad_l2


omit [NeZero (Module.finrank ℝ E)] in
theorem variational_identity_v_h_expanded
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {K_0 : Set EuclN}
    {η : EuclN → ℝ}
    (k : Fin (Module.finrank ℝ E))
    {h : ℝ}
    (weak_partial_v_h : Fin (Module.finrank ℝ E) → EuclN → ℝ)
    (h_var_id_at_v_h :
      (∫ y in Metric.cthickening |h| K_0,
          (∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
              weightedInvGramOnEuclid (I := I) g α i j y *
                D.weakPartial i y *
                weak_partial_v_h j y)
          ∂(volume : Measure EuclN)) +
        (∫ y in Metric.cthickening |h| K_0,
          densityOnEuclid (I := I) g α y * D.uChart y *
            nirenbergTestFunction (d := Module.finrank ℝ E) k h η
              D.uChart y
          ∂(volume : Measure EuclN)) =
        ∫ y in Metric.cthickening |h| K_0,
          densityOnEuclid (I := I) g α y * D.fChart y *
            nirenbergTestFunction (d := Module.finrank ℝ E) k h η
              D.uChart y
          ∂(volume : Measure EuclN))
    (h_weak_partial_eq : ∀ j : Fin (Module.finrank ℝ E), ∀ᵐ y
        ∂((volume : Measure EuclN).restrict (Metric.cthickening |h| K_0)),
      weak_partial_v_h j y =
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k (-h)
          (fun z => (η z) ^ 2 *
            DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h (D.weakPartial j) z +
            2 * η z * (fderiv ℝ η z) (EuclideanSpace.single j 1) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h D.uChart z) y) :
    (∫ y in Metric.cthickening |h| K_0,
        (∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E),
            weightedInvGramOnEuclid (I := I) g α i j y *
              D.weakPartial i y *
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k (-h)
                (fun z => (η z) ^ 2 *
                  DifferentialGeometry.Analysis.Sobolev.diffQuot
                    (d := Module.finrank ℝ E) k h (D.weakPartial j) z +
                  2 * η z * (fderiv ℝ η z) (EuclideanSpace.single j 1) *
                    DifferentialGeometry.Analysis.Sobolev.diffQuot
                      (d := Module.finrank ℝ E) k h D.uChart z) y)
        ∂(volume : Measure EuclN)) +
      (∫ y in Metric.cthickening |h| K_0,
        densityOnEuclid (I := I) g α y * D.uChart y *
          nirenbergTestFunction (d := Module.finrank ℝ E) k h η D.uChart y
        ∂(volume : Measure EuclN)) =
      ∫ y in Metric.cthickening |h| K_0,
        densityOnEuclid (I := I) g α y * D.fChart y *
          nirenbergTestFunction (d := Module.finrank ℝ E) k h η D.uChart y
        ∂(volume : Measure EuclN) := by
  classical
  have h_principal_eq :
      ∫ y in Metric.cthickening |h| K_0,
          (∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
              weightedInvGramOnEuclid (I := I) g α i j y *
                D.weakPartial i y *
                weak_partial_v_h j y)
          ∂(volume : Measure EuclN) =
        ∫ y in Metric.cthickening |h| K_0,
          (∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
              weightedInvGramOnEuclid (I := I) g α i j y *
                D.weakPartial i y *
                DifferentialGeometry.Analysis.Sobolev.diffQuot
                  (d := Module.finrank ℝ E) k (-h)
                  (fun z => (η z) ^ 2 *
                    DifferentialGeometry.Analysis.Sobolev.diffQuot
                      (d := Module.finrank ℝ E) k h (D.weakPartial j) z +
                    2 * η z * (fderiv ℝ η z) (EuclideanSpace.single j 1) *
                      DifferentialGeometry.Analysis.Sobolev.diffQuot
                        (d := Module.finrank ℝ E) k h D.uChart z) y)
          ∂(volume : Measure EuclN) := by
    refine integral_congr_ae ?_
    have h_all : ∀ j : Fin (Module.finrank ℝ E), ∀ᵐ y
        ∂((volume : Measure EuclN).restrict (Metric.cthickening |h| K_0)),
      weak_partial_v_h j y =
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k (-h)
          (fun z => (η z) ^ 2 *
            DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h (D.weakPartial j) z +
            2 * η z * (fderiv ℝ η z) (EuclideanSpace.single j 1) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h D.uChart z) y :=
      h_weak_partial_eq
    have h_combined : ∀ᵐ y
        ∂((volume : Measure EuclN).restrict (Metric.cthickening |h| K_0)),
      ∀ j : Fin (Module.finrank ℝ E), weak_partial_v_h j y =
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k (-h)
          (fun z => (η z) ^ 2 *
            DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h (D.weakPartial j) z +
            2 * η z * (fderiv ℝ η z) (EuclideanSpace.single j 1) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h D.uChart z) y := by
      rw [ae_all_iff]
      exact h_all
    filter_upwards [h_combined] with y hy
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hy j]
  rw [← h_principal_eq]
  exact h_var_id_at_v_h


omit [NeZero (Module.finrank ℝ E)] in
theorem variational_identity_after_ibp
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {K_0 : Set EuclN}
    {η : EuclN → ℝ}
    (k : Fin (Module.finrank ℝ E))
    {h : ℝ}
    (h_expanded :
      (∫ y in Metric.cthickening |h| K_0,
          (∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
              weightedInvGramOnEuclid (I := I) g α i j y *
                D.weakPartial i y *
                DifferentialGeometry.Analysis.Sobolev.diffQuot
                  (d := Module.finrank ℝ E) k (-h)
                  (fun z => (η z) ^ 2 *
                    DifferentialGeometry.Analysis.Sobolev.diffQuot
                      (d := Module.finrank ℝ E) k h (D.weakPartial j) z +
                    2 * η z * (fderiv ℝ η z) (EuclideanSpace.single j 1) *
                      DifferentialGeometry.Analysis.Sobolev.diffQuot
                        (d := Module.finrank ℝ E) k h D.uChart z) y)
          ∂(volume : Measure EuclN)) +
        (∫ y in Metric.cthickening |h| K_0,
          densityOnEuclid (I := I) g α y * D.uChart y *
            nirenbergTestFunction (d := Module.finrank ℝ E) k h η
              D.uChart y
          ∂(volume : Measure EuclN)) =
        ∫ y in Metric.cthickening |h| K_0,
          densityOnEuclid (I := I) g α y * D.fChart y *
            nirenbergTestFunction (d := Module.finrank ℝ E) k h η
              D.uChart y
          ∂(volume : Measure EuclN))
    (h_ibp_per_ij : ∀ i j : Fin (Module.finrank ℝ E),
      ∫ y in Metric.cthickening |h| K_0,
        weightedInvGramOnEuclid (I := I) g α i j y *
          D.weakPartial i y *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k (-h)
            (fun z => (η z) ^ 2 *
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h (D.weakPartial j) z +
              2 * η z * (fderiv ℝ η z) (EuclideanSpace.single j 1) *
                DifferentialGeometry.Analysis.Sobolev.diffQuot
                  (d := Module.finrank ℝ E) k h D.uChart z) y
        ∂(volume : Measure EuclN) =
      - ∫ y in Metric.cthickening |h| K_0,
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h
            (fun z => weightedInvGramOnEuclid (I := I) g α i j z *
              D.weakPartial i z) y *
          ((η y) ^ 2 *
            DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h (D.weakPartial j) y +
            2 * η y * (fderiv ℝ η y) (EuclideanSpace.single j 1) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h D.uChart y)
        ∂(volume : Measure EuclN))
    (h_principal_integrable : ∀ i j : Fin (Module.finrank ℝ E),
      Integrable (fun y =>
        weightedInvGramOnEuclid (I := I) g α i j y *
          D.weakPartial i y *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k (-h)
            (fun z => (η z) ^ 2 *
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h (D.weakPartial j) z +
              2 * η z * (fderiv ℝ η z) (EuclideanSpace.single j 1) *
                DifferentialGeometry.Analysis.Sobolev.diffQuot
                  (d := Module.finrank ℝ E) k h D.uChart z) y)
        ((volume : Measure EuclN).restrict (Metric.cthickening |h| K_0)))
    (h_principal_integrable_after : ∀ i j : Fin (Module.finrank ℝ E),
      Integrable (fun y =>
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h
          (fun z => weightedInvGramOnEuclid (I := I) g α i j z *
            D.weakPartial i z) y *
        ((η y) ^ 2 *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h (D.weakPartial j) y +
          2 * η y * (fderiv ℝ η y) (EuclideanSpace.single j 1) *
            DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h D.uChart y))
        ((volume : Measure EuclN).restrict (Metric.cthickening |h| K_0))) :
    -(∫ y in Metric.cthickening |h| K_0,
        (∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h
              (fun z => weightedInvGramOnEuclid (I := I) g α i j z *
                D.weakPartial i z) y *
            ((η y) ^ 2 *
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h (D.weakPartial j) y +
              2 * η y * (fderiv ℝ η y) (EuclideanSpace.single j 1) *
                DifferentialGeometry.Analysis.Sobolev.diffQuot
                  (d := Module.finrank ℝ E) k h D.uChart y))
        ∂(volume : Measure EuclN)) +
      (∫ y in Metric.cthickening |h| K_0,
        densityOnEuclid (I := I) g α y * D.uChart y *
          nirenbergTestFunction (d := Module.finrank ℝ E) k h η D.uChart y
        ∂(volume : Measure EuclN)) =
      ∫ y in Metric.cthickening |h| K_0,
        densityOnEuclid (I := I) g α y * D.fChart y *
          nirenbergTestFunction (d := Module.finrank ℝ E) k h η D.uChart y
        ∂(volume : Measure EuclN) := by
  classical
  have h_int_swap_before :
      ∫ y in Metric.cthickening |h| K_0,
          (∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
              weightedInvGramOnEuclid (I := I) g α i j y *
                D.weakPartial i y *
                DifferentialGeometry.Analysis.Sobolev.diffQuot
                  (d := Module.finrank ℝ E) k (-h)
                  (fun z => (η z) ^ 2 *
                    DifferentialGeometry.Analysis.Sobolev.diffQuot
                      (d := Module.finrank ℝ E) k h (D.weakPartial j) z +
                    2 * η z * (fderiv ℝ η z) (EuclideanSpace.single j 1) *
                      DifferentialGeometry.Analysis.Sobolev.diffQuot
                        (d := Module.finrank ℝ E) k h D.uChart z) y)
          ∂(volume : Measure EuclN) =
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          ∫ y in Metric.cthickening |h| K_0,
            weightedInvGramOnEuclid (I := I) g α i j y *
              D.weakPartial i y *
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k (-h)
                (fun z => (η z) ^ 2 *
                  DifferentialGeometry.Analysis.Sobolev.diffQuot
                    (d := Module.finrank ℝ E) k h (D.weakPartial j) z +
                  2 * η z * (fderiv ℝ η z) (EuclideanSpace.single j 1) *
                    DifferentialGeometry.Analysis.Sobolev.diffQuot
                      (d := Module.finrank ℝ E) k h D.uChart z) y
            ∂(volume : Measure EuclN) := by
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum]
      intro j _
      exact h_principal_integrable i j
    · intro i _
      exact integrable_finsetSum _ (fun j _ => h_principal_integrable i j)
  have h_int_swap_after :
      ∫ y in Metric.cthickening |h| K_0,
          (∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h
                (fun z => weightedInvGramOnEuclid (I := I) g α i j z *
                  D.weakPartial i z) y *
              ((η y) ^ 2 *
                DifferentialGeometry.Analysis.Sobolev.diffQuot
                  (d := Module.finrank ℝ E) k h (D.weakPartial j) y +
                2 * η y * (fderiv ℝ η y) (EuclideanSpace.single j 1) *
                  DifferentialGeometry.Analysis.Sobolev.diffQuot
                    (d := Module.finrank ℝ E) k h D.uChart y))
          ∂(volume : Measure EuclN) =
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          ∫ y in Metric.cthickening |h| K_0,
            DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h
              (fun z => weightedInvGramOnEuclid (I := I) g α i j z *
                D.weakPartial i z) y *
            ((η y) ^ 2 *
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h (D.weakPartial j) y +
              2 * η y * (fderiv ℝ η y) (EuclideanSpace.single j 1) *
                DifferentialGeometry.Analysis.Sobolev.diffQuot
                  (d := Module.finrank ℝ E) k h D.uChart y)
            ∂(volume : Measure EuclN) := by
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum]
      intro j _
      exact h_principal_integrable_after i j
    · intro i _
      exact integrable_finsetSum _ (fun j _ => h_principal_integrable_after i j)
  have h_per_ij_eq :
      (∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          ∫ y in Metric.cthickening |h| K_0,
            weightedInvGramOnEuclid (I := I) g α i j y *
              D.weakPartial i y *
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k (-h)
                (fun z => (η z) ^ 2 *
                  DifferentialGeometry.Analysis.Sobolev.diffQuot
                    (d := Module.finrank ℝ E) k h (D.weakPartial j) z +
                  2 * η z * (fderiv ℝ η z) (EuclideanSpace.single j 1) *
                    DifferentialGeometry.Analysis.Sobolev.diffQuot
                      (d := Module.finrank ℝ E) k h D.uChart z) y
            ∂(volume : Measure EuclN)) =
      - ∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E),
            ∫ y in Metric.cthickening |h| K_0,
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h
                (fun z => weightedInvGramOnEuclid (I := I) g α i j z *
                  D.weakPartial i z) y *
              ((η y) ^ 2 *
                DifferentialGeometry.Analysis.Sobolev.diffQuot
                  (d := Module.finrank ℝ E) k h (D.weakPartial j) y +
                2 * η y * (fderiv ℝ η y) (EuclideanSpace.single j 1) *
                  DifferentialGeometry.Analysis.Sobolev.diffQuot
                    (d := Module.finrank ℝ E) k h D.uChart y)
              ∂(volume : Measure EuclN) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact h_ibp_per_ij i j
  rw [h_int_swap_before, h_per_ij_eq, ← h_int_swap_after] at h_expanded
  exact h_expanded


omit [NeZero (Module.finrank ℝ E)] in
theorem variational_identity_after_product_rule
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {K_0 : Set EuclN}
    {η : EuclN → ℝ}
    (k : Fin (Module.finrank ℝ E))
    {h : ℝ}
    (h_after_ibp :
      -(∫ y in Metric.cthickening |h| K_0,
          (∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h
                (fun z => weightedInvGramOnEuclid (I := I) g α i j z *
                  D.weakPartial i z) y *
              ((η y) ^ 2 *
                DifferentialGeometry.Analysis.Sobolev.diffQuot
                  (d := Module.finrank ℝ E) k h (D.weakPartial j) y +
                2 * η y * (fderiv ℝ η y) (EuclideanSpace.single j 1) *
                  DifferentialGeometry.Analysis.Sobolev.diffQuot
                    (d := Module.finrank ℝ E) k h D.uChart y))
          ∂(volume : Measure EuclN)) +
        (∫ y in Metric.cthickening |h| K_0,
          densityOnEuclid (I := I) g α y * D.uChart y *
            nirenbergTestFunction (d := Module.finrank ℝ E) k h η D.uChart y
          ∂(volume : Measure EuclN)) =
        ∫ y in Metric.cthickening |h| K_0,
          densityOnEuclid (I := I) g α y * D.fChart y *
            nirenbergTestFunction (d := Module.finrank ℝ E) k h η D.uChart y
          ∂(volume : Measure EuclN))
    (h_principal_in_K_0_eq :
      ∫ y in Metric.cthickening |h| K_0,
          (∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h
                (fun z => weightedInvGramOnEuclid (I := I) g α i j z *
                  D.weakPartial i z) y *
              ((η y) ^ 2 *
                DifferentialGeometry.Analysis.Sobolev.diffQuot
                  (d := Module.finrank ℝ E) k h (D.weakPartial j) y +
                2 * η y * (fderiv ℝ η y) (EuclideanSpace.single j 1) *
                  DifferentialGeometry.Analysis.Sobolev.diffQuot
                    (d := Module.finrank ℝ E) k h D.uChart y))
          ∂(volume : Measure EuclN) =
      principalTermChartBilinear (I := I) (M := M) D K_0 η k h
        + cross1TermChartBilinear (I := I) (M := M) D K_0 η k h
        + cross2TermChartBilinear (I := I) (M := M) D K_0 η k h
        + cross3TermChartBilinear (I := I) (M := M) D K_0 η k h)
    (h_c_term_eq :
      ∫ y in Metric.cthickening |h| K_0,
        densityOnEuclid (I := I) g α y * D.uChart y *
          nirenbergTestFunction (d := Module.finrank ℝ E) k h η D.uChart y
      ∂(volume : Measure EuclN) =
      cTermChartBilinear (I := I) (M := M) D K_0 η k h)
    (h_f_term_eq :
      ∫ y in Metric.cthickening |h| K_0,
        densityOnEuclid (I := I) g α y * D.fChart y *
          nirenbergTestFunction (d := Module.finrank ℝ E) k h η D.uChart y
      ∂(volume : Measure EuclN) =
      fTermChartBilinear (I := I) (M := M) D K_0 η k h) :
    principalTermChartBilinear (I := I) (M := M) D K_0 η k h
      + cross1TermChartBilinear (I := I) (M := M) D K_0 η k h
      + cross2TermChartBilinear (I := I) (M := M) D K_0 η k h
      + cross3TermChartBilinear (I := I) (M := M) D K_0 η k h
      + fTermChartBilinear (I := I) (M := M) D K_0 η k h
      = cTermChartBilinear (I := I) (M := M) D K_0 η k h := by
  classical
  rw [h_principal_in_K_0_eq, h_c_term_eq, h_f_term_eq] at h_after_ibp
  linarith

end SubstitutionDischargeIBPExpand
end Sobolev
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Nirenberg/ChartBilinearDischarge/SubstitutionIBPExpand.lean ======
