-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/IteratedRegularity/SecondOrderSobolevBounds.lean, DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/IteratedRegularity/HigherOrderSobolevBounds.lean, DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/RightHandSide/Differentiated/Eigenvalue/NumeratorBound.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.IteratedRegularity.SecondOrderRegularity
import Submission.DG.Analysis.Spectral.Tensor.EllipticBridge.TensorNonSmoothDiffQuotQuant
import Submission.DG.Analysis.Sobolev.Euclidean.IteratedSobolevSpace.IteratedSobolevQuant
import Submission.DG.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Lp.NumeratorBound
import Submission.DG.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Sobolev.NumeratorBound
import Submission.DG.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Regularity.ArbitraryOrderChartSobolev
import Submission.DG.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.IteratedRegularity.Support

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/IteratedRegularity/SecondOrderSobolevBounds.lean ======
section



noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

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
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl
open DifferentialGeometry.Analysis.Sobolev.Chart
  hiding chartTargetEuclid chartTargetEuclid_isOpen
open DifferentialGeometry.Analysis.Sobolev.Euclidean

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private lemma sqrt_geometricEnergy_le
    {n : ℕ} {A B K_f : ℝ} {a : Fin n → ℝ} {a_u a_f : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (_hK_f : 0 ≤ K_f)
    (ha_nn : ∀ l, 0 ≤ a l) (ha_le : ∀ l, a l ≤ A)
    (ha_u_nn : 0 ≤ a_u) (ha_u_le : a_u ≤ A)
    (ha_f_nn : 0 ≤ a_f) (ha_f_le : a_f ≤ K_f * B) :
    Real.sqrt ((∑ l : Fin n, (a l) ^ 2) + a_u ^ 2 + a_f ^ 2) ≤
      Real.sqrt ((n : ℝ) + 1 + K_f ^ 2) * (A + B) := by
  set C₂ : ℝ := Real.sqrt ((n : ℝ) + 1 + K_f ^ 2) with hC₂_def
  have hC₂_nn : 0 ≤ C₂ := Real.sqrt_nonneg _
  have h_radicand_nn : 0 ≤ (n : ℝ) + 1 + K_f ^ 2 := by positivity
  have h_sum_le : (∑ l : Fin n, (a l) ^ 2) ≤ (n : ℝ) * A ^ 2 := by
    have h_each : ∀ l : Fin n, (a l) ^ 2 ≤ A ^ 2 := fun l =>
      pow_le_pow_left₀ (ha_nn l) (ha_le l) 2
    calc (∑ l : Fin n, (a l) ^ 2) ≤ ∑ _l : Fin n, A ^ 2 :=
          Finset.sum_le_sum (fun l _ => h_each l)
      _ = (n : ℝ) * A ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          ring
  have h_u_le : a_u ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ ha_u_nn ha_u_le 2
  have h_f_le : a_f ^ 2 ≤ K_f ^ 2 * B ^ 2 := by
    have h1 : a_f ^ 2 ≤ (K_f * B) ^ 2 := pow_le_pow_left₀ ha_f_nn ha_f_le 2
    calc a_f ^ 2 ≤ (K_f * B) ^ 2 := h1
      _ = K_f ^ 2 * B ^ 2 := by ring
  have h_energy_le :
      (∑ l : Fin n, (a l) ^ 2) + a_u ^ 2 + a_f ^ 2 ≤
        ((n : ℝ) + 1 + K_f ^ 2) * (A + B) ^ 2 := by
    have h_AB_sq : A ^ 2 ≤ (A + B) ^ 2 := by nlinarith [hB, hA, sq_nonneg B]
    have h_BB_sq : B ^ 2 ≤ (A + B) ^ 2 := by nlinarith [hB, hA, sq_nonneg A]
    have h_step : (∑ l : Fin n, (a l) ^ 2) + a_u ^ 2 + a_f ^ 2 ≤
        (n : ℝ) * A ^ 2 + A ^ 2 + K_f ^ 2 * B ^ 2 := by
      have := h_sum_le
      have := h_u_le
      have := h_f_le
      linarith
    have h_step2 : (n : ℝ) * A ^ 2 + A ^ 2 + K_f ^ 2 * B ^ 2 ≤
        ((n : ℝ) + 1 + K_f ^ 2) * (A + B) ^ 2 := by
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith [h_AB_sq, h_BB_sq, hn_nn, sq_nonneg K_f, _hK_f]
    linarith
  calc Real.sqrt ((∑ l : Fin n, (a l) ^ 2) + a_u ^ 2 + a_f ^ 2)
      ≤ Real.sqrt (((n : ℝ) + 1 + K_f ^ 2) * (A + B) ^ 2) :=
        Real.sqrt_le_sqrt h_energy_le
    _ = Real.sqrt ((n : ℝ) + 1 + K_f ^ 2) * Real.sqrt ((A + B) ^ 2) := by
        rw [Real.sqrt_mul h_radicand_nn]
    _ = C₂ * (A + B) := by
        rw [hC₂_def, Real.sqrt_sq (by linarith [hA, hB])]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [T2Space M]
    [SigmaCompactSpace M] in
private lemma eLpNorm_volume_restrict_compact_le_weighted
    (g : SmoothRiemannianMetric I M) (α : M) (f : EuclN → ℝ)
    {K : Set EuclN} (hK_compact : IsCompact K) (hK_meas : MeasurableSet K)
    (hK_in : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ∃ c_d : ℝ, 0 ≤ c_d ∧
      eLpNorm f 2 ((volume : Measure EuclN).restrict K) ≤
        ENNReal.ofReal c_d *
          eLpNorm f 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
            (chartTargetEuclid (I := I) (M := M) α)) := by
  classical
  obtain ⟨c, _hc_pos, h_le⟩ :=
    volume_restrict_compact_le_chartPulledWeightedMeasure (I := I) (M := M)
      (g := g) α hK_compact hK_meas hK_in
  set c_d_enn : ℝ≥0∞ :=
    (ENNReal.ofReal c) ^ ((1 / 2 : ℝ≥0∞).toReal) with hc_d_enn_def
  have hc_d_enn_ne_top : c_d_enn ≠ ⊤ := by
    rw [hc_d_enn_def]
    exact ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top
  refine ⟨c_d_enn.toReal, ENNReal.toReal_nonneg, ?_⟩
  have h_mono :
      eLpNorm f 2 ((volume : Measure EuclN).restrict K) ≤
        eLpNorm f 2 (ENNReal.ofReal c •
          ((chartPulledWeightedMeasure (I := I) g α).restrict
            (chartTargetEuclid (I := I) (M := M) α))) :=
    eLpNorm_mono_measure f h_le
  have h_smul :
      eLpNorm f 2 (ENNReal.ofReal c •
          ((chartPulledWeightedMeasure (I := I) g α).restrict
            (chartTargetEuclid (I := I) (M := M) α))) =
        c_d_enn •
          eLpNorm f 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
            (chartTargetEuclid (I := I) (M := M) α)) := by
    rw [hc_d_enn_def]
    exact eLpNorm_smul_measure_of_ne_zero_of_ne_top
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
      (ENNReal.ofReal c)
  have h_smul_eq :
      c_d_enn •
        eLpNorm f 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α)) =
      ENNReal.ofReal c_d_enn.toReal *
        eLpNorm f 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α)) := by
    rw [smul_eq_mul, ENNReal.ofReal_toReal hc_d_enn_ne_top]
  rw [h_smul, h_smul_eq] at h_mono
  exact h_mono

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [T2Space M]
    [SigmaCompactSpace M] in
private lemma eLpNorm_volume_restrict_compact_le_weighted_uniform
    (g : SmoothRiemannianMetric I M) (α : M)
    {K : Set EuclN} (hK_compact : IsCompact K) (hK_meas : MeasurableSet K)
    (hK_in : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ∃ c_d : ℝ, 0 ≤ c_d ∧
      ∀ f : EuclN → ℝ,
        eLpNorm f 2 ((volume : Measure EuclN).restrict K) ≤
          ENNReal.ofReal c_d *
            eLpNorm f 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
              (chartTargetEuclid (I := I) (M := M) α)) := by
  classical
  obtain ⟨c, _hc_pos, h_le⟩ :=
    volume_restrict_compact_le_chartPulledWeightedMeasure (I := I) (M := M)
      (g := g) α hK_compact hK_meas hK_in
  set c_d_enn : ℝ≥0∞ :=
    (ENNReal.ofReal c) ^ ((1 / 2 : ℝ≥0∞).toReal) with hc_d_enn_def
  have hc_d_enn_ne_top : c_d_enn ≠ ⊤ := by
    rw [hc_d_enn_def]
    exact ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top
  refine ⟨c_d_enn.toReal, ENNReal.toReal_nonneg, fun f => ?_⟩
  have h_mono :
      eLpNorm f 2 ((volume : Measure EuclN).restrict K) ≤
        eLpNorm f 2 (ENNReal.ofReal c •
          ((chartPulledWeightedMeasure (I := I) g α).restrict
            (chartTargetEuclid (I := I) (M := M) α))) :=
    eLpNorm_mono_measure f h_le
  have h_smul :
      eLpNorm f 2 (ENNReal.ofReal c •
          ((chartPulledWeightedMeasure (I := I) g α).restrict
            (chartTargetEuclid (I := I) (M := M) α))) =
        c_d_enn •
          eLpNorm f 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
            (chartTargetEuclid (I := I) (M := M) α)) := by
    rw [hc_d_enn_def]
    exact eLpNorm_smul_measure_of_ne_zero_of_ne_top
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
      (ENNReal.ofReal c)
  have h_smul_eq :
      c_d_enn •
        eLpNorm f 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α)) =
      ENNReal.ofReal c_d_enn.toReal *
        eLpNorm f 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α)) := by
    rw [smul_eq_mul, ENNReal.ofReal_toReal hc_d_enn_ne_top]
  rw [h_smul, h_smul_eq] at h_mono
  exact h_mono


omit [CompleteSpace E] in
theorem eigenvectorChartIteratedPartial_wkpNorm_two_two_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) {m : ℕ}
    (directions : Fin m → Fin (Module.finrank ℝ E))
    (D_m : EigenvectorIteratedTensorChartBilinearData (I := I) (M := M)
      g r s i α P₀ m)
    (h_dir : D_m.directions = directions)
    (h_parent : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) (m + 1) 2
      (eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀)
      (chartTargetEuclid (I := I) (M := M) α)) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) 2 2
      (eigenvectorChartIteratedPartial (I := I) (M := M)
        g r s i α P₀ m directions)
      (chartTargetEuclid (I := I) (M := M) α)
    ∧ ∃ C : ℝ, 0 < C ∧
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) 2 2
        (eigenvectorChartIteratedPartial (I := I) (M := M)
          g r s i α P₀ m directions)
        (chartTargetEuclid (I := I) (M := M) α)
      ≤ ENNReal.ofReal C *
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
            (d := Module.finrank ℝ E) 1 2
            (eigenvectorChartIteratedPartial (I := I) (M := M)
              g r s i α P₀ m directions)
            (chartTargetEuclid (I := I) (M := M) α)
          + eLpNorm
              ((EigenvectorIteratedTensorChartBilinearData.toTensorChartBilinearH1ComplData
                  (I := I) (M := M) g r s i α P₀ D_m h_parent).fChart)
              2 ((chartPulledWeightedMeasure (I := I) g α).restrict
                  (chartTargetEuclid (I := I) (M := M) α))) := by
  classical
  set D : TensorChartBilinearH1ComplData (I := I) (M := M) g r s α P₀ :=
    EigenvectorIteratedTensorChartBilinearData.toTensorChartBilinearH1ComplData
      (I := I) (M := M) g r s i α P₀ D_m h_parent
    with hD_def
  have hD_u_chart : D.uChart =
      eigenvectorChartIteratedPartial (I := I) (M := M)
        g r s i α P₀ m D_m.directions := rfl
  have h_first :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) 2 2
        (eigenvectorChartIteratedPartial (I := I) (M := M)
          g r s i α P₀ m directions)
        (chartTargetEuclid (I := I) (M := M) α) :=
    eigenvectorChartIteratedPartial_memWkp_two_two
      g r s i α P₀ directions D_m h_dir h_parent
  set P : EuclN → ℝ :=
    eigenvectorChartIteratedPartial (I := I) (M := M)
      g r s i α P₀ m directions with hP_def
  have hD_u_chart_P : D.uChart = P := by rw [hD_u_chart, hP_def, h_dir]
  have hD_weak_partial : ∀ j,
      D.weakPartial j =
        DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          2 j P (chartTargetEuclid (I := I) (M := M) α) := by
    intro j
    rw [hP_def]
    change DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
        2 j (eigenvectorChartIteratedPartial (I := I) (M := M)
          g r s i α P₀ m D_m.directions)
        (chartTargetEuclid (I := I) (M := M) α) = _
    rw [h_dir]
  have hD_f_chart : D.fChart = D_m.diffChartForcing := rfl
  refine ⟨h_first, ?_⟩
  set K : Set EuclN := chartPouKernel (I := I) (M := M) α with hK_def
  have hK_compact : IsCompact K := chartPouKernel_isCompact (I := I) (M := M) α
  have hK_meas : MeasurableSet K :=
    chartPouKernel_measurableSet (I := I) (M := M) α
  have hK_in : K ⊆ chartTargetEuclid (I := I) (M := M) α :=
    chartPouKernel_subset_chartTargetEuclid (I := I) (M := M) α
  have h_chart_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  obtain ⟨R_α, hR_α_pos, hR_α_subset⟩ :=
    hK_compact.exists_cthickening_subset_open h_chart_open hK_in
  set Ω'' : Set EuclN := Metric.thickening (R_α / 2) K with hΩ''_def
  have hΩ''_open : IsOpen Ω'' := Metric.isOpen_thickening
  have h_half_pos : 0 < R_α / 2 := by positivity
  have hK_in_Ω'' : K ⊆ Ω'' := Metric.self_subset_thickening h_half_pos K
  have h_closureΩ''_sub : closure Ω'' ⊆ Metric.cthickening (R_α / 2) K :=
    closure_minimal (Metric.thickening_subset_cthickening _ _)
      Metric.isClosed_cthickening
  have h_cthick_half_in_chart : Metric.cthickening (R_α / 2) K ⊆
      chartTargetEuclid (I := I) (M := M) α := by
    have hle : (R_α / 2) ≤ R_α := by linarith
    exact (Metric.cthickening_mono hle K).trans hR_α_subset
  have h_closureΩ''_in_chart :
      closure Ω'' ⊆ chartTargetEuclid (I := I) (M := M) α :=
    h_closureΩ''_sub.trans h_cthick_half_in_chart
  have hΩ''_compact_closure : IsCompact (closure Ω'') :=
    hK_compact.cthickening.of_isClosed_subset isClosed_closure h_closureΩ''_sub
  have hΩ''_in_chart : Ω'' ⊆ chartTargetEuclid (I := I) (M := M) α :=
    fun y hy => h_closureΩ''_in_chart (subset_closure hy)
  set R₀ : ℝ := R_α / 4 with hR₀_def
  have hR₀_pos : 0 < R₀ := by positivity
  have h_room : Metric.cthickening R₀ (closure Ω'') ⊆
      chartTargetEuclid (I := I) (M := M) α := by
    have h1 : Metric.cthickening R₀ (closure Ω'') ⊆
        Metric.cthickening R₀ (Metric.cthickening (R_α / 2) K) :=
      Metric.cthickening_subset_of_subset _ h_closureΩ''_sub
    have h2 : Metric.cthickening R₀ (Metric.cthickening (R_α / 2) K) ⊆
        Metric.cthickening (R₀ + R_α / 2) K := by
      apply Metric.cthickening_cthickening_subset
      · positivity
      · positivity
    have h3 : Metric.cthickening (R₀ + R_α / 2) K ⊆
        Metric.cthickening R_α K := by
      have hle : R₀ + R_α / 2 ≤ R_α := by rw [hR₀_def]; linarith
      exact Metric.cthickening_mono hle K
    exact ((h1.trans h2).trans h3).trans hR_α_subset
  obtain ⟨h_uChart_memW1p, h_wp_memW1p⟩ :=
    tensorChartBilinear_chartComponent_and_weakPartials_memW1p
      (g := g) (r := r) (s := s) (α := α) (P₀ := P₀) D
      hΩ''_open hΩ''_compact_closure hR₀_pos h_room
  have h_uChart_memWkp_two_Ω'' :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) 2 2 D.uChart Ω'' := by
    refine ⟨h_uChart_memW1p, fun j => ?_⟩
    have h_dwp_weak_uChart_Ω'' : DeGiorgi.HasWeakPartialDeriv
        (d := Module.finrank ℝ E) j (D.weakPartial j) D.uChart Ω'' :=
      DeGiorgi.HasWeakPartialDeriv.restrict hΩ''_open hΩ''_in_chart
        (D.weak_partial_isWeakPartial j)
    have h_chosen_partial : DeGiorgi.HasWeakPartialDeriv
        (d := Module.finrank ℝ E) j
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          2 j D.uChart Ω'') D.uChart Ω'' :=
      DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero_isWeakPartial_of_mem
        h_uChart_memW1p j
    have h_chosen_local : MeasureTheory.LocallyIntegrable
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          2 j D.uChart Ω'') ((volume : Measure EuclN).restrict Ω'') :=
      (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero_memLp_of_mem
        h_uChart_memW1p j).locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have h_dwp_local : MeasureTheory.LocallyIntegrable (D.weakPartial j)
        ((volume : Measure EuclN).restrict Ω'') :=
      (h_wp_memW1p j).1.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have h_ae :
        DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          2 j D.uChart Ω'' =ᵐ[(volume : Measure EuclN).restrict Ω'']
            D.weakPartial j :=
      DeGiorgi.HasWeakPartialDeriv.ae_eq hΩ''_open h_chosen_partial
        h_dwp_weak_uChart_Ω'' h_chosen_local h_dwp_local
    rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.one_iff_memW1p]
    exact (DifferentialGeometry.Analysis.Sobolev.Euclidean.MemW1p_congr_ae
      hΩ''_open h_ae.symm).mp (h_wp_memW1p j)
  set K_Ω : Set EuclN := closure Ω'' with hK_Ω_def
  have hK_Ω_compact : IsCompact K_Ω := hΩ''_compact_closure
  set ε : ℝ := R₀ / 16 with hε_def
  have hε_pos : 0 < ε := by positivity
  set Ω' : Set EuclN := Metric.thickening (8 * ε) K_Ω with hΩ'_def
  have hΩ'_open : IsOpen Ω' := Metric.isOpen_thickening
  have h_closureΩ'_sub : closure Ω' ⊆ Metric.cthickening (8 * ε) K_Ω :=
    closure_minimal (Metric.thickening_subset_cthickening _ _)
      Metric.isClosed_cthickening
  have h_cthick_eight_ε_in_chart : Metric.cthickening (8 * ε) K_Ω ⊆
      chartTargetEuclid (I := I) (M := M) α := by
    have hle : (8 * ε) ≤ R₀ := by rw [hε_def]; linarith
    exact (Metric.cthickening_mono hle K_Ω).trans h_room
  have h_closureΩ'_in_chart :
      closure Ω' ⊆ chartTargetEuclid (I := I) (M := M) α :=
    h_closureΩ'_sub.trans h_cthick_eight_ε_in_chart
  have hΩ'_compact_closure : IsCompact (closure Ω') :=
    hK_Ω_compact.cthickening.of_isClosed_subset isClosed_closure h_closureΩ'_sub
  set K_η : Set EuclN := Metric.cthickening (3 * ε) K_Ω with hK_η_def
  have hK_η_compact : IsCompact K_η := hK_Ω_compact.cthickening
  set Ω_η : Set EuclN := Metric.thickening (5 * ε) K_Ω with hΩ_η_def
  have hΩ_η_open : IsOpen Ω_η := Metric.isOpen_thickening
  have hK_η_in_Ω_η : K_η ⊆ Ω_η :=
    Metric.cthickening_subset_thickening' (by positivity) (by linarith) K_Ω
  obtain ⟨_δ_η, η, _hδ_η_pos, _hδ_η_sub_Ωη, hη_smooth, hη_support, hη_range,
      hη_one_on_cthick_K_η, hη_tsupp_in_Ω_η⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.exists_smooth_cutoff_with_neighborhood
      (d := Module.finrank ℝ E) hK_η_compact hΩ_η_open hK_η_in_Ω_η
  obtain ⟨N, hN_pos, h_fderiv_eta⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Chart.exists_grad_bound_of_compactSupport_smooth
      hη_smooth hη_support
  have hN_nn : 0 ≤ N := hN_pos.le
  have hη_one_on_K_η : ∀ x ∈ K_η, η x = 1 := fun x hx =>
    hη_one_on_cthick_K_η x (Metric.self_subset_cthickening _ hx)
  have hΩ''_sub_K_η : Ω'' ⊆ K_η := by
    intro y hy
    exact Metric.self_subset_cthickening _ (subset_closure hy)
  have hη_one_on_Ω'' : ∀ x ∈ Ω'', η x = 1 :=
    fun x hx => hη_one_on_K_η x (hΩ''_sub_K_η hx)
  have hη_in_Ω' : tsupport η ⊆ Ω' := by
    refine hη_tsupp_in_Ω_η.trans ?_
    rw [hΩ_η_def, hΩ'_def]
    intro y hy
    refine Metric.mem_thickening_iff_infEDist_lt.mpr ?_
    have h := Metric.mem_thickening_iff_infEDist_lt.mp hy
    exact lt_of_lt_of_le h (ENNReal.ofReal_le_ofReal (by linarith))
  have hh_support_in_Ω' : ∀ {h : ℝ}, |h| ≤ ε →
      Metric.cthickening |h| (tsupport η) ⊆ Ω' := by
    intro h hh
    have h_tsupp_in_cthick_5ε : tsupport η ⊆ Metric.cthickening (5 * ε) K_Ω := by
      refine hη_tsupp_in_Ω_η.trans ?_
      rw [hΩ_η_def]
      exact Metric.thickening_subset_cthickening _ _
    by_cases h_abs : |h| ≤ 0
    · have hh_zero : |h| = 0 := le_antisymm h_abs (abs_nonneg _)
      have hcth_zero : Metric.cthickening |h| (tsupport η) = tsupport η := by
        rw [hh_zero, Metric.cthickening_zero]
        exact (isClosed_tsupport η).closure_eq
      rw [hcth_zero]
      exact hη_in_Ω'
    · have h_abs_pos : 0 < |h| := not_le.mp h_abs
      have h1 : Metric.cthickening |h| (tsupport η) ⊆
          Metric.cthickening |h| (Metric.cthickening (5 * ε) K_Ω) :=
        Metric.cthickening_subset_of_subset _ h_tsupp_in_cthick_5ε
      have h2 : Metric.cthickening |h| (Metric.cthickening (5 * ε) K_Ω) ⊆
          Metric.cthickening (|h| + 5 * ε) K_Ω :=
        Metric.cthickening_cthickening_subset h_abs_pos.le (by positivity) K_Ω
      have h_le : |h| + 5 * ε < 8 * ε := by nlinarith [hε_pos]
      have h3 : Metric.cthickening (|h| + 5 * ε) K_Ω ⊆ Ω' := by
        rw [hΩ'_def]
        exact Metric.cthickening_subset_thickening' (by linarith) h_le K_Ω
      exact (h1.trans h2).trans h3
  have h_room_ε : Metric.cthickening ε (closure Ω'') ⊆
      chartTargetEuclid (I := I) (M := M) α :=
    (Metric.cthickening_mono (by rw [hε_def]; linarith) (closure Ω'')).trans h_room
  obtain ⟨C_geom, hC_geom_nn, hC_geom⟩ :=
    tensor_h2_chart_local_of_data_quantitative (I := I) (M := M) (g := g)
      (α := α) (r := r) (s := s) (P₀ := P₀)
      hη_smooth hη_support hη_range hN_nn h_fderiv_eta hΩ'_open h_closureΩ'_in_chart
      hΩ'_compact_closure hη_in_Ω' hε_pos hh_support_in_Ω' hη_one_on_Ω''
      hΩ''_open hΩ''_compact_closure h_room_ε
  clear_value P K Ω'' Ω'
  set RHS_inner : ℝ≥0∞ :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
      (d := Module.finrank ℝ E) 1 2 P (chartTargetEuclid (I := I) (M := M) α)
    + eLpNorm D.fChart 2
        ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α)) with hRHS_inner_def
  have h_P_W1 :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) 1 2 P
        (chartTargetEuclid (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.le_of_le
      (by norm_num : (1 : ℕ) ≤ 2) h_first
  have h_wkpNorm1_finite :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) 1 2 P
        (chartTargetEuclid (I := I) (M := M) α) < ⊤ :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_lt_top_of_memWkp
      h_P_W1
  have h_fchart_memLp :
      MemLp D.fChart 2
        ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α)) := by
    rw [hD_f_chart]
    exact D_m.fChartEffective_memLp_weighted
  have h_fchart_eLpNorm_finite :
      eLpNorm D.fChart 2
        ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α)) ≠ ⊤ :=
    h_fchart_memLp.eLpNorm_lt_top.ne
  set A : ℝ :=
    (DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
      (d := Module.finrank ℝ E) 1 2 P
      (chartTargetEuclid (I := I) (M := M) α)).toReal with hA_def
  set B : ℝ :=
    (eLpNorm D.fChart 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α))).toReal with hB_def
  have hA_nn : 0 ≤ A := ENNReal.toReal_nonneg
  have hB_nn : 0 ≤ B := ENNReal.toReal_nonneg
  have h_ofReal_A_le :
      ENNReal.ofReal A ≤
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) 1 2 P
          (chartTargetEuclid (I := I) (M := M) α) := by
    rw [hA_def]; exact ENNReal.ofReal_toReal_le
  have h_ofReal_B_le :
      ENNReal.ofReal B ≤
        eLpNorm D.fChart 2
          ((chartPulledWeightedMeasure (I := I) g α).restrict
            (chartTargetEuclid (I := I) (M := M) α)) := by
    rw [hB_def]; exact ENNReal.ofReal_toReal_le
  have h_ofReal_AB_le_RHS :
      ENNReal.ofReal A + ENNReal.ofReal B ≤ RHS_inner := by
    rw [hRHS_inner_def]
    exact add_le_add h_ofReal_A_le h_ofReal_B_le
  obtain ⟨c_d, hc_d_nn, h_fchart_density⟩ :=
    eLpNorm_volume_restrict_compact_le_weighted (I := I) (M := M) g α D.fChart
      hΩ'_compact_closure hΩ'_compact_closure.isClosed.measurableSet
      h_closureΩ'_in_chart
  have h_restrict_mono :
      (volume : Measure EuclN).restrict (closure Ω') ≤
        (volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α) :=
    Measure.restrict_mono h_closureΩ'_in_chart (le_refl (volume : Measure EuclN))
  have h_wp_eLpNorm_le : ∀ l,
      eLpNorm (D.weakPartial l) 2
          ((volume : Measure EuclN).restrict (closure Ω')) ≤
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) 1 2 P
          (chartTargetEuclid (I := I) (M := M) α) := by
    intro l
    have h_mono :
        eLpNorm (D.weakPartial l) 2
            ((volume : Measure EuclN).restrict (closure Ω')) ≤
          eLpNorm (D.weakPartial l) 2
            ((volume : Measure EuclN).restrict
              (chartTargetEuclid (I := I) (M := M) α)) :=
      eLpNorm_mono_measure _ h_restrict_mono
    have h_eq :
        eLpNorm (D.weakPartial l) 2
            ((volume : Measure EuclN).restrict
              (chartTargetEuclid (I := I) (M := M) α)) =
          DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
            (d := Module.finrank ℝ E) 0 2
            (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
              2 l P (chartTargetEuclid (I := I) (M := M) α))
            (chartTargetEuclid (I := I) (M := M) α) := by
      rw [hD_weak_partial l,
        DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_zero]
    have h_chosen_le :
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
            (d := Module.finrank ℝ E) 0 2
            (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
              2 l P (chartTargetEuclid (I := I) (M := M) α))
            (chartTargetEuclid (I := I) (M := M) α) ≤
          DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
            (d := Module.finrank ℝ E) 1 2 P
            (chartTargetEuclid (I := I) (M := M) α) :=
      DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_chosenWeakPartial_le
        0 P l
    exact h_mono.trans (h_eq ▸ h_chosen_le)
  have h_uChart_eLpNorm_le :
      eLpNorm D.uChart 2
          ((volume : Measure EuclN).restrict (closure Ω')) ≤
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) 1 2 P
          (chartTargetEuclid (I := I) (M := M) α) := by
    have h_mono :
        eLpNorm D.uChart 2
            ((volume : Measure EuclN).restrict (closure Ω')) ≤
          eLpNorm D.uChart 2
            ((volume : Measure EuclN).restrict
              (chartTargetEuclid (I := I) (M := M) α)) :=
      eLpNorm_mono_measure _ h_restrict_mono
    rw [hD_u_chart_P] at h_mono ⊢
    exact h_mono.trans
      (DifferentialGeometry.Analysis.Sobolev.Euclidean.eLpNorm_le_wkpNorm
        1 2 (chartTargetEuclid (I := I) (M := M) α) P)
  have h_wp_toReal_le : ∀ l,
      (eLpNorm (D.weakPartial l) 2
          ((volume : Measure EuclN).restrict (closure Ω'))).toReal ≤ A := by
    intro l
    rw [hA_def]
    exact ENNReal.toReal_mono h_wkpNorm1_finite.ne (h_wp_eLpNorm_le l)
  have h_uChart_toReal_le :
      (eLpNorm D.uChart 2
          ((volume : Measure EuclN).restrict (closure Ω'))).toReal ≤ A := by
    rw [hA_def]
    exact ENNReal.toReal_mono h_wkpNorm1_finite.ne h_uChart_eLpNorm_le
  have h_fchart_toReal_le :
      (eLpNorm D.fChart 2
          ((volume : Measure EuclN).restrict (closure Ω'))).toReal ≤ c_d * B := by
    have h_rhs_ne_top :
        ENNReal.ofReal c_d *
            eLpNorm D.fChart 2
              ((chartPulledWeightedMeasure (I := I) g α).restrict
                (chartTargetEuclid (I := I) (M := M) α)) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top h_fchart_eLpNorm_finite
    have h_toReal := ENNReal.toReal_mono h_rhs_ne_top h_fchart_density
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_d_nn, ← hB_def] at h_toReal
  set C₂ : ℝ :=
    Real.sqrt (((Module.finrank ℝ E : ℕ) : ℝ) + 1 + c_d ^ 2) with hC₂_def
  have hC₂_nn : 0 ≤ C₂ := Real.sqrt_nonneg _
  have h_sqrt_data_le :
      Real.sqrt (
        (∑ l : Fin (Module.finrank ℝ E),
          (eLpNorm (D.weakPartial l) 2
            ((volume : Measure EuclN).restrict (closure Ω'))).toReal ^ 2)
        + (eLpNorm D.uChart 2
            ((volume : Measure EuclN).restrict (closure Ω'))).toReal ^ 2
        + (eLpNorm D.fChart 2
            ((volume : Measure EuclN).restrict (closure Ω'))).toReal ^ 2)
      ≤ C₂ * (A + B) := by
    rw [hC₂_def]
    exact sqrt_geometricEnergy_le hA_nn hB_nn hc_d_nn
      (fun l => ENNReal.toReal_nonneg) h_wp_toReal_le
      ENNReal.toReal_nonneg h_uChart_toReal_le
      ENNReal.toReal_nonneg h_fchart_toReal_le
  set C_geom_max : ℝ :=
    ∑ i' : Fin (Module.finrank ℝ E), ∑ k' : Fin (Module.finrank ℝ E),
      C_geom i' k' with hC_geom_max_def
  have hC_geom_max_nn : 0 ≤ C_geom_max := by
    rw [hC_geom_max_def]
    exact Finset.sum_nonneg fun i' _ =>
      Finset.sum_nonneg fun k' _ => hC_geom_nn i' k'
  have hC_geom_le_max : ∀ i' k', C_geom i' k' ≤ C_geom_max := by
    intro i' k'
    rw [hC_geom_max_def]
    have h_inner : C_geom i' k' ≤
        ∑ k'' : Fin (Module.finrank ℝ E), C_geom i' k'' :=
      Finset.single_le_sum (fun k'' _ => hC_geom_nn i' k'')
        (Finset.mem_univ k')
    have h_outer : (∑ k'' : Fin (Module.finrank ℝ E), C_geom i' k'') ≤
        ∑ i'' : Fin (Module.finrank ℝ E),
          ∑ k'' : Fin (Module.finrank ℝ E), C_geom i'' k'' :=
      Finset.single_le_sum
        (fun i'' _ => Finset.sum_nonneg fun k'' _ => hC_geom_nn i'' k'')
        (Finset.mem_univ i')
    exact h_inner.trans h_outer
  set C₁ : ℝ := C_geom_max * C₂ with hC₁_def
  have hC₁_nn : 0 ≤ C₁ := mul_nonneg hC_geom_max_nn hC₂_nn
  have h_gik_bound : ∀ i' k' : Fin (Module.finrank ℝ E),
      ∃ g_ik : EuclN → ℝ,
        MemLp g_ik 2 ((volume : Measure EuclN).restrict Ω'') ∧
        DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) k' g_ik
          (D.weakPartial i') Ω'' ∧
        eLpNorm g_ik 2 ((volume : Measure EuclN).restrict Ω'') ≤
          ENNReal.ofReal C₁ * RHS_inner := by
    intro i' k'
    obtain ⟨g_ik, hg_ik_memLp, hg_ik_weak, hg_ik_norm⟩ := hC_geom D i' k'
    refine ⟨g_ik, hg_ik_memLp, hg_ik_weak, ?_⟩
    have h_real_le :
        C_geom i' k' * Real.sqrt (
          (∑ l : Fin (Module.finrank ℝ E),
            (eLpNorm (D.weakPartial l) 2
              ((volume : Measure EuclN).restrict (closure Ω'))).toReal ^ 2)
          + (eLpNorm D.uChart 2
              ((volume : Measure EuclN).restrict (closure Ω'))).toReal ^ 2
          + (eLpNorm D.fChart 2
              ((volume : Measure EuclN).restrict (closure Ω'))).toReal ^ 2)
        ≤ C₁ * (A + B) := by
      have h_sqrt_nn : 0 ≤ Real.sqrt (
          (∑ l : Fin (Module.finrank ℝ E),
            (eLpNorm (D.weakPartial l) 2
              ((volume : Measure EuclN).restrict (closure Ω'))).toReal ^ 2)
          + (eLpNorm D.uChart 2
              ((volume : Measure EuclN).restrict (closure Ω'))).toReal ^ 2
          + (eLpNorm D.fChart 2
              ((volume : Measure EuclN).restrict (closure Ω'))).toReal ^ 2) :=
        Real.sqrt_nonneg _
      have h_AB_nn : 0 ≤ A + B := by linarith
      calc C_geom i' k' * Real.sqrt _
          ≤ C_geom i' k' * (C₂ * (A + B)) :=
            mul_le_mul_of_nonneg_left h_sqrt_data_le (hC_geom_nn i' k')
        _ ≤ C_geom_max * (C₂ * (A + B)) :=
            mul_le_mul_of_nonneg_right (hC_geom_le_max i' k')
              (mul_nonneg hC₂_nn h_AB_nn)
        _ = C₁ * (A + B) := by rw [hC₁_def]; ring
    refine hg_ik_norm.trans ?_
    calc ENNReal.ofReal (C_geom i' k' * Real.sqrt _)
        ≤ ENNReal.ofReal (C₁ * (A + B)) := ENNReal.ofReal_le_ofReal h_real_le
      _ = ENNReal.ofReal C₁ * (ENNReal.ofReal A + ENNReal.ofReal B) := by
          rw [ENNReal.ofReal_mul hC₁_nn, ENNReal.ofReal_add hA_nn hB_nn]
      _ ≤ ENNReal.ofReal C₁ * RHS_inner :=
          mul_le_mul_right h_ofReal_AB_le_RHS _
  have h_chosen_ae_wp : ∀ i' : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          2 i' D.uChart Ω''
        =ᵐ[(volume : Measure EuclN).restrict Ω''] D.weakPartial i' := by
    intro i'
    have h_dwp_weak_uChart_Ω'' : DeGiorgi.HasWeakPartialDeriv
        (d := Module.finrank ℝ E) i' (D.weakPartial i') D.uChart Ω'' :=
      DeGiorgi.HasWeakPartialDeriv.restrict hΩ''_open hΩ''_in_chart
        (D.weak_partial_isWeakPartial i')
    have h_chosen_partial : DeGiorgi.HasWeakPartialDeriv
        (d := Module.finrank ℝ E) i'
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          2 i' D.uChart Ω'') D.uChart Ω'' :=
      DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero_isWeakPartial_of_mem
        h_uChart_memW1p i'
    have h_chosen_local : MeasureTheory.LocallyIntegrable
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          2 i' D.uChart Ω'') ((volume : Measure EuclN).restrict Ω'') :=
      (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero_memLp_of_mem
        h_uChart_memW1p i').locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have h_dwp_local : MeasureTheory.LocallyIntegrable (D.weakPartial i')
        ((volume : Measure EuclN).restrict Ω'') :=
      (h_wp_memW1p i').1.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    exact DeGiorgi.HasWeakPartialDeriv.ae_eq hΩ''_open h_chosen_partial
      h_dwp_weak_uChart_Ω'' h_chosen_local h_dwp_local
  have h_per_i_bound : ∀ i' : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) 1 2
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
            2 i' D.uChart Ω'') Ω''
        ≤ RHS_inner +
          ∑ _k' : Fin (Module.finrank ℝ E), ENNReal.ofReal C₁ * RHS_inner := by
    intro i'
    rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_congr_ae
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ''_open (h_chosen_ae_wp i')]
    rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_succ_eq_eLpNorm_add_sum_partial
      0 2 Ω'' (D.weakPartial i')]
    refine add_le_add ?_ (Finset.sum_le_sum (fun k' _ => ?_))
    · have h_mono :
          eLpNorm (D.weakPartial i') 2
              ((volume : Measure EuclN).restrict Ω'') ≤
            eLpNorm (D.weakPartial i') 2
              ((volume : Measure EuclN).restrict
                (chartTargetEuclid (I := I) (M := M) α)) :=
        eLpNorm_mono_measure _
          (Measure.restrict_mono hΩ''_in_chart
            (le_refl (volume : Measure EuclN)))
      have h_wp_eq :
          eLpNorm (D.weakPartial i') 2
              ((volume : Measure EuclN).restrict
                (chartTargetEuclid (I := I) (M := M) α)) =
            DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
              (d := Module.finrank ℝ E) 0 2
              (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
                2 i' P (chartTargetEuclid (I := I) (M := M) α))
              (chartTargetEuclid (I := I) (M := M) α) := by
        rw [hD_weak_partial i',
          DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_zero]
      have h_chosen_le :
          DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
              (d := Module.finrank ℝ E) 0 2
              (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
                2 i' P (chartTargetEuclid (I := I) (M := M) α))
              (chartTargetEuclid (I := I) (M := M) α) ≤
            DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
              (d := Module.finrank ℝ E) 1 2 P
              (chartTargetEuclid (I := I) (M := M) α) :=
        DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_chosenWeakPartial_le
          0 P i'
      have h_le_wkpNorm1 :
          eLpNorm (D.weakPartial i') 2
              ((volume : Measure EuclN).restrict Ω'') ≤
            DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
              (d := Module.finrank ℝ E) 1 2 P
              (chartTargetEuclid (I := I) (M := M) α) :=
        h_mono.trans (h_wp_eq ▸ h_chosen_le)
      exact h_le_wkpNorm1.trans (by rw [hRHS_inner_def]; exact le_self_add)
    · rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_zero]
      obtain ⟨g_ik, hg_ik_memLp, hg_ik_weak, hg_ik_bd⟩ := h_gik_bound i' k'
      have h_chosen_partial : DeGiorgi.HasWeakPartialDeriv
          (d := Module.finrank ℝ E) k'
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
            2 k' (D.weakPartial i') Ω'') (D.weakPartial i') Ω'' :=
        DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero_isWeakPartial_of_mem
          (h_wp_memW1p i') k'
      have h_chosen_local : MeasureTheory.LocallyIntegrable
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
            2 k' (D.weakPartial i') Ω'') ((volume : Measure EuclN).restrict Ω'') :=
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero_memLp_of_mem
          (h_wp_memW1p i') k').locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      have h_g_ik_local : MeasureTheory.LocallyIntegrable g_ik
          ((volume : Measure EuclN).restrict Ω'') :=
        hg_ik_memLp.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      have h_ae :
          DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
              2 k' (D.weakPartial i') Ω''
            =ᵐ[(volume : Measure EuclN).restrict Ω''] g_ik :=
        DeGiorgi.HasWeakPartialDeriv.ae_eq hΩ''_open h_chosen_partial hg_ik_weak
          h_chosen_local h_g_ik_local
      rw [eLpNorm_congr_ae h_ae]
      exact hg_ik_bd
  set C' : ℝ :=
    1 + ((Module.finrank ℝ E : ℕ) : ℝ)
      + ((Module.finrank ℝ E : ℕ) : ℝ) ^ 2 * C₁ with hC'_def
  have hC'_pos : 0 < C' := by
    rw [hC'_def]
    have h1 : (0 : ℝ) ≤ ((Module.finrank ℝ E : ℕ) : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ ((Module.finrank ℝ E : ℕ) : ℝ) ^ 2 * C₁ :=
      mul_nonneg (by positivity) hC₁_nn
    linarith
  have h_interior_bound :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) 2 2 D.uChart Ω''
        ≤ ENNReal.ofReal C' * RHS_inner := by
    rw [show (2 : ℕ) = 1 + 1 from rfl,
      DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_succ_eq_eLpNorm_add_sum_partial
        1 2 Ω'' D.uChart]
    have h_uChart_le_RHS :
        eLpNorm D.uChart 2 ((volume : Measure EuclN).restrict Ω'') ≤
          RHS_inner := by
      have h_mono :
          eLpNorm D.uChart 2 ((volume : Measure EuclN).restrict Ω'') ≤
            eLpNorm D.uChart 2
              ((volume : Measure EuclN).restrict
                (chartTargetEuclid (I := I) (M := M) α)) :=
        eLpNorm_mono_measure _
          (Measure.restrict_mono hΩ''_in_chart
            (le_refl (volume : Measure EuclN)))
      rw [hD_u_chart_P] at h_mono ⊢
      have h_le_wkpNorm1 :
          eLpNorm P 2 ((volume : Measure EuclN).restrict
              (chartTargetEuclid (I := I) (M := M) α)) ≤
            DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
              (d := Module.finrank ℝ E) 1 2 P
              (chartTargetEuclid (I := I) (M := M) α) :=
        DifferentialGeometry.Analysis.Sobolev.Euclidean.eLpNorm_le_wkpNorm
          1 2 (chartTargetEuclid (I := I) (M := M) α) P
      calc eLpNorm P 2 ((volume : Measure EuclN).restrict Ω'')
          ≤ eLpNorm P 2 ((volume : Measure EuclN).restrict
              (chartTargetEuclid (I := I) (M := M) α)) := h_mono
        _ ≤ DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
              (d := Module.finrank ℝ E) 1 2 P
              (chartTargetEuclid (I := I) (M := M) α) := h_le_wkpNorm1
        _ ≤ RHS_inner := by rw [hRHS_inner_def]; exact le_self_add
    have h_sum_le :
        (∑ i' : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
            (d := Module.finrank ℝ E) 1 2
            (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
              2 i' D.uChart Ω'') Ω'')
          ≤ ∑ _i' : Fin (Module.finrank ℝ E),
              (RHS_inner +
                ∑ _k' : Fin (Module.finrank ℝ E),
                  ENNReal.ofReal C₁ * RHS_inner) :=
      Finset.sum_le_sum (fun i' _ => h_per_i_bound i')
    refine (add_le_add h_uChart_le_RHS h_sum_le).trans ?_
    rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have h_ofReal_C' :
        ENNReal.ofReal C' =
          1 + ((Module.finrank ℝ E : ℕ) : ℝ≥0∞)
            + ((Module.finrank ℝ E : ℕ) : ℝ≥0∞) ^ 2 * ENNReal.ofReal C₁ := by
      rw [hC'_def]
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by norm_num) (Nat.cast_nonneg _),
        ENNReal.ofReal_one, ENNReal.ofReal_natCast,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_natCast]
    rw [h_ofReal_C']
    simp only [nsmul_eq_mul]
    exact le_of_eq (by ring)
  have h_global_Lp : MemLp P 2
      ((volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)) := by
    rw [hP_def]
    exact eigenvectorChartIteratedPartial_memLp_volume
      (I := I) (M := M) g r s i α P₀ m directions
  have h_ae_zero :
      P =ᵐ[(volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α \ K)] 0 := by
    rw [hP_def, hK_def]
    exact eigenvectorChartIteratedPartial_ae_zero_off_chartPouKernel
      (I := I) (M := M) g r s i α P₀ m directions
  obtain ⟨K_prom, hK_prom_pos, hK_prom_bound⟩ :=
    wkpNorm_le_of_memWkp_precompact_of_ae_zero_off_compact
      (d := Module.finrank ℝ E) (k := 2) (p := 2)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
      h_chart_open hΩ''_open hK_compact hK_in_Ω'' h_closureΩ''_in_chart
      h_ae_zero (hD_u_chart_P ▸ h_uChart_memWkp_two_Ω'')
  refine ⟨K_prom * C', mul_pos hK_prom_pos hC'_pos, ?_⟩
  calc DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) 2 2 P
          (chartTargetEuclid (I := I) (M := M) α)
      ≤ ENNReal.ofReal K_prom *
          DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
            (d := Module.finrank ℝ E) 2 2 P Ω'' := hK_prom_bound
    _ = ENNReal.ofReal K_prom *
          DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
            (d := Module.finrank ℝ E) 2 2 D.uChart Ω'' := by
        rw [hD_u_chart_P]
    _ ≤ ENNReal.ofReal K_prom * (ENNReal.ofReal C' * RHS_inner) :=
        mul_le_mul_right h_interior_bound _
    _ = ENNReal.ofReal (K_prom * C') * RHS_inner := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hK_prom_pos.le]


omit [CompleteSpace E] in
theorem eigenvectorChartIteratedPartial_wkpNorm_two_two_le_uniform
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) {m : ℕ} :
    ∃ C : ℝ, 0 < C ∧
      ∀ (i : TensorEigenIdx (I := I) (M := M) g r s)
        (directions : Fin m → Fin (Module.finrank ℝ E))
        (D_m : EigenvectorIteratedTensorChartBilinearData (I := I) (M := M)
          g r s i α P₀ m)
        (_h_dir : D_m.directions = directions)
        (h_parent : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
          (d := Module.finrank ℝ E) (m + 1) 2
          (eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀)
          (chartTargetEuclid (I := I) (M := M) α)),
        DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
          (d := Module.finrank ℝ E) 2 2
          (eigenvectorChartIteratedPartial (I := I) (M := M)
            g r s i α P₀ m directions)
          (chartTargetEuclid (I := I) (M := M) α)
        ∧ DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
            (d := Module.finrank ℝ E) 2 2
            (eigenvectorChartIteratedPartial (I := I) (M := M)
              g r s i α P₀ m directions)
            (chartTargetEuclid (I := I) (M := M) α)
          ≤ ENNReal.ofReal C *
              (DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
                (d := Module.finrank ℝ E) 1 2
                (eigenvectorChartIteratedPartial (I := I) (M := M)
                  g r s i α P₀ m directions)
                (chartTargetEuclid (I := I) (M := M) α)
              + eLpNorm
                  ((EigenvectorIteratedTensorChartBilinearData.toTensorChartBilinearH1ComplData
                      (I := I) (M := M) g r s i α P₀ D_m h_parent).fChart)
                  2 ((chartPulledWeightedMeasure (I := I) g α).restrict
                      (chartTargetEuclid (I := I) (M := M) α))) := by
  classical
  set K : Set EuclN := chartPouKernel (I := I) (M := M) α with hK_def
  have hK_compact : IsCompact K := chartPouKernel_isCompact (I := I) (M := M) α
  have hK_meas : MeasurableSet K :=
    chartPouKernel_measurableSet (I := I) (M := M) α
  have hK_in : K ⊆ chartTargetEuclid (I := I) (M := M) α :=
    chartPouKernel_subset_chartTargetEuclid (I := I) (M := M) α
  have h_chart_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  obtain ⟨R_α, hR_α_pos, hR_α_subset⟩ :=
    hK_compact.exists_cthickening_subset_open h_chart_open hK_in
  set Ω'' : Set EuclN := Metric.thickening (R_α / 2) K with hΩ''_def
  have hΩ''_open : IsOpen Ω'' := Metric.isOpen_thickening
  have h_half_pos : 0 < R_α / 2 := by positivity
  have hK_in_Ω'' : K ⊆ Ω'' := Metric.self_subset_thickening h_half_pos K
  have h_closureΩ''_sub : closure Ω'' ⊆ Metric.cthickening (R_α / 2) K :=
    closure_minimal (Metric.thickening_subset_cthickening _ _)
      Metric.isClosed_cthickening
  have h_cthick_half_in_chart : Metric.cthickening (R_α / 2) K ⊆
      chartTargetEuclid (I := I) (M := M) α := by
    have hle : (R_α / 2) ≤ R_α := by linarith
    exact (Metric.cthickening_mono hle K).trans hR_α_subset
  have h_closureΩ''_in_chart :
      closure Ω'' ⊆ chartTargetEuclid (I := I) (M := M) α :=
    h_closureΩ''_sub.trans h_cthick_half_in_chart
  have hΩ''_compact_closure : IsCompact (closure Ω'') :=
    hK_compact.cthickening.of_isClosed_subset isClosed_closure h_closureΩ''_sub
  have hΩ''_in_chart : Ω'' ⊆ chartTargetEuclid (I := I) (M := M) α :=
    fun y hy => h_closureΩ''_in_chart (subset_closure hy)
  set R₀ : ℝ := R_α / 4 with hR₀_def
  have hR₀_pos : 0 < R₀ := by positivity
  have h_room : Metric.cthickening R₀ (closure Ω'') ⊆
      chartTargetEuclid (I := I) (M := M) α := by
    have h1 : Metric.cthickening R₀ (closure Ω'') ⊆
        Metric.cthickening R₀ (Metric.cthickening (R_α / 2) K) :=
      Metric.cthickening_subset_of_subset _ h_closureΩ''_sub
    have h2 : Metric.cthickening R₀ (Metric.cthickening (R_α / 2) K) ⊆
        Metric.cthickening (R₀ + R_α / 2) K := by
      apply Metric.cthickening_cthickening_subset
      · positivity
      · positivity
    have h3 : Metric.cthickening (R₀ + R_α / 2) K ⊆
        Metric.cthickening R_α K := by
      have hle : R₀ + R_α / 2 ≤ R_α := by rw [hR₀_def]; linarith
      exact Metric.cthickening_mono hle K
    exact ((h1.trans h2).trans h3).trans hR_α_subset
  set K_Ω : Set EuclN := closure Ω'' with hK_Ω_def
  have hK_Ω_compact : IsCompact K_Ω := hΩ''_compact_closure
  set ε : ℝ := R₀ / 16 with hε_def
  have hε_pos : 0 < ε := by positivity
  set Ω' : Set EuclN := Metric.thickening (8 * ε) K_Ω with hΩ'_def
  have hΩ'_open : IsOpen Ω' := Metric.isOpen_thickening
  have h_closureΩ'_sub : closure Ω' ⊆ Metric.cthickening (8 * ε) K_Ω :=
    closure_minimal (Metric.thickening_subset_cthickening _ _)
      Metric.isClosed_cthickening
  have h_cthick_eight_ε_in_chart : Metric.cthickening (8 * ε) K_Ω ⊆
      chartTargetEuclid (I := I) (M := M) α := by
    have hle : (8 * ε) ≤ R₀ := by rw [hε_def]; linarith
    exact (Metric.cthickening_mono hle K_Ω).trans h_room
  have h_closureΩ'_in_chart :
      closure Ω' ⊆ chartTargetEuclid (I := I) (M := M) α :=
    h_closureΩ'_sub.trans h_cthick_eight_ε_in_chart
  have hΩ'_compact_closure : IsCompact (closure Ω') :=
    hK_Ω_compact.cthickening.of_isClosed_subset isClosed_closure h_closureΩ'_sub
  set K_η : Set EuclN := Metric.cthickening (3 * ε) K_Ω with hK_η_def
  have hK_η_compact : IsCompact K_η := hK_Ω_compact.cthickening
  set Ω_η : Set EuclN := Metric.thickening (5 * ε) K_Ω with hΩ_η_def
  have hΩ_η_open : IsOpen Ω_η := Metric.isOpen_thickening
  have hK_η_in_Ω_η : K_η ⊆ Ω_η :=
    Metric.cthickening_subset_thickening' (by positivity) (by linarith) K_Ω
  obtain ⟨_δ_η, η, _hδ_η_pos, _hδ_η_sub_Ωη, hη_smooth, hη_support, hη_range,
      hη_one_on_cthick_K_η, hη_tsupp_in_Ω_η⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.exists_smooth_cutoff_with_neighborhood
      (d := Module.finrank ℝ E) hK_η_compact hΩ_η_open hK_η_in_Ω_η
  obtain ⟨N, hN_pos, h_fderiv_eta⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Chart.exists_grad_bound_of_compactSupport_smooth
      hη_smooth hη_support
  have hN_nn : 0 ≤ N := hN_pos.le
  have hη_one_on_K_η : ∀ x ∈ K_η, η x = 1 := fun x hx =>
    hη_one_on_cthick_K_η x (Metric.self_subset_cthickening _ hx)
  have hΩ''_sub_K_η : Ω'' ⊆ K_η := by
    intro y hy
    exact Metric.self_subset_cthickening _ (subset_closure hy)
  have hη_one_on_Ω'' : ∀ x ∈ Ω'', η x = 1 :=
    fun x hx => hη_one_on_K_η x (hΩ''_sub_K_η hx)
  have hη_in_Ω' : tsupport η ⊆ Ω' := by
    refine hη_tsupp_in_Ω_η.trans ?_
    rw [hΩ_η_def, hΩ'_def]
    intro y hy
    refine Metric.mem_thickening_iff_infEDist_lt.mpr ?_
    have h := Metric.mem_thickening_iff_infEDist_lt.mp hy
    exact lt_of_lt_of_le h (ENNReal.ofReal_le_ofReal (by linarith))
  have hh_support_in_Ω' : ∀ {h : ℝ}, |h| ≤ ε →
      Metric.cthickening |h| (tsupport η) ⊆ Ω' := by
    intro h hh
    have h_tsupp_in_cthick_5ε : tsupport η ⊆ Metric.cthickening (5 * ε) K_Ω := by
      refine hη_tsupp_in_Ω_η.trans ?_
      rw [hΩ_η_def]
      exact Metric.thickening_subset_cthickening _ _
    by_cases h_abs : |h| ≤ 0
    · have hh_zero : |h| = 0 := le_antisymm h_abs (abs_nonneg _)
      have hcth_zero : Metric.cthickening |h| (tsupport η) = tsupport η := by
        rw [hh_zero, Metric.cthickening_zero]
        exact (isClosed_tsupport η).closure_eq
      rw [hcth_zero]
      exact hη_in_Ω'
    · have h_abs_pos : 0 < |h| := not_le.mp h_abs
      have h1 : Metric.cthickening |h| (tsupport η) ⊆
          Metric.cthickening |h| (Metric.cthickening (5 * ε) K_Ω) :=
        Metric.cthickening_subset_of_subset _ h_tsupp_in_cthick_5ε
      have h2 : Metric.cthickening |h| (Metric.cthickening (5 * ε) K_Ω) ⊆
          Metric.cthickening (|h| + 5 * ε) K_Ω :=
        Metric.cthickening_cthickening_subset h_abs_pos.le (by positivity) K_Ω
      have h_le : |h| + 5 * ε < 8 * ε := by nlinarith [hε_pos]
      have h3 : Metric.cthickening (|h| + 5 * ε) K_Ω ⊆ Ω' := by
        rw [hΩ'_def]
        exact Metric.cthickening_subset_thickening' (by linarith) h_le K_Ω
      exact (h1.trans h2).trans h3
  have h_room_ε : Metric.cthickening ε (closure Ω'') ⊆
      chartTargetEuclid (I := I) (M := M) α :=
    (Metric.cthickening_mono (by rw [hε_def]; linarith) (closure Ω'')).trans h_room
  obtain ⟨C_geom, hC_geom_nn, hC_geom⟩ :=
    tensor_h2_chart_local_of_data_quantitative (I := I) (M := M) (g := g)
      (α := α) (r := r) (s := s) (P₀ := P₀)
      hη_smooth hη_support hη_range hN_nn h_fderiv_eta hΩ'_open h_closureΩ'_in_chart
      hΩ'_compact_closure hη_in_Ω' hε_pos hh_support_in_Ω' hη_one_on_Ω''
      hΩ''_open hΩ''_compact_closure h_room_ε
  clear_value K Ω'' Ω'
  obtain ⟨c_d, hc_d_nn, h_fchart_density_uniform⟩ :=
    eLpNorm_volume_restrict_compact_le_weighted_uniform (I := I) (M := M) g α
      hΩ'_compact_closure hΩ'_compact_closure.isClosed.measurableSet
      h_closureΩ'_in_chart
  obtain ⟨K_prom, hK_prom_pos, hK_prom_bound_uniform⟩ :=
    wkpNorm_le_of_memWkp_precompact_of_ae_zero_off_compact_uniform
      (d := Module.finrank ℝ E) (k := 2) (p := 2)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
      h_chart_open hΩ''_open hK_compact hK_in_Ω'' h_closureΩ''_in_chart
  set C_geom_max : ℝ :=
    ∑ i' : Fin (Module.finrank ℝ E), ∑ k' : Fin (Module.finrank ℝ E),
      C_geom i' k' with hC_geom_max_def
  have hC_geom_max_nn : 0 ≤ C_geom_max := by
    rw [hC_geom_max_def]
    exact Finset.sum_nonneg fun i' _ =>
      Finset.sum_nonneg fun k' _ => hC_geom_nn i' k'
  have hC_geom_le_max : ∀ i' k', C_geom i' k' ≤ C_geom_max := by
    intro i' k'
    rw [hC_geom_max_def]
    have h_inner : C_geom i' k' ≤
        ∑ k'' : Fin (Module.finrank ℝ E), C_geom i' k'' :=
      Finset.single_le_sum (fun k'' _ => hC_geom_nn i' k'')
        (Finset.mem_univ k')
    have h_outer : (∑ k'' : Fin (Module.finrank ℝ E), C_geom i' k'') ≤
        ∑ i'' : Fin (Module.finrank ℝ E),
          ∑ k'' : Fin (Module.finrank ℝ E), C_geom i'' k'' :=
      Finset.single_le_sum
        (fun i'' _ => Finset.sum_nonneg fun k'' _ => hC_geom_nn i'' k'')
        (Finset.mem_univ i')
    exact h_inner.trans h_outer
  set C₂ : ℝ :=
    Real.sqrt (((Module.finrank ℝ E : ℕ) : ℝ) + 1 + c_d ^ 2) with hC₂_def
  have hC₂_nn : 0 ≤ C₂ := Real.sqrt_nonneg _
  set C₁ : ℝ := C_geom_max * C₂ with hC₁_def
  have hC₁_nn : 0 ≤ C₁ := mul_nonneg hC_geom_max_nn hC₂_nn
  set C' : ℝ :=
    1 + ((Module.finrank ℝ E : ℕ) : ℝ)
      + ((Module.finrank ℝ E : ℕ) : ℝ) ^ 2 * C₁ with hC'_def
  have hC'_pos : 0 < C' := by
    rw [hC'_def]
    have h1 : (0 : ℝ) ≤ ((Module.finrank ℝ E : ℕ) : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ ((Module.finrank ℝ E : ℕ) : ℝ) ^ 2 * C₁ :=
      mul_nonneg (by positivity) hC₁_nn
    linarith
  refine ⟨K_prom * C', mul_pos hK_prom_pos hC'_pos, ?_⟩
  intro i directions D_m h_dir h_parent
  set D : TensorChartBilinearH1ComplData (I := I) (M := M) g r s α P₀ :=
    EigenvectorIteratedTensorChartBilinearData.toTensorChartBilinearH1ComplData
      (I := I) (M := M) g r s i α P₀ D_m h_parent
    with hD_def
  have hD_u_chart : D.uChart =
      eigenvectorChartIteratedPartial (I := I) (M := M)
        g r s i α P₀ m D_m.directions := rfl
  have h_first :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) 2 2
        (eigenvectorChartIteratedPartial (I := I) (M := M)
          g r s i α P₀ m directions)
        (chartTargetEuclid (I := I) (M := M) α) :=
    eigenvectorChartIteratedPartial_memWkp_two_two
      g r s i α P₀ directions D_m h_dir h_parent
  set P : EuclN → ℝ :=
    eigenvectorChartIteratedPartial (I := I) (M := M)
      g r s i α P₀ m directions with hP_def
  have hD_u_chart_P : D.uChart = P := by rw [hD_u_chart, hP_def, h_dir]
  have hD_weak_partial : ∀ j,
      D.weakPartial j =
        DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          2 j P (chartTargetEuclid (I := I) (M := M) α) := by
    intro j
    rw [hP_def]
    change DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
        2 j (eigenvectorChartIteratedPartial (I := I) (M := M)
          g r s i α P₀ m D_m.directions)
        (chartTargetEuclid (I := I) (M := M) α) = _
    rw [h_dir]
  have hD_f_chart : D.fChart = D_m.diffChartForcing := rfl
  refine ⟨h_first, ?_⟩
  obtain ⟨h_uChart_memW1p, h_wp_memW1p⟩ :=
    tensorChartBilinear_chartComponent_and_weakPartials_memW1p
      (g := g) (r := r) (s := s) (α := α) (P₀ := P₀) D
      hΩ''_open hΩ''_compact_closure hR₀_pos h_room
  have h_uChart_memWkp_two_Ω'' :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) 2 2 D.uChart Ω'' := by
    refine ⟨h_uChart_memW1p, fun j => ?_⟩
    have h_dwp_weak_uChart_Ω'' : DeGiorgi.HasWeakPartialDeriv
        (d := Module.finrank ℝ E) j (D.weakPartial j) D.uChart Ω'' :=
      DeGiorgi.HasWeakPartialDeriv.restrict hΩ''_open hΩ''_in_chart
        (D.weak_partial_isWeakPartial j)
    have h_chosen_partial : DeGiorgi.HasWeakPartialDeriv
        (d := Module.finrank ℝ E) j
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          2 j D.uChart Ω'') D.uChart Ω'' :=
      DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero_isWeakPartial_of_mem
        h_uChart_memW1p j
    have h_chosen_local : MeasureTheory.LocallyIntegrable
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          2 j D.uChart Ω'') ((volume : Measure EuclN).restrict Ω'') :=
      (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero_memLp_of_mem
        h_uChart_memW1p j).locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have h_dwp_local : MeasureTheory.LocallyIntegrable (D.weakPartial j)
        ((volume : Measure EuclN).restrict Ω'') :=
      (h_wp_memW1p j).1.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have h_ae :
        DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          2 j D.uChart Ω'' =ᵐ[(volume : Measure EuclN).restrict Ω'']
            D.weakPartial j :=
      DeGiorgi.HasWeakPartialDeriv.ae_eq hΩ''_open h_chosen_partial
        h_dwp_weak_uChart_Ω'' h_chosen_local h_dwp_local
    rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.one_iff_memW1p]
    exact (DifferentialGeometry.Analysis.Sobolev.Euclidean.MemW1p_congr_ae
      hΩ''_open h_ae.symm).mp (h_wp_memW1p j)
  set RHS_inner : ℝ≥0∞ :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
      (d := Module.finrank ℝ E) 1 2 P (chartTargetEuclid (I := I) (M := M) α)
    + eLpNorm D.fChart 2
        ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α)) with hRHS_inner_def
  have h_P_W1 :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) 1 2 P
        (chartTargetEuclid (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.le_of_le
      (by norm_num : (1 : ℕ) ≤ 2) h_first
  have h_wkpNorm1_finite :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) 1 2 P
        (chartTargetEuclid (I := I) (M := M) α) < ⊤ :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_lt_top_of_memWkp
      h_P_W1
  have h_fchart_memLp :
      MemLp D.fChart 2
        ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α)) := by
    rw [hD_f_chart]
    exact D_m.fChartEffective_memLp_weighted
  have h_fchart_eLpNorm_finite :
      eLpNorm D.fChart 2
        ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α)) ≠ ⊤ :=
    h_fchart_memLp.eLpNorm_lt_top.ne
  set A : ℝ :=
    (DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
      (d := Module.finrank ℝ E) 1 2 P
      (chartTargetEuclid (I := I) (M := M) α)).toReal with hA_def
  set B : ℝ :=
    (eLpNorm D.fChart 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α))).toReal with hB_def
  have hA_nn : 0 ≤ A := ENNReal.toReal_nonneg
  have hB_nn : 0 ≤ B := ENNReal.toReal_nonneg
  have h_ofReal_A_le :
      ENNReal.ofReal A ≤
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) 1 2 P
          (chartTargetEuclid (I := I) (M := M) α) := by
    rw [hA_def]; exact ENNReal.ofReal_toReal_le
  have h_ofReal_B_le :
      ENNReal.ofReal B ≤
        eLpNorm D.fChart 2
          ((chartPulledWeightedMeasure (I := I) g α).restrict
            (chartTargetEuclid (I := I) (M := M) α)) := by
    rw [hB_def]; exact ENNReal.ofReal_toReal_le
  have h_ofReal_AB_le_RHS :
      ENNReal.ofReal A + ENNReal.ofReal B ≤ RHS_inner := by
    rw [hRHS_inner_def]
    exact add_le_add h_ofReal_A_le h_ofReal_B_le
  have h_fchart_density :
      eLpNorm D.fChart 2 ((volume : Measure EuclN).restrict (closure Ω')) ≤
        ENNReal.ofReal c_d *
          eLpNorm D.fChart 2
            ((chartPulledWeightedMeasure (I := I) g α).restrict
              (chartTargetEuclid (I := I) (M := M) α)) :=
    h_fchart_density_uniform D.fChart
  have h_restrict_mono :
      (volume : Measure EuclN).restrict (closure Ω') ≤
        (volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α) :=
    Measure.restrict_mono h_closureΩ'_in_chart (le_refl (volume : Measure EuclN))
  have h_wp_eLpNorm_le : ∀ l,
      eLpNorm (D.weakPartial l) 2
          ((volume : Measure EuclN).restrict (closure Ω')) ≤
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) 1 2 P
          (chartTargetEuclid (I := I) (M := M) α) := by
    intro l
    have h_mono :
        eLpNorm (D.weakPartial l) 2
            ((volume : Measure EuclN).restrict (closure Ω')) ≤
          eLpNorm (D.weakPartial l) 2
            ((volume : Measure EuclN).restrict
              (chartTargetEuclid (I := I) (M := M) α)) :=
      eLpNorm_mono_measure _ h_restrict_mono
    have h_eq :
        eLpNorm (D.weakPartial l) 2
            ((volume : Measure EuclN).restrict
              (chartTargetEuclid (I := I) (M := M) α)) =
          DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
            (d := Module.finrank ℝ E) 0 2
            (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
              2 l P (chartTargetEuclid (I := I) (M := M) α))
            (chartTargetEuclid (I := I) (M := M) α) := by
      rw [hD_weak_partial l,
        DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_zero]
    have h_chosen_le :
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
            (d := Module.finrank ℝ E) 0 2
            (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
              2 l P (chartTargetEuclid (I := I) (M := M) α))
            (chartTargetEuclid (I := I) (M := M) α) ≤
          DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
            (d := Module.finrank ℝ E) 1 2 P
            (chartTargetEuclid (I := I) (M := M) α) :=
      DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_chosenWeakPartial_le
        0 P l
    exact h_mono.trans (h_eq ▸ h_chosen_le)
  have h_uChart_eLpNorm_le :
      eLpNorm D.uChart 2
          ((volume : Measure EuclN).restrict (closure Ω')) ≤
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) 1 2 P
          (chartTargetEuclid (I := I) (M := M) α) := by
    have h_mono :
        eLpNorm D.uChart 2
            ((volume : Measure EuclN).restrict (closure Ω')) ≤
          eLpNorm D.uChart 2
            ((volume : Measure EuclN).restrict
              (chartTargetEuclid (I := I) (M := M) α)) :=
      eLpNorm_mono_measure _ h_restrict_mono
    rw [hD_u_chart_P] at h_mono ⊢
    exact h_mono.trans
      (DifferentialGeometry.Analysis.Sobolev.Euclidean.eLpNorm_le_wkpNorm
        1 2 (chartTargetEuclid (I := I) (M := M) α) P)
  have h_wp_toReal_le : ∀ l,
      (eLpNorm (D.weakPartial l) 2
          ((volume : Measure EuclN).restrict (closure Ω'))).toReal ≤ A := by
    intro l
    rw [hA_def]
    exact ENNReal.toReal_mono h_wkpNorm1_finite.ne (h_wp_eLpNorm_le l)
  have h_uChart_toReal_le :
      (eLpNorm D.uChart 2
          ((volume : Measure EuclN).restrict (closure Ω'))).toReal ≤ A := by
    rw [hA_def]
    exact ENNReal.toReal_mono h_wkpNorm1_finite.ne h_uChart_eLpNorm_le
  have h_fchart_toReal_le :
      (eLpNorm D.fChart 2
          ((volume : Measure EuclN).restrict (closure Ω'))).toReal ≤ c_d * B := by
    have h_rhs_ne_top :
        ENNReal.ofReal c_d *
            eLpNorm D.fChart 2
              ((chartPulledWeightedMeasure (I := I) g α).restrict
                (chartTargetEuclid (I := I) (M := M) α)) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top h_fchart_eLpNorm_finite
    have h_toReal := ENNReal.toReal_mono h_rhs_ne_top h_fchart_density
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_d_nn, ← hB_def] at h_toReal
  have h_sqrt_data_le :
      Real.sqrt (
        (∑ l : Fin (Module.finrank ℝ E),
          (eLpNorm (D.weakPartial l) 2
            ((volume : Measure EuclN).restrict (closure Ω'))).toReal ^ 2)
        + (eLpNorm D.uChart 2
            ((volume : Measure EuclN).restrict (closure Ω'))).toReal ^ 2
        + (eLpNorm D.fChart 2
            ((volume : Measure EuclN).restrict (closure Ω'))).toReal ^ 2)
      ≤ C₂ * (A + B) := by
    rw [hC₂_def]
    exact sqrt_geometricEnergy_le hA_nn hB_nn hc_d_nn
      (fun l => ENNReal.toReal_nonneg) h_wp_toReal_le
      ENNReal.toReal_nonneg h_uChart_toReal_le
      ENNReal.toReal_nonneg h_fchart_toReal_le
  have h_gik_bound : ∀ i' k' : Fin (Module.finrank ℝ E),
      ∃ g_ik : EuclN → ℝ,
        MemLp g_ik 2 ((volume : Measure EuclN).restrict Ω'') ∧
        DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) k' g_ik
          (D.weakPartial i') Ω'' ∧
        eLpNorm g_ik 2 ((volume : Measure EuclN).restrict Ω'') ≤
          ENNReal.ofReal C₁ * RHS_inner := by
    intro i' k'
    obtain ⟨g_ik, hg_ik_memLp, hg_ik_weak, hg_ik_norm⟩ := hC_geom D i' k'
    refine ⟨g_ik, hg_ik_memLp, hg_ik_weak, ?_⟩
    have h_real_le :
        C_geom i' k' * Real.sqrt (
          (∑ l : Fin (Module.finrank ℝ E),
            (eLpNorm (D.weakPartial l) 2
              ((volume : Measure EuclN).restrict (closure Ω'))).toReal ^ 2)
          + (eLpNorm D.uChart 2
              ((volume : Measure EuclN).restrict (closure Ω'))).toReal ^ 2
          + (eLpNorm D.fChart 2
              ((volume : Measure EuclN).restrict (closure Ω'))).toReal ^ 2)
        ≤ C₁ * (A + B) := by
      have h_sqrt_nn : 0 ≤ Real.sqrt (
          (∑ l : Fin (Module.finrank ℝ E),
            (eLpNorm (D.weakPartial l) 2
              ((volume : Measure EuclN).restrict (closure Ω'))).toReal ^ 2)
          + (eLpNorm D.uChart 2
              ((volume : Measure EuclN).restrict (closure Ω'))).toReal ^ 2
          + (eLpNorm D.fChart 2
              ((volume : Measure EuclN).restrict (closure Ω'))).toReal ^ 2) :=
        Real.sqrt_nonneg _
      have h_AB_nn : 0 ≤ A + B := by linarith
      calc C_geom i' k' * Real.sqrt _
          ≤ C_geom i' k' * (C₂ * (A + B)) :=
            mul_le_mul_of_nonneg_left h_sqrt_data_le (hC_geom_nn i' k')
        _ ≤ C_geom_max * (C₂ * (A + B)) :=
            mul_le_mul_of_nonneg_right (hC_geom_le_max i' k')
              (mul_nonneg hC₂_nn h_AB_nn)
        _ = C₁ * (A + B) := by rw [hC₁_def]; ring
    refine hg_ik_norm.trans ?_
    calc ENNReal.ofReal (C_geom i' k' * Real.sqrt _)
        ≤ ENNReal.ofReal (C₁ * (A + B)) := ENNReal.ofReal_le_ofReal h_real_le
      _ = ENNReal.ofReal C₁ * (ENNReal.ofReal A + ENNReal.ofReal B) := by
          rw [ENNReal.ofReal_mul hC₁_nn, ENNReal.ofReal_add hA_nn hB_nn]
      _ ≤ ENNReal.ofReal C₁ * RHS_inner :=
          mul_le_mul_right h_ofReal_AB_le_RHS _
  have h_chosen_ae_wp : ∀ i' : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          2 i' D.uChart Ω''
        =ᵐ[(volume : Measure EuclN).restrict Ω''] D.weakPartial i' := by
    intro i'
    have h_dwp_weak_uChart_Ω'' : DeGiorgi.HasWeakPartialDeriv
        (d := Module.finrank ℝ E) i' (D.weakPartial i') D.uChart Ω'' :=
      DeGiorgi.HasWeakPartialDeriv.restrict hΩ''_open hΩ''_in_chart
        (D.weak_partial_isWeakPartial i')
    have h_chosen_partial : DeGiorgi.HasWeakPartialDeriv
        (d := Module.finrank ℝ E) i'
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          2 i' D.uChart Ω'') D.uChart Ω'' :=
      DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero_isWeakPartial_of_mem
        h_uChart_memW1p i'
    have h_chosen_local : MeasureTheory.LocallyIntegrable
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          2 i' D.uChart Ω'') ((volume : Measure EuclN).restrict Ω'') :=
      (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero_memLp_of_mem
        h_uChart_memW1p i').locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have h_dwp_local : MeasureTheory.LocallyIntegrable (D.weakPartial i')
        ((volume : Measure EuclN).restrict Ω'') :=
      (h_wp_memW1p i').1.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    exact DeGiorgi.HasWeakPartialDeriv.ae_eq hΩ''_open h_chosen_partial
      h_dwp_weak_uChart_Ω'' h_chosen_local h_dwp_local
  have h_per_i_bound : ∀ i' : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) 1 2
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
            2 i' D.uChart Ω'') Ω''
        ≤ RHS_inner +
          ∑ _k' : Fin (Module.finrank ℝ E), ENNReal.ofReal C₁ * RHS_inner := by
    intro i'
    rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_congr_ae
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ''_open (h_chosen_ae_wp i')]
    rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_succ_eq_eLpNorm_add_sum_partial
      0 2 Ω'' (D.weakPartial i')]
    refine add_le_add ?_ (Finset.sum_le_sum (fun k' _ => ?_))
    · have h_mono :
          eLpNorm (D.weakPartial i') 2
              ((volume : Measure EuclN).restrict Ω'') ≤
            eLpNorm (D.weakPartial i') 2
              ((volume : Measure EuclN).restrict
                (chartTargetEuclid (I := I) (M := M) α)) :=
        eLpNorm_mono_measure _
          (Measure.restrict_mono hΩ''_in_chart
            (le_refl (volume : Measure EuclN)))
      have h_wp_eq :
          eLpNorm (D.weakPartial i') 2
              ((volume : Measure EuclN).restrict
                (chartTargetEuclid (I := I) (M := M) α)) =
            DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
              (d := Module.finrank ℝ E) 0 2
              (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
                2 i' P (chartTargetEuclid (I := I) (M := M) α))
              (chartTargetEuclid (I := I) (M := M) α) := by
        rw [hD_weak_partial i',
          DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_zero]
      have h_chosen_le :
          DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
              (d := Module.finrank ℝ E) 0 2
              (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
                2 i' P (chartTargetEuclid (I := I) (M := M) α))
              (chartTargetEuclid (I := I) (M := M) α) ≤
            DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
              (d := Module.finrank ℝ E) 1 2 P
              (chartTargetEuclid (I := I) (M := M) α) :=
        DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_chosenWeakPartial_le
          0 P i'
      have h_le_wkpNorm1 :
          eLpNorm (D.weakPartial i') 2
              ((volume : Measure EuclN).restrict Ω'') ≤
            DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
              (d := Module.finrank ℝ E) 1 2 P
              (chartTargetEuclid (I := I) (M := M) α) :=
        h_mono.trans (h_wp_eq ▸ h_chosen_le)
      exact h_le_wkpNorm1.trans (by rw [hRHS_inner_def]; exact le_self_add)
    · rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_zero]
      obtain ⟨g_ik, hg_ik_memLp, hg_ik_weak, hg_ik_bd⟩ := h_gik_bound i' k'
      have h_chosen_partial : DeGiorgi.HasWeakPartialDeriv
          (d := Module.finrank ℝ E) k'
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
            2 k' (D.weakPartial i') Ω'') (D.weakPartial i') Ω'' :=
        DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero_isWeakPartial_of_mem
          (h_wp_memW1p i') k'
      have h_chosen_local : MeasureTheory.LocallyIntegrable
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
            2 k' (D.weakPartial i') Ω'') ((volume : Measure EuclN).restrict Ω'') :=
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero_memLp_of_mem
          (h_wp_memW1p i') k').locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      have h_g_ik_local : MeasureTheory.LocallyIntegrable g_ik
          ((volume : Measure EuclN).restrict Ω'') :=
        hg_ik_memLp.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      have h_ae :
          DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
              2 k' (D.weakPartial i') Ω''
            =ᵐ[(volume : Measure EuclN).restrict Ω''] g_ik :=
        DeGiorgi.HasWeakPartialDeriv.ae_eq hΩ''_open h_chosen_partial hg_ik_weak
          h_chosen_local h_g_ik_local
      rw [eLpNorm_congr_ae h_ae]
      exact hg_ik_bd
  have h_interior_bound :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) 2 2 D.uChart Ω''
        ≤ ENNReal.ofReal C' * RHS_inner := by
    rw [show (2 : ℕ) = 1 + 1 from rfl,
      DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_succ_eq_eLpNorm_add_sum_partial
        1 2 Ω'' D.uChart]
    have h_uChart_le_RHS :
        eLpNorm D.uChart 2 ((volume : Measure EuclN).restrict Ω'') ≤
          RHS_inner := by
      have h_mono :
          eLpNorm D.uChart 2 ((volume : Measure EuclN).restrict Ω'') ≤
            eLpNorm D.uChart 2
              ((volume : Measure EuclN).restrict
                (chartTargetEuclid (I := I) (M := M) α)) :=
        eLpNorm_mono_measure _
          (Measure.restrict_mono hΩ''_in_chart
            (le_refl (volume : Measure EuclN)))
      rw [hD_u_chart_P] at h_mono ⊢
      have h_le_wkpNorm1 :
          eLpNorm P 2 ((volume : Measure EuclN).restrict
              (chartTargetEuclid (I := I) (M := M) α)) ≤
            DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
              (d := Module.finrank ℝ E) 1 2 P
              (chartTargetEuclid (I := I) (M := M) α) :=
        DifferentialGeometry.Analysis.Sobolev.Euclidean.eLpNorm_le_wkpNorm
          1 2 (chartTargetEuclid (I := I) (M := M) α) P
      calc eLpNorm P 2 ((volume : Measure EuclN).restrict Ω'')
          ≤ eLpNorm P 2 ((volume : Measure EuclN).restrict
              (chartTargetEuclid (I := I) (M := M) α)) := h_mono
        _ ≤ DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
              (d := Module.finrank ℝ E) 1 2 P
              (chartTargetEuclid (I := I) (M := M) α) := h_le_wkpNorm1
        _ ≤ RHS_inner := by rw [hRHS_inner_def]; exact le_self_add
    have h_sum_le :
        (∑ i' : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
            (d := Module.finrank ℝ E) 1 2
            (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
              2 i' D.uChart Ω'') Ω'')
          ≤ ∑ _i' : Fin (Module.finrank ℝ E),
              (RHS_inner +
                ∑ _k' : Fin (Module.finrank ℝ E),
                  ENNReal.ofReal C₁ * RHS_inner) :=
      Finset.sum_le_sum (fun i' _ => h_per_i_bound i')
    refine (add_le_add h_uChart_le_RHS h_sum_le).trans ?_
    rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have h_ofReal_C' :
        ENNReal.ofReal C' =
          1 + ((Module.finrank ℝ E : ℕ) : ℝ≥0∞)
            + ((Module.finrank ℝ E : ℕ) : ℝ≥0∞) ^ 2 * ENNReal.ofReal C₁ := by
      rw [hC'_def]
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by norm_num) (Nat.cast_nonneg _),
        ENNReal.ofReal_one, ENNReal.ofReal_natCast,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_natCast]
    rw [h_ofReal_C']
    simp only [nsmul_eq_mul]
    exact le_of_eq (by ring)
  have h_global_Lp : MemLp P 2
      ((volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)) := by
    rw [hP_def]
    exact eigenvectorChartIteratedPartial_memLp_volume
      (I := I) (M := M) g r s i α P₀ m directions
  have h_ae_zero :
      P =ᵐ[(volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α \ K)] 0 := by
    rw [hP_def, hK_def]
    exact eigenvectorChartIteratedPartial_ae_zero_off_chartPouKernel
      (I := I) (M := M) g r s i α P₀ m directions
  have hK_prom_bound :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) 2 2 P
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal K_prom *
            DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
              (d := Module.finrank ℝ E) 2 2 P Ω'' :=
    hK_prom_bound_uniform P h_ae_zero (hD_u_chart_P ▸ h_uChart_memWkp_two_Ω'')
  calc DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) 2 2 P
          (chartTargetEuclid (I := I) (M := M) α)
      ≤ ENNReal.ofReal K_prom *
          DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
            (d := Module.finrank ℝ E) 2 2 P Ω'' := hK_prom_bound
    _ = ENNReal.ofReal K_prom *
          DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
            (d := Module.finrank ℝ E) 2 2 D.uChart Ω'' := by
        rw [hD_u_chart_P]
    _ ≤ ENNReal.ofReal K_prom * (ENNReal.ofReal C' * RHS_inner) :=
        mul_le_mul_right h_interior_bound _
    _ = ENNReal.ofReal (K_prom * C') * RHS_inner := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hK_prom_pos.le]

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/IteratedRegularity/SecondOrderSobolevBounds.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/IteratedRegularity/HigherOrderSobolevBounds.lean ======
section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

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
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Sobolev.Chart
  hiding chartTargetEuclid chartTargetEuclid_isOpen
open DifferentialGeometry.Analysis.Sobolev.Euclidean

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [CompleteSpace E] in
theorem eigenvectorChartIteratedPartial_wkpNorm_succ_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) (K j : ℕ)
    (dirs : Fin j → Fin (Module.finrank ℝ E))
    (h_w1p :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) 1 2
        (eigenvectorChartIteratedPartial (I := I) (M := M)
          g r s i α P₀ j dirs)
        (chartTargetEuclid (I := I) (M := M) α))
    (h_succ :
      ∀ a : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
          (d := Module.finrank ℝ E) (K + 1) 2
          (eigenvectorChartIteratedPartial (I := I) (M := M)
            g r s i α P₀ (j + 1) (Fin.snoc dirs a))
          (chartTargetEuclid (I := I) (M := M) α)) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) (K + 2) 2
      (eigenvectorChartIteratedPartial (I := I) (M := M)
        g r s i α P₀ j dirs)
      (chartTargetEuclid (I := I) (M := M) α)
    ∧ DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) (K + 2) 2
        (eigenvectorChartIteratedPartial (I := I) (M := M)
          g r s i α P₀ j dirs)
        (chartTargetEuclid (I := I) (M := M) α)
      ≤ DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) 1 2
          (eigenvectorChartIteratedPartial (I := I) (M := M)
            g r s i α P₀ j dirs)
          (chartTargetEuclid (I := I) (M := M) α)
        + ∑ a : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
              (d := Module.finrank ℝ E) (K + 1) 2
              (eigenvectorChartIteratedPartial (I := I) (M := M)
                g r s i α P₀ (j + 1) (Fin.snoc dirs a))
              (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  set Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) α with hΩ_def
  have h_succ_eq : ∀ a : Fin (Module.finrank ℝ E),
      eigenvectorChartIteratedPartial (I := I) (M := M)
          g r s i α P₀ (j + 1) (Fin.snoc dirs a) =
        DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          (d := Module.finrank ℝ E) 2 a
          (eigenvectorChartIteratedPartial (I := I) (M := M)
            g r s i α P₀ j dirs) Ω := by
    intro a
    rw [eigenvectorChartIteratedPartial_succ]
    have h_last : (Fin.snoc dirs a :
        Fin (j + 1) → Fin (Module.finrank ℝ E)) (Fin.last j) = a :=
      Fin.snoc_last _ _
    have h_initial : Fin.init (Fin.snoc dirs a :
        Fin (j + 1) → Fin (Module.finrank ℝ E)) = dirs := Fin.init_snoc _ _
    rw [h_last, h_initial]
  have h_mem :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) (K + 2) 2
        (eigenvectorChartIteratedPartial (I := I) (M := M)
          g r s i α P₀ j dirs)
        (chartTargetEuclid (I := I) (M := M) α) := by
    rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp_succ]
    refine ⟨?_, fun a => ?_⟩
    · rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.one_iff_memW1p]
        at h_w1p
      exact h_w1p
    · have h_next := h_succ a
      rw [h_succ_eq a] at h_next
      exact h_next
  refine ⟨h_mem, ?_⟩
  have h_rec := wkpNorm_succ_le (d := Module.finrank ℝ E)
    (K + 1) 2 Ω
    (eigenvectorChartIteratedPartial (I := I) (M := M)
      g r s i α P₀ j dirs)
  have h_idx : K + 1 + 1 = K + 2 := by ring
  rw [h_idx] at h_rec
  refine h_rec.trans (add_le_add ?_ ?_)
  · exact eLpNorm_le_wkpNorm (d := Module.finrank ℝ E) 1 2 Ω
      (eigenvectorChartIteratedPartial (I := I) (M := M)
        g r s i α P₀ j dirs)
  · refine Finset.sum_le_sum (fun a _ => ?_)
    rw [h_succ_eq a]

omit [CompleteSpace E] in
theorem eigenvectorChartIteratedPartial_wkpNorm_le_of_memWkp
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s)
    (m : ℕ) :
    ∀ (k : ℕ),
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) (k + m) 2
        (eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀)
        (chartTargetEuclid (I := I) (M := M) α) →
      ∀ (dirs : Fin m → Fin (Module.finrank ℝ E)),
        DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
          (d := Module.finrank ℝ E) k 2
          (eigenvectorChartIteratedPartial (I := I) (M := M)
            g r s i α P₀ m dirs)
          (chartTargetEuclid (I := I) (M := M) α)
        ∧ DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
            (d := Module.finrank ℝ E) k 2
            (eigenvectorChartIteratedPartial (I := I) (M := M)
              g r s i α P₀ m dirs)
            (chartTargetEuclid (I := I) (M := M) α)
          ≤ DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
              (d := Module.finrank ℝ E) (k + m) 2
              (eigenvectorChartComponentFun (I := I) (M := M)
                g r s i α P₀)
              (chartTargetEuclid (I := I) (M := M) α) := by
  induction m with
  | zero =>
      intro k h_parent _dirs
      refine ⟨?_, ?_⟩
      · simpa [eigenvectorChartIteratedPartial_zero] using h_parent
      · rw [eigenvectorChartIteratedPartial_zero, Nat.add_zero]
  | succ m ih =>
      intro k h_parent dirs
      set Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) α with hΩ_def
      have hΩ_open : IsOpen Ω := chartTargetEuclid_isOpen (I := I) (M := M) α
      have h_parent' :
          DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
            (d := Module.finrank ℝ E) ((k + 1) + m) 2
            (eigenvectorChartComponentFun (I := I) (M := M)
              g r s i α P₀)
            (chartTargetEuclid (I := I) (M := M) α) := by
        have h_eq : (k + 1) + m = k + (m + 1) := by ring
        rw [h_eq]
        exact h_parent
      obtain ⟨h_inner_mem, h_inner_norm⟩ :=
        ih (k + 1) h_parent' (Fin.init dirs)
      have h_unfold :
          eigenvectorChartIteratedPartial (I := I) (M := M)
              g r s i α P₀ (m + 1) dirs =
            DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
              (d := Module.finrank ℝ E) 2 (dirs (Fin.last m))
              (eigenvectorChartIteratedPartial (I := I) (M := M)
                g r s i α P₀ m (Fin.init dirs)) Ω :=
        eigenvectorChartIteratedPartial_succ
          g r s i α P₀ m dirs
      refine ⟨?_, ?_⟩
      · rw [h_unfold]
        exact h_inner_mem.chosenWeakPartial_mem (dirs (Fin.last m))
      · rw [h_unfold]
        have h_peel := wkpNorm_chosenWeakPartial_le (d := Module.finrank ℝ E)
          k (p := 2) (Ω := Ω)
          (eigenvectorChartIteratedPartial (I := I) (M := M)
            g r s i α P₀ m (Fin.init dirs)) (dirs (Fin.last m))
        refine h_peel.trans ?_
        have h_eq : (k + 1) + m = k + (m + 1) := by ring
        rw [h_eq] at h_inner_norm
        exact h_inner_norm

omit [CompleteSpace E] in
theorem eigenvectorChartIteratedPartial_wkpNorm_one_two_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) (m : ℕ)
    (dirs : Fin m → Fin (Module.finrank ℝ E))
    (h_parent :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) (m + 1) 2
        (eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀)
        (chartTargetEuclid (I := I) (M := M) α)) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) 1 2
      (eigenvectorChartIteratedPartial (I := I) (M := M)
        g r s i α P₀ m dirs)
      (chartTargetEuclid (I := I) (M := M) α)
    ∧ DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) 1 2
        (eigenvectorChartIteratedPartial (I := I) (M := M)
          g r s i α P₀ m dirs)
        (chartTargetEuclid (I := I) (M := M) α)
      ≤ DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) (m + 1) 2
          (eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀)
          (chartTargetEuclid (I := I) (M := M) α) := by
  have h_parent' :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) (1 + m) 2
        (eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀)
        (chartTargetEuclid (I := I) (M := M) α) := by
    have h_eq : 1 + m = m + 1 := Nat.add_comm 1 m
    rw [h_eq]
    exact h_parent
  obtain ⟨h_mem, h_norm⟩ :=
    eigenvectorChartIteratedPartial_wkpNorm_le_of_memWkp
      (I := I) (M := M) g r s i α P₀ m 1 h_parent' dirs
  refine ⟨h_mem, ?_⟩
  have h_eq : 1 + m = m + 1 := Nat.add_comm 1 m
  rw [h_eq] at h_norm
  exact h_norm

def eigenvectorIteratedW1Aggregate
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) (m : ℕ) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range (m + 1),
    ∑ idx : Fin j → Fin (Module.finrank ℝ E),
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) 1 2
        (eigenvectorChartIteratedPartial (I := I) (M := M)
          g r s i α P₀ j idx)
        (chartTargetEuclid (I := I) (M := M) α)

def eigenvectorIteratedW2Aggregate
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) (m : ℕ) : ℝ≥0∞ :=
  ∑ idx : Fin m → Fin (Module.finrank ℝ E),
    DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
      (d := Module.finrank ℝ E) 2 2
      (eigenvectorChartIteratedPartial (I := I) (M := M)
        g r s i α P₀ m idx)
      (chartTargetEuclid (I := I) (M := M) α)

omit [CompleteSpace E] in
private lemma wkpNorm_one_le_eigenvectorIteratedW1Aggregate
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) {m j : ℕ} (hj : j ≤ m)
    (dirs : Fin j → Fin (Module.finrank ℝ E)) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) 1 2
        (eigenvectorChartIteratedPartial (I := I) (M := M)
          g r s i α P₀ j dirs)
        (chartTargetEuclid (I := I) (M := M) α)
      ≤ eigenvectorIteratedW1Aggregate (I := I) (M := M)
          g r s i α P₀ m := by
  classical
  unfold eigenvectorIteratedW1Aggregate
  have hj_mem : j ∈ Finset.range (m + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun j' => ∑ idx : Fin j' → Fin (Module.finrank ℝ E),
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) 1 2
        (eigenvectorChartIteratedPartial (I := I) (M := M)
          g r s i α P₀ j' idx)
        (chartTargetEuclid (I := I) (M := M) α))
    (s := Finset.range (m + 1)) (fun _ _ => zero_le) hj_mem)
  exact Finset.single_le_sum
    (f := fun idx : Fin j → Fin (Module.finrank ℝ E) =>
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) 1 2
        (eigenvectorChartIteratedPartial (I := I) (M := M)
          g r s i α P₀ j idx)
        (chartTargetEuclid (I := I) (M := M) α))
    (s := Finset.univ) (fun _ _ => zero_le) (Finset.mem_univ dirs)

omit [CompleteSpace E] in
private lemma wkpNorm_two_le_eigenvectorIteratedW2Aggregate
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) {m : ℕ}
    (dirs : Fin m → Fin (Module.finrank ℝ E)) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) 2 2
        (eigenvectorChartIteratedPartial (I := I) (M := M)
          g r s i α P₀ m dirs)
        (chartTargetEuclid (I := I) (M := M) α)
      ≤ eigenvectorIteratedW2Aggregate (I := I) (M := M)
          g r s i α P₀ m := by
  classical
  unfold eigenvectorIteratedW2Aggregate
  exact Finset.single_le_sum
    (f := fun idx : Fin m → Fin (Module.finrank ℝ E) =>
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) 2 2
        (eigenvectorChartIteratedPartial (I := I) (M := M)
          g r s i α P₀ m idx)
        (chartTargetEuclid (I := I) (M := M) α))
    (fun _ _ => zero_le) (Finset.mem_univ dirs)

omit [CompleteSpace E] in
private theorem eigenvectorIteratedPartial_wkpNorm_gapInduction
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) (m : ℕ)
    (h_intermediate_w1p :
      ∀ (j : ℕ), j ≤ m → ∀ (idx : Fin j → Fin (Module.finrank ℝ E)),
        DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
          (d := Module.finrank ℝ E) 1 2
          (eigenvectorChartIteratedPartial (I := I) (M := M)
            g r s i α P₀ j idx)
          (chartTargetEuclid (I := I) (M := M) α))
    (h_top_memWkp_two :
      ∀ (idx : Fin m → Fin (Module.finrank ℝ E)),
        DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
          (d := Module.finrank ℝ E) 2 2
          (eigenvectorChartIteratedPartial (I := I) (M := M)
            g r s i α P₀ m idx)
          (chartTargetEuclid (I := I) (M := M) α)) :
    ∀ (gap j : ℕ), j + gap = m →
      ∀ (dirs : Fin j → Fin (Module.finrank ℝ E)),
        DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
          (d := Module.finrank ℝ E) (gap + 2) 2
          (eigenvectorChartIteratedPartial (I := I) (M := M)
            g r s i α P₀ j dirs)
          (chartTargetEuclid (I := I) (M := M) α)
        ∧ DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
            (d := Module.finrank ℝ E) (gap + 2) 2
            (eigenvectorChartIteratedPartial (I := I) (M := M)
              g r s i α P₀ j dirs)
            (chartTargetEuclid (I := I) (M := M) α)
          ≤ ((Module.finrank ℝ E : ℝ≥0∞) + 1) ^ gap *
              (eigenvectorIteratedW1Aggregate (I := I) (M := M)
                  g r s i α P₀ m
                + eigenvectorIteratedW2Aggregate (I := I) (M := M)
                  g r s i α P₀ m) := by
  classical
  intro gap
  induction gap with
  | zero =>
      intro j hj dirs
      subst hj
      simp only [Nat.add_zero] at *
      refine ⟨h_top_memWkp_two dirs, ?_⟩
      have h_single :
          DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
              (d := Module.finrank ℝ E) 2 2
              (eigenvectorChartIteratedPartial (I := I) (M := M)
                g r s i α P₀ j dirs)
              (chartTargetEuclid (I := I) (M := M) α)
            ≤ eigenvectorIteratedW2Aggregate (I := I) (M := M)
                g r s i α P₀ j :=
        wkpNorm_two_le_eigenvectorIteratedW2Aggregate
          (I := I) (M := M) g r s i α P₀ dirs
      refine h_single.trans ?_
      rw [pow_zero, one_mul]
      exact le_add_self
  | succ gap ih =>
      intro j hj dirs
      have hj_le : j ≤ m := by omega
      have hj1_eq : (j + 1) + gap = m := by omega
      have h_w1p_dirs :
          DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
            (d := Module.finrank ℝ E) 1 2
            (eigenvectorChartIteratedPartial (I := I) (M := M)
              g r s i α P₀ j dirs)
            (chartTargetEuclid (I := I) (M := M) α) :=
        h_intermediate_w1p j hj_le dirs
      have h_ih_snoc : ∀ a : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
            (d := Module.finrank ℝ E) (gap + 2) 2
            (eigenvectorChartIteratedPartial (I := I) (M := M)
              g r s i α P₀ (j + 1) (Fin.snoc dirs a))
            (chartTargetEuclid (I := I) (M := M) α)
          ∧ DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
              (d := Module.finrank ℝ E) (gap + 2) 2
              (eigenvectorChartIteratedPartial (I := I) (M := M)
                g r s i α P₀ (j + 1) (Fin.snoc dirs a))
              (chartTargetEuclid (I := I) (M := M) α)
            ≤ ((Module.finrank ℝ E : ℝ≥0∞) + 1) ^ gap *
                (eigenvectorIteratedW1Aggregate (I := I) (M := M)
                    g r s i α P₀ m
                  + eigenvectorIteratedW2Aggregate (I := I) (M := M)
                    g r s i α P₀ m) :=
        fun a => ih (j + 1) hj1_eq (Fin.snoc dirs a)
      have h_succ_mem : ∀ a : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
            (d := Module.finrank ℝ E) (gap + 1 + 1) 2
            (eigenvectorChartIteratedPartial (I := I) (M := M)
              g r s i α P₀ (j + 1) (Fin.snoc dirs a))
            (chartTargetEuclid (I := I) (M := M) α) := by
        intro a
        have h := (h_ih_snoc a).1
        have h_eq : gap + 1 + 1 = gap + 2 := by ring
        rw [h_eq]
        exact h
      obtain ⟨h_mem, h_norm_bound⟩ :=
        eigenvectorChartIteratedPartial_wkpNorm_succ_le
          (I := I) (M := M) g r s i α P₀ (gap + 1) j dirs
          h_w1p_dirs h_succ_mem
      refine ⟨h_mem, ?_⟩
      set W1 : ℝ≥0∞ :=
        eigenvectorIteratedW1Aggregate (I := I) (M := M)
          g r s i α P₀ m with hW1_def
      set W2 : ℝ≥0∞ :=
        eigenvectorIteratedW2Aggregate (I := I) (M := M)
          g r s i α P₀ m with hW2_def
      have h_w1_term :
          DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
              (d := Module.finrank ℝ E) 1 2
              (eigenvectorChartIteratedPartial (I := I) (M := M)
                g r s i α P₀ j dirs)
              (chartTargetEuclid (I := I) (M := M) α)
            ≤ ((Module.finrank ℝ E : ℝ≥0∞) + 1) ^ gap * (W1 + W2) := by
        have h_single : DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
            (d := Module.finrank ℝ E) 1 2
            (eigenvectorChartIteratedPartial (I := I) (M := M)
              g r s i α P₀ j dirs)
            (chartTargetEuclid (I := I) (M := M) α) ≤ W1 :=
          wkpNorm_one_le_eigenvectorIteratedW1Aggregate
            (I := I) (M := M) g r s i α P₀ hj_le dirs
        refine h_single.trans (le_trans (le_self_add (a := W1) (b := W2)) ?_)
        refine le_mul_of_one_le_left (zero_le) ?_
        exact one_le_pow₀ (le_add_of_nonneg_left (zero_le))
      have h_snoc_term : ∀ a : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
              (d := Module.finrank ℝ E) (gap + 1 + 1) 2
              (eigenvectorChartIteratedPartial (I := I) (M := M)
                g r s i α P₀ (j + 1) (Fin.snoc dirs a))
              (chartTargetEuclid (I := I) (M := M) α)
            ≤ ((Module.finrank ℝ E : ℝ≥0∞) + 1) ^ gap * (W1 + W2) := by
        intro a
        have h := (h_ih_snoc a).2
        have h_eq : gap + 1 + 1 = gap + 2 := by ring
        rw [h_eq]
        exact h
      have h_chain :
          DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
              (d := Module.finrank ℝ E) (gap + 1 + 2) 2
              (eigenvectorChartIteratedPartial (I := I) (M := M)
                g r s i α P₀ j dirs)
              (chartTargetEuclid (I := I) (M := M) α)
            ≤ ((Module.finrank ℝ E : ℝ≥0∞) + 1) ^ gap * (W1 + W2)
              + ∑ _a : Fin (Module.finrank ℝ E),
                  ((Module.finrank ℝ E : ℝ≥0∞) + 1) ^ gap * (W1 + W2) := by
        refine h_norm_bound.trans (add_le_add h_w1_term ?_)
        exact Finset.sum_le_sum (fun a _ => h_snoc_term a)
      refine h_chain.trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [pow_succ]
      ring

omit [CompleteSpace E] in
theorem eigenvectorChartComponent_wkpNorm_m_plus_two_of_iterated_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) (m : ℕ)
    (h_intermediate_w1p :
      ∀ (j : ℕ), j ≤ m → ∀ (idx : Fin j → Fin (Module.finrank ℝ E)),
        DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
          (d := Module.finrank ℝ E) 1 2
          (eigenvectorChartIteratedPartial (I := I) (M := M)
            g r s i α P₀ j idx)
          (chartTargetEuclid (I := I) (M := M) α))
    (h_top_memWkp_two :
      ∀ (idx : Fin m → Fin (Module.finrank ℝ E)),
        DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
          (d := Module.finrank ℝ E) 2 2
          (eigenvectorChartIteratedPartial (I := I) (M := M)
            g r s i α P₀ m idx)
          (chartTargetEuclid (I := I) (M := M) α)) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) (m + 2) 2
      (eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀)
      (chartTargetEuclid (I := I) (M := M) α)
    ∧ ∃ C : ℝ, 0 < C ∧
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) (m + 2) 2
          (eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal C *
            (eigenvectorIteratedW1Aggregate (I := I) (M := M)
                g r s i α P₀ m
              + eigenvectorIteratedW2Aggregate (I := I) (M := M)
                g r s i α P₀ m) := by
  classical
  have h_first :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) (m + 2) 2
        (eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀)
        (chartTargetEuclid (I := I) (M := M) α) :=
    eigenvectorChartComponent_memWkp_m_plus_two_of_iterated
      g r s i α P₀ m h_intermediate_w1p h_top_memWkp_two
  refine ⟨h_first, ?_⟩
  have h_gap := eigenvectorIteratedPartial_wkpNorm_gapInduction
    (I := I) (M := M) g r s i α P₀ m h_intermediate_w1p h_top_memWkp_two
    m 0 (by omega) Fin.elim0
  obtain ⟨_, h_gap_norm⟩ := h_gap
  rw [eigenvectorChartIteratedPartial_zero] at h_gap_norm
  refine ⟨((Module.finrank ℝ E : ℝ) + 1) ^ m, ?_, ?_⟩
  · have h_base : (0 : ℝ) < (Module.finrank ℝ E : ℝ) + 1 := by positivity
    exact pow_pos h_base m
  · have h_cast :
        ENNReal.ofReal (((Module.finrank ℝ E : ℝ) + 1) ^ m)
          = ((Module.finrank ℝ E : ℝ≥0∞) + 1) ^ m := by
      rw [ENNReal.ofReal_pow (by positivity)]
      congr 1
      rw [ENNReal.ofReal_add (by positivity) (by norm_num),
        ENNReal.ofReal_natCast, ENNReal.ofReal_one]
    rw [h_cast]
    exact h_gap_norm

omit [CompleteSpace E] in
theorem eigenvectorChartComponent_wkpNorm_m_plus_two_of_iterated_le_uniform
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (i : TensorEigenIdx (I := I) (M := M) g r s)
        (_h_intermediate_w1p :
          ∀ (j : ℕ), j ≤ m → ∀ (idx : Fin j → Fin (Module.finrank ℝ E)),
            DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
              (d := Module.finrank ℝ E) 1 2
              (eigenvectorChartIteratedPartial (I := I) (M := M)
                g r s i α P₀ j idx)
              (chartTargetEuclid (I := I) (M := M) α))
        (_h_top_memWkp_two :
          ∀ (idx : Fin m → Fin (Module.finrank ℝ E)),
            DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
              (d := Module.finrank ℝ E) 2 2
              (eigenvectorChartIteratedPartial (I := I) (M := M)
                g r s i α P₀ m idx)
              (chartTargetEuclid (I := I) (M := M) α)),
        DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
          (d := Module.finrank ℝ E) (m + 2) 2
          (eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀)
          (chartTargetEuclid (I := I) (M := M) α)
        ∧ DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
            (d := Module.finrank ℝ E) (m + 2) 2
            (eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀)
            (chartTargetEuclid (I := I) (M := M) α)
          ≤ ENNReal.ofReal C *
              (eigenvectorIteratedW1Aggregate (I := I) (M := M)
                  g r s i α P₀ m
                + eigenvectorIteratedW2Aggregate (I := I) (M := M)
                  g r s i α P₀ m) := by
  classical
  refine ⟨((Module.finrank ℝ E : ℝ) + 1) ^ m, ?_, ?_⟩
  · have h_base : (0 : ℝ) < (Module.finrank ℝ E : ℝ) + 1 := by positivity
    exact pow_pos h_base m
  intro i h_intermediate_w1p h_top_memWkp_two
  have h_first :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) (m + 2) 2
        (eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀)
        (chartTargetEuclid (I := I) (M := M) α) :=
    eigenvectorChartComponent_memWkp_m_plus_two_of_iterated
      g r s i α P₀ m h_intermediate_w1p h_top_memWkp_two
  refine ⟨h_first, ?_⟩
  have h_gap := eigenvectorIteratedPartial_wkpNorm_gapInduction
    (I := I) (M := M) g r s i α P₀ m h_intermediate_w1p h_top_memWkp_two
    m 0 (by omega) Fin.elim0
  obtain ⟨_, h_gap_norm⟩ := h_gap
  rw [eigenvectorChartIteratedPartial_zero] at h_gap_norm
  have h_cast :
      ENNReal.ofReal (((Module.finrank ℝ E : ℝ) + 1) ^ m)
        = ((Module.finrank ℝ E : ℝ≥0∞) + 1) ^ m := by
    rw [ENNReal.ofReal_pow (by positivity)]
    congr 1
    rw [ENNReal.ofReal_add (by positivity) (by norm_num),
      ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  rw [h_cast]
  exact h_gap_norm

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/IteratedRegularity/HigherOrderSobolevBounds.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/RightHandSide/Differentiated/Eigenvalue/NumeratorBound.lean ======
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

open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl
open DifferentialGeometry.Analysis.Laplacian.DiffChartBilinearH1Compl
open DifferentialGeometry.Analysis.Sobolev.Chart
  hiding chartTargetEuclid chartTargetEuclid_isOpen
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [CompleteSpace E] in
lemma sharp_wkpNorm_coef_mul_factor_le_uniform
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
  have hΩ_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  have hΩ_meas : MeasurableSet (chartTargetEuclid (I := I) (M := M) α) :=
    hΩ_open.measurableSet
  have hKα_compact : IsCompact (chartPouKernel (I := I) (M := M) α) :=
    chartPouKernel_isCompact (I := I) (M := M) α
  have hKα_in : chartPouKernel (I := I) (M := M) α ⊆
      chartTargetEuclid (I := I) (M := M) α :=
    chartPouKernel_subset_chartTargetEuclid (I := I) (M := M) α
  obtain ⟨δ, χ, _hδ_pos, _hδ_in, hχ_smooth, hχ_cs, _hχ_range, hχ_one, hχ_tsupp⟩ :=
    exists_smooth_cutoff_with_neighborhood (d := Module.finrank ℝ E)
      hKα_compact hΩ_open hKα_in
  have hχ_coef_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun y => χ y * coef y) := by
    have h_open_compl : IsOpen ((tsupport χ)ᶜ) :=
      (isClosed_tsupport _).isOpen_compl
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy_support : y ∈ tsupport χ
    · have hy_chart : y ∈ chartTargetEuclid (I := I) (M := M) α := hχ_tsupp hy_support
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
  obtain ⟨Kc, hKc_pos, hKc_bd⟩ :=
    wkpNorm_smul_smooth_bounded_le (d := Module.finrank ℝ E) K
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num) hΩ_open hχ_coef_smooth
      hC₀_nn (fun j _hj y _hy => hC₀_bd y j _hj)
  set Cδ : Set EuclN := Metric.cthickening δ (chartPouKernel (I := I) (M := M) α)
    with hCδ_def
  have hCδ_closed : IsClosed Cδ := Metric.isClosed_cthickening
  have hCδ_meas : MeasurableSet Cδ := hCδ_closed.measurableSet
  refine ⟨Kc, le_of_lt hKc_pos, fun factor hfactor_memWkp hfactor_ae_zero => ?_⟩
  have h_prod_memWkp : MemWkp (d := Module.finrank ℝ E) K 2
      (fun y => (χ y * coef y) * factor y)
      (chartTargetEuclid (I := I) (M := M) α) :=
    MemWkp.smul_smooth_bounded (d := Module.finrank ℝ E) K
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ_open hχ_coef_smooth
      (fun j _hj y _hy => hC₀_bd y j _hj) hfactor_memWkp
  have h_ae_eq : (fun y => (χ y * coef y) * factor y)
      =ᵐ[(volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)]
      (fun y => coef y * factor y) := by
    have h_eq_on_Cδ : (fun y => (χ y * coef y) * factor y)
        =ᵐ[(volume : Measure EuclN).restrict Cδ]
        (fun y => coef y * factor y) := by
      refine (ae_restrict_iff' hCδ_meas).mpr ?_
      refine Filter.Eventually.of_forall fun y hy => ?_
      have hχy : χ y = 1 := hχ_one y hy
      change (χ y * coef y) * factor y = coef y * factor y
      rw [hχy]; ring
    have hKα_in_Cδ : chartPouKernel (I := I) (M := M) α ⊆ Cδ :=
      Metric.self_subset_cthickening _
    have h_diff_sub : chartTargetEuclid (I := I) (M := M) α \ Cδ ⊆
        chartTargetEuclid (I := I) (M := M) α \
          chartPouKernel (I := I) (M := M) α := fun y hy =>
      ⟨hy.1, fun hyK => hy.2 (hKα_in_Cδ hyK)⟩
    have h_factor_ae_zero_diff : factor =ᵐ[(volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α \ Cδ)] (fun _ => (0 : ℝ)) := by
      have h_abs : (volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α \ Cδ) ≪
          (volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α \
            chartPouKernel (I := I) (M := M) α) :=
        MeasureTheory.Measure.absolutelyContinuous_of_le
          (MeasureTheory.Measure.restrict_mono h_diff_sub le_rfl)
      exact h_abs.ae_le hfactor_ae_zero
    have h_eq_on_diff : (fun y => (χ y * coef y) * factor y)
        =ᵐ[(volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α \ Cδ)]
        (fun y => coef y * factor y) := by
      filter_upwards [h_factor_ae_zero_diff] with y hy
      show (χ y * coef y) * factor y = coef y * factor y
      rw [hy]; ring
    have h_eq_on_inter : (fun y => (χ y * coef y) * factor y)
        =ᵐ[(volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α ∩ Cδ)]
        (fun y => coef y * factor y) := by
      have h_abs : (volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α ∩ Cδ) ≪
          (volume : Measure EuclN).restrict Cδ :=
        MeasureTheory.Measure.absolutelyContinuous_of_le
          (MeasureTheory.Measure.restrict_mono Set.inter_subset_right le_rfl)
      exact h_abs.ae_le h_eq_on_Cδ
    have h_diff_meas : MeasurableSet (chartTargetEuclid (I := I) (M := M) α \ Cδ) :=
      hΩ_meas.diff hCδ_meas
    have h_cover : chartTargetEuclid (I := I) (M := M) α =
        (chartTargetEuclid (I := I) (M := M) α ∩ Cδ) ∪
          (chartTargetEuclid (I := I) (M := M) α \ Cδ) := by
      ext y; constructor
      · intro hy
        by_cases h : y ∈ Cδ
        · exact Or.inl ⟨hy, h⟩
        · exact Or.inr ⟨hy, h⟩
      · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
    have h_disj : Disjoint
        (chartTargetEuclid (I := I) (M := M) α ∩ Cδ)
        (chartTargetEuclid (I := I) (M := M) α \ Cδ) :=
      Set.disjoint_left.mpr fun y hy hy' => hy'.2 hy.2
    have hΩ_restrict_eq : (volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α) =
        (volume : Measure EuclN).restrict
          ((chartTargetEuclid (I := I) (M := M) α ∩ Cδ) ∪
            (chartTargetEuclid (I := I) (M := M) α \ Cδ)) := by
      rw [← h_cover]
    rw [hΩ_restrict_eq, MeasureTheory.Measure.restrict_union h_disj h_diff_meas]
    exact (MeasureTheory.ae_add_measure_iff).mpr ⟨h_eq_on_inter, h_eq_on_diff⟩
  have h_memWkp : MemWkp (d := Module.finrank ℝ E) K 2
      (fun y => coef y * factor y) (chartTargetEuclid (I := I) (M := M) α) :=
    (MemWkp_congr_ae (d := Module.finrank ℝ E)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ_open h_ae_eq).mp h_prod_memWkp
  refine ⟨h_memWkp, ?_⟩
  have h_norm_eq : iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
      (fun y => coef y * factor y) (chartTargetEuclid (I := I) (M := M) α) =
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
        (fun y => (χ y * coef y) * factor y)
        (chartTargetEuclid (I := I) (M := M) α) :=
    (wkpNorm_congr_ae (d := Module.finrank ℝ E)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ_open h_ae_eq).symm
  rw [h_norm_eq]
  exact hKc_bd hfactor_memWkp

omit [CompleteSpace E] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] in
private lemma sharp_memWkp_finset_sum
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

omit [CompleteSpace E] in
omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma sharp_wkpNorm_sub_le
    {K : ℕ} {Ω : Set EuclN}
    (hΩ : IsOpen Ω) {u v : EuclN → ℝ}
    (hu : MemWkp (d := Module.finrank ℝ E) K 2 u Ω)
    (hv : MemWkp (d := Module.finrank ℝ E) K 2 v Ω) :
    iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 (fun y => u y - v y) Ω ≤
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 u Ω
        + iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 v Ω := by
  classical
  have h_fun : (fun y => u y - v y) = (fun y => u y + (fun y => - v y) y) := by
    funext y; ring
  rw [h_fun]
  have hv_neg : MemWkp (d := Module.finrank ℝ E) K 2 (fun y => - v y) Ω :=
    MemWkp.neg (d := Module.finrank ℝ E) (by norm_num) hΩ hv
  refine le_trans (wkpNorm_add_le (d := Module.finrank ℝ E) (by norm_num) hΩ hu hv_neg) ?_
  have h_neg_eq : iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 (fun y => - v y) Ω =
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 v Ω := by
    have h_smul : (fun y => - v y) = (fun y => (-1 : ℝ) * v y) := by
      funext y; ring
    rw [h_smul, wkpNorm_const_smul (d := Module.finrank ℝ E) (by norm_num) hΩ hv (-1)]
    simp
  rw [h_neg_eq]

omit [CompleteSpace E] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma sharp_layerA_coeff_contDiffOn
    (g : SmoothRiemannianMetric I M) (α : M) (m : ℕ)
    (l : Fin (m + 1) → Fin (Module.finrank ℝ E))
    (a b : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α a b
            (l (Fin.last m))) y)
          (EuclideanSpace.single b 1))
      (chartTargetEuclid (I := I) (M := M) α) := by
  have h_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  have h_diffOn : ContDiffOn ℝ (⊤ : ℕ∞)
      (weightedInvGramDerivOnEuclid (I := I) g α a b (l (Fin.last m)))
      (chartTargetEuclid (I := I) (M := M) α) :=
    weightedInvGramDerivOnEuclid_contDiffOn (I := I) g α a b (l (Fin.last m))
  have h_fderiv : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α a b
          (l (Fin.last m))) y)
      (chartTargetEuclid (I := I) (M := M) α) :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen h_open).1 h_diffOn).2
  have h_eval : ContDiff ℝ (⊤ : ℕ∞)
      (fun (L : EuclN →L[ℝ] ℝ) => L (EuclideanSpace.single b 1)) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b (1 : ℝ))).contDiff
  exact h_eval.contDiffOn.comp h_fderiv (mapsTo_univ _ _)

omit [CompleteSpace E] in
lemma sharp_eigen_inv_one_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    1 ≤ (i.fst.val)⁻¹ := by
  have h_norm :
      ‖tensorResolventEigenbasisVec (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M)
          g r s) i‖ = 1 :=
    (tensorResolventEigenbasisVec_orthonormal (I := I) (M := M)
      (g := g) (r := r) (s := s)
      (tensorResolventL2_isCompactOperator (I := I) (M := M)
        g r s)).norm_eq_one i
  have hμ_unit : i.fst.val ∈ Set.Ioc (0 : ℝ) 1 :=
    tensorResolvent_eigenvalue_mem_unit_interval (I := I) (M := M) g r s
      (tensorResolventEigenbasisVec_mem (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M)
          g r s) i)
      (by
        intro h_zero
        rw [h_zero, norm_zero] at h_norm
        exact one_ne_zero h_norm.symm)
  exact (one_le_inv₀ hμ_unit.1).mpr hμ_unit.2

omit [CompleteSpace E] in
lemma sharp_ofReal_const_pow_eigen_inv_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    {C : ℝ} (hC_nn : 0 ≤ C) {k e : ℕ} (hke : k ≤ e) :
    ENNReal.ofReal (C * (i.fst.val)⁻¹ ^ k) ≤
      ENNReal.ofReal (C * (i.fst.val)⁻¹ ^ e) := by
  refine ENNReal.ofReal_le_ofReal ?_
  refine mul_le_mul_of_nonneg_left ?_ hC_nn
  exact pow_le_pow_right₀
    (sharp_eigen_inv_one_le (I := I) (M := M) g r s i) hke

omit [CompleteSpace E] in
private lemma sharp_iter_memWkp
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) (j K : ℕ)
    (idx : Fin j → Fin (Module.finrank ℝ E)) :
    MemWkp (d := Module.finrank ℝ E) K 2
      (eigenvectorChartIteratedPartial (I := I) (M := M)
        g r s i α P₀ j idx)
      (chartTargetEuclid (I := I) (M := M) α) := by
  have h_chart_compact : MemWkp (d := Module.finrank ℝ E) (K + j) 2
      (eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀)
      (chartTargetEuclid (I := I) (M := M) α) :=
    eigenvector_chartComponent_memWkp_arbitrary (I := I) (M := M)
      g r s i (K + j) α P₀
  exact (eigenvectorChartIteratedPartial_wkpNorm_le_of_memWkp
    (I := I) (M := M) g r s i α P₀ j K h_chart_compact idx).1

omit [CompleteSpace E] in
lemma sharp_invGramDerivCoeff_mul_iteratedPartial_wkpNorm_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) (m K : ℕ)
    (l : Fin (m + 1) → Fin (Module.finrank ℝ E))
    (CatomA : ℝ) (eAtomA : ℕ) (hCatomA_nn : 0 ≤ CatomA)
    (hAtomA_bd : ∀ (i : TensorEigenIdx (I := I) (M := M) g r s)
        (a : Fin (Module.finrank ℝ E)),
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (eigenvectorChartIteratedPartial (I := I) (M := M)
            g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)))
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal (CatomA * (i.fst.val)⁻¹ ^ eAtomA) *
          ENNReal.ofReal
            ‖tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ i : TensorEigenIdx (I := I) (M := M) g r s,
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (fun y => ∑ a : Fin (Module.finrank ℝ E),
              ∑ b : Fin (Module.finrank ℝ E),
                (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α a b
                      (l (Fin.last m))) y)
                    (EuclideanSpace.single b 1) *
                  eigenvectorChartIteratedPartial (I := I) (M := M)
                    g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)) y)
            (chartTargetEuclid (I := I) (M := M) α)
          ≤ ENNReal.ofReal (C * CatomA * (i.fst.val)⁻¹ ^ eAtomA) *
            ENNReal.ofReal
              ‖tensorResolventEigenbasisVec (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i‖ := by
  classical
  have hΩ_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  let n : ℕ := Module.finrank ℝ E
  have h_per_pair_exists : ∀ a b : Fin n, ∃ C : ℝ, 0 ≤ C ∧ ∀ factor : EuclN → ℝ,
      MemWkp (d := Module.finrank ℝ E) K 2 factor
          (chartTargetEuclid (I := I) (M := M) α) →
      (factor =ᵐ[(volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α \
          chartPouKernel (I := I) (M := M) α)] (fun _ => (0 : ℝ))) →
      MemWkp (d := Module.finrank ℝ E) K 2
          (fun y => (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α a b
                  (l (Fin.last m))) y)
                (EuclideanSpace.single b 1) * factor y)
          (chartTargetEuclid (I := I) (M := M) α) ∧
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (fun y => (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α a b
                    (l (Fin.last m))) y)
                  (EuclideanSpace.single b 1) * factor y)
            (chartTargetEuclid (I := I) (M := M) α)
          ≤ ENNReal.ofReal C *
            iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 factor
              (chartTargetEuclid (I := I) (M := M) α) :=
    fun a b => sharp_wkpNorm_coef_mul_factor_le_uniform (I := I) (M := M) α K
      (sharp_layerA_coeff_contDiffOn (I := I) (M := M) g α m l a b)
  let Kab : Fin n → Fin n → ℝ := fun a b => (h_per_pair_exists a b).choose
  have hKab_nn : ∀ a b : Fin n, 0 ≤ Kab a b :=
    fun a b => (h_per_pair_exists a b).choose_spec.1
  have hKab_bd : ∀ a b : Fin n, ∀ factor : EuclN → ℝ,
      MemWkp (d := Module.finrank ℝ E) K 2 factor
          (chartTargetEuclid (I := I) (M := M) α) →
      (factor =ᵐ[(volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α \
          chartPouKernel (I := I) (M := M) α)] (fun _ => (0 : ℝ))) →
      MemWkp (d := Module.finrank ℝ E) K 2
          (fun y => (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α a b
                  (l (Fin.last m))) y)
                (EuclideanSpace.single b 1) * factor y)
          (chartTargetEuclid (I := I) (M := M) α) ∧
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (fun y => (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α a b
                    (l (Fin.last m))) y)
                  (EuclideanSpace.single b 1) * factor y)
            (chartTargetEuclid (I := I) (M := M) α)
          ≤ ENNReal.ofReal (Kab a b) *
            iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 factor
              (chartTargetEuclid (I := I) (M := M) α) :=
    fun a b => (h_per_pair_exists a b).choose_spec.2
  let Csum : ℝ := ∑ a : Fin n, ∑ b : Fin n, Kab a b
  have hCsum_nn : 0 ≤ Csum :=
    Finset.sum_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => hKab_nn a b
  refine ⟨Csum, hCsum_nn, fun i => ?_⟩
  have h_iter_mem : ∀ a : Fin n,
      MemWkp (d := Module.finrank ℝ E) K 2
        (eigenvectorChartIteratedPartial (I := I) (M := M)
          g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)))
        (chartTargetEuclid (I := I) (M := M) α) := fun a =>
    sharp_iter_memWkp (I := I) (M := M) g r s i α P₀ (m + 1) K
      (Fin.cons a (Fin.init l))
  have h_iter_ae_zero : ∀ a : Fin n,
      eigenvectorChartIteratedPartial (I := I) (M := M)
          g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l))
        =ᵐ[(volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α \
            chartPouKernel (I := I) (M := M) α)] (fun _ => (0 : ℝ)) := fun a =>
    eigenvectorChartIteratedPartial_ae_zero_off_chartPouKernel
      (I := I) (M := M) g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l))
  have h_per_pair_bd : ∀ a b : Fin n,
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (fun y => (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α a b
                  (l (Fin.last m))) y)
                (EuclideanSpace.single b 1) *
            eigenvectorChartIteratedPartial (I := I) (M := M)
              g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)) y)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal (Kab a b * CatomA * (i.fst.val)⁻¹ ^ eAtomA) *
          ENNReal.ofReal
            ‖tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖ := by
    intro a b
    obtain ⟨_h_mem, h_bd⟩ := hKab_bd a b _ (h_iter_mem a) (h_iter_ae_zero a)
    refine le_trans h_bd ?_
    refine le_trans (mul_le_mul' (le_refl _) (hAtomA_bd i a)) ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (hKab_nn a b),
      mul_assoc (Kab a b) CatomA]
  have h_per_pair_mem : ∀ a b : Fin n,
      MemWkp (d := Module.finrank ℝ E) K 2
        (fun y => (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α a b
                (l (Fin.last m))) y)
              (EuclideanSpace.single b 1) *
          eigenvectorChartIteratedPartial (I := I) (M := M)
            g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)) y)
        (chartTargetEuclid (I := I) (M := M) α) :=
    fun a b => (hKab_bd a b _ (h_iter_mem a) (h_iter_ae_zero a)).1
  have h_inner_mem : ∀ a : Fin n,
      MemWkp (d := Module.finrank ℝ E) K 2
        (fun y => ∑ b : Fin n,
          (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α a b
                (l (Fin.last m))) y)
              (EuclideanSpace.single b 1) *
            eigenvectorChartIteratedPartial (I := I) (M := M)
              g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)) y)
        (chartTargetEuclid (I := I) (M := M) α) :=
    fun a => sharp_memWkp_finset_sum (α := α) (K := K) Finset.univ
      (fun b _ => h_per_pair_mem a b)
  have h_inner_tri : ∀ a : Fin n,
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (fun y => ∑ b : Fin n,
            (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α a b
                  (l (Fin.last m))) y)
                (EuclideanSpace.single b 1) *
              eigenvectorChartIteratedPartial (I := I) (M := M)
                g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)) y)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ∑ b : Fin n,
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (fun y => (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α a b
                    (l (Fin.last m))) y)
                  (EuclideanSpace.single b 1) *
              eigenvectorChartIteratedPartial (I := I) (M := M)
                g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)) y)
            (chartTargetEuclid (I := I) (M := M) α) :=
    fun a => wkpNorm_sum_le (d := Module.finrank ℝ E) (by norm_num) hΩ_open
      Finset.univ _ (fun b _ => h_per_pair_mem a b)
  have h_outer_tri :
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (fun y => ∑ a : Fin n, ∑ b : Fin n,
            (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α a b
                  (l (Fin.last m))) y)
                (EuclideanSpace.single b 1) *
              eigenvectorChartIteratedPartial (I := I) (M := M)
                g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)) y)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ∑ a : Fin n,
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (fun y => ∑ b : Fin n,
              (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α a b
                    (l (Fin.last m))) y)
                  (EuclideanSpace.single b 1) *
                eigenvectorChartIteratedPartial (I := I) (M := M)
                  g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)) y)
            (chartTargetEuclid (I := I) (M := M) α) :=
    wkpNorm_sum_le (d := Module.finrank ℝ E) (by norm_num) hΩ_open Finset.univ
      _ (fun a _ => h_inner_mem a)
  refine le_trans h_outer_tri ?_
  refine le_trans (Finset.sum_le_sum (fun a _ =>
    (h_inner_tri a).trans (Finset.sum_le_sum (fun b _ => h_per_pair_bd a b)))) ?_
  have h1 : (0 : ℝ) ≤ (i.fst.val)⁻¹ := by
    have := sharp_eigen_inv_one_le (I := I) (M := M) g r s i
    linarith
  have h2 : 0 ≤ (i.fst.val)⁻¹ ^ eAtomA := pow_nonneg h1 _
  have hk_nn_full : ∀ a b : Fin n,
      0 ≤ Kab a b * CatomA * (i.fst.val)⁻¹ ^ eAtomA := fun a b =>
    mul_nonneg (mul_nonneg (hKab_nn a b) hCatomA_nn) h2
  have hpull1 :
      ∑ a : Fin n, ∑ b : Fin n,
          ENNReal.ofReal (Kab a b * CatomA * (i.fst.val)⁻¹ ^ eAtomA) *
            ENNReal.ofReal
              ‖tensorResolventEigenbasisVec (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i‖
        = (∑ a : Fin n, ∑ b : Fin n,
            ENNReal.ofReal (Kab a b * CatomA * (i.fst.val)⁻¹ ^ eAtomA)) *
          ENNReal.ofReal
            ‖tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
  have hpull2 :
      ∑ a : Fin n, ∑ b : Fin n,
          ENNReal.ofReal (Kab a b * CatomA * (i.fst.val)⁻¹ ^ eAtomA)
        = ENNReal.ofReal
            (∑ a : Fin n, ∑ b : Fin n,
              Kab a b * CatomA * (i.fst.val)⁻¹ ^ eAtomA) := by
    rw [show (∑ a : Fin n, ∑ b : Fin n,
              ENNReal.ofReal (Kab a b * CatomA * (i.fst.val)⁻¹ ^ eAtomA)) =
            ∑ a : Fin n, ENNReal.ofReal
              (∑ b : Fin n, Kab a b * CatomA * (i.fst.val)⁻¹ ^ eAtomA) from ?_,
        ← ENNReal.ofReal_sum_of_nonneg (s := Finset.univ)
          (fun a _ => Finset.sum_nonneg (fun b _ => hk_nn_full a b))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (s := Finset.univ)
      (fun b _ => hk_nn_full a b)]
  have hcollapse : ∑ a : Fin n, ∑ b : Fin n,
        Kab a b * CatomA * (i.fst.val)⁻¹ ^ eAtomA =
      Csum * CatomA * (i.fst.val)⁻¹ ^ eAtomA := by
    change ∑ a : Fin n, ∑ b : Fin n,
        Kab a b * CatomA * (i.fst.val)⁻¹ ^ eAtomA =
      (∑ a : Fin n, ∑ b : Fin n, Kab a b) * CatomA * (i.fst.val)⁻¹ ^ eAtomA
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
  rw [hpull1, hpull2, hcollapse]

omit [CompleteSpace E] in
lemma sharp_invGramCoeff_mul_iteratedPartialWeakDeriv_wkpNorm_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) (m K : ℕ)
    (l : Fin (m + 1) → Fin (Module.finrank ℝ E))
    (CatomB : ℝ) (eAtomB : ℕ) (hCatomB_nn : 0 ≤ CatomB)
    (hAtomB_bd : ∀ (i : TensorEigenIdx (I := I) (M := M) g r s)
        (a b : Fin (Module.finrank ℝ E)),
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
            (d := Module.finrank ℝ E) 2 b
            (eigenvectorChartIteratedPartial (I := I) (M := M)
              g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)))
            (chartTargetEuclid (I := I) (M := M) α))
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal (CatomB * (i.fst.val)⁻¹ ^ eAtomB) *
          ENNReal.ofReal
            ‖tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ i : TensorEigenIdx (I := I) (M := M) g r s,
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (fun y => ∑ a : Fin (Module.finrank ℝ E),
              ∑ b : Fin (Module.finrank ℝ E),
                weightedInvGramDerivOnEuclid (I := I) g α a b (l (Fin.last m)) y *
                  DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
                    (d := Module.finrank ℝ E) 2 b
                    (eigenvectorChartIteratedPartial (I := I) (M := M)
                      g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)))
                    (chartTargetEuclid (I := I) (M := M) α) y)
            (chartTargetEuclid (I := I) (M := M) α)
          ≤ ENNReal.ofReal (C * CatomB * (i.fst.val)⁻¹ ^ eAtomB) *
            ENNReal.ofReal
              ‖tensorResolventEigenbasisVec (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i‖ := by
  classical
  have hΩ_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  let n : ℕ := Module.finrank ℝ E
  have h_per_pair_exists : ∀ a b : Fin n, ∃ C : ℝ, 0 ≤ C ∧ ∀ factor : EuclN → ℝ,
      MemWkp (d := Module.finrank ℝ E) K 2 factor
          (chartTargetEuclid (I := I) (M := M) α) →
      (factor =ᵐ[(volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α \
          chartPouKernel (I := I) (M := M) α)] (fun _ => (0 : ℝ))) →
      MemWkp (d := Module.finrank ℝ E) K 2
          (fun y => weightedInvGramDerivOnEuclid (I := I) g α a b
              (l (Fin.last m)) y * factor y)
          (chartTargetEuclid (I := I) (M := M) α) ∧
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (fun y => weightedInvGramDerivOnEuclid (I := I) g α a b
                (l (Fin.last m)) y * factor y)
            (chartTargetEuclid (I := I) (M := M) α)
          ≤ ENNReal.ofReal C *
            iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 factor
              (chartTargetEuclid (I := I) (M := M) α) :=
    fun a b => sharp_wkpNorm_coef_mul_factor_le_uniform (I := I) (M := M) α K
      (weightedInvGramDerivOnEuclid_contDiffOn (I := I) g α a b (l (Fin.last m)))
  let Kab : Fin n → Fin n → ℝ := fun a b => (h_per_pair_exists a b).choose
  have hKab_nn : ∀ a b : Fin n, 0 ≤ Kab a b :=
    fun a b => (h_per_pair_exists a b).choose_spec.1
  have hKab_bd : ∀ a b : Fin n, ∀ factor : EuclN → ℝ,
      MemWkp (d := Module.finrank ℝ E) K 2 factor
          (chartTargetEuclid (I := I) (M := M) α) →
      (factor =ᵐ[(volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α \
          chartPouKernel (I := I) (M := M) α)] (fun _ => (0 : ℝ))) →
      MemWkp (d := Module.finrank ℝ E) K 2
          (fun y => weightedInvGramDerivOnEuclid (I := I) g α a b
              (l (Fin.last m)) y * factor y)
          (chartTargetEuclid (I := I) (M := M) α) ∧
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (fun y => weightedInvGramDerivOnEuclid (I := I) g α a b
                (l (Fin.last m)) y * factor y)
            (chartTargetEuclid (I := I) (M := M) α)
          ≤ ENNReal.ofReal (Kab a b) *
            iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 factor
              (chartTargetEuclid (I := I) (M := M) α) :=
    fun a b => (h_per_pair_exists a b).choose_spec.2
  let Csum : ℝ := ∑ a : Fin n, ∑ b : Fin n, Kab a b
  have hCsum_nn : 0 ≤ Csum :=
    Finset.sum_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => hKab_nn a b
  refine ⟨Csum, hCsum_nn, fun i => ?_⟩
  have h_inner_memWkp_succ : ∀ a : Fin n,
      MemWkp (d := Module.finrank ℝ E) (K + 1) 2
        (eigenvectorChartIteratedPartial (I := I) (M := M)
          g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)))
        (chartTargetEuclid (I := I) (M := M) α) := fun a =>
    sharp_iter_memWkp (I := I) (M := M) g r s i α P₀ (m + 1) (K + 1)
      (Fin.cons a (Fin.init l))
  have h_chosen_mem : ∀ a b : Fin n,
      MemWkp (d := Module.finrank ℝ E) K 2
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          (d := Module.finrank ℝ E) 2 b
          (eigenvectorChartIteratedPartial (I := I) (M := M)
            g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)))
          (chartTargetEuclid (I := I) (M := M) α))
        (chartTargetEuclid (I := I) (M := M) α) :=
    fun a b => (h_inner_memWkp_succ a).chosenWeakPartial_mem b
  have h_iter_ae_zero : ∀ a : Fin n,
      eigenvectorChartIteratedPartial (I := I) (M := M)
          g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l))
        =ᵐ[(volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α \
            chartPouKernel (I := I) (M := M) α)] (fun _ => (0 : ℝ)) := fun a =>
    eigenvectorChartIteratedPartial_ae_zero_off_chartPouKernel
      (I := I) (M := M) g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l))
  have h_chosen_ae_zero : ∀ a b : Fin n,
      DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          (d := Module.finrank ℝ E) 2 b
          (eigenvectorChartIteratedPartial (I := I) (M := M)
            g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)))
          (chartTargetEuclid (I := I) (M := M) α)
        =ᵐ[(volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α \
            chartPouKernel (I := I) (M := M) α)] (fun _ => (0 : ℝ)) :=
    fun a b => chosenWeakPartialOrZero_ae_zero_off_chartPouKernel_of_ae_zero
      (I := I) (M := M) α (h_iter_ae_zero a) b
  have h_per_pair_bd : ∀ a b : Fin n,
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (fun y => weightedInvGramDerivOnEuclid (I := I) g α a b
              (l (Fin.last m)) y *
            DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
              (d := Module.finrank ℝ E) 2 b
              (eigenvectorChartIteratedPartial (I := I) (M := M)
                g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)))
              (chartTargetEuclid (I := I) (M := M) α) y)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal (Kab a b * CatomB * (i.fst.val)⁻¹ ^ eAtomB) *
          ENNReal.ofReal
            ‖tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖ := by
    intro a b
    obtain ⟨_h_mem, h_bd⟩ := hKab_bd a b _ (h_chosen_mem a b) (h_chosen_ae_zero a b)
    refine le_trans h_bd ?_
    refine le_trans (mul_le_mul' (le_refl _) (hAtomB_bd i a b)) ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (hKab_nn a b),
      mul_assoc (Kab a b) CatomB]
  have h_per_pair_mem : ∀ a b : Fin n,
      MemWkp (d := Module.finrank ℝ E) K 2
        (fun y => weightedInvGramDerivOnEuclid (I := I) g α a b
            (l (Fin.last m)) y *
          DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
            (d := Module.finrank ℝ E) 2 b
            (eigenvectorChartIteratedPartial (I := I) (M := M)
              g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)))
            (chartTargetEuclid (I := I) (M := M) α) y)
        (chartTargetEuclid (I := I) (M := M) α) :=
    fun a b => (hKab_bd a b _ (h_chosen_mem a b) (h_chosen_ae_zero a b)).1
  have h_inner_mem : ∀ a : Fin n,
      MemWkp (d := Module.finrank ℝ E) K 2
        (fun y => ∑ b : Fin n,
          weightedInvGramDerivOnEuclid (I := I) g α a b (l (Fin.last m)) y *
            DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
              (d := Module.finrank ℝ E) 2 b
              (eigenvectorChartIteratedPartial (I := I) (M := M)
                g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)))
              (chartTargetEuclid (I := I) (M := M) α) y)
        (chartTargetEuclid (I := I) (M := M) α) :=
    fun a => sharp_memWkp_finset_sum (α := α) (K := K) Finset.univ
      (fun b _ => h_per_pair_mem a b)
  have h_inner_tri : ∀ a : Fin n,
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (fun y => ∑ b : Fin n,
            weightedInvGramDerivOnEuclid (I := I) g α a b (l (Fin.last m)) y *
              DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
                (d := Module.finrank ℝ E) 2 b
                (eigenvectorChartIteratedPartial (I := I) (M := M)
                  g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)))
                (chartTargetEuclid (I := I) (M := M) α) y)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ∑ b : Fin n,
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (fun y => weightedInvGramDerivOnEuclid (I := I) g α a b
                (l (Fin.last m)) y *
              DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
                (d := Module.finrank ℝ E) 2 b
                (eigenvectorChartIteratedPartial (I := I) (M := M)
                  g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)))
                (chartTargetEuclid (I := I) (M := M) α) y)
            (chartTargetEuclid (I := I) (M := M) α) :=
    fun a => wkpNorm_sum_le (d := Module.finrank ℝ E) (by norm_num) hΩ_open
      Finset.univ _ (fun b _ => h_per_pair_mem a b)
  have h_outer_tri :
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (fun y => ∑ a : Fin n, ∑ b : Fin n,
            weightedInvGramDerivOnEuclid (I := I) g α a b (l (Fin.last m)) y *
              DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
                (d := Module.finrank ℝ E) 2 b
                (eigenvectorChartIteratedPartial (I := I) (M := M)
                  g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)))
                (chartTargetEuclid (I := I) (M := M) α) y)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ∑ a : Fin n,
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (fun y => ∑ b : Fin n,
              weightedInvGramDerivOnEuclid (I := I) g α a b (l (Fin.last m)) y *
                DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
                  (d := Module.finrank ℝ E) 2 b
                  (eigenvectorChartIteratedPartial (I := I) (M := M)
                    g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)))
                  (chartTargetEuclid (I := I) (M := M) α) y)
            (chartTargetEuclid (I := I) (M := M) α) :=
    wkpNorm_sum_le (d := Module.finrank ℝ E) (by norm_num) hΩ_open Finset.univ
      _ (fun a _ => h_inner_mem a)
  refine le_trans h_outer_tri ?_
  refine le_trans (Finset.sum_le_sum (fun a _ =>
    (h_inner_tri a).trans (Finset.sum_le_sum (fun b _ => h_per_pair_bd a b)))) ?_
  have h1 : (0 : ℝ) ≤ (i.fst.val)⁻¹ := by
    have := sharp_eigen_inv_one_le (I := I) (M := M) g r s i
    linarith
  have h2 : 0 ≤ (i.fst.val)⁻¹ ^ eAtomB := pow_nonneg h1 _
  have hk_nn_full : ∀ a b : Fin n,
      0 ≤ Kab a b * CatomB * (i.fst.val)⁻¹ ^ eAtomB := fun a b =>
    mul_nonneg (mul_nonneg (hKab_nn a b) hCatomB_nn) h2
  have hpull1 :
      ∑ a : Fin n, ∑ b : Fin n,
          ENNReal.ofReal (Kab a b * CatomB * (i.fst.val)⁻¹ ^ eAtomB) *
            ENNReal.ofReal
              ‖tensorResolventEigenbasisVec (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i‖
        = (∑ a : Fin n, ∑ b : Fin n,
            ENNReal.ofReal (Kab a b * CatomB * (i.fst.val)⁻¹ ^ eAtomB)) *
          ENNReal.ofReal
            ‖tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
  have hpull2 :
      ∑ a : Fin n, ∑ b : Fin n,
          ENNReal.ofReal (Kab a b * CatomB * (i.fst.val)⁻¹ ^ eAtomB)
        = ENNReal.ofReal
            (∑ a : Fin n, ∑ b : Fin n,
              Kab a b * CatomB * (i.fst.val)⁻¹ ^ eAtomB) := by
    rw [show (∑ a : Fin n, ∑ b : Fin n,
              ENNReal.ofReal (Kab a b * CatomB * (i.fst.val)⁻¹ ^ eAtomB)) =
            ∑ a : Fin n, ENNReal.ofReal
              (∑ b : Fin n, Kab a b * CatomB * (i.fst.val)⁻¹ ^ eAtomB) from ?_,
        ← ENNReal.ofReal_sum_of_nonneg (s := Finset.univ)
          (fun a _ => Finset.sum_nonneg (fun b _ => hk_nn_full a b))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (s := Finset.univ)
      (fun b _ => hk_nn_full a b)]
  have hcollapse : ∑ a : Fin n, ∑ b : Fin n,
        Kab a b * CatomB * (i.fst.val)⁻¹ ^ eAtomB =
      Csum * CatomB * (i.fst.val)⁻¹ ^ eAtomB := by
    change ∑ a : Fin n, ∑ b : Fin n,
        Kab a b * CatomB * (i.fst.val)⁻¹ ^ eAtomB =
      (∑ a : Fin n, ∑ b : Fin n, Kab a b) * CatomB * (i.fst.val)⁻¹ ^ eAtomB
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
  rw [hpull1, hpull2, hcollapse]

omit [CompleteSpace E] in
lemma sharp_densityDeriv_mul_iteratedPartial_wkpNorm_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) (m K : ℕ)
    (l : Fin (m + 1) → Fin (Module.finrank ℝ E))
    (CatomC : ℝ) (eAtomC : ℕ)
    (hAtomC_bd : ∀ (i : TensorEigenIdx (I := I) (M := M) g r s),
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (eigenvectorChartIteratedPartial (I := I) (M := M)
            g r s i α P₀ m (Fin.init l))
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal (CatomC * (i.fst.val)⁻¹ ^ eAtomC) *
          ENNReal.ofReal
            ‖tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ i : TensorEigenIdx (I := I) (M := M) g r s,
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (fun y =>
              densityDerivOnEuclid (I := I) g α (l (Fin.last m)) y *
                eigenvectorChartIteratedPartial (I := I) (M := M)
                  g r s i α P₀ m (Fin.init l) y)
            (chartTargetEuclid (I := I) (M := M) α)
          ≤ ENNReal.ofReal (C * CatomC * (i.fst.val)⁻¹ ^ eAtomC) *
            ENNReal.ofReal
              ‖tensorResolventEigenbasisVec (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i‖ := by
  classical
  obtain ⟨Kc, hKc_nn, hKc⟩ := sharp_wkpNorm_coef_mul_factor_le_uniform
    (I := I) (M := M) α K
    (densityDerivOnEuclid_contDiffOn (I := I) g α (l (Fin.last m)))
  refine ⟨Kc, hKc_nn, fun i => ?_⟩
  have h_iter_mem : MemWkp (d := Module.finrank ℝ E) K 2
      (eigenvectorChartIteratedPartial (I := I) (M := M)
        g r s i α P₀ m (Fin.init l))
      (chartTargetEuclid (I := I) (M := M) α) :=
    sharp_iter_memWkp (I := I) (M := M) g r s i α P₀ m K (Fin.init l)
  have h_iter_ae_zero :
      eigenvectorChartIteratedPartial (I := I) (M := M)
          g r s i α P₀ m (Fin.init l)
        =ᵐ[(volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α \
            chartPouKernel (I := I) (M := M) α)] (fun _ => (0 : ℝ)) :=
    eigenvectorChartIteratedPartial_ae_zero_off_chartPouKernel
      (I := I) (M := M) g r s i α P₀ m (Fin.init l)
  obtain ⟨_h_mem, h_bd⟩ := hKc _ h_iter_mem h_iter_ae_zero
  refine le_trans h_bd ?_
  refine le_trans (mul_le_mul' (le_refl _) (hAtomC_bd i)) ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul hKc_nn, mul_assoc Kc CatomC]

omit [CompleteSpace E] in
lemma sharp_densityDeriv_mul_prevChartFun_wkpNorm_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (α : M) (m K : ℕ)
    (l : Fin (m + 1) → Fin (Module.finrank ℝ E))
    (fChartEffectivePrev : TensorEigenIdx (I := I) (M := M) g r s → EuclN → ℝ)
    (h_prev_mem : ∀ i : TensorEigenIdx (I := I) (M := M) g r s,
      MemWkp (d := Module.finrank ℝ E) K 2 (fChartEffectivePrev i)
        (chartTargetEuclid (I := I) (M := M) α))
    (h_prev_zero : ∀ i : TensorEigenIdx (I := I) (M := M) g r s,
      fChartEffectivePrev i =ᵐ[(volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α \
          chartPouKernel (I := I) (M := M) α)] (fun _ => (0 : ℝ)))
    (CatomD : ℝ) (eAtomD : ℕ)
    (hAtomD_bd : ∀ (i : TensorEigenIdx (I := I) (M := M) g r s),
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 (fChartEffectivePrev i)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal (CatomD * (i.fst.val)⁻¹ ^ eAtomD) *
          ENNReal.ofReal
            ‖tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ i : TensorEigenIdx (I := I) (M := M) g r s,
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (fun y =>
              densityDerivOnEuclid (I := I) g α (l (Fin.last m)) y *
                fChartEffectivePrev i y)
            (chartTargetEuclid (I := I) (M := M) α)
          ≤ ENNReal.ofReal (C * CatomD * (i.fst.val)⁻¹ ^ eAtomD) *
            ENNReal.ofReal
              ‖tensorResolventEigenbasisVec (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i‖ := by
  classical
  obtain ⟨Kc, hKc_nn, hKc⟩ := sharp_wkpNorm_coef_mul_factor_le_uniform
    (I := I) (M := M) α K
    (densityDerivOnEuclid_contDiffOn (I := I) g α (l (Fin.last m)))
  refine ⟨Kc, hKc_nn, fun i => ?_⟩
  obtain ⟨_h_mem, h_bd⟩ := hKc _ (h_prev_mem i) (h_prev_zero i)
  refine le_trans h_bd ?_
  refine le_trans (mul_le_mul' (le_refl _) (hAtomD_bd i)) ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul hKc_nn, mul_assoc Kc CatomD]

omit [CompleteSpace E] in
lemma sharp_density_mul_prevChartFunWeakDeriv_wkpNorm_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (α : M) (m K : ℕ)
    (l : Fin (m + 1) → Fin (Module.finrank ℝ E))
    (fChartEffectivePrev : TensorEigenIdx (I := I) (M := M) g r s → EuclN → ℝ)
    (h_prev_mem_succ : ∀ i : TensorEigenIdx (I := I) (M := M) g r s,
      MemWkp (d := Module.finrank ℝ E) (K + 1) 2 (fChartEffectivePrev i)
        (chartTargetEuclid (I := I) (M := M) α))
    (h_prev_zero : ∀ i : TensorEigenIdx (I := I) (M := M) g r s,
      fChartEffectivePrev i =ᵐ[(volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α \
          chartPouKernel (I := I) (M := M) α)] (fun _ => (0 : ℝ)))
    (CatomE : ℝ) (eAtomE : ℕ)
    (hAtomE_bd : ∀ (i : TensorEigenIdx (I := I) (M := M) g r s),
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
            (d := Module.finrank ℝ E) 2 (l (Fin.last m))
            (fChartEffectivePrev i)
            (chartTargetEuclid (I := I) (M := M) α))
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal (CatomE * (i.fst.val)⁻¹ ^ eAtomE) *
          ENNReal.ofReal
            ‖tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ i : TensorEigenIdx (I := I) (M := M) g r s,
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (fun y =>
              densityOnEuclid (I := I) g α y *
                DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
                  (d := Module.finrank ℝ E) 2 (l (Fin.last m))
                  (fChartEffectivePrev i) (chartTargetEuclid (I := I) (M := M) α) y)
            (chartTargetEuclid (I := I) (M := M) α)
          ≤ ENNReal.ofReal (C * CatomE * (i.fst.val)⁻¹ ^ eAtomE) *
            ENNReal.ofReal
              ‖tensorResolventEigenbasisVec (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i‖ := by
  classical
  obtain ⟨Kc, hKc_nn, hKc⟩ := sharp_wkpNorm_coef_mul_factor_le_uniform
    (I := I) (M := M) α K (densityOnEuclid_contDiffOn (I := I) g α)
  refine ⟨Kc, hKc_nn, fun i => ?_⟩
  have h_chosen_mem : MemWkp (d := Module.finrank ℝ E) K 2
      (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
        (d := Module.finrank ℝ E) 2 (l (Fin.last m))
        (fChartEffectivePrev i) (chartTargetEuclid (I := I) (M := M) α))
      (chartTargetEuclid (I := I) (M := M) α) :=
    (h_prev_mem_succ i).chosenWeakPartial_mem (l (Fin.last m))
  have h_chosen_ae_zero :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          (d := Module.finrank ℝ E) 2 (l (Fin.last m))
          (fChartEffectivePrev i) (chartTargetEuclid (I := I) (M := M) α)
        =ᵐ[(volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α \
            chartPouKernel (I := I) (M := M) α)] (fun _ => (0 : ℝ)) :=
    chosenWeakPartialOrZero_ae_zero_off_chartPouKernel_of_ae_zero
      (I := I) (M := M) α (h_prev_zero i) (l (Fin.last m))
  obtain ⟨_h_mem, h_bd⟩ := hKc _ h_chosen_mem h_chosen_ae_zero
  refine le_trans h_bd ?_
  refine le_trans (mul_le_mul' (le_refl _) (hAtomE_bd i)) ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul hKc_nn, mul_assoc Kc CatomE]

omit [CompleteSpace E] in
theorem eigenvectorChartRHSDiffNumerator_wkpNorm_le_chartcpt_sharp
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) (m K : ℕ)
    (l : Fin (m + 1) → Fin (Module.finrank ℝ E))
    (fChartEffectivePrev : TensorEigenIdx (I := I) (M := M) g r s → EuclN → ℝ)
    (CatomA : ℝ) (eAtomA : ℕ) (hCatomA_nn : 0 ≤ CatomA)
    (hAtomA_bd : ∀ (i : TensorEigenIdx (I := I) (M := M) g r s)
        (a : Fin (Module.finrank ℝ E)),
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (eigenvectorChartIteratedPartial (I := I) (M := M)
            g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)))
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal (CatomA * (i.fst.val)⁻¹ ^ eAtomA) *
          ENNReal.ofReal
            ‖tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖)
    (CatomB : ℝ) (eAtomB : ℕ) (hCatomB_nn : 0 ≤ CatomB)
    (hAtomB_bd : ∀ (i : TensorEigenIdx (I := I) (M := M) g r s)
        (a b : Fin (Module.finrank ℝ E)),
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
            (d := Module.finrank ℝ E) 2 b
            (eigenvectorChartIteratedPartial (I := I) (M := M)
              g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)))
            (chartTargetEuclid (I := I) (M := M) α))
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal (CatomB * (i.fst.val)⁻¹ ^ eAtomB) *
          ENNReal.ofReal
            ‖tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖)
    (CatomC : ℝ) (eAtomC : ℕ) (hCatomC_nn : 0 ≤ CatomC)
    (hAtomC_bd : ∀ (i : TensorEigenIdx (I := I) (M := M) g r s),
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (eigenvectorChartIteratedPartial (I := I) (M := M)
            g r s i α P₀ m (Fin.init l))
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal (CatomC * (i.fst.val)⁻¹ ^ eAtomC) *
          ENNReal.ofReal
            ‖tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖)
    (CatomD : ℝ) (eAtomD : ℕ) (hCatomD_nn : 0 ≤ CatomD)
    (hAtomD_bd : ∀ (i : TensorEigenIdx (I := I) (M := M) g r s),
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 (fChartEffectivePrev i)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal (CatomD * (i.fst.val)⁻¹ ^ eAtomD) *
          ENNReal.ofReal
            ‖tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖)
    (CatomE : ℝ) (eAtomE : ℕ) (hCatomE_nn : 0 ≤ CatomE)
    (hAtomE_bd : ∀ (i : TensorEigenIdx (I := I) (M := M) g r s),
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
            (d := Module.finrank ℝ E) 2 (l (Fin.last m))
            (fChartEffectivePrev i)
            (chartTargetEuclid (I := I) (M := M) α))
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal (CatomE * (i.fst.val)⁻¹ ^ eAtomE) *
          ENNReal.ofReal
            ‖tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖)
    (h_prev_mem_succ : ∀ i : TensorEigenIdx (I := I) (M := M) g r s,
      MemWkp (d := Module.finrank ℝ E) (K + 1) 2 (fChartEffectivePrev i)
        (chartTargetEuclid (I := I) (M := M) α))
    (h_prev_zero : ∀ i : TensorEigenIdx (I := I) (M := M) g r s,
      fChartEffectivePrev i =ᵐ[(volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α \
          chartPouKernel (I := I) (M := M) α)] (fun _ => (0 : ℝ))) :
    ∃ (C : ℝ) (e : ℕ), 0 ≤ C ∧
      ∀ i : TensorEigenIdx (I := I) (M := M) g r s,
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (fun y => eigenvectorChartRHSDiffNumerator (I := I) (M := M)
              g r s i α P₀ m l (fChartEffectivePrev i) y)
            (chartTargetEuclid (I := I) (M := M) α)
          ≤ ENNReal.ofReal (C * (i.fst.val)⁻¹ ^ e) *
            ENNReal.ofReal
              ‖tensorResolventEigenbasisVec (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i‖ := by
  classical
  have h_prev_mem_K : ∀ i : TensorEigenIdx (I := I) (M := M) g r s,
      MemWkp (d := Module.finrank ℝ E) K 2 (fChartEffectivePrev i)
        (chartTargetEuclid (I := I) (M := M) α) := fun i =>
    (h_prev_mem_succ i).le_of_le (by omega)
  obtain ⟨CA, hCA_nn, hCA⟩ :=
    sharp_invGramDerivCoeff_mul_iteratedPartial_wkpNorm_le (I := I) (M := M) g r s α P₀ m K l
      CatomA eAtomA hCatomA_nn hAtomA_bd
  obtain ⟨CB, hCB_nn, hCB⟩ :=
    sharp_invGramCoeff_mul_iteratedPartialWeakDeriv_wkpNorm_le (I := I) (M := M) g r s α P₀ m K l
      CatomB eAtomB hCatomB_nn hAtomB_bd
  obtain ⟨CC, hCC_nn, hCC⟩ :=
    sharp_densityDeriv_mul_iteratedPartial_wkpNorm_le (I := I) (M := M) g r s α P₀ m K l
      CatomC eAtomC hAtomC_bd
  obtain ⟨CD, hCD_nn, hCD⟩ :=
    sharp_densityDeriv_mul_prevChartFun_wkpNorm_le (I := I) (M := M) g r s α m K l
      fChartEffectivePrev h_prev_mem_K h_prev_zero CatomD eAtomD hAtomD_bd
  obtain ⟨CE, hCE_nn, hCE⟩ :=
    sharp_density_mul_prevChartFunWeakDeriv_wkpNorm_le (I := I) (M := M) g r s α m K l
      fChartEffectivePrev h_prev_mem_succ h_prev_zero CatomE eAtomE hAtomE_bd
  set e : ℕ := max (max eAtomA (max eAtomB eAtomC)) (max eAtomD eAtomE)
    with he_def
  have heA : eAtomA ≤ e := le_max_of_le_left (le_max_left _ _)
  have heB : eAtomB ≤ e := le_max_of_le_left (le_trans (le_max_left _ _)
    (le_max_right _ _))
  have heC : eAtomC ≤ e := le_max_of_le_left (le_trans (le_max_right _ _)
    (le_max_right _ _))
  have heD : eAtomD ≤ e := le_max_of_le_right (le_max_left _ _)
  have heE : eAtomE ≤ e := le_max_of_le_right (le_max_right _ _)
  have hCA_prod_nn : 0 ≤ CA * CatomA := mul_nonneg hCA_nn hCatomA_nn
  have hCB_prod_nn : 0 ≤ CB * CatomB := mul_nonneg hCB_nn hCatomB_nn
  have hCC_prod_nn : 0 ≤ CC * CatomC := mul_nonneg hCC_nn hCatomC_nn
  have hCD_prod_nn : 0 ≤ CD * CatomD := mul_nonneg hCD_nn hCatomD_nn
  have hCE_prod_nn : 0 ≤ CE * CatomE := mul_nonneg hCE_nn hCatomE_nn
  refine ⟨CA * CatomA + CB * CatomB + CC * CatomC + CD * CatomD + CE * CatomE,
    e, by positivity, fun i => ?_⟩
  have hΩ_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  set Rhs : ℝ≥0∞ := ENNReal.ofReal
      ‖tensorResolventEigenbasisVec (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M)
          g r s) i‖ with hRhs_def
  set layerA : EuclN → ℝ := fun y => ∑ a : Fin (Module.finrank ℝ E),
    ∑ b : Fin (Module.finrank ℝ E),
      (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α a b
            (l (Fin.last m))) y)
          (EuclideanSpace.single b 1) *
        eigenvectorChartIteratedPartial (I := I) (M := M)
          g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)) y with hlayerA_def
  set layerB : EuclN → ℝ := fun y => ∑ a : Fin (Module.finrank ℝ E),
    ∑ b : Fin (Module.finrank ℝ E),
      weightedInvGramDerivOnEuclid (I := I) g α a b (l (Fin.last m)) y *
        DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          (d := Module.finrank ℝ E) 2 b
          (eigenvectorChartIteratedPartial (I := I) (M := M)
            g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)))
          (chartTargetEuclid (I := I) (M := M) α) y with hlayerB_def
  set layerC : EuclN → ℝ := fun y =>
    densityDerivOnEuclid (I := I) g α (l (Fin.last m)) y *
      eigenvectorChartIteratedPartial (I := I) (M := M) g r s i α P₀
        m (Fin.init l) y with hlayerC_def
  set layerD : EuclN → ℝ := fun y =>
    densityDerivOnEuclid (I := I) g α (l (Fin.last m)) y *
      fChartEffectivePrev i y with hlayerD_def
  set layerE : EuclN → ℝ := fun y =>
    densityOnEuclid (I := I) g α y *
      DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
        (d := Module.finrank ℝ E) 2 (l (Fin.last m))
        (fChartEffectivePrev i) (chartTargetEuclid (I := I) (M := M) α) y
    with hlayerE_def
  have h_num_eq : (fun y => eigenvectorChartRHSDiffNumerator
      (I := I) (M := M)
      g r s i α P₀ m l (fChartEffectivePrev i) y) =
      fun y => layerA y + layerB y - layerC y + layerD y + layerE y := by
    funext y
    show eigenvectorChartRHSDiffNumerator (I := I) (M := M)
        g r s i α P₀ m l (fChartEffectivePrev i) y =
      layerA y + layerB y - layerC y + layerD y + layerE y
    rw [hlayerA_def, hlayerB_def, hlayerC_def, hlayerD_def, hlayerE_def,
      eigenvectorChartRHSDiffNumerator]
  have hA_mem : MemWkp (d := Module.finrank ℝ E) K 2 layerA
      (chartTargetEuclid (I := I) (M := M) α) := by
    rw [hlayerA_def]
    refine sharp_memWkp_finset_sum (α := α) (K := K) Finset.univ
      (fun a _ => ?_)
    refine sharp_memWkp_finset_sum (α := α) (K := K) Finset.univ
      (fun b _ => ?_)
    obtain ⟨_Kc_ab, _hKc_ab_nn, hKc_ab⟩ := sharp_wkpNorm_coef_mul_factor_le_uniform
      (I := I) (M := M) α K
      (sharp_layerA_coeff_contDiffOn (I := I) (M := M) g α m l a b)
    exact (hKc_ab _
      (sharp_iter_memWkp (I := I) (M := M) g r s i α P₀ (m + 1) K
        (Fin.cons a (Fin.init l)))
      (eigenvectorChartIteratedPartial_ae_zero_off_chartPouKernel
        (I := I) (M := M) g r s i α P₀ (m + 1)
        (Fin.cons a (Fin.init l)))).1
  have hB_mem : MemWkp (d := Module.finrank ℝ E) K 2 layerB
      (chartTargetEuclid (I := I) (M := M) α) := by
    rw [hlayerB_def]
    refine sharp_memWkp_finset_sum (α := α) (K := K) Finset.univ
      (fun a _ => ?_)
    refine sharp_memWkp_finset_sum (α := α) (K := K) Finset.univ
      (fun b _ => ?_)
    obtain ⟨_Kc_ab, _hKc_ab_nn, hKc_ab⟩ := sharp_wkpNorm_coef_mul_factor_le_uniform
      (I := I) (M := M) α K
      (weightedInvGramDerivOnEuclid_contDiffOn (I := I) g α a b (l (Fin.last m)))
    have h_chosen_mem : MemWkp (d := Module.finrank ℝ E) K 2
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          (d := Module.finrank ℝ E) 2 b
          (eigenvectorChartIteratedPartial (I := I) (M := M)
            g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)))
          (chartTargetEuclid (I := I) (M := M) α))
        (chartTargetEuclid (I := I) (M := M) α) :=
      (sharp_iter_memWkp (I := I) (M := M) g r s i α P₀ (m + 1)
        (K + 1) (Fin.cons a (Fin.init l))).chosenWeakPartial_mem b
    have h_chosen_ae_zero :
        DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
            (d := Module.finrank ℝ E) 2 b
            (eigenvectorChartIteratedPartial (I := I) (M := M)
              g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)))
            (chartTargetEuclid (I := I) (M := M) α)
          =ᵐ[(volume : Measure EuclN).restrict
            (chartTargetEuclid (I := I) (M := M) α \
              chartPouKernel (I := I) (M := M) α)] (fun _ => (0 : ℝ)) :=
      chosenWeakPartialOrZero_ae_zero_off_chartPouKernel_of_ae_zero
        (I := I) (M := M) α
        (eigenvectorChartIteratedPartial_ae_zero_off_chartPouKernel
          (I := I) (M := M) g r s i α P₀ (m + 1)
          (Fin.cons a (Fin.init l))) b
    exact (hKc_ab _ h_chosen_mem h_chosen_ae_zero).1
  have hC_mem : MemWkp (d := Module.finrank ℝ E) K 2 layerC
      (chartTargetEuclid (I := I) (M := M) α) := by
    rw [hlayerC_def]
    obtain ⟨_Kc, _hKc_nn, hKc⟩ := sharp_wkpNorm_coef_mul_factor_le_uniform
      (I := I) (M := M) α K
      (densityDerivOnEuclid_contDiffOn (I := I) g α (l (Fin.last m)))
    exact (hKc _
      (sharp_iter_memWkp (I := I) (M := M) g r s i α P₀ m K
        (Fin.init l))
      (eigenvectorChartIteratedPartial_ae_zero_off_chartPouKernel
        (I := I) (M := M) g r s i α P₀ m (Fin.init l))).1
  have hD_mem : MemWkp (d := Module.finrank ℝ E) K 2 layerD
      (chartTargetEuclid (I := I) (M := M) α) := by
    rw [hlayerD_def]
    obtain ⟨_Kc, _hKc_nn, hKc⟩ := sharp_wkpNorm_coef_mul_factor_le_uniform
      (I := I) (M := M) α K
      (densityDerivOnEuclid_contDiffOn (I := I) g α (l (Fin.last m)))
    exact (hKc _ (h_prev_mem_K i) (h_prev_zero i)).1
  have hE_mem : MemWkp (d := Module.finrank ℝ E) K 2 layerE
      (chartTargetEuclid (I := I) (M := M) α) := by
    rw [hlayerE_def]
    obtain ⟨_Kc, _hKc_nn, hKc⟩ := sharp_wkpNorm_coef_mul_factor_le_uniform
      (I := I) (M := M) α K (densityOnEuclid_contDiffOn (I := I) g α)
    have h_chosen_mem : MemWkp (d := Module.finrank ℝ E) K 2
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          (d := Module.finrank ℝ E) 2 (l (Fin.last m))
          (fChartEffectivePrev i) (chartTargetEuclid (I := I) (M := M) α))
        (chartTargetEuclid (I := I) (M := M) α) :=
      (h_prev_mem_succ i).chosenWeakPartial_mem (l (Fin.last m))
    have h_chosen_ae_zero :
        DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
            (d := Module.finrank ℝ E) 2 (l (Fin.last m))
            (fChartEffectivePrev i) (chartTargetEuclid (I := I) (M := M) α)
          =ᵐ[(volume : Measure EuclN).restrict
            (chartTargetEuclid (I := I) (M := M) α \
              chartPouKernel (I := I) (M := M) α)] (fun _ => (0 : ℝ)) :=
      chosenWeakPartialOrZero_ae_zero_off_chartPouKernel_of_ae_zero
        (I := I) (M := M) α (h_prev_zero i) (l (Fin.last m))
    exact (hKc _ h_chosen_mem h_chosen_ae_zero).1
  have hCA_e : iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 layerA
      (chartTargetEuclid (I := I) (M := M) α) ≤
      ENNReal.ofReal (CA * CatomA * (i.fst.val)⁻¹ ^ e) * Rhs := by
    refine le_trans (hCA i) (mul_le_mul' ?_ (le_refl _))
    exact sharp_ofReal_const_pow_eigen_inv_le (I := I) (M := M)
      g r s i hCA_prod_nn heA
  have hCB_e : iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 layerB
      (chartTargetEuclid (I := I) (M := M) α) ≤
      ENNReal.ofReal (CB * CatomB * (i.fst.val)⁻¹ ^ e) * Rhs := by
    refine le_trans (hCB i) (mul_le_mul' ?_ (le_refl _))
    exact sharp_ofReal_const_pow_eigen_inv_le (I := I) (M := M)
      g r s i hCB_prod_nn heB
  have hCC_e : iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 layerC
      (chartTargetEuclid (I := I) (M := M) α) ≤
      ENNReal.ofReal (CC * CatomC * (i.fst.val)⁻¹ ^ e) * Rhs := by
    refine le_trans (hCC i) (mul_le_mul' ?_ (le_refl _))
    exact sharp_ofReal_const_pow_eigen_inv_le (I := I) (M := M)
      g r s i hCC_prod_nn heC
  have hCD_e : iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 layerD
      (chartTargetEuclid (I := I) (M := M) α) ≤
      ENNReal.ofReal (CD * CatomD * (i.fst.val)⁻¹ ^ e) * Rhs := by
    refine le_trans (hCD i) (mul_le_mul' ?_ (le_refl _))
    exact sharp_ofReal_const_pow_eigen_inv_le (I := I) (M := M)
      g r s i hCD_prod_nn heD
  have hCE_e : iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 layerE
      (chartTargetEuclid (I := I) (M := M) α) ≤
      ENNReal.ofReal (CE * CatomE * (i.fst.val)⁻¹ ^ e) * Rhs := by
    refine le_trans (hCE i) (mul_le_mul' ?_ (le_refl _))
    exact sharp_ofReal_const_pow_eigen_inv_le (I := I) (M := M)
      g r s i hCE_prod_nn heE
  rw [h_num_eq]
  set sAB : EuclN → ℝ := fun y => layerA y + layerB y with hsAB_def
  set sABC : EuclN → ℝ := fun y => sAB y - layerC y with hsABC_def
  set sABCD : EuclN → ℝ := fun y => sABC y + layerD y with hsABCD_def
  have hAB_mem : MemWkp (d := Module.finrank ℝ E) K 2 sAB
      (chartTargetEuclid (I := I) (M := M) α) :=
    MemWkp.add (d := Module.finrank ℝ E) (by norm_num) hΩ_open hA_mem hB_mem
  have hABC_mem : MemWkp (d := Module.finrank ℝ E) K 2 sABC
      (chartTargetEuclid (I := I) (M := M) α) :=
    MemWkp.sub (d := Module.finrank ℝ E) (by norm_num) hΩ_open hAB_mem hC_mem
  have hABCD_mem : MemWkp (d := Module.finrank ℝ E) K 2 sABCD
      (chartTargetEuclid (I := I) (M := M) α) :=
    MemWkp.add (d := Module.finrank ℝ E) (by norm_num) hΩ_open hABC_mem hD_mem
  have h_sAB_le : iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 sAB
      (chartTargetEuclid (I := I) (M := M) α) ≤
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 layerA
          (chartTargetEuclid (I := I) (M := M) α)
        + iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 layerB
          (chartTargetEuclid (I := I) (M := M) α) :=
    wkpNorm_add_le (d := Module.finrank ℝ E) (by norm_num) hΩ_open hA_mem hB_mem
  have h_sABC_le : iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 sABC
      (chartTargetEuclid (I := I) (M := M) α) ≤
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 sAB
          (chartTargetEuclid (I := I) (M := M) α)
        + iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 layerC
          (chartTargetEuclid (I := I) (M := M) α) :=
    sharp_wkpNorm_sub_le hΩ_open hAB_mem hC_mem
  have h_sABCD_le : iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 sABCD
      (chartTargetEuclid (I := I) (M := M) α) ≤
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 sABC
          (chartTargetEuclid (I := I) (M := M) α)
        + iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 layerD
          (chartTargetEuclid (I := I) (M := M) α) :=
    wkpNorm_add_le (d := Module.finrank ℝ E) (by norm_num) hΩ_open hABC_mem hD_mem
  have h_split : (fun y => layerA y + layerB y - layerC y + layerD y
        + layerE y) = (fun y => sABCD y + layerE y) := by
    funext y
    rw [hsABCD_def, hsABC_def, hsAB_def]
  have h_tri :
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (fun y => layerA y + layerB y - layerC y + layerD y + layerE y)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 layerA
            (chartTargetEuclid (I := I) (M := M) α)
          + iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 layerB
            (chartTargetEuclid (I := I) (M := M) α)
          + iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 layerC
            (chartTargetEuclid (I := I) (M := M) α)
          + iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 layerD
            (chartTargetEuclid (I := I) (M := M) α)
          + iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 layerE
            (chartTargetEuclid (I := I) (M := M) α) := by
    rw [h_split]
    have h_outer : iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
        (fun y => sABCD y + layerE y)
        (chartTargetEuclid (I := I) (M := M) α) ≤
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 sABCD
            (chartTargetEuclid (I := I) (M := M) α)
          + iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 layerE
            (chartTargetEuclid (I := I) (M := M) α) :=
      wkpNorm_add_le (d := Module.finrank ℝ E) (by norm_num) hΩ_open
        hABCD_mem hE_mem
    refine le_trans h_outer ?_
    refine add_le_add ?_ (le_refl _)
    refine le_trans h_sABCD_le ?_
    refine add_le_add ?_ (le_refl _)
    refine le_trans h_sABC_le ?_
    refine add_le_add ?_ (le_refl _)
    exact h_sAB_le
  refine le_trans h_tri ?_
  have h_five :
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 layerA
          (chartTargetEuclid (I := I) (M := M) α)
        + iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 layerB
          (chartTargetEuclid (I := I) (M := M) α)
        + iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 layerC
          (chartTargetEuclid (I := I) (M := M) α)
        + iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 layerD
          (chartTargetEuclid (I := I) (M := M) α)
        + iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 layerE
          (chartTargetEuclid (I := I) (M := M) α)
      ≤ ENNReal.ofReal (CA * CatomA * (i.fst.val)⁻¹ ^ e) * Rhs +
        ENNReal.ofReal (CB * CatomB * (i.fst.val)⁻¹ ^ e) * Rhs +
        ENNReal.ofReal (CC * CatomC * (i.fst.val)⁻¹ ^ e) * Rhs +
        ENNReal.ofReal (CD * CatomD * (i.fst.val)⁻¹ ^ e) * Rhs +
        ENNReal.ofReal (CE * CatomE * (i.fst.val)⁻¹ ^ e) * Rhs :=
    add_le_add (add_le_add (add_le_add (add_le_add hCA_e hCB_e) hCC_e) hCD_e)
      hCE_e
  refine le_trans h_five ?_
  set μi : ℝ := (i.fst.val)⁻¹ ^ e with hμi_def
  have hμi_nn : 0 ≤ μi := by
    rw [hμi_def]
    have h1 : 1 ≤ (i.fst.val)⁻¹ :=
      sharp_eigen_inv_one_le (I := I) (M := M) g r s i
    have : 0 ≤ (i.fst.val)⁻¹ := le_trans zero_le_one h1
    exact pow_nonneg this _
  have h_pull :
      ENNReal.ofReal (CA * CatomA * (i.fst.val)⁻¹ ^ e) * Rhs +
        ENNReal.ofReal (CB * CatomB * (i.fst.val)⁻¹ ^ e) * Rhs +
        ENNReal.ofReal (CC * CatomC * (i.fst.val)⁻¹ ^ e) * Rhs +
        ENNReal.ofReal (CD * CatomD * (i.fst.val)⁻¹ ^ e) * Rhs +
        ENNReal.ofReal (CE * CatomE * (i.fst.val)⁻¹ ^ e) * Rhs
        = ENNReal.ofReal ((CA * CatomA + CB * CatomB + CC * CatomC +
            CD * CatomD + CE * CatomE) * (i.fst.val)⁻¹ ^ e) * Rhs := by
    have hp1 : 0 ≤ CA * CatomA + CB * CatomB := add_nonneg hCA_prod_nn hCB_prod_nn
    have hp2 : 0 ≤ CA * CatomA + CB * CatomB + CC * CatomC :=
      add_nonneg hp1 hCC_prod_nn
    have hp3 : 0 ≤ CA * CatomA + CB * CatomB + CC * CatomC + CD * CatomD :=
      add_nonneg hp2 hCD_prod_nn
    have h_sum_ofReal :
        ENNReal.ofReal (CA * CatomA * (i.fst.val)⁻¹ ^ e) +
          ENNReal.ofReal (CB * CatomB * (i.fst.val)⁻¹ ^ e) +
          ENNReal.ofReal (CC * CatomC * (i.fst.val)⁻¹ ^ e) +
          ENNReal.ofReal (CD * CatomD * (i.fst.val)⁻¹ ^ e) +
          ENNReal.ofReal (CE * CatomE * (i.fst.val)⁻¹ ^ e)
          = ENNReal.ofReal ((CA * CatomA + CB * CatomB + CC * CatomC +
              CD * CatomD + CE * CatomE) * (i.fst.val)⁻¹ ^ e) := by
      rw [add_mul, add_mul, add_mul, add_mul,
        ENNReal.ofReal_add (by positivity) (mul_nonneg hCE_prod_nn hμi_nn),
        ENNReal.ofReal_add (by positivity) (mul_nonneg hCD_prod_nn hμi_nn),
        ENNReal.ofReal_add (by positivity) (mul_nonneg hCC_prod_nn hμi_nn),
        ENNReal.ofReal_add (mul_nonneg hCA_prod_nn hμi_nn)
          (mul_nonneg hCB_prod_nn hμi_nn)]
    calc ENNReal.ofReal (CA * CatomA * (i.fst.val)⁻¹ ^ e) * Rhs +
            ENNReal.ofReal (CB * CatomB * (i.fst.val)⁻¹ ^ e) * Rhs +
            ENNReal.ofReal (CC * CatomC * (i.fst.val)⁻¹ ^ e) * Rhs +
            ENNReal.ofReal (CD * CatomD * (i.fst.val)⁻¹ ^ e) * Rhs +
            ENNReal.ofReal (CE * CatomE * (i.fst.val)⁻¹ ^ e) * Rhs
        = (ENNReal.ofReal (CA * CatomA * (i.fst.val)⁻¹ ^ e) +
            ENNReal.ofReal (CB * CatomB * (i.fst.val)⁻¹ ^ e) +
            ENNReal.ofReal (CC * CatomC * (i.fst.val)⁻¹ ^ e) +
            ENNReal.ofReal (CD * CatomD * (i.fst.val)⁻¹ ^ e) +
            ENNReal.ofReal (CE * CatomE * (i.fst.val)⁻¹ ^ e)) * Rhs := by
          rw [add_mul, add_mul, add_mul, add_mul]
      _ = ENNReal.ofReal ((CA * CatomA + CB * CatomB + CC * CatomC +
              CD * CatomD + CE * CatomE) * (i.fst.val)⁻¹ ^ e) * Rhs := by
          rw [h_sum_ofReal]
  rw [h_pull]

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/RightHandSide/Differentiated/Eigenvalue/NumeratorBound.lean ======
