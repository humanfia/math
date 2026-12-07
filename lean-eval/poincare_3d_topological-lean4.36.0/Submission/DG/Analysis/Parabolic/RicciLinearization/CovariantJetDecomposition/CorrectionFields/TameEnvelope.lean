-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Sobolev/TensorHilbert/RicciDeTurck/Remainder/CovariantOrderTerms/OrderOneKoszulTameEnvelope.lean, DifferentialGeometry/Analysis/Sobolev/TensorHilbert/RicciDeTurck/ConnectionDifference/OrderOne/TameEnvelope.lean, DifferentialGeometry/Analysis/Sobolev/TensorHilbert/RicciDeTurck/ConnectionDifference/OrderZero/KernelJetGrid.lean, DifferentialGeometry/Analysis/Parabolic/RicciLinearization/CovariantJetDecomposition/CorrectionFields/TameEnvelope.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Sobolev.TensorHilbert.RicciDeTurck.Remainder.Coefficient.PerOrderEnvelopes
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.Product.JetIntegral
import Submission.DG.Analysis.Spectral.Tensor.UniformChartBounds.FiberNorm.UniformBound
import Submission.DG.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.CoefficientFields
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.Envelope
import Submission.DG.Analysis.Parabolic.RicciLinearization.ConnectionDifference.Coefficients
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.OperatorField.Algebra.InputSlotSymmetrization
import Submission.DG.Analysis.Sobolev.TensorHilbert.RicciDeTurck.Remainder.ResidualField.GridWindow.Basic

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Sobolev/TensorHilbert/RicciDeTurck/Remainder/CovariantOrderTerms/OrderOneKoszulTameEnvelope.lean ======
section


open DifferentialGeometry.TensorMetric
  (riemannianFiberNormSq riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Connection

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold DifferentialGeometry.Tensor0SBundle
    ContinuousLinearMap
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Sobolev
    DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
  (ricciFirstOrderKoszulCoeff raisedKoszul)
open DifferentialGeometry.Analysis.Spectral.DeTurck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

theorem cometricCastG0_perOrder_l2_tameEnvelope
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ K : ℕ → ℝ, (∀ l, 0 ≤ K l) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (_hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        ∀ (l : ℕ),
          ‖iteratedCovGrad (I := I) g₀ 3 1 l (cometricDoubleTraceCastG0 (I := I) g₀ g₁)‖ ^ 2 ≤
            K l * (1 + ∑ j ∈ Finset.range (l + 1),
              ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
  classical
  set Φ : SmoothCcTensor g₀ 3 1 := cometricDoubleTraceField (I := I) g₀ 1 with hΦ_def
  obtain ⟨C_base, hC_base_nn, hC_base⟩ :=
    exists_metricComparisonDifferenceEndomorphismField_covariant_jet_bound
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨K_t, hK_t_nn, hK_t⟩ :=
    antidiagonalTupleGrid_integral_ballUniform_tameWindow (I := I) (M := M) g₀ a ha_super hR
  have hSΦ_ex : ∀ i : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 3 (1 + i) x
        ((iteratedCovGrad (I := I) g₀ 3 1 i Φ).toSection x) ≤ K :=
    fun i => exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g₀ 3 (1 + i)
      (iteratedCovGrad (I := I) g₀ 3 1 i Φ)
  choose SΦ hSΦ_nn hSΦ using hSΦ_ex
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  set KW : ℕ → ℝ := fun q => fr ^ 2 * C_base q * K_t q with hKW_def
  have hKW_nn : ∀ q, 0 ≤ KW q := by
    intro q
    simp only [hKW_def]
    exact mul_nonneg (mul_nonneg (by positivity) (hC_base_nn q)) (hK_t_nn q)
  set KD : ℕ → ℝ := fun l => diagonalGridGrowthFactor (E := E) l *
    (∑ i' ∈ Finset.range (l + 1), SΦ i') * (∑ q ∈ Finset.range (l + 1), KW q) with hKD_def
  have hKD_nn : ∀ l, 0 ≤ KD l := by
    intro l
    simp only [hKD_def]
    exact mul_nonneg (mul_nonneg (operatorFieldApplicationGdiag_nonneg _)
      (Finset.sum_nonneg (fun i' _ => hSΦ_nn i'))) (Finset.sum_nonneg (fun q _ => hKW_nn q))
  set aL : ℕ → ℝ := fun l => ‖iteratedCovGrad (I := I) g₀ 3 1 l Φ‖ ^ 2 with haL_def
  have haL_nn : ∀ l, 0 ≤ aL l := by
    intro l; simp only [haL_def]; positivity
  refine ⟨fun l => 2 * aL l + 2 * KD l,
    fun l => by linarith [haL_nn l, hKD_nn l], ?_⟩
  intro g₁ P δ hδ_le hδ htie hPball l
  have hwin_nn : 0 ≤ ∑ j ∈ Finset.range (l + 1),
      ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  by_cases hMne : Nonempty M
  · obtain ⟨x₀⟩ := hMne
    have hδ0 : 0 ≤ δ := by
      obtain ⟨v, hv⟩ : ∃ v : TangentSpace I x₀, v ≠ 0 := by
        have : Nontrivial (TangentSpace I x₀) := by
          have hfr' : 0 < Module.finrank ℝ (TangentSpace I x₀) := by
            have heq : Module.finrank ℝ (TangentSpace I x₀) = Module.finrank ℝ E := rfl
            rw [heq]; exact Nat.pos_of_ne_zero (NeZero.ne _)
          exact Module.nontrivial_of_finrank_pos hfr'
        exact exists_ne 0
      have hpos : 0 < g₀.inner x₀ v v := g₀.pos x₀ v hv
      have hbound := hδ x₀ v v
      have hsqrt_pos : 0 < Real.sqrt (g₀.inner x₀ v v) := Real.sqrt_pos.mpr hpos
      have habs_nn : 0 ≤ |ccTensorBilinSymm (I := I) g₀ P x₀ v v| := abs_nonneg _
      by_contra hδc
      have hδc' : δ < 0 := lt_of_not_ge hδc
      have hrhs_neg : δ * Real.sqrt (g₀.inner x₀ v v) * Real.sqrt (g₀.inner x₀ v v) < 0 := by
        have h1 : δ * Real.sqrt (g₀.inner x₀ v v) < 0 := mul_neg_of_neg_of_pos hδc' hsqrt_pos
        exact mul_neg_of_neg_of_pos h1 hsqrt_pos
      linarith [le_trans habs_nn hbound]
    set W : SmoothCcTensor g₀ 3 3 :=
      endoSlotZeroCcTensor (I := I) (M := M) g₀ 2 (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)
      with hW_def
    have hid : cometricDoubleTraceCastG0 (I := I) g₀ g₁ =
        Φ + ccOperatorFieldComp (I := I) (M := M) g₀ 3 3 1 Φ W := by
      have h := cometricCastG0_eq_doubleTrace_add_ccOperatorFieldComp (I := I) g₀ g₁
      rw [← hΦ_def, ← hW_def] at h
      exact h
    have hstep2 : ∀ q : ℕ,
        ‖iteratedCovGrad (I := I) g₀ 3 3 q W‖ ^ 2 ≤
          KW q * (1 + ∑ j ∈ Finset.range (q + 1),
            ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
      intro q
      obtain ⟨hgi, hgb⟩ := hK_t P hPball q
      have hpt : ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ 3 (3 + q) x
              ((iteratedCovGrad (I := I) g₀ 3 3 q W).toSection x) ≤
            fr ^ 2 * C_base q *
              (∑ n ∈ Finset.range (q + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n q,
                ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                  ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)) := by
        intro x
        have h1 := riemannianFiberNormSq_iteratedCovGrad_slotInsertEndoCc_le_endo (I := I) g₀ 2
          (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁) q x
        rw [← hW_def, ← hfr_def] at h1
        have h2 := hC_base g₁ P htie hδ_le hδ0 hδ q x
        calc riemannianFiberNormSq (I := I) (M := M) g₀ 3 (3 + q) x
              ((iteratedCovGrad (I := I) g₀ 3 3 q W).toSection x)
            ≤ fr ^ 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + q) x
                ((iteratedCovGrad (I := I) g₀ 1 1 q
                  (endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
                    (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))).toSection x) := h1
          _ ≤ fr ^ 2 * (C_base q *
                (∑ n ∈ Finset.range (q + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n q,
                  ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                    ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x))) :=
              mul_le_mul_of_nonneg_left h2 (sq_nonneg fr)
          _ = fr ^ 2 * C_base q *
                (∑ n ∈ Finset.range (q + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n q,
                  ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                    ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)) := by ring
      have hint : MeasureTheory.Integrable
          (fun x => fr ^ 2 * C_base q *
            (∑ n ∈ Finset.range (q + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n q,
              ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)))
          (riemannianVolumeMeasure (I := I) (M := M) g₀) := hgi.const_mul _
      have hkey := normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g₀ 3 (3 + q)
        (iteratedCovGrad (I := I) g₀ 3 3 q W) _ hint hpt
      refine le_trans hkey ?_
      rw [MeasureTheory.integral_const_mul]
      calc fr ^ 2 * C_base q *
              (∫ x, ∑ n ∈ Finset.range (q + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n q,
                ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                  ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)
                ∂(riemannianVolumeMeasure (I := I) (M := M) g₀))
          ≤ fr ^ 2 * C_base q * (K_t q * (1 + ∑ j ∈ Finset.range (q + 1),
              ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hgb
              (mul_nonneg (by positivity) (hC_base_nn q))
        _ = KW q * (1 + ∑ j ∈ Finset.range (q + 1),
              ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
            simp only [hKW_def]; ring
    have hstep3 :
        ‖iteratedCovGrad (I := I) g₀ 3 1 l (ccOperatorFieldComp (I := I) (M := M) g₀ 3 3 1 Φ W)‖ ^ 2
          ≤
          KD l * (1 + ∑ j ∈ Finset.range (l + 1),
            ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
      have hpt : ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ 3 (1 + l) x
              ((iteratedCovGrad (I := I) g₀ 3 1 l
                (ccOperatorFieldComp (I := I) (M := M) g₀ 3 3 1 Φ W)).toSection x) ≤
            (diagonalGridGrowthFactor (E := E) l * (∑ i' ∈ Finset.range (l + 1), SΦ i')) *
              (∑ q ∈ Finset.range (l + 1),
                riemannianFiberNormSq (I := I) (M := M) g₀ 3 (3 + q) x
                  ((iteratedCovGrad (I := I) g₀ 3 3 q W).toSection x)) := by
        intro x
        refine le_trans
          (riemannianFiberNormSq_iteratedCovGrad_ccTensorCompose_diagonalProductGrid_leftFactor_le
          (I := I) (M := M) g₀ l 3 3 1 Φ W x) ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (operatorFieldApplicationGdiag_nonneg _)
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum (fun i' _ => ?_)
        refine mul_le_mul (hSΦ i' x) ?_
          (Finset.sum_nonneg (fun q _ => riemannianFiberNormSq_nonneg _ _ _ _ _)) (hSΦ_nn i')
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_
          (fun q _ _ => riemannianFiberNormSq_nonneg _ _ _ _ _)
        intro q hq
        rw [Finset.mem_range] at hq ⊢
        omega
      have hint : MeasureTheory.Integrable
          (fun x => (diagonalGridGrowthFactor (E := E) l * (∑ i' ∈ Finset.range (l + 1), SΦ i')) *
            (∑ q ∈ Finset.range (l + 1),
              riemannianFiberNormSq (I := I) (M := M) g₀ 3 (3 + q) x
                ((iteratedCovGrad (I := I) g₀ 3 3 q W).toSection x)))
          (riemannianVolumeMeasure (I := I) (M := M) g₀) := by
        apply MeasureTheory.Integrable.const_mul
        apply MeasureTheory.integrable_finsetSum
        intro q _
        exact integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g₀ 3 (3 + q)
          (iteratedCovGrad (I := I) g₀ 3 3 q W)
      have hkey := normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g₀ 3 (1 + l)
        (iteratedCovGrad (I := I) g₀ 3 1 l (ccOperatorFieldComp (I := I) (M := M) g₀ 3 3 1 Φ W)) _
          hint hpt
      refine le_trans hkey ?_
      rw [MeasureTheory.integral_const_mul,
        MeasureTheory.integral_finsetSum _ (fun q _ =>
          integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g₀ 3 (3 + q)
            (iteratedCovGrad (I := I) g₀ 3 3 q W))]
      have hconv : ∀ q ∈ Finset.range (l + 1),
          (∫ x, riemannianFiberNormSq (I := I) (M := M) g₀ 3 (3 + q) x
              ((iteratedCovGrad (I := I) g₀ 3 3 q W).toSection x)
            ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) =
          ‖iteratedCovGrad (I := I) g₀ 3 3 q W‖ ^ 2 := by
        intro q _
        rw [SmoothCcTensor.norm_def,
          tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs (I := I) (M := M) g₀ 3 (3 + q)
            (iteratedCovGrad (I := I) g₀ 3 3 q W)]
      rw [Finset.sum_congr rfl hconv]
      have hWsum : ∑ q ∈ Finset.range (l + 1), ‖iteratedCovGrad (I := I) g₀ 3 3 q W‖ ^ 2 ≤
          (∑ q ∈ Finset.range (l + 1), KW q) *
            (1 + ∑ j ∈ Finset.range (l + 1),
              ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum (fun q hq => ?_)
        refine le_trans (hstep2 q) ?_
        refine mul_le_mul_of_nonneg_left ?_ (hKW_nn q)
        have hsub : ∑ j ∈ Finset.range (q + 1),
              ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 ≤
            ∑ j ∈ Finset.range (l + 1),
              ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono ?_) (fun j _ _ => sq_nonneg _)
          rw [Finset.mem_range] at hq
          omega
        linarith
      calc (diagonalGridGrowthFactor (E := E) l * (∑ i' ∈ Finset.range (l + 1), SΦ i')) *
              (∑ q ∈ Finset.range (l + 1), ‖iteratedCovGrad (I := I) g₀ 3 3 q W‖ ^ 2)
          ≤ (diagonalGridGrowthFactor (E := E) l * (∑ i' ∈ Finset.range (l + 1), SΦ i')) *
              ((∑ q ∈ Finset.range (l + 1), KW q) *
                (1 + ∑ j ∈ Finset.range (l + 1),
                  ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hWsum
              (mul_nonneg (operatorFieldApplicationGdiag_nonneg _) (Finset.sum_nonneg (fun i' _ => hSΦ_nn i')))
        _ = KD l * (1 + ∑ j ∈ Finset.range (l + 1),
              ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
            simp only [hKD_def]; ring
    rw [hid, iteratedCovGrad_add (I := I) g₀ 3 1 l Φ
      (ccOperatorFieldComp (I := I) (M := M) g₀ 3 3 1 Φ W)]
    have haLl : ‖iteratedCovGrad (I := I) g₀ 3 1 l Φ‖ ^ 2 ≤
        aL l * (1 + ∑ j ∈ Finset.range (l + 1),
          ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
      have h1 : aL l = ‖iteratedCovGrad (I := I) g₀ 3 1 l Φ‖ ^ 2 := by simp only [haL_def]
      nlinarith only [haL_nn l, hwin_nn]
    have hsq := pow_le_pow_left₀ (norm_nonneg (iteratedCovGrad (I := I) g₀ 3 1 l Φ +
        iteratedCovGrad (I := I) g₀ 3 1 l (ccOperatorFieldComp (I := I) (M := M) g₀ 3 3 1 Φ W)))
      (norm_add_le (iteratedCovGrad (I := I) g₀ 3 1 l Φ)
        (iteratedCovGrad (I := I) g₀ 3 1 l (ccOperatorFieldComp (I := I) (M := M) g₀ 3 3 1 Φ W))) 2
    nlinarith only [hsq, hstep3, haLl,
      sq_nonneg (‖iteratedCovGrad (I := I) g₀ 3 1 l Φ‖ -
        ‖iteratedCovGrad (I := I) g₀ 3 1 l (ccOperatorFieldComp (I := I) (M := M) g₀ 3 3 1 Φ W)‖)]
  · have hem : IsEmpty M := not_nonempty_iff.mp hMne
    have hz : ‖iteratedCovGrad (I := I) g₀ 3 1 l (cometricDoubleTraceCastG0 (I := I) g₀ g₁)‖ =
      0 := by
      rw [SmoothCcTensor.norm_def, tensorL2Norm_def, tensorL2Inner,
        MeasureTheory.integral_of_isEmpty, Real.sqrt_zero]
    rw [hz]
    have hnn : 0 ≤ 2 * aL l + 2 * KD l := by linarith [haL_nn l, hKD_nn l]
    nlinarith only [hwin_nn, hnn]

theorem ricciFirstOrderKoszulCoeff_perOrder_l2_tameEnvelope
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (_hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        ∀ (i : ℕ),
          ‖iteratedCovGrad (I := I) g₀ 3 2 i
              (ricciFirstOrderKoszulCoeff (I := I) (M := M) g₀ g₁)‖ ^ 2 ≤
            K i * (1 + ∑ j ∈ Finset.range (i + 2),
              ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
  classical
  obtain ⟨ΛA, FΦ, hΛA, hFΦ_nn, hΦfeed⟩ :=
    raisedKoszul_order0sup_jetL2_ballUniform (I := I) (M := M) g₀ a ha_super hR hδ₀
  obtain ⟨ΛB, FW, hΛB, hFW_nn, hWfeed⟩ :=
    cometricDoubleTraceField_order0sup_jetL2_ballUniform
      (I := I) (M := M) g₀ a ha_super hR hδ₀
  obtain ⟨KC, hKC_nn, hKC⟩ :=
    cometricCastG0_perOrder_l2_tameEnvelope (I := I) (M := M) g₀ a ha_super hR hδ₀
  refine ⟨fun i => diagonalGridGrowthFactor (E := E) i *
      (exists_integrated_iteratedCovGrad_diagonalProductGrid_twoTerm_rs_le
        (I := I) (M := M) g₀ 1 3 2 1 i).choose *
      (ΛB ^ 2 * 10 + ΛA ^ 2 * ∑ l ∈ Finset.range (i + 1), KC l),
    fun i => by
      refine mul_nonneg (mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) i)
        (exists_integrated_iteratedCovGrad_diagonalProductGrid_twoTerm_rs_le
          (I := I) (M := M) g₀ 1 3 2 1 i).choose_spec.1) (add_nonneg ?_ ?_)
      · exact mul_nonneg (sq_nonneg _) (by norm_num)
      · exact mul_nonneg (sq_nonneg _)
          (Finset.sum_nonneg (fun l _ => hKC_nn l)), ?_⟩
  intro g₁ P δ hδ_le hδ htie hPball i
  obtain ⟨hΦsup, hΦsum⟩ := hΦfeed g₁ P hδ_le hδ htie hPball
  obtain ⟨hWsup, hWsum⟩ := hWfeed g₁ P hδ_le hδ htie hPball
  obtain ⟨hgrid_int, hgrid_bound⟩ :=
    (exists_integrated_iteratedCovGrad_diagonalProductGrid_twoTerm_rs_le
      (I := I) (M := M) g₀ 1 3 2 1 i).choose_spec.2
      (raisedKoszul (I := I) g₀ g₁) (cometricDoubleTraceCastG0 (I := I) g₀ g₁) ΛA ΛB hΛA hΛB hΦsup
        hWsup
  rw [ricciFirstOrderKoszulCoeff_eq_raisedKoszul_contract_cometricDoubleTraceCastG0 (I := I) (M := M)
    g₀ g₁]
  have key := normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g₀ 3 (2 + i)
    (iteratedCovGrad (I := I) g₀ 3 2 i
      (ccOperatorFieldComp (I := I) (M := M) g₀ 3 1 2 (raisedKoszul (I := I) g₀ g₁)
        (cometricDoubleTraceCastG0 (I := I) g₀ g₁)))
    (fun x => diagonalGridGrowthFactor (E := E) i *
      ∑ n ∈ Finset.range (i + 1),
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + n) x
            ((iteratedCovGrad (I := I) g₀ 1 2 n (raisedKoszul (I := I) g₀ g₁)).toSection x)
          * ∑ l ∈ Finset.range (i + 1 - n),
              riemannianFiberNormSq (I := I) (M := M) g₀ 3 (1 + l) x
                ((iteratedCovGrad (I := I) g₀ 3 1 l
                  (cometricDoubleTraceCastG0 (I := I) g₀ g₁)).toSection x))
    (hgrid_int.const_mul (diagonalGridGrowthFactor (E := E) i))
    (fun x =>
      riemannianFiberNormSq_iteratedCovGrad_ccTensorCompose_diagonalProductGrid_leftFactor_le
      (I := I) (M := M) g₀
      i 3 1 2 (raisedKoszul (I := I) g₀ g₁) (cometricDoubleTraceCastG0 (I := I) g₀ g₁) x)
  refine le_trans key ?_
  rw [MeasureTheory.integral_const_mul]
  have hAnn : (0 : ℝ) ≤ diagonalGridGrowthFactor (E := E) i := operatorFieldApplicationGdiag_nonneg (E := E) i
  have hCnn : (0 : ℝ) ≤ (exists_integrated_iteratedCovGrad_diagonalProductGrid_twoTerm_rs_le
      (I := I) (M := M) g₀ 1 3 2 1 i).choose :=
    (exists_integrated_iteratedCovGrad_diagonalProductGrid_twoTerm_rs_le
      (I := I) (M := M) g₀ 1 3 2 1 i).choose_spec.1
  have hwin2_nn : 0 ≤ ∑ j ∈ Finset.range (i + 2),
      ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hSa : ∑ n ∈ Finset.range (i + 1),
        ‖iteratedCovGrad (I := I) g₀ 1 2 n (raisedKoszul (I := I) g₀ g₁)‖ ^ 2 ≤
      10 * (1 + ∑ j ∈ Finset.range (i + 2),
        ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
    have h1 : ∑ n ∈ Finset.range (i + 1),
          ‖iteratedCovGrad (I := I) g₀ 1 2 n (raisedKoszul (I := I) g₀ g₁)‖ ^ 2 ≤
        ∑ n ∈ Finset.range (i + 1),
          10 * ‖iteratedCovGrad (I := I) g₀ 0 2 (n + 1) P‖ ^ 2 :=
      Finset.sum_le_sum (fun n _ =>
        raisedKoszul_perOrder_l2_le_iteratedCovGrad_succ (I := I) (M := M) g₀ g₁ P htie n)
    have h2 : ∑ n ∈ Finset.range (i + 1),
          10 * ‖iteratedCovGrad (I := I) g₀ 0 2 (n + 1) P‖ ^ 2 =
        10 * ∑ n ∈ Finset.range (i + 1),
          ‖iteratedCovGrad (I := I) g₀ 0 2 (n + 1) P‖ ^ 2 := by
      rw [Finset.mul_sum]
    have h3 := Finset.sum_range_succ'
      (fun j => ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) (i + 1)
    have h4 : ∑ n ∈ Finset.range (i + 1),
          ‖iteratedCovGrad (I := I) g₀ 0 2 (n + 1) P‖ ^ 2 ≤
        ∑ j ∈ Finset.range (i + 2),
          ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 := by
      rw [h3]
      have := sq_nonneg ‖iteratedCovGrad (I := I) g₀ 0 2 0 P‖
      linarith
    calc ∑ n ∈ Finset.range (i + 1),
          ‖iteratedCovGrad (I := I) g₀ 1 2 n (raisedKoszul (I := I) g₀ g₁)‖ ^ 2
        ≤ 10 * ∑ n ∈ Finset.range (i + 1),
            ‖iteratedCovGrad (I := I) g₀ 0 2 (n + 1) P‖ ^ 2 := by rw [← h2]; exact h1
      _ ≤ 10 * ∑ j ∈ Finset.range (i + 2),
            ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 := by linarith
      _ ≤ 10 * (1 + ∑ j ∈ Finset.range (i + 2),
            ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by linarith
  have hSc : ∑ l ∈ Finset.range (i + 1),
        ‖iteratedCovGrad (I := I) g₀ 3 1 l (cometricDoubleTraceCastG0 (I := I) g₀ g₁)‖ ^ 2 ≤
      (∑ l ∈ Finset.range (i + 1), KC l) *
        (1 + ∑ j ∈ Finset.range (i + 2),
          ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum (fun l hl => ?_)
    refine le_trans (hKC g₁ P hδ_le hδ htie hPball l) ?_
    refine mul_le_mul_of_nonneg_left ?_ (hKC_nn l)
    have hsub : ∑ j ∈ Finset.range (l + 1),
          ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 ≤
        ∑ j ∈ Finset.range (i + 2),
          ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 := by
      refine Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono ?_) (fun j _ _ => sq_nonneg _)
      rw [Finset.mem_range] at hl
      omega
    linarith
  calc diagonalGridGrowthFactor (E := E) i * ∫ x,
          (∑ n ∈ Finset.range (i + 1),
            riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + n) x
                ((iteratedCovGrad (I := I) g₀ 1 2 n (raisedKoszul (I := I) g₀ g₁)).toSection x)
              * ∑ l ∈ Finset.range (i + 1 - n),
                  riemannianFiberNormSq (I := I) (M := M) g₀ 3 (1 + l) x
                    ((iteratedCovGrad (I := I) g₀ 3 1 l
                      (cometricDoubleTraceCastG0 (I := I) g₀ g₁)).toSection x))
          ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)
      ≤ diagonalGridGrowthFactor (E := E) i *
          ((exists_integrated_iteratedCovGrad_diagonalProductGrid_twoTerm_rs_le
            (I := I) (M := M) g₀ 1 3 2 1 i).choose *
            (ΛB ^ 2 * ∑ n ∈ Finset.range (i + 1),
                ‖iteratedCovGrad (I := I) g₀ 1 2 n (raisedKoszul (I := I) g₀ g₁)‖ ^ 2
              + ΛA ^ 2 * ∑ l ∈ Finset.range (i + 1),
                ‖iteratedCovGrad (I := I) g₀ 3 1 l (cometricDoubleTraceCastG0 (I := I) g₀ g₁)‖ ^
                  2)) :=
        mul_le_mul_of_nonneg_left hgrid_bound hAnn
    _ ≤ diagonalGridGrowthFactor (E := E) i *
          ((exists_integrated_iteratedCovGrad_diagonalProductGrid_twoTerm_rs_le
            (I := I) (M := M) g₀ 1 3 2 1 i).choose *
            ((ΛB ^ 2 * 10 + ΛA ^ 2 * ∑ l ∈ Finset.range (i + 1), KC l) *
              (1 + ∑ j ∈ Finset.range (i + 2),
                ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hCnn) hAnn
        have h1 := mul_le_mul_of_nonneg_left hSa (sq_nonneg ΛB)
        have h2 := mul_le_mul_of_nonneg_left hSc (sq_nonneg ΛA)
        nlinarith only [h1, h2]
    _ = diagonalGridGrowthFactor (E := E) i *
          (exists_integrated_iteratedCovGrad_diagonalProductGrid_twoTerm_rs_le
            (I := I) (M := M) g₀ 1 3 2 1 i).choose *
          (ΛB ^ 2 * 10 + ΛA ^ 2 * ∑ l ∈ Finset.range (i + 1), KC l) *
          (1 + ∑ j ∈ Finset.range (i + 2),
            ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
        ring

end DifferentialGeometry.Analysis.Sobolev

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/TensorHilbert/RicciDeTurck/Remainder/CovariantOrderTerms/OrderOneKoszulTameEnvelope.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/TensorHilbert/RicciDeTurck/ConnectionDifference/OrderOne/TameEnvelope.lean ======
section


open DifferentialGeometry.TensorMetric
  (riemannianFiberNormSq riemannianFiberNormSq_add_le riemannianFiberNormSq_eq_tensorInnerPointwise
    riemannianFiberNormSq_nonneg riemannianFiberNormSq_sub_le tensorInnerPointwise_smul_left
    tensorInnerPointwise_smul_right)
open DifferentialGeometry.Geometry.Connection.Realization
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle MeasureTheory
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Sobolev
    DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.PDE.DeTurck.RicciLinearization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem ricciCometricFourTraceCastG0Fib_contMDiff (g₁ : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SBundle.TensorRSModel 4 2 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SBundle.TensorRSModel 4 2 ℝ E)
        (E := fun z : M => Tensor0SBundle.TensorRSSpace 4 2 I z) x
        (show Tensor0SBundle.TensorRSSpace 4 2 I x from
          ricciCometricFourTraceCLM (I := I) g₁ x)) := by
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := Tensor0SBundle.Tensor0SModel 4 ℝ E)
    (V₁ := fun z : M => Tensor0SBundle.Tensor0SSpace 4 I z)
    (F₂ := Tensor0SBundle.Tensor0SModel 2 ℝ E)
    (V₂ := fun z : M => Tensor0SBundle.Tensor0SSpace 2 I z)
    (φ := fun x : M => ricciCometricFourTraceCLM (I := I) g₁ x)
  intro Y
  have hCK := ricciCometricFourTraceCLM_field_contMDiff (I := I) g₁ (fun x => Y x) Y.contMDiff
  refine hCK.congr (fun x => ?_)
  exact congrArg (fun t => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel 2 ℝ E)
    (E := fun z : M => Tensor0SBundle.Tensor0SSpace 2 I z) x t) rfl

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem linearizedRicciConnectionDifferenceOrder1KernelFib_contMDiff
    (g₀ g₁ : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SBundle.TensorRSModel 3 4 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SBundle.TensorRSModel 3 4 ℝ E)
        (E := fun z : M => Tensor0SBundle.TensorRSSpace 3 4 I z) x
        (show Tensor0SBundle.TensorRSSpace 3 4 I x from
          linearizedRicciConnectionDifferenceOrder1CLM (I := I) x
            ((connectionDifferenceSection (I := I) g₁ g₀).toSection x))) := by
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := Tensor0SBundle.Tensor0SModel 3 ℝ E)
    (V₁ := fun z : M => Tensor0SBundle.Tensor0SSpace 3 I z)
    (F₂ := Tensor0SBundle.Tensor0SModel 4 ℝ E)
    (V₂ := fun z : M => Tensor0SBundle.Tensor0SSpace 4 I z)
    (φ := fun x : M => linearizedRicciConnectionDifferenceOrder1CLM (I := I) x
      ((connectionDifferenceSection (I := I) g₁ g₀).toSection x))
  intro Y
  have hE1 := linearizedRicciConnectionDifferenceOrder1CLM_field_contMDiff (I := I) g₀ g₁
    (fun x => Y x) Y.contMDiff
  refine hE1.congr (fun x => ?_)
  exact congrArg (fun t => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel 4 ℝ E)
    (E := fun z : M => Tensor0SBundle.Tensor0SSpace 4 I z) x t) rfl

def ricciCometricFourTraceCastG0 (g₀ g₁ : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 4 2 where
  toSection :=
    { toFun := fun x : M =>
        (show Tensor0SBundle.TensorRSSpace 4 2 I x from
          ricciCometricFourTraceCLM (I := I) g₁ x)
      contMDiff_toFun := ricciCometricFourTraceCastG0Fib_contMDiff (I := I) g₁ }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

def linearizedRicciConnectionDifferenceOrder1KernelField (g₀ g₁ : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 3 4 where
  toSection :=
    { toFun := fun x : M =>
        (show Tensor0SBundle.TensorRSSpace 3 4 I x from
          linearizedRicciConnectionDifferenceOrder1CLM (I := I) x
            ((connectionDifferenceSection (I := I) g₁ g₀).toSection x))
      contMDiff_toFun := linearizedRicciConnectionDifferenceOrder1KernelFib_contMDiff (I := I) g₀ g₁ }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
@[simp] theorem ricciCometricFourTraceCastG0_toSection
    (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    (ricciCometricFourTraceCastG0 (I := I) g₀ g₁).toSection x =
      (show Tensor0SBundle.TensorRSSpace 4 2 I x from
        ricciCometricFourTraceCLM (I := I) g₁ x) := rfl

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
@[simp] theorem linearizedRicciConnectionDifferenceOrder1KernelField_toSection
    (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    (linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g₀ g₁).toSection x =
      (show Tensor0SBundle.TensorRSSpace 3 4 I x from
        linearizedRicciConnectionDifferenceOrder1CLM (I := I) x
          ((connectionDifferenceSection (I := I) g₁ g₀).toSection x)) := rfl

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem linearizedRicciConnectionDifferenceOrder1CoeffField_eq_ccOperatorFieldComp
    (g₀ g₁ : SmoothRiemannianMetric I M) :
    linearizedRicciConnectionDifferenceOrder1CoeffField (I := I) (M := M) g₀ g₁ =
      ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 2
        (ricciCometricFourTraceCastG0 (I := I) g₀ g₁)
        (linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g₀ g₁) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rfl

def fourTraceCyclePerm123 : Equiv.Perm (Fin 4) :=
  ⟨![0, 2, 3, 1], ![0, 3, 1, 2], by decide, by decide⟩

def fourTraceSwap13Perm : Equiv.Perm (Fin 4) :=
  ⟨![0, 3, 2, 1], ![0, 3, 2, 1], by decide, by decide⟩

def fourTraceDoubleTranspositionPerm : Equiv.Perm (Fin 4) :=
  ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩

abbrev fourTraceArgPerm0231 : Equiv.Perm (Fin 4) :=
  fourTraceCyclePerm123

abbrev fourTraceArgPerm0321 : Equiv.Perm (Fin 4) :=
  fourTraceSwap13Perm

abbrev fourTraceArgPerm2301 : Equiv.Perm (Fin 4) :=
  fourTraceDoubleTranspositionPerm

omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem ricciCometricFourTraceCastG0_eq_reindex_combination
    (g₀ g₁ : SmoothRiemannianMetric I M) :
    ricciCometricFourTraceCastG0 (I := I) g₀ g₁ =
      ((1 : ℝ) / 2) •
        (reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2
            (cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁) fourTraceCyclePerm123
          + reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2
              (cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁) fourTraceSwap13Perm
          - cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁
          - reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2
              (cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁)
                fourTraceDoubleTranspositionPerm) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [SmoothCcTensor.toSection_smul, ContMDiffSection.coe_smul, Pi.smul_apply,
    SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply,
    SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply,
    SmoothCcTensor.toSection_add, ContMDiffSection.coe_add, Pi.add_apply]
  rfl

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma cometricDoubleTraceCoefficient_sub_doubleTrace_clm
    (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    (show Tensor0SSpace 4 I x →L[ℝ] Tensor0SSpace 2 I x from
        (cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁
          - cometricDoubleTraceField (I := I) g₀ 2).toSection x) =
      cometricDoubleTraceFib (I := I) g₁ 2 x - cometricDoubleTraceFib (I := I) g₀ 2 x := by
  rw [SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply]
  have hcast : (cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁).toSection x
      = (cometricDoubleTraceField (I := I) g₁ 2).toSection x := rfl
  rw [hcast, cometricDoubleTraceField_toSection, cometricDoubleTraceField_toSection]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [I.Boundaryless] in
theorem cometricDoubleTraceCoefficient_eq_doubleTrace_add_ccOperatorFieldComp
    (g₀ g₁ : SmoothRiemannianMetric I M) :
    cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁ =
      cometricDoubleTraceField (I := I) g₀ 2 +
        ccOperatorFieldComp (I := I) (M := M) g₀ 4 4 2
          (cometricDoubleTraceField (I := I) g₀ 2)
          (endoSlotZeroCcTensor (I := I) (M := M) g₀ 3
            (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)) := by
  classical
  have hsub : cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁
      - cometricDoubleTraceField (I := I) g₀ 2 =
      ccOperatorFieldComp (I := I) (M := M) g₀ 4 4 2
        (cometricDoubleTraceField (I := I) g₀ 2)
        (endoSlotZeroCcTensor (I := I) (M := M) g₀ 3
          (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)) := by
    apply SmoothCcTensor.ext
    apply ContMDiffSection.ext
    intro x
    refine tensorRSSpace_ext 4 2 x (fun w => ?_)
    apply Tensor0SSpace.toModel_injective
    refine ContinuousMultilinearMap.ext (fun m => ?_)
    beta_reduce
    rw [cometricDoubleTraceCoefficient_sub_doubleTrace_clm (I := I) g₀ g₁ x,
      cometricDoubleTraceFib_sub_toModel_eq (I := I) g₀ g₁ 2 x w m,
      operatorFieldComposition_toSection, ContinuousLinearMap.comp_apply,
      cometricDoubleTraceField_toSection, cometricDoubleTraceFib_toModel,
      modelDoubleTrace_apply]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [slotInsertEndoCc_toSection, slotInsertEndoFib_apply_eval, Fin.cons_zero,
      Fin.update_cons_zero]
    rfl
  rw [← hsub]; abel

omit [CompactSpace M] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma fourTrace_iteratedCovGrad_smul (g : SmoothRiemannianMetric I M) (r s j : ℕ)
    (c : ℝ) (w : SmoothCcTensor g r s) :
    iteratedCovGrad (I := I) g r s j (c • w) = c • iteratedCovGrad (I := I) g r s j w := by
  induction j with
  | zero => simp only [iteratedCovGrad_zero]
  | succ j ih => rw [iteratedCovGrad_succ, iteratedCovGrad_succ, ih,
      DifferentialGeometry.Analysis.Parabolic.TensorSpectral.covGrad_smul]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma fourTrace_riemannianFiberNormSq_smul (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (c : ℝ) (v : TensorRSSpace r s I x) :
    riemannianFiberNormSq (I := I) (M := M) g r s x (c • v) =
      c ^ 2 * riemannianFiberNormSq (I := I) (M := M) g r s x v := by
  rw [riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g r s x (c • v),
    riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g r s x v]
  rw [TensorRSSpace.toModel_smul, tensorInnerPointwise_smul_left,
    tensorInnerPointwise_smul_right]
  ring

private lemma fourTrace_le_mul_one_add {a w : ℝ} (ha : 0 ≤ a) (hw : 0 ≤ w) :
    a ≤ a * (1 + w) := by
  nlinarith [mul_nonneg ha hw]

private lemma fourTrace_sq_add_tame {u v A D T : ℝ}
    (hu2 : u ^ 2 ≤ A * T) (hv2 : v ^ 2 ≤ D * T) :
    (u + v) ^ 2 ≤ (2 * A + 2 * D) * T := by
  nlinarith [sq_nonneg (u - v)]

theorem ricciCometricFourTraceCastG0_order0sup_perOrder_l2_tameEnvelope
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ (Λ : ℝ) (K : ℕ → ℝ), 0 ≤ Λ ∧ (∀ q, 0 ≤ K q) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (_hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
            ((ricciCometricFourTraceCastG0 (I := I) g₀ g₁).toSection x) ≤ Λ ^ 2) ∧
        ∀ (q : ℕ),
          ‖iteratedCovGrad (I := I) g₀ 4 2 q
              (ricciCometricFourTraceCastG0 (I := I) g₀ g₁)‖ ^ 2 ≤
            K q * (1 + ∑ j ∈ Finset.range (q + 2),
              ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
  classical
  set Φ : SmoothCcTensor g₀ 4 2 := cometricDoubleTraceField (I := I) g₀ 2 with hΦ_def
  obtain ⟨C_base, hC_base_nn, hC_base⟩ :=
    exists_metricComparisonDifferenceEndomorphismField_covariant_jet_bound
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨K_t, hK_t_nn, hK_t⟩ :=
    antidiagonalTupleGrid_integral_ballUniform_tameWindow (I := I) (M := M) g₀ a ha_super hR
  have hSΦ_ex : ∀ i : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i) x
        ((iteratedCovGrad (I := I) g₀ 4 2 i Φ).toSection x) ≤ K :=
    fun i => exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g₀ 4 (2 + i)
      (iteratedCovGrad (I := I) g₀ 4 2 i Φ)
  choose SΦ hSΦ_nn hSΦ using hSΦ_ex
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  have hfr_nn : (0 : ℝ) ≤ fr := by rw [hfr_def]; exact Nat.cast_nonneg _
  have hfr3_nn : (0 : ℝ) ≤ fr ^ 3 := pow_nonneg hfr_nn 3
  set KW : ℕ → ℝ := fun q => fr ^ 3 * C_base q * K_t q with hKW_def
  have hKW_nn : ∀ q, 0 ≤ KW q := by
    intro q
    simp only [hKW_def]
    exact mul_nonneg (mul_nonneg hfr3_nn (hC_base_nn q)) (hK_t_nn q)
  set KD : ℕ → ℝ := fun l => diagonalGridGrowthFactor (E := E) l *
    (∑ i' ∈ Finset.range (l + 1), SΦ i') * (∑ q ∈ Finset.range (l + 1), KW q) with hKD_def
  have hKD_nn : ∀ l, 0 ≤ KD l := by
    intro l
    simp only [hKD_def]
    exact mul_nonneg (mul_nonneg (operatorFieldApplicationGdiag_nonneg _)
      (Finset.sum_nonneg (fun i' _ => hSΦ_nn i'))) (Finset.sum_nonneg (fun q _ => hKW_nn q))
  set aL : ℕ → ℝ := fun l => ‖iteratedCovGrad (I := I) g₀ 4 2 l Φ‖ ^ 2 with haL_def
  have haL_nn : ∀ l, 0 ≤ aL l := by
    intro l; simp only [haL_def]; positivity
  set ΛT2 : ℝ := fr ^ 3 * C_base 0 with hΛT2_def
  have hΛT2_nn : 0 ≤ ΛT2 := by
    simp only [hΛT2_def]; exact mul_nonneg hfr3_nn (hC_base_nn 0)
  set Spure : ℝ := 2 * SΦ 0 + 2 * (SΦ 0 * ΛT2) with hSpure_def
  have hSpure_nn : 0 ≤ Spure := by
    simp only [hSpure_def]
    have h1 := hSΦ_nn 0
    have h2 : 0 ≤ SΦ 0 * ΛT2 := mul_nonneg (hSΦ_nn 0) hΛT2_nn
    linarith
  have h22nn : (0 : ℝ) ≤ 22 * Spure := by linarith
  refine ⟨Real.sqrt (22 * Spure), fun q => 4 * (2 * aL q + 2 * KD q),
    Real.sqrt_nonneg _, fun q => by linarith [haL_nn q, hKD_nn q], ?_⟩
  intro g₁ P δ hδ_le hδ htie hPball
  have hwin1_nn : ∀ q : ℕ, 0 ≤ ∑ j ∈ Finset.range (q + 1),
      ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 :=
    fun q => Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hwin2_nn : ∀ q : ℕ, 0 ≤ ∑ j ∈ Finset.range (q + 2),
      ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 :=
    fun q => Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hwmono : ∀ q : ℕ, (∑ j ∈ Finset.range (q + 1),
        ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤
      ∑ j ∈ Finset.range (q + 2), ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 :=
    fun q => Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (by omega)) (fun j _ _ => sq_nonneg _)
  set pureF : SmoothCcTensor g₀ 4 2 :=
    cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁ with hpureF_def
  set R1 : SmoothCcTensor g₀ 4 2 :=
    reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2 pureF fourTraceCyclePerm123 with hR1_def
  set R2 : SmoothCcTensor g₀ 4 2 :=
    reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2 pureF fourTraceSwap13Perm with hR2_def
  set R3 : SmoothCcTensor g₀ 4 2 :=
    reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2 pureF fourTraceDoubleTranspositionPerm with hR3_def
  have hcomb : ricciCometricFourTraceCastG0 (I := I) g₀ g₁ =
      ((1 : ℝ) / 2) • (R1 + R2 - pureF - R3) := by
    have h := ricciCometricFourTraceCastG0_eq_reindex_combination (I := I) g₀ g₁
    rw [← hpureF_def, ← hR1_def, ← hR2_def, ← hR3_def] at h
    exact h
  have hR1n : ∀ q : ℕ, ‖iteratedCovGrad (I := I) g₀ 4 2 q R1‖ =
      ‖iteratedCovGrad (I := I) g₀ 4 2 q pureF‖ := by
    intro q
    rw [hR1_def, iteratedCovGrad_reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2 pureF
      fourTraceCyclePerm123 q]
    exact norm_reindexCoefficientInputSlots_eq (I := I) (M := M) g₀ 4 (2 + q)
      (iteratedCovGrad (I := I) g₀ 4 2 q pureF) fourTraceCyclePerm123
  have hR2n : ∀ q : ℕ, ‖iteratedCovGrad (I := I) g₀ 4 2 q R2‖ =
      ‖iteratedCovGrad (I := I) g₀ 4 2 q pureF‖ := by
    intro q
    rw [hR2_def, iteratedCovGrad_reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2 pureF
      fourTraceSwap13Perm q]
    exact norm_reindexCoefficientInputSlots_eq (I := I) (M := M) g₀ 4 (2 + q)
      (iteratedCovGrad (I := I) g₀ 4 2 q pureF) fourTraceSwap13Perm
  have hR3n : ∀ q : ℕ, ‖iteratedCovGrad (I := I) g₀ 4 2 q R3‖ =
      ‖iteratedCovGrad (I := I) g₀ 4 2 q pureF‖ := by
    intro q
    rw [hR3_def, iteratedCovGrad_reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2 pureF
      fourTraceDoubleTranspositionPerm q]
    exact norm_reindexCoefficientInputSlots_eq (I := I) (M := M) g₀ 4 (2 + q)
      (iteratedCovGrad (I := I) g₀ 4 2 q pureF) fourTraceDoubleTranspositionPerm
  have hcast_norm : ∀ q : ℕ,
      ‖iteratedCovGrad (I := I) g₀ 4 2 q (ricciCometricFourTraceCastG0 (I := I) g₀ g₁)‖ ≤
        2 * ‖iteratedCovGrad (I := I) g₀ 4 2 q pureF‖ := by
    intro q
    rw [hcomb, fourTrace_iteratedCovGrad_smul (I := I) g₀ 4 2 q,
      iteratedCovGrad_sub, iteratedCovGrad_sub, iteratedCovGrad_add,
      norm_smul, Real.norm_eq_abs, show |(1 : ℝ) / 2| = 1 / 2 from by norm_num]
    have ha := norm_add_le (iteratedCovGrad (I := I) g₀ 4 2 q R1)
      (iteratedCovGrad (I := I) g₀ 4 2 q R2)
    have hb := norm_sub_le (iteratedCovGrad (I := I) g₀ 4 2 q R1
      + iteratedCovGrad (I := I) g₀ 4 2 q R2) (iteratedCovGrad (I := I) g₀ 4 2 q pureF)
    have hc := norm_sub_le (iteratedCovGrad (I := I) g₀ 4 2 q R1
      + iteratedCovGrad (I := I) g₀ 4 2 q R2 - iteratedCovGrad (I := I) g₀ 4 2 q pureF)
      (iteratedCovGrad (I := I) g₀ 4 2 q R3)
    rw [hR1n q, hR2n q] at ha
    rw [hR3n q] at hc
    linarith [ha, hb, hc, norm_nonneg (iteratedCovGrad (I := I) g₀ 4 2 q pureF)]
  by_cases hMne : Nonempty M
  · obtain ⟨x₀⟩ := hMne
    have hδ0 : 0 ≤ δ := by
      obtain ⟨v, hv⟩ : ∃ v : TangentSpace I x₀, v ≠ 0 := by
        have : Nontrivial (TangentSpace I x₀) := by
          have hfr' : 0 < Module.finrank ℝ (TangentSpace I x₀) := by
            have heq : Module.finrank ℝ (TangentSpace I x₀) = Module.finrank ℝ E := rfl
            rw [heq]; exact Nat.pos_of_ne_zero (NeZero.ne _)
          exact Module.nontrivial_of_finrank_pos hfr'
        exact exists_ne 0
      have hpos : 0 < g₀.inner x₀ v v := g₀.pos x₀ v hv
      have hbound := hδ x₀ v v
      have hsqrt_pos : 0 < Real.sqrt (g₀.inner x₀ v v) := Real.sqrt_pos.mpr hpos
      have habs_nn : 0 ≤ |ccTensorBilinSymm (I := I) g₀ P x₀ v v| := abs_nonneg _
      by_contra hδc
      have hδc' : δ < 0 := lt_of_not_ge hδc
      have hrhs_neg : δ * Real.sqrt (g₀.inner x₀ v v) * Real.sqrt (g₀.inner x₀ v v) < 0 := by
        have h1 : δ * Real.sqrt (g₀.inner x₀ v v) < 0 := mul_neg_of_neg_of_pos hδc' hsqrt_pos
        exact mul_neg_of_neg_of_pos h1 hsqrt_pos
      linarith [le_trans habs_nn hbound]
    set W : SmoothCcTensor g₀ 4 4 :=
      endoSlotZeroCcTensor (I := I) (M := M) g₀ 3 (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)
      with hW_def
    have hid : pureF = Φ + ccOperatorFieldComp (I := I) (M := M) g₀ 4 4 2 Φ W := by
      have h := cometricDoubleTraceCoefficient_eq_doubleTrace_add_ccOperatorFieldComp (I := I) g₀ g₁
      rw [← hpureF_def, ← hΦ_def, ← hW_def] at h
      exact h
    have hΛT : ∀ x : M,
        riemannianFiberNormSq (I := I) (M := M) g₀ 4 4 x (W.toSection x) ≤ ΛT2 := by
      intro x
      have h1 := riemannianFiberNormSq_iteratedCovGrad_slotInsertEndoCc_le_endo (I := I) g₀ 3
        (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁) 0 x
      simp only [iteratedCovGrad_zero] at h1
      rw [← hW_def, ← hfr_def] at h1
      have h2 := hC_base g₁ P htie hδ_le hδ0 hδ 0 x
      simp only [iteratedCovGrad_zero] at h2
      have hgrid0 : (∑ n ∈ Finset.range (0 + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n 0,
          ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
            ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)) = 1 := by
        simp
      rw [hgrid0, mul_one] at h2
      calc riemannianFiberNormSq (I := I) (M := M) g₀ 4 4 x (W.toSection x)
          ≤ fr ^ 3 * riemannianFiberNormSq (I := I) (M := M) g₀ 1 1 x
              ((endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
                (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)).toSection x) := h1
        _ ≤ fr ^ 3 * C_base 0 := mul_le_mul_of_nonneg_left h2 hfr3_nn
        _ = ΛT2 := hΛT2_def.symm
    have hstep2 : ∀ q : ℕ,
        ‖iteratedCovGrad (I := I) g₀ 4 4 q W‖ ^ 2 ≤
          KW q * (1 + ∑ j ∈ Finset.range (q + 1),
            ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
      intro q
      obtain ⟨hgi, hgb⟩ := hK_t P hPball q
      have hpt : ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ 4 (4 + q) x
              ((iteratedCovGrad (I := I) g₀ 4 4 q W).toSection x) ≤
            fr ^ 3 * C_base q *
              (∑ n ∈ Finset.range (q + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n q,
                ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                  ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)) := by
        intro x
        have h1 := riemannianFiberNormSq_iteratedCovGrad_slotInsertEndoCc_le_endo (I := I) g₀ 3
          (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁) q x
        rw [← hW_def, ← hfr_def] at h1
        have h2 := hC_base g₁ P htie hδ_le hδ0 hδ q x
        calc riemannianFiberNormSq (I := I) (M := M) g₀ 4 (4 + q) x
              ((iteratedCovGrad (I := I) g₀ 4 4 q W).toSection x)
            ≤ fr ^ 3 * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + q) x
                ((iteratedCovGrad (I := I) g₀ 1 1 q
                  (endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
                    (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))).toSection x) := h1
          _ ≤ fr ^ 3 * (C_base q *
                (∑ n ∈ Finset.range (q + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n q,
                  ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                    ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x))) :=
              mul_le_mul_of_nonneg_left h2 hfr3_nn
          _ = fr ^ 3 * C_base q *
                (∑ n ∈ Finset.range (q + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n q,
                  ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                    ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)) := by ring
      have hint : MeasureTheory.Integrable
          (fun x => fr ^ 3 * C_base q *
            (∑ n ∈ Finset.range (q + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n q,
              ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)))
          (riemannianVolumeMeasure (I := I) (M := M) g₀) := hgi.const_mul _
      have hkey := normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g₀ 4 (4 + q)
        (iteratedCovGrad (I := I) g₀ 4 4 q W) _ hint hpt
      refine le_trans hkey ?_
      rw [MeasureTheory.integral_const_mul]
      calc fr ^ 3 * C_base q *
              (∫ x, ∑ n ∈ Finset.range (q + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n q,
                ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                  ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)
                ∂(riemannianVolumeMeasure (I := I) (M := M) g₀))
          ≤ fr ^ 3 * C_base q * (K_t q * (1 + ∑ j ∈ Finset.range (q + 1),
              ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hgb (mul_nonneg hfr3_nn (hC_base_nn q))
        _ = KW q * (1 + ∑ j ∈ Finset.range (q + 1),
              ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
            simp only [hKW_def]; ring
    have hstep3 : ∀ l : ℕ,
        ‖iteratedCovGrad (I := I) g₀ 4 2 l (ccOperatorFieldComp (I := I) (M := M) g₀ 4 4 2 Φ W)‖ ^ 2
          ≤
          KD l * (1 + ∑ j ∈ Finset.range (l + 1),
            ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
      intro l
      have hpt : ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + l) x
              ((iteratedCovGrad (I := I) g₀ 4 2 l
                (ccOperatorFieldComp (I := I) (M := M) g₀ 4 4 2 Φ W)).toSection x) ≤
            (diagonalGridGrowthFactor (E := E) l * (∑ i' ∈ Finset.range (l + 1), SΦ i')) *
              (∑ q ∈ Finset.range (l + 1),
                riemannianFiberNormSq (I := I) (M := M) g₀ 4 (4 + q) x
                  ((iteratedCovGrad (I := I) g₀ 4 4 q W).toSection x)) := by
        intro x
        refine le_trans
          (riemannianFiberNormSq_iteratedCovGrad_ccTensorCompose_diagonalProductGrid_leftFactor_le
          (I := I) (M := M) g₀ l 4 4 2 Φ W x) ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (operatorFieldApplicationGdiag_nonneg _)
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum (fun i' _ => ?_)
        refine mul_le_mul (hSΦ i' x) ?_
          (Finset.sum_nonneg (fun q _ => riemannianFiberNormSq_nonneg _ _ _ _ _)) (hSΦ_nn i')
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_
          (fun q _ _ => riemannianFiberNormSq_nonneg _ _ _ _ _)
        intro q hq
        rw [Finset.mem_range] at hq ⊢
        omega
      have hint : MeasureTheory.Integrable
          (fun x => (diagonalGridGrowthFactor (E := E) l * (∑ i' ∈ Finset.range (l + 1), SΦ i')) *
            (∑ q ∈ Finset.range (l + 1),
              riemannianFiberNormSq (I := I) (M := M) g₀ 4 (4 + q) x
                ((iteratedCovGrad (I := I) g₀ 4 4 q W).toSection x)))
          (riemannianVolumeMeasure (I := I) (M := M) g₀) := by
        apply MeasureTheory.Integrable.const_mul
        apply MeasureTheory.integrable_finsetSum
        intro q _
        exact integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g₀ 4 (4 + q)
          (iteratedCovGrad (I := I) g₀ 4 4 q W)
      have hkey := normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g₀ 4 (2 + l)
        (iteratedCovGrad (I := I) g₀ 4 2 l (ccOperatorFieldComp (I := I) (M := M) g₀ 4 4 2 Φ W)) _
          hint hpt
      refine le_trans hkey ?_
      rw [MeasureTheory.integral_const_mul,
        MeasureTheory.integral_finsetSum _ (fun q _ =>
          integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g₀ 4 (4 + q)
            (iteratedCovGrad (I := I) g₀ 4 4 q W))]
      have hconv : ∀ q ∈ Finset.range (l + 1),
          (∫ x, riemannianFiberNormSq (I := I) (M := M) g₀ 4 (4 + q) x
              ((iteratedCovGrad (I := I) g₀ 4 4 q W).toSection x)
            ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) =
          ‖iteratedCovGrad (I := I) g₀ 4 4 q W‖ ^ 2 := by
        intro q _
        rw [SmoothCcTensor.norm_def,
          tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs (I := I) (M := M) g₀ 4 (4 + q)
            (iteratedCovGrad (I := I) g₀ 4 4 q W)]
      rw [Finset.sum_congr rfl hconv]
      have hWsum : ∑ q ∈ Finset.range (l + 1), ‖iteratedCovGrad (I := I) g₀ 4 4 q W‖ ^ 2 ≤
          (∑ q ∈ Finset.range (l + 1), KW q) *
            (1 + ∑ j ∈ Finset.range (l + 1),
              ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum (fun q hq => ?_)
        refine le_trans (hstep2 q) ?_
        refine mul_le_mul_of_nonneg_left ?_ (hKW_nn q)
        have hsub : ∑ j ∈ Finset.range (q + 1),
              ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 ≤
            ∑ j ∈ Finset.range (l + 1),
              ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono ?_) (fun j _ _ => sq_nonneg _)
          rw [Finset.mem_range] at hq
          omega
        linarith
      calc (diagonalGridGrowthFactor (E := E) l * (∑ i' ∈ Finset.range (l + 1), SΦ i')) *
              (∑ q ∈ Finset.range (l + 1), ‖iteratedCovGrad (I := I) g₀ 4 4 q W‖ ^ 2)
          ≤ (diagonalGridGrowthFactor (E := E) l * (∑ i' ∈ Finset.range (l + 1), SΦ i')) *
              ((∑ q ∈ Finset.range (l + 1), KW q) *
                (1 + ∑ j ∈ Finset.range (l + 1),
                  ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hWsum
              (mul_nonneg (operatorFieldApplicationGdiag_nonneg _) (Finset.sum_nonneg (fun i' _ => hSΦ_nn i')))
        _ = KD l * (1 + ∑ j ∈ Finset.range (l + 1),
              ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
            simp only [hKD_def]; ring
    have hpure_tame : ∀ l : ℕ,
        ‖iteratedCovGrad (I := I) g₀ 4 2 l pureF‖ ^ 2 ≤
          (2 * aL l + 2 * KD l) * (1 + ∑ j ∈ Finset.range (l + 1),
            ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
      intro l
      rw [hid, iteratedCovGrad_add (I := I) g₀ 4 2 l Φ
        (ccOperatorFieldComp (I := I) (M := M) g₀ 4 4 2 Φ W)]
      have haLl : ‖iteratedCovGrad (I := I) g₀ 4 2 l Φ‖ ^ 2 ≤
          aL l * (1 + ∑ j ∈ Finset.range (l + 1),
            ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
        have h1 : aL l = ‖iteratedCovGrad (I := I) g₀ 4 2 l Φ‖ ^ 2 := by simp only [haL_def]
        rw [← h1]
        exact fourTrace_le_mul_one_add (haL_nn l) (hwin1_nn l)
      have hsq := pow_le_pow_left₀ (norm_nonneg (iteratedCovGrad (I := I) g₀ 4 2 l Φ +
          iteratedCovGrad (I := I) g₀ 4 2 l (ccOperatorFieldComp (I := I) (M := M) g₀ 4 4 2 Φ W)))
        (norm_add_le (iteratedCovGrad (I := I) g₀ 4 2 l Φ)
          (iteratedCovGrad (I := I) g₀ 4 2 l (ccOperatorFieldComp (I := I) (M := M) g₀ 4 4 2 Φ W)))
            2
      exact hsq.trans (fourTrace_sq_add_tame haLl (hstep3 l))
    refine ⟨?_, ?_⟩
    · intro x
      rw [Real.sq_sqrt h22nn]
      have hpure0 : riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
          (pureF.toSection x) ≤ Spure := by
        have hxid : pureF.toSection x = Φ.toSection x
            + (ccOperatorFieldComp (I := I) (M := M) g₀ 4 4 2 Φ W).toSection x := by
          rw [hid, SmoothCcTensor.toSection_add, ContMDiffSection.coe_add, Pi.add_apply]
        rw [hxid]
        refine le_trans (riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 4 2 x
          (Φ.toSection x) ((ccOperatorFieldComp (I := I) (M := M) g₀ 4 4 2 Φ W).toSection x)) ?_
        have hΦ0 : riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x (Φ.toSection x) ≤ SΦ 0 := by
          have h := hSΦ 0 x
          simp only [iteratedCovGrad_zero] at h
          exact h
        have hD0 : riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
            ((ccOperatorFieldComp (I := I) (M := M) g₀ 4 4 2 Φ W).toSection x) ≤ SΦ 0 * ΛT2 := by
          refine le_trans (riemannianFiberNormSq_compRS_le_mul (I := I) (M := M) g₀ 4 4 2 x
            (Φ.toSection x) (W.toSection x)) ?_
          exact mul_le_mul hΦ0 (hΛT x) (riemannianFiberNormSq_nonneg _ _ _ _ _) (hSΦ_nn 0)
        simp only [hSpure_def]
        linarith
      have hxcomb : (ricciCometricFourTraceCastG0 (I := I) g₀ g₁).toSection x =
          ((1 : ℝ) / 2) • (R1.toSection x + R2.toSection x
            - pureF.toSection x - R3.toSection x) := by
        rw [hcomb, SmoothCcTensor.toSection_smul, ContMDiffSection.coe_smul, Pi.smul_apply,
          SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply,
          SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply,
          SmoothCcTensor.toSection_add, ContMDiffSection.coe_add, Pi.add_apply]
      rw [hxcomb, fourTrace_riemannianFiberNormSq_smul (I := I) (M := M) g₀ 4 2 x,
        show ((1 : ℝ) / 2) ^ 2 = 1 / 4 from by norm_num]
      have hR1x : riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x (R1.toSection x) =
          riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x (pureF.toSection x) := by
        rw [hR1_def, reindexCoefficientInputSlots_toSection]
        exact riemannianFiberNormSq_reindexCoefficientInputSlotsFiber (I := I) (M := M) g₀ 4 2 x
          fourTraceCyclePerm123 (pureF.toSection x)
      have hR2x : riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x (R2.toSection x) =
          riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x (pureF.toSection x) := by
        rw [hR2_def, reindexCoefficientInputSlots_toSection]
        exact riemannianFiberNormSq_reindexCoefficientInputSlotsFiber (I := I) (M := M) g₀ 4 2 x
          fourTraceSwap13Perm (pureF.toSection x)
      have hR3x : riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x (R3.toSection x) =
          riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x (pureF.toSection x) := by
        rw [hR3_def, reindexCoefficientInputSlots_toSection]
        exact riemannianFiberNormSq_reindexCoefficientInputSlotsFiber (I := I) (M := M) g₀ 4 2 x
          fourTraceDoubleTranspositionPerm (pureF.toSection x)
      have hA := riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 4 2 x
        (R1.toSection x) (R2.toSection x)
      have hB := riemannianFiberNormSq_sub_le (I := I) (M := M) g₀ 4 2 x
        (R1.toSection x + R2.toSection x) (pureF.toSection x)
      have hC := riemannianFiberNormSq_sub_le (I := I) (M := M) g₀ 4 2 x
        (R1.toSection x + R2.toSection x - pureF.toSection x) (R3.toSection x)
      have hp_nn := riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 4 2 x (pureF.toSection x)
      rw [hR1x, hR2x] at hA
      rw [hR3x] at hC
      linarith [hA, hB, hC, hpure0, hSpure_nn, hp_nn]
    · intro q
      have hc := hcast_norm q
      have hp := hpure_tame q
      have hsq := pow_le_pow_left₀ (norm_nonneg (iteratedCovGrad (I := I) g₀ 4 2 q
        (ricciCometricFourTraceCastG0 (I := I) g₀ g₁))) hc 2
      have h4 : (2 * ‖iteratedCovGrad (I := I) g₀ 4 2 q pureF‖) ^ 2 =
          4 * ‖iteratedCovGrad (I := I) g₀ 4 2 q pureF‖ ^ 2 := by ring
      have hKq_nn : 0 ≤ 2 * aL q + 2 * KD q := by linarith [haL_nn q, hKD_nn q]
      have hmono : (1 + ∑ j ∈ Finset.range (q + 1),
            ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤
          1 + ∑ j ∈ Finset.range (q + 2),
            ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 := by
        linarith [hwmono q]
      calc ‖iteratedCovGrad (I := I) g₀ 4 2 q
              (ricciCometricFourTraceCastG0 (I := I) g₀ g₁)‖ ^ 2
          ≤ 4 * ‖iteratedCovGrad (I := I) g₀ 4 2 q pureF‖ ^ 2 := by rw [← h4]; exact hsq
        _ ≤ 4 * ((2 * aL q + 2 * KD q) * (1 + ∑ j ∈ Finset.range (q + 1),
              ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2)) := by linarith [hp]
        _ ≤ 4 * ((2 * aL q + 2 * KD q) * (1 + ∑ j ∈ Finset.range (q + 2),
              ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2)) := by
            have := mul_le_mul_of_nonneg_left hmono hKq_nn
            linarith
        _ = 4 * (2 * aL q + 2 * KD q) * (1 + ∑ j ∈ Finset.range (q + 2),
              ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by ring
  · have hem : IsEmpty M := not_nonempty_iff.mp hMne
    refine ⟨fun x => (hem.false x).elim, ?_⟩
    intro q
    have hz : ‖iteratedCovGrad (I := I) g₀ 4 2 q
        (ricciCometricFourTraceCastG0 (I := I) g₀ g₁)‖ = 0 := by
      rw [SmoothCcTensor.norm_def, tensorL2Norm_def, tensorL2Inner,
        MeasureTheory.integral_of_isEmpty, Real.sqrt_zero]
    have hKq_nn : 0 ≤ 4 * (2 * aL q + 2 * KD q) := by linarith [haL_nn q, hKD_nn q]
    have hprod : 0 ≤ 4 * (2 * aL q + 2 * KD q) * (1 + ∑ j ∈ Finset.range (q + 2),
        ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) :=
      mul_nonneg hKq_nn (by linarith [hwin2_nn q])
    calc ‖iteratedCovGrad (I := I) g₀ 4 2 q
            (ricciCometricFourTraceCastG0 (I := I) g₀ g₁)‖ ^ 2
        = 0 := by rw [hz]; norm_num
      _ ≤ 4 * (2 * aL q + 2 * KD q) * (1 + ∑ j ∈ Finset.range (q + 2),
            ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := hprod

def kOutPerm0312 : Equiv.Perm (Fin 4) :=
  ⟨![0, 3, 1, 2], ![0, 2, 3, 1], by decide, by decide⟩

def kOutPerm0213 : Equiv.Perm (Fin 4) :=
  ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩

def kOutPerm2301 : Equiv.Perm (Fin 4) :=
  ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩

def kOutPerm1302 : Equiv.Perm (Fin 4) :=
  ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩

def kOutPerm1203 : Equiv.Perm (Fin 4) :=
  ⟨![1, 2, 0, 3], ![2, 0, 1, 3], by decide, by decide⟩

private def kernelInnerSlotSwap01Perm : Equiv.Perm (Fin 3) :=
  ⟨![1, 0, 2], ![1, 0, 2], by decide, by decide⟩

private def kernelInnerSlotCyclePerm : Equiv.Perm (Fin 3) :=
  ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩

def kInPerm102 : Equiv.Perm (Fin 3) := kernelInnerSlotSwap01Perm

def kInPerm120 : Equiv.Perm (Fin 3) := kernelInnerSlotCyclePerm

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
private theorem slotPermCcFib_contMDiff (_g₀ : SmoothRiemannianMetric I M) {d : ℕ}
    (ρ : Equiv.Perm (Fin d)) :
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SBundle.TensorRSModel d d ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SBundle.TensorRSModel d d ℝ E)
        (E := fun z : M => Tensor0SBundle.TensorRSSpace d d I z) x
        (show Tensor0SBundle.TensorRSSpace d d I x from slotPermCLM (I := I) ρ x)) := by
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := Tensor0SBundle.Tensor0SModel d ℝ E)
    (V₁ := fun z : M => Tensor0SBundle.Tensor0SSpace d I z)
    (F₂ := Tensor0SBundle.Tensor0SModel d ℝ E)
    (V₂ := fun z : M => Tensor0SBundle.Tensor0SSpace d I z)
    (φ := fun x : M => slotPermCLM (I := I) ρ x)
  intro Y
  have h := slotPermCLM_field_contMDiff (I := I) ρ (fun x => Y x) Y.contMDiff
  refine h.congr (fun x => ?_)
  exact congrArg (fun t => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel d ℝ E)
    (E := fun z : M => Tensor0SBundle.Tensor0SSpace d I z) x t) rfl

def slotPermCc (g₀ : SmoothRiemannianMetric I M) {d : ℕ} (ρ : Equiv.Perm (Fin d)) :
    SmoothCcTensor g₀ d d where
  toSection :=
    { toFun := fun x : M =>
        (show Tensor0SBundle.TensorRSSpace d d I x from slotPermCLM (I := I) ρ x)
      contMDiff_toFun := slotPermCcFib_contMDiff (I := I) (M := M) g₀ ρ }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private theorem connectionDifferenceContrInsertionFib_contMDiff (g₀ g₁ : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SBundle.TensorRSModel 3 4 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SBundle.TensorRSModel 3 4 ℝ E)
        (E := fun z : M => Tensor0SBundle.TensorRSSpace 3 4 I z) x
        (show Tensor0SBundle.TensorRSSpace 3 4 I x from
          connContrCLM (I := I) 2 1 x ((connectionDifferenceSection (I := I) g₁ g₀).toSection x))) := by
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := Tensor0SBundle.Tensor0SModel 3 ℝ E)
    (V₁ := fun z : M => Tensor0SBundle.Tensor0SSpace 3 I z)
    (F₂ := Tensor0SBundle.Tensor0SModel 4 ℝ E)
    (V₂ := fun z : M => Tensor0SBundle.Tensor0SSpace 4 I z)
    (φ := fun x : M => connContrCLM (I := I) 2 1 x
      ((connectionDifferenceSection (I := I) g₁ g₀).toSection x))
  intro Y
  have h := connContrCLM_field_contMDiff (I := I) 2 1
    (fun x => (connectionDifferenceSection (I := I) g₁ g₀).toSection x)
    (connectionDifferenceSection (I := I) g₁ g₀).toSection.contMDiff
    (fun x => Y x) Y.contMDiff
  refine h.congr (fun x => ?_)
  exact congrArg (fun t => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel 4 ℝ E)
    (E := fun z : M => Tensor0SBundle.Tensor0SSpace 4 I z) x t) rfl

def connectionDifferenceContravariantInsertionField (g₀ g₁ : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 3 4 where
  toSection :=
    { toFun := fun x : M =>
        (show Tensor0SBundle.TensorRSSpace 3 4 I x from
          connContrCLM (I := I) 2 1 x ((connectionDifferenceSection (I := I) g₁ g₀).toSection x))
      contMDiff_toFun := connectionDifferenceContrInsertionFib_contMDiff (I := I) g₀ g₁ }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
@[simp] theorem connectionDifferenceContravariantInsertionField_toSection
    (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁).toSection x =
      (show Tensor0SBundle.TensorRSSpace 3 4 I x from
        connContrCLM (I := I) 2 1 x ((connectionDifferenceSection (I := I) g₁ g₀).toSection x)) := rfl

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem kernelField_eq_neg_term_combination (g₀ g₁ : SmoothRiemannianMetric I M) :
    linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g₀ g₁ =
      -(reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
          (ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4
            (slotPermCc (I := I) (M := M) g₀ kOutPerm0312)
            (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)) kernelInnerSlotSwap01Perm
        + reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
            (ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4
              (slotPermCc (I := I) (M := M) g₀ kOutPerm0213)
              (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)) kernelInnerSlotCyclePerm
        + ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4
          (slotPermCc (I := I) (M := M) g₀ kOutPerm2301)
            (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)
        + reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
            (ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4
              (slotPermCc (I := I) (M := M) g₀ kOutPerm1302)
              (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)) kernelInnerSlotSwap01Perm
        + reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
            (ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4
              (slotPermCc (I := I) (M := M) g₀ kOutPerm1203)
              (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)) kernelInnerSlotCyclePerm) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rfl

omit [SigmaCompactSpace M] in
private theorem termOuter_riemannianFiberNormSq_eq (g₀ g₁ : SmoothRiemannianMetric I M)
    (σ : Equiv.Perm (Fin 4)) (q : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + q) x
        ((iteratedCovGrad (I := I) g₀ 3 4 q
          (ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4 (slotPermCc (I := I) (M := M) g₀ σ)
            (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁))).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + q) x
        ((iteratedCovGrad (I := I) g₀ 3 4 q
          (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)).toSection x) := by
  refine riemannianFiberNormSq_iteratedCovGrad_rs_eq_of_section_domDomCongr (I := I) (M := M) g₀ 3 4
    σ
    (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)
    (ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4 (slotPermCc (I := I) (M := M) g₀ σ)
      (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁))
    (fun y d => ?_) q x
  have hy : (show Tensor0SBundle.Tensor0SSpace 3 I y →L[ℝ] Tensor0SBundle.Tensor0SSpace 4 I y from
      (ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4 (slotPermCc (I := I) (M := M) g₀ σ)
        (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)).toSection y) d =
      slotPermCLM (I := I) σ y
        ((show Tensor0SBundle.Tensor0SSpace 3 I y →L[ℝ] Tensor0SBundle.Tensor0SSpace 4 I y from
          (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁).toSection y) d) := rfl
  rw [hy, slotPermCLM_apply, Tensor0SBundle.Tensor0SSpace.toModel_ofModel]

omit [SigmaCompactSpace M] in
private theorem term_riemannianFiberNormSq_eq (g₀ g₁ : SmoothRiemannianMetric I M)
    (σ : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3)) (q : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + q) x
        ((iteratedCovGrad (I := I) g₀ 3 4 q
          (reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
            (ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4 (slotPermCc (I := I) (M := M) g₀ σ)
              (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)) ρ)).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + q) x
        ((iteratedCovGrad (I := I) g₀ 3 4 q
          (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)).toSection x) := by
  rw [riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq (I := I) (M := M) g₀ 3 4
    (ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4 (slotPermCc (I := I) (M := M) g₀ σ)
      (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)) ρ q x]
  exact termOuter_riemannianFiberNormSq_eq (I := I) (M := M) g₀ g₁ σ q x

omit [SigmaCompactSpace M] in
private theorem termOuter_riemannianFiberNormSq0_eq (g₀ g₁ : SmoothRiemannianMetric I M)
    (σ : Equiv.Perm (Fin 4)) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 3 4 x
        ((ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4 (slotPermCc (I := I) (M := M) g₀ σ)
          (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 3 4 x
        ((connectionDifferenceContravariantInsertionField (I := I) g₀ g₁).toSection x) := by
  have h := termOuter_riemannianFiberNormSq_eq (I := I) (M := M) g₀ g₁ σ 0 x
  simpa only [iteratedCovGrad_zero] using h

omit [SigmaCompactSpace M] in
private theorem term_riemannianFiberNormSq0_eq (g₀ g₁ : SmoothRiemannianMetric I M)
    (σ : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3)) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 3 4 x
        ((reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
          (ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4 (slotPermCc (I := I) (M := M) g₀ σ)
            (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)) ρ).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 3 4 x
        ((connectionDifferenceContravariantInsertionField (I := I) g₀ g₁).toSection x) := by
  have h := term_riemannianFiberNormSq_eq (I := I) (M := M) g₀ g₁ σ ρ 0 x
  simpa only [iteratedCovGrad_zero] using h

private lemma c3_norm_eq_of_sq_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ 2 = b ^ 2) : a = b := by
  have hs := congrArg Real.sqrt h
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb] at hs

private theorem termOuter_norm_eq (g₀ g₁ : SmoothRiemannianMetric I M)
    (σ : Equiv.Perm (Fin 4)) (q : ℕ) :
    ‖iteratedCovGrad (I := I) g₀ 3 4 q
        (ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4 (slotPermCc (I := I) (M := M) g₀ σ)
          (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁))‖ =
      ‖iteratedCovGrad (I := I) g₀ 3 4 q (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)‖ := by
  refine c3_norm_eq_of_sq_eq (norm_nonneg _) (norm_nonneg _) ?_
  rw [SmoothCcTensor.norm_def, SmoothCcTensor.norm_def,
    tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs (I := I) (M := M) g₀ 3 (4 + q)
      (iteratedCovGrad (I := I) g₀ 3 4 q
        (ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4 (slotPermCc (I := I) (M := M) g₀ σ)
          (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁))),
    tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs (I := I) (M := M) g₀ 3 (4 + q)
      (iteratedCovGrad (I := I) g₀ 3 4 q (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁))]
  have hpt : (fun x => riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + q) x
        ((iteratedCovGrad (I := I) g₀ 3 4 q
          (ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4 (slotPermCc (I := I) (M := M) g₀ σ)
            (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁))).toSection x)) =
      (fun x => riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + q) x
        ((iteratedCovGrad (I := I) g₀ 3 4 q
          (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)).toSection x)) :=
    funext fun x => termOuter_riemannianFiberNormSq_eq (I := I) (M := M) g₀ g₁ σ q x
  rw [hpt]

private theorem term_norm_eq (g₀ g₁ : SmoothRiemannianMetric I M)
    (σ : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3)) (q : ℕ) :
    ‖iteratedCovGrad (I := I) g₀ 3 4 q
        (reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
          (ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4 (slotPermCc (I := I) (M := M) g₀ σ)
            (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)) ρ)‖ =
      ‖iteratedCovGrad (I := I) g₀ 3 4 q (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)‖ := by
  refine c3_norm_eq_of_sq_eq (norm_nonneg _) (norm_nonneg _) ?_
  rw [SmoothCcTensor.norm_def, SmoothCcTensor.norm_def,
    tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs (I := I) (M := M) g₀ 3 (4 + q)
      (iteratedCovGrad (I := I) g₀ 3 4 q
        (reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
          (ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4 (slotPermCc (I := I) (M := M) g₀ σ)
            (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)) ρ)),
    tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs (I := I) (M := M) g₀ 3 (4 + q)
      (iteratedCovGrad (I := I) g₀ 3 4 q (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁))]
  have hpt : (fun x => riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + q) x
        ((iteratedCovGrad (I := I) g₀ 3 4 q
          (reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
            (ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4 (slotPermCc (I := I) (M := M) g₀ σ)
              (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)) ρ)).toSection x)) =
      (fun x => riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + q) x
        ((iteratedCovGrad (I := I) g₀ 3 4 q
          (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)).toSection x)) :=
    funext fun x => term_riemannianFiberNormSq_eq (I := I) (M := M) g₀ g₁ σ ρ q x
  rw [hpt]

private lemma c3_norm_five_le {V : Type*} [SeminormedAddCommGroup V] {a b c d e : V} {n : ℝ}
    (ha : ‖a‖ = n) (hb : ‖b‖ = n) (hc : ‖c‖ = n) (hd : ‖d‖ = n) (he : ‖e‖ = n) :
    ‖a + b + c + d + e‖ ≤ 5 * n := by
  have t1 := norm_add_le (a + b + c + d) e
  have t2 := norm_add_le (a + b + c) d
  have t3 := norm_add_le (a + b) c
  have t4 := norm_add_le a b
  linarith

def connectionDifferenceContrInsertionReindexPerm : Equiv.Perm (Fin 3) :=
  ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩

def coreInPerm201 : Equiv.Perm (Fin 3) := connectionDifferenceContrInsertionReindexPerm

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem connectionDifferenceContravariantInsertionField_eq_reindex_slotExtend_two
    (g₀ g₁ : SmoothRiemannianMetric I M) :
    connectionDifferenceContravariantInsertionField (I := I) g₀ g₁ =
      reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
        (slotExtend (I := I) (M := M) g₀ 2 3
          (slotExtend (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g₁ g₀)))
        connectionDifferenceContrInsertionReindexPerm := by
  classical
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  refine tensorRSSpace_ext 3 4 x (fun D => ?_)
  apply Tensor0SSpace.toModel_injective
  refine ContinuousMultilinearMap.ext (fun u => ?_)
  have hL : Tensor0SSpace.toModel
      ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 4 I x from
        (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁).toSection x) D) u =
      Tensor0SSpace.toModel D
        ![((PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x ((u 2 : E)) ((u 3 : E)) :
            TangentSpace I x) : E), u 0, u 1] := by
    rw [show ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 4 I x from
        (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁).toSection x) D) =
        connContrCLM (I := I) 2 1 x ((connectionDifferenceSection (I := I) g₁ g₀).toSection x) D from rfl]
    exact connContr21_insert (I := I) (M := M) g₁ g₀ x D u
  have hR : Tensor0SSpace.toModel
      ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 4 I x from
        (reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
          (slotExtend (I := I) (M := M) g₀ 2 3
            (slotExtend (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g₁ g₀)))
          connectionDifferenceContrInsertionReindexPerm).toSection x) D) u =
      Tensor0SSpace.toModel D
        ![((PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x ((u 2 : E)) ((u 3 : E)) :
            TangentSpace I x) : E), u 0, u 1] := by
    set D' : Tensor0SSpace 3 I x := Tensor0SSpace.ofModel (I := I) (x := x)
      (ContinuousMultilinearMap.domDomCongr connectionDifferenceContrInsertionReindexPerm
        (Tensor0SSpace.toModel D)) with hD'_def
    let e := tangentSpaceModelContinuousLinearEquiv (I := I) x
    have h1 : ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 4 I x from
        (reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
          (slotExtend (I := I) (M := M) g₀ 2 3
            (slotExtend (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g₁ g₀)))
          connectionDifferenceContrInsertionReindexPerm).toSection x) D) =
        slotExtendPointwise (I := I) (M := M) 2 3 x
          (slotExtendPointwise (I := I) (M := M) 1 2 x
            (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
              (connectionDifferenceSection (I := I) g₁ g₀).toSection x)) D' := by
      rw [hD'_def]
      exact reindexCoefficientInputSlotsFiber_apply (I := I) 3 4 connectionDifferenceContrInsertionReindexPerm x _ D
    rw [h1]
    conv_lhs => rw [show u = Fin.cons (u 0) (Matrix.vecTail u) from (Fin.cons_self_tail u).symm]
    rw [slotExtendFib_apply_eval (I := I) (M := M) 2 3 x
      (slotExtendPointwise (I := I) (M := M) 1 2 x
        (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
          (connectionDifferenceSection (I := I) g₁ g₀).toSection x)) D' (u 0) (Matrix.vecTail u)]
    conv_lhs => rw [show Matrix.vecTail u = Fin.cons (Matrix.vecTail u 0)
      (Matrix.vecTail (Matrix.vecTail u)) from (Fin.cons_self_tail (Matrix.vecTail u)).symm]
    rw [slotExtendFib_apply_eval (I := I) (M := M) 1 2 x
      (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
        (connectionDifferenceSection (I := I) g₁ g₀).toSection x)
      ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 2 x) D' (e.symm (u 0)))
      (Matrix.vecTail u 0) (Matrix.vecTail (Matrix.vecTail u))]
    rw [show Tensor0SSpace.toModel
        ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
          (connectionDifferenceSection (I := I) g₁ g₀).toSection x)
          ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x)
            ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 2 x) D' (e.symm (u 0)))
            (e.symm (Matrix.vecTail u 0))))
        (Matrix.vecTail (Matrix.vecTail u)) =
        Tensor0SSpace.toModel
          ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x)
            ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 2 x) D' (e.symm (u 0)))
            (e.symm (Matrix.vecTail u 0)))
          (fun _ : Fin 1 => ((PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
            ((u 2 : E)) ((u 3 : E)) : TangentSpace I x) : E)) from rfl]
    rw [TensorMultilinear.tensor0S_curry_toModel_apply (I := I) (M := M) (n := 1)
      ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 2 x) D' (e.symm (u 0)))
      (Matrix.vecTail u 0)
      (fun _ : Fin 1 => ((PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
        ((u 2 : E)) ((u 3 : E)) : TangentSpace I x) : E))]
    rw [TensorMultilinear.tensor0S_curry_toModel_apply (I := I) (M := M) (n := 2) D' (u 0)
      (Fin.cons (Matrix.vecTail u 0)
        (fun _ : Fin 1 => ((PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
          ((u 2 : E)) ((u 3 : E)) : TangentSpace I x) : E)))]
    rw [hD'_def, Tensor0SSpace.toModel_ofModel, ContinuousMultilinearMap.domDomCongr_apply]
    congr 1
    funext j
    fin_cases j <;> rfl
  exact hL.trans hR.symm

theorem connectionDifferenceContravariantInsertionField_order0sup_perOrder_l2_tameEnvelope
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ (Λ : ℝ) (K : ℕ → ℝ), 0 ≤ Λ ∧ (∀ l, 0 ≤ K l) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (_hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 3 4 x
            ((connectionDifferenceContravariantInsertionField (I := I) g₀ g₁).toSection x) ≤ Λ ^ 2) ∧
        ∀ (l : ℕ),
          ‖iteratedCovGrad (I := I) g₀ 3 4 l
              (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)‖ ^ 2 ≤
            K l * (1 + ∑ j ∈ Finset.range (l + 2),
              ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
  classical
  obtain ⟨CA, hCA_nn, hCA⟩ :=
    exists_riemannianFiberNormSq_iteratedCovGrad_connectionDifferenceSection_tgrid (I := I) (M := M) g₀ hδ₀
  obtain ⟨K_t, hK_t_nn, hK_t⟩ :=
    antidiagonalTupleGrid_integral_ballUniform_tameWindow (I := I) (M := M) g₀ a ha_super hR
  obtain ⟨Cemb, hCemb_nn, hCemb⟩ :=
    DifferentialGeometry.Analysis.Spectral.deTurckSmoothRemainderDiff_supercritical_pointwise_jet_le_fixedWindow
      (I := I) (M := M) g₀ a ha_super
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  have hfr_nn : (0 : ℝ) ≤ fr := by rw [hfr_def]; exact Nat.cast_nonneg _
  have hfr2_nn : (0 : ℝ) ≤ fr ^ 2 := sq_nonneg fr
  have hemb_nn : (0 : ℝ) ≤ Cemb ^ 2 * ((a : ℝ) + 2) * R ^ 2 := by positivity
  set Λ2 : ℝ := fr ^ 2 * CA 0 * (1 + Cemb ^ 2 * ((a : ℝ) + 2) * R ^ 2) with hΛ2_def
  have hΛ2_nn : 0 ≤ Λ2 := by
    simp only [hΛ2_def]
    exact mul_nonneg (mul_nonneg hfr2_nn (hCA_nn 0)) (by linarith)
  refine ⟨Real.sqrt Λ2, fun l => fr ^ 2 * CA l * (∑ k ∈ Finset.range (l + 2), K_t k),
    Real.sqrt_nonneg _,
    fun l => mul_nonneg (mul_nonneg hfr2_nn (hCA_nn l))
      (Finset.sum_nonneg (fun k _ => hK_t_nn k)), ?_⟩
  intro g₁ P δ hδ_le hδ htie hPball
  have hwin2_nn : ∀ l : ℕ, 0 ≤ ∑ j ∈ Finset.range (l + 2),
      ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 :=
    fun l => Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  by_cases hMne : Nonempty M
  · obtain ⟨x₀⟩ := hMne
    have hδ0 : 0 ≤ δ := by
      obtain ⟨v, hv⟩ : ∃ v : TangentSpace I x₀, v ≠ 0 := by
        have : Nontrivial (TangentSpace I x₀) := by
          have hfr' : 0 < Module.finrank ℝ (TangentSpace I x₀) := by
            have heq : Module.finrank ℝ (TangentSpace I x₀) = Module.finrank ℝ E := rfl
            rw [heq]; exact Nat.pos_of_ne_zero (NeZero.ne _)
          exact Module.nontrivial_of_finrank_pos hfr'
        exact exists_ne 0
      have hpos : 0 < g₀.inner x₀ v v := g₀.pos x₀ v hv
      have hbound := hδ x₀ v v
      have hsqrt_pos : 0 < Real.sqrt (g₀.inner x₀ v v) := Real.sqrt_pos.mpr hpos
      have habs_nn : 0 ≤ |ccTensorBilinSymm (I := I) g₀ P x₀ v v| := abs_nonneg _
      by_contra hδc
      have hδc' : δ < 0 := lt_of_not_ge hδc
      have hrhs_neg : δ * Real.sqrt (g₀.inner x₀ v v) * Real.sqrt (g₀.inner x₀ v v) < 0 := by
        have h1 : δ * Real.sqrt (g₀.inner x₀ v v) < 0 := mul_neg_of_neg_of_pos hδc' hsqrt_pos
        exact mul_neg_of_neg_of_pos h1 hsqrt_pos
      linarith [le_trans habs_nn hbound]
    have hcore_pt : ∀ (l : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + l) x
            ((iteratedCovGrad (I := I) g₀ 3 4 l
              (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)).toSection x) ≤
          fr ^ 2 * CA l * ∑ k ∈ Finset.range (l + 2),
            (∑ n ∈ Finset.range (k + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
              ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)) := by
      intro l x
      have h0 : riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + l) x
          ((iteratedCovGrad (I := I) g₀ 3 4 l
            (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)).toSection x) =
          riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + l) x
            ((iteratedCovGrad (I := I) g₀ 3 4 l
              (slotExtend (I := I) (M := M) g₀ 2 3
                (slotExtend (I := I) (M := M) g₀ 1 2
                  (connectionDifferenceSection (I := I) g₁ g₀)))).toSection x) := by
        rw [connectionDifferenceContravariantInsertionField_eq_reindex_slotExtend_two (I := I) (M := M) g₀ g₁]
        exact riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq (I := I) (M := M) g₀ 3 4
          (slotExtend (I := I) (M := M) g₀ 2 3
            (slotExtend (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g₁ g₀)))
          connectionDifferenceContrInsertionReindexPerm l x
      have h1 : riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + l) x
          ((iteratedCovGrad (I := I) g₀ 3 4 l
            (slotExtend (I := I) (M := M) g₀ 2 3
              (slotExtend (I := I) (M := M) g₀ 1 2
                (connectionDifferenceSection (I := I) g₁ g₀)))).toSection x) ≤
          fr * riemannianFiberNormSq (I := I) (M := M) g₀ 2 (3 + l) x
            ((iteratedCovGrad (I := I) g₀ 2 3 l
              (slotExtend (I := I) (M := M) g₀ 1 2
                (connectionDifferenceSection (I := I) g₁ g₀))).toSection x) :=
        riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 2 3
          (slotExtend (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g₁ g₀)) l x
      have h2 : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (3 + l) x
          ((iteratedCovGrad (I := I) g₀ 2 3 l
            (slotExtend (I := I) (M := M) g₀ 1 2
              (connectionDifferenceSection (I := I) g₁ g₀))).toSection x) ≤
          fr * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + l) x
            ((iteratedCovGrad (I := I) g₀ 1 2 l
              (connectionDifferenceSection (I := I) g₁ g₀)).toSection x) :=
        riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 1 2
          (connectionDifferenceSection (I := I) g₁ g₀) l x
      have h3 : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + l) x
          ((iteratedCovGrad (I := I) g₀ 1 2 l
            (connectionDifferenceSection (I := I) g₁ g₀)).toSection x) ≤
          CA l * ∑ k ∈ Finset.range (l + 2),
            (∑ n ∈ Finset.range (k + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
              ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)) := by
        have h := hCA g₁ P htie hδ_le hδ0 hδ l x
        simpa only [Combinatorics.antidiagonalTupleGrid] using h
      rw [h0]
      refine le_trans h1 (le_trans (mul_le_mul_of_nonneg_left h2 hfr_nn) ?_)
      calc fr * (fr * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + l) x
              ((iteratedCovGrad (I := I) g₀ 1 2 l
                (connectionDifferenceSection (I := I) g₁ g₀)).toSection x))
          = fr ^ 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + l) x
              ((iteratedCovGrad (I := I) g₀ 1 2 l
                (connectionDifferenceSection (I := I) g₁ g₀)).toSection x) := by ring
        _ ≤ fr ^ 2 * (CA l * ∑ k ∈ Finset.range (l + 2),
              (∑ n ∈ Finset.range (k + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
                ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                  ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x))) :=
            mul_le_mul_of_nonneg_left h3 hfr2_nn
        _ = fr ^ 2 * CA l * ∑ k ∈ Finset.range (l + 2),
              (∑ n ∈ Finset.range (k + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
                ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                  ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)) := by ring
    refine ⟨?_, ?_⟩
    · intro x
      have h := hcore_pt 0 x
      simp only [iteratedCovGrad_zero, Nat.add_zero, Nat.zero_add] at h
      rw [Finset.sum_range_succ, Finset.sum_range_one] at h
      have hS0 : (∑ n ∈ Finset.range (0 + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n 0,
          ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
            ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)) = 1 := by
        simp
      have hS1_le : (∑ n ∈ Finset.range (1 + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n 1,
          ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
            ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)) ≤
          Cemb ^ 2 * ((a : ℝ) + 2) * R ^ 2 := by
        have hS1 : (∑ n ∈ Finset.range (1 + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n 1,
            ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
              ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)) =
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 1) x
              ((iteratedCovGrad (I := I) g₀ 0 2 1 P).toSection x) := by
          rw [Finset.sum_range_succ, Finset.sum_range_one]
          simp only [Finset.Nat.antidiagonalTuple_zero_succ, Finset.univ_eq_empty,
            Finset.prod_empty, Finset.sum_const, Finset.card_empty, zero_nsmul,
            Finset.Nat.antidiagonalTuple_one, Nat.succ_eq_add_one, Nat.reduceAdd,
            Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.prod_singleton,
            Finset.sum_singleton, Matrix.cons_val_zero, iteratedCovGrad_succ, Nat.add_zero,
            iteratedCovGrad_zero, zero_add]
        rw [hS1]
        have hmem : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 1) x
            ((iteratedCovGrad (I := I) g₀ 0 2 1 P).toSection x) ≤
            ∑ m ∈ Finset.range 3, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + m) x
              ((iteratedCovGrad (I := I) g₀ 0 2 m P).toSection x) :=
          Finset.single_le_sum
            (f := fun m => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + m) x
              ((iteratedCovGrad (I := I) g₀ 0 2 m P).toSection x))
            (fun m _ => riemannianFiberNormSq_nonneg _ _ _ _ _)
            (by norm_num : (1 : ℕ) ∈ Finset.range 3)
        refine le_trans hmem (le_trans (hCemb P x) ?_)
        have hsum_le : (∑ i ∈ Finset.range (a + 1 + 1),
            ‖iteratedCovGrad (I := I) g₀ 0 2 i P‖ ^ 2) ≤ ((a : ℝ) + 2) * R ^ 2 := by
          have hle : ∀ i ∈ Finset.range (a + 1 + 1),
              ‖iteratedCovGrad (I := I) g₀ 0 2 i P‖ ^ 2 ≤ R ^ 2 := by
            intro i hi
            rw [Finset.mem_range] at hi
            exact pow_le_pow_left₀ (norm_nonneg _) (hPball i (by omega)) 2
          refine le_trans (Finset.sum_le_sum hle) ?_
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hcast : ((a + 1 + 1 : ℕ) : ℝ) = (a : ℝ) + 2 := by push_cast; ring
          rw [hcast]
        calc Cemb ^ 2 * ∑ i ∈ Finset.range (a + 1 + 1),
                ‖iteratedCovGrad (I := I) g₀ 0 2 i P‖ ^ 2
            ≤ Cemb ^ 2 * (((a : ℝ) + 2) * R ^ 2) :=
              mul_le_mul_of_nonneg_left hsum_le (sq_nonneg Cemb)
          _ = Cemb ^ 2 * ((a : ℝ) + 2) * R ^ 2 := by ring
      rw [Real.sq_sqrt hΛ2_nn, hΛ2_def]
      rw [hS0] at h
      have hstep : fr ^ 2 * CA 0 *
          (1 + ∑ n ∈ Finset.range (1 + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n 1,
            ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
              ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)) ≤
          fr ^ 2 * CA 0 * (1 + Cemb ^ 2 * ((a : ℝ) + 2) * R ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith [hS1_le])
          (mul_nonneg hfr2_nn (hCA_nn 0))
      linarith [h, hstep]
    · intro l
      have hint_k : ∀ k : ℕ, MeasureTheory.Integrable
          (fun x => ∑ n ∈ Finset.range (k + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
            ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
              ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x))
          (riemannianVolumeMeasure (I := I) (M := M) g₀) :=
        fun k => (hK_t P hPball k).1
      have hint : MeasureTheory.Integrable
          (fun x => fr ^ 2 * CA l * ∑ k ∈ Finset.range (l + 2),
            (∑ n ∈ Finset.range (k + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
              ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)))
          (riemannianVolumeMeasure (I := I) (M := M) g₀) :=
        (MeasureTheory.integrable_finsetSum _ (fun k _ => hint_k k)).const_mul _
      have hkey := normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g₀ 3 (4 + l)
        (iteratedCovGrad (I := I) g₀ 3 4 l (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁))
        _ hint (fun x => hcore_pt l x)
      refine le_trans hkey ?_
      rw [MeasureTheory.integral_const_mul,
        MeasureTheory.integral_finsetSum _ (fun k _ => hint_k k)]
      have hsum : (∑ k ∈ Finset.range (l + 2),
            ∫ x, ∑ n ∈ Finset.range (k + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
              ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)
              ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤
          (∑ k ∈ Finset.range (l + 2), K_t k) *
            (1 + ∑ j ∈ Finset.range (l + 2),
              ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum (fun k hk => ?_)
        refine le_trans (hK_t P hPball k).2 ?_
        refine mul_le_mul_of_nonneg_left ?_ (hK_t_nn k)
        have hmono : (∑ j ∈ Finset.range (k + 1),
              ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤
            ∑ j ∈ Finset.range (l + 2), ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono ?_) (fun j _ _ => sq_nonneg _)
          rw [Finset.mem_range] at hk
          omega
        linarith
      calc fr ^ 2 * CA l * (∑ k ∈ Finset.range (l + 2),
              ∫ x, ∑ n ∈ Finset.range (k + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
                ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                  ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)
                ∂(riemannianVolumeMeasure (I := I) (M := M) g₀))
          ≤ fr ^ 2 * CA l * ((∑ k ∈ Finset.range (l + 2), K_t k) *
              (1 + ∑ j ∈ Finset.range (l + 2),
                ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hsum (mul_nonneg hfr2_nn (hCA_nn l))
        _ = fr ^ 2 * CA l * (∑ k ∈ Finset.range (l + 2), K_t k) *
              (1 + ∑ j ∈ Finset.range (l + 2),
                ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by ring
  · have hem : IsEmpty M := not_nonempty_iff.mp hMne
    refine ⟨fun x => (hem.false x).elim, ?_⟩
    intro l
    have hz : ‖iteratedCovGrad (I := I) g₀ 3 4 l
        (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)‖ = 0 := by
      rw [SmoothCcTensor.norm_def, tensorL2Norm_def, tensorL2Inner,
        MeasureTheory.integral_of_isEmpty, Real.sqrt_zero]
    have hK_nn : 0 ≤ fr ^ 2 * CA l * (∑ k ∈ Finset.range (l + 2), K_t k) :=
      mul_nonneg (mul_nonneg hfr2_nn (hCA_nn l)) (Finset.sum_nonneg (fun k _ => hK_t_nn k))
    calc ‖iteratedCovGrad (I := I) g₀ 3 4 l
            (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)‖ ^ 2
        = 0 := by rw [hz]; norm_num
      _ ≤ fr ^ 2 * CA l * (∑ k ∈ Finset.range (l + 2), K_t k) *
            (1 + ∑ j ∈ Finset.range (l + 2),
              ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) :=
          mul_nonneg hK_nn (by linarith [hwin2_nn l])

theorem linearizedRicciConnectionDifferenceOrder1KernelField_order0sup_perOrder_l2_tameEnvelope
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ (Λ : ℝ) (K : ℕ → ℝ), 0 ≤ Λ ∧ (∀ l, 0 ≤ K l) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (_hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 3 4 x
            ((linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g₀ g₁).toSection x) ≤ Λ ^ 2) ∧
        ∀ (l : ℕ),
          ‖iteratedCovGrad (I := I) g₀ 3 4 l
              (linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g₀ g₁)‖ ^ 2 ≤
            K l * (1 + ∑ j ∈ Finset.range (l + 2),
              ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
  classical
  obtain ⟨Λc, Kc, hΛc, hKc_nn, hcfeed⟩ :=
    connectionDifferenceContravariantInsertionField_order0sup_perOrder_l2_tameEnvelope
      (I := I) (M := M) g₀ a ha_super hR hδ₀
  refine ⟨Real.sqrt 46 * Λc, fun l => 25 * Kc l,
    mul_nonneg (Real.sqrt_nonneg _) hΛc, fun l => by linarith [hKc_nn l], ?_⟩
  intro g₁ P δ hδ_le hδ htie hPball
  obtain ⟨hcsup, hctame⟩ := hcfeed g₁ P hδ_le hδ htie hPball
  have hcomb := kernelField_eq_neg_term_combination (I := I) g₀ g₁
  refine ⟨?_, ?_⟩
  · intro x
    have hL2 : (Real.sqrt 46 * Λc) ^ 2 = 46 * Λc ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 46)]
    rw [hL2]
    have hx : (linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g₀ g₁).toSection x =
        -((reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
            (ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4
              (slotPermCc (I := I) (M := M) g₀ kOutPerm0312)
              (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)) kernelInnerSlotSwap01Perm).toSection x
          + (reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
              (ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4
                (slotPermCc (I := I) (M := M) g₀ kOutPerm0213)
                (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)) kernelInnerSlotCyclePerm).toSection x
          + (ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4
            (slotPermCc (I := I) (M := M) g₀ kOutPerm2301)
              (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)).toSection x
          + (reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
              (ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4
                (slotPermCc (I := I) (M := M) g₀ kOutPerm1302)
                (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)) kernelInnerSlotSwap01Perm).toSection x
          + (reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
              (ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4
                (slotPermCc (I := I) (M := M) g₀ kOutPerm1203)
                (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)) kernelInnerSlotCyclePerm).toSection
                  x) := by
      rw [hcomb]
      rfl
    rw [hx]
    set b1 := (reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
      (ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4 (slotPermCc (I := I) (M := M) g₀ kOutPerm0312)
        (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)) kernelInnerSlotSwap01Perm).toSection x with
          hb1
    set b2 := (reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
      (ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4 (slotPermCc (I := I) (M := M) g₀ kOutPerm0213)
        (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)) kernelInnerSlotCyclePerm).toSection x with hb2
    set b3 := (ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4
      (slotPermCc (I := I) (M := M) g₀ kOutPerm2301)
      (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)).toSection x with hb3
    set b4 := (reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
      (ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4 (slotPermCc (I := I) (M := M) g₀ kOutPerm1302)
        (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)) kernelInnerSlotSwap01Perm).toSection x with
          hb4
    set b5 := (reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
      (ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4 (slotPermCc (I := I) (M := M) g₀ kOutPerm1203)
        (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)) kernelInnerSlotCyclePerm).toSection x with hb5
    have hneg : riemannianFiberNormSq (I := I) (M := M) g₀ 3 4 x
        (-(b1 + b2 + b3 + b4 + b5)) =
        riemannianFiberNormSq (I := I) (M := M) g₀ 3 4 x (b1 + b2 + b3 + b4 + b5) := by
      rw [show -(b1 + b2 + b3 + b4 + b5) = ((-1 : ℝ)) • (b1 + b2 + b3 + b4 + b5) from
        (neg_one_smul ℝ _).symm, fourTrace_riemannianFiberNormSq_smul]
      norm_num
    rw [hneg]
    have e1 : riemannianFiberNormSq (I := I) (M := M) g₀ 3 4 x b1 =
        riemannianFiberNormSq (I := I) (M := M) g₀ 3 4 x
          ((connectionDifferenceContravariantInsertionField (I := I) g₀ g₁).toSection x) := by
      rw [hb1]; exact term_riemannianFiberNormSq0_eq (I := I) (M := M) g₀ g₁ kOutPerm0312
        kernelInnerSlotSwap01Perm x
    have e2 : riemannianFiberNormSq (I := I) (M := M) g₀ 3 4 x b2 =
        riemannianFiberNormSq (I := I) (M := M) g₀ 3 4 x
          ((connectionDifferenceContravariantInsertionField (I := I) g₀ g₁).toSection x) := by
      rw [hb2]; exact term_riemannianFiberNormSq0_eq (I := I) (M := M) g₀ g₁ kOutPerm0213 kernelInnerSlotCyclePerm
        x
    have e3 : riemannianFiberNormSq (I := I) (M := M) g₀ 3 4 x b3 =
        riemannianFiberNormSq (I := I) (M := M) g₀ 3 4 x
          ((connectionDifferenceContravariantInsertionField (I := I) g₀ g₁).toSection x) := by
      rw [hb3]; exact termOuter_riemannianFiberNormSq0_eq (I := I) (M := M) g₀ g₁ kOutPerm2301 x
    have e4 : riemannianFiberNormSq (I := I) (M := M) g₀ 3 4 x b4 =
        riemannianFiberNormSq (I := I) (M := M) g₀ 3 4 x
          ((connectionDifferenceContravariantInsertionField (I := I) g₀ g₁).toSection x) := by
      rw [hb4]; exact term_riemannianFiberNormSq0_eq (I := I) (M := M) g₀ g₁ kOutPerm1302
        kernelInnerSlotSwap01Perm x
    have e5 : riemannianFiberNormSq (I := I) (M := M) g₀ 3 4 x b5 =
        riemannianFiberNormSq (I := I) (M := M) g₀ 3 4 x
          ((connectionDifferenceContravariantInsertionField (I := I) g₀ g₁).toSection x) := by
      rw [hb5]; exact term_riemannianFiberNormSq0_eq (I := I) (M := M) g₀ g₁ kOutPerm1203 kernelInnerSlotCyclePerm
        x
    have hA1 := riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 3 4 x b1 b2
    have hA2 := riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 3 4 x (b1 + b2) b3
    have hA3 := riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 3 4 x (b1 + b2 + b3) b4
    have hA4 := riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 3 4 x (b1 + b2 + b3 + b4) b5
    have hcore0 := hcsup x
    have hc_nn := riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 3 4 x
      ((connectionDifferenceContravariantInsertionField (I := I) g₀ g₁).toSection x)
    linarith [hA1, hA2, hA3, hA4, e1, e2, e3, e4, e5, hcore0, hc_nn]
  · intro l
    have h5 : ‖iteratedCovGrad (I := I) g₀ 3 4 l
        (linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g₀ g₁)‖ ≤
        5 * ‖iteratedCovGrad (I := I) g₀ 3 4 l
          (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)‖ := by
      rw [hcomb, iteratedCovGrad_neg, norm_neg, iteratedCovGrad_add, iteratedCovGrad_add,
        iteratedCovGrad_add, iteratedCovGrad_add]
      exact c3_norm_five_le
        (term_norm_eq (I := I) (M := M) g₀ g₁ kOutPerm0312 kernelInnerSlotSwap01Perm l)
        (term_norm_eq (I := I) (M := M) g₀ g₁ kOutPerm0213 kernelInnerSlotCyclePerm l)
        (termOuter_norm_eq (I := I) (M := M) g₀ g₁ kOutPerm2301 l)
        (term_norm_eq (I := I) (M := M) g₀ g₁ kOutPerm1302 kernelInnerSlotSwap01Perm l)
        (term_norm_eq (I := I) (M := M) g₀ g₁ kOutPerm1203 kernelInnerSlotCyclePerm l)
    have hsq := pow_le_pow_left₀ (norm_nonneg (iteratedCovGrad (I := I) g₀ 3 4 l
      (linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g₀ g₁))) h5 2
    have h25 : (5 * ‖iteratedCovGrad (I := I) g₀ 3 4 l
        (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)‖) ^ 2 =
        25 * ‖iteratedCovGrad (I := I) g₀ 3 4 l
          (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)‖ ^ 2 := by ring
    have hct := hctame l
    calc ‖iteratedCovGrad (I := I) g₀ 3 4 l
            (linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g₀ g₁)‖ ^ 2
        ≤ 25 * ‖iteratedCovGrad (I := I) g₀ 3 4 l
            (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)‖ ^ 2 := by rw [← h25]; exact hsq
      _ ≤ 25 * (Kc l * (1 + ∑ j ∈ Finset.range (l + 2),
            ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2)) := by linarith
      _ = 25 * Kc l * (1 + ∑ j ∈ Finset.range (l + 2),
            ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by ring

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/TensorHilbert/RicciDeTurck/ConnectionDifference/OrderOne/TameEnvelope.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/TensorHilbert/RicciDeTurck/ConnectionDifference/OrderZero/KernelJetGrid.lean ======
section


open DifferentialGeometry.TensorMetric
  (riemannianFiberNormSq riemannianFiberNormSq_add_le riemannianFiberNormSq_eq_tensorInnerPointwise
    riemannianFiberNormSq_nonneg riemannianFiberNormSq_sub_le tensorInnerPointwise_smul_left
    tensorInnerPointwise_smul_right)
open DifferentialGeometry.Geometry.Connection.Realization
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section


open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle MeasureTheory
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Sobolev
    DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.PDE.DeTurck.RicciLinearization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem connectionDifferenceContrInsertionInnerFib_contMDiff (g₀ g₁ : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SBundle.TensorRSModel 2 3 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SBundle.TensorRSModel 2 3 ℝ E)
        (E := fun z : M => Tensor0SBundle.TensorRSSpace 2 3 I z) x
        (show Tensor0SBundle.TensorRSSpace 2 3 I x from
          connContrCLM (I := I) 1 1 x ((connectionDifferenceSection (I := I) g₁ g₀).toSection x))) := by
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := Tensor0SBundle.Tensor0SModel 2 ℝ E)
    (V₁ := fun z : M => Tensor0SBundle.Tensor0SSpace 2 I z)
    (F₂ := Tensor0SBundle.Tensor0SModel 3 ℝ E)
    (V₂ := fun z : M => Tensor0SBundle.Tensor0SSpace 3 I z)
    (φ := fun x : M => connContrCLM (I := I) 1 1 x
      ((connectionDifferenceSection (I := I) g₁ g₀).toSection x))
  intro Y
  have h := connContrCLM_field_contMDiff (I := I) 1 1
    (fun x => (connectionDifferenceSection (I := I) g₁ g₀).toSection x)
    (connectionDifferenceSection (I := I) g₁ g₀).toSection.contMDiff
    (fun x => Y x) Y.contMDiff
  refine h.congr (fun x => ?_)
  exact congrArg (fun t => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel 3 ℝ E)
    (E := fun z : M => Tensor0SBundle.Tensor0SSpace 3 I z) x t) rfl

def connectionDifferenceContrInsertionInnerField (g₀ g₁ : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 2 3 where
  toSection :=
    { toFun := fun x : M =>
        (show Tensor0SBundle.TensorRSSpace 2 3 I x from
          connContrCLM (I := I) 1 1 x ((connectionDifferenceSection (I := I) g₁ g₀).toSection x))
      contMDiff_toFun := connectionDifferenceContrInsertionInnerFib_contMDiff (I := I) g₀ g₁ }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
@[simp] theorem connectionDifferenceContrInsertionInnerField_toSection
    (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    (connectionDifferenceContrInsertionInnerField (I := I) g₀ g₁).toSection x =
      (show Tensor0SBundle.TensorRSSpace 2 3 I x from
        connContrCLM (I := I) 1 1 x ((connectionDifferenceSection (I := I) g₁ g₀).toSection x)) := rfl

def innerContractionSwapPerm : Equiv.Perm (Fin 2) :=
  ⟨![1, 0], ![1, 0], by decide, by decide⟩

abbrev innerCoreInPerm10 : Equiv.Perm (Fin 2) :=
  innerContractionSwapPerm

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem connectionDifferenceContrInsertionInnerField_eq_reindex_slotExtend
    (g₀ g₁ : SmoothRiemannianMetric I M) :
    connectionDifferenceContrInsertionInnerField (I := I) g₀ g₁ =
      reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 3
        (slotExtend (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g₁ g₀))
        innerContractionSwapPerm := by
  classical
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  refine tensorRSSpace_ext 2 3 x (fun D => ?_)
  apply Tensor0SSpace.toModel_injective
  refine ContinuousMultilinearMap.ext (fun u => ?_)
  have hL : Tensor0SSpace.toModel
      ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 3 I x from
        (connectionDifferenceContrInsertionInnerField (I := I) g₀ g₁).toSection x) D) u =
      Tensor0SSpace.toModel D
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x
            (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (u 1))
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (u 2))),
          u 0] := by
    rw [show ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 3 I x from
        (connectionDifferenceContrInsertionInnerField (I := I) g₀ g₁).toSection x) D) =
        connContrCLM (I := I) 1 1 x ((connectionDifferenceSection (I := I) g₁ g₀).toSection x) D from rfl]
    exact connContr11_insert (I := I) (M := M) g₁ g₀ x D u
  have hR : Tensor0SSpace.toModel
      ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 3 I x from
        (reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 3
          (slotExtend (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g₁ g₀))
          innerContractionSwapPerm).toSection x) D) u =
      Tensor0SSpace.toModel D
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x
            (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (u 1))
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (u 2))),
          u 0] := by
    set D' : Tensor0SSpace 2 I x := Tensor0SSpace.ofModel (I := I) (x := x)
      (ContinuousMultilinearMap.domDomCongr innerContractionSwapPerm
        (Tensor0SSpace.toModel D)) with hD'_def
    have h1 : ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 3 I x from
        (reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 3
          (slotExtend (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g₁ g₀))
          innerContractionSwapPerm).toSection x) D) =
        slotExtendPointwise (I := I) (M := M) 1 2 x
          (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
            (connectionDifferenceSection (I := I) g₁ g₀).toSection x) D' := by
      rw [hD'_def]
      exact reindexCoefficientInputSlotsFiber_apply (I := I) 2 3 innerContractionSwapPerm x _ D
    rw [h1]
    conv_lhs => rw [show u = Fin.cons (u 0) (Matrix.vecTail u) from (Fin.cons_self_tail u).symm]
    rw [slotExtendFib_apply_eval (I := I) (M := M) 1 2 x
      (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
        (connectionDifferenceSection (I := I) g₁ g₀).toSection x) D' (u 0) (Matrix.vecTail u)]
    rw [show Tensor0SSpace.toModel
        ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
          (connectionDifferenceSection (I := I) g₁ g₀).toSection x)
          ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x) D'
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (u 0))))
        (Matrix.vecTail u) =
        Tensor0SSpace.toModel
          ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x) D'
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (u 0)))
          (fun _ : Fin 1 => tangentSpaceModelContinuousLinearEquiv (I := I) x
            (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (u 1))
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (u 2)))) from rfl]
    rw [TensorMultilinear.tensor0S_curry_toModel_apply (I := I) (M := M)
      (n := 1) D' (u 0)
      (fun _ : Fin 1 => tangentSpaceModelContinuousLinearEquiv (I := I) x
        (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (u 1))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (u 2))))]
    rw [hD'_def, Tensor0SSpace.toModel_ofModel, ContinuousMultilinearMap.domDomCongr_apply]
    congr 1
    funext j
    fin_cases j <;> rfl
  exact hL.trans hR.symm

omit [NeZero (Module.finrank ℝ E)] in
private lemma cDualBasis_eq_coord' (B : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
    (k : Fin (Module.finrank ℝ E)) :
    B.cDualBasis k = LinearMap.toContinuousLinearMap (B.coord k) := by
  rw [Module.Basis.cDualBasis, Module.Basis.map_apply]
  exact congrArg (fun L : E →ₗ[ℝ] ℝ => LinearMap.toContinuousLinearMap L)
    (congrFun (Module.Basis.coe_dualBasis B) k)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma rs13ContrVec_pairing (x : M) (B : Tensor0SBundle.TensorRSSpace 1 3 I x)
    (β : Tensor0SBundle.Tensor0SSpace 1 I x) (v : Fin 3 → E) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 3 I x from B) β) v =
      Tensor0SSpace.toModel β
        (fun _ : Fin 1 => rs13ContrVec (I := I) (M := M) x B v) := by
  classical
  have hci : ∀ i : Fin (Module.finrank ℝ E),
      ((Module.finBasis ℝ E).cDualBasis i)
          (rs13ContrVec (I := I) (M := M) x B v) =
        (Tensor0SBundle.TensorRSSpace.toModel B
          (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
            ((Module.finBasis ℝ E).cDualBasis i))) v := by
    intro i
    rw [rs13ContrVec, cDualBasis_eq_coord' (Module.finBasis ℝ E) i]
    rw [map_sum]
    rw [show (∑ j : Fin (Module.finrank ℝ E),
        LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E).coord i)
          (((Tensor0SBundle.TensorRSSpace.toModel B
              (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis j))) v) • (Module.finBasis ℝ E) j)) =
        ∑ j : Fin (Module.finrank ℝ E),
          ((Tensor0SBundle.TensorRSSpace.toModel B
              (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis j))) v) *
            ((Module.finBasis ℝ E).repr ((Module.finBasis ℝ E) j) i) from
      Finset.sum_congr rfl (fun j _ => by
        rw [map_smul]
        rfl)]
    rw [Finset.sum_congr rfl (fun j _ => by
      rw [Module.Basis.repr_self,
        show (Finsupp.single j (1 : ℝ)) i = if j = i then (1 : ℝ) else 0 from
          Finsupp.single_apply,
        mul_ite, mul_one, mul_zero])]
    rw [Finset.sum_ite_eq' Finset.univ i]
    simp [cDualBasis_eq_coord' (Module.finBasis ℝ E) i]
  have hexp : Tensor0SSpace.toModel β =
      ∑ i : Fin (Module.finrank ℝ E),
        (Tensor0SSpace.toModel β (Fin.cons ((Module.finBasis ℝ E) i) ![])) •
          Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
            ((Module.finBasis ℝ E).cDualBasis i) := by
    refine ContinuousMultilinearMap.ext (fun w => ?_)
    rw [sum_apply]
    rw [Finset.sum_congr rfl (fun i _ => by
      rw [smul_apply, smul_eq_mul,
        Tensor0SBundle.model_covectorOfCLM_apply])]
    rw [sum_cons_cDual_collapse (I := I) (M := M) β ![] (w 0)]
    congr 1
    funext j
    fin_cases j
    rfl
  have hL0 : Tensor0SSpace.toModel
      ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 3 I x from B) β) =
      Tensor0SBundle.TensorRSSpace.toModel B (Tensor0SSpace.toModel β) :=
    toModel_tensorRS_apply (I := I) 1 3 x B β
  have hRHS : Tensor0SSpace.toModel β
      (fun _ : Fin 1 => rs13ContrVec (I := I) (M := M) x B v) =
      ∑ i : Fin (Module.finrank ℝ E),
        Tensor0SSpace.toModel β (Fin.cons ((Module.finBasis ℝ E) i) ![]) *
          (Tensor0SBundle.TensorRSSpace.toModel B
            (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis i))) v := by
    rw [show Tensor0SSpace.toModel β
        (fun _ : Fin 1 => rs13ContrVec (I := I) (M := M) x B v) =
        Tensor0SSpace.toModel β
          (Fin.cons (rs13ContrVec (I := I) (M := M) x B v) ![]) from
      congrArg (fun w => Tensor0SSpace.toModel β w)
        (funext (fun j => by fin_cases j; rfl))]
    rw [← sum_cons_cDual_collapse (I := I) (M := M) β ![]
      (rs13ContrVec (I := I) (M := M) x B v)]
    exact Finset.sum_congr rfl (fun i _ => by rw [hci i])
  rw [hL0, hRHS]
  conv_lhs => rw [hexp]
  rw [map_sum, sum_apply]
  exact Finset.sum_congr rfl (fun i _ => by
    rw [map_smul, smul_apply, smul_eq_mul])

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem connectionDifferenceGradContrInsertionFib_contMDiff (g₀ g₁ : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SBundle.TensorRSModel 2 4 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SBundle.TensorRSModel 2 4 ℝ E)
        (E := fun z : M => Tensor0SBundle.TensorRSSpace 2 4 I z) x
        (show Tensor0SBundle.TensorRSSpace 2 4 I x from
          connContrCLM (I := I) 1 2 x
            ((covGrad (I := I) (M := M) g₀ 1 2
              (connectionDifferenceSection (I := I) g₁ g₀)).toSection x))) := by
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := Tensor0SBundle.Tensor0SModel 2 ℝ E)
    (V₁ := fun z : M => Tensor0SBundle.Tensor0SSpace 2 I z)
    (F₂ := Tensor0SBundle.Tensor0SModel 4 ℝ E)
    (V₂ := fun z : M => Tensor0SBundle.Tensor0SSpace 4 I z)
    (φ := fun x : M => connContrCLM (I := I) 1 2 x
      ((covGrad (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g₁ g₀)).toSection x))
  intro Y
  have h := connContrCLM_field_contMDiff (I := I) 1 2
    (fun x => (covGrad (I := I) (M := M) g₀ 1 2
      (connectionDifferenceSection (I := I) g₁ g₀)).toSection x)
    (covGrad (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g₁ g₀)).toSection.contMDiff
    (fun x => Y x) Y.contMDiff
  refine h.congr (fun x => ?_)
  exact congrArg (fun t => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel 4 ℝ E)
    (E := fun z : M => Tensor0SBundle.Tensor0SSpace 4 I z) x t) rfl

def connectionDifferenceGradContrInsertionField (g₀ g₁ : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 2 4 where
  toSection :=
    { toFun := fun x : M =>
        (show Tensor0SBundle.TensorRSSpace 2 4 I x from
          connContrCLM (I := I) 1 2 x
            ((covGrad (I := I) (M := M) g₀ 1 2
              (connectionDifferenceSection (I := I) g₁ g₀)).toSection x))
      contMDiff_toFun := connectionDifferenceGradContrInsertionFib_contMDiff (I := I) g₀ g₁ }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
@[simp] theorem connectionDifferenceGradContrInsertionField_toSection
    (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    (connectionDifferenceGradContrInsertionField (I := I) g₀ g₁).toSection x =
      (show Tensor0SBundle.TensorRSSpace 2 4 I x from
        connContrCLM (I := I) 1 2 x
          ((covGrad (I := I) (M := M) g₀ 1 2
            (connectionDifferenceSection (I := I) g₁ g₀)).toSection x)) := rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem connectionDifferenceGradContrInsertionField_eq_reindex_slotExtend
    (g₀ g₁ : SmoothRiemannianMetric I M) :
    connectionDifferenceGradContrInsertionField (I := I) g₀ g₁ =
      reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 4
        (slotExtend (I := I) (M := M) g₀ 1 3
          (covGrad (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g₁ g₀)))
        innerContractionSwapPerm := by
  classical
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  refine tensorRSSpace_ext 2 4 x (fun D => ?_)
  apply Tensor0SSpace.toModel_injective
  refine ContinuousMultilinearMap.ext (fun u => ?_)
  have hvec : Matrix.vecTail u = ![u 1, u 2, u 3] := by
    funext j
    fin_cases j <;> rfl
  have hL : Tensor0SSpace.toModel
      ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 4 I x from
        (connectionDifferenceGradContrInsertionField (I := I) g₀ g₁).toSection x) D) u =
      Tensor0SSpace.toModel D
        ![rs13ContrVec (I := I) (M := M) x
          (show Tensor0SBundle.TensorRSSpace 1 3 I x from
            (covGrad (I := I) (M := M) g₀ 1 2
              (connectionDifferenceSection (I := I) g₁ g₀)).toSection x) ![u 1, u 2, u 3], u 0] := by
    rw [show ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 4 I x from
        (connectionDifferenceGradContrInsertionField (I := I) g₀ g₁).toSection x) D) =
        connContrCLM (I := I) 1 2 x
          ((covGrad (I := I) (M := M) g₀ 1 2
            (connectionDifferenceSection (I := I) g₁ g₀)).toSection x) D from rfl]
    exact connContr12_insert (I := I) (M := M) x _ D u
  have hR : Tensor0SSpace.toModel
      ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 4 I x from
        (reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 4
          (slotExtend (I := I) (M := M) g₀ 1 3
            (covGrad (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g₁ g₀)))
          innerContractionSwapPerm).toSection x) D) u =
      Tensor0SSpace.toModel D
        ![rs13ContrVec (I := I) (M := M) x
          (show Tensor0SBundle.TensorRSSpace 1 3 I x from
            (covGrad (I := I) (M := M) g₀ 1 2
              (connectionDifferenceSection (I := I) g₁ g₀)).toSection x) ![u 1, u 2, u 3], u 0] := by
    set D' : Tensor0SSpace 2 I x := Tensor0SSpace.ofModel (I := I) (x := x)
      (ContinuousMultilinearMap.domDomCongr innerContractionSwapPerm
        (Tensor0SSpace.toModel D)) with hD'_def
    have h1 : ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 4 I x from
        (reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 4
          (slotExtend (I := I) (M := M) g₀ 1 3
            (covGrad (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g₁ g₀)))
          innerContractionSwapPerm).toSection x) D) =
        slotExtendPointwise (I := I) (M := M) 1 3 x
          (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 3 I x from
            (covGrad (I := I) (M := M) g₀ 1 2
              (connectionDifferenceSection (I := I) g₁ g₀)).toSection x) D' := by
      rw [hD'_def]
      exact reindexCoefficientInputSlotsFiber_apply (I := I) 2 4 innerContractionSwapPerm x _ D
    rw [h1]
    conv_lhs => rw [show u = Fin.cons (u 0) (Matrix.vecTail u) from (Fin.cons_self_tail u).symm]
    rw [slotExtendFib_apply_eval (I := I) (M := M) 1 3 x
      (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 3 I x from
        (covGrad (I := I) (M := M) g₀ 1 2
          (connectionDifferenceSection (I := I) g₁ g₀)).toSection x) D' (u 0) (Matrix.vecTail u)]
    rw [rs13ContrVec_pairing (I := I) (M := M) x
      (show Tensor0SBundle.TensorRSSpace 1 3 I x from
        (covGrad (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g₁ g₀)).toSection x)
      ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x) D'
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (u 0)))
      (Matrix.vecTail u)]
    rw [TensorMultilinear.tensor0S_curry_toModel_apply (I := I) (M := M) (n := 1) D'
      (u 0)
      (fun _ : Fin 1 => rs13ContrVec (I := I) (M := M) x
        (show Tensor0SBundle.TensorRSSpace 1 3 I x from
          (covGrad (I := I) (M := M) g₀ 1 2
            (connectionDifferenceSection (I := I) g₁ g₀)).toSection x) (Matrix.vecTail u))]
    rw [hD'_def, Tensor0SSpace.toModel_ofModel, ContinuousMultilinearMap.domDomCongr_apply]
    rw [hvec]
    congr 1
    funext j
    fin_cases j <;> rfl
  exact hL.trans hR.symm

noncomputable def linearizedRicciConnectionDifferenceOrder0KernelFib
    (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    Tensor0SBundle.TensorRSSpace 2 4 I x :=
  linearizedRicciConnectionDifferenceOrder0CLM (I := I) x
    ((connectionDifferenceSection (I := I) g₁ g₀).toSection x)
    ((covGrad (I := I) (M := M) g₀ 1 2
      (connectionDifferenceSection (I := I) g₁ g₀)).toSection x)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem linearizedRicciConnectionDifferenceOrder0KernelFib_contMDiff
    (g₀ g₁ : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SBundle.TensorRSModel 2 4 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SBundle.TensorRSModel 2 4 ℝ E)
        (E := fun z : M => Tensor0SBundle.TensorRSSpace 2 4 I z) x
        (linearizedRicciConnectionDifferenceOrder0KernelFib (I := I) g₀ g₁ x)) := by
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := Tensor0SBundle.Tensor0SModel 2 ℝ E)
    (V₁ := fun z : M => Tensor0SBundle.Tensor0SSpace 2 I z)
    (F₂ := Tensor0SBundle.Tensor0SModel 4 ℝ E)
    (V₂ := fun z : M => Tensor0SBundle.Tensor0SSpace 4 I z)
    (φ := fun x : M =>
      linearizedRicciConnectionDifferenceOrder0KernelFib (I := I) g₀ g₁ x)
  intro Y
  have hE0 := linearizedRicciConnectionDifferenceOrder0CLM_field_contMDiff (I := I) g₀ g₁
    (fun x => Y x) Y.contMDiff
  refine hE0.congr (fun x => ?_)
  apply TotalSpace.mk_inj.mpr
  simp only [linearizedRicciConnectionDifferenceOrder0KernelFib]

def linearizedRicciConnectionDifferenceOrder0KernelField (g₀ g₁ : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 2 4 where
  toSection :=
    { toFun := fun x : M =>
        linearizedRicciConnectionDifferenceOrder0KernelFib (I := I) g₀ g₁ x
      contMDiff_toFun := linearizedRicciConnectionDifferenceOrder0KernelFib_contMDiff (I := I) g₀ g₁ }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
@[simp] theorem linearizedRicciConnectionDifferenceOrder0KernelField_toSection
    (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    (linearizedRicciConnectionDifferenceOrder0KernelField (I := I) g₀ g₁).toSection x =
      linearizedRicciConnectionDifferenceOrder0KernelFib (I := I) g₀ g₁ x := rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem linearizedRicciConnectionDifferenceOrder0CoeffField_eq_ricciCometricFourTrace_comp_kernelField
    (g₀ g₁ : SmoothRiemannianMetric I M) :
    linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁ =
      ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 2
        (ricciCometricFourTraceCastG0 (I := I) g₀ g₁)
        (linearizedRicciConnectionDifferenceOrder0KernelField (I := I) g₀ g₁) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [linearizedRicciConnectionDifferenceOrder0CoeffField_toSection,
    operatorFieldComposition_toSection, ricciCometricFourTraceCastG0_toSection,
    linearizedRicciConnectionDifferenceOrder0KernelField_toSection]
  rw [linearizedRicciConnectionDifferenceOrder0CometricTracedCLM]
  unfold linearizedRicciConnectionDifferenceOrder0KernelFib
  convert Eq.refl ((ricciCometricFourTraceCLM (I := I) g₁ x).comp
    (linearizedRicciConnectionDifferenceOrder0CLM (I := I) x
      ((connectionDifferenceSection (I := I) g₁ g₀).toSection x)
      ((covGrad (I := I) (M := M) g₀ 1 2
        (connectionDifferenceSection (I := I) g₁ g₀)).toSection x))) using 1

private def kOut0Perm3201 : Equiv.Perm (Fin 4) :=
  ⟨![3, 2, 0, 1], ![2, 3, 1, 0], by decide, by decide⟩

private def kOut0Perm2301 : Equiv.Perm (Fin 4) :=
  ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩

private def kOut0Perm3102 : Equiv.Perm (Fin 4) :=
  ⟨![3, 1, 0, 2], ![2, 1, 3, 0], by decide, by decide⟩

private def kOut0Perm1302 : Equiv.Perm (Fin 4) :=
  ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩

private def kOut0Perm1203 : Equiv.Perm (Fin 4) :=
  ⟨![1, 2, 0, 3], ![2, 0, 1, 3], by decide, by decide⟩

private def kOut0Perm2103 : Equiv.Perm (Fin 4) :=
  ⟨![2, 1, 0, 3], ![2, 1, 0, 3], by decide, by decide⟩

private def kOut0Perm3012 : Equiv.Perm (Fin 4) :=
  ⟨![3, 0, 1, 2], ![1, 2, 3, 0], by decide, by decide⟩

private def kOut0Perm2013 : Equiv.Perm (Fin 4) :=
  ⟨![2, 0, 1, 3], ![1, 2, 0, 3], by decide, by decide⟩

private def kMid0Perm102 : Equiv.Perm (Fin 3) :=
  ⟨![1, 0, 2], ![1, 0, 2], by decide, by decide⟩

private def kMid0Perm120 : Equiv.Perm (Fin 3) :=
  ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
private theorem slotPermCc0Fib_contMDiff (_g₀ : SmoothRiemannianMetric I M) {d : ℕ}
    (ρ : Equiv.Perm (Fin d)) :
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SBundle.TensorRSModel d d ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SBundle.TensorRSModel d d ℝ E)
        (E := fun z : M => Tensor0SBundle.TensorRSSpace d d I z) x
        (show Tensor0SBundle.TensorRSSpace d d I x from slotPermCLM (I := I) ρ x)) := by
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := Tensor0SBundle.Tensor0SModel d ℝ E)
    (V₁ := fun z : M => Tensor0SBundle.Tensor0SSpace d I z)
    (F₂ := Tensor0SBundle.Tensor0SModel d ℝ E)
    (V₂ := fun z : M => Tensor0SBundle.Tensor0SSpace d I z)
    (φ := fun x : M => slotPermCLM (I := I) ρ x)
  intro Y
  have h := slotPermCLM_field_contMDiff (I := I) ρ (fun x => Y x) Y.contMDiff
  refine h.congr (fun x => ?_)
  exact congrArg (fun t => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel d ℝ E)
    (E := fun z : M => Tensor0SBundle.Tensor0SSpace d I z) x t) rfl

private def slotPermCc0 (g₀ : SmoothRiemannianMetric I M) {d : ℕ} (ρ : Equiv.Perm (Fin d)) :
    SmoothCcTensor g₀ d d where
  toSection :=
    { toFun := fun x : M =>
        (show Tensor0SBundle.TensorRSSpace d d I x from slotPermCLM (I := I) ρ x)
      contMDiff_toFun := slotPermCc0Fib_contMDiff (I := I) (M := M) g₀ ρ }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem slotPermCc0_toSection
    (g₀ : SmoothRiemannianMetric I M) {d : ℕ}
    (ρ : Equiv.Perm (Fin d)) (x : M) :
    (slotPermCc0 (I := I) (M := M) g₀ ρ).toSection x =
      (show Tensor0SBundle.TensorRSSpace d d I x from slotPermCLM (I := I) ρ x) := rfl

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
    [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
private theorem reindexCoefficientInputSlotsFiber_innerContractionSwapPerm_eq_comp
    {s : ℕ} (x : M)
    (A : Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace s I x) :
    reindexCoefficientInputSlotsFiber (I := I) 2 s innerContractionSwapPerm x A =
      A.comp (slotPermCLM (I := I) perm210 x) := by
  apply ContinuousLinearMap.ext
  intro D
  rw [reindexCoefficientInputSlotsFiber_apply, ContinuousLinearMap.comp_apply, slotPermCLM_apply]
  rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private theorem order0KernelField_eq_term_combination (g₀ g₁ : SmoothRiemannianMetric I M) :
    linearizedRicciConnectionDifferenceOrder0KernelField (I := I) g₀ g₁ =
      (ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 4
        (slotPermCc0 (I := I) (M := M) g₀ kOut0Perm3201)
          (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 4
            (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)
            (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 3
              (slotPermCc0 (I := I) (M := M) g₀ kMid0Perm102)
              (connectionDifferenceContrInsertionInnerField (I := I) g₀ g₁)))
        + reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 4
            (ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 4
              (slotPermCc0 (I := I) (M := M) g₀ kOut0Perm2301)
              (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 4
                (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)
                (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 3
                  (slotPermCc0 (I := I) (M := M) g₀ kMid0Perm102)
                  (connectionDifferenceContrInsertionInnerField (I := I) g₀ g₁)))) innerContractionSwapPerm
        + ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 4
          (slotPermCc0 (I := I) (M := M) g₀ kOut0Perm3102)
            (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 4
              (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)
              (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 3
                (slotPermCc0 (I := I) (M := M) g₀ kMid0Perm120)
                (connectionDifferenceContrInsertionInnerField (I := I) g₀ g₁)))
        + reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 4
            (ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 4
              (slotPermCc0 (I := I) (M := M) g₀ kOut0Perm1302)
              (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 4
                (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)
                (connectionDifferenceContrInsertionInnerField (I := I) g₀ g₁))) innerContractionSwapPerm
        + ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 4
          (slotPermCc0 (I := I) (M := M) g₀ kOut0Perm1203)
            (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 4
              (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)
              (connectionDifferenceContrInsertionInnerField (I := I) g₀ g₁))
        + reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 4
            (ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 4
              (slotPermCc0 (I := I) (M := M) g₀ kOut0Perm2103)
              (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 4
                (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)
                (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 3
                  (slotPermCc0 (I := I) (M := M) g₀ kMid0Perm120)
                  (connectionDifferenceContrInsertionInnerField (I := I) g₀ g₁)))) innerContractionSwapPerm)
      - ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 4
        (slotPermCc0 (I := I) (M := M) g₀ kOut0Perm3012)
          (connectionDifferenceGradContrInsertionField (I := I) g₀ g₁)
      - reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 4
          (ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 4
            (slotPermCc0 (I := I) (M := M) g₀ kOut0Perm2013)
            (connectionDifferenceGradContrInsertionField (I := I) g₀ g₁)) innerContractionSwapPerm := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [linearizedRicciConnectionDifferenceOrder0KernelField_toSection]
  unfold linearizedRicciConnectionDifferenceOrder0KernelFib
  simp only [SmoothCcTensor.toSection_add, SmoothCcTensor.toSection_sub,
    ContMDiffSection.coe_add, ContMDiffSection.coe_sub, Pi.add_apply, Pi.sub_apply,
    operatorFieldComposition_toSection, reindexCoefficientInputSlots_toSection,
    connectionDifferenceContravariantInsertionField_toSection,
    connectionDifferenceContrInsertionInnerField_toSection,
    connectionDifferenceGradContrInsertionField_toSection]
  simp only [reindexCoefficientInputSlotsFiber_innerContractionSwapPerm_eq_comp]
  rw [show kOut0Perm3201 = perm43201 from rfl,
    show kOut0Perm2301 = perm42301 from rfl,
    show kOut0Perm3102 = perm43102 from rfl,
    show kOut0Perm1302 = perm41302 from rfl,
    show kOut0Perm1203 = perm41203 from rfl,
    show kOut0Perm2103 = perm42103 from rfl,
    show kOut0Perm3012 = perm43012 from rfl,
    show kOut0Perm2013 = perm42013 from rfl,
    show kMid0Perm102 = perm3102 from rfl,
    show kMid0Perm120 = perm3120 from rfl]
  unfold linearizedRicciConnectionDifferenceOrder0CLM
  simp only [slotPermCc0_toSection]
  simp only [ContinuousLinearMap.comp_assoc]

omit [SigmaCompactSpace M] in
private theorem termOuter24_riemannianFiberNormSq_eq (g₀ : SmoothRiemannianMetric I M)
    (σ : Equiv.Perm (Fin 4)) (W : SmoothCcTensor g₀ 2 4) (q : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 2 (4 + q) x
        ((iteratedCovGrad (I := I) g₀ 2 4 q
          (ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 4
            (slotPermCc0 (I := I) (M := M) g₀ σ) W)).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 2 (4 + q) x
        ((iteratedCovGrad (I := I) g₀ 2 4 q W).toSection x) := by
  refine riemannianFiberNormSq_iteratedCovGrad_rs_eq_of_section_domDomCongr (I := I) (M := M) g₀ 2 4
    σ
    W (ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 4 (slotPermCc0 (I := I) (M := M) g₀ σ) W)
    (fun y d => ?_) q x
  have hy : (show Tensor0SSpace 2 I y →L[ℝ] Tensor0SSpace 4 I y from
      (ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 4
        (slotPermCc0 (I := I) (M := M) g₀ σ) W).toSection y) d =
      slotPermCLM (I := I) σ y
        ((show Tensor0SSpace 2 I y →L[ℝ] Tensor0SSpace 4 I y from W.toSection y) d) := rfl
  rw [hy, slotPermCLM_apply, Tensor0SBundle.Tensor0SSpace.toModel_ofModel]

omit [SigmaCompactSpace M] in
private theorem termOuter23_riemannianFiberNormSq_eq (g₀ : SmoothRiemannianMetric I M)
    (σ : Equiv.Perm (Fin 3)) (W : SmoothCcTensor g₀ 2 3) (q : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 2 (3 + q) x
        ((iteratedCovGrad (I := I) g₀ 2 3 q
          (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 3
            (slotPermCc0 (I := I) (M := M) g₀ σ) W)).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 2 (3 + q) x
        ((iteratedCovGrad (I := I) g₀ 2 3 q W).toSection x) := by
  refine riemannianFiberNormSq_iteratedCovGrad_rs_eq_of_section_domDomCongr (I := I) (M := M) g₀ 2 3
    σ
    W (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 3 (slotPermCc0 (I := I) (M := M) g₀ σ) W)
    (fun y d => ?_) q x
  have hy : (show Tensor0SSpace 2 I y →L[ℝ] Tensor0SSpace 3 I y from
      (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 3
        (slotPermCc0 (I := I) (M := M) g₀ σ) W).toSection y) d =
      slotPermCLM (I := I) σ y
        ((show Tensor0SSpace 2 I y →L[ℝ] Tensor0SSpace 3 I y from W.toSection y) d) := rfl
  rw [hy, slotPermCLM_apply, Tensor0SBundle.Tensor0SSpace.toModel_ofModel]

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [CompactSpace M] [SigmaCompactSpace M] in
private lemma o0IteratedCovGrad_smul (g : SmoothRiemannianMetric I M) (r s j : ℕ) (c : ℝ)
    (w : SmoothCcTensor g r s) :
    iteratedCovGrad (I := I) g r s j (c • w) = c • iteratedCovGrad (I := I) g r s j w := by
  induction j with
  | zero => simp only [iteratedCovGrad_zero]
  | succ j ih => rw [iteratedCovGrad_succ, iteratedCovGrad_succ, ih,
      DifferentialGeometry.Analysis.Parabolic.TensorSpectral.covGrad_smul]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma o0RiemannianFiberNormSq_smul (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (c : ℝ) (v : TensorRSSpace r s I x) :
    riemannianFiberNormSq (I := I) (M := M) g r s x (c • v) =
      c ^ 2 * riemannianFiberNormSq (I := I) (M := M) g r s x v := by
  rw [riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g r s x (c • v),
    riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g r s x v]
  rw [TensorRSSpace.toModel_smul, tensorInnerPointwise_smul_left,
    tensorInnerPointwise_smul_right]
  ring

omit [SigmaCompactSpace M] in
private theorem quadTerm_riemannianFiberNormSq_windowGrid_le (g₀ : SmoothRiemannianMetric I M)
    (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j)
    (core : SmoothCcTensor g₀ 3 4) (W23 : SmoothCcTensor g₀ 2 3)
    (CA : ℕ → ℝ) (hCA_nn : ∀ j, 0 ≤ CA j) {fr : ℝ} (hfr : 0 ≤ fr)
    (l : ℕ) (x : M)
    (hcore : ∀ n, n ≤ l → riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + n) x
      ((iteratedCovGrad (I := I) g₀ 3 4 n core).toSection x) ≤
      fr ^ 2 * CA n * Combinatorics.antidiagonalTupleGridWindow b (n + 2))
    (hW : ∀ m, m ≤ l → riemannianFiberNormSq (I := I) (M := M) g₀ 2 (3 + m) x
      ((iteratedCovGrad (I := I) g₀ 2 3 m W23).toSection x) ≤
      fr * CA m * Combinatorics.antidiagonalTupleGridWindow b (m + 2)) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 2 (4 + l) x
        ((iteratedCovGrad (I := I) g₀ 2 4 l
          (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 4 core W23)).toSection x) ≤
      (diagonalGridGrowthFactor (E := E) l *
          ∑ n ∈ Finset.range (l + 1), ∑ m ∈ Finset.range (l + 1 - n),
            fr ^ 3 * CA n * CA m *
              Combinatorics.antidiagonalTupleGridWindowMulConst (n + 1) (m + 1)) *
        Combinatorics.antidiagonalTupleGridWindow b (l + 3) := by
  refine le_trans
    (riemannianFiberNormSq_iteratedCovGrad_ccTensorCompose_diagonalProductGrid_leftFactor_le
    (I := I) (M := M) g₀ l 2 3 4 core W23 x) ?_
  have hwin_nn : ∀ w : ℕ, 0 ≤ Combinatorics.antidiagonalTupleGridWindow b w :=
    fun w => Combinatorics.antidiagonalTupleGridWindow_nonneg b hb w
  have hterm : ∀ n ∈ Finset.range (l + 1),
      riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + n) x
          ((iteratedCovGrad (I := I) g₀ 3 4 n core).toSection x) *
        ∑ m ∈ Finset.range (l + 1 - n),
          riemannianFiberNormSq (I := I) (M := M) g₀ 2 (3 + m) x
            ((iteratedCovGrad (I := I) g₀ 2 3 m W23).toSection x) ≤
      (∑ m ∈ Finset.range (l + 1 - n),
        fr ^ 3 * CA n * CA m *
          Combinatorics.antidiagonalTupleGridWindowMulConst (n + 1) (m + 1)) *
        Combinatorics.antidiagonalTupleGridWindow b (l + 3) := by
    intro n hn
    rw [Finset.mem_range] at hn
    have h1 := hcore n (by omega)
    have h2 : (∑ m ∈ Finset.range (l + 1 - n),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (3 + m) x
          ((iteratedCovGrad (I := I) g₀ 2 3 m W23).toSection x)) ≤
        ∑ m ∈ Finset.range (l + 1 - n),
          fr * CA m * Combinatorics.antidiagonalTupleGridWindow b (m + 2) := by
      refine Finset.sum_le_sum (fun m hm => ?_)
      rw [Finset.mem_range] at hm
      exact hW m (by omega)
    have hprod : riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + n) x
          ((iteratedCovGrad (I := I) g₀ 3 4 n core).toSection x) *
        (∑ m ∈ Finset.range (l + 1 - n),
          riemannianFiberNormSq (I := I) (M := M) g₀ 2 (3 + m) x
            ((iteratedCovGrad (I := I) g₀ 2 3 m W23).toSection x)) ≤
        (fr ^ 2 * CA n * Combinatorics.antidiagonalTupleGridWindow b (n + 2)) *
          ∑ m ∈ Finset.range (l + 1 - n),
            fr * CA m * Combinatorics.antidiagonalTupleGridWindow b (m + 2) :=
      mul_le_mul h1 h2
        (Finset.sum_nonneg (fun m _ =>
          riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 2 (3 + m) x _))
        (mul_nonneg (mul_nonneg (pow_nonneg hfr 2) (hCA_nn n)) (hwin_nn (n + 2)))
    refine le_trans hprod ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum (fun m hm => ?_)
    rw [Finset.mem_range] at hm
    have hww := Combinatorics.antidiagonalTupleGridWindow_mul_le b hb (n + 1) (m + 1)
    have hmono : Combinatorics.antidiagonalTupleGridWindow b (n + 1 + (m + 1) + 1) ≤
        Combinatorics.antidiagonalTupleGridWindow b (l + 3) :=
      Combinatorics.antidiagonalTupleGridWindow_mono b hb (by omega)
    have hc_nn : (0 : ℝ) ≤ fr ^ 3 * CA n * CA m :=
      mul_nonneg (mul_nonneg (pow_nonneg hfr 3) (hCA_nn n)) (hCA_nn m)
    calc (fr ^ 2 * CA n * Combinatorics.antidiagonalTupleGridWindow b (n + 2)) *
            (fr * CA m * Combinatorics.antidiagonalTupleGridWindow b (m + 2))
        = (fr ^ 3 * CA n * CA m) *
            (Combinatorics.antidiagonalTupleGridWindow b (n + 2) *
              Combinatorics.antidiagonalTupleGridWindow b (m + 2)) := by ring
      _ ≤ (fr ^ 3 * CA n * CA m) *
            (Combinatorics.antidiagonalTupleGridWindowMulConst (n + 1) (m + 1) *
              Combinatorics.antidiagonalTupleGridWindow b (n + 1 + (m + 1) + 1)) :=
          mul_le_mul_of_nonneg_left hww hc_nn
      _ ≤ (fr ^ 3 * CA n * CA m) *
            (Combinatorics.antidiagonalTupleGridWindowMulConst (n + 1) (m + 1) *
              Combinatorics.antidiagonalTupleGridWindow b (l + 3)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hmono
              (Combinatorics.antidiagonalTupleGridWindowMulConst_nonneg (n + 1) (m + 1)))
            hc_nn
      _ = fr ^ 3 * CA n * CA m *
            Combinatorics.antidiagonalTupleGridWindowMulConst (n + 1) (m + 1) *
            Combinatorics.antidiagonalTupleGridWindow b (l + 3) := by ring
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm)
    (operatorFieldApplicationGdiag_nonneg (E := E) l)) ?_
  rw [← Finset.sum_mul]
  exact le_of_eq (by ring)

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma riemannianFiberNormSq_eightTerm_cascade (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (v1 v2 v3 v4 v5 v6 v7 v8 : TensorRSSpace r s I x) {Q L w : ℝ}
    (h1 : riemannianFiberNormSq (I := I) (M := M) g r s x v1 ≤ Q * w)
    (h2 : riemannianFiberNormSq (I := I) (M := M) g r s x v2 ≤ Q * w)
    (h3 : riemannianFiberNormSq (I := I) (M := M) g r s x v3 ≤ Q * w)
    (h4 : riemannianFiberNormSq (I := I) (M := M) g r s x v4 ≤ Q * w)
    (h5 : riemannianFiberNormSq (I := I) (M := M) g r s x v5 ≤ Q * w)
    (h6 : riemannianFiberNormSq (I := I) (M := M) g r s x v6 ≤ Q * w)
    (h7 : riemannianFiberNormSq (I := I) (M := M) g r s x v7 ≤ L * w)
    (h8 : riemannianFiberNormSq (I := I) (M := M) g r s x v8 ≤ L * w) :
    riemannianFiberNormSq (I := I) (M := M) g r s x
        (v1 + v2 + v3 + v4 + v5 + v6 - v7 - v8) ≤
      376 * (Q * w) + 6 * (L * w) := by
  have c12 := riemannianFiberNormSq_add_le (I := I) (M := M) g r s x v1 v2
  have c123 := riemannianFiberNormSq_add_le (I := I) (M := M) g r s x (v1 + v2) v3
  have c1234 := riemannianFiberNormSq_add_le (I := I) (M := M) g r s x (v1 + v2 + v3) v4
  have c12345 := riemannianFiberNormSq_add_le (I := I) (M := M) g r s x
    (v1 + v2 + v3 + v4) v5
  have c123456 := riemannianFiberNormSq_add_le (I := I) (M := M) g r s x
    (v1 + v2 + v3 + v4 + v5) v6
  have cm7 := riemannianFiberNormSq_sub_le (I := I) (M := M) g r s x
    (v1 + v2 + v3 + v4 + v5 + v6) v7
  have cm8 := riemannianFiberNormSq_sub_le (I := I) (M := M) g r s x
    (v1 + v2 + v3 + v4 + v5 + v6 - v7) v8
  linarith [c12, c123, c1234, c12345, c123456, cm7, cm8, h1, h2, h3, h4, h5, h6, h7, h8]

omit [SigmaCompactSpace M] in
theorem linearizedRicciConnectionDifferenceOrder0KernelField_jet_norm_sq_le_antidiagonalTupleGrid
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ l, 0 ≤ C l) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P)
          δ)
        (l : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (4 + l) x
            ((iteratedCovGrad (I := I) g₀ 2 4 l
              (linearizedRicciConnectionDifferenceOrder0KernelField (I := I) g₀ g₁)).toSection x) ≤
          C l * ∑ k ∈ Finset.range (l + 3),
            Combinatorics.antidiagonalTupleGrid
              (fun j' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j') x
                ((iteratedCovGrad (I := I) g₀ 0 2 j' P).toSection x)) k := by
  classical
  obtain ⟨CA, hCA_nn, hCA⟩ :=
    exists_riemannianFiberNormSq_iteratedCovGrad_connectionDifferenceSection_tgrid (I := I) (M := M) g₀ hδ₀
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  set CQ : ℕ → ℝ := fun l => diagonalGridGrowthFactor (E := E) l *
    ∑ n ∈ Finset.range (l + 1), ∑ m ∈ Finset.range (l + 1 - n),
      fr ^ 3 * CA n * CA m *
        Combinatorics.antidiagonalTupleGridWindowMulConst (n + 1) (m + 1) with hCQ_def
  have hCQ_nn : ∀ l, 0 ≤ CQ l := by
    intro l
    simp only [hCQ_def]
    refine mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) l) ?_
    refine Finset.sum_nonneg (fun n _ => Finset.sum_nonneg (fun m _ => ?_))
    exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hfr 3) (hCA_nn n)) (hCA_nn m))
      (Combinatorics.antidiagonalTupleGridWindowMulConst_nonneg (n + 1) (m + 1))
  set CL : ℕ → ℝ := fun l => fr * CA (l + 1) with hCL_def
  have hCL_nn : ∀ l, 0 ≤ CL l := by
    intro l
    simp only [hCL_def]
    exact mul_nonneg hfr (hCA_nn (l + 1))
  refine ⟨fun l => 376 * CQ l + 6 * CL l,
    fun l => by have := hCQ_nn l; have := hCL_nn l; linarith, ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hbound l x
  have hcomb := order0KernelField_eq_term_combination (I := I) (M := M) g₀ g₁
  set b : ℕ → ℝ := fun j' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j') x
    ((iteratedCovGrad (I := I) g₀ 0 2 j' P).toSection x) with hb_def
  have hb : ∀ j', 0 ≤ b j' :=
    fun j' => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + j') x _
  have hwin_nn : ∀ w : ℕ, 0 ≤ Combinatorics.antidiagonalTupleGridWindow b w :=
    fun w => Combinatorics.antidiagonalTupleGridWindow_nonneg b hb w
  have hA : ∀ j : ℕ, riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + j) x
      ((iteratedCovGrad (I := I) g₀ 1 2 j (connectionDifferenceSection (I := I) g₁ g₀)).toSection x) ≤
      CA j * Combinatorics.antidiagonalTupleGridWindow b (j + 2) :=
    fun j => hCA g₁ P htie hδ_le hδ0 hbound j x
  have hInner : ∀ m : ℕ, riemannianFiberNormSq (I := I) (M := M) g₀ 2 (3 + m) x
      ((iteratedCovGrad (I := I) g₀ 2 3 m
        (connectionDifferenceContrInsertionInnerField (I := I) g₀ g₁)).toSection x) ≤
      fr * CA m * Combinatorics.antidiagonalTupleGridWindow b (m + 2) := by
    intro m
    have h0 : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (3 + m) x
        ((iteratedCovGrad (I := I) g₀ 2 3 m
          (connectionDifferenceContrInsertionInnerField (I := I) g₀ g₁)).toSection x) =
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (3 + m) x
          ((iteratedCovGrad (I := I) g₀ 2 3 m
            (slotExtend (I := I) (M := M) g₀ 1 2
              (connectionDifferenceSection (I := I) g₁ g₀))).toSection x) := by
      rw [connectionDifferenceContrInsertionInnerField_eq_reindex_slotExtend (I := I) (M := M) g₀ g₁]
      exact riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq (I := I) (M := M) g₀ 2 3
        (slotExtend (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g₁ g₀))
        innerContractionSwapPerm m x
    rw [h0]
    refine le_trans (riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 1 2
      (connectionDifferenceSection (I := I) g₁ g₀) m x) ?_
    calc fr * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + m) x
            ((iteratedCovGrad (I := I) g₀ 1 2 m
              (connectionDifferenceSection (I := I) g₁ g₀)).toSection x)
        ≤ fr * (CA m * Combinatorics.antidiagonalTupleGridWindow b (m + 2)) :=
          mul_le_mul_of_nonneg_left (hA m) hfr
      _ = fr * CA m * Combinatorics.antidiagonalTupleGridWindow b (m + 2) := by ring
  have hCore34 : ∀ n : ℕ, riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + n) x
      ((iteratedCovGrad (I := I) g₀ 3 4 n
        (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)).toSection x) ≤
      fr ^ 2 * CA n * Combinatorics.antidiagonalTupleGridWindow b (n + 2) := by
    intro n
    have h0 : riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + n) x
        ((iteratedCovGrad (I := I) g₀ 3 4 n
          (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)).toSection x) =
        riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + n) x
          ((iteratedCovGrad (I := I) g₀ 3 4 n
            (slotExtend (I := I) (M := M) g₀ 2 3
              (slotExtend (I := I) (M := M) g₀ 1 2
                (connectionDifferenceSection (I := I) g₁ g₀)))).toSection x) := by
      rw [connectionDifferenceContravariantInsertionField_eq_reindex_slotExtend_two (I := I) (M := M) g₀ g₁]
      exact riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq (I := I) (M := M) g₀ 3 4
        (slotExtend (I := I) (M := M) g₀ 2 3
          (slotExtend (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g₁ g₀)))
        connectionDifferenceContrInsertionReindexPerm n x
    rw [h0]
    refine le_trans (riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 2 3
      (slotExtend (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g₁ g₀)) n x) ?_
    have h2 := riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 1 2
      (connectionDifferenceSection (I := I) g₁ g₀) n x
    calc fr * riemannianFiberNormSq (I := I) (M := M) g₀ 2 (3 + n) x
            ((iteratedCovGrad (I := I) g₀ 2 3 n
              (slotExtend (I := I) (M := M) g₀ 1 2
                (connectionDifferenceSection (I := I) g₁ g₀))).toSection x)
        ≤ fr * (fr * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + n) x
            ((iteratedCovGrad (I := I) g₀ 1 2 n
              (connectionDifferenceSection (I := I) g₁ g₀)).toSection x)) :=
          mul_le_mul_of_nonneg_left h2 hfr
      _ ≤ fr * (fr * (CA n * Combinatorics.antidiagonalTupleGridWindow b (n + 2))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hA n) hfr) hfr
      _ = fr ^ 2 * CA n * Combinatorics.antidiagonalTupleGridWindow b (n + 2) := by ring
  have hGrad : ∀ q : ℕ, riemannianFiberNormSq (I := I) (M := M) g₀ 2 (4 + q) x
      ((iteratedCovGrad (I := I) g₀ 2 4 q
        (connectionDifferenceGradContrInsertionField (I := I) g₀ g₁)).toSection x) ≤
      CL q * Combinatorics.antidiagonalTupleGridWindow b (q + 3) := by
    intro q
    have h0 : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (4 + q) x
        ((iteratedCovGrad (I := I) g₀ 2 4 q
          (connectionDifferenceGradContrInsertionField (I := I) g₀ g₁)).toSection x) =
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (4 + q) x
          ((iteratedCovGrad (I := I) g₀ 2 4 q
            (slotExtend (I := I) (M := M) g₀ 1 3
              (covGrad (I := I) (M := M) g₀ 1 2
                (connectionDifferenceSection (I := I) g₁ g₀)))).toSection x) := by
      rw [connectionDifferenceGradContrInsertionField_eq_reindex_slotExtend (I := I) (M := M) g₀ g₁]
      exact riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq (I := I) (M := M) g₀ 2 4
        (slotExtend (I := I) (M := M) g₀ 1 3
          (covGrad (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g₁ g₀)))
        innerContractionSwapPerm q x
    rw [h0]
    refine le_trans (riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 1 3
      (covGrad (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g₁ g₀)) q x) ?_
    have hcomm : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + q) x
        ((iteratedCovGrad (I := I) g₀ 1 3 q
          (covGrad (I := I) (M := M) g₀ 1 2
            (connectionDifferenceSection (I := I) g₁ g₀))).toSection x) =
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + (q + 1)) x
          ((iteratedCovGrad (I := I) g₀ 1 2 (q + 1)
            (connectionDifferenceSection (I := I) g₁ g₀)).toSection x) :=
      riemannianFiberNormSq_iteratedCovGrad_covGrad_comm_rs (I := I) (M := M) g₀ 1 2 q
        (connectionDifferenceSection (I := I) g₁ g₀) x
    rw [hcomm]
    refine le_trans (mul_le_mul_of_nonneg_left (hA (q + 1)) hfr) ?_
    rw [hCL_def]
    exact le_of_eq (by ring)
  have hMidBound : ∀ (ρ : Equiv.Perm (Fin 3)) (m : ℕ),
      riemannianFiberNormSq (I := I) (M := M) g₀ 2 (3 + m) x
        ((iteratedCovGrad (I := I) g₀ 2 3 m
          (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 3 (slotPermCc0 (I := I) (M := M) g₀ ρ)
            (connectionDifferenceContrInsertionInnerField (I := I) g₀ g₁))).toSection x) ≤
      fr * CA m * Combinatorics.antidiagonalTupleGridWindow b (m + 2) := by
    intro ρ m
    rw [termOuter23_riemannianFiberNormSq_eq (I := I) (M := M) g₀ ρ
      (connectionDifferenceContrInsertionInnerField (I := I) g₀ g₁) m x]
    exact hInner m
  have hQuadPerm : ∀ (ρ : Equiv.Perm (Fin 3)),
      riemannianFiberNormSq (I := I) (M := M) g₀ 2 (4 + l) x
        ((iteratedCovGrad (I := I) g₀ 2 4 l
          (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 4
            (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)
            (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 3 (slotPermCc0 (I := I) (M := M) g₀ ρ)
              (connectionDifferenceContrInsertionInnerField (I := I) g₀ g₁)))).toSection x) ≤
      CQ l * Combinatorics.antidiagonalTupleGridWindow b (l + 3) := by
    intro ρ
    rw [hCQ_def]
    exact quadTerm_riemannianFiberNormSq_windowGrid_le (I := I) (M := M) g₀ b hb
      (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)
      (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 3 (slotPermCc0 (I := I) (M := M) g₀ ρ)
        (connectionDifferenceContrInsertionInnerField (I := I) g₀ g₁))
      CA hCA_nn hfr l x (fun n _ => hCore34 n) (fun m _ => hMidBound ρ m)
  have hQuadPlain : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (4 + l) x
      ((iteratedCovGrad (I := I) g₀ 2 4 l
        (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 4 (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)
          (connectionDifferenceContrInsertionInnerField (I := I) g₀ g₁))).toSection x) ≤
      CQ l * Combinatorics.antidiagonalTupleGridWindow b (l + 3) := by
    rw [hCQ_def]
    exact quadTerm_riemannianFiberNormSq_windowGrid_le (I := I) (M := M) g₀ b hb
      (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)
      (connectionDifferenceContrInsertionInnerField (I := I) g₀ g₁)
      CA hCA_nn hfr l x (fun n _ => hCore34 n) (fun m _ => hInner m)
  have hB1 : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (4 + l) x
      ((iteratedCovGrad (I := I) g₀ 2 4 l
        (ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 4
          (slotPermCc0 (I := I) (M := M) g₀ kOut0Perm3201)
          (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 4
            (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)
            (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 3
              (slotPermCc0 (I := I) (M := M) g₀ kMid0Perm102)
              (connectionDifferenceContrInsertionInnerField (I := I) g₀ g₁))))).toSection x) ≤
      CQ l * Combinatorics.antidiagonalTupleGridWindow b (l + 3) := by
    rw [termOuter24_riemannianFiberNormSq_eq (I := I) (M := M) g₀ kOut0Perm3201 _ l x]
    exact hQuadPerm kMid0Perm102
  have hB2 : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (4 + l) x
      ((iteratedCovGrad (I := I) g₀ 2 4 l
        (reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 4
          (ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 4
            (slotPermCc0 (I := I) (M := M) g₀ kOut0Perm2301)
            (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 4
              (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)
              (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 3
                (slotPermCc0 (I := I) (M := M) g₀ kMid0Perm102)
                (connectionDifferenceContrInsertionInnerField (I := I) g₀ g₁))))
          innerContractionSwapPerm)).toSection x) ≤
      CQ l * Combinatorics.antidiagonalTupleGridWindow b (l + 3) := by
    rw [riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq (I := I) (M := M) g₀ 2 4 _
      innerContractionSwapPerm l x]
    rw [termOuter24_riemannianFiberNormSq_eq (I := I) (M := M) g₀ kOut0Perm2301 _ l x]
    exact hQuadPerm kMid0Perm102
  have hB3 : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (4 + l) x
      ((iteratedCovGrad (I := I) g₀ 2 4 l
        (ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 4
          (slotPermCc0 (I := I) (M := M) g₀ kOut0Perm3102)
          (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 4
            (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)
            (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 3
              (slotPermCc0 (I := I) (M := M) g₀ kMid0Perm120)
              (connectionDifferenceContrInsertionInnerField (I := I) g₀ g₁))))).toSection x) ≤
      CQ l * Combinatorics.antidiagonalTupleGridWindow b (l + 3) := by
    rw [termOuter24_riemannianFiberNormSq_eq (I := I) (M := M) g₀ kOut0Perm3102 _ l x]
    exact hQuadPerm kMid0Perm120
  have hB4 : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (4 + l) x
      ((iteratedCovGrad (I := I) g₀ 2 4 l
        (reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 4
          (ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 4
            (slotPermCc0 (I := I) (M := M) g₀ kOut0Perm1302)
            (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 4
              (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)
              (connectionDifferenceContrInsertionInnerField (I := I) g₀ g₁)))
          innerContractionSwapPerm)).toSection x) ≤
      CQ l * Combinatorics.antidiagonalTupleGridWindow b (l + 3) := by
    rw [riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq (I := I) (M := M) g₀ 2 4 _
      innerContractionSwapPerm l x]
    rw [termOuter24_riemannianFiberNormSq_eq (I := I) (M := M) g₀ kOut0Perm1302 _ l x]
    exact hQuadPlain
  have hB5 : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (4 + l) x
      ((iteratedCovGrad (I := I) g₀ 2 4 l
        (ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 4
          (slotPermCc0 (I := I) (M := M) g₀ kOut0Perm1203)
          (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 4
            (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)
            (connectionDifferenceContrInsertionInnerField (I := I) g₀ g₁)))).toSection x) ≤
      CQ l * Combinatorics.antidiagonalTupleGridWindow b (l + 3) := by
    rw [termOuter24_riemannianFiberNormSq_eq (I := I) (M := M) g₀ kOut0Perm1203 _ l x]
    exact hQuadPlain
  have hB6 : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (4 + l) x
      ((iteratedCovGrad (I := I) g₀ 2 4 l
        (reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 4
          (ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 4
            (slotPermCc0 (I := I) (M := M) g₀ kOut0Perm2103)
            (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 4
              (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)
              (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 3
                (slotPermCc0 (I := I) (M := M) g₀ kMid0Perm120)
                (connectionDifferenceContrInsertionInnerField (I := I) g₀ g₁))))
          innerContractionSwapPerm)).toSection x) ≤
      CQ l * Combinatorics.antidiagonalTupleGridWindow b (l + 3) := by
    rw [riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq (I := I) (M := M) g₀ 2 4 _
      innerContractionSwapPerm l x]
    rw [termOuter24_riemannianFiberNormSq_eq (I := I) (M := M) g₀ kOut0Perm2103 _ l x]
    exact hQuadPerm kMid0Perm120
  have hB7 : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (4 + l) x
      ((iteratedCovGrad (I := I) g₀ 2 4 l
        (ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 4
          (slotPermCc0 (I := I) (M := M) g₀ kOut0Perm3012)
          (connectionDifferenceGradContrInsertionField (I := I) g₀ g₁))).toSection x) ≤
      CL l * Combinatorics.antidiagonalTupleGridWindow b (l + 3) := by
    rw [termOuter24_riemannianFiberNormSq_eq (I := I) (M := M) g₀ kOut0Perm3012 _ l x]
    exact hGrad l
  have hB8 : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (4 + l) x
      ((iteratedCovGrad (I := I) g₀ 2 4 l
        (reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 4
          (ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 4
            (slotPermCc0 (I := I) (M := M) g₀ kOut0Perm2013)
            (connectionDifferenceGradContrInsertionField (I := I) g₀ g₁))
          innerContractionSwapPerm)).toSection x) ≤
      CL l * Combinatorics.antidiagonalTupleGridWindow b (l + 3) := by
    rw [riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq (I := I) (M := M) g₀ 2 4 _
      innerContractionSwapPerm l x]
    rw [termOuter24_riemannianFiberNormSq_eq (I := I) (M := M) g₀ kOut0Perm2013 _ l x]
    exact hGrad l
  have hsec : (iteratedCovGrad (I := I) g₀ 2 4 l
      (linearizedRicciConnectionDifferenceOrder0KernelField (I := I) g₀ g₁)).toSection x =
      ((((((iteratedCovGrad (I := I) g₀ 2 4 l
        (ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 4
          (slotPermCc0 (I := I) (M := M) g₀ kOut0Perm3201)
          (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 4
            (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)
            (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 3
              (slotPermCc0 (I := I) (M := M) g₀ kMid0Perm102)
              (connectionDifferenceContrInsertionInnerField (I := I) g₀ g₁))))).toSection x
      + (iteratedCovGrad (I := I) g₀ 2 4 l
        (reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 4
          (ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 4
            (slotPermCc0 (I := I) (M := M) g₀ kOut0Perm2301)
            (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 4
              (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)
              (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 3
                (slotPermCc0 (I := I) (M := M) g₀ kMid0Perm102)
                (connectionDifferenceContrInsertionInnerField (I := I) g₀ g₁))))
          innerContractionSwapPerm)).toSection x)
      + (iteratedCovGrad (I := I) g₀ 2 4 l
        (ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 4
          (slotPermCc0 (I := I) (M := M) g₀ kOut0Perm3102)
          (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 4
            (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)
            (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 3
              (slotPermCc0 (I := I) (M := M) g₀ kMid0Perm120)
              (connectionDifferenceContrInsertionInnerField (I := I) g₀ g₁))))).toSection x)
      + (iteratedCovGrad (I := I) g₀ 2 4 l
        (reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 4
          (ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 4
            (slotPermCc0 (I := I) (M := M) g₀ kOut0Perm1302)
            (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 4
              (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)
              (connectionDifferenceContrInsertionInnerField (I := I) g₀ g₁)))
          innerContractionSwapPerm)).toSection x)
      + (iteratedCovGrad (I := I) g₀ 2 4 l
        (ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 4
          (slotPermCc0 (I := I) (M := M) g₀ kOut0Perm1203)
          (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 4
            (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)
            (connectionDifferenceContrInsertionInnerField (I := I) g₀ g₁)))).toSection x)
      + (iteratedCovGrad (I := I) g₀ 2 4 l
        (reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 4
          (ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 4
            (slotPermCc0 (I := I) (M := M) g₀ kOut0Perm2103)
            (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 4
              (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)
              (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 3
                (slotPermCc0 (I := I) (M := M) g₀ kMid0Perm120)
                (connectionDifferenceContrInsertionInnerField (I := I) g₀ g₁))))
          innerContractionSwapPerm)).toSection x)
      - (iteratedCovGrad (I := I) g₀ 2 4 l
        (ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 4
          (slotPermCc0 (I := I) (M := M) g₀ kOut0Perm3012)
          (connectionDifferenceGradContrInsertionField (I := I) g₀ g₁))).toSection x
      - (iteratedCovGrad (I := I) g₀ 2 4 l
        (reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 4
          (ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 4
            (slotPermCc0 (I := I) (M := M) g₀ kOut0Perm2013)
            (connectionDifferenceGradContrInsertionField (I := I) g₀ g₁))
          innerContractionSwapPerm)).toSection x := by
    rw [hcomb, iteratedCovGrad_sub, iteratedCovGrad_sub, iteratedCovGrad_add,
      iteratedCovGrad_add, iteratedCovGrad_add, iteratedCovGrad_add, iteratedCovGrad_add]
    rfl
  rw [hsec]
  have hgoal : (376 * CQ l + 6 * CL l) *
      (∑ k ∈ Finset.range (l + 3),
        Combinatorics.antidiagonalTupleGrid b k) =
      376 * (CQ l * Combinatorics.antidiagonalTupleGridWindow b (l + 3)) +
        6 * (CL l * Combinatorics.antidiagonalTupleGridWindow b (l + 3)) := by
    rw [show (∑ k ∈ Finset.range (l + 3), Combinatorics.antidiagonalTupleGrid b k) =
        Combinatorics.antidiagonalTupleGridWindow b (l + 3) from rfl]
    ring
  rw [hgoal]
  exact riemannianFiberNormSq_eightTerm_cascade (I := I) (M := M) g₀ 2 (4 + l) x
    _ _ _ _ _ _ _ _ hB1 hB2 hB3 hB4 hB5 hB6 hB7 hB8

theorem riemannianFiberNormSq_iteratedCovGrad_ricciCometricFourTraceCastG0_diagonalProductGrid_le
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P)
          δ)
        (n : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + n) x
            ((iteratedCovGrad (I := I) g₀ 4 2 n
              (ricciCometricFourTraceCastG0 (I := I) g₀ g₁)).toSection x) ≤
          C n * ∑ k ∈ Finset.range (n + 1),
            Combinatorics.antidiagonalTupleGrid
              (fun j' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j') x
                ((iteratedCovGrad (I := I) g₀ 0 2 j' P).toSection x)) k := by
  classical
  obtain ⟨Cb, hCb_nn, hCb⟩ :=
    exists_metricComparisonDifferenceEndomorphismField_covariant_jet_bound
      (I := I) (M := M) g₀ hδ₀
  have hSΦ_ex : ∀ q : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + q) x
        ((iteratedCovGrad (I := I) g₀ 4 2 q
          (cometricDoubleTraceField (I := I) g₀ 2)).toSection x) ≤ K :=
    fun q => exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g₀ 4 (2 + q)
      (iteratedCovGrad (I := I) g₀ 4 2 q (cometricDoubleTraceField (I := I) g₀ 2))
  choose SΦ hSΦ_nn hSΦ using hSΦ_ex
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  set CD : ℕ → ℝ := fun n => diagonalGridGrowthFactor (E := E) n *
    (∑ a ∈ Finset.range (n + 1), SΦ a) *
      (fr ^ 3 * ∑ q ∈ Finset.range (n + 1), Cb q) with hCD_def
  have hCD_nn : ∀ n, 0 ≤ CD n := by
    intro n
    simp only [hCD_def]
    exact mul_nonneg (mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) n)
      (Finset.sum_nonneg (fun a _ => hSΦ_nn a)))
      (mul_nonneg (pow_nonneg hfr 3) (Finset.sum_nonneg (fun q _ => hCb_nn q)))
  refine ⟨fun n => 6 * (2 * SΦ n + 2 * CD n),
    fun n => by have := hSΦ_nn n; have := hCD_nn n; linarith, ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hbound n x
  set b : ℕ → ℝ := fun j' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j') x
    ((iteratedCovGrad (I := I) g₀ 0 2 j' P).toSection x) with hb_def
  have hb : ∀ j', 0 ≤ b j' :=
    fun j' => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + j') x _
  have hone : (1 : ℝ) ≤ Combinatorics.antidiagonalTupleGridWindow b (n + 1) :=
    Combinatorics.one_le_antidiagonalTupleGridWindow b hb (by omega)
  have hwin_nn : 0 ≤ Combinatorics.antidiagonalTupleGridWindow b (n + 1) :=
    Combinatorics.antidiagonalTupleGridWindow_nonneg b hb (n + 1)
  have hWgrid : ∀ q : ℕ, riemannianFiberNormSq (I := I) (M := M) g₀ 4 (4 + q) x
      ((iteratedCovGrad (I := I) g₀ 4 4 q
        (endoSlotZeroCcTensor (I := I) (M := M) g₀ 3
          (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))).toSection x) ≤
      fr ^ 3 * Cb q * Combinatorics.antidiagonalTupleGrid b q := by
    intro q
    refine le_trans (riemannianFiberNormSq_iteratedCovGrad_slotInsertEndoCc_le_endo (I := I) g₀ 3
      (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁) q x) ?_
    have h2 := hCb g₁ P htie hδ_le hδ0 hbound q x
    calc fr ^ 3 * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + q) x
            ((iteratedCovGrad (I := I) g₀ 1 1 q
              (endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
                (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))).toSection x)
        ≤ fr ^ 3 * (Cb q * Combinatorics.antidiagonalTupleGrid b q) :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg hfr 3)
      _ = fr ^ 3 * Cb q * Combinatorics.antidiagonalTupleGrid b q := by ring
  have hD : riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + n) x
      ((iteratedCovGrad (I := I) g₀ 4 2 n
        (ccOperatorFieldComp (I := I) (M := M) g₀ 4 4 2 (cometricDoubleTraceField (I := I) g₀ 2)
          (endoSlotZeroCcTensor (I := I) (M := M) g₀ 3
            (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)))).toSection x) ≤
      CD n * Combinatorics.antidiagonalTupleGridWindow b (n + 1) := by
    refine le_trans
      (riemannianFiberNormSq_iteratedCovGrad_ccTensorCompose_diagonalProductGrid_leftFactor_le
      (I := I) (M := M) g₀ n 4 4 2 (cometricDoubleTraceField (I := I) g₀ 2)
      (endoSlotZeroCcTensor (I := I) (M := M) g₀ 3
        (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)) x) ?_
    have hterm : ∀ a ∈ Finset.range (n + 1),
        riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + a) x
            ((iteratedCovGrad (I := I) g₀ 4 2 a
              (cometricDoubleTraceField (I := I) g₀ 2)).toSection x) *
          ∑ q ∈ Finset.range (n + 1 - a),
            riemannianFiberNormSq (I := I) (M := M) g₀ 4 (4 + q) x
              ((iteratedCovGrad (I := I) g₀ 4 4 q
                (endoSlotZeroCcTensor (I := I) (M := M) g₀ 3
                  (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))).toSection x) ≤
        SΦ a * ((fr ^ 3 * ∑ q ∈ Finset.range (n + 1), Cb q) *
          Combinatorics.antidiagonalTupleGridWindow b (n + 1)) := by
      intro a ha
      rw [Finset.mem_range] at ha
      have hsum : (∑ q ∈ Finset.range (n + 1 - a),
          riemannianFiberNormSq (I := I) (M := M) g₀ 4 (4 + q) x
            ((iteratedCovGrad (I := I) g₀ 4 4 q
              (endoSlotZeroCcTensor (I := I) (M := M) g₀ 3
                (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))).toSection x)) ≤
          (fr ^ 3 * ∑ q ∈ Finset.range (n + 1), Cb q) *
            Combinatorics.antidiagonalTupleGridWindow b (n + 1) := by
        have h1 : (∑ q ∈ Finset.range (n + 1 - a),
            riemannianFiberNormSq (I := I) (M := M) g₀ 4 (4 + q) x
              ((iteratedCovGrad (I := I) g₀ 4 4 q
                (endoSlotZeroCcTensor (I := I) (M := M) g₀ 3
                  (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))).toSection x)) ≤
            ∑ q ∈ Finset.range (n + 1 - a),
              fr ^ 3 * Cb q * Combinatorics.antidiagonalTupleGridWindow b (n + 1) := by
          refine Finset.sum_le_sum (fun q hq => ?_)
          rw [Finset.mem_range] at hq
          refine le_trans (hWgrid q) ?_
          refine mul_le_mul_of_nonneg_left ?_
            (mul_nonneg (pow_nonneg hfr 3) (hCb_nn q))
          exact Combinatorics.antidiagonalTupleGrid_le_window b hb (by omega)
        refine le_trans h1 ?_
        rw [← Finset.sum_mul, Finset.mul_sum]
        refine mul_le_mul_of_nonneg_right ?_ hwin_nn
        refine Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.mpr (by omega)) ?_
        intro q _ _
        exact mul_nonneg (pow_nonneg hfr 3) (hCb_nn q)
      refine mul_le_mul (hSΦ a x) hsum
        (Finset.sum_nonneg (fun q _ =>
          riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 4 (4 + q) x _))
        (hSΦ_nn a)
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm)
      (operatorFieldApplicationGdiag_nonneg (E := E) n)) ?_
    rw [← Finset.sum_mul, hCD_def]
    exact le_of_eq (by ring)
  have hpure : riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + n) x
      ((iteratedCovGrad (I := I) g₀ 4 2 n
        (cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁)).toSection x) ≤
      (2 * SΦ n + 2 * CD n) * Combinatorics.antidiagonalTupleGridWindow b (n + 1) := by
    have hxid : (iteratedCovGrad (I := I) g₀ 4 2 n
        (cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁)).toSection x =
        (iteratedCovGrad (I := I) g₀ 4 2 n
          (cometricDoubleTraceField (I := I) g₀ 2)).toSection x +
        (iteratedCovGrad (I := I) g₀ 4 2 n
          (ccOperatorFieldComp (I := I) (M := M) g₀ 4 4 2 (cometricDoubleTraceField (I := I) g₀ 2)
            (endoSlotZeroCcTensor (I := I) (M := M) g₀ 3
              (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)))).toSection x := by
      rw [cometricDoubleTraceCoefficient_eq_doubleTrace_add_ccOperatorFieldComp (I := I) g₀ g₁,
        iteratedCovGrad_add, SmoothCcTensor.toSection_add, ContMDiffSection.coe_add,
        Pi.add_apply]
    rw [hxid]
    refine le_trans (riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 4 (2 + n) x _ _) ?_
    have hΦw : riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + n) x
        ((iteratedCovGrad (I := I) g₀ 4 2 n
          (cometricDoubleTraceField (I := I) g₀ 2)).toSection x) ≤
        SΦ n * Combinatorics.antidiagonalTupleGridWindow b (n + 1) := by
      refine le_trans (hSΦ n x) ?_
      exact le_mul_of_one_le_right (hSΦ_nn n) hone
    have hDw := hD
    nlinarith only [hΦw, hDw, hwin_nn, hSΦ_nn n, hCD_nn n]
  have hR1 : riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + n) x
      ((iteratedCovGrad (I := I) g₀ 4 2 n
        (reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2
          (cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁)
          fourTraceCyclePerm123)).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + n) x
        ((iteratedCovGrad (I := I) g₀ 4 2 n
          (cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁)).toSection x) :=
    riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq (I := I) (M := M) g₀ 4 2
      (cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁) fourTraceCyclePerm123 n x
  have hR2 : riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + n) x
      ((iteratedCovGrad (I := I) g₀ 4 2 n
        (reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2
          (cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁)
          fourTraceSwap13Perm)).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + n) x
        ((iteratedCovGrad (I := I) g₀ 4 2 n
          (cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁)).toSection x) :=
    riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq (I := I) (M := M) g₀ 4 2
      (cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁) fourTraceSwap13Perm n x
  have hR3 : riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + n) x
      ((iteratedCovGrad (I := I) g₀ 4 2 n
        (reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2
          (cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁)
          fourTraceDoubleTranspositionPerm)).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + n) x
        ((iteratedCovGrad (I := I) g₀ 4 2 n
          (cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁)).toSection x) :=
    riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq (I := I) (M := M) g₀ 4 2
      (cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁) fourTraceDoubleTranspositionPerm n x
  have hsec : (iteratedCovGrad (I := I) g₀ 4 2 n
      (ricciCometricFourTraceCastG0 (I := I) g₀ g₁)).toSection x =
      ((1 : ℝ) / 2) •
        ((iteratedCovGrad (I := I) g₀ 4 2 n
          (reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2
            (cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁)
            fourTraceCyclePerm123)).toSection x
        + (iteratedCovGrad (I := I) g₀ 4 2 n
          (reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2
            (cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁)
            fourTraceSwap13Perm)).toSection x
        - (iteratedCovGrad (I := I) g₀ 4 2 n
          (cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁)).toSection x
        - (iteratedCovGrad (I := I) g₀ 4 2 n
          (reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2
            (cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁)
            fourTraceDoubleTranspositionPerm)).toSection x) := by
    rw [ricciCometricFourTraceCastG0_eq_reindex_combination (I := I) g₀ g₁,
      o0IteratedCovGrad_smul, iteratedCovGrad_sub, iteratedCovGrad_sub, iteratedCovGrad_add,
      SmoothCcTensor.toSection_smul, ContMDiffSection.coe_smul, Pi.smul_apply,
      SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply,
      SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply,
      SmoothCcTensor.toSection_add, ContMDiffSection.coe_add, Pi.add_apply]
  rw [hsec, o0RiemannianFiberNormSq_smul (I := I) (M := M) g₀ 4 (2 + n) x]
  have c12 := riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 4 (2 + n) x
    ((iteratedCovGrad (I := I) g₀ 4 2 n
      (reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2
        (cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁)
        fourTraceCyclePerm123)).toSection x)
    ((iteratedCovGrad (I := I) g₀ 4 2 n
      (reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2
        (cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁)
        fourTraceSwap13Perm)).toSection x)
  have c3 := riemannianFiberNormSq_sub_le (I := I) (M := M) g₀ 4 (2 + n) x
    ((iteratedCovGrad (I := I) g₀ 4 2 n
      (reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2
        (cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁)
        fourTraceCyclePerm123)).toSection x
    + (iteratedCovGrad (I := I) g₀ 4 2 n
      (reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2
        (cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁)
        fourTraceSwap13Perm)).toSection x)
    ((iteratedCovGrad (I := I) g₀ 4 2 n
      (cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁)).toSection x)
  have c4 := riemannianFiberNormSq_sub_le (I := I) (M := M) g₀ 4 (2 + n) x
    ((iteratedCovGrad (I := I) g₀ 4 2 n
      (reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2
        (cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁)
        fourTraceCyclePerm123)).toSection x
    + (iteratedCovGrad (I := I) g₀ 4 2 n
      (reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2
        (cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁)
        fourTraceSwap13Perm)).toSection x
    - (iteratedCovGrad (I := I) g₀ 4 2 n
      (cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁)).toSection x)
    ((iteratedCovGrad (I := I) g₀ 4 2 n
      (reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2
        (cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁)
        fourTraceDoubleTranspositionPerm)).toSection x)
  rw [hR1, hR2] at c12
  rw [hR3] at c4
  have hgoal : 6 * (2 * SΦ n + 2 * CD n) *
      (∑ k ∈ Finset.range (n + 1), Combinatorics.antidiagonalTupleGrid b k) =
      6 * ((2 * SΦ n + 2 * CD n) *
        Combinatorics.antidiagonalTupleGridWindow b (n + 1)) := by
    rw [show (∑ k ∈ Finset.range (n + 1), Combinatorics.antidiagonalTupleGrid b k) =
        Combinatorics.antidiagonalTupleGridWindow b (n + 1) from rfl]
    ring
  rw [hgoal]
  have hpn := riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 4 (2 + n) x
    ((iteratedCovGrad (I := I) g₀ 4 2 n
      (cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁)).toSection x)
  nlinarith only [c12, c3, c4, hpure, hpn]

omit [SigmaCompactSpace M] in
theorem ricci0_ker_grid_uniform {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ l, 0 ≤ C l) ∧
      ∀ (g₀ g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (l : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (4 + l) x
            ((iteratedCovGrad (I := I) g₀ 2 4 l
              (linearizedRicciConnectionDifferenceOrder0KernelField (I := I) g₀ g₁)).toSection x) ≤
          C l * ∑ k ∈ Finset.range (l + 3),
            Combinatorics.antidiagonalTupleGrid
              (fun j' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j') x
                ((iteratedCovGrad (I := I) g₀ 0 2 j' P).toSection x)) k := by
  classical
  obtain ⟨CA, hCA_nn, hCA⟩ :=
    connectionDifference_grid_uniform (I := I) (M := M) hδ₀
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  set CQ : ℕ → ℝ := fun l => operatorFieldApplicationGdiag (E := E) l *
    ∑ n ∈ Finset.range (l + 1), ∑ m ∈ Finset.range (l + 1 - n),
      fr ^ 3 * CA n * CA m *
        Combinatorics.antidiagonalTupleGridWindowMulConst (n + 1) (m + 1) with hCQ_def
  have hCQ_nn : ∀ l, 0 ≤ CQ l := by
    intro l
    simp only [hCQ_def]
    refine mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) l) ?_
    refine Finset.sum_nonneg (fun n _ => Finset.sum_nonneg (fun m _ => ?_))
    exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hfr 3) (hCA_nn n)) (hCA_nn m))
      (Combinatorics.antidiagonalTupleGridWindowMulConst_nonneg (n + 1) (m + 1))
  set CL : ℕ → ℝ := fun l => fr * CA (l + 1) with hCL_def
  have hCL_nn : ∀ l, 0 ≤ CL l := by
    intro l
    simp only [hCL_def]
    exact mul_nonneg hfr (hCA_nn (l + 1))
  refine ⟨fun l => 376 * CQ l + 6 * CL l,
    fun l => by have := hCQ_nn l; have := hCL_nn l; linarith, ?_⟩
  intro g₀ g₁ P htie δ hδ_le hδ0 hbound l x
  have hcomb := order0KernelField_eq_term_combination (I := I) (M := M) g₀ g₁
  set b : ℕ → ℝ := fun j' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j') x
    ((iteratedCovGrad (I := I) g₀ 0 2 j' P).toSection x) with hb_def
  have hb : ∀ j', 0 ≤ b j' :=
    fun j' => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + j') x _
  have hwin_nn : ∀ w : ℕ, 0 ≤ Combinatorics.antidiagonalTupleGridWindow b w :=
    fun w => Combinatorics.antidiagonalTupleGridWindow_nonneg b hb w
  have hA : ∀ j : ℕ, riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + j) x
      ((iteratedCovGrad (I := I) g₀ 1 2 j (connectionDifferenceSection (I := I) g₁ g₀)).toSection x) ≤
      CA j * Combinatorics.antidiagonalTupleGridWindow b (j + 2) :=
    fun j => hCA g₀ g₁ P htie hδ_le hδ0 hbound j x
  have hInner : ∀ m : ℕ, riemannianFiberNormSq (I := I) (M := M) g₀ 2 (3 + m) x
      ((iteratedCovGrad (I := I) g₀ 2 3 m
        (connectionDifferenceContrInsertionInnerField (I := I) g₀ g₁)).toSection x) ≤
      fr * CA m * Combinatorics.antidiagonalTupleGridWindow b (m + 2) := by
    intro m
    have h0 : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (3 + m) x
        ((iteratedCovGrad (I := I) g₀ 2 3 m
          (connectionDifferenceContrInsertionInnerField (I := I) g₀ g₁)).toSection x) =
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (3 + m) x
          ((iteratedCovGrad (I := I) g₀ 2 3 m
            (slotExtend (I := I) (M := M) g₀ 1 2
              (connectionDifferenceSection (I := I) g₁ g₀))).toSection x) := by
      rw [connectionDifferenceContrInsertionInnerField_eq_reindex_slotExtend (I := I) (M := M) g₀ g₁]
      exact riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq (I := I) (M := M) g₀ 2 3
        (slotExtend (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g₁ g₀))
        innerCoreInPerm10 m x
    rw [h0]
    refine le_trans (riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 1 2
      (connectionDifferenceSection (I := I) g₁ g₀) m x) ?_
    calc fr * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + m) x
            ((iteratedCovGrad (I := I) g₀ 1 2 m
              (connectionDifferenceSection (I := I) g₁ g₀)).toSection x)
        ≤ fr * (CA m * Combinatorics.antidiagonalTupleGridWindow b (m + 2)) :=
          mul_le_mul_of_nonneg_left (hA m) hfr
      _ = fr * CA m * Combinatorics.antidiagonalTupleGridWindow b (m + 2) := by ring
  have hCore34 : ∀ n : ℕ, riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + n) x
      ((iteratedCovGrad (I := I) g₀ 3 4 n
        (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)).toSection x) ≤
      fr ^ 2 * CA n * Combinatorics.antidiagonalTupleGridWindow b (n + 2) := by
    intro n
    have h0 : riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + n) x
        ((iteratedCovGrad (I := I) g₀ 3 4 n
          (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)).toSection x) =
        riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + n) x
          ((iteratedCovGrad (I := I) g₀ 3 4 n
            (slotExtend (I := I) (M := M) g₀ 2 3
              (slotExtend (I := I) (M := M) g₀ 1 2
                (connectionDifferenceSection (I := I) g₁ g₀)))).toSection x) := by
      rw [connectionDifferenceContravariantInsertionField_eq_reindex_slotExtend_two (I := I) (M := M) g₀ g₁]
      exact riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq (I := I) (M := M) g₀ 3 4
        (slotExtend (I := I) (M := M) g₀ 2 3
          (slotExtend (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g₁ g₀)))
        coreInPerm201 n x
    rw [h0]
    refine le_trans (riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 2 3
      (slotExtend (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g₁ g₀)) n x) ?_
    have h2 := riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 1 2
      (connectionDifferenceSection (I := I) g₁ g₀) n x
    calc fr * riemannianFiberNormSq (I := I) (M := M) g₀ 2 (3 + n) x
            ((iteratedCovGrad (I := I) g₀ 2 3 n
              (slotExtend (I := I) (M := M) g₀ 1 2
                (connectionDifferenceSection (I := I) g₁ g₀))).toSection x)
        ≤ fr * (fr * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + n) x
            ((iteratedCovGrad (I := I) g₀ 1 2 n
              (connectionDifferenceSection (I := I) g₁ g₀)).toSection x)) :=
          mul_le_mul_of_nonneg_left h2 hfr
      _ ≤ fr * (fr * (CA n * Combinatorics.antidiagonalTupleGridWindow b (n + 2))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hA n) hfr) hfr
      _ = fr ^ 2 * CA n * Combinatorics.antidiagonalTupleGridWindow b (n + 2) := by ring
  have hGrad : ∀ q : ℕ, riemannianFiberNormSq (I := I) (M := M) g₀ 2 (4 + q) x
      ((iteratedCovGrad (I := I) g₀ 2 4 q
        (connectionDifferenceGradContrInsertionField (I := I) g₀ g₁)).toSection x) ≤
      CL q * Combinatorics.antidiagonalTupleGridWindow b (q + 3) := by
    intro q
    have h0 : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (4 + q) x
        ((iteratedCovGrad (I := I) g₀ 2 4 q
          (connectionDifferenceGradContrInsertionField (I := I) g₀ g₁)).toSection x) =
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (4 + q) x
          ((iteratedCovGrad (I := I) g₀ 2 4 q
            (slotExtend (I := I) (M := M) g₀ 1 3
              (covGrad (I := I) (M := M) g₀ 1 2
                (connectionDifferenceSection (I := I) g₁ g₀)))).toSection x) := by
      rw [connectionDifferenceGradContrInsertionField_eq_reindex_slotExtend (I := I) (M := M) g₀ g₁]
      exact riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq (I := I) (M := M) g₀ 2 4
        (slotExtend (I := I) (M := M) g₀ 1 3
          (covGrad (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g₁ g₀)))
        innerCoreInPerm10 q x
    rw [h0]
    refine le_trans (riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 1 3
      (covGrad (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g₁ g₀)) q x) ?_
    have hcomm : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + q) x
        ((iteratedCovGrad (I := I) g₀ 1 3 q
          (covGrad (I := I) (M := M) g₀ 1 2
            (connectionDifferenceSection (I := I) g₁ g₀))).toSection x) =
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + (q + 1)) x
          ((iteratedCovGrad (I := I) g₀ 1 2 (q + 1)
            (connectionDifferenceSection (I := I) g₁ g₀)).toSection x) :=
      riemannianFiberNormSq_iteratedCovGrad_covGrad_comm_rs (I := I) (M := M) g₀ 1 2 q
        (connectionDifferenceSection (I := I) g₁ g₀) x
    rw [hcomm]
    refine le_trans (mul_le_mul_of_nonneg_left (hA (q + 1)) hfr) ?_
    rw [hCL_def]
    exact le_of_eq (by ring)
  have hMidBound : ∀ (ρ : Equiv.Perm (Fin 3)) (m : ℕ),
      riemannianFiberNormSq (I := I) (M := M) g₀ 2 (3 + m) x
        ((iteratedCovGrad (I := I) g₀ 2 3 m
          (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 3 (slotPermCc0 (I := I) (M := M) g₀ ρ)
            (connectionDifferenceContrInsertionInnerField (I := I) g₀ g₁))).toSection x) ≤
      fr * CA m * Combinatorics.antidiagonalTupleGridWindow b (m + 2) := by
    intro ρ m
    rw [termOuter23_riemannianFiberNormSq_eq (I := I) (M := M) g₀ ρ
      (connectionDifferenceContrInsertionInnerField (I := I) g₀ g₁) m x]
    exact hInner m
  have hQuadPerm : ∀ (ρ : Equiv.Perm (Fin 3)),
      riemannianFiberNormSq (I := I) (M := M) g₀ 2 (4 + l) x
        ((iteratedCovGrad (I := I) g₀ 2 4 l
          (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 4 (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)
            (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 3 (slotPermCc0 (I := I) (M := M) g₀ ρ)
              (connectionDifferenceContrInsertionInnerField (I := I) g₀ g₁)))).toSection x) ≤
      CQ l * Combinatorics.antidiagonalTupleGridWindow b (l + 3) := by
    intro ρ
    rw [hCQ_def]
    exact quadTerm_riemannianFiberNormSq_windowGrid_le (I := I) (M := M) g₀ b hb
      (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)
      (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 3 (slotPermCc0 (I := I) (M := M) g₀ ρ)
        (connectionDifferenceContrInsertionInnerField (I := I) g₀ g₁))
      CA hCA_nn hfr l x (fun n _ => hCore34 n) (fun m _ => hMidBound ρ m)
  have hQuadPlain : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (4 + l) x
      ((iteratedCovGrad (I := I) g₀ 2 4 l
        (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 4 (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)
          (connectionDifferenceContrInsertionInnerField (I := I) g₀ g₁))).toSection x) ≤
      CQ l * Combinatorics.antidiagonalTupleGridWindow b (l + 3) := by
    rw [hCQ_def]
    exact quadTerm_riemannianFiberNormSq_windowGrid_le (I := I) (M := M) g₀ b hb
      (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)
      (connectionDifferenceContrInsertionInnerField (I := I) g₀ g₁)
      CA hCA_nn hfr l x (fun n _ => hCore34 n) (fun m _ => hInner m)
  have hB1 : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (4 + l) x
      ((iteratedCovGrad (I := I) g₀ 2 4 l
        (ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 4 (slotPermCc0 (I := I) (M := M) g₀ kOut0Perm3201)
          (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 4 (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)
            (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 3
              (slotPermCc0 (I := I) (M := M) g₀ kMid0Perm102)
              (connectionDifferenceContrInsertionInnerField (I := I) g₀ g₁))))).toSection x) ≤
      CQ l * Combinatorics.antidiagonalTupleGridWindow b (l + 3) := by
    rw [termOuter24_riemannianFiberNormSq_eq (I := I) (M := M) g₀ kOut0Perm3201 _ l x]
    exact hQuadPerm kMid0Perm102
  have hB2 : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (4 + l) x
      ((iteratedCovGrad (I := I) g₀ 2 4 l
        (reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 4
          (ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 4
            (slotPermCc0 (I := I) (M := M) g₀ kOut0Perm2301)
            (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 4 (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)
              (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 3
                (slotPermCc0 (I := I) (M := M) g₀ kMid0Perm102)
                (connectionDifferenceContrInsertionInnerField (I := I) g₀ g₁))))
          innerCoreInPerm10)).toSection x) ≤
      CQ l * Combinatorics.antidiagonalTupleGridWindow b (l + 3) := by
    rw [riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq (I := I) (M := M) g₀ 2 4 _
      innerCoreInPerm10 l x]
    rw [termOuter24_riemannianFiberNormSq_eq (I := I) (M := M) g₀ kOut0Perm2301 _ l x]
    exact hQuadPerm kMid0Perm102
  have hB3 : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (4 + l) x
      ((iteratedCovGrad (I := I) g₀ 2 4 l
        (ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 4 (slotPermCc0 (I := I) (M := M) g₀ kOut0Perm3102)
          (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 4 (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)
            (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 3
              (slotPermCc0 (I := I) (M := M) g₀ kMid0Perm120)
              (connectionDifferenceContrInsertionInnerField (I := I) g₀ g₁))))).toSection x) ≤
      CQ l * Combinatorics.antidiagonalTupleGridWindow b (l + 3) := by
    rw [termOuter24_riemannianFiberNormSq_eq (I := I) (M := M) g₀ kOut0Perm3102 _ l x]
    exact hQuadPerm kMid0Perm120
  have hB4 : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (4 + l) x
      ((iteratedCovGrad (I := I) g₀ 2 4 l
        (reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 4
          (ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 4
            (slotPermCc0 (I := I) (M := M) g₀ kOut0Perm1302)
            (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 4 (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)
              (connectionDifferenceContrInsertionInnerField (I := I) g₀ g₁)))
          innerCoreInPerm10)).toSection x) ≤
      CQ l * Combinatorics.antidiagonalTupleGridWindow b (l + 3) := by
    rw [riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq (I := I) (M := M) g₀ 2 4 _
      innerCoreInPerm10 l x]
    rw [termOuter24_riemannianFiberNormSq_eq (I := I) (M := M) g₀ kOut0Perm1302 _ l x]
    exact hQuadPlain
  have hB5 : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (4 + l) x
      ((iteratedCovGrad (I := I) g₀ 2 4 l
        (ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 4 (slotPermCc0 (I := I) (M := M) g₀ kOut0Perm1203)
          (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 4 (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)
            (connectionDifferenceContrInsertionInnerField (I := I) g₀ g₁)))).toSection x) ≤
      CQ l * Combinatorics.antidiagonalTupleGridWindow b (l + 3) := by
    rw [termOuter24_riemannianFiberNormSq_eq (I := I) (M := M) g₀ kOut0Perm1203 _ l x]
    exact hQuadPlain
  have hB6 : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (4 + l) x
      ((iteratedCovGrad (I := I) g₀ 2 4 l
        (reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 4
          (ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 4
            (slotPermCc0 (I := I) (M := M) g₀ kOut0Perm2103)
            (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 4 (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)
              (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 3
                (slotPermCc0 (I := I) (M := M) g₀ kMid0Perm120)
                (connectionDifferenceContrInsertionInnerField (I := I) g₀ g₁))))
          innerCoreInPerm10)).toSection x) ≤
      CQ l * Combinatorics.antidiagonalTupleGridWindow b (l + 3) := by
    rw [riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq (I := I) (M := M) g₀ 2 4 _
      innerCoreInPerm10 l x]
    rw [termOuter24_riemannianFiberNormSq_eq (I := I) (M := M) g₀ kOut0Perm2103 _ l x]
    exact hQuadPerm kMid0Perm120
  have hB7 : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (4 + l) x
      ((iteratedCovGrad (I := I) g₀ 2 4 l
        (ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 4 (slotPermCc0 (I := I) (M := M) g₀ kOut0Perm3012)
          (connectionDifferenceGradContrInsertionField (I := I) g₀ g₁))).toSection x) ≤
      CL l * Combinatorics.antidiagonalTupleGridWindow b (l + 3) := by
    rw [termOuter24_riemannianFiberNormSq_eq (I := I) (M := M) g₀ kOut0Perm3012 _ l x]
    exact hGrad l
  have hB8 : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (4 + l) x
      ((iteratedCovGrad (I := I) g₀ 2 4 l
        (reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 4
          (ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 4
            (slotPermCc0 (I := I) (M := M) g₀ kOut0Perm2013)
            (connectionDifferenceGradContrInsertionField (I := I) g₀ g₁))
          innerCoreInPerm10)).toSection x) ≤
      CL l * Combinatorics.antidiagonalTupleGridWindow b (l + 3) := by
    rw [riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq (I := I) (M := M) g₀ 2 4 _
      innerCoreInPerm10 l x]
    rw [termOuter24_riemannianFiberNormSq_eq (I := I) (M := M) g₀ kOut0Perm2013 _ l x]
    exact hGrad l
  have hsec : (iteratedCovGrad (I := I) g₀ 2 4 l
      (linearizedRicciConnectionDifferenceOrder0KernelField (I := I) g₀ g₁)).toSection x =
      ((((((iteratedCovGrad (I := I) g₀ 2 4 l
        (ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 4 (slotPermCc0 (I := I) (M := M) g₀ kOut0Perm3201)
          (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 4 (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)
            (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 3
              (slotPermCc0 (I := I) (M := M) g₀ kMid0Perm102)
              (connectionDifferenceContrInsertionInnerField (I := I) g₀ g₁))))).toSection x
      + (iteratedCovGrad (I := I) g₀ 2 4 l
        (reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 4
          (ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 4
            (slotPermCc0 (I := I) (M := M) g₀ kOut0Perm2301)
            (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 4 (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)
              (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 3
                (slotPermCc0 (I := I) (M := M) g₀ kMid0Perm102)
                (connectionDifferenceContrInsertionInnerField (I := I) g₀ g₁))))
          innerCoreInPerm10)).toSection x)
      + (iteratedCovGrad (I := I) g₀ 2 4 l
        (ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 4 (slotPermCc0 (I := I) (M := M) g₀ kOut0Perm3102)
          (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 4 (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)
            (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 3
              (slotPermCc0 (I := I) (M := M) g₀ kMid0Perm120)
              (connectionDifferenceContrInsertionInnerField (I := I) g₀ g₁))))).toSection x)
      + (iteratedCovGrad (I := I) g₀ 2 4 l
        (reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 4
          (ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 4
            (slotPermCc0 (I := I) (M := M) g₀ kOut0Perm1302)
            (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 4 (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)
              (connectionDifferenceContrInsertionInnerField (I := I) g₀ g₁)))
          innerCoreInPerm10)).toSection x)
      + (iteratedCovGrad (I := I) g₀ 2 4 l
        (ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 4 (slotPermCc0 (I := I) (M := M) g₀ kOut0Perm1203)
          (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 4 (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)
            (connectionDifferenceContrInsertionInnerField (I := I) g₀ g₁)))).toSection x)
      + (iteratedCovGrad (I := I) g₀ 2 4 l
        (reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 4
          (ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 4
            (slotPermCc0 (I := I) (M := M) g₀ kOut0Perm2103)
            (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 4 (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)
              (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 3
                (slotPermCc0 (I := I) (M := M) g₀ kMid0Perm120)
                (connectionDifferenceContrInsertionInnerField (I := I) g₀ g₁))))
          innerCoreInPerm10)).toSection x)
      - (iteratedCovGrad (I := I) g₀ 2 4 l
        (ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 4 (slotPermCc0 (I := I) (M := M) g₀ kOut0Perm3012)
          (connectionDifferenceGradContrInsertionField (I := I) g₀ g₁))).toSection x
      - (iteratedCovGrad (I := I) g₀ 2 4 l
        (reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 4
          (ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 4
            (slotPermCc0 (I := I) (M := M) g₀ kOut0Perm2013)
            (connectionDifferenceGradContrInsertionField (I := I) g₀ g₁))
          innerCoreInPerm10)).toSection x := by
    rw [hcomb, iteratedCovGrad_sub, iteratedCovGrad_sub, iteratedCovGrad_add,
      iteratedCovGrad_add, iteratedCovGrad_add, iteratedCovGrad_add, iteratedCovGrad_add]
    rfl
  rw [hsec]
  have hgoal : (376 * CQ l + 6 * CL l) *
      (∑ k ∈ Finset.range (l + 3),
        Combinatorics.antidiagonalTupleGrid b k) =
      376 * (CQ l * Combinatorics.antidiagonalTupleGridWindow b (l + 3)) +
        6 * (CL l * Combinatorics.antidiagonalTupleGridWindow b (l + 3)) := by
    rw [show (∑ k ∈ Finset.range (l + 3), Combinatorics.antidiagonalTupleGrid b k) =
        Combinatorics.antidiagonalTupleGridWindow b (l + 3) from rfl]
    ring
  rw [hgoal]
  exact riemannianFiberNormSq_eightTerm_cascade (I := I) (M := M) g₀ 2 (4 + l) x
    _ _ _ _ _ _ _ _ hB1 hB2 hB3 hB4 hB5 hB6 hB7 hB8

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/TensorHilbert/RicciDeTurck/ConnectionDifference/OrderZero/KernelJetGrid.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/RicciLinearization/CovariantJetDecomposition/CorrectionFields/TameEnvelope.lean ======
section


open DifferentialGeometry.TensorMetric (riemannianFiberNormSq riemannianFiberNormSq_add_le
  riemannianFiberNormSq_eq_tensorInnerPointwise riemannianFiberNormSq_nonneg
  riemannianFiberNormSq_sub_le tensorInnerPointwise_smul_left tensorInnerPointwise_smul_right)
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection


noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle MeasureTheory
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Sobolev
    DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.PDE.DeTurck.RicciLinearization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [CompactSpace M] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem iteratedCovGrad_smul_real (g : SmoothRiemannianMetric I M) (r s j : ℕ) (c : ℝ)
    (w : SmoothCcTensor g r s) :
    iteratedCovGrad (I := I) g r s j (c • w) = c • iteratedCovGrad (I := I) g r s j w := by
  induction j with
  | zero => simp only [iteratedCovGrad_zero]
  | succ j ih => rw [iteratedCovGrad_succ, iteratedCovGrad_succ, ih,
      DifferentialGeometry.Analysis.Parabolic.TensorSpectral.covGrad_smul]


theorem linearizedRicciConnectionDifferenceOrder1CoeffField_perOrder_l2_tameEnvelope
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (_hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        ∀ (i : ℕ),
          ‖iteratedCovGrad (I := I) g₀ 3 2 i
              (linearizedRicciConnectionDifferenceOrder1CoeffField (I := I) (M := M) g₀ g₁)‖ ^ 2 ≤
            K i * (1 + ∑ j ∈ Finset.range (i + 2),
              ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
  classical
  obtain ⟨ΛΦ, KΦ, hΛΦ, hKΦ_nn, hΦfeed⟩ :=
    ricciCometricFourTraceCastG0_order0sup_perOrder_l2_tameEnvelope
      (I := I) (M := M) g₀ a ha_super hR hδ₀
  obtain ⟨ΛW, KW, hΛW, hKW_nn, hWfeed⟩ :=
    linearizedRicciConnectionDifferenceOrder1KernelField_order0sup_perOrder_l2_tameEnvelope
      (I := I) (M := M) g₀ a ha_super hR hδ₀
  refine ⟨fun i => diagonalGridGrowthFactor (E := E) i *
      (exists_integrated_iteratedCovGrad_diagonalProductGrid_twoTerm_rs_le
        (I := I) (M := M) g₀ 4 3 2 4 i).choose *
      (ΛW ^ 2 * ∑ n ∈ Finset.range (i + 1), KΦ n
        + ΛΦ ^ 2 * ∑ l ∈ Finset.range (i + 1), KW l),
    fun i => by
      refine mul_nonneg (mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) i)
        (exists_integrated_iteratedCovGrad_diagonalProductGrid_twoTerm_rs_le
          (I := I) (M := M) g₀ 4 3 2 4 i).choose_spec.1) (add_nonneg ?_ ?_)
      · exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun n _ => hKΦ_nn n))
      · exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun l _ => hKW_nn l)), ?_⟩
  intro g₁ P δ hδ_le hδ htie hPball i
  obtain ⟨hΦsup, hΦtame⟩ := hΦfeed g₁ P hδ_le hδ htie hPball
  obtain ⟨hWsup, hWtame⟩ := hWfeed g₁ P hδ_le hδ htie hPball
  obtain ⟨hgrid_int, hgrid_bound⟩ :=
    (exists_integrated_iteratedCovGrad_diagonalProductGrid_twoTerm_rs_le
      (I := I) (M := M) g₀ 4 3 2 4 i).choose_spec.2
      (ricciCometricFourTraceCastG0 (I := I) g₀ g₁)
      (linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g₀ g₁)
      ΛΦ ΛW hΛΦ hΛW hΦsup hWsup
  rw [linearizedRicciConnectionDifferenceOrder1CoeffField_eq_ccOperatorFieldComp (I := I) (M := M) g₀ g₁]
  have key := normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g₀ 3 (2 + i)
    (iteratedCovGrad (I := I) g₀ 3 2 i
      (ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 2
        (ricciCometricFourTraceCastG0 (I := I) g₀ g₁)
        (linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g₀ g₁)))
    (fun x => diagonalGridGrowthFactor (E := E) i *
      ∑ n ∈ Finset.range (i + 1),
        riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + n) x
            ((iteratedCovGrad (I := I) g₀ 4 2 n
              (ricciCometricFourTraceCastG0 (I := I) g₀ g₁)).toSection x)
          * ∑ l ∈ Finset.range (i + 1 - n),
              riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + l) x
                ((iteratedCovGrad (I := I) g₀ 3 4 l
                  (linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g₀ g₁)).toSection x))
    (hgrid_int.const_mul (diagonalGridGrowthFactor (E := E) i))
    (fun x =>
      riemannianFiberNormSq_iteratedCovGrad_ccTensorCompose_diagonalProductGrid_leftFactor_le
      (I := I) (M := M) g₀
      i 3 4 2 (ricciCometricFourTraceCastG0 (I := I) g₀ g₁)
      (linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g₀ g₁) x)
  refine le_trans key ?_
  rw [MeasureTheory.integral_const_mul]
  have hAnn : (0 : ℝ) ≤ diagonalGridGrowthFactor (E := E) i := operatorFieldApplicationGdiag_nonneg (E := E) i
  have hCnn : (0 : ℝ) ≤ (exists_integrated_iteratedCovGrad_diagonalProductGrid_twoTerm_rs_le
      (I := I) (M := M) g₀ 4 3 2 4 i).choose :=
    (exists_integrated_iteratedCovGrad_diagonalProductGrid_twoTerm_rs_le
      (I := I) (M := M) g₀ 4 3 2 4 i).choose_spec.1
  have hwin2_nn : 0 ≤ ∑ j ∈ Finset.range (i + 2),
      ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hSa : ∑ n ∈ Finset.range (i + 1),
        ‖iteratedCovGrad (I := I) g₀ 4 2 n
          (ricciCometricFourTraceCastG0 (I := I) g₀ g₁)‖ ^ 2 ≤
      (∑ n ∈ Finset.range (i + 1), KΦ n) *
        (1 + ∑ j ∈ Finset.range (i + 2),
          ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum (fun n hn => ?_)
    refine le_trans (hΦtame n) ?_
    refine mul_le_mul_of_nonneg_left ?_ (hKΦ_nn n)
    have hsub : ∑ j ∈ Finset.range (n + 2),
          ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 ≤
        ∑ j ∈ Finset.range (i + 2),
          ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 := by
      refine Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono ?_) (fun j _ _ => sq_nonneg _)
      rw [Finset.mem_range] at hn
      omega
    linarith
  have hSc : ∑ l ∈ Finset.range (i + 1),
        ‖iteratedCovGrad (I := I) g₀ 3 4 l
          (linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g₀ g₁)‖ ^ 2 ≤
      (∑ l ∈ Finset.range (i + 1), KW l) *
        (1 + ∑ j ∈ Finset.range (i + 2),
          ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum (fun l hl => ?_)
    refine le_trans (hWtame l) ?_
    refine mul_le_mul_of_nonneg_left ?_ (hKW_nn l)
    have hsub : ∑ j ∈ Finset.range (l + 2),
          ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 ≤
        ∑ j ∈ Finset.range (i + 2),
          ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 := by
      refine Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono ?_) (fun j _ _ => sq_nonneg _)
      rw [Finset.mem_range] at hl
      omega
    linarith
  calc diagonalGridGrowthFactor (E := E) i * ∫ x,
          (∑ n ∈ Finset.range (i + 1),
            riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + n) x
                ((iteratedCovGrad (I := I) g₀ 4 2 n
                  (ricciCometricFourTraceCastG0 (I := I) g₀ g₁)).toSection x)
              * ∑ l ∈ Finset.range (i + 1 - n),
                  riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + l) x
                    ((iteratedCovGrad (I := I) g₀ 3 4 l
                      (linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g₀ g₁)).toSection x))
          ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)
      ≤ diagonalGridGrowthFactor (E := E) i *
          ((exists_integrated_iteratedCovGrad_diagonalProductGrid_twoTerm_rs_le
            (I := I) (M := M) g₀ 4 3 2 4 i).choose *
            (ΛW ^ 2 * ∑ n ∈ Finset.range (i + 1),
                ‖iteratedCovGrad (I := I) g₀ 4 2 n
                  (ricciCometricFourTraceCastG0 (I := I) g₀ g₁)‖ ^ 2
              + ΛΦ ^ 2 * ∑ l ∈ Finset.range (i + 1),
                ‖iteratedCovGrad (I := I) g₀ 3 4 l
                  (linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g₀ g₁)‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hgrid_bound hAnn
    _ ≤ diagonalGridGrowthFactor (E := E) i *
          ((exists_integrated_iteratedCovGrad_diagonalProductGrid_twoTerm_rs_le
            (I := I) (M := M) g₀ 4 3 2 4 i).choose *
            ((ΛW ^ 2 * ∑ n ∈ Finset.range (i + 1), KΦ n
              + ΛΦ ^ 2 * ∑ l ∈ Finset.range (i + 1), KW l) *
              (1 + ∑ j ∈ Finset.range (i + 2),
                ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hCnn) hAnn
        have h1 := mul_le_mul_of_nonneg_left hSa (sq_nonneg ΛW)
        have h2 := mul_le_mul_of_nonneg_left hSc (sq_nonneg ΛΦ)
        nlinarith only [h1, h2]
    _ = diagonalGridGrowthFactor (E := E) i *
          (exists_integrated_iteratedCovGrad_diagonalProductGrid_twoTerm_rs_le
            (I := I) (M := M) g₀ 4 3 2 4 i).choose *
          (ΛW ^ 2 * ∑ n ∈ Finset.range (i + 1), KΦ n
            + ΛΦ ^ 2 * ∑ l ∈ Finset.range (i + 1), KW l) *
          (1 + ∑ j ∈ Finset.range (i + 2),
            ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
        ring


theorem exists_correctionTerm1Field_metricPerturbationPath_jetL2_tameEnvelope
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (_hδ'_le : δ' ≤ δ₀)
        (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ'),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ≤ R) →
        ∀ (i : ℕ) (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
          ‖iteratedCovGrad (I := I) g₀ 3 2 i
              (linearizedRicciConnectionDifferenceOrder1Coeff (I := I) g₀ T T' hδ hδ' s
                - linearizedRicciFirstOrderBaseCoeff (I := I) g₀ T T' hδ hδ' s)‖ ^ 2 ≤
            K i * (1 + ∑ j ∈ Finset.range (i + 2),
              (‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
                ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) := by
  classical
  obtain ⟨KA, hKA_nn, hKA⟩ :=
    linearizedRicciConnectionDifferenceOrder1CoeffField_perOrder_l2_tameEnvelope
      (I := I) (M := M) g₀ a ha_super hR hδ₀
  obtain ⟨KB, hKB_nn, hKB⟩ :=
    ricciFirstOrderKoszulCoeff_perOrder_l2_tameEnvelope
      (I := I) (M := M) g₀ a ha_super hR hδ₀
  refine ⟨fun i => 2 * KA i + 2 * KB i,
    fun i => by linarith [hKA_nn i, hKB_nn i], ?_⟩
  intro T T' δ hδ_le hδ δ' hδ'_le hδ' hTball hT'ball i s hs
  have hs0 : (0 : ℝ) ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2
  have h1ms : (0 : ℝ) ≤ 1 - s := by linarith
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le hδ₀
  have hδ'_lt : δ' < 1 := lt_of_le_of_lt hδ'_le hδ₀
  have hδP : metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ (convexPerturbation (I := I) g₀ T T' s))
      ((1 - s) * δ' + s * δ) :=
    convexPerturbation_gFibreOpBound (I := I) (M := M) g₀ T T' hδ hδ' hs0 hs1
  have hδP_le : (1 - s) * δ' + s * δ ≤ δ₀ := by
    have e1 : (1 - s) * δ' ≤ (1 - s) * δ₀ := mul_le_mul_of_nonneg_left hδ'_le h1ms
    have e2 : s * δ ≤ s * δ₀ := mul_le_mul_of_nonneg_left hδ_le hs0
    have e3 : (1 - s) * δ₀ + s * δ₀ = δ₀ := by ring
    linarith [e1, e2, e3]
  have htie : ∀ (y : M) (v w : TangentSpace I y),
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s).inner y v w =
        g₀.inner y v w +
          ccTensorBilinSymm (I := I) g₀ (convexPerturbation (I := I) g₀ T T' s) y v w :=
    fun y v w =>
      metricPerturbationPath_inner_of_mem (I := I) g₀ T T' hδ hδ'
        (Icc_subset_metricPerturbationPathDomain hδ_lt hδ'_lt hs) y v w
  have hPball : ∀ j : ℕ, j ≤ a + 2 →
      ‖iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)‖ ≤ R := by
    intro j hj
    have heq : iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)
        = (1 - s) • iteratedCovGrad (I := I) g₀ 0 2 j T'
          + s • iteratedCovGrad (I := I) g₀ 0 2 j T := by
      rw [show convexPerturbation (I := I) g₀ T T' s = (1 - s) • T' + s • T from rfl,
        iteratedCovGrad_add, iteratedCovGrad_smul_real, iteratedCovGrad_smul_real]
    rw [heq]
    calc ‖(1 - s) • iteratedCovGrad (I := I) g₀ 0 2 j T'
            + s • iteratedCovGrad (I := I) g₀ 0 2 j T‖
        ≤ ‖(1 - s) • iteratedCovGrad (I := I) g₀ 0 2 j T'‖
            + ‖s • iteratedCovGrad (I := I) g₀ 0 2 j T‖ := norm_add_le _ _
      _ = (1 - s) * ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖
            + s * ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg h1ms, abs_of_nonneg hs0]
      _ ≤ (1 - s) * R + s * R :=
          add_le_add (mul_le_mul_of_nonneg_left (hT'ball j hj) h1ms)
            (mul_le_mul_of_nonneg_left (hTball j hj) hs0)
      _ = R := by ring
  have hwin : ∀ j : ℕ,
      ‖iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2 ≤
        ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
          ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2 := by
    intro j
    have heq : iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)
        = (1 - s) • iteratedCovGrad (I := I) g₀ 0 2 j T'
          + s • iteratedCovGrad (I := I) g₀ 0 2 j T := by
      rw [show convexPerturbation (I := I) g₀ T T' s = (1 - s) • T' + s • T from rfl,
        iteratedCovGrad_add, iteratedCovGrad_smul_real, iteratedCovGrad_smul_real]
    have hy_nn : 0 ≤ (1 - s) * ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖
        + s * ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ :=
      add_nonneg (mul_nonneg h1ms (norm_nonneg _)) (mul_nonneg hs0 (norm_nonneg _))
    have hnorm_le : ‖iteratedCovGrad (I := I) g₀ 0 2 j
          (convexPerturbation (I := I) g₀ T T' s)‖ ≤
        (1 - s) * ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖
          + s * ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ := by
      rw [heq]
      calc ‖(1 - s) • iteratedCovGrad (I := I) g₀ 0 2 j T'
              + s • iteratedCovGrad (I := I) g₀ 0 2 j T‖
          ≤ ‖(1 - s) • iteratedCovGrad (I := I) g₀ 0 2 j T'‖
              + ‖s • iteratedCovGrad (I := I) g₀ 0 2 j T‖ := norm_add_le _ _
        _ = (1 - s) * ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖
              + s * ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg h1ms, abs_of_nonneg hs0]
    nlinarith only [mul_le_mul hnorm_le hnorm_le (norm_nonneg
        (iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s))) hy_nn,
      mul_nonneg (mul_nonneg hs0 h1ms)
        (sq_nonneg (‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ -
          ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖)),
      mul_nonneg h1ms (sq_nonneg ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖),
      mul_nonneg hs0 (sq_nonneg ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖)]
  have hA : ‖iteratedCovGrad (I := I) g₀ 3 2 i
        (linearizedRicciConnectionDifferenceOrder1Coeff (I := I) g₀ T T' hδ hδ' s)‖ ^ 2 ≤
      KA i * (1 + ∑ j ∈ Finset.range (i + 2),
        ‖iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2) :=
    hKA (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
      (convexPerturbation (I := I) g₀ T T' s) hδP_le hδP htie hPball i
  have hB : ‖iteratedCovGrad (I := I) g₀ 3 2 i
        (linearizedRicciFirstOrderBaseCoeff (I := I) g₀ T T' hδ hδ' s)‖ ^ 2 ≤
      KB i * (1 + ∑ j ∈ Finset.range (i + 2),
        ‖iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2) :=
    hKB (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
      (convexPerturbation (I := I) g₀ T T' s) hδP_le hδP htie hPball i
  have hwinsum : ∑ j ∈ Finset.range (i + 2),
      ‖iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2 ≤
      ∑ j ∈ Finset.range (i + 2),
        (‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
          ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2) :=
    Finset.sum_le_sum (fun j _ => hwin j)
  have hW_nn : 0 ≤ ∑ j ∈ Finset.range (i + 2),
      (‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
        ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2) :=
    Finset.sum_nonneg (fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hWP_nn : 0 ≤ ∑ j ∈ Finset.range (i + 2),
      ‖iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2 :=
    Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have hA' : ‖iteratedCovGrad (I := I) g₀ 3 2 i
        (linearizedRicciConnectionDifferenceOrder1Coeff (I := I) g₀ T T' hδ hδ' s)‖ ^ 2 ≤
      KA i * (1 + ∑ j ∈ Finset.range (i + 2),
        (‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
          ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) := by
    refine le_trans hA (mul_le_mul_of_nonneg_left (by linarith [hwinsum]) (hKA_nn i))
  have hB' : ‖iteratedCovGrad (I := I) g₀ 3 2 i
        (linearizedRicciFirstOrderBaseCoeff (I := I) g₀ T T' hδ hδ' s)‖ ^ 2 ≤
      KB i * (1 + ∑ j ∈ Finset.range (i + 2),
        (‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
          ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) := by
    refine le_trans hB (mul_le_mul_of_nonneg_left (by linarith [hwinsum]) (hKB_nn i))
  rw [iteratedCovGrad_sub]
  have htri : ‖iteratedCovGrad (I := I) g₀ 3 2 i
        (linearizedRicciConnectionDifferenceOrder1Coeff (I := I) g₀ T T' hδ hδ' s)
      - iteratedCovGrad (I := I) g₀ 3 2 i
        (linearizedRicciFirstOrderBaseCoeff (I := I) g₀ T T' hδ hδ' s)‖ ≤
      ‖iteratedCovGrad (I := I) g₀ 3 2 i
        (linearizedRicciConnectionDifferenceOrder1Coeff (I := I) g₀ T T' hδ hδ' s)‖ +
      ‖iteratedCovGrad (I := I) g₀ 3 2 i
        (linearizedRicciFirstOrderBaseCoeff (I := I) g₀ T T' hδ hδ' s)‖ :=
    norm_sub_le _ _
  nlinarith only [htri, hA', hB',
    norm_nonneg (iteratedCovGrad (I := I) g₀ 3 2 i
      (linearizedRicciConnectionDifferenceOrder1Coeff (I := I) g₀ T T' hδ hδ' s)),
    norm_nonneg (iteratedCovGrad (I := I) g₀ 3 2 i
      (linearizedRicciFirstOrderBaseCoeff (I := I) g₀ T T' hδ hδ' s)),
    norm_nonneg (iteratedCovGrad (I := I) g₀ 3 2 i
        (linearizedRicciConnectionDifferenceOrder1Coeff (I := I) g₀ T T' hδ hδ' s)
      - iteratedCovGrad (I := I) g₀ 3 2 i
        (linearizedRicciFirstOrderBaseCoeff (I := I) g₀ T T' hδ hδ' s)),
    sq_nonneg (‖iteratedCovGrad (I := I) g₀ 3 2 i
        (linearizedRicciConnectionDifferenceOrder1Coeff (I := I) g₀ T T' hδ hδ' s)‖ -
      ‖iteratedCovGrad (I := I) g₀ 3 2 i
        (linearizedRicciFirstOrderBaseCoeff (I := I) g₀ T T' hδ hδ' s)‖)]

omit [SigmaCompactSpace M] in
theorem correctionTerm0Combination_eq_order0_add_halfRiemann
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (s : ℝ) :
    linearizedRicciConnectionDifferenceOrder0Coeff (I := I) g₀ T T' hδ hδ' s
        - linearizedRicciOrderZeroBaseCoeff (I := I) g₀ T T' hδ hδ' s
        + (3 / 2 : ℝ) • ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
        - ricciOrderZeroCurvCoeff (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) =
      linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
        + (1 / 2 : ℝ) • ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) := by
  rw [show linearizedRicciConnectionDifferenceOrder0Coeff (I := I) g₀ T T' hδ hδ' s =
      linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) from rfl,
    show linearizedRicciOrderZeroBaseCoeff (I := I) g₀ T T' hδ hδ' s =
      ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
        - ricciOrderZeroCurvCoeff (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) from rfl,
    show (3 / 2 : ℝ) = 1 + 1 / 2 from by norm_num, add_smul, one_smul]
  abel

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem exists_riemannianFiberNormSq_iteratedCovGrad_fixedCoeffField_bound
    (g₀ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 2 2) :
    ∃ c : ℕ → ℝ, (∀ i, 0 ≤ c i) ∧ ∀ (i : ℕ) (x : M),
      riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
        ((iteratedCovGrad (I := I) g₀ 2 2 i S).toSection x) ≤ c i := by
  have h : ∀ i : ℕ, ∃ c : ℝ, 0 ≤ c ∧ ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
        ((iteratedCovGrad (I := I) g₀ 2 2 i S).toSection x) ≤ c := fun i =>
    exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g₀ 2 (2 + i)
      (iteratedCovGrad (I := I) g₀ 2 2 i S)
  choose c hc0 hcb using h
  exact ⟨c, hc0, hcb⟩

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma riemannianFiberNormSq_smul_value (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (x : M) (c : ℝ) (v : TensorRSSpace r s I x) :
    riemannianFiberNormSq (I := I) (M := M) g r s x (c • v) =
      c ^ 2 * riemannianFiberNormSq (I := I) (M := M) g r s x v := by
  rw [riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g r s x (c • v),
    riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g r s x v]
  rw [TensorRSSpace.toModel_smul, tensorInnerPointwise_smul_left,
    tensorInnerPointwise_smul_right]
  ring

private def pJetGridWindow (b : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (i + 3), Combinatorics.antidiagonalTupleGrid b k

private lemma pJetGridWindow_nonneg (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) (i : ℕ) :
    0 ≤ pJetGridWindow b i :=
  Finset.sum_nonneg (fun k _ => Combinatorics.antidiagonalTupleGrid_nonneg b hb k)

private lemma one_le_pJetGridWindow (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) (i : ℕ) :
    1 ≤ pJetGridWindow b i := by
  rw [← Combinatorics.antidiagonalTupleGrid_zero b]
  exact Finset.single_le_sum
    (fun k _ => Combinatorics.antidiagonalTupleGrid_nonneg b hb k)
    (Finset.mem_range.mpr (by omega))

private lemma pJetGridWindow_mono (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) {i i' : ℕ} (h : i ≤ i') :
    pJetGridWindow b i ≤ pJetGridWindow b i' := by
  refine Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_subset_range.mpr (show i + 3 ≤ i' + 3 by omega)) ?_
  intro k _ _
  exact Combinatorics.antidiagonalTupleGrid_nonneg b hb k

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [CompactSpace M] [SigmaCompactSpace M] in
private lemma pJetGridWindow_eq_tripleSum (g₀ : SmoothRiemannianMetric I M)
    (P : SmoothCcTensor g₀ 0 2) (x : M) (i : ℕ) :
    pJetGridWindow (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
        ((iteratedCovGrad (I := I) g₀ 0 2 j P).toSection x)) i =
      ∑ k ∈ Finset.range (i + 3),
        ∑ n ∈ Finset.range (k + 1),
          ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
            ∏ m : Fin n,
              riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x) := rfl


theorem riemannianFiberNormSq_iteratedCovGrad_linearizedRicciConnectionDifferenceOrder0Coeff_diagGrid_le
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P)
          δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
            ((iteratedCovGrad (I := I) g₀ 2 2 i
              (linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁)).toSection x) ≤
          C i * ∑ k ∈ Finset.range (i + 3),
            ∑ n ∈ Finset.range (k + 1),
              ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
                ∏ m : Fin n,
                  riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                    ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x) := by
  classical
  obtain ⟨CF, hCF_nn, hCF⟩ :=
    riemannianFiberNormSq_iteratedCovGrad_ricciCometricFourTraceCastG0_diagonalProductGrid_le
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨CK, hCK_nn, hCK⟩ :=
    linearizedRicciConnectionDifferenceOrder0KernelField_jet_norm_sq_le_antidiagonalTupleGrid
      (I := I) (M := M) g₀ hδ₀
  refine ⟨fun i => diagonalGridGrowthFactor (E := E) i *
      ∑ n ∈ Finset.range (i + 1), ∑ l ∈ Finset.range (i + 1 - n),
        CF n * CK l * Combinatorics.antidiagonalTupleGridWindowMulConst n (l + 2),
    fun i => mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) i)
      (Finset.sum_nonneg (fun n _ => Finset.sum_nonneg (fun l _ =>
        mul_nonneg (mul_nonneg (hCF_nn n) (hCK_nn l))
          (Combinatorics.antidiagonalTupleGridWindowMulConst_nonneg n (l + 2))))), ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hbound i x
  set b : ℕ → ℝ := fun j' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j') x
    ((iteratedCovGrad (I := I) g₀ 0 2 j' P).toSection x) with hb_def
  have hb : ∀ j', 0 ≤ b j' :=
    fun j' => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + j') x _
  have hwin_nn : ∀ w : ℕ, 0 ≤ Combinatorics.antidiagonalTupleGridWindow b w :=
    fun w => Combinatorics.antidiagonalTupleGridWindow_nonneg b hb w
  have hF : ∀ n : ℕ, riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + n) x
      ((iteratedCovGrad (I := I) g₀ 4 2 n
        (ricciCometricFourTraceCastG0 (I := I) g₀ g₁)).toSection x) ≤
      CF n * Combinatorics.antidiagonalTupleGridWindow b (n + 1) :=
    fun n => hCF g₁ P htie hδ_le hδ0 hbound n x
  have hK : ∀ l : ℕ, riemannianFiberNormSq (I := I) (M := M) g₀ 2 (4 + l) x
      ((iteratedCovGrad (I := I) g₀ 2 4 l
        (linearizedRicciConnectionDifferenceOrder0KernelField (I := I) g₀ g₁)).toSection x) ≤
      CK l * Combinatorics.antidiagonalTupleGridWindow b (l + 3) :=
    fun l => hCK g₁ P htie hδ_le hδ0 hbound l x
  rw [linearizedRicciConnectionDifferenceOrder0CoeffField_eq_ricciCometricFourTrace_comp_kernelField (I := I)
    (M := M) g₀ g₁]
  refine le_trans
    (riemannianFiberNormSq_iteratedCovGrad_ccTensorCompose_diagonalProductGrid_leftFactor_le
    (I := I) (M := M) g₀ i 2 4 2 (ricciCometricFourTraceCastG0 (I := I) g₀ g₁)
    (linearizedRicciConnectionDifferenceOrder0KernelField (I := I) g₀ g₁) x) ?_
  have hterm : ∀ n ∈ Finset.range (i + 1),
      riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + n) x
          ((iteratedCovGrad (I := I) g₀ 4 2 n
            (ricciCometricFourTraceCastG0 (I := I) g₀ g₁)).toSection x) *
        ∑ l ∈ Finset.range (i + 1 - n),
          riemannianFiberNormSq (I := I) (M := M) g₀ 2 (4 + l) x
            ((iteratedCovGrad (I := I) g₀ 2 4 l
              (linearizedRicciConnectionDifferenceOrder0KernelField (I := I) g₀ g₁)).toSection x) ≤
      (∑ l ∈ Finset.range (i + 1 - n),
        CF n * CK l * Combinatorics.antidiagonalTupleGridWindowMulConst n (l + 2)) *
        Combinatorics.antidiagonalTupleGridWindow b (i + 3) := by
    intro n hn
    rw [Finset.mem_range] at hn
    have h2 : (∑ l ∈ Finset.range (i + 1 - n),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (4 + l) x
          ((iteratedCovGrad (I := I) g₀ 2 4 l
            (linearizedRicciConnectionDifferenceOrder0KernelField (I := I) g₀ g₁)).toSection x)) ≤
        ∑ l ∈ Finset.range (i + 1 - n),
          CK l * Combinatorics.antidiagonalTupleGridWindow b (l + 3) :=
      Finset.sum_le_sum (fun l _ => hK l)
    have hprod : riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + n) x
          ((iteratedCovGrad (I := I) g₀ 4 2 n
            (ricciCometricFourTraceCastG0 (I := I) g₀ g₁)).toSection x) *
        (∑ l ∈ Finset.range (i + 1 - n),
          riemannianFiberNormSq (I := I) (M := M) g₀ 2 (4 + l) x
            ((iteratedCovGrad (I := I) g₀ 2 4 l
              (linearizedRicciConnectionDifferenceOrder0KernelField (I := I) g₀ g₁)).toSection x)) ≤
        (CF n * Combinatorics.antidiagonalTupleGridWindow b (n + 1)) *
          ∑ l ∈ Finset.range (i + 1 - n),
            CK l * Combinatorics.antidiagonalTupleGridWindow b (l + 3) :=
      mul_le_mul (hF n) h2
        (Finset.sum_nonneg (fun l _ =>
          riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 2 (4 + l) x _))
        (mul_nonneg (hCF_nn n) (hwin_nn (n + 1)))
    refine le_trans hprod ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum (fun l hl => ?_)
    rw [Finset.mem_range] at hl
    have hww : Combinatorics.antidiagonalTupleGridWindow b (n + 1) *
        Combinatorics.antidiagonalTupleGridWindow b (l + 3) ≤
        Combinatorics.antidiagonalTupleGridWindowMulConst n (l + 2) *
          Combinatorics.antidiagonalTupleGridWindow b (n + l + 3) :=
      Combinatorics.antidiagonalTupleGridWindow_mul_le b hb n (l + 2)
    have hmono : Combinatorics.antidiagonalTupleGridWindow b (n + l + 3) ≤
        Combinatorics.antidiagonalTupleGridWindow b (i + 3) :=
      Combinatorics.antidiagonalTupleGridWindow_mono b hb (by omega)
    have hc_nn : (0 : ℝ) ≤ CF n * CK l := mul_nonneg (hCF_nn n) (hCK_nn l)
    calc (CF n * Combinatorics.antidiagonalTupleGridWindow b (n + 1)) *
            (CK l * Combinatorics.antidiagonalTupleGridWindow b (l + 3))
        = (CF n * CK l) * (Combinatorics.antidiagonalTupleGridWindow b (n + 1) *
            Combinatorics.antidiagonalTupleGridWindow b (l + 3)) := by ring
      _ ≤ (CF n * CK l) * (Combinatorics.antidiagonalTupleGridWindowMulConst n (l + 2) *
            Combinatorics.antidiagonalTupleGridWindow b (n + l + 3)) :=
          mul_le_mul_of_nonneg_left hww hc_nn
      _ ≤ (CF n * CK l) * (Combinatorics.antidiagonalTupleGridWindowMulConst n (l + 2) *
            Combinatorics.antidiagonalTupleGridWindow b (i + 3)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hmono
              (Combinatorics.antidiagonalTupleGridWindowMulConst_nonneg n (l + 2)))
            hc_nn
      _ = CF n * CK l * Combinatorics.antidiagonalTupleGridWindowMulConst n (l + 2) *
            Combinatorics.antidiagonalTupleGridWindow b (i + 3) := by ring
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm)
    (operatorFieldApplicationGdiag_nonneg (E := E) i)) ?_
  rw [← Finset.sum_mul]
  rw [show (∑ k ∈ Finset.range (i + 3),
      ∑ n ∈ Finset.range (k + 1),
        ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
          ∏ m : Fin n,
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
              ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)) =
      Combinatorics.antidiagonalTupleGridWindow b (i + 3) from rfl]
  exact le_of_eq (by ring)

theorem riemannianFiberNormSq_iteratedCovGrad_linRicciConnectionDifferenceOrder0CoeffInputSymm_gridWindow_le
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P)
          δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
            ((iteratedCovGrad (I := I) g₀ 2 2 i
              (ccInputSlotSymm (I := I) (M := M) g₀
                (linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M)
                  g₀ g₁))).toSection x) ≤
          C i * Combinatorics.boundedFactorGridWindow
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 2) (i + 3) := by
  classical
  obtain ⟨CL, hCL_nn, hCL⟩ :=
    riemannianFiberNormSq_iteratedCovGrad_linearizedRicciConnectionDifferenceOrder0Coeff_diagGrid_le
      (I := I) (M := M) g₀ hδ₀
  have hSW_ex : ∀ q : ℕ, ∃ c : ℝ, 0 ≤ c ∧ ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + q) x
        ((iteratedCovGrad (I := I) g₀ 2 2 q
          (ccInputSlotSwapField (I := I) (M := M) g₀)).toSection x) ≤ c := fun q =>
    exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g₀ 2 (2 + q)
      (iteratedCovGrad (I := I) g₀ 2 2 q (ccInputSlotSwapField (I := I) (M := M) g₀))
  choose SW hSW_nn hSW using hSW_ex
  refine ⟨fun i => ((i : ℝ) + 3) * ((1 / 2 : ℝ) * CL i +
      (1 / 2 : ℝ) * (diagonalGridGrowthFactor (E := E) i * (∑ i' ∈ Finset.range (i + 1), CL i') *
        (∑ l ∈ Finset.range (i + 1), SW l))), ?_, ?_⟩
  · intro i
    have h2 : 0 ≤ ∑ i' ∈ Finset.range (i + 1), CL i' :=
      Finset.sum_nonneg fun i' _ => hCL_nn i'
    have h3 : 0 ≤ ∑ l ∈ Finset.range (i + 1), SW l :=
      Finset.sum_nonneg fun l _ => hSW_nn l
    have h4 : 0 ≤ diagonalGridGrowthFactor (E := E) i := operatorFieldApplicationGdiag_nonneg (E := E) i
    have h1 : 0 ≤ CL i := hCL_nn i
    positivity
  · intro g₁ P htie δ hδ_le hδ0 hbound i x
    set b : ℕ → ℝ := fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
      ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x) with hb_def
    have hb_nn : ∀ l, 0 ≤ b l :=
      fun l => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l) x _
    have hPJW_nn : 0 ≤ pJetGridWindow b i := pJetGridWindow_nonneg b hb_nn i
    have hL : ∀ n : ℕ, n ≤ i →
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + n) x
          ((iteratedCovGrad (I := I) g₀ 2 2 n
            (linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M)
              g₀ g₁)).toSection x) ≤
        CL n * pJetGridWindow b i := by
      intro n hn
      refine le_trans (hCL g₁ P htie hδ_le hδ0 hbound n x) ?_
      refine mul_le_mul_of_nonneg_left ?_ (hCL_nn n)
      rw [← pJetGridWindow_eq_tripleSum (I := I) (M := M) g₀ P x n]
      exact pJetGridWindow_mono b hb_nn hn
    have hsubject : ccInputSlotSymm (I := I) (M := M) g₀
        (linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁) =
        (1 / 2 : ℝ) • (linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
          + ccOperatorFieldComp (I := I) (M := M) g₀ 2 2 2
            (linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁)
            (ccInputSlotSwapField (I := I) (M := M) g₀)) := rfl
    rw [hsubject]
    have hsm : (iteratedCovGrad (I := I) g₀ 2 2 i
        ((1 / 2 : ℝ) • (linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
          + ccOperatorFieldComp (I := I) (M := M) g₀ 2 2 2
            (linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁)
            (ccInputSlotSwapField (I := I) (M := M) g₀)))).toSection x =
        (1 / 2 : ℝ) • ((iteratedCovGrad (I := I) g₀ 2 2 i
          (linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
            + ccOperatorFieldComp (I := I) (M := M) g₀ 2 2 2
              (linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁)
              (ccInputSlotSwapField (I := I) (M := M) g₀))).toSection x) := by
      rw [iteratedCovGrad_smul_real (I := I) g₀ 2 2 i (1 / 2 : ℝ) _,
        SmoothCcTensor.toSection_smul]
      rfl
    rw [hsm, riemannianFiberNormSq_smul_value (I := I) (M := M) g₀ 2 (2 + i) x (1 / 2 : ℝ) _,
      show (1 / 2 : ℝ) ^ 2 = 1 / 4 from by norm_num]
    have hsplit : (iteratedCovGrad (I := I) g₀ 2 2 i
        (linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
          + ccOperatorFieldComp (I := I) (M := M) g₀ 2 2 2
            (linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁)
            (ccInputSlotSwapField (I := I) (M := M) g₀))).toSection x =
        (iteratedCovGrad (I := I) g₀ 2 2 i
          (linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁)).toSection x
        + (iteratedCovGrad (I := I) g₀ 2 2 i
            (ccOperatorFieldComp (I := I) (M := M) g₀ 2 2 2
              (linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁)
              (ccInputSlotSwapField (I := I) (M := M) g₀))).toSection x := by
      rw [iteratedCovGrad_add (I := I) g₀ 2 2 i _ _, SmoothCcTensor.toSection_add]
      rfl
    rw [hsplit]
    refine le_trans (mul_le_mul_of_nonneg_left
      (riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 2 (2 + i) x _ _)
      (by norm_num : (0 : ℝ) ≤ 1 / 4)) ?_
    have hLi := hL i (le_refl i)
    have hApp : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
        ((iteratedCovGrad (I := I) g₀ 2 2 i
          (ccOperatorFieldComp (I := I) (M := M) g₀ 2 2 2
            (linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁)
            (ccInputSlotSwapField (I := I) (M := M) g₀))).toSection x) ≤
        diagonalGridGrowthFactor (E := E) i * ((∑ i' ∈ Finset.range (i + 1), CL i') *
          ((∑ l ∈ Finset.range (i + 1), SW l) * pJetGridWindow b i)) := by
      refine le_trans
        (riemannianFiberNormSq_iteratedCovGrad_ccTensorCompose_diagonalProductGrid_leftFactor_le
        (I := I) (M := M) g₀ i 2 2 2
        (linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁)
        (ccInputSlotSwapField (I := I) (M := M) g₀) x) ?_
      refine mul_le_mul_of_nonneg_left ?_ (operatorFieldApplicationGdiag_nonneg (E := E) i)
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i' hi' => ?_
      rw [Finset.mem_range] at hi'
      have hswapsum : (∑ l ∈ Finset.range (i + 1 - i'),
          riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + l) x
            ((iteratedCovGrad (I := I) g₀ 2 2 l
              (ccInputSlotSwapField (I := I) (M := M) g₀)).toSection x)) ≤
          ∑ l ∈ Finset.range (i + 1), SW l := by
        refine le_trans (Finset.sum_le_sum fun l _ => hSW l x) ?_
        refine Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (by omega)) ?_
        exact fun l _ _ => hSW_nn l
      have hLi' := hL i' (by omega)
      have hswap_nn : 0 ≤ ∑ l ∈ Finset.range (i + 1 - i'),
          riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + l) x
            ((iteratedCovGrad (I := I) g₀ 2 2 l
              (ccInputSlotSwapField (I := I) (M := M) g₀)).toSection x) :=
        Finset.sum_nonneg fun l _ =>
          riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 2 (2 + l) x _
      calc riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i') x
              ((iteratedCovGrad (I := I) g₀ 2 2 i'
                (linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M)
                  g₀ g₁)).toSection x) *
            ∑ l ∈ Finset.range (i + 1 - i'),
              riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + l) x
                ((iteratedCovGrad (I := I) g₀ 2 2 l
                  (ccInputSlotSwapField (I := I) (M := M) g₀)).toSection x)
          ≤ (CL i' * pJetGridWindow b i) * (∑ l ∈ Finset.range (i + 1), SW l) :=
            mul_le_mul hLi' hswapsum hswap_nn (mul_nonneg (hCL_nn i') hPJW_nn)
        _ = CL i' * ((∑ l ∈ Finset.range (i + 1), SW l) * pJetGridWindow b i) := by ring
    have hconv : pJetGridWindow b i ≤
        ((i : ℝ) + 3) * Combinatorics.boundedFactorGridWindow b (i + 2) (i + 3) := by
      calc pJetGridWindow b i
          = ∑ k ∈ Finset.range (i + 3), Combinatorics.antidiagonalTupleGrid b k := rfl
        _ ≤ ∑ k ∈ Finset.range (i + 3),
              Combinatorics.boundedFactorGridWindow b (i + 2) (i + 3) := by
            refine Finset.sum_le_sum (fun k hk => ?_)
            rw [Finset.mem_range] at hk
            exact Combinatorics.antidiagonalTupleGrid_le_boundedFactorGridWindow b hb_nn
              (by omega) (by omega)
        _ = ((i : ℝ) + 3) * Combinatorics.boundedFactorGridWindow b (i + 2) (i + 3) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            push_cast
            ring
    have hmid : (1 / 4 : ℝ) * (2 * riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
          ((iteratedCovGrad (I := I) g₀ 2 2 i
            (linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M)
              g₀ g₁)).toSection x)
        + 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
          ((iteratedCovGrad (I := I) g₀ 2 2 i
            (ccOperatorFieldComp (I := I) (M := M) g₀ 2 2 2
              (linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁)
              (ccInputSlotSwapField (I := I) (M := M) g₀))).toSection x)) ≤
        ((1 / 2 : ℝ) * CL i +
          (1 / 2 : ℝ) * (diagonalGridGrowthFactor (E := E) i * (∑ i' ∈ Finset.range (i + 1), CL i')
            *
            (∑ l ∈ Finset.range (i + 1), SW l))) * pJetGridWindow b i := by
      nlinarith only [hLi, hApp]
    refine le_trans hmid ?_
    have hC0_nn : 0 ≤ (1 / 2 : ℝ) * CL i +
        (1 / 2 : ℝ) * (diagonalGridGrowthFactor (E := E) i * (∑ i' ∈ Finset.range (i + 1), CL i') *
          (∑ l ∈ Finset.range (i + 1), SW l)) := by
      have h2 : 0 ≤ ∑ i' ∈ Finset.range (i + 1), CL i' :=
        Finset.sum_nonneg fun i' _ => hCL_nn i'
      have h3 : 0 ≤ ∑ l ∈ Finset.range (i + 1), SW l :=
        Finset.sum_nonneg fun l _ => hSW_nn l
      have h4 : 0 ≤ diagonalGridGrowthFactor (E := E) i := operatorFieldApplicationGdiag_nonneg (E := E) i
      have h1 : 0 ≤ CL i := hCL_nn i
      positivity
    calc ((1 / 2 : ℝ) * CL i +
          (1 / 2 : ℝ) * (diagonalGridGrowthFactor (E := E) i * (∑ i' ∈ Finset.range (i + 1), CL i')
            *
            (∑ l ∈ Finset.range (i + 1), SW l))) * pJetGridWindow b i
        ≤ ((1 / 2 : ℝ) * CL i +
            (1 / 2 : ℝ) * (diagonalGridGrowthFactor (E := E) i *
              (∑ i' ∈ Finset.range (i + 1), CL i') *
              (∑ l ∈ Finset.range (i + 1), SW l))) *
            (((i : ℝ) + 3) * Combinatorics.boundedFactorGridWindow b (i + 2) (i + 3)) :=
          mul_le_mul_of_nonneg_left hconv hC0_nn
      _ = ((i : ℝ) + 3) * ((1 / 2 : ℝ) * CL i +
            (1 / 2 : ℝ) * (diagonalGridGrowthFactor (E := E) i *
              (∑ i' ∈ Finset.range (i + 1), CL i') *
              (∑ l ∈ Finset.range (i + 1), SW l))) *
            Combinatorics.boundedFactorGridWindow b (i + 2) (i + 3) := by ring

theorem riemannianFiberNormSq_iteratedCovGrad_linRicciOrder0RiemannHalfBackgroundDiffCombSymm_gridWindow_le
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P)
          δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
            ((iteratedCovGrad (I := I) g₀ 2 2 i
              (ccInputSlotSymm (I := I) (M := M) g₀
                (linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
                  + (1 / 2 : ℝ) • (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁
                      - ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀)))).toSection
              x) ≤
          C i * Combinatorics.boundedFactorGridWindow
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 2) (i + 3) := by
  classical
  obtain ⟨CQ, hCQ_nn, hCQ⟩ :=
    ricciOrderZeroAACommCoeffField_input_symm_jet_norm_sq_le_gridWindow
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨CB, hCB_nn, hCB⟩ :=
    backgroundRicciCommutatorDiffDecompositionRemainderField_input_symm_jet_norm_sq_le_gridWindow
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨CL, hCL_nn, hCL⟩ :=
    riemannianFiberNormSq_iteratedCovGrad_linRicciConnectionDifferenceOrder0CoeffInputSymm_gridWindow_le
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨CK, hCK_nn, hCK⟩ :=
    decompositionKernelContractionField_input_symm_jet_norm_sq_le_gridWindow
      (I := I) (M := M) g₀ hδ₀
  let C : ℕ → ℝ := fun i => 8 * CQ i + 8 * CB i + 4 * CL i + 2 * CK i
  have hC : ∀ i, 0 ≤ C i := by
    intro i
    dsimp [C]
    have := hCQ_nn i
    have := hCB_nn i
    have := hCL_nn i
    have := hCK_nn i
    linarith
  apply Exists.intro C
  apply And.intro hC
  intro g₁ P htie δ hδ_le hδ0 hbound i x
  let b : ℕ → ℝ := fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
    ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)
  have hb_nn : ∀ l, 0 ≤ b l := fun l =>
    riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l) x _
  have hPsymm' : ∀ (y : M) (v w : TangentSpace I y),
      smoothCcTensorBilinForm (I := I) g₀ (ccTensor02Symm (I := I) (M := M) g₀ P) y v w =
      smoothCcTensorBilinForm (I := I) g₀ (ccTensor02Symm (I := I) (M := M) g₀ P) y w v := by
    intro y v w
    rw [smoothCcTensorBilinForm_ccTensor02Symm (I := I) (M := M) g₀ P y v w,
      smoothCcTensorBilinForm_ccTensor02Symm (I := I) (M := M) g₀ P y w v,
      ccTensorBilinSymm_apply, ccTensorBilinSymm_apply]
    ring
  have htie' : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w +
        ccTensorBilinSymm (I := I) g₀ (ccTensor02Symm (I := I) (M := M) g₀ P) y v w := by
    intro y v w
    rw [show ccTensorBilinSymm (I := I) g₀ (ccTensor02Symm (I := I) (M := M) g₀ P) y v w =
        (1 / 2 : ℝ) * (smoothCcTensorBilinForm (I := I) g₀ (ccTensor02Symm (I := I) (M := M) g₀ P) y
          v w
          + smoothCcTensorBilinForm (I := I) g₀ (ccTensor02Symm (I := I) (M := M) g₀ P) y w v)
            from by
      rw [ccTensorBilinSymm_apply]]
    rw [smoothCcTensorBilinForm_ccTensor02Symm (I := I) (M := M) g₀ P y v w,
      smoothCcTensorBilinForm_ccTensor02Symm (I := I) (M := M) g₀ P y w v,
      ccTensorBilinSymm_apply, ccTensorBilinSymm_apply, htie y v w,
      ccTensorBilinSymm_apply]
    ring
  rw [linearizedRicciConnectionDifferenceOrder0RiemannHalfBackgroundDiffCombInputSymm_eq_residualFieldSum
    (I := I) (M := M) g₀ g₁ (ccTensor02Symm (I := I) (M := M) g₀ P) htie' hPsymm']
  let Q : TensorRSSpace 2 (2 + i) I x :=
    (iteratedCovGrad (I := I) g₀ 2 2 i
      (ccInputSlotSymm (I := I) (M := M) g₀
        (ricciOrderZeroAACommCoeffField (I := I) (M := M) g₀ g₁))).toSection x
  let B : TensorRSSpace 2 (2 + i) I x :=
    (iteratedCovGrad (I := I) g₀ 2 2 i
      (ccInputSlotSymm (I := I) (M := M) g₀
        (backgroundRicciCommutatorDiffDecompositionRemainderField (I := I) (M := M) g₀ g₁))).toSection x
  let L : TensorRSSpace 2 (2 + i) I x :=
    (iteratedCovGrad (I := I) g₀ 2 2 i
      (ccInputSlotSymm (I := I) (M := M) g₀
        (linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁))).toSection x
  let K : TensorRSSpace 2 (2 + i) I x :=
    (iteratedCovGrad (I := I) g₀ 2 2 i
      (ccInputSlotSymm (I := I) (M := M) g₀
        (decompositionKernelContractionField (I := I) (M := M) g₀ g₁
          (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ P))
          (Equiv.swap (0 : Fin 4) 2) (Equiv.swap (1 : Fin 4) 3)
          (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) 1))).toSection x
  have hsec : (iteratedCovGrad (I := I) g₀ 2 2 i
      (ccInputSlotSymm (I := I) (M := M) g₀
          (ricciOrderZeroAACommCoeffField (I := I) (M := M) g₀ g₁)
        + ccInputSlotSymm (I := I) (M := M) g₀
            (backgroundRicciCommutatorDiffDecompositionRemainderField (I := I) (M := M) g₀ g₁)
        + ccInputSlotSymm (I := I) (M := M) g₀
            (linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁)
        + ccInputSlotSymm (I := I) (M := M) g₀
            (decompositionKernelContractionField (I := I) (M := M) g₀ g₁
              (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ P))
              (Equiv.swap (0 : Fin 4) 2) (Equiv.swap (1 : Fin 4) 3)
              (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) 1))).toSection x =
      (((iteratedCovGrad (I := I) g₀ 2 2 i
          (ccInputSlotSymm (I := I) (M := M) g₀
            (ricciOrderZeroAACommCoeffField (I := I) (M := M) g₀ g₁))).toSection x
        + (iteratedCovGrad (I := I) g₀ 2 2 i
            (ccInputSlotSymm (I := I) (M := M) g₀
              (backgroundRicciCommutatorDiffDecompositionRemainderField (I := I) (M := M) g₀
                g₁))).toSection x)
        + (iteratedCovGrad (I := I) g₀ 2 2 i
            (ccInputSlotSymm (I := I) (M := M) g₀
              (linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M)
                g₀ g₁))).toSection x)
        + (iteratedCovGrad (I := I) g₀ 2 2 i
            (ccInputSlotSymm (I := I) (M := M) g₀
              (decompositionKernelContractionField (I := I) (M := M) g₀ g₁
                (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ P))
                (Equiv.swap (0 : Fin 4) 2) (Equiv.swap (1 : Fin 4) 3)
                (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) 1))).toSection x := by
    rw [iteratedCovGrad_add (I := I) g₀ 2 2 i _ _, iteratedCovGrad_add (I := I) g₀ 2 2 i _ _,
      iteratedCovGrad_add (I := I) g₀ 2 2 i _ _, SmoothCcTensor.toSection_add,
      SmoothCcTensor.toSection_add, SmoothCcTensor.toSection_add]
    rfl
  rw [hsec]
  change riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x (((Q + B) + L) + K) ≤
    C i *
      Combinatorics.boundedFactorGridWindow b (i + 2) (i + 3)
  have p1 := riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 2 (2 + i) x
    ((Q + B) + L) K
  have p2 := riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 2 (2 + i) x
    (Q + B) L
  have p3 := riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 2 (2 + i) x
    Q B
  have hjets_mono : Combinatorics.boundedFactorGridWindow b (i + 1) (i + 3) ≤
      Combinatorics.boundedFactorGridWindow b (i + 2) (i + 3) :=
    Combinatorics.boundedFactorGridWindow_mono b hb_nn (by omega) (le_refl _)
  have hQ' : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
      Q ≤
      CQ i * Combinatorics.boundedFactorGridWindow b (i + 2) (i + 3) :=
    le_trans (hCQ g₁ P htie hδ_le hδ0 hbound i x)
      (mul_le_mul_of_nonneg_left hjets_mono (hCQ_nn i))
  have hB' : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
      B ≤
      CB i * Combinatorics.boundedFactorGridWindow b (i + 2) (i + 3) :=
    le_trans (hCB g₁ P htie hδ_le hδ0 hbound i x)
      (mul_le_mul_of_nonneg_left hjets_mono (hCB_nn i))
  have hL' : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x L ≤
      CL i * Combinatorics.boundedFactorGridWindow b (i + 2) (i + 3) :=
    hCL g₁ P htie hδ_le hδ0 hbound i x
  have hK' : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x K ≤
      CK i * Combinatorics.boundedFactorGridWindow b (i + 2) (i + 3) :=
    hCK g₁ P htie hδ_le hδ0 hbound i x
  linarith


theorem riemannianFiberNormSq_iteratedCovGrad_linRicciOrder0RiemannHalfCombInputSymm_gridWindow_le
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P)
          δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
            ((iteratedCovGrad (I := I) g₀ 2 2 i
              (ccInputSlotSymm (I := I) (M := M) g₀
                (linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
                  + (1 / 2 : ℝ) • ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁))).toSection
              x) ≤
          C i * Combinatorics.boundedFactorGridWindow
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 2) (i + 3) := by
  classical
  obtain ⟨C1, hC1_nn, hgrid1⟩ :=
    riemannianFiberNormSq_iteratedCovGrad_linRicciOrder0RiemannHalfBackgroundDiffCombSymm_gridWindow_le
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨cbg, hcbg_nn, hcbg⟩ :=
    exists_riemannianFiberNormSq_iteratedCovGrad_fixedCoeffField_bound (I := I) (M := M) g₀
      (ccInputSlotSymm (I := I) (M := M) g₀
        ((1 / 2 : ℝ) • ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀))
  refine ⟨fun i => 2 * C1 i + 2 * cbg i,
    fun i => by have := hC1_nn i; have := hcbg_nn i; linarith, ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hbound i x
  have hb_nn : ∀ l : ℕ, 0 ≤ riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
      ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x) :=
    fun l => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l) x _
  have hW_ge1 : 1 ≤ Combinatorics.boundedFactorGridWindow
      (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
        ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 2) (i + 3) :=
    Combinatorics.one_le_boundedFactorGridWindow _ hb_nn (by omega)
  have harg : linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
      + (1 / 2 : ℝ) • ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁ =
      (linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
        + (1 / 2 : ℝ) • (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁
            - ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀))
      + (1 / 2 : ℝ) • ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀ := by
    rw [smul_sub]
    abel
  have hsec : (iteratedCovGrad (I := I) g₀ 2 2 i
      (ccInputSlotSymm (I := I) (M := M) g₀
        (linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
          + (1 / 2 : ℝ) • ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁))).toSection x =
      (iteratedCovGrad (I := I) g₀ 2 2 i
        (ccInputSlotSymm (I := I) (M := M) g₀
          (linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
            + (1 / 2 : ℝ) • (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁
                - ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀)))).toSection x
      + (iteratedCovGrad (I := I) g₀ 2 2 i
          (ccInputSlotSymm (I := I) (M := M) g₀
            ((1 / 2 : ℝ) • ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀))).toSection x := by
    rw [show ccInputSlotSymm (I := I) (M := M) g₀
        (linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
          + (1 / 2 : ℝ) • ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁) =
        ccInputSlotSymm (I := I) (M := M) g₀
          (linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
            + (1 / 2 : ℝ) • (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁
                - ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀))
        + ccInputSlotSymm (I := I) (M := M) g₀
            ((1 / 2 : ℝ) • ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀) from by
      rw [harg, ccInputSlotSymm_add]]
    rw [iteratedCovGrad_add (I := I) g₀ 2 2 i _ _, SmoothCcTensor.toSection_add]
    rfl
  rw [hsec]
  refine le_trans (riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 2 (2 + i) x _ _) ?_
  have h1 := hgrid1 g₁ P htie hδ_le hδ0 hbound i x
  have h2 : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
      ((iteratedCovGrad (I := I) g₀ 2 2 i
        (ccInputSlotSymm (I := I) (M := M) g₀
          ((1 / 2 : ℝ) • ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀))).toSection x) ≤
      cbg i * Combinatorics.boundedFactorGridWindow
        (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
          ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 2) (i + 3) := by
    refine le_trans (hcbg i x) ?_
    nth_rewrite 1 [← mul_one (cbg i)]
    exact mul_le_mul_of_nonneg_left hW_ge1 (hcbg_nn i)
  rw [show (2 * C1 i + 2 * cbg i) * Combinatorics.boundedFactorGridWindow
      (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
        ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 2) (i + 3) =
      2 * (C1 i * Combinatorics.boundedFactorGridWindow
        (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
          ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 2) (i + 3))
      + 2 * (cbg i * Combinatorics.boundedFactorGridWindow
        (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
          ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 2) (i + 3)) from by ring]
  linarith


theorem riemannianFiberNormSq_iteratedCovGrad_linRicciOrder0RiemannHalfCombInputAsymmRem_diagGrid_le
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P)
          δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
            ((iteratedCovGrad (I := I) g₀ 2 2 i
              ((linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
                  + (1 / 2 : ℝ) • ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁)
                - ccInputSlotSymm (I := I) (M := M) g₀
                  (linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
                    + (1 / 2 : ℝ) • ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁))).toSection
              x) ≤
          C i * ∑ k ∈ Finset.range (i + 3),
            ∑ n ∈ Finset.range (k + 1),
              ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
                ∏ m : Fin n,
                  riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                    ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x) := by
  classical
  obtain ⟨C0, hC0_nn, hC0⟩ :=
    riemannianFiberNormSq_iteratedCovGrad_linearizedRicciConnectionDifferenceOrder0Coeff_diagGrid_le
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨CD, hCD_nn, hCD⟩ :=
    exists_ricciOrderZeroRiemannCoeff_sub_covariant_jet_bound
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨cbg, hcbg_nn, hcbg⟩ :=
    exists_riemannianFiberNormSq_iteratedCovGrad_fixedCoeffField_bound (I := I) (M := M) g₀
      (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀)
  obtain ⟨csw, hcsw_nn, hcsw⟩ :=
    exists_riemannianFiberNormSq_iteratedCovGrad_fixedCoeffField_bound (I := I) (M := M) g₀
      (ccInputSlotSwapField (I := I) (M := M) g₀)
  refine ⟨fun i => 1 / 2 * (2 * C0 i + CD i + cbg i)
      + 1 / 2 * (diagonalGridGrowthFactor (E := E) i *
        ((∑ n ∈ Finset.range (i + 1), (2 * C0 n + CD n + cbg n)) *
          ∑ l ∈ Finset.range (i + 1), csw l)),
    fun i => ?_, ?_⟩
  · have h1 : (0 : ℝ) ≤ 2 * C0 i + CD i + cbg i := by
      have := hC0_nn i; have := hCD_nn i; have := hcbg_nn i; linarith
    have h2 : (0 : ℝ) ≤ diagonalGridGrowthFactor (E := E) i *
        ((∑ n ∈ Finset.range (i + 1), (2 * C0 n + CD n + cbg n)) *
          ∑ l ∈ Finset.range (i + 1), csw l) :=
      mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) i)
        (mul_nonneg
          (Finset.sum_nonneg (fun n _ => by
            have := hC0_nn n; have := hCD_nn n; have := hcbg_nn n; linarith))
          (Finset.sum_nonneg (fun l _ => hcsw_nn l)))
    linarith
  intro g₁ P htie δ hδ_le hδ0 hbound i x
  have hb : ∀ j : ℕ, 0 ≤ riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
      ((iteratedCovGrad (I := I) g₀ 0 2 j P).toSection x) :=
    fun j => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + j) x _
  rw [← pJetGridWindow_eq_tripleSum (I := I) (M := M) g₀ P x i]
  have hW1 : 1 ≤ pJetGridWindow
      (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
        ((iteratedCovGrad (I := I) g₀ 0 2 j P).toSection x)) i :=
    one_le_pJetGridWindow _ hb i
  have hW_nn : 0 ≤ pJetGridWindow
      (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
        ((iteratedCovGrad (I := I) g₀ 0 2 j P).toSection x)) i :=
    le_trans zero_le_one hW1
  have hG : ∀ n : ℕ, n ≤ i →
      riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + n) x
          ((iteratedCovGrad (I := I) g₀ 2 2 n
            (linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
              + (1 / 2 : ℝ) • ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁)).toSection
            x) ≤
        (2 * C0 n + CD n + cbg n) *
          pJetGridWindow (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
            ((iteratedCovGrad (I := I) g₀ 0 2 j P).toSection x)) i := by
    intro n hn
    have hWmono : pJetGridWindow
        (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
          ((iteratedCovGrad (I := I) g₀ 0 2 j P).toSection x)) n ≤
        pJetGridWindow (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
          ((iteratedCovGrad (I := I) g₀ 0 2 j P).toSection x)) i :=
      pJetGridWindow_mono _ hb hn
    have hO0 : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + n) x
        ((iteratedCovGrad (I := I) g₀ 2 2 n
          (linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁)).toSection x) ≤
        C0 n * pJetGridWindow (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
          ((iteratedCovGrad (I := I) g₀ 0 2 j P).toSection x)) n := by
      rw [pJetGridWindow_eq_tripleSum (I := I) (M := M) g₀ P x n]
      exact hC0 g₁ P htie hδ_le hδ0 hbound n x
    have hbgd : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + n) x
        ((iteratedCovGrad (I := I) g₀ 2 2 n
          (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁
            - ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀)).toSection x) ≤
        CD n * pJetGridWindow (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
          ((iteratedCovGrad (I := I) g₀ 0 2 j P).toSection x)) n := by
      rw [pJetGridWindow_eq_tripleSum (I := I) (M := M) g₀ P x n]
      exact hCD g₁ P htie hδ_le hδ0 hbound n x
    have hfix : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + n) x
        ((iteratedCovGrad (I := I) g₀ 2 2 n
          (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀)).toSection x) ≤ cbg n :=
      hcbg n x
    have hsec2 : (iteratedCovGrad (I := I) g₀ 2 2 n
        (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁)).toSection x =
        (iteratedCovGrad (I := I) g₀ 2 2 n
          (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁
            - ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀)).toSection x
        + (iteratedCovGrad (I := I) g₀ 2 2 n
            (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀)).toSection x := by
      conv_lhs => rw [show ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁ =
        (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁
          - ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀)
        + ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀ from by abel]
      rw [iteratedCovGrad_add (I := I) g₀ 2 2 n _ _, SmoothCcTensor.toSection_add]
      rfl
    have hV : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + n) x
        ((iteratedCovGrad (I := I) g₀ 2 2 n
          (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁)).toSection x) ≤
        2 * (CD n * pJetGridWindow (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0
            (2 + j) x ((iteratedCovGrad (I := I) g₀ 0 2 j P).toSection x)) n)
          + 2 * cbg n := by
      rw [hsec2]
      refine le_trans (riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 2 (2 + n) x _ _) ?_
      linarith [hbgd, hfix]
    have hsm : (iteratedCovGrad (I := I) g₀ 2 2 n
        ((1 / 2 : ℝ) • ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁)).toSection x =
        (1 / 2 : ℝ) • ((iteratedCovGrad (I := I) g₀ 2 2 n
          (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁)).toSection x) := by
      rw [iteratedCovGrad_smul_real (I := I) g₀ 2 2 n (1 / 2 : ℝ)
        (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁), SmoothCcTensor.toSection_smul]
      rfl
    have hsecG : (iteratedCovGrad (I := I) g₀ 2 2 n
        (linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
          + (1 / 2 : ℝ) • ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁)).toSection x =
        (iteratedCovGrad (I := I) g₀ 2 2 n
          (linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁)).toSection x
        + (iteratedCovGrad (I := I) g₀ 2 2 n
            ((1 / 2 : ℝ) • ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁)).toSection x := by
      rw [iteratedCovGrad_add (I := I) g₀ 2 2 n _ _, SmoothCcTensor.toSection_add]
      rfl
    rw [hsecG, hsm]
    refine le_trans (riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 2 (2 + n) x _ _) ?_
    rw [riemannianFiberNormSq_smul_value (I := I) (M := M) g₀ 2 (2 + n) x (1 / 2 : ℝ) _,
      show (1 / 2 : ℝ) ^ 2 = 1 / 4 from by norm_num]
    have e1 : C0 n * pJetGridWindow (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0
        (2 + j) x ((iteratedCovGrad (I := I) g₀ 0 2 j P).toSection x)) n ≤
        C0 n * pJetGridWindow (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
          ((iteratedCovGrad (I := I) g₀ 0 2 j P).toSection x)) i :=
      mul_le_mul_of_nonneg_left hWmono (hC0_nn n)
    have e2 : CD n * pJetGridWindow (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0
        (2 + j) x ((iteratedCovGrad (I := I) g₀ 0 2 j P).toSection x)) n ≤
        CD n * pJetGridWindow (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
          ((iteratedCovGrad (I := I) g₀ 0 2 j P).toSection x)) i :=
      mul_le_mul_of_nonneg_left hWmono (hCD_nn n)
    have e3 : cbg n ≤ cbg n * pJetGridWindow (fun j => riemannianFiberNormSq (I := I) (M := M)
        g₀ 0 (2 + j) x ((iteratedCovGrad (I := I) g₀ 0 2 j P).toSection x)) i :=
      le_mul_of_one_le_right (hcbg_nn n) hW1
    linarith [hO0, hV, e1, e2, e3]
  have hXb : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
      ((iteratedCovGrad (I := I) g₀ 2 2 i
        (ccOperatorFieldComp (I := I) (M := M) g₀ 2 2 2
          (linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
            + (1 / 2 : ℝ) • ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁)
          (ccInputSlotSwapField (I := I) (M := M) g₀))).toSection x) ≤
      diagonalGridGrowthFactor (E := E) i *
        ((∑ n ∈ Finset.range (i + 1), (2 * C0 n + CD n + cbg n)) *
          ∑ l ∈ Finset.range (i + 1), csw l) *
        pJetGridWindow (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
          ((iteratedCovGrad (I := I) g₀ 0 2 j P).toSection x)) i := by
    refine le_trans
      (riemannianFiberNormSq_iteratedCovGrad_ccTensorCompose_diagonalProductGrid_leftFactor_le
      (I := I) (M := M) g₀ i 2 2 2
      (linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
        + (1 / 2 : ℝ) • ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁)
      (ccInputSlotSwapField (I := I) (M := M) g₀) x) ?_
    have hterm : ∀ n ∈ Finset.range (i + 1),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + n) x
            ((iteratedCovGrad (I := I) g₀ 2 2 n
              (linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
                + (1 / 2 : ℝ) • ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁)).toSection
              x) *
          ∑ l ∈ Finset.range (i + 1 - n),
            riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + l) x
              ((iteratedCovGrad (I := I) g₀ 2 2 l
                (ccInputSlotSwapField (I := I) (M := M) g₀)).toSection x) ≤
        ((2 * C0 n + CD n + cbg n) * ∑ l ∈ Finset.range (i + 1), csw l) *
          pJetGridWindow (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
            ((iteratedCovGrad (I := I) g₀ 0 2 j P).toSection x)) i := by
      intro n hn
      rw [Finset.mem_range] at hn
      have h1 := hG n (by omega)
      have h2 : (∑ l ∈ Finset.range (i + 1 - n),
          riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + l) x
            ((iteratedCovGrad (I := I) g₀ 2 2 l
              (ccInputSlotSwapField (I := I) (M := M) g₀)).toSection x)) ≤
          ∑ l ∈ Finset.range (i + 1), csw l := by
        refine le_trans (Finset.sum_le_sum (fun l _ => hcsw l x)) ?_
        refine Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.mpr (by omega)) ?_
        intro l _ _
        exact hcsw_nn l
      have hsw_nn : 0 ≤ ∑ l ∈ Finset.range (i + 1 - n),
          riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + l) x
            ((iteratedCovGrad (I := I) g₀ 2 2 l
              (ccInputSlotSwapField (I := I) (M := M) g₀)).toSection x) :=
        Finset.sum_nonneg (fun l _ =>
          riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 2 (2 + l) x _)
      have hKW_nn : 0 ≤ (2 * C0 n + CD n + cbg n) *
          pJetGridWindow (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
            ((iteratedCovGrad (I := I) g₀ 0 2 j P).toSection x)) i :=
        mul_nonneg (by have := hC0_nn n; have := hCD_nn n; have := hcbg_nn n; linarith) hW_nn
      calc riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + n) x
            ((iteratedCovGrad (I := I) g₀ 2 2 n
              (linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
                + (1 / 2 : ℝ) • ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁)).toSection
              x) *
            ∑ l ∈ Finset.range (i + 1 - n),
              riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + l) x
                ((iteratedCovGrad (I := I) g₀ 2 2 l
                  (ccInputSlotSwapField (I := I) (M := M) g₀)).toSection x)
          ≤ ((2 * C0 n + CD n + cbg n) *
              pJetGridWindow (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
                ((iteratedCovGrad (I := I) g₀ 0 2 j P).toSection x)) i) *
              ∑ l ∈ Finset.range (i + 1), csw l :=
            mul_le_mul h1 h2 hsw_nn hKW_nn
        _ = ((2 * C0 n + CD n + cbg n) * ∑ l ∈ Finset.range (i + 1), csw l) *
              pJetGridWindow (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
                ((iteratedCovGrad (I := I) g₀ 0 2 j P).toSection x)) i := by
            ring
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm)
      (operatorFieldApplicationGdiag_nonneg (E := E) i)) (le_of_eq ?_)
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    ring
  rw [sub_ccInputSlotSymm_eq_half_smul_sub_ccOperatorFieldComp (I := I) (M := M) g₀
    (linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
      + (1 / 2 : ℝ) • ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁)]
  have hmain : (iteratedCovGrad (I := I) g₀ 2 2 i
      ((1 / 2 : ℝ) • (linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
          + (1 / 2 : ℝ) • ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁
        - ccOperatorFieldComp (I := I) (M := M) g₀ 2 2 2
          (linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
            + (1 / 2 : ℝ) • ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁)
          (ccInputSlotSwapField (I := I) (M := M) g₀)))).toSection x =
      (1 / 2 : ℝ) • ((iteratedCovGrad (I := I) g₀ 2 2 i
        (linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
            + (1 / 2 : ℝ) • ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁
          - ccOperatorFieldComp (I := I) (M := M) g₀ 2 2 2
            (linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
              + (1 / 2 : ℝ) • ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁)
            (ccInputSlotSwapField (I := I) (M := M) g₀))).toSection x) := by
    rw [iteratedCovGrad_smul_real (I := I) g₀ 2 2 i (1 / 2 : ℝ) _,
      SmoothCcTensor.toSection_smul]
    rfl
  rw [hmain, riemannianFiberNormSq_smul_value (I := I) (M := M) g₀ 2 (2 + i) x (1 / 2 : ℝ) _,
    show (1 / 2 : ℝ) ^ 2 = 1 / 4 from by norm_num]
  have hsub : (iteratedCovGrad (I := I) g₀ 2 2 i
      (linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
          + (1 / 2 : ℝ) • ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁
        - ccOperatorFieldComp (I := I) (M := M) g₀ 2 2 2
          (linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
            + (1 / 2 : ℝ) • ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁)
          (ccInputSlotSwapField (I := I) (M := M) g₀))).toSection x =
      (iteratedCovGrad (I := I) g₀ 2 2 i
        (linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
          + (1 / 2 : ℝ) • ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁)).toSection x
      - (iteratedCovGrad (I := I) g₀ 2 2 i
          (ccOperatorFieldComp (I := I) (M := M) g₀ 2 2 2
            (linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
              + (1 / 2 : ℝ) • ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁)
            (ccInputSlotSwapField (I := I) (M := M) g₀))).toSection x := by
    rw [iteratedCovGrad_sub (I := I) g₀ 2 2 i _ _, SmoothCcTensor.toSection_sub]
    rfl
  rw [hsub]
  refine le_trans (mul_le_mul_of_nonneg_left
    (riemannianFiberNormSq_sub_le (I := I) (M := M) g₀ 2 (2 + i) x _ _)
    (by norm_num : (0 : ℝ) ≤ 1 / 4)) ?_
  have hGi := hG i le_rfl
  linarith [hGi, hXb]


theorem linearizedRicciConnectionDifferenceOrder0RiemannHalfCombination_perOrder_l2_tameEnvelope
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (_hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        ∀ (i : ℕ), i ≤ a →
          ‖iteratedCovGrad (I := I) g₀ 2 2 i
              (linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
                + (1 / 2 : ℝ) • ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁)‖ ^ 2 ≤
            K i * (1 + ∑ j ∈ Finset.range (i + 2),
              ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
  classical
  obtain ⟨CS, hCS_nn, hgridS⟩ :=
    riemannianFiberNormSq_iteratedCovGrad_linRicciOrder0RiemannHalfCombInputSymm_gridWindow_le
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨CG, hCG_nn, hgridG⟩ :=
    riemannianFiberNormSq_iteratedCovGrad_linRicciOrder0RiemannHalfCombInputAsymmRem_diagGrid_le
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨Kflat, hKflat_nn, hKflat⟩ :=
    boundedFactorGridWindow_integral_ballUniform_flat_allOrders
      (I := I) (M := M) g₀ a ha_super hR
  obtain ⟨Kt, hKt_nn, hKt⟩ :=
    antidiagonalTupleGrid_integral_ballUniform_tameWindow (I := I) (M := M) g₀ a ha_super hR
  refine ⟨fun i => 2 * (CS i * ((1 + R ^ 2) * Kflat (i + 1)))
      + 2 * (CG i * ((1 + R ^ 2) * ∑ k ∈ Finset.range (i + 3), Kt k)),
    fun i => by
      have h1 : (0 : ℝ) ≤ CS i * ((1 + R ^ 2) * Kflat (i + 1)) :=
        mul_nonneg (hCS_nn i) (mul_nonneg (by positivity) (hKflat_nn (i + 1)))
      have h2 : (0 : ℝ) ≤ CG i * ((1 + R ^ 2) * ∑ k ∈ Finset.range (i + 3), Kt k) :=
        mul_nonneg (hCG_nn i) (mul_nonneg (by positivity)
          (Finset.sum_nonneg (fun k _ => hKt_nn k)))
      linarith, ?_⟩
  intro g₁ P δ hδ_le hδ htie hPball i hi
  have hwin_nn : 0 ≤ ∑ j ∈ Finset.range (i + 2),
      ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  by_cases hM : Nonempty M
  · obtain ⟨x₀⟩ := hM
    have hδ0 : 0 ≤ δ := by
      obtain ⟨v, hv⟩ : ∃ v : TangentSpace I x₀, v ≠ 0 := by
        have : Nontrivial (TangentSpace I x₀) := by
          have hfr : 0 < Module.finrank ℝ (TangentSpace I x₀) := by
            have heq : Module.finrank ℝ (TangentSpace I x₀) = Module.finrank ℝ E := rfl
            rw [heq]; exact Nat.pos_of_ne_zero (NeZero.ne _)
          exact Module.nontrivial_of_finrank_pos hfr
        exact exists_ne 0
      have hpos : 0 < g₀.inner x₀ v v := g₀.pos x₀ v hv
      have hbound := hδ x₀ v v
      have hsqrt_pos : 0 < Real.sqrt (g₀.inner x₀ v v) := Real.sqrt_pos.mpr hpos
      have habs_nn : 0 ≤ |ccTensorBilinSymm (I := I) g₀ P x₀ v v| := abs_nonneg _
      by_contra hδc
      have hδc' : δ < 0 := lt_of_not_ge hδc
      have hrhs_neg : δ * Real.sqrt (g₀.inner x₀ v v) * Real.sqrt (g₀.inner x₀ v v) < 0 := by
        have h1 : δ * Real.sqrt (g₀.inner x₀ v v) < 0 := mul_neg_of_neg_of_pos hδc' hsqrt_pos
        exact mul_neg_of_neg_of_pos h1 hsqrt_pos
      linarith [le_trans habs_nn hbound]
    obtain ⟨hWint₀, hWbound₀⟩ := hKflat P hPball (i + 1)
    have hWint : MeasureTheory.Integrable
        (fun x => Combinatorics.boundedFactorGridWindow
          (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
            ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 2) (i + 4))
        (riemannianVolumeMeasure (I := I) (M := M) g₀) := hWint₀
    have hWbound : (∫ x, Combinatorics.boundedFactorGridWindow
          (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
            ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 2) (i + 4)
          ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤
        Kflat (i + 1) * (1 + ∑ j ∈ Finset.range (i + 3),
          ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := hWbound₀
    have hsplit : linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
        + (1 / 2 : ℝ) • ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁ =
        ccInputSlotSymm (I := I) (M := M) g₀
          (linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
            + (1 / 2 : ℝ) • ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁)
        + ((linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
            + (1 / 2 : ℝ) • ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁)
          - ccInputSlotSymm (I := I) (M := M) g₀
            (linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
              + (1 / 2 : ℝ) • ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁)) := by
      abel
    have hF_int : MeasureTheory.Integrable
        (fun x => 2 * (CS i * Combinatorics.boundedFactorGridWindow
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 2) (i + 4))
          + 2 * (CG i * ∑ k ∈ Finset.range (i + 3),
              ∑ n ∈ Finset.range (k + 1),
                ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
                  ∏ m : Fin n,
                    riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                      ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)))
        (riemannianVolumeMeasure (I := I) (M := M) g₀) := by
      refine MeasureTheory.Integrable.fun_add ?_ ?_
      · exact (hWint.const_mul (CS i)).const_mul 2
      · exact ((MeasureTheory.integrable_finsetSum _
          (fun k hk => (hKt P hPball k).1)).const_mul (CG i)).const_mul 2
    have key := normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g₀ 2 (2 + i)
      (iteratedCovGrad (I := I) g₀ 2 2 i
        (linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
          + (1 / 2 : ℝ) • ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁))
      (fun x => 2 * (CS i * Combinatorics.boundedFactorGridWindow
          (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
            ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 2) (i + 4))
        + 2 * (CG i * ∑ k ∈ Finset.range (i + 3),
            ∑ n ∈ Finset.range (k + 1),
              ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
                ∏ m : Fin n,
                  riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                    ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)))
      hF_int
      (fun x => by
        have hsec : (iteratedCovGrad (I := I) g₀ 2 2 i
            (linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
              + (1 / 2 : ℝ) • ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁)).toSection x =
            (iteratedCovGrad (I := I) g₀ 2 2 i
              (ccInputSlotSymm (I := I) (M := M) g₀
                (linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
                  + (1 / 2 : ℝ) • ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁))).toSection x
            + (iteratedCovGrad (I := I) g₀ 2 2 i
                ((linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
                    + (1 / 2 : ℝ) • ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁)
                  - ccInputSlotSymm (I := I) (M := M) g₀
                    (linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
                      + (1 / 2 : ℝ) • ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀
                        g₁))).toSection x := by
          conv_lhs => rw [hsplit]
          rw [iteratedCovGrad_add (I := I) g₀ 2 2 i _ _, SmoothCcTensor.toSection_add]
          rfl
        rw [hsec]
        refine le_trans
          (riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 2 (2 + i) x _ _) ?_
        have h1 := hgridS g₁ P htie hδ_le hδ0 hδ i x
        have hb_nn : ∀ l : ℕ, 0 ≤ riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
            ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x) :=
          fun l => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l) x _
        have h1' := le_trans h1 (mul_le_mul_of_nonneg_left
          (Combinatorics.boundedFactorGridWindow_mono
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) hb_nn
            (le_refl (i + 2)) (by omega : i + 3 ≤ i + 4)) (hCS_nn i))
        have h2 := hgridG g₁ P htie hδ_le hδ0 hδ i x
        linarith)
    refine le_trans key ?_
    rw [MeasureTheory.integral_add ((hWint.const_mul (CS i)).const_mul 2)
        (((MeasureTheory.integrable_finsetSum _
          (fun k hk => (hKt P hPball k).1)).const_mul (CG i)).const_mul 2),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_finsetSum _ (fun k hk => (hKt P hPball k).1)]
    have htopP : ‖iteratedCovGrad (I := I) g₀ 0 2 (i + 2) P‖ ≤ R :=
      hPball (i + 2) (by omega)
    have hlayer : ∀ k ∈ Finset.range (i + 3),
        (∫ x, ∑ n ∈ Finset.range (k + 1),
            ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
              ∏ m : Fin n,
                riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                  ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)
          ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤
        Kt k * ((1 + R ^ 2) * (1 + ∑ j ∈ Finset.range (i + 2),
          ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2)) := by
      intro k hk
      rw [Finset.mem_range] at hk
      refine le_trans (hKt P hPball k).2 ?_
      refine mul_le_mul_of_nonneg_left ?_ (hKt_nn k)
      have hsub : ∑ j ∈ Finset.range (k + 1), ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 ≤
          ∑ j ∈ Finset.range (i + 3), ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono ?_) (fun j _ _ => sq_nonneg _)
        omega
      have htail : ∑ j ∈ Finset.range (i + 3), ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 =
          (∑ j ∈ Finset.range (i + 2), ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2)
            + ‖iteratedCovGrad (I := I) g₀ 0 2 (i + 2) P‖ ^ 2 := by
        rw [Finset.sum_range_succ]
      have htop_sq : ‖iteratedCovGrad (I := I) g₀ 0 2 (i + 2) P‖ ^ 2 ≤ R ^ 2 := by
        have := norm_nonneg (iteratedCovGrad (I := I) g₀ 0 2 (i + 2) P)
        nlinarith only [htopP, this, hR]
      nlinarith only [hwin_nn, htop_sq, hsub, htail, sq_nonneg R]
    have hsum_le : ∑ k ∈ Finset.range (i + 3),
        (∫ x, ∑ n ∈ Finset.range (k + 1),
            ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
              ∏ m : Fin n,
                riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                  ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)
          ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤
        (∑ k ∈ Finset.range (i + 3), Kt k) * ((1 + R ^ 2) * (1 + ∑ j ∈ Finset.range (i + 2),
          ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2)) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum hlayer
    have hS_le : CS i * ∫ x, Combinatorics.boundedFactorGridWindow
        (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
          ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 2) (i + 4)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g₀) ≤
        CS i * (((1 + R ^ 2) * Kflat (i + 1)) * (1 + ∑ j ∈ Finset.range (i + 2),
          ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2)) := by
      refine mul_le_mul_of_nonneg_left (le_trans hWbound ?_) (hCS_nn i)
      have htail : ∑ j ∈ Finset.range (i + 3), ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 =
          (∑ j ∈ Finset.range (i + 2), ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2)
            + ‖iteratedCovGrad (I := I) g₀ 0 2 (i + 2) P‖ ^ 2 := by
        rw [Finset.sum_range_succ]
      have htop_sq : ‖iteratedCovGrad (I := I) g₀ 0 2 (i + 2) P‖ ^ 2 ≤ R ^ 2 := by
        have := norm_nonneg (iteratedCovGrad (I := I) g₀ 0 2 (i + 2) P)
        nlinarith only [htopP, this, hR]
      have habs : 1 + ∑ j ∈ Finset.range (i + 3),
          ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 ≤
          (1 + R ^ 2) * (1 + ∑ j ∈ Finset.range (i + 2),
            ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
        nlinarith only [hwin_nn, htop_sq, htail, sq_nonneg R]
      calc Kflat (i + 1) * (1 + ∑ j ∈ Finset.range (i + 3),
              ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2)
          ≤ Kflat (i + 1) * ((1 + R ^ 2) * (1 + ∑ j ∈ Finset.range (i + 2),
              ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left habs (hKflat_nn (i + 1))
        _ = ((1 + R ^ 2) * Kflat (i + 1)) * (1 + ∑ j ∈ Finset.range (i + 2),
              ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by ring
    have hG_le : CG i * ∑ k ∈ Finset.range (i + 3),
        (∫ x, ∑ n ∈ Finset.range (k + 1),
            ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
              ∏ m : Fin n,
                riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                  ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)
          ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤
        CG i * ((∑ k ∈ Finset.range (i + 3), Kt k) *
          ((1 + R ^ 2) * (1 + ∑ j ∈ Finset.range (i + 2),
            ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2))) :=
      mul_le_mul_of_nonneg_left hsum_le (hCG_nn i)
    nlinarith only [hS_le, hG_le]
  · have hM' : IsEmpty M := not_nonempty_iff.mp hM
    have hz : ‖iteratedCovGrad (I := I) g₀ 2 2 i
        (linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
          + (1 / 2 : ℝ) • ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁)‖ = 0 := by
      rw [SmoothCcTensor.norm_def, tensorL2Norm_def, tensorL2Inner,
        MeasureTheory.integral_of_isEmpty, Real.sqrt_zero]
    rw [hz]
    have h1 : (0 : ℝ) ≤ CS i * ((1 + R ^ 2) * Kflat (i + 1)) :=
      mul_nonneg (hCS_nn i) (mul_nonneg (by positivity) (hKflat_nn (i + 1)))
    have h2 : (0 : ℝ) ≤ CG i * ((1 + R ^ 2) * ∑ k ∈ Finset.range (i + 3), Kt k) :=
      mul_nonneg (hCG_nn i) (mul_nonneg (by positivity)
        (Finset.sum_nonneg (fun k _ => hKt_nn k)))
    nlinarith only [hwin_nn, h1, h2]


theorem exists_correctionTerm0Field_metricPerturbationPath_jetL2_tameEnvelope
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (_hδ'_le : δ' ≤ δ₀)
        (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ'),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ≤ R) →
        ∀ (i : ℕ), i ≤ a → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
          ‖iteratedCovGrad (I := I) g₀ 2 2 i
              (linearizedRicciConnectionDifferenceOrder0Coeff (I := I) g₀ T T' hδ hδ' s
                - linearizedRicciOrderZeroBaseCoeff (I := I) g₀ T T' hδ hδ' s
                + (3 / 2 : ℝ) • ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
                - ricciOrderZeroCurvCoeff (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))‖ ^ 2 ≤
            K i * (1 + ∑ j ∈ Finset.range (i + 2),
              (‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
                ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) := by
  classical
  obtain ⟨K0, hK0_nn, hK0⟩ :=
    linearizedRicciConnectionDifferenceOrder0RiemannHalfCombination_perOrder_l2_tameEnvelope
      (I := I) (M := M) g₀ a ha_super hR hδ₀
  refine ⟨K0, hK0_nn, ?_⟩
  intro T T' δ hδ_le hδ δ' hδ'_le hδ' hTball hT'ball i hi s hs
  have hs0 : (0 : ℝ) ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2
  have h1ms : (0 : ℝ) ≤ 1 - s := by linarith
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le hδ₀
  have hδ'_lt : δ' < 1 := lt_of_le_of_lt hδ'_le hδ₀
  have hδP : metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ (convexPerturbation (I := I) g₀ T T' s))
      ((1 - s) * δ' + s * δ) :=
    convexPerturbation_gFibreOpBound (I := I) (M := M) g₀ T T' hδ hδ' hs0 hs1
  have hδP_le : (1 - s) * δ' + s * δ ≤ δ₀ := by
    have e1 : (1 - s) * δ' ≤ (1 - s) * δ₀ := mul_le_mul_of_nonneg_left hδ'_le h1ms
    have e2 : s * δ ≤ s * δ₀ := mul_le_mul_of_nonneg_left hδ_le hs0
    have e3 : (1 - s) * δ₀ + s * δ₀ = δ₀ := by ring
    linarith [e1, e2, e3]
  have htie : ∀ (y : M) (v w : TangentSpace I y),
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s).inner y v w =
        g₀.inner y v w +
          ccTensorBilinSymm (I := I) g₀ (convexPerturbation (I := I) g₀ T T' s) y v w :=
    fun y v w =>
      metricPerturbationPath_inner_of_mem (I := I) g₀ T T' hδ hδ'
        (Icc_subset_metricPerturbationPathDomain hδ_lt hδ'_lt hs) y v w
  have hPball : ∀ j : ℕ, j ≤ a + 2 →
      ‖iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)‖ ≤ R := by
    intro j hj
    have heq : iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)
        = (1 - s) • iteratedCovGrad (I := I) g₀ 0 2 j T'
          + s • iteratedCovGrad (I := I) g₀ 0 2 j T := by
      rw [show convexPerturbation (I := I) g₀ T T' s = (1 - s) • T' + s • T from rfl,
        iteratedCovGrad_add, iteratedCovGrad_smul_real, iteratedCovGrad_smul_real]
    rw [heq]
    calc ‖(1 - s) • iteratedCovGrad (I := I) g₀ 0 2 j T'
            + s • iteratedCovGrad (I := I) g₀ 0 2 j T‖
        ≤ ‖(1 - s) • iteratedCovGrad (I := I) g₀ 0 2 j T'‖
            + ‖s • iteratedCovGrad (I := I) g₀ 0 2 j T‖ := norm_add_le _ _
      _ = (1 - s) * ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖
            + s * ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg h1ms, abs_of_nonneg hs0]
      _ ≤ (1 - s) * R + s * R :=
          add_le_add (mul_le_mul_of_nonneg_left (hT'ball j hj) h1ms)
            (mul_le_mul_of_nonneg_left (hTball j hj) hs0)
      _ = R := by ring
  have hwin : ∀ j : ℕ,
      ‖iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2 ≤
        ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
          ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2 := by
    intro j
    have heq : iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)
        = (1 - s) • iteratedCovGrad (I := I) g₀ 0 2 j T'
          + s • iteratedCovGrad (I := I) g₀ 0 2 j T := by
      rw [show convexPerturbation (I := I) g₀ T T' s = (1 - s) • T' + s • T from rfl,
        iteratedCovGrad_add, iteratedCovGrad_smul_real, iteratedCovGrad_smul_real]
    have hy_nn : 0 ≤ (1 - s) * ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖
        + s * ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ :=
      add_nonneg (mul_nonneg h1ms (norm_nonneg _)) (mul_nonneg hs0 (norm_nonneg _))
    have hnorm_le : ‖iteratedCovGrad (I := I) g₀ 0 2 j
          (convexPerturbation (I := I) g₀ T T' s)‖ ≤
        (1 - s) * ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖
          + s * ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ := by
      rw [heq]
      calc ‖(1 - s) • iteratedCovGrad (I := I) g₀ 0 2 j T'
              + s • iteratedCovGrad (I := I) g₀ 0 2 j T‖
          ≤ ‖(1 - s) • iteratedCovGrad (I := I) g₀ 0 2 j T'‖
              + ‖s • iteratedCovGrad (I := I) g₀ 0 2 j T‖ := norm_add_le _ _
        _ = (1 - s) * ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖
              + s * ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg h1ms, abs_of_nonneg hs0]
    nlinarith only [mul_le_mul hnorm_le hnorm_le (norm_nonneg
        (iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s))) hy_nn,
      mul_nonneg (mul_nonneg hs0 h1ms)
        (sq_nonneg (‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ -
          ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖)),
      mul_nonneg h1ms (sq_nonneg ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖),
      mul_nonneg hs0 (sq_nonneg ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖)]
  rw [correctionTerm0Combination_eq_order0_add_halfRiemann (I := I) (M := M) g₀ T T' hδ hδ' s]
  have hmain := hK0 (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
    (convexPerturbation (I := I) g₀ T T' s) hδP_le hδP htie hPball i hi
  refine le_trans hmain ?_
  have hwinsum : ∑ j ∈ Finset.range (i + 2),
      ‖iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2 ≤
      ∑ j ∈ Finset.range (i + 2),
        (‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
          ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2) :=
    Finset.sum_le_sum (fun j _ => hwin j)
  exact mul_le_mul_of_nonneg_left (by linarith [hwinsum]) (hK0_nn i)

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/RicciLinearization/CovariantJetDecomposition/CorrectionFields/TameEnvelope.lean ======
