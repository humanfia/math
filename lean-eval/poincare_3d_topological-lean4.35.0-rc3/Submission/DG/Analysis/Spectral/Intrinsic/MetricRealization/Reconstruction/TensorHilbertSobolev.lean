-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/Regularity/SmoothRepresentativeUniformSobolevBound.lean, DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/Regularity/SpectralSeriesSecondOrderSobolev.lean, DifferentialGeometry/Analysis/Spectral/Intrinsic/MetricRealization/Reconstruction/TensorHilbertSobolev.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Component.ArbitraryOrderSobolevBound
import Submission.DG.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Regularity.SmoothRepresentativeSecondOrderSobolev
import Submission.DG.Analysis.Spectral.Tensor.SobolevScale.Defs
import Submission.DG.Analysis.Spectral.Intrinsic.MetricRealization.Positivity.PositiveDefinitePerturbation
import Submission.DG.Analysis.Parabolic.DeTurckRicci.RHS.Section
import Submission.DG.Tensor.Multilinear.Bundle.Evaluation
import Submission.DG.Geometry.Connection.TensorNabla.Differentiability.Cotangent
import Submission.DG.Geometry.Curvature.CurvatureOperator.Bounds.CovariantTwoTensor.FrameExpansion
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.OperatorField.Bounds.SingleSlotFiberNorm

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/Regularity/SmoothRepresentativeUniformSobolevBound.lean ======
section

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature

noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Sobolev.Tensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

section MainResults


namespace EigenvectorManifoldAggregate

variable (g : SmoothRiemannianMetric I M) (r s : ℕ) (k : ℕ)

private noncomputable def perChartCompConstant
    (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) : ℝ :=
  Classical.choose
    (eigenvector_chartComponent_wkpNorm_arbitrary (I := I) (M := M)
      g r s (2 * k) α (Idx, Jdx))

omit [CompleteSpace E] in
private lemma perChartCompConstant_nonneg
    (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    0 ≤ perChartCompConstant (I := I) (M := M) g r s k α Idx Jdx :=
  (Classical.choose_spec
    (eigenvector_chartComponent_wkpNorm_arbitrary (I := I) (M := M)
      g r s (2 * k) α (Idx, Jdx))).1

omit [CompleteSpace E] in
private lemma perChartCompConstant_bound
    (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (2 * k) 2
        (eigenvectorChartComponentFun (I := I) (M := M)
          g r s i α (Idx, Jdx))
        (chartTargetEuclid (I := I) (M := M) α)
      ≤ ENNReal.ofReal
          (perChartCompConstant (I := I) (M := M)
              g r s k α Idx Jdx *
            (i.fst.val)⁻¹ ^ (2 * k + 1)) *
        ENNReal.ofReal
          ‖tensorResolventEigenbasisVec
            (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M)
              g r s) i‖ :=
  (Classical.choose_spec
    (eigenvector_chartComponent_wkpNorm_arbitrary (I := I) (M := M)
      g r s (2 * k) α (Idx, Jdx))).2 i

private noncomputable def aggregateConstant : ℝ :=
  ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
    ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
      ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
        perChartCompConstant (I := I) (M := M) g r s k α Idx Jdx

omit [CompleteSpace E] in
private lemma aggregateConstant_nonneg :
    0 ≤ aggregateConstant (I := I) (M := M) g r s k := by
  classical
  unfold aggregateConstant
  refine Finset.sum_nonneg fun α _ => ?_
  refine Finset.sum_nonneg fun Idx _ => ?_
  refine Finset.sum_nonneg fun Jdx _ => ?_
  exact perChartCompConstant_nonneg
    (I := I) (M := M) g r s k α Idx Jdx

end EigenvectorManifoldAggregate

open EigenvectorManifoldAggregate

omit [CompleteSpace E] in
private lemma tensorChartComp_eigenvectorSmooth_wkpNorm_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (k : ℕ) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (2 * k) 2
        (tensorChartComp (I := I) (M := M) g r s
          (eigenvectorSmooth (I := I) (M := M) g r s i) α Idx Jdx)
        (chartTargetEuclid (I := I) (M := M) α)
      ≤ ENNReal.ofReal
          (perChartCompConstant (I := I) (M := M)
              g r s k α Idx Jdx *
            (i.fst.val)⁻¹ ^ (2 * k + 1)) *
        ENNReal.ofReal
          ‖tensorResolventEigenbasisVec
            (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M)
              g r s) i‖ := by
  have h_ae :
      tensorChartComp (I := I) (M := M) g r s
          (eigenvectorSmooth (I := I) (M := M) g r s i) α Idx Jdx
        =ᵐ[(volume : Measure EuclN).restrict
            (chartTargetEuclid (I := I) (M := M) α)]
      eigenvectorChartComponentFun (I := I) (M := M) g r s i α
        (Idx, Jdx) :=
    eigenvectorSmooth_tensorChartComp_aeEq_chartComponentFun
      (I := I) (M := M) g r s i α Idx Jdx
  have h_eq :
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (2 * k) 2
          (tensorChartComp (I := I) (M := M) g r s
            (eigenvectorSmooth (I := I) (M := M) g r s i)
            α Idx Jdx)
          (chartTargetEuclid (I := I) (M := M) α) =
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (2 * k) 2
          (eigenvectorChartComponentFun (I := I) (M := M)
            g r s i α (Idx, Jdx))
          (chartTargetEuclid (I := I) (M := M) α) :=
    wkpNorm_congr_ae (d := Module.finrank ℝ E)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (chartTargetEuclid_isOpen (I := I) (M := M) α) h_ae
  rw [h_eq]
  exact perChartCompConstant_bound
    (I := I) (M := M) g r s k α Idx Jdx i

omit [CompleteSpace E] in
private lemma chartTerm_eigenvectorSmooth_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (k : ℕ) (α : M)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    (∑ Idx : Fin r → Fin (Module.finrank ℝ E),
        ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (2 * k) 2
            (tensorChartComp (I := I) (M := M) g r s
              (eigenvectorSmooth (I := I) (M := M) g r s i)
              α Idx Jdx)
            (chartTargetEuclid (I := I) (M := M) α))
      ≤ ENNReal.ofReal
          ((∑ Idx : Fin r → Fin (Module.finrank ℝ E),
              ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
                perChartCompConstant (I := I) (M := M)
                  g r s k α Idx Jdx)
            * (i.fst.val)⁻¹ ^ (2 * k + 1)) *
        ENNReal.ofReal
          ‖tensorResolventEigenbasisVec
            (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M)
              g r s) i‖ := by
  classical
  have hμ_inv_nn : (0 : ℝ) ≤ (i.fst.val)⁻¹ :=
    le_trans zero_le_one
      (sharpDiff_eigen_inv_one_le (I := I) (M := M) g r s i)
  have hμ_pow_nn : (0 : ℝ) ≤ (i.fst.val)⁻¹ ^ (2 * k + 1) :=
    pow_nonneg hμ_inv_nn _
  have h_double_le :
      ∀ Idx : Fin r → Fin (Module.finrank ℝ E),
      ∀ _hIdx : Idx ∈ (Finset.univ : Finset (Fin r → Fin (Module.finrank ℝ E))),
        (∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
            iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (2 * k) 2
              (tensorChartComp (I := I) (M := M) g r s
                (eigenvectorSmooth (I := I) (M := M) g r s i)
                α Idx Jdx)
              (chartTargetEuclid (I := I) (M := M) α))
          ≤ (∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
              ENNReal.ofReal
                (perChartCompConstant
                  (I := I) (M := M) g r s k α Idx Jdx *
                    (i.fst.val)⁻¹ ^ (2 * k + 1))) *
              ENNReal.ofReal
                ‖tensorResolventEigenbasisVec
                  (I := I) (M := M)
                  (tensorResolventL2_isCompactOperator (I := I) (M := M)
                    g r s) i‖ := by
    intro Idx _hIdx
    refine le_trans (Finset.sum_le_sum (fun Jdx _ =>
      tensorChartComp_eigenvectorSmooth_wkpNorm_le
        (I := I) (M := M) g r s k α Idx Jdx i)) ?_
    rw [← Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum h_double_le) ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (zero_le)
  have h_inner :
      ∀ Idx : Fin r → Fin (Module.finrank ℝ E),
      ∀ _hIdx : Idx ∈ (Finset.univ : Finset (Fin r → Fin (Module.finrank ℝ E))),
        (∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
            ENNReal.ofReal
              (perChartCompConstant (I := I) (M := M)
                  g r s k α Idx Jdx *
                (i.fst.val)⁻¹ ^ (2 * k + 1))) =
          ENNReal.ofReal
            ((∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
              perChartCompConstant (I := I) (M := M)
                g r s k α Idx Jdx) *
              (i.fst.val)⁻¹ ^ (2 * k + 1)) := by
    intro Idx _hIdx
    rw [Finset.sum_mul]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun Jdx _ =>
      mul_nonneg (perChartCompConstant_nonneg
        (I := I) (M := M) g r s k α Idx Jdx) hμ_pow_nn)]
  rw [Finset.sum_congr rfl h_inner]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun Idx _ =>
    mul_nonneg
      (Finset.sum_nonneg (fun Jdx _ =>
        perChartCompConstant_nonneg
          (I := I) (M := M) g r s k α Idx Jdx)) hμ_pow_nn)]
  have h_eq :
      (∑ Idx : Fin r → Fin (Module.finrank ℝ E),
          (∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
            perChartCompConstant (I := I) (M := M)
              g r s k α Idx Jdx) *
            (i.fst.val)⁻¹ ^ (2 * k + 1)) =
        (∑ Idx : Fin r → Fin (Module.finrank ℝ E),
          ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
            perChartCompConstant (I := I) (M := M)
              g r s k α Idx Jdx) *
          (i.fst.val)⁻¹ ^ (2 * k + 1) := by
    rw [Finset.sum_mul]
  rw [h_eq]

omit [CompleteSpace E] in
theorem eigenvectorSmooth_wtwokTwoNorm_le_uniform
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (i : TensorEigenIdx (I := I) (M := M) g r s),
        wtwokTwoNorm (I := I) (M := M) g k
            (eigenvectorSmooth (I := I) (M := M) g r s i)
          ≤ ENNReal.ofReal (C * (i.fst.val)⁻¹ ^ (2 * k + 1)) *
            ENNReal.ofReal
              ‖tensorResolventEigenbasisVec
                (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i‖ := by
  classical
  refine ⟨aggregateConstant (I := I) (M := M) g r s k,
    aggregateConstant_nonneg (I := I) (M := M) g r s k,
    fun i => ?_⟩
  have hμ_inv_nn : (0 : ℝ) ≤ (i.fst.val)⁻¹ :=
    le_trans zero_le_one
      (sharpDiff_eigen_inv_one_le (I := I) (M := M) g r s i)
  have hμ_pow_nn : (0 : ℝ) ≤ (i.fst.val)⁻¹ ^ (2 * k + 1) :=
    pow_nonneg hμ_inv_nn _
  rw [wtwokTwoNorm_eq_finset_sum (I := I) (M := M) g k
    (eigenvectorSmooth (I := I) (M := M) g r s i)]
  refine le_trans (Finset.sum_le_sum
    (fun α _hα => chartTerm_eigenvectorSmooth_le
      (I := I) (M := M) g r s k α i)) ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (zero_le)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun α _ =>
    mul_nonneg
      (Finset.sum_nonneg (fun Idx _ =>
        Finset.sum_nonneg (fun Jdx _ =>
          perChartCompConstant_nonneg
            (I := I) (M := M) g r s k α Idx Jdx))) hμ_pow_nn)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Finset.sum_mul]
  exact le_of_eq rfl

end MainResults

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/Regularity/SmoothRepresentativeUniformSobolevBound.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/Regularity/SpectralSeriesSecondOrderSobolev.lean ======
section

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature


noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Sobolev.Tensor
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

namespace TensorHsSmoothRepresentative

variable (g : SmoothRiemannianMetric I M) (r s : ℕ)

open scoped Classical in
omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma sum_basisVec_coeff_apply
    (σ : ℝ) (S : Finset (TensorEigenIdx (I := I) (M := M) g r s))
    (T : TensorHs (I := I) (M := M) g r s σ)
    (j : TensorEigenIdx (I := I) (M := M) g r s) :
    (∑ i ∈ S, T.coeff i •
        tensorHsBasisVec (I := I) (M := M)
          (g := g) (r := r) (s := s) σ i).coeff j =
      ∑ i ∈ S, (if j = i then T.coeff i else 0) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert i A hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih,
        TensorHs.add_coeff]
      simp only [TensorHs.smul_coeff, tensorHsBasisVec_coeff,
        mul_ite, mul_one, mul_zero]

end TensorHsSmoothRepresentative

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHs_eq_finset_sum_of_finite_support
    {g : SmoothRiemannianMetric I M} {r s : ℕ}
    {σ : ℝ} (T : TensorHs (I := I) (M := M) g r s σ)
    (hT_fs : (Function.support T.coeff).Finite) :
    T = ∑ i ∈ hT_fs.toFinset, T.coeff i •
      tensorHsBasisVec (I := I) (M := M)
        (g := g) (r := r) (s := s) σ i := by
  classical
  refine TensorHs.ext ?_
  funext j
  rw [TensorHsSmoothRepresentative.sum_basisVec_coeff_apply
    (I := I) (M := M) g r s σ hT_fs.toFinset T j]
  by_cases hj_support : j ∈ Function.support T.coeff
  · have hj_mem : j ∈ hT_fs.toFinset := hT_fs.mem_toFinset.mpr hj_support
    have h_isolate :
        ∑ i ∈ hT_fs.toFinset, (if j = i then T.coeff i else 0) =
          (if j = j then T.coeff j else 0) := by
      refine Finset.sum_eq_single_of_mem j hj_mem ?_
      intro i _ hij
      simp [Ne.symm hij]
    rw [h_isolate]
    simp
  · have hzero : T.coeff j = 0 := by
      by_contra hne
      exact hj_support (Function.mem_support.mpr hne)
    have h_rhs_zero :
        ∑ i ∈ hT_fs.toFinset,
            (if j = i then T.coeff i else (0 : ℝ)) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro i _hi
      by_cases h : j = i
      · subst h; simp [hzero]
      · simp [h]
    rw [hzero, h_rhs_zero]


namespace TensorHsSmoothRepresentative

variable (g : SmoothRiemannianMetric I M) (r s : ℕ)

private def partialSum_unconditional
    (S : Finset (TensorEigenIdx (I := I) (M := M) g r s))
    (c : TensorEigenIdx (I := I) (M := M) g r s → ℝ) :
    SmoothCcTensor g r s :=
  ∑ i ∈ S, c i • eigenvectorSmooth (I := I) (M := M) g r s i

omit [CompleteSpace E] in
private lemma partialSum_empty_unconditional
    (c : TensorEigenIdx (I := I) (M := M) g r s → ℝ) :
    partialSum_unconditional (I := I) (M := M) g r s (∅ :
      Finset (TensorEigenIdx (I := I) (M := M) g r s)) c =
      (0 : SmoothCcTensor g r s) := by
  unfold partialSum_unconditional; simp

open scoped Classical in
omit [CompleteSpace E] in
private lemma partialSum_insert_unconditional
    {S : Finset (TensorEigenIdx (I := I) (M := M) g r s)}
    {j : TensorEigenIdx (I := I) (M := M) g r s} (hj : j ∉ S)
    (c : TensorEigenIdx (I := I) (M := M) g r s → ℝ) :
    partialSum_unconditional (I := I) (M := M) g r s (insert j S) c =
      c j • eigenvectorSmooth (I := I) (M := M) g r s j +
        partialSum_unconditional (I := I) (M := M) g r s S c := by
  unfold partialSum_unconditional; rw [Finset.sum_insert hj]

omit [CompleteSpace E] in
private lemma partialSum_memWtwokTwo_unconditional
    (k : ℕ)
    (S : Finset (TensorEigenIdx (I := I) (M := M) g r s))
    (c : TensorEigenIdx (I := I) (M := M) g r s → ℝ) :
    MemWtwokTwo (I := I) (M := M) g k
      (partialSum_unconditional (I := I) (M := M) g r s S c) := by
  classical
  induction S using Finset.induction with
  | empty =>
      rw [partialSum_empty_unconditional (I := I) (M := M) g r s c]
      exact MemWtwokTwo_zero_section (I := I) (M := M) g k
  | insert j A hj ih =>
      rw [partialSum_insert_unconditional (I := I) (M := M) g r s hj c]
      refine MemWtwokTwo_add (I := I) (M := M) g ?_ ih
      exact MemWtwokTwo_smul (I := I) (M := M) g (c j)
        (tensorEigenvector_memWtwokTwo (I := I) (M := M) g r s j k)

end TensorHsSmoothRepresentative

noncomputable def tensorHsSmoothRepr
    {g : SmoothRiemannianMetric I M} {r s : ℕ}
    {σ : ℝ} (T : TensorHs (I := I) (M := M) g r s σ)
    (hT_fs : (Function.support T.coeff).Finite) :
    SmoothCcTensor g r s :=
  TensorHsSmoothRepresentative.partialSum_unconditional (I := I) (M := M) g r s
    hT_fs.toFinset T.coeff

omit [CompleteSpace E] in
theorem tensorHsSmoothRepr_eq
    {g : SmoothRiemannianMetric I M} {r s : ℕ}
    {σ : ℝ} (T : TensorHs (I := I) (M := M) g r s σ)
    (hT_fs : (Function.support T.coeff).Finite) :
    tensorHsSmoothRepr (I := I) (M := M) T hT_fs =
      ∑ i ∈ hT_fs.toFinset,
        T.coeff i •
          eigenvectorSmooth (I := I) (M := M) g r s i := rfl

omit [CompleteSpace E] in
theorem tensorHsSmoothRepr_memWtwokTwo
    {g : SmoothRiemannianMetric I M} {r s : ℕ}
    {σ : ℝ} (T : TensorHs (I := I) (M := M) g r s σ)
    (hT_fs : (Function.support T.coeff).Finite) (k : ℕ) :
    MemWtwokTwo (I := I) (M := M) g k
      (tensorHsSmoothRepr (I := I) (M := M) T hT_fs) :=
  TensorHsSmoothRepresentative.partialSum_memWtwokTwo_unconditional
    (I := I) (M := M) g r s k hT_fs.toFinset T.coeff

omit [CompleteSpace E] in
theorem tensorHsSmoothRepr_toL2
    {g : SmoothRiemannianMetric I M} {r s : ℕ}
    {σ : ℝ} (hσ : 0 ≤ σ) (T : TensorHs (I := I) (M := M) g r s σ)
    (hT_fs : (Function.support T.coeff).Finite) :
    (tensorHsSmoothRepr (I := I) (M := M) T hT_fs :
        TensorL2 r s g) =
      tensorHsToL2 (I := I) (M := M)
        (g := g) (r := r) (s := s)
        (tensorResolventL2_isCompactOperator (I := I) (M := M)
          g r s) hσ T := by
  classical
  rw [tensorHsSmoothRepr_eq (I := I) (M := M) T hT_fs]
  conv_rhs => rw [tensorHs_eq_finset_sum_of_finite_support
    (I := I) (M := M) T hT_fs]
  rw [map_sum]
  refine Eq.symm ?_
  have h_coe :
      ((∑ i ∈ hT_fs.toFinset,
            T.coeff i • eigenvectorSmooth
              (I := I) (M := M) g r s i : SmoothCcTensor g r s) :
          TensorL2 r s g) =
      ∑ i ∈ hT_fs.toFinset,
        ((T.coeff i • eigenvectorSmooth
            (I := I) (M := M) g r s i : SmoothCcTensor g r s) :
          TensorL2 r s g) := by
    rw [show ((∑ i ∈ hT_fs.toFinset,
            T.coeff i • eigenvectorSmooth
              (I := I) (M := M) g r s i : SmoothCcTensor g r s) :
          TensorL2 r s g) =
        SmoothCcTensor.toL2 (g := g) (r := r) (s := s)
          (∑ i ∈ hT_fs.toFinset,
            T.coeff i • eigenvectorSmooth
              (I := I) (M := M) g r s i) from
      (SmoothCcTensor.toL2_apply _).symm]
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro i _hi
    exact SmoothCcTensor.toL2_apply (g := g) (r := r) (s := s)
      (T.coeff i • eigenvectorSmooth (I := I) (M := M) g r s i)
  rw [h_coe]
  refine Finset.sum_congr rfl ?_
  intro i _hi
  rw [map_smul]
  rw [tensorHsToL2_tensorHsBasisVec (I := I) (M := M)
    (h_compact := tensorResolventL2_isCompactOperator
      (I := I) (M := M) g r s) hσ i]
  rw [tensorResolventHilbertEigenbasisSigma_apply
    (I := I) (M := M)
    (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s) i]
  have hcoe_smul :
      ((T.coeff i • eigenvectorSmooth
          (I := I) (M := M) g r s i : SmoothCcTensor g r s) :
        TensorL2 r s g) =
      T.coeff i • ((eigenvectorSmooth
          (I := I) (M := M) g r s i : SmoothCcTensor g r s) :
          TensorL2 r s g) := by
    have h1 :
        ((T.coeff i • eigenvectorSmooth
            (I := I) (M := M) g r s i : SmoothCcTensor g r s) :
          TensorL2 r s g) =
        SmoothCcTensor.toL2 (g := g) (r := r) (s := s)
          (T.coeff i • eigenvectorSmooth
            (I := I) (M := M) g r s i) := by
      rw [SmoothCcTensor.toL2_apply]
    have h2 :
        ((eigenvectorSmooth
            (I := I) (M := M) g r s i : SmoothCcTensor g r s) :
          TensorL2 r s g) =
        SmoothCcTensor.toL2 (g := g) (r := r) (s := s)
          (eigenvectorSmooth (I := I) (M := M) g r s i) := by
      rw [SmoothCcTensor.toL2_apply]
    rw [h1, h2, map_smul]
  rw [hcoe_smul]
  congr 1
  exact (eigenvectorSmooth_toL2 (I := I) (M := M) g r s i).symm

namespace TensorHsSmoothRepresentative

variable (g : SmoothRiemannianMetric I M) (r s : ℕ) (k : ℕ)

omit [CompleteSpace E] in
private lemma summand_wtwokTwoNorm_le_unconditional
    {C : ℝ} (_hC_nn : 0 ≤ C)
    (hC_bound : ∀ i : TensorEigenIdx (I := I) (M := M) g r s,
      wtwokTwoNorm (I := I) (M := M) g k
          (eigenvectorSmooth (I := I) (M := M) g r s i)
        ≤ ENNReal.ofReal (C * (i.fst.val)⁻¹ ^ (2 * k + 1)) *
            ENNReal.ofReal
              ‖tensorResolventEigenbasisVec
                (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i‖)
    (c : TensorEigenIdx (I := I) (M := M) g r s → ℝ)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    wtwokTwoNorm (I := I) (M := M) g k
        (c i • eigenvectorSmooth (I := I) (M := M) g r s i)
      ≤ ENNReal.ofReal |c i| *
          ENNReal.ofReal (C * (i.fst.val)⁻¹ ^ (2 * k + 1)) := by
  have h_mem : MemWtwokTwo (I := I) (M := M) g k
      (eigenvectorSmooth (I := I) (M := M) g r s i) :=
    tensorEigenvector_memWtwokTwo (I := I) (M := M) g r s i k
  have h_smul := wtwokTwoNorm_smul (I := I) (M := M) g (c i) h_mem
  rw [h_smul]
  rw [Real.enorm_eq_ofReal_abs]
  have h_vec_norm :
      ‖tensorResolventEigenbasisVec (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M)
          g r s) i‖ = 1 :=
    (tensorResolventEigenbasisVec_orthonormal (I := I) (M := M)
      (g := g) (r := r) (s := s)
      (tensorResolventL2_isCompactOperator (I := I) (M := M)
        g r s)).norm_eq_one i
  have h_bd : wtwokTwoNorm (I := I) (M := M) g k
        (eigenvectorSmooth (I := I) (M := M) g r s i)
      ≤ ENNReal.ofReal (C * (i.fst.val)⁻¹ ^ (2 * k + 1)) := by
    have h := hC_bound i
    rw [h_vec_norm, ENNReal.ofReal_one, mul_one] at h
    exact h
  exact mul_le_mul_of_nonneg_left h_bd (zero_le)

omit [CompleteSpace E] in
private lemma partialSum_wtwokTwoNorm_le_sum_unconditional
    {C : ℝ} (hC_nn : 0 ≤ C)
    (hC_bound : ∀ i : TensorEigenIdx (I := I) (M := M) g r s,
      wtwokTwoNorm (I := I) (M := M) g k
          (eigenvectorSmooth (I := I) (M := M) g r s i)
        ≤ ENNReal.ofReal (C * (i.fst.val)⁻¹ ^ (2 * k + 1)) *
            ENNReal.ofReal
              ‖tensorResolventEigenbasisVec
                (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i‖)
    (S : Finset (TensorEigenIdx (I := I) (M := M) g r s))
    (c : TensorEigenIdx (I := I) (M := M) g r s → ℝ) :
    wtwokTwoNorm (I := I) (M := M) g k
        (partialSum_unconditional (I := I) (M := M) g r s S c)
      ≤ ∑ i ∈ S, ENNReal.ofReal |c i| *
          ENNReal.ofReal (C * (i.fst.val)⁻¹ ^ (2 * k + 1)) := by
  classical
  induction S using Finset.induction with
  | empty =>
      rw [partialSum_empty_unconditional (I := I) (M := M) g r s c,
        wtwokTwoNorm_zero_section (I := I) (M := M) g k, Finset.sum_empty]
  | insert j A hj ih =>
      rw [partialSum_insert_unconditional (I := I) (M := M) g r s hj c]
      have h_mem_summand : MemWtwokTwo (I := I) (M := M) g k
          (c j • eigenvectorSmooth (I := I) (M := M) g r s j) :=
        MemWtwokTwo_smul (I := I) (M := M) g (c j)
          (tensorEigenvector_memWtwokTwo
            (I := I) (M := M) g r s j k)
      have h_mem_partial : MemWtwokTwo (I := I) (M := M) g k
          (partialSum_unconditional (I := I) (M := M) g r s A c) :=
        partialSum_memWtwokTwo_unconditional (I := I) (M := M) g r s k A c
      have h_tri := wtwokTwoNorm_add_le (I := I) (M := M) g
        h_mem_summand h_mem_partial
      refine le_trans h_tri ?_
      rw [Finset.sum_insert hj]
      have h_sumand_bd :=
        summand_wtwokTwoNorm_le_unconditional (I := I) (M := M) g r s k
          hC_nn hC_bound c j
      exact add_le_add h_sumand_bd ih

end TensorHsSmoothRepresentative

omit [CompleteSpace E] in
theorem tensorHsSmoothRepr_wtwokTwoNorm_le_uniform
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {σ : ℝ} (T : TensorHs (I := I) (M := M) g r s σ)
        (hT_fs : (Function.support T.coeff).Finite),
        wtwokTwoNorm (I := I) (M := M) g k
            (tensorHsSmoothRepr (I := I) (M := M) T hT_fs)
          ≤ ENNReal.ofReal C *
              ENNReal.ofReal (∑ i ∈ hT_fs.toFinset,
                |T.coeff i| * (i.fst.val)⁻¹ ^ (2 * k + 1)) := by
  classical
  obtain ⟨C, hC_nn, hC_bound⟩ :=
    eigenvectorSmooth_wtwokTwoNorm_le_uniform
      (I := I) (M := M) g r s k
  refine ⟨C, hC_nn, ?_⟩
  intro σ T hT_fs
  unfold tensorHsSmoothRepr
  refine le_trans
    (TensorHsSmoothRepresentative.partialSum_wtwokTwoNorm_le_sum_unconditional
      (I := I) (M := M) g r s k hC_nn hC_bound hT_fs.toFinset T.coeff)
    ?_
  have h_eigval_inv_one_le :
      ∀ i : TensorEigenIdx (I := I) (M := M) g r s, (1 : ℝ) ≤ (i.fst.val)⁻¹ :=
    fun i => sharpDiff_eigen_inv_one_le (I := I) (M := M) g r s i
  have h_eigval_inv_nn :
      ∀ i : TensorEigenIdx (I := I) (M := M) g r s, (0 : ℝ) ≤ (i.fst.val)⁻¹ :=
    fun i => le_trans zero_le_one (h_eigval_inv_one_le i)
  have h_pow_nn :
      ∀ i : TensorEigenIdx (I := I) (M := M) g r s,
        (0 : ℝ) ≤ (i.fst.val)⁻¹ ^ (2 * k + 1) :=
    fun i => pow_nonneg (h_eigval_inv_nn i) _
  have h_C_pow_nn :
      ∀ i : TensorEigenIdx (I := I) (M := M) g r s,
        (0 : ℝ) ≤ C * (i.fst.val)⁻¹ ^ (2 * k + 1) :=
    fun i => mul_nonneg hC_nn (h_pow_nn i)
  have h_summand_eq :
      ∀ i : TensorEigenIdx (I := I) (M := M) g r s,
        ENNReal.ofReal |T.coeff i| *
          ENNReal.ofReal (C * (i.fst.val)⁻¹ ^ (2 * k + 1)) =
        ENNReal.ofReal
          (|T.coeff i| * (C * (i.fst.val)⁻¹ ^ (2 * k + 1))) := by
    intro i
    rw [← ENNReal.ofReal_mul (abs_nonneg _)]
  rw [Finset.sum_congr rfl (fun i _hi => h_summand_eq i)]
  have h_summand_nn :
      ∀ i : TensorEigenIdx (I := I) (M := M) g r s,
        (0 : ℝ) ≤ |T.coeff i| * (C * (i.fst.val)⁻¹ ^ (2 * k + 1)) :=
    fun i => mul_nonneg (abs_nonneg _) (h_C_pow_nn i)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _hi => h_summand_nn i)]
  have h_sum_eq :
      ∑ i ∈ hT_fs.toFinset,
          |T.coeff i| * (C * (i.fst.val)⁻¹ ^ (2 * k + 1)) =
        C * ∑ i ∈ hT_fs.toFinset,
          |T.coeff i| * (i.fst.val)⁻¹ ^ (2 * k + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _hi; ring
  rw [h_sum_eq]
  rw [ENNReal.ofReal_mul hC_nn]

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/Regularity/SpectralSeriesSecondOrderSobolev.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Intrinsic/MetricRealization/Reconstruction/TensorHilbertSobolev.lean ======
section

open DifferentialGeometry.TensorMetric (fiberNormSqComponent fiberNormSqSummand fiberNormSqSummand_eq_component_sq)
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor.RicciIdentity
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section


open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle ContinuousLinearMap
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral
namespace MetricRealization


open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance tensorRSRiemannianNormedAddCommGroup_local
    (r s : ℕ) [h : Bundle.RiemannianBundle (fun b : M ↦ Tensor0SBundle.TensorRSSpace r s I b)]
    (b : M) : NormedAddCommGroup (Tensor0SBundle.TensorRSSpace r s I b) :=
  (h.g.toCore b).toNormedAddCommGroupOfTopology
    (h.g.continuousAt b) (h.g.isVonNBounded b)

def ccTensorMultilinear (g : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g 0 2) :
    Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) ∞ 2 :=
  MixedSection.toMultilinearSection (𝕜 := ℝ) (F := E) (IB := I)
    (E := (TangentSpace I : M → Type _)) ∞ T.toSection

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
@[simp] theorem ccTensorMultilinear_apply (g : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g 0 2) (x : M) :
    ccTensorMultilinear (I := I) g T x =
      T.toSection x
        (ContinuousMultilinearMap.constOfIsEmpty ℝ
          (fun _ : Fin 0 => TangentSpace I x) (1 : ℝ)) :=
  rfl

def ccTensorModel (g : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g 0 2) (x : M) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ :=
  Tensor0SSpace.toModel
    (ccTensorMultilinear (I := I) g T x : Tensor0SSpace 2 I x)

def smoothCcTensorBilinForm (g : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g 0 2) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (DifferentialGeometry.Tensor.Multilinear.biForm₂ToModel E).symm (ccTensorModel (I := I) g T x)

abbrev ccTensorBilin (g : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g 0 2) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  smoothCcTensorBilinForm (I := I) g T x

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem ccTensorBilin_apply (g : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g 0 2) (x : M) (v w : TangentSpace I x) :
    smoothCcTensorBilinForm (I := I) g T x v w =
      ccTensorModel (I := I) g T x ![v, w] :=
  DifferentialGeometry.Tensor.Multilinear.biForm₂ToModel_symm_apply E (ccTensorModel (I := I) g T x) v w

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
@[simp] theorem ccTensorBilin_zero (g : SmoothRiemannianMetric I M) (x : M)
    (v w : TangentSpace I x) :
    smoothCcTensorBilinForm (I := I) g (0 : SmoothCcTensor g 0 2) x v w = 0 := by
  rw [ccTensorBilin_apply, ccTensorModel]
  rw [show (ccTensorMultilinear (I := I) g (0 : SmoothCcTensor g 0 2) x :
      Tensor0SSpace 2 I x) =
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
      (0 : SmoothCcTensor g 0 2).toSection x)
      (ContinuousMultilinearMap.constOfIsEmpty ℝ
        (fun _ : Fin 0 => TangentSpace I x) (1 : ℝ)) from rfl]
  rw [show (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
      (0 : SmoothCcTensor g 0 2).toSection x) = 0 from rfl]
  with_unfolding_all
    rfl

attribute [-instance] Tensor0SBundle.tensorRSSpaceNormedAddCommGroup
  Tensor0SBundle.tensorRSSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem ccTensorBilin_abs_le_fibreNorm_mul_sqrt
    (g₀ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2) (x : M)
    (v w : TangentSpace I x) :
    letI : Bundle.RiemannianBundle
        (fun b : M => Tensor0SBundle.TensorRSSpace 0 2 I b) :=
      Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 2
    |smoothCcTensorBilinForm (I := I) g₀ T x v w| ≤
      ‖(T.toSection x : Tensor0SBundle.TensorRSSpace 0 2 I x)‖ *
        Real.sqrt (g₀.inner x v v) * Real.sqrt (g₀.inner x w w) := by
  classical
  let instTens : Bundle.RiemannianBundle
      (fun b : M => Tensor0SBundle.TensorRSSpace 0 2 I b) :=
    Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 2
  obtain ⟨n, e, _hn, horth, hpars, hexpand, hriemannianFiberNormSq⟩ :=
    tangent_frame_expansion (I := I) (M := M) g₀ x
  set B : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
    smoothCcTensorBilinForm (I := I) g₀ T x with hB_def
  set coef : Fin n × Fin n → ℝ :=
    fun p => g₀.inner x (e p.1) v * g₀.inner x (e p.2) w with hcoef_def
  set comp : Fin n × Fin n → ℝ := fun p => B (e p.1) (e p.2) with hcomp_def
  have hexpV : v = ∑ i : Fin n, g₀.inner x (e i) v • e i := hexpand v
  have hexpW : w = ∑ j : Fin n, g₀.inner x (e j) w • e j := hexpand w
  have hvalue : B v w = ∑ p : Fin n × Fin n, coef p * comp p := by
    have hBv : B v = ∑ i : Fin n, g₀.inner x (e i) v • B (e i) := by
      conv_lhs => rw [hexpV]
      rw [map_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [map_smul]
    have hBvw : B v w =
        ∑ i : Fin n, g₀.inner x (e i) v • (B (e i) w) := by
      rw [hBv, sum_apply]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [smul_apply]
    have hBeiw : ∀ i : Fin n, B (e i) w =
        ∑ j : Fin n, g₀.inner x (e j) w • B (e i) (e j) := by
      intro i
      conv_lhs => rw [hexpW]
      rw [map_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [map_smul]
    rw [hBvw]
    have hdouble : (∑ i : Fin n, g₀.inner x (e i) v • (B (e i) w)) =
        ∑ i : Fin n, ∑ j : Fin n,
          (g₀.inner x (e i) v * g₀.inner x (e j) w) • B (e i) (e j) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hBeiw i, Finset.smul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [smul_smul]
    rw [hdouble, ← Fintype.sum_prod_type'
      (f := fun (i j : Fin n) =>
        (g₀.inner x (e i) v * g₀.inner x (e j) w) • B (e i) (e j))]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [hcoef_def, hcomp_def, smul_eq_mul]
  have hCS : (∑ p : Fin n × Fin n, coef p * comp p) ^ 2 ≤
      (∑ p : Fin n × Fin n, coef p ^ 2) * ∑ p : Fin n × Fin n, comp p ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ coef comp
  have hcoefsq : (∑ p : Fin n × Fin n, coef p ^ 2) =
      g₀.inner x v v * g₀.inner x w w := by
    rw [Fintype.sum_prod_type (f := fun p : Fin n × Fin n => coef p ^ 2)]
    rw [show (∑ i : Fin n, ∑ j : Fin n, coef (i, j) ^ 2) =
          (∑ i : Fin n, g₀.inner x (e i) v ^ 2) *
            ∑ j : Fin n, g₀.inner x (e j) w ^ 2 from ?_]
    · rw [hpars v, hpars w]
    · rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      rw [hcoef_def]
      ring
  have hcomp_fiber : ∀ (K : Fin 0 → Fin n) (i j : Fin n),
      comp (i, j) = fiberNormSqComponent (I := I) (M := M) g₀ x 0 2
        (T.toSection x) n e K (![i, j] : Fin 2 → Fin n) := by
    intro K i j
    have hconst : ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 0) ℝ).compContinuousLinearMap
          (fun k : Fin 0 => g₀.inner x (e (K k))) :
          Tensor0SBundle.Tensor0SSpace 0 I x) =
        ContinuousMultilinearMap.constOfIsEmpty ℝ
          (fun _ : Fin 0 => TangentSpace I x) (1 : ℝ) := by
      apply Tensor0SBundle.tensor0SSpace_ext
      intro u
      change ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 0) ℝ).compContinuousLinearMap
          (fun k : Fin 0 => g₀.inner x (e (K k)))) u =
        (ContinuousMultilinearMap.constOfIsEmpty ℝ
          (fun _ : Fin 0 => TangentSpace I x) (1 : ℝ)) u
      rw [show ((ContinuousMultilinearMap.constOfIsEmpty ℝ
            (fun _ : Fin 0 => TangentSpace I x) (1 : ℝ)) u : ℝ) = 1 from rfl]
      change (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 0) ℝ)
          (fun k => g₀.inner x (e (K k)) (u k)) = 1
      rw [ContinuousMultilinearMap.mkPiAlgebra_apply]
      exact Finset.prod_of_isEmpty _
    have hcompij : comp (i, j) = ccTensorModel (I := I) g₀ T x ![e i, e j] := by
      rw [hcomp_def, hB_def]
      exact ccTensorBilin_apply (I := I) g₀ T x (e i) (e j)
    rw [hcompij]
    unfold fiberNormSqComponent
    rw [hconst]
    have htuple : (fun k => e ((![i, j] : Fin 2 → Fin n) k)) =
        (![e i, e j] : Fin 2 → TangentSpace I x) := by
      funext k; fin_cases k <;> rfl
    rw [htuple]
    change ccTensorModel (I := I) g₀ T x ![e i, e j] =
      ((T.toSection x
          (ContinuousMultilinearMap.constOfIsEmpty ℝ
            (fun _ : Fin 0 => TangentSpace I x) (1 : ℝ)))
        ![e i, e j] : ℝ)
    unfold ccTensorModel
    rw [ccTensorMultilinear_apply]
    rfl
  have hcompsq : (∑ p : Fin n × Fin n, comp p ^ 2) =
      ‖(T.toSection x : Tensor0SBundle.TensorRSSpace 0 2 I x)‖ ^ 2 := by
    rw [← riemannianFiberNormSq_eq_bundle_norm_sq (I := I) (M := M) g₀ 0 2 x
      (T.toSection x)]
    rw [hriemannianFiberNormSq (T.toSection x)]
    rw [Fintype.sum_unique (fun K : Fin 0 → Fin n =>
      ∑ J : Fin 2 → Fin n,
        fiberNormSqSummand (I := I) (M := M) g₀ x 0 2 (T.toSection x) n e K J)]
    refine (Fintype.sum_equiv (finTwoArrowEquiv (Fin n))
      (fun J : Fin 2 → Fin n =>
        fiberNormSqSummand (I := I) (M := M) g₀ x 0 2 (T.toSection x) n e
          (default : Fin 0 → Fin n) J)
      (fun p : Fin n × Fin n => comp p ^ 2) ?_).symm
    intro J
    have hJ : (![J 0, J 1] : Fin 2 → Fin n) = J := by
      funext k; fin_cases k <;> rfl
    simp only [finTwoArrowEquiv_apply, Equiv.toFun_as_coe, piFinTwoEquiv_apply]
    rw [fiberNormSqSummand_eq_component_sq,
      hcomp_fiber (default : Fin 0 → Fin n) (J 0) (J 1), hJ]
  have hnorm_nn : 0 ≤ ‖(T.toSection x : Tensor0SBundle.TensorRSSpace 0 2 I x)‖ := norm_nonneg _
  have hvv_nn : 0 ≤ g₀.inner x v v :=
    DifferentialGeometry.metric_inner_self_nonneg (I := I) (M := M) g₀ x v
  have hww_nn : 0 ≤ g₀.inner x w w :=
    DifferentialGeometry.metric_inner_self_nonneg (I := I) (M := M) g₀ x w
  have habs_sq : |B v w| ^ 2 ≤
      ‖(T.toSection x : Tensor0SBundle.TensorRSSpace 0 2 I x)‖ ^ 2 *
        (g₀.inner x v v * g₀.inner x w w) := by
    rw [sq_abs, hvalue]
    calc (∑ p : Fin n × Fin n, coef p * comp p) ^ 2
        ≤ (∑ p : Fin n × Fin n, coef p ^ 2) * ∑ p : Fin n × Fin n, comp p ^ 2 := hCS
      _ = (g₀.inner x v v * g₀.inner x w w) *
            ‖(T.toSection x : Tensor0SBundle.TensorRSSpace 0 2 I x)‖ ^ 2 := by
            rw [hcoefsq, hcompsq]
      _ = ‖(T.toSection x : Tensor0SBundle.TensorRSSpace 0 2 I x)‖ ^ 2 *
            (g₀.inner x v v * g₀.inner x w w) := by ring
  have hrhs_nn : 0 ≤ ‖(T.toSection x : Tensor0SBundle.TensorRSSpace 0 2 I x)‖ *
      Real.sqrt (g₀.inner x v v) * Real.sqrt (g₀.inner x w w) :=
    mul_nonneg (mul_nonneg hnorm_nn (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  rw [← Real.sqrt_sq (abs_nonneg (B v w))]
  rw [show ‖(T.toSection x : Tensor0SBundle.TensorRSSpace 0 2 I x)‖ *
        Real.sqrt (g₀.inner x v v) * Real.sqrt (g₀.inner x w w) =
      Real.sqrt (‖(T.toSection x : Tensor0SBundle.TensorRSSpace 0 2 I x)‖ ^ 2 *
        (g₀.inner x v v * g₀.inner x w w)) from ?_]
  · exact Real.sqrt_le_sqrt habs_sq
  · rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnorm_nn,
      Real.sqrt_mul hvv_nn, mul_assoc]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem ccTensorBilin_scalar_contMDiff (g : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g 0 2)
    (Y W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun x : M => smoothCcTensorBilinForm (I := I) g T x (Y x) (W x)) := by
  have h_eval : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun b : M =>
        Tensor0SSpace.toModel (ccTensorMultilinear (I := I) g T b)
          (fun i : Fin 2 => (![fun b => Y b, fun b => W b] : Fin 2 → ∀ b : M,
            TangentSpace I b) i b)) :=
    TensorMultilinear.contMDiff_section_apply
      (n := 2) (ccTensorMultilinear (I := I) g T)
      (ccTensorMultilinear (I := I) g T).contMDiff
      (![fun b => Y b, fun b => W b])
      (by
        intro i
        fin_cases i
        · exact Y.contMDiff
        · exact W.contMDiff)
  refine h_eval.congr ?_
  intro x
  rw [ccTensorBilin_apply]
  change ccTensorModel (I := I) g T x ![Y x, W x] =
    ccTensorModel (I := I) g T x _
  congr 1
  funext i
  fin_cases i <;> rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem ccTensorBilin_contMDiff (g : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g 0 2) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun b : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun b : M => TangentSpace I b →L[ℝ] TangentSpace I b →L[ℝ] ℝ)
        b (smoothCcTensorBilinForm (I := I) g T b)) := by
  classical
  apply contMDiff_continuousLinearMap_section_of_apply
    (V₂ := fun x : M => TangentSpace I x →L[ℝ] ℝ)
    (φ := fun x : M => smoothCcTensorBilinForm (I := I) g T x)
  intro Y
  apply contMDiff_continuousLinearMap_section_of_apply
    (V₂ := fun _ : M => ℝ)
    (φ := fun x : M => smoothCcTensorBilinForm (I := I) g T x (Y x))
  intro W
  have h_scalar := ccTensorBilin_scalar_contMDiff (I := I) g T Y W
  intro x
  rw [contMDiffAt_section]
  refine (h_scalar.contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards with y
  change smoothCcTensorBilinForm (I := I) g T y (Y y) (W y) =
    (trivializationAt ℝ (Bundle.Trivial M ℝ) x
      ⟨y, smoothCcTensorBilinForm (I := I) g T y (Y y) (W y)⟩).2
  rfl

def ccTensorBilinSymm (g : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g 0 2) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • (smoothCcTensorBilinForm (I := I) g T x +
    (smoothCcTensorBilinForm (I := I) g T x).flip)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
@[simp] theorem ccTensorBilinSymm_apply (g : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g 0 2) (x : M) (v w : TangentSpace I x) :
    ccTensorBilinSymm (I := I) g T x v w =
      (1 / 2 : ℝ) *
        (smoothCcTensorBilinForm (I := I) g T x v w +
          smoothCcTensorBilinForm (I := I) g T x w v) := by
  simp only [ccTensorBilinSymm, smul_apply,
    add_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem ccTensorBilinSymm_symm (g : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g 0 2) (x : M) (v w : TangentSpace I x) :
    ccTensorBilinSymm (I := I) g T x v w =
      ccTensorBilinSymm (I := I) g T x w v := by
  rw [ccTensorBilinSymm_apply, ccTensorBilinSymm_apply, add_comm]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem ccTensorBilinSymm_contMDiff (g : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g 0 2) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun b : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun b : M => TangentSpace I b →L[ℝ] TangentSpace I b →L[ℝ] ℝ)
        b (ccTensorBilinSymm (I := I) g T b)) := by
  classical
  apply contMDiff_continuousLinearMap_section_of_apply
    (V₂ := fun x : M => TangentSpace I x →L[ℝ] ℝ)
    (φ := fun x : M => ccTensorBilinSymm (I := I) g T x)
  intro Y
  apply contMDiff_continuousLinearMap_section_of_apply
    (V₂ := fun _ : M => ℝ)
    (φ := fun x : M => ccTensorBilinSymm (I := I) g T x (Y x))
  intro W
  have h_scalar : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun x : M => ccTensorBilinSymm (I := I) g T x (Y x) (W x)) := by
    have h_eq : (fun x : M => ccTensorBilinSymm (I := I) g T x (Y x) (W x))
        = fun x : M => (1 / 2 : ℝ) *
            (smoothCcTensorBilinForm (I := I) g T x (Y x) (W x) +
              smoothCcTensorBilinForm (I := I) g T x (W x) (Y x)) := by
      funext x; rw [ccTensorBilinSymm_apply]
    rw [h_eq]
    exact (contMDiff_const).mul
      ((ccTensorBilin_scalar_contMDiff (I := I) g T Y W).add
        (ccTensorBilin_scalar_contMDiff (I := I) g T W Y))
  intro x
  rw [contMDiffAt_section]
  refine (h_scalar.contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards with y
  change ccTensorBilinSymm (I := I) g T y (Y y) (W y) =
    (trivializationAt ℝ (Bundle.Trivial M ℝ) x
      ⟨y, ccTensorBilinSymm (I := I) g T y (Y y) (W y)⟩).2
  rfl

def tensorSectionRealizeMetric (g : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g (ccTensorBilinSymm (I := I) g T) δ) :
    SmoothRiemannianMetric I M :=
  perturbedMetric (I := I) (M := M) g (ccTensorBilinSymm (I := I) g T)
    (ccTensorBilinSymm_symm (I := I) g T)
    (ccTensorBilinSymm_contMDiff (I := I) g T) hδ_lt hδ

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
@[simp] theorem tensorSectionRealizeMetric_inner (g : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g (ccTensorBilinSymm (I := I) g T) δ)
    (x : M) (v w : TangentSpace I x) :
    (tensorSectionRealizeMetric (I := I) g T hδ_lt hδ).inner x v w =
      g.inner x v w + ccTensorBilinSymm (I := I) g T x v w := by
  unfold tensorSectionRealizeMetric
  rw [perturbedMetric_inner, perturbedInner_apply]

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem exists_smooth_metric_of_smooth_tensor_small
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g (ccTensorBilinSymm (I := I) g T) δ') :
    ∃ g' : SmoothRiemannianMetric I M,
      ∀ (x : M) (v w : TangentSpace I x),
        g'.inner x v w =
          g.inner x v w + ccTensorBilinSymm (I := I) g T x v w :=
  ⟨tensorSectionRealizeMetric (I := I) g T hδ'_lt hδ',
    fun x v w => tensorSectionRealizeMetric_inner (I := I) g T hδ'_lt hδ' x v w⟩

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem ccTensorMultilinear_smul (g : SmoothRiemannianMetric I M)
    (c : ℝ) (T : SmoothCcTensor g 0 2) (x : M) :
    (ccTensorMultilinear (I := I) g (c • T) x : Tensor0SSpace 2 I x)
      = c • (ccTensorMultilinear (I := I) g T x : Tensor0SSpace 2 I x) := by
  unfold ccTensorMultilinear
  rw [SmoothCcTensor.toSection_smul]
  change ((c • T.toSection) x)
      (ContinuousMultilinearMap.constOfIsEmpty ℝ
        (fun _ : Fin 0 => TangentSpace I x) (1 : ℝ))
    = c • ((T.toSection x)
        (ContinuousMultilinearMap.constOfIsEmpty ℝ
          (fun _ : Fin 0 => TangentSpace I x) (1 : ℝ)))
  rw [ContMDiffSection.coe_smul, Pi.smul_apply]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem ccTensorModel_smul (g : SmoothRiemannianMetric I M)
    (c : ℝ) (T : SmoothCcTensor g 0 2) (x : M) :
    ccTensorModel (I := I) g (c • T) x = c • ccTensorModel (I := I) g T x := by
  unfold ccTensorModel
  rw [ccTensorMultilinear_smul, Tensor0SSpace.toModel_smul]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem ccTensorBilinSymm_smul (g : SmoothRiemannianMetric I M)
    (c : ℝ) (T : SmoothCcTensor g 0 2) (x : M) (v w : TangentSpace I x) :
    ccTensorBilinSymm (I := I) g (c • T) x v w =
      c * ccTensorBilinSymm (I := I) g T x v w := by
  simp only [ccTensorBilinSymm_apply, ccTensorBilin_apply, ccTensorModel_smul,
    smul_apply, smul_eq_mul]
  ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem ccTensorBilinSymm_zero_apply (g : SmoothRiemannianMetric I M)
    (x : M) (v w : TangentSpace I x) :
    ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2) x v w = 0 := by
  have h := ccTensorBilinSymm_smul
    (I := I) g (0 : ℝ) (0 : SmoothCcTensor g 0 2) x v w
  simpa only [zero_smul, zero_mul] using h

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem gFibreOpBound_ccTensorBilinSymm_zero (g : SmoothRiemannianMetric I M) :
    metricCauchySchwarzBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) 0 := by
  intro x v w
  rw [ccTensorBilinSymm_zero_apply]
  simp only [abs_zero, zero_mul, le_refl]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem gFibreOpBound_ccTensorBilinSymm_smul (g : SmoothRiemannianMetric I M)
    (c : ℝ) (T : SmoothCcTensor g 0 2) {δ : ℝ}
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g (ccTensorBilinSymm (I := I) g T) δ) :
    metricCauchySchwarzBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g (c • T)) (|c| * δ) := by
  intro x v w
  rw [ccTensorBilinSymm_smul, abs_mul]
  have hb := hδ x v w
  have hsqv : 0 ≤ Real.sqrt (g.inner x v v) := Real.sqrt_nonneg _
  have hsqw : 0 ≤ Real.sqrt (g.inner x w w) := Real.sqrt_nonneg _
  calc |c| * |ccTensorBilinSymm (I := I) g T x v w|
      ≤ |c| * (δ * Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x w w)) :=
        mul_le_mul_of_nonneg_left hb (abs_nonneg c)
    _ = |c| * δ * Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x w w) := by ring

def tensorHsBilinFormSymm (g : SmoothRiemannianMetric I M) {σ : ℝ}
    (u : TensorHs (I := I) (M := M) g 0 2 σ)
    (hu_fs : (Function.support u.coeff).Finite) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  ccTensorBilinSymm (I := I) g
    (Analysis.Parabolic.TensorSpectral.tensorHsSmoothRepr
      (I := I) (M := M) u hu_fs) x

theorem exists_smooth_metric_of_tensorHs_small
    (g_bg : SmoothRiemannianMetric I M) {σ : ℝ}
    (u : TensorHs (I := I) (M := M) g_bg 0 2 σ)
    (hu_fs : (Function.support u.coeff).Finite)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g_bg
      (tensorHsBilinFormSymm (I := I) g_bg u hu_fs) δ') :
    ∃ g' : SmoothRiemannianMetric I M,
      ∀ (x : M) (v w : TangentSpace I x),
        g'.inner x v w =
          g_bg.inner x v w + tensorHsBilinFormSymm (I := I) g_bg u hu_fs x v w :=
  exists_smooth_metric_of_smooth_tensor_small (I := I) g_bg
    (Analysis.Parabolic.TensorSpectral.tensorHsSmoothRepr
      (I := I) (M := M) u hu_fs) hδ'_lt hδ'

open scoped Classical in
noncomputable def realizeMetricMap (g_bg : SmoothRiemannianMetric I M) (a : ℕ)
    (u : TensorHs (I := I) (M := M) g_bg 0 2 ((a : ℝ) + 2)) :
    SmoothRiemannianMetric I M :=
  if h : ∃ (hu_fs : (Function.support u.coeff).Finite) (δ' : ℝ), δ' < 1 ∧
      metricCauchySchwarzBound (I := I) (M := M) g_bg
        (tensorHsBilinFormSymm (I := I) g_bg u hu_fs) δ' then
    tensorSectionRealizeMetric (I := I) g_bg
      (Analysis.Parabolic.TensorSpectral.tensorHsSmoothRepr
        (I := I) (M := M) u h.choose)
      h.choose_spec.choose_spec.1 h.choose_spec.choose_spec.2
  else
    g_bg

theorem realizeMetricMap_eq_of_small (g_bg : SmoothRiemannianMetric I M) (a : ℕ)
    (u : TensorHs (I := I) (M := M) g_bg 0 2 ((a : ℝ) + 2))
    (hu_fs : (Function.support u.coeff).Finite)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g_bg
      (tensorHsBilinFormSymm (I := I) g_bg u hu_fs) δ')
    (x : M) (v w : TangentSpace I x) :
    (realizeMetricMap (I := I) g_bg a u).inner x v w =
      g_bg.inner x v w + tensorHsBilinFormSymm (I := I) g_bg u hu_fs x v w := by
  classical
  have hex : ∃ (hu_fs : (Function.support u.coeff).Finite) (δ' : ℝ), δ' < 1 ∧
      metricCauchySchwarzBound (I := I) (M := M) g_bg
        (tensorHsBilinFormSymm (I := I) g_bg u hu_fs) δ' :=
    ⟨hu_fs, δ', hδ'_lt, hδ'⟩
  rw [realizeMetricMap, dite_eq_left hex]
  unfold tensorSectionRealizeMetric
  change g_bg.inner x v w +
      ccTensorBilinSymm (I := I) g_bg
        (Analysis.Parabolic.TensorSpectral.tensorHsSmoothRepr
          (I := I) (M := M) u hu_fs) x v w = _
  rfl

end MetricRealization
end Spectral
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Intrinsic/MetricRealization/Reconstruction/TensorHilbertSobolev.lean ======
