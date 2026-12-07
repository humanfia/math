-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Curvature/RoughLaplacian/Estimates/RankRaisingBilinearGrid.lean, DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/OperatorField/Bounds/ApplicationJets.lean, DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/OperatorField/Algebra/IteratedApplication.lean, DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/SlotExtension/Parallelism.lean, DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/OperatorField/Bounds/FiberNormJets.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.OperatorField.Calculus.Covariant
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.OperatorField.Calculus.TensorRS
import Submission.DG.Geometry.Connection.MetricCompatibility.Tensor.CovariantCompatibility
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.Permutation.Naturality
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.OperatorField.Bounds.HomFieldActionJets
import Submission.DG.Geometry.Connection.TensorNabla.FiberNorm.SliceBound
import Submission.DG.Geometry.Curvature.CurvatureOperator.Bounds.CovariantTwoTensor.FrameExpansion

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Curvature/RoughLaplacian/Estimates/RankRaisingBilinearGrid.lean ======
section


open DifferentialGeometry.TensorMetric
  (riemannianFiberNormSq
    riemannianFiberNormSq_add_le
    riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature

noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Geometry
namespace Curvature

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M]
variable [CompleteSpace E]

section RankCastRS


omit [BoundarylessManifold I M] [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
private theorem covGrad_heq_congr_dbRS (g : SmoothRiemannianMetric I M) (c : ℕ) {a b : ℕ}
    (h : a = b) {Y : SmoothCcTensor g c a} {Z : SmoothCcTensor g c b} (hYZ : HEq Y Z) :
    HEq (covGrad g c a Y) (covGrad g c b Z) := by
  subst h; rw [eq_of_heq hYZ]

omit [CompactSpace M] in
omit [BoundarylessManifold I M] [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem iteratedCovGrad_covGrad_comm_heq_dbRS (g : SmoothRiemannianMetric I M) (c s m : ℕ)
    (X : SmoothCcTensor g c s) :
    HEq (iteratedCovGrad g c (s + 1) m (covGrad g c s X))
      (iteratedCovGrad g c s (m + 1) X) := by
  induction m with
  | zero => rw [iteratedCovGrad_zero, iteratedCovGrad_succ, iteratedCovGrad_zero]; exact HEq.rfl
  | succ k ih =>
      rw [iteratedCovGrad_succ (g := g) (r := c) (s := s + 1) (j := k) (covGrad g c s X)]
      rw [iteratedCovGrad_succ (g := g) (r := c) (s := s) (j := k + 1) X]
      exact covGrad_heq_congr_dbRS g c (by omega : (s + 1) + k = s + (k + 1)) ih


omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [CompleteSpace E] in
private theorem riemannianFiberNormSq_toSection_heq_congr_dbRS (g : SmoothRiemannianMetric I M)
    (c : ℕ) {a b : ℕ} (h : a = b) {Y : SmoothCcTensor g c a} {Z : SmoothCcTensor g c b}
    (hYZ : HEq Y Z) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g c a x (Y.toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g c b x (Z.toSection x) := by
  subst h; rw [eq_of_heq hYZ]

omit [CompactSpace M] in
omit [BoundarylessManifold I M] [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem riemannianFiberNormSq_iteratedCovGrad_covGrad_comm_dbRS (g : SmoothRiemannianMetric I M)
    (c s m : ℕ) (W : SmoothCcTensor g c s) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g c ((s + 1) + m) x
        ((iteratedCovGrad g c (s + 1) m (covGrad g c s W)).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g c (s + (m + 1)) x
        ((iteratedCovGrad g c s (m + 1) W).toSection x) :=
  riemannianFiberNormSq_toSection_heq_congr_dbRS g c (by omega : (s + 1) + m = s + (m + 1))
    (iteratedCovGrad_covGrad_comm_heq_dbRS g c s m W) x

private lemma sum_range_shift_le_dbRS (n : ℕ) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i ∈ Finset.range n, f (i + 1) ≤ ∑ i ∈ Finset.range (n + 1), f i := by
  rw [Finset.sum_range_succ' f n]
  exact le_add_of_nonneg_right (hf 0)

end RankCastRS

structure RankRaisingDiffBilinOp (g : SmoothRiemannianMetric I M) (c : ℕ) where
  op : ∀ (p r : ℕ), SmoothCcTensor g c r → SmoothCcTensor g c (r + p)
  covGrad_op : ∀ (p r : ℕ) (W : SmoothCcTensor g c r),
    covGrad g c (r + p) (op p r W) =
      op (p + 1) r W +
        castCcTensorRank g c (by omega : (r + 1) + p = r + (p + 1)) (op p (r + 1) (covGrad g c r W))
  kappa : ℕ → ℕ → ℝ
  kappa_nonneg : ∀ p r, 0 ≤ kappa p r
  riemannianFiberNormSq_op_le : ∀ (p r : ℕ) (W : SmoothCcTensor g c r) (x : M),
    riemannianFiberNormSq (I := I) (M := M) g c (r + p) x ((op p r W).toSection x) ≤
      kappa p r * ∑ q ∈ Finset.range (p + 1),
        riemannianFiberNormSq (I := I) (M := M) g c (r + q) x
          ((iteratedCovGrad g c r q W).toSection x)

namespace RankRaisingDiffBilinOp

variable {g : SmoothRiemannianMetric I M} {c : ℕ}

omit [CompactSpace M] in
omit [BoundarylessManifold I M] [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem riemannianFiberNormSq_iteratedCovGrad_grid (Φ : RankRaisingDiffBilinOp g c) (j : ℕ) :
    ∀ (p r : ℕ) (W : SmoothCcTensor g c r) (x : M),
      riemannianFiberNormSq (I := I) (M := M) g c ((r + p) + j) x
          ((iteratedCovGrad g c (r + p) j (Φ.op p r W)).toSection x) ≤
        (4 : ℝ) ^ j * gridWindowSum Φ.kappa p r j *
          ∑ q ∈ Finset.range (p + j + 1),
            riemannianFiberNormSq (I := I) (M := M) g c (r + q) x
              ((iteratedCovGrad g c r q W).toSection x) := by
  induction j with
  | zero =>
      intro p r W x
      have hrhs : (4 : ℝ) ^ 0 * gridWindowSum Φ.kappa p r 0 *
            ∑ q ∈ Finset.range (p + 0 + 1),
              riemannianFiberNormSq (I := I) (M := M) g c (r + q) x
                ((iteratedCovGrad g c r q W).toSection x) =
          Φ.kappa p r * ∑ q ∈ Finset.range (p + 1),
              riemannianFiberNormSq (I := I) (M := M) g c (r + q) x
                ((iteratedCovGrad g c r q W).toSection x) := by
        rw [pow_zero, one_mul, gridWindowSum_zero, Nat.add_zero]
      rw [iteratedCovGrad_zero, hrhs]
      exact Φ.riemannianFiberNormSq_op_le p r W x
  | succ j ih =>
      intro p r W x
      set K : ℝ := gridWindowSum Φ.kappa p r (j + 1) with hK_def
      set S : ℝ := ∑ q ∈ Finset.range (p + (j + 1) + 1),
        riemannianFiberNormSq (I := I) (M := M) g c (r + q) x
          ((iteratedCovGrad g c r q W).toSection x) with hS_def
      have hK_nn : 0 ≤ K := gridWindowSum_nonneg Φ.kappa_nonneg p r (j + 1)
      have hS_nn : 0 ≤ S := Finset.sum_nonneg fun q _ =>
        riemannianFiberNormSq_nonneg (I := I) (M := M) g c (r + q) x _
      have hpow_nn : (0 : ℝ) ≤ (4 : ℝ) ^ j := by positivity
      rw [show riemannianFiberNormSq (I := I) (M := M) g c ((r + p) + (j + 1)) x
            ((iteratedCovGrad g c (r + p) (j + 1) (Φ.op p r W)).toSection x) =
          riemannianFiberNormSq (I := I) (M := M) g c (((r + p) + 1) + j) x
            ((iteratedCovGrad g c ((r + p) + 1) j
              (covGrad g c (r + p) (Φ.op p r W))).toSection x) from
        (riemannianFiberNormSq_iteratedCovGrad_covGrad_comm_dbRS g c (r + p) j (Φ.op p r W) x).symm]
      rw [Φ.covGrad_op p r W, iteratedCovGrad_add]
      refine (riemannianFiberNormSq_add_le (I := I) (M := M) g c (((r + p) + 1) + j) x
          ((iteratedCovGrad g c ((r + p) + 1) j (Φ.op (p + 1) r W)).toSection x)
          ((iteratedCovGrad g c ((r + p) + 1) j
            (castCcTensorRank g c (by omega : (r + 1) + p = r + (p + 1))
              (Φ.op p (r + 1) (covGrad g c r W)))).toSection x)).trans ?_
      set kA : ℝ := gridWindowSum Φ.kappa (p + 1) r j with hkA_def
      set kB : ℝ := gridWindowSum Φ.kappa p (r + 1) j with hkB_def
      set sA : ℝ := ∑ q ∈ Finset.range ((p + 1) + j + 1),
        riemannianFiberNormSq (I := I) (M := M) g c (r + q) x
          ((iteratedCovGrad g c r q W).toSection x) with hsA_def
      set sB : ℝ := ∑ q ∈ Finset.range (p + j + 1),
        riemannianFiberNormSq (I := I) (M := M) g c (r + (q + 1)) x
          ((iteratedCovGrad g c r (q + 1) W).toSection x) with hsB_def
      have hA : riemannianFiberNormSq (I := I) (M := M) g c ((r + (p + 1)) + j) x
            ((iteratedCovGrad g c (r + (p + 1)) j (Φ.op (p + 1) r W)).toSection x) ≤
          (4 : ℝ) ^ j * (kA * sA) := by
        refine (ih (p + 1) r W x).trans_eq ?_
        rw [hkA_def, hsA_def, mul_assoc]
      have hB0 := ih p (r + 1) (covGrad g c r W) x
      have hBshift : gridWindowSum Φ.kappa p (r + 1) j *
            ∑ q ∈ Finset.range (p + j + 1),
              riemannianFiberNormSq (I := I) (M := M) g c ((r + 1) + q) x
                ((iteratedCovGrad g c (r + 1) q (covGrad g c r W)).toSection x) =
          kB * sB := by
        rw [hkB_def, hsB_def]
        congr 1
        exact Finset.sum_congr rfl fun q _ => riemannianFiberNormSq_iteratedCovGrad_covGrad_comm_dbRS g c r q W x
      have hB : riemannianFiberNormSq (I := I) (M := M) g c (((r + 1) + p) + j) x
            ((iteratedCovGrad g c ((r + 1) + p) j
              (Φ.op p (r + 1) (covGrad g c r W))).toSection x) ≤
          (4 : ℝ) ^ j * (kB * sB) := by
        refine hB0.trans_eq ?_
        rw [mul_assoc, ← hBshift]
      have hkA_le : kA ≤ K := by
        rw [hkA_def, hK_def]
        exact gridWindowSum_shift_le Φ.kappa_nonneg p r j 1 0 le_rfl (Nat.zero_le _)
      have hkB_le : kB ≤ K := by
        rw [hkB_def, hK_def]
        exact gridWindowSum_shift_le Φ.kappa_nonneg p r j 0 1 (Nat.zero_le _) le_rfl
      have hsA_le : sA ≤ S := by
        rw [hsA_def, hS_def]
        exact le_of_eq (Finset.sum_congr
          (by rw [show (p + 1) + j + 1 = p + (j + 1) + 1 from by omega])
          (fun _ _ => rfl))
      have hsB_le : sB ≤ S := by
        rw [hsB_def, hS_def]
        refine le_trans (sum_range_shift_le_dbRS (p + j + 1)
          (fun q => riemannianFiberNormSq (I := I) (M := M) g c (r + q) x
            ((iteratedCovGrad g c r q W).toSection x))
          (fun q => riemannianFiberNormSq_nonneg (I := I) (M := M) g c (r + q) x _)) ?_
        exact le_of_eq (Finset.sum_congr
          (by rw [show (p + j + 1) + 1 = p + (j + 1) + 1 from by omega])
          (fun _ _ => rfl))
      have hkA_nn : 0 ≤ kA := gridWindowSum_nonneg Φ.kappa_nonneg (p + 1) r j
      have hkB_nn : 0 ≤ kB := gridWindowSum_nonneg Φ.kappa_nonneg p (r + 1) j
      have hsA_nn : 0 ≤ sA :=
        Finset.sum_nonneg fun q _ => riemannianFiberNormSq_nonneg (I := I) (M := M) g c (r + q) x _
      have hsB_nn : 0 ≤ sB :=
        Finset.sum_nonneg fun q _ =>
          riemannianFiberNormSq_nonneg (I := I) (M := M) g c (r + (q + 1)) x _
      have hprodA : kA * sA ≤ K * S := mul_le_mul hkA_le hsA_le hsA_nn hK_nn
      have hprodB : kB * sB ≤ K * S := mul_le_mul hkB_le hsB_le hsB_nn hK_nn
      have hgoal : (2 : ℝ) * ((4 : ℝ) ^ j * (kA * sA)) +
            (2 : ℝ) * ((4 : ℝ) ^ j * (kB * sB)) ≤
          (4 : ℝ) ^ (j + 1) * (K * S) := by
        have h4 : (4 : ℝ) ^ (j + 1) = 4 * (4 : ℝ) ^ j := by rw [pow_succ]; ring
        rw [h4]
        nlinarith [hprodA, hprodB, hpow_nn,
          mul_le_mul_of_nonneg_left hprodA hpow_nn,
          mul_le_mul_of_nonneg_left hprodB hpow_nn]
      have htarget : (4 : ℝ) ^ (j + 1) * (K * S) =
          (4 : ℝ) ^ (j + 1) * gridWindowSum Φ.kappa p r (j + 1) *
            ∑ q ∈ Finset.range (p + (j + 1) + 1),
              riemannianFiberNormSq (I := I) (M := M) g c (r + q) x
                ((iteratedCovGrad g c r q W).toSection x) := by
        rw [hK_def, hS_def, mul_assoc]
      rw [htarget] at hgoal
      refine le_trans ?_ hgoal
      have hb_eq : riemannianFiberNormSq (I := I) (M := M) g c (((r + p) + 1) + j) x
            ((iteratedCovGrad g c ((r + p) + 1) j
              (castCcTensorRank g c (by omega : (r + 1) + p = r + (p + 1))
                (Φ.op p (r + 1) (covGrad g c r W)))).toSection x) =
          riemannianFiberNormSq (I := I) (M := M) g c (((r + 1) + p) + j) x
            ((iteratedCovGrad g c ((r + 1) + p) j
              (Φ.op p (r + 1) (covGrad g c r W))).toSection x) :=
        riemannianFiberNormSq_iteratedCovGrad_castCcTensorRank g c
          (by omega : (r + 1) + p = r + (p + 1))
          (Φ.op p (r + 1) (covGrad g c r W)) j x
      rw [hb_eq]
      exact add_le_add (mul_le_mul_of_nonneg_left hA (by norm_num))
        (mul_le_mul_of_nonneg_left hB (by norm_num))

omit [CompactSpace M] in
omit [BoundarylessManifold I M] [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem exists_riemannianFiberNormSq_iteratedCovGrad_singleSum_le (Φ : RankRaisingDiffBilinOp g c) :
    ∃ C : ℕ → ℕ → ℝ, (∀ r j, 0 ≤ C r j) ∧
      ∀ (r : ℕ) (W : SmoothCcTensor g c r) (j : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g c (r + j) x
            ((iteratedCovGrad g c r j (Φ.op 0 r W)).toSection x) ≤
          C r j * ∑ q ∈ Finset.range (j + 1),
            riemannianFiberNormSq (I := I) (M := M) g c (r + q) x
              ((iteratedCovGrad g c r q W).toSection x) := by
  refine ⟨fun r j => (4 : ℝ) ^ j * gridWindowSum Φ.kappa 0 r j,
    fun r j => mul_nonneg (by positivity) (gridWindowSum_nonneg Φ.kappa_nonneg 0 r j),
    fun r W j x => ?_⟩
  have hgrid := Φ.riemannianFiberNormSq_iteratedCovGrad_grid j 0 r W x
  simpa only [Nat.add_zero, Nat.zero_add] using hgrid

end RankRaisingDiffBilinOp

end Curvature
end Geometry
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/RoughLaplacian/Estimates/RankRaisingBilinearGrid.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/OperatorField/Bounds/ApplicationJets.lean ======
section


open DifferentialGeometry.TensorMetric (riemannianFiberNormSq riemannianFiberNormSq_add_le
  riemannianFiberNormSq_nonneg riemannianFiberNormSq_sum_le_card_mul)
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]
variable [CompleteSpace E]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] [CompleteSpace E] in
private theorem riemannianFiberNormSq_toSection_heq_congr_leibnizTower
    (g : SmoothRiemannianMetric I M)
    {a b : ℕ} (h : a = b) {Y : SmoothCcTensor g 0 a} {Z : SmoothCcTensor g 0 b}
    (hYZ : HEq Y Z) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g 0 a x (Y.toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g 0 b x (Z.toSection x) := by
  subst h; rw [eq_of_heq hYZ]

omit [BoundarylessManifold I M] [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
private theorem riemannianFiberNormSq_iteratedCovGrad_covGrad_comm_drop (g : SmoothRiemannianMetric I M)
    (s m : ℕ) (W : SmoothCcTensor g 0 s) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g 0 ((s + 1) + m) x
        ((iteratedCovGrad g 0 (s + 1) m (covGrad g 0 s W)).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g 0 (s + (m + 1)) x
        ((iteratedCovGrad g 0 s (m + 1) W).toSection x) :=
  riemannianFiberNormSq_toSection_heq_congr_leibnizTower g (by omega : (s + 1) + m = s + (m + 1))
    (iteratedCovGrad_covGrad_comm_heq g 0 s m W) x

private lemma sum_range_shift_le_drop (n : ℕ) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i ∈ Finset.range n, f (i + 1) ≤ ∑ i ∈ Finset.range (n + 1), f i := by
  rw [Finset.sum_range_succ' f n]
  exact le_add_of_nonneg_right (hf 0)

omit [BoundarylessManifold I M] [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
theorem riemannianFiberNormSq_iteratedCovGrad_covGrad_comm (g : SmoothRiemannianMetric I M)
    (s m : ℕ) (W : SmoothCcTensor g 0 s) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g 0 ((s + 1) + m) x
        ((iteratedCovGrad g 0 (s + 1) m (covGrad g 0 s W)).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g 0 (s + (m + 1)) x
        ((iteratedCovGrad g 0 s (m + 1) W).toSection x) :=
  riemannianFiberNormSq_iteratedCovGrad_covGrad_comm_drop g s m W x

def slotExtendIter (g : SmoothRiemannianMetric I M) (b₀ s₀ : ℕ) :
    ∀ (w : ℕ), SmoothCcTensor g b₀ s₀ → SmoothCcTensor g (b₀ + w) (s₀ + w)
  | 0, C => C
  | (w + 1), C =>
      slotExtend (I := I) (M := M) g (b₀ + w) (s₀ + w) (slotExtendIter g b₀ s₀ w C)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] [CompleteSpace E] in
theorem slotExtendIter_sub (g : SmoothRiemannianMetric I M) (b₀ s₀ w : ℕ)
    (A B : SmoothCcTensor g b₀ s₀) :
    slotExtendIter (I := I) (M := M) g b₀ s₀ w (A - B) =
      slotExtendIter (I := I) (M := M) g b₀ s₀ w A -
        slotExtendIter (I := I) (M := M) g b₀ s₀ w B := by
  induction w with
  | zero => simp only [slotExtendIter]
  | succ w ih =>
      change slotExtend (I := I) (M := M) g (b₀ + w) (s₀ + w)
          (slotExtendIter (I := I) (M := M) g b₀ s₀ w (A - B)) = _
      rw [ih, slotExtend_sub]
      rfl

def operatorFieldApplicationLeibnizTower (g : SmoothRiemannianMetric I M) (b₀ s₀ : ℕ) (C : SmoothCcTensor g b₀ s₀) :
    ∀ (p w : ℕ), SmoothCcTensor g 0 (b₀ + w) → SmoothCcTensor g 0 ((s₀ + w) + p)
  | 0, w => fun W =>
      ccOperatorFieldComp (I := I) (M := M) g 0 (b₀ + w) (s₀ + w) (slotExtendIter g b₀ s₀ w C) W
  | (p + 1), w => fun W =>
      covGrad (I := I) (M := M) g 0 ((s₀ + w) + p)
          (operatorFieldApplicationLeibnizTower g b₀ s₀ C p w W) -
        castCcTensorRank g 0 (by omega : (s₀ + (w + 1)) + p = (s₀ + w) + (p + 1))
          (operatorFieldApplicationLeibnizTower g b₀ s₀ C p (w + 1) (covGrad (I := I) (M := M) g 0 (b₀ + w) W))

omit [BoundarylessManifold I M] [CompleteSpace E] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem DropTower_covGrad_op (g : SmoothRiemannianMetric I M) (b₀ s₀ : ℕ)
    (C : SmoothCcTensor g b₀ s₀) (p w : ℕ) (W : SmoothCcTensor g 0 (b₀ + w)) :
    covGrad (I := I) (M := M) g 0 ((s₀ + w) + p)
        (operatorFieldApplicationLeibnizTower (I := I) (M := M) g b₀ s₀ C p w W) =
      operatorFieldApplicationLeibnizTower (I := I) (M := M) g b₀ s₀ C (p + 1) w W +
        castCcTensorRank g 0 (by omega : (s₀ + (w + 1)) + p = (s₀ + w) + (p + 1))
          (operatorFieldApplicationLeibnizTower (I := I) (M := M) g b₀ s₀ C p (w + 1)
            (covGrad (I := I) (M := M) g 0 (b₀ + w) W)) := by
  change _ = (covGrad (I := I) (M := M) g 0 ((s₀ + w) + p)
      (operatorFieldApplicationLeibnizTower (I := I) (M := M) g b₀ s₀ C p w W) -
      castCcTensorRank g 0 (by omega : (s₀ + (w + 1)) + p = (s₀ + w) + (p + 1))
        (operatorFieldApplicationLeibnizTower (I := I) (M := M) g b₀ s₀ C p (w + 1)
          (covGrad (I := I) (M := M) g 0 (b₀ + w) W))) + _
  rw [sub_add_cancel]

def DropTowerNormalForm (g : SmoothRiemannianMetric I M) (b₀ s₀ : ℕ)
    (C : SmoothCcTensor g b₀ s₀) (p w : ℕ) : Prop :=
  ∃ Ψ : (k : ℕ) → SmoothCcTensor g ((b₀ + w) + k) ((s₀ + w) + p),
    ∀ W : SmoothCcTensor g 0 (b₀ + w),
      operatorFieldApplicationLeibnizTower (I := I) (M := M) g b₀ s₀ C p w W =
        ∑ k ∈ Finset.range (p + 1),
          ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + w) + k) ((s₀ + w) + p) (Ψ k)
            (iteratedCovGrad g 0 (b₀ + w) k W)

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem covGrad_dropNormalForm_sum (g : SmoothRiemannianMetric I M) (b₀ s₀ p w : ℕ)
    (Ψ : (k : ℕ) → SmoothCcTensor g ((b₀ + w) + k) ((s₀ + w) + p))
    (W : SmoothCcTensor g 0 (b₀ + w)) :
    covGrad (I := I) (M := M) g 0 ((s₀ + w) + p)
        (∑ k ∈ Finset.range (p + 1),
          ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + w) + k) ((s₀ + w) + p) (Ψ k)
            (iteratedCovGrad g 0 (b₀ + w) k W)) =
      ∑ k ∈ Finset.range (p + 1),
        (ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + w) + k) ((s₀ + w) + (p + 1))
            (covGrad (I := I) (M := M) g ((b₀ + w) + k) ((s₀ + w) + p) (Ψ k))
            (iteratedCovGrad g 0 (b₀ + w) k W) +
          ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + w) + (k + 1)) ((s₀ + w) + (p + 1))
            (slotExtend (I := I) (M := M) g ((b₀ + w) + k) ((s₀ + w) + p) (Ψ k))
            (iteratedCovGrad g 0 (b₀ + w) (k + 1) W)) := by
  rw [covGrad_finset_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [covGrad_operatorFieldComposition_eq (I := I) (M := M) g 0 ((b₀ + w) + k) ((s₀ + w) + p) (Ψ k)
    (iteratedCovGrad g 0 (b₀ + w) k W)]
  rw [show covGrad (I := I) (M := M) g 0 ((b₀ + w) + k) (iteratedCovGrad g 0 (b₀ + w) k W) =
      iteratedCovGrad g 0 (b₀ + w) (k + 1) W from (iteratedCovGrad_succ g 0 (b₀ + w) k W).symm]
  rfl

omit [BoundarylessManifold I M] [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem castRankCc_operatorFieldComposition_drop_iteratedCovGrad_covGrad (g : SmoothRiemannianMetric I M)
    (b₀ s₀ p w k : ℕ)
    (Ψ : SmoothCcTensor g ((b₀ + (w + 1)) + k) ((s₀ + (w + 1)) + p))
    (W : SmoothCcTensor g 0 (b₀ + w)) :
    castCcTensorRank g 0 (by omega : (s₀ + (w + 1)) + p = (s₀ + w) + (p + 1))
        (ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + (w + 1)) + k) ((s₀ + (w + 1)) + p) Ψ
          (iteratedCovGrad g 0 (b₀ + (w + 1)) k (covGrad g 0 (b₀ + w) W))) =
      ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + w) + (k + 1)) ((s₀ + w) + (p + 1))
        (castCcTensorSourceRank g ((s₀ + w) + (p + 1))
          (by omega : (b₀ + (w + 1)) + k = (b₀ + w) + (k + 1))
          (castCcTensorRank g ((b₀ + (w + 1)) + k)
            (by omega : (s₀ + (w + 1)) + p = (s₀ + w) + (p + 1)) Ψ))
        (iteratedCovGrad g 0 (b₀ + w) (k + 1) W) := by
  rw [operatorFieldComposition_castCcTensorRank g 0 (by omega : (b₀ + (w + 1)) + k = (b₀ + w) + (k + 1))
    (by omega : (s₀ + (w + 1)) + p = (s₀ + w) + (p + 1)) Ψ
    (iteratedCovGrad g 0 (b₀ + (w + 1)) k (covGrad g 0 (b₀ + w) W))]
  congr 1
  apply eq_of_heq
  refine HEq.trans ?_ (iteratedCovGrad_covGrad_comm_heq g 0 (b₀ + w) k W)
  exact castCcTensorRank_heq g 0 (by omega : (b₀ + (w + 1)) + k = (b₀ + w) + (k + 1))
    (iteratedCovGrad g 0 (b₀ + (w + 1)) k (covGrad g 0 (b₀ + w) W))

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem dropNormalForm_succ (g : SmoothRiemannianMetric I M) (b₀ s₀ : ℕ)
    (C : SmoothCcTensor g b₀ s₀) (p : ℕ)
    (hp : ∀ w, DropTowerNormalForm (I := I) (M := M) g b₀ s₀ C p w) (w : ℕ) :
    DropTowerNormalForm (I := I) (M := M) g b₀ s₀ C (p + 1) w := by
  classical
  obtain ⟨Ψr, hΨr⟩ := hp w
  obtain ⟨Ψr1, hΨr1⟩ := hp (w + 1)
  set Tk : (k : ℕ) → SmoothCcTensor g ((b₀ + w) + (k + 1)) ((s₀ + w) + (p + 1)) := fun k =>
    slotExtend (I := I) (M := M) g ((b₀ + w) + k) ((s₀ + w) + p) (Ψr k) -
      castCcTensorSourceRank g ((s₀ + w) + (p + 1))
        (by omega : (b₀ + (w + 1)) + k = (b₀ + w) + (k + 1))
        (castCcTensorRank g ((b₀ + (w + 1)) + k)
          (by omega : (s₀ + (w + 1)) + p = (s₀ + w) + (p + 1)) (Ψr1 k))
    with hTk_def
  refine ⟨fun j => match j with
    | 0 => covGrad (I := I) (M := M) g ((b₀ + w) + 0) ((s₀ + w) + p) (Ψr 0)
    | (k + 1) =>
        (if k + 1 < p + 1 then
            covGrad (I := I) (M := M) g ((b₀ + w) + (k + 1)) ((s₀ + w) + p) (Ψr (k + 1)) else 0)
          + Tk k, ?_⟩
  intro W
  have hrec : operatorFieldApplicationLeibnizTower (I := I) (M := M) g b₀ s₀ C (p + 1) w W =
      covGrad g 0 ((s₀ + w) + p) (operatorFieldApplicationLeibnizTower (I := I) (M := M) g b₀ s₀ C p w W) -
        castCcTensorRank g 0 (by omega : (s₀ + (w + 1)) + p = (s₀ + w) + (p + 1))
          (operatorFieldApplicationLeibnizTower (I := I) (M := M) g b₀ s₀ C p (w + 1)
            (covGrad (I := I) (M := M) g 0 (b₀ + w) W)) := by
    rw [DropTower_covGrad_op (I := I) (M := M) g b₀ s₀ C p w W]; abel
  rw [hrec, hΨr W]
  rw [covGrad_dropNormalForm_sum (I := I) (M := M) g b₀ s₀ p w Ψr W]
  rw [hΨr1 (covGrad g 0 (b₀ + w) W), castCcTensorRank_finset_sum]
  rw [show (∑ k ∈ Finset.range (p + 1),
        castCcTensorRank g 0 (by omega : (s₀ + (w + 1)) + p = (s₀ + w) + (p + 1))
          (ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + (w + 1)) + k) ((s₀ + (w + 1)) + p)
            (Ψr1 k)
            (iteratedCovGrad g 0 (b₀ + (w + 1)) k (covGrad g 0 (b₀ + w) W)))) =
      ∑ k ∈ Finset.range (p + 1),
        ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + w) + (k + 1)) ((s₀ + w) + (p + 1))
          (castCcTensorSourceRank g ((s₀ + w) + (p + 1))
            (by omega : (b₀ + (w + 1)) + k = (b₀ + w) + (k + 1))
            (castCcTensorRank g ((b₀ + (w + 1)) + k)
              (by omega : (s₀ + (w + 1)) + p = (s₀ + w) + (p + 1)) (Ψr1 k)))
          (iteratedCovGrad g 0 (b₀ + w) (k + 1) W) from
    Finset.sum_congr rfl (fun k _ =>
      castRankCc_operatorFieldComposition_drop_iteratedCovGrad_covGrad (I := I) (M := M) g b₀ s₀ p w k (Ψr1 k) W)]
  rw [Finset.sum_add_distrib]
  rw [Finset.sum_range_succ' (fun j =>
    ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + w) + j) ((s₀ + w) + (p + 1))
      ((match j with
        | 0 => covGrad (I := I) (M := M) g ((b₀ + w) + 0) ((s₀ + w) + p) (Ψr 0)
        | (k + 1) =>
            (if k + 1 < p + 1 then
                covGrad (I := I) (M := M) g ((b₀ + w) + (k + 1)) ((s₀ + w) + p) (Ψr (k + 1))
              else 0) + Tk k))
      (iteratedCovGrad g 0 (b₀ + w) j W)) (p + 1)]
  rw [show (∑ k ∈ Finset.range (p + 1),
        ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + w) + (k + 1)) ((s₀ + w) + (p + 1))
          ((if k + 1 < p + 1 then
              covGrad (I := I) (M := M) g ((b₀ + w) + (k + 1)) ((s₀ + w) + p) (Ψr (k + 1))
            else 0) + Tk k)
          (iteratedCovGrad g 0 (b₀ + w) (k + 1) W)) =
      (∑ k ∈ Finset.range (p + 1),
        ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + w) + (k + 1)) ((s₀ + w) + (p + 1))
          (if k + 1 < p + 1 then
              covGrad (I := I) (M := M) g ((b₀ + w) + (k + 1)) ((s₀ + w) + p) (Ψr (k + 1))
            else 0)
          (iteratedCovGrad g 0 (b₀ + w) (k + 1) W)) +
      (∑ k ∈ Finset.range (p + 1),
        ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + w) + (k + 1)) ((s₀ + w) + (p + 1)) (Tk k)
          (iteratedCovGrad g 0 (b₀ + w) (k + 1) W)) from by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [operatorFieldComposition_add_left]]
  rw [show (∑ k ∈ Finset.range (p + 1),
        ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + w) + (k + 1)) ((s₀ + w) + (p + 1)) (Tk k)
          (iteratedCovGrad g 0 (b₀ + w) (k + 1) W)) =
      (∑ k ∈ Finset.range (p + 1),
        ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + w) + (k + 1)) ((s₀ + w) + (p + 1))
          (slotExtend (I := I) (M := M) g ((b₀ + w) + k) ((s₀ + w) + p) (Ψr k))
          (iteratedCovGrad g 0 (b₀ + w) (k + 1) W)) -
      (∑ k ∈ Finset.range (p + 1),
        ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + w) + (k + 1)) ((s₀ + w) + (p + 1))
          (castCcTensorSourceRank g ((s₀ + w) + (p + 1))
            (by omega : (b₀ + (w + 1)) + k = (b₀ + w) + (k + 1))
            (castCcTensorRank g ((b₀ + (w + 1)) + k)
              (by omega : (s₀ + (w + 1)) + p = (s₀ + w) + (p + 1)) (Ψr1 k)))
          (iteratedCovGrad g 0 (b₀ + w) (k + 1) W)) from by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hTk_def, operatorFieldComposition_sub_left]]
  rw [show (∑ k ∈ Finset.range (p + 1),
        ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + w) + (k + 1)) ((s₀ + w) + (p + 1))
          (if k + 1 < p + 1 then
              covGrad (I := I) (M := M) g ((b₀ + w) + (k + 1)) ((s₀ + w) + p) (Ψr (k + 1))
            else 0)
          (iteratedCovGrad g 0 (b₀ + w) (k + 1) W)) =
      ∑ k ∈ Finset.range p,
        ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + w) + (k + 1)) ((s₀ + w) + (p + 1))
          (covGrad (I := I) (M := M) g ((b₀ + w) + (k + 1)) ((s₀ + w) + p) (Ψr (k + 1)))
          (iteratedCovGrad g 0 (b₀ + w) (k + 1) W) from by
    rw [Finset.sum_range_succ]
    rw [ite_eq_right (by omega : ¬ (p + 1 < p + 1)), operatorFieldComposition_zero_left, add_zero]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [ite_eq_left (by simp only [Finset.mem_range] at hk; omega : k + 1 < p + 1)]]
  rw [Finset.sum_range_succ' (fun k =>
    ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + w) + k) ((s₀ + w) + (p + 1))
      (covGrad (I := I) (M := M) g ((b₀ + w) + k) ((s₀ + w) + p) (Ψr k))
      (iteratedCovGrad g 0 (b₀ + w) k W)) p]
  abel

omit [BoundarylessManifold I M] [CompleteSpace E] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem dropNormalForm_zero (g : SmoothRiemannianMetric I M) (b₀ s₀ : ℕ)
    (C : SmoothCcTensor g b₀ s₀) (w : ℕ) :
    DropTowerNormalForm (I := I) (M := M) g b₀ s₀ C 0 w := by
  refine ⟨fun k => match k with
    | 0 => slotExtendIter (I := I) (M := M) g b₀ s₀ w C
    | (_ + 1) => 0, fun W => ?_⟩
  rw [Finset.sum_range_one]
  rfl

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem dropTower_normalForm (g : SmoothRiemannianMetric I M) (b₀ s₀ : ℕ)
    (C : SmoothCcTensor g b₀ s₀) (p : ℕ) :
    ∀ w : ℕ, DropTowerNormalForm (I := I) (M := M) g b₀ s₀ C p w := by
  induction p with
  | zero => exact fun w => dropNormalForm_zero (I := I) (M := M) g b₀ s₀ C w
  | succ p ih => exact fun w => dropNormalForm_succ (I := I) (M := M) g b₀ s₀ C p ih w

def dropTowerPsi (g : SmoothRiemannianMetric I M) (b₀ s₀ : ℕ)
    (C : SmoothCcTensor g b₀ s₀) : (p w : ℕ) → (k : ℕ) → SmoothCcTensor g ((b₀ + w) + k)
      ((s₀ + w) + p)
  | 0, w => fun k => match k with
      | 0 => slotExtendIter (I := I) (M := M) g b₀ s₀ w C
      | (_ + 1) => 0
  | (p + 1), w => fun j => match j with
      | 0 => covGrad (I := I) (M := M) g ((b₀ + w) + 0) ((s₀ + w) + p)
          (dropTowerPsi g b₀ s₀ C p w 0)
      | (k + 1) =>
          (if k + 1 < p + 1 then
              covGrad (I := I) (M := M) g ((b₀ + w) + (k + 1)) ((s₀ + w) + p)
                (dropTowerPsi g b₀ s₀ C p w (k + 1))
            else 0)
          + (slotExtend (I := I) (M := M) g ((b₀ + w) + k) ((s₀ + w) + p)
              (dropTowerPsi g b₀ s₀ C p w k) -
            castCcTensorSourceRank g ((s₀ + w) + (p + 1))
              (by omega : (b₀ + (w + 1)) + k = (b₀ + w) + (k + 1))
              (castCcTensorRank g ((b₀ + (w + 1)) + k)
                (by omega : (s₀ + (w + 1)) + p = (s₀ + w) + (p + 1))
                (dropTowerPsi g b₀ s₀ C p (w + 1) k)))

omit [BoundarylessManifold I M] [CompleteSpace E] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem dropTowerPsi_zero (g : SmoothRiemannianMetric I M) (b₀ s₀ : ℕ)
    (C : SmoothCcTensor g b₀ s₀) (w : ℕ) :
    dropTowerPsi (I := I) (M := M) g b₀ s₀ C 0 w =
      fun k => match k with
        | 0 => slotExtendIter (I := I) (M := M) g b₀ s₀ w C
        | (_ + 1) => 0 :=
  rfl

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem dropTowerPsi_spec (g : SmoothRiemannianMetric I M) (b₀ s₀ : ℕ)
    (C : SmoothCcTensor g b₀ s₀) (p w : ℕ) (W : SmoothCcTensor g 0 (b₀ + w)) :
    operatorFieldApplicationLeibnizTower (I := I) (M := M) g b₀ s₀ C p w W =
      ∑ k ∈ Finset.range (p + 1),
        ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + w) + k) ((s₀ + w) + p)
          (dropTowerPsi (I := I) (M := M) g b₀ s₀ C p w k)
          (iteratedCovGrad g 0 (b₀ + w) k W) := by
  induction p generalizing w W with
  | zero =>
      rw [Finset.sum_range_one]
      change ccOperatorFieldComp (I := I) (M := M) g 0 (b₀ + w) (s₀ + w)
          (slotExtendIter (I := I) (M := M) g b₀ s₀ w C) W = _
      rw [iteratedCovGrad_zero]
      rfl
  | succ p ih =>
      have hrec : operatorFieldApplicationLeibnizTower (I := I) (M := M) g b₀ s₀ C (p + 1) w W =
          covGrad g 0 ((s₀ + w) + p) (operatorFieldApplicationLeibnizTower (I := I) (M := M) g b₀ s₀ C p w W) -
            castCcTensorRank g 0 (by omega : (s₀ + (w + 1)) + p = (s₀ + w) + (p + 1))
              (operatorFieldApplicationLeibnizTower (I := I) (M := M) g b₀ s₀ C p (w + 1)
                (covGrad (I := I) (M := M) g 0 (b₀ + w) W)) := by
        rw [DropTower_covGrad_op (I := I) (M := M) g b₀ s₀ C p w W]; abel
      rw [hrec, ih w W, covGrad_dropNormalForm_sum (I := I) (M := M) g b₀ s₀ p w _ W]
      rw [ih (w + 1) (covGrad g 0 (b₀ + w) W), castCcTensorRank_finset_sum]
      rw [show (∑ k ∈ Finset.range (p + 1),
            castCcTensorRank g 0 (by omega : (s₀ + (w + 1)) + p = (s₀ + w) + (p + 1))
              (ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + (w + 1)) + k) ((s₀ + (w + 1)) + p)
                (dropTowerPsi (I := I) (M := M) g b₀ s₀ C p (w + 1) k)
                (iteratedCovGrad g 0 (b₀ + (w + 1)) k (covGrad g 0 (b₀ + w) W)))) =
          ∑ k ∈ Finset.range (p + 1),
            ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + w) + (k + 1)) ((s₀ + w) + (p + 1))
              (castCcTensorSourceRank g ((s₀ + w) + (p + 1))
                (by omega : (b₀ + (w + 1)) + k = (b₀ + w) + (k + 1))
                (castCcTensorRank g ((b₀ + (w + 1)) + k)
                  (by omega : (s₀ + (w + 1)) + p = (s₀ + w) + (p + 1))
                  (dropTowerPsi (I := I) (M := M) g b₀ s₀ C p (w + 1) k)))
              (iteratedCovGrad g 0 (b₀ + w) (k + 1) W) from
        Finset.sum_congr rfl (fun k _ =>
          castRankCc_operatorFieldComposition_drop_iteratedCovGrad_covGrad (I := I) (M := M) g b₀ s₀ p w k
            (dropTowerPsi (I := I) (M := M) g b₀ s₀ C p (w + 1) k) W)]
      rw [Finset.sum_add_distrib]
      rw [Finset.sum_range_succ' (fun j =>
        ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + w) + j) ((s₀ + w) + (p + 1))
          (dropTowerPsi (I := I) (M := M) g b₀ s₀ C (p + 1) w j)
          (iteratedCovGrad g 0 (b₀ + w) j W)) (p + 1)]
      have hPsi0 : dropTowerPsi (I := I) (M := M) g b₀ s₀ C (p + 1) w 0 =
          covGrad (I := I) (M := M) g ((b₀ + w) + 0) ((s₀ + w) + p)
            (dropTowerPsi (I := I) (M := M) g b₀ s₀ C p w 0) := rfl
      have hPsiSucc : ∀ k : ℕ, dropTowerPsi (I := I) (M := M) g b₀ s₀ C (p + 1) w (k + 1) =
          (if k + 1 < p + 1 then
              covGrad (I := I) (M := M) g ((b₀ + w) + (k + 1)) ((s₀ + w) + p)
                (dropTowerPsi (I := I) (M := M) g b₀ s₀ C p w (k + 1))
            else 0)
          + (slotExtend (I := I) (M := M) g ((b₀ + w) + k) ((s₀ + w) + p)
              (dropTowerPsi (I := I) (M := M) g b₀ s₀ C p w k) -
            castCcTensorSourceRank g ((s₀ + w) + (p + 1))
              (by omega : (b₀ + (w + 1)) + k = (b₀ + w) + (k + 1))
              (castCcTensorRank g ((b₀ + (w + 1)) + k)
                (by omega : (s₀ + (w + 1)) + p = (s₀ + w) + (p + 1))
                (dropTowerPsi (I := I) (M := M) g b₀ s₀ C p (w + 1) k))) := fun k => rfl
      rw [hPsi0]
      have hsplit : (∑ k ∈ Finset.range (p + 1),
            ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + w) + (k + 1)) ((s₀ + w) + (p + 1))
              (dropTowerPsi (I := I) (M := M) g b₀ s₀ C (p + 1) w (k + 1))
              (iteratedCovGrad g 0 (b₀ + w) (k + 1) W)) =
          (∑ k ∈ Finset.range (p + 1),
            ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + w) + (k + 1)) ((s₀ + w) + (p + 1))
              (if k + 1 < p + 1 then
                  covGrad (I := I) (M := M) g ((b₀ + w) + (k + 1)) ((s₀ + w) + p)
                    (dropTowerPsi (I := I) (M := M) g b₀ s₀ C p w (k + 1))
                else 0)
              (iteratedCovGrad g 0 (b₀ + w) (k + 1) W)) +
          ((∑ k ∈ Finset.range (p + 1),
            ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + w) + (k + 1)) ((s₀ + w) + (p + 1))
              (slotExtend (I := I) (M := M) g ((b₀ + w) + k) ((s₀ + w) + p)
                (dropTowerPsi (I := I) (M := M) g b₀ s₀ C p w k))
              (iteratedCovGrad g 0 (b₀ + w) (k + 1) W)) -
          (∑ k ∈ Finset.range (p + 1),
            ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + w) + (k + 1)) ((s₀ + w) + (p + 1))
              (castCcTensorSourceRank g ((s₀ + w) + (p + 1))
                (by omega : (b₀ + (w + 1)) + k = (b₀ + w) + (k + 1))
                (castCcTensorRank g ((b₀ + (w + 1)) + k)
                  (by omega : (s₀ + (w + 1)) + p = (s₀ + w) + (p + 1))
                  (dropTowerPsi (I := I) (M := M) g b₀ s₀ C p (w + 1) k)))
              (iteratedCovGrad g 0 (b₀ + w) (k + 1) W))) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [hPsiSucc k, operatorFieldComposition_add_left, operatorFieldComposition_sub_left]
      rw [hsplit]
      rw [show (∑ k ∈ Finset.range (p + 1),
            ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + w) + (k + 1)) ((s₀ + w) + (p + 1))
              (if k + 1 < p + 1 then
                  covGrad (I := I) (M := M) g ((b₀ + w) + (k + 1)) ((s₀ + w) + p)
                    (dropTowerPsi (I := I) (M := M) g b₀ s₀ C p w (k + 1))
                else 0)
              (iteratedCovGrad g 0 (b₀ + w) (k + 1) W)) =
          ∑ k ∈ Finset.range p,
            ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + w) + (k + 1)) ((s₀ + w) + (p + 1))
              (covGrad (I := I) (M := M) g ((b₀ + w) + (k + 1)) ((s₀ + w) + p)
                (dropTowerPsi (I := I) (M := M) g b₀ s₀ C p w (k + 1)))
              (iteratedCovGrad g 0 (b₀ + w) (k + 1) W) from by
        rw [Finset.sum_range_succ]
        rw [ite_eq_right (by omega : ¬ (p + 1 < p + 1)), operatorFieldComposition_zero_left, add_zero]
        refine Finset.sum_congr rfl (fun k hk => ?_)
        rw [ite_eq_left (by simp only [Finset.mem_range] at hk; omega : k + 1 < p + 1)]]
      rw [Finset.sum_range_succ' (fun k =>
        ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + w) + k) ((s₀ + w) + (p + 1))
          (covGrad (I := I) (M := M) g ((b₀ + w) + k) ((s₀ + w) + p)
            (dropTowerPsi (I := I) (M := M) g b₀ s₀ C p w k))
          (iteratedCovGrad g 0 (b₀ + w) k W)) p]
      abel

def dropFibreSup (g : SmoothRiemannianMetric I M) (b₀ s₀ : ℕ)
    (C : SmoothCcTensor g b₀ s₀) (p w k : ℕ) : ℝ :=
  ⨆ x : M, riemannianFiberNormSq (I := I) (M := M) g ((b₀ + w) + k) ((s₀ + w) + p) x
    ((dropTowerPsi (I := I) (M := M) g b₀ s₀ C p w k).toSection x)

omit [BoundarylessManifold I M] [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem dropFibreSup_bddAbove (g : SmoothRiemannianMetric I M) (b₀ s₀ : ℕ)
    (C : SmoothCcTensor g b₀ s₀) (p w k : ℕ) :
    BddAbove (Set.range fun x : M =>
      riemannianFiberNormSq (I := I) (M := M) g ((b₀ + w) + k) ((s₀ + w) + p) x
        ((dropTowerPsi (I := I) (M := M) g b₀ s₀ C p w k).toSection x)) := by
  obtain ⟨K, _, hK⟩ := exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g
    ((b₀ + w) + k) ((s₀ + w) + p) (dropTowerPsi (I := I) (M := M) g b₀ s₀ C p w k)
  exact ⟨K, by rintro _ ⟨x, rfl⟩; exact hK x⟩

omit [BoundarylessManifold I M] [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem dropFibreSup_fibre_le (g : SmoothRiemannianMetric I M) (b₀ s₀ : ℕ)
    (C : SmoothCcTensor g b₀ s₀) (p w k : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g ((b₀ + w) + k) ((s₀ + w) + p) x
        ((dropTowerPsi (I := I) (M := M) g b₀ s₀ C p w k).toSection x) ≤
      dropFibreSup (I := I) (M := M) g b₀ s₀ C p w k :=
  le_ciSup (dropFibreSup_bddAbove (I := I) (M := M) g b₀ s₀ C p w k) x

omit [BoundarylessManifold I M] [CompleteSpace E] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem dropFibreSup_nonneg (g : SmoothRiemannianMetric I M) (b₀ s₀ : ℕ)
    (C : SmoothCcTensor g b₀ s₀) (p w k : ℕ) :
    0 ≤ dropFibreSup (I := I) (M := M) g b₀ s₀ C p w k :=
  Real.iSup_nonneg fun x => riemannianFiberNormSq_nonneg (I := I) (M := M) g ((b₀ + w) + k)
    ((s₀ + w) + p) x ((dropTowerPsi (I := I) (M := M) g b₀ s₀ C p w k).toSection x)

omit [BoundarylessManifold I M] [CompleteSpace E] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem dropFibreSup_le_of_fibreNormSup (g : SmoothRiemannianMetric I M) (b₀ s₀ : ℕ)
    (C : SmoothCcTensor g b₀ s₀) (p w k : ℕ) {K : ℝ} (hK_nonneg : 0 ≤ K)
    (hK : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g ((b₀ + w) + k) ((s₀ + w) + p) x
      ((dropTowerPsi (I := I) (M := M) g b₀ s₀ C p w k).toSection x) ≤ K) :
    dropFibreSup (I := I) (M := M) g b₀ s₀ C p w k ≤ K :=
  Real.iSup_le hK hK_nonneg

omit [BoundarylessManifold I M] [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem dropFibreSup_spec (g : SmoothRiemannianMetric I M) (b₀ s₀ : ℕ)
    (C : SmoothCcTensor g b₀ s₀) (p w k : ℕ)
    (W : SmoothCcTensor g 0 ((b₀ + w) + k)) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g 0 ((s₀ + w) + p) x
        ((ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + w) + k) ((s₀ + w) + p)
          (dropTowerPsi (I := I) (M := M) g b₀ s₀ C p w k) W).toSection x) ≤
      dropFibreSup (I := I) (M := M) g b₀ s₀ C p w k *
        riemannianFiberNormSq (I := I) (M := M) g 0 ((b₀ + w) + k) x (W.toSection x) := by
  rw [operatorFieldComposition_toSection (I := I) (M := M) g 0 ((b₀ + w) + k) ((s₀ + w) + p)
    (dropTowerPsi (I := I) (M := M) g b₀ s₀ C p w k) W x]
  refine le_trans (riemannianFiberNormSq_compRS_le_mul (I := I) (M := M) g 0 ((b₀ + w) + k)
    ((s₀ + w) + p) x ((dropTowerPsi (I := I) (M := M) g b₀ s₀ C p w k).toSection x)
    (W.toSection x)) ?_
  exact mul_le_mul_of_nonneg_right (dropFibreSup_fibre_le (I := I) (M := M) g b₀ s₀ C p w k x)
    (riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 ((b₀ + w) + k) x (W.toSection x))

def dropKappa (g : SmoothRiemannianMetric I M) (b₀ s₀ : ℕ) (C : SmoothCcTensor g b₀ s₀) :
    ℕ → ℕ → ℝ :=
  fun p w => (p + 1 : ℝ) * ∑ k ∈ Finset.range (p + 1), dropFibreSup (I := I) (M := M) g b₀ s₀ C p w
               k

omit [BoundarylessManifold I M] [CompleteSpace E] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem dropKappa_eq_explicit (g : SmoothRiemannianMetric I M) (b₀ s₀ : ℕ)
    (C : SmoothCcTensor g b₀ s₀) (p w : ℕ) :
    dropKappa (I := I) (M := M) g b₀ s₀ C p w =
      (p + 1 : ℝ) * ∑ k ∈ Finset.range (p + 1), dropFibreSup (I := I) (M := M) g b₀ s₀ C p w k :=
  rfl

omit [BoundarylessManifold I M] [CompleteSpace E] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem dropKappa_nonneg (g : SmoothRiemannianMetric I M) (b₀ s₀ : ℕ)
    (C : SmoothCcTensor g b₀ s₀) (p w : ℕ) :
    0 ≤ dropKappa (I := I) (M := M) g b₀ s₀ C p w :=
  mul_nonneg (by positivity)
    (Finset.sum_nonneg fun k _ => dropFibreSup_nonneg (I := I) (M := M) g b₀ s₀ C p w k)

omit [BoundarylessManifold I M] [CompleteSpace E] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem dropKappa_le_of_fibreNormSup (g : SmoothRiemannianMetric I M) (b₀ s₀ : ℕ)
    (C : SmoothCcTensor g b₀ s₀) (p w : ℕ) (S : ℕ → ℕ → ℕ → ℝ)
    (hS : ∀ k ∈ Finset.range (p + 1), dropFibreSup (I := I) (M := M) g b₀ s₀ C p w k ≤ S p w k) :
    dropKappa (I := I) (M := M) g b₀ s₀ C p w ≤
      (p + 1 : ℝ) * ∑ k ∈ Finset.range (p + 1), S p w k := by
  rw [dropKappa_eq_explicit]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hS) (by positivity)

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem dropTower_riemannianFiberNormSq_op_le (g : SmoothRiemannianMetric I M) (b₀ s₀ : ℕ)
    (C : SmoothCcTensor g b₀ s₀) (p w : ℕ) (W : SmoothCcTensor g 0 (b₀ + w)) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g 0 ((s₀ + w) + p) x
        ((operatorFieldApplicationLeibnizTower (I := I) (M := M) g b₀ s₀ C p w W).toSection x) ≤
      dropKappa (I := I) (M := M) g b₀ s₀ C p w * ∑ q ∈ Finset.range (p + 1),
        riemannianFiberNormSq (I := I) (M := M) g 0 ((b₀ + w) + q) x
          ((iteratedCovGrad g 0 (b₀ + w) q W).toSection x) := by
  set Ck : ℕ → ℝ := fun k => dropFibreSup (I := I) (M := M) g b₀ s₀ C p w k with hCk_def
  have hCk_nn : ∀ k, 0 ≤ Ck k := fun k => dropFibreSup_nonneg (I := I) (M := M) g b₀ s₀ C p w k
  set a : ℕ → ℝ := fun k => riemannianFiberNormSq (I := I) (M := M) g 0 ((b₀ + w) + k) x
    ((iteratedCovGrad g 0 (b₀ + w) k W).toSection x) with ha_def
  have ha_nn : ∀ k, 0 ≤ a k := fun k =>
    riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 ((b₀ + w) + k) x _
  rw [dropKappa_eq_explicit, dropTowerPsi_spec (I := I) (M := M) g b₀ s₀ C p w W,
    SmoothCcTensor.toSection_sum_apply]
  refine le_trans (riemannianFiberNormSq_sum_le_card_mul (I := I) (M := M) g 0 ((s₀ + w) + p) x
    (Finset.range (p + 1))
    (fun k => (ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + w) + k) ((s₀ + w) + p)
      (dropTowerPsi (I := I) (M := M) g b₀ s₀ C p w k)
      (iteratedCovGrad g 0 (b₀ + w) k W)).toSection x)) ?_
  rw [Finset.card_range]
  have hsummand : ∀ k ∈ Finset.range (p + 1),
      riemannianFiberNormSq (I := I) (M := M) g 0 ((s₀ + w) + p) x
          ((ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + w) + k) ((s₀ + w) + p)
            (dropTowerPsi (I := I) (M := M) g b₀ s₀ C p w k)
            (iteratedCovGrad g 0 (b₀ + w) k W)).toSection x) ≤ Ck k * a k := fun k _ =>
    dropFibreSup_spec (I := I) (M := M) g b₀ s₀ C p w k _ x
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hsummand) (by positivity)) ?_
  have hCa_le : (∑ k ∈ Finset.range (p + 1), Ck k * a k) ≤
      (∑ k ∈ Finset.range (p + 1), Ck k) * ∑ k ∈ Finset.range (p + 1), a k := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum (fun k _ => ?_)
    refine mul_le_mul_of_nonneg_left ?_ (hCk_nn k)
    exact Finset.single_le_sum (f := a) (fun j _ => ha_nn j) ‹k ∈ Finset.range (p + 1)›
  rw [show ((p + 1 : ℕ) : ℝ) = (p : ℝ) + 1 from by push_cast; ring]
  calc (p + 1 : ℝ) * ∑ k ∈ Finset.range (p + 1), Ck k * a k
      ≤ (p + 1 : ℝ) * ((∑ k ∈ Finset.range (p + 1), Ck k) * ∑ k ∈ Finset.range (p + 1), a k) :=
        mul_le_mul_of_nonneg_left hCa_le (by positivity)
    _ = (p + 1 : ℝ) * (∑ k ∈ Finset.range (p + 1), Ck k) * ∑ k ∈ Finset.range (p + 1), a k :=
      by ring

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem exists_dropTower_jet_bound (g : SmoothRiemannianMetric I M) (b₀ s₀ : ℕ)
    (C : SmoothCcTensor g b₀ s₀) (p w : ℕ) :
    ∃ kappa : ℝ, 0 ≤ kappa ∧
      ∀ (W : SmoothCcTensor g 0 (b₀ + w)) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g 0 ((s₀ + w) + p) x
            ((operatorFieldApplicationLeibnizTower (I := I) (M := M) g b₀ s₀ C p w W).toSection x) ≤
          kappa * ∑ q ∈ Finset.range (p + 1),
            riemannianFiberNormSq (I := I) (M := M) g 0 ((b₀ + w) + q) x
              ((iteratedCovGrad g 0 (b₀ + w) q W).toSection x) :=
  ⟨dropKappa (I := I) (M := M) g b₀ s₀ C p w, dropKappa_nonneg (I := I) (M := M) g b₀ s₀ C p w,
    fun W x => dropTower_riemannianFiberNormSq_op_le (I := I) (M := M) g b₀ s₀ C p w W x⟩

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem dropTower_riemannianFiberNormSq_iteratedCovGrad_grid (g : SmoothRiemannianMetric I M) (b₀ s₀ : ℕ)
    (C : SmoothCcTensor g b₀ s₀) (j : ℕ) :
    ∀ (p w : ℕ) (W : SmoothCcTensor g 0 (b₀ + w)) (x : M),
      riemannianFiberNormSq (I := I) (M := M) g 0 (((s₀ + w) + p) + j) x
          ((iteratedCovGrad g 0 ((s₀ + w) + p) j
            (operatorFieldApplicationLeibnizTower (I := I) (M := M) g b₀ s₀ C p w W)).toSection x) ≤
        (4 : ℝ) ^ j * gridWindowSum (dropKappa (I := I) (M := M) g b₀ s₀ C) p w j *
          ∑ q ∈ Finset.range (p + j + 1),
            riemannianFiberNormSq (I := I) (M := M) g 0 ((b₀ + w) + q) x
              ((iteratedCovGrad g 0 (b₀ + w) q W).toSection x) := by
  induction j with
  | zero =>
      intro p w W x
      have hrhs : (4 : ℝ) ^ 0 * gridWindowSum (dropKappa (I := I) (M := M) g b₀ s₀ C) p w 0 *
            ∑ q ∈ Finset.range (p + 0 + 1),
              riemannianFiberNormSq (I := I) (M := M) g 0 ((b₀ + w) + q) x
                ((iteratedCovGrad g 0 (b₀ + w) q W).toSection x) =
          dropKappa (I := I) (M := M) g b₀ s₀ C p w * ∑ q ∈ Finset.range (p + 1),
              riemannianFiberNormSq (I := I) (M := M) g 0 ((b₀ + w) + q) x
                ((iteratedCovGrad g 0 (b₀ + w) q W).toSection x) := by
        rw [pow_zero, one_mul, gridWindowSum_zero, Nat.add_zero]
      rw [iteratedCovGrad_zero, hrhs]
      exact dropTower_riemannianFiberNormSq_op_le (I := I) (M := M) g b₀ s₀ C p w W x
  | succ j ih =>
      intro p w W x
      set K : ℝ := gridWindowSum (dropKappa (I := I) (M := M) g b₀ s₀ C) p w (j + 1) with hK_def
      set S : ℝ := ∑ q ∈ Finset.range (p + (j + 1) + 1),
        riemannianFiberNormSq (I := I) (M := M) g 0 ((b₀ + w) + q) x
          ((iteratedCovGrad g 0 (b₀ + w) q W).toSection x) with hS_def
      have hK_nn : 0 ≤ K :=
        gridWindowSum_nonneg (dropKappa_nonneg (I := I) (M := M) g b₀ s₀ C) p w (j + 1)
      have hS_nn : 0 ≤ S := Finset.sum_nonneg fun q _ =>
        riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 ((b₀ + w) + q) x _
      have hpow_nn : (0 : ℝ) ≤ (4 : ℝ) ^ j := by positivity
      rw [show riemannianFiberNormSq (I := I) (M := M) g 0 (((s₀ + w) + p) + (j + 1)) x
            ((iteratedCovGrad g 0 ((s₀ + w) + p) (j + 1)
              (operatorFieldApplicationLeibnizTower (I := I) (M := M) g b₀ s₀ C p w W)).toSection x) =
          riemannianFiberNormSq (I := I) (M := M) g 0 ((((s₀ + w) + p) + 1) + j) x
            ((iteratedCovGrad g 0 (((s₀ + w) + p) + 1) j
              (covGrad g 0 ((s₀ + w) + p)
                (operatorFieldApplicationLeibnizTower (I := I) (M := M) g b₀ s₀ C p w W))).toSection x) from
        (riemannianFiberNormSq_iteratedCovGrad_covGrad_comm_drop g ((s₀ + w) + p) j
          (operatorFieldApplicationLeibnizTower (I := I) (M := M) g b₀ s₀ C p w W) x).symm]
      rw [DropTower_covGrad_op (I := I) (M := M) g b₀ s₀ C p w W, iteratedCovGrad_add]
      refine (riemannianFiberNormSq_add_le (I := I) (M := M) g 0 ((((s₀ + w) + p) + 1) + j) x
          ((iteratedCovGrad g 0 (((s₀ + w) + p) + 1) j
            (operatorFieldApplicationLeibnizTower (I := I) (M := M) g b₀ s₀ C (p + 1) w W)).toSection x)
          ((iteratedCovGrad g 0 (((s₀ + w) + p) + 1) j
            (castCcTensorRank g 0 (by omega : (s₀ + (w + 1)) + p = (s₀ + w) + (p + 1))
              (operatorFieldApplicationLeibnizTower (I := I) (M := M) g b₀ s₀ C p (w + 1)
                (covGrad g 0 (b₀ + w) W)))).toSection x)).trans ?_
      set kA : ℝ := gridWindowSum (dropKappa (I := I) (M := M) g b₀ s₀ C) (p + 1) w j with hkA_def
      set kB : ℝ := gridWindowSum (dropKappa (I := I) (M := M) g b₀ s₀ C) p (w + 1) j with hkB_def
      set sA : ℝ := ∑ q ∈ Finset.range ((p + 1) + j + 1),
        riemannianFiberNormSq (I := I) (M := M) g 0 ((b₀ + w) + q) x
          ((iteratedCovGrad g 0 (b₀ + w) q W).toSection x) with hsA_def
      set sB : ℝ := ∑ q ∈ Finset.range (p + j + 1),
        riemannianFiberNormSq (I := I) (M := M) g 0 ((b₀ + w) + (q + 1)) x
          ((iteratedCovGrad g 0 (b₀ + w) (q + 1) W).toSection x) with hsB_def
      have hA : riemannianFiberNormSq (I := I) (M := M) g 0 (((s₀ + w) + (p + 1)) + j) x
            ((iteratedCovGrad g 0 ((s₀ + w) + (p + 1)) j
              (operatorFieldApplicationLeibnizTower (I := I) (M := M) g b₀ s₀ C (p + 1) w W)).toSection x) ≤
          (4 : ℝ) ^ j * (kA * sA) := by
        refine (ih (p + 1) w W x).trans_eq ?_
        rw [hkA_def, hsA_def, mul_assoc]
      have hB0 := ih p (w + 1) (covGrad g 0 (b₀ + w) W) x
      have hBshift : gridWindowSum (dropKappa (I := I) (M := M) g b₀ s₀ C) p (w + 1) j *
            ∑ q ∈ Finset.range (p + j + 1),
              riemannianFiberNormSq (I := I) (M := M) g 0 ((b₀ + (w + 1)) + q) x
                ((iteratedCovGrad g 0 (b₀ + (w + 1)) q (covGrad g 0 (b₀ + w) W)).toSection x) =
          kB * sB := by
        rw [hkB_def, hsB_def]
        congr 1
        exact Finset.sum_congr rfl fun q _ =>
          riemannianFiberNormSq_iteratedCovGrad_covGrad_comm_drop g (b₀ + w) q W x
      have hB : riemannianFiberNormSq (I := I) (M := M) g 0 (((s₀ + (w + 1)) + p) + j) x
            ((iteratedCovGrad g 0 ((s₀ + (w + 1)) + p) j
              (operatorFieldApplicationLeibnizTower (I := I) (M := M) g b₀ s₀ C p (w + 1)
                (covGrad g 0 (b₀ + w) W))).toSection x) ≤
          (4 : ℝ) ^ j * (kB * sB) := by
        refine hB0.trans_eq ?_
        rw [mul_assoc, ← hBshift]
      have hkA_le : kA ≤ K := by
        rw [hkA_def, hK_def]
        exact gridWindowSum_shift_le (dropKappa_nonneg (I := I) (M := M) g b₀ s₀ C)
          p w j 1 0 le_rfl (Nat.zero_le _)
      have hkB_le : kB ≤ K := by
        rw [hkB_def, hK_def]
        exact gridWindowSum_shift_le (dropKappa_nonneg (I := I) (M := M) g b₀ s₀ C)
          p w j 0 1 (Nat.zero_le _) le_rfl
      have hsA_le : sA ≤ S := by
        rw [hsA_def, hS_def]
        exact le_of_eq (Finset.sum_congr
          (by rw [show (p + 1) + j + 1 = p + (j + 1) + 1 from by omega])
          (fun _ _ => rfl))
      have hsB_le : sB ≤ S := by
        rw [hsB_def, hS_def]
        refine le_trans (sum_range_shift_le_drop (p + j + 1)
          (fun q => riemannianFiberNormSq (I := I) (M := M) g 0 ((b₀ + w) + q) x
            ((iteratedCovGrad g 0 (b₀ + w) q W).toSection x))
          (fun q => riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 ((b₀ + w) + q) x _)) ?_
        exact le_of_eq (Finset.sum_congr
          (by rw [show (p + j + 1) + 1 = p + (j + 1) + 1 from by omega])
          (fun _ _ => rfl))
      have hkA_nn : 0 ≤ kA :=
        gridWindowSum_nonneg (dropKappa_nonneg (I := I) (M := M) g b₀ s₀ C) (p + 1) w j
      have hkB_nn : 0 ≤ kB :=
        gridWindowSum_nonneg (dropKappa_nonneg (I := I) (M := M) g b₀ s₀ C) p (w + 1) j
      have hsA_nn : 0 ≤ sA :=
        Finset.sum_nonneg fun q _ => riemannianFiberNormSq_nonneg (I := I) (M := M) g 0
                                       ((b₀ + w) + q) x _
      have hsB_nn : 0 ≤ sB :=
        Finset.sum_nonneg fun q _ =>
          riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 ((b₀ + w) + (q + 1)) x _
      have hprodA : kA * sA ≤ K * S := mul_le_mul hkA_le hsA_le hsA_nn hK_nn
      have hprodB : kB * sB ≤ K * S := mul_le_mul hkB_le hsB_le hsB_nn hK_nn
      have hgoal : (2 : ℝ) * ((4 : ℝ) ^ j * (kA * sA)) +
            (2 : ℝ) * ((4 : ℝ) ^ j * (kB * sB)) ≤
          (4 : ℝ) ^ (j + 1) * (K * S) := by
        have h4 : (4 : ℝ) ^ (j + 1) = 4 * (4 : ℝ) ^ j := by rw [pow_succ]; ring
        rw [h4]
        nlinarith [hprodA, hprodB, hpow_nn,
          mul_le_mul_of_nonneg_left hprodA hpow_nn,
          mul_le_mul_of_nonneg_left hprodB hpow_nn]
      have htarget : (4 : ℝ) ^ (j + 1) * (K * S) =
          (4 : ℝ) ^ (j + 1) * gridWindowSum (dropKappa (I := I) (M := M) g b₀ s₀ C) p w (j + 1) *
            ∑ q ∈ Finset.range (p + (j + 1) + 1),
              riemannianFiberNormSq (I := I) (M := M) g 0 ((b₀ + w) + q) x
                ((iteratedCovGrad g 0 (b₀ + w) q W).toSection x) := by
        rw [hK_def, hS_def, mul_assoc]
      rw [htarget] at hgoal
      refine le_trans ?_ hgoal
      have hb_eq : riemannianFiberNormSq (I := I) (M := M) g 0 ((((s₀ + w) + p) + 1) + j) x
            ((iteratedCovGrad g 0 (((s₀ + w) + p) + 1) j
              (castCcTensorRank g 0 (by omega : (s₀ + (w + 1)) + p = (s₀ + w) + (p + 1))
                (operatorFieldApplicationLeibnizTower (I := I) (M := M) g b₀ s₀ C p (w + 1)
                  (covGrad g 0 (b₀ + w) W)))).toSection x) =
          riemannianFiberNormSq (I := I) (M := M) g 0 (((s₀ + (w + 1)) + p) + j) x
            ((iteratedCovGrad g 0 ((s₀ + (w + 1)) + p) j
              (operatorFieldApplicationLeibnizTower (I := I) (M := M) g b₀ s₀ C p (w + 1)
                (covGrad g 0 (b₀ + w) W))).toSection x) :=
        riemannianFiberNormSq_iteratedCovGrad_castCcTensorRank g 0
          (by omega : (s₀ + (w + 1)) + p = (s₀ + w) + (p + 1))
          (operatorFieldApplicationLeibnizTower (I := I) (M := M) g b₀ s₀ C p (w + 1) (covGrad g 0 (b₀ + w) W)) j x
      rw [hb_eq]
      exact add_le_add (mul_le_mul_of_nonneg_left hA (by norm_num))
        (mul_le_mul_of_nonneg_left hB (by norm_num))

omit [BoundarylessManifold I M] [CompleteSpace E] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem dropTowerOp_zero_eq_operatorFieldApply (g : SmoothRiemannianMetric I M) (b₀ s₀ : ℕ)
    (C : SmoothCcTensor g b₀ s₀) (W : SmoothCcTensor g 0 b₀) :
    operatorFieldApplicationLeibnizTower (I := I) (M := M) g b₀ s₀ C 0 0 W = operatorFieldApply (I := I) (M := M) g b₀
      s₀ C W := by
  change ccOperatorFieldComp (I := I) (M := M) g 0 (b₀ + 0) (s₀ + 0)
      (slotExtendIter (I := I) (M := M) g b₀ s₀ 0 C) W = _
  simp only [slotExtendIter, Nat.add_zero]
  rw [operatorFieldComposition_zero_eq_operatorFieldApply (I := I) (M := M) g b₀ s₀ C W]

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem operatorFieldApplication_iteratedCovGrad_drop_singleSum_le_explicit (g : SmoothRiemannianMetric I M)
    (b₀ s₀ : ℕ)
    (C : SmoothCcTensor g b₀ s₀) (W : SmoothCcTensor g 0 b₀) (j : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g 0 (s₀ + j) x
        ((iteratedCovGrad g 0 s₀ j (operatorFieldApply (I := I) (M := M) g b₀ s₀ C W)).toSection x)
          ≤
      ((4 : ℝ) ^ j * gridWindowSum (dropKappa (I := I) (M := M) g b₀ s₀ C) 0 0 j) *
        ∑ q ∈ Finset.range (j + 1),
          riemannianFiberNormSq (I := I) (M := M) g 0 (b₀ + q) x
            ((iteratedCovGrad g 0 b₀ q W).toSection x) := by
  have hgrid := dropTower_riemannianFiberNormSq_iteratedCovGrad_grid (I := I) (M := M) g b₀ s₀ C j 0 0 W x
  rw [dropTowerOp_zero_eq_operatorFieldApply (I := I) (M := M) g b₀ s₀ C W] at hgrid
  simpa only [Nat.add_zero, Nat.zero_add, mul_assoc] using hgrid

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem operatorFieldApplication_iteratedCovGrad_drop_singleSum_le (g : SmoothRiemannianMetric I M) (b₀ s₀ : ℕ)
    (C : SmoothCcTensor g b₀ s₀) :
    ∃ K : ℕ → ℝ, (∀ j, 0 ≤ K j) ∧
      ∀ (W : SmoothCcTensor g 0 b₀) (j : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g 0 (s₀ + j) x
            ((iteratedCovGrad g 0 s₀ j (operatorFieldApply (I := I) (M := M) g b₀ s₀ C W)).toSection
              x) ≤
          K j * ∑ q ∈ Finset.range (j + 1),
            riemannianFiberNormSq (I := I) (M := M) g 0 (b₀ + q) x
              ((iteratedCovGrad g 0 b₀ q W).toSection x) :=
  ⟨fun j => (4 : ℝ) ^ j * gridWindowSum (dropKappa (I := I) (M := M) g b₀ s₀ C) 0 0 j,
    fun j => mul_nonneg (by positivity)
      (gridWindowSum_nonneg (dropKappa_nonneg (I := I) (M := M) g b₀ s₀ C) 0 0 j),
    fun W j x => operatorFieldApplication_iteratedCovGrad_drop_singleSum_le_explicit (I := I) (M := M) g b₀ s₀ C W j x⟩

end Spectral
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/OperatorField/Bounds/ApplicationJets.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/OperatorField/Algebra/IteratedApplication.lean ======
section

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature

noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]
variable [CompleteSpace E]

def operatorFieldApplicationLeibnizPsi (g : SmoothRiemannianMetric I M) (b c : ℕ)
    (Φ : SmoothCcTensor g b c) :
    ∀ (i k : ℕ), SmoothCcTensor g (b + k) (c + i)
  | 0, k => match k with
      | 0 => Φ
      | (_ + 1) => 0
  | (i + 1), k => match k with
      | 0 => covGrad (I := I) (M := M) g (b + 0) (c + i) (operatorFieldApplicationLeibnizPsi g b c Φ i 0)
      | (j + 1) =>
          (if j + 1 < i + 1 then
              covGrad (I := I) (M := M) g (b + (j + 1)) (c + i) (operatorFieldApplicationLeibnizPsi g b c Φ i (j + 1))
            else 0) +
            castCcTensorSourceRank g (c + (i + 1)) (by omega : (b + j) + 1 = b + (j + 1))
              (castCcTensorRank g ((b + j) + 1) (by omega : (c + i) + 1 = c + (i + 1))
                (slotExtend (I := I) (M := M) g (b + j) (c + i) (operatorFieldApplicationLeibnizPsi g b c Φ i j)))


omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private theorem covGrad_operatorFieldApplicationLeibniz_sum (g : SmoothRiemannianMetric I M) (a b c i : ℕ)
    (Ψ : (k : ℕ) → SmoothCcTensor g (b + k) (c + i)) (W : SmoothCcTensor g a b) :
    covGrad (I := I) (M := M) g a (c + i)
        (∑ k ∈ Finset.range (i + 1),
          ccOperatorFieldComp (I := I) (M := M) g a (b + k) (c + i) (Ψ k)
            (iteratedCovGrad g a b k W)) =
      ∑ k ∈ Finset.range (i + 1),
        (ccOperatorFieldComp (I := I) (M := M) g a (b + k) (c + (i + 1))
            (covGrad (I := I) (M := M) g (b + k) (c + i) (Ψ k)) (iteratedCovGrad g a b k W) +
          ccOperatorFieldComp (I := I) (M := M) g a (b + (k + 1)) (c + (i + 1))
            (slotExtend (I := I) (M := M) g (b + k) (c + i) (Ψ k))
            (iteratedCovGrad g a b (k + 1) W)) := by
  rw [covGrad_finset_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [covGrad_operatorFieldComposition_eq (I := I) (M := M) g a (b + k) (c + i) (Ψ k) (iteratedCovGrad g a b k W)]
  rw [show covGrad (I := I) (M := M) g a (b + k) (iteratedCovGrad g a b k W) =
      iteratedCovGrad g a b (k + 1) W from (iteratedCovGrad_succ g a b k W).symm]
  congr 1


omit [BoundarylessManifold I M] [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private theorem operatorFieldApplicationLeibnizPsi_succ_zero (g : SmoothRiemannianMetric I M) (b c : ℕ)
    (Φ : SmoothCcTensor g b c) (i : ℕ) :
    operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ (i + 1) 0 =
      covGrad (I := I) (M := M) g (b + 0) (c + i) (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i 0) :=
  rfl


omit [BoundarylessManifold I M] [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private theorem operatorFieldApplicationLeibnizPsi_succ_succ (g : SmoothRiemannianMetric I M) (b c : ℕ)
    (Φ : SmoothCcTensor g b c) (i j : ℕ) :
    operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ (i + 1) (j + 1) =
      (if j + 1 < i + 1 then
          covGrad (I := I) (M := M) g (b + (j + 1)) (c + i)
            (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i (j + 1))
        else 0) +
        castCcTensorSourceRank g (c + (i + 1)) (by omega : (b + j) + 1 = b + (j + 1))
          (castCcTensorRank g ((b + j) + 1) (by omega : (c + i) + 1 = c + (i + 1))
            (slotExtend (I := I) (M := M) g (b + j) (c + i)
              (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i j))) :=
  rfl


omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem iteratedCovGrad_operatorFieldComposition_eq (g : SmoothRiemannianMetric I M) (a b c : ℕ)
    (Φ : SmoothCcTensor g b c) (W : SmoothCcTensor g a b) (i : ℕ) :
    iteratedCovGrad (I := I) g a c i (ccOperatorFieldComp (I := I) (M := M) g a b c Φ W) =
      ∑ k ∈ Finset.range (i + 1),
        ccOperatorFieldComp (I := I) (M := M) g a (b + k) (c + i)
          (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i k)
          (iteratedCovGrad (I := I) g a b k W) := by
  classical
  induction i with
  | zero =>
      rw [iteratedCovGrad_zero, Finset.sum_range_one, iteratedCovGrad_zero]
      rfl
  | succ i ih =>
      rw [iteratedCovGrad_succ, ih]
      rw [covGrad_operatorFieldApplicationLeibniz_sum (I := I) (M := M) g a b c i
        (fun k => operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i k) W]
      rw [show (∑ k ∈ Finset.range (i + 1),
            (ccOperatorFieldComp (I := I) (M := M) g a (b + k) (c + (i + 1))
                (covGrad (I := I) (M := M) g (b + k) (c + i)
                  (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i k))
                (iteratedCovGrad g a b k W) +
              ccOperatorFieldComp (I := I) (M := M) g a (b + (k + 1)) (c + (i + 1))
                (slotExtend (I := I) (M := M) g (b + k) (c + i)
                  (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i k))
                (iteratedCovGrad g a b (k + 1) W))) =
          (∑ k ∈ Finset.range (i + 1),
            ccOperatorFieldComp (I := I) (M := M) g a (b + k) (c + (i + 1))
              (covGrad (I := I) (M := M) g (b + k) (c + i)
                (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i k))
              (iteratedCovGrad g a b k W)) +
          (∑ k ∈ Finset.range (i + 1),
            ccOperatorFieldComp (I := I) (M := M) g a (b + (k + 1)) (c + (i + 1))
              (slotExtend (I := I) (M := M) g (b + k) (c + i)
                (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i k))
              (iteratedCovGrad g a b (k + 1) W)) from Finset.sum_add_distrib]
      rw [Finset.sum_range_succ' (fun j =>
        ccOperatorFieldComp (I := I) (M := M) g a (b + j) (c + (i + 1))
          (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ (i + 1) j)
          (iteratedCovGrad g a b j W)) (i + 1)]
      rw [show (∑ k ∈ Finset.range (i + 1),
            ccOperatorFieldComp (I := I) (M := M) g a (b + (k + 1)) (c + (i + 1))
              (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ (i + 1) (k + 1))
              (iteratedCovGrad g a b (k + 1) W)) =
          (∑ k ∈ Finset.range (i + 1),
            ccOperatorFieldComp (I := I) (M := M) g a (b + (k + 1)) (c + (i + 1))
              (if k + 1 < i + 1 then
                  covGrad (I := I) (M := M) g (b + (k + 1)) (c + i)
                    (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i (k + 1))
                else 0)
              (iteratedCovGrad g a b (k + 1) W)) +
          (∑ k ∈ Finset.range (i + 1),
            ccOperatorFieldComp (I := I) (M := M) g a (b + (k + 1)) (c + (i + 1))
              (slotExtend (I := I) (M := M) g (b + k) (c + i)
                (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i k))
              (iteratedCovGrad g a b (k + 1) W)) from by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [operatorFieldApplicationLeibnizPsi_succ_succ]
        rw [show castCcTensorSourceRank g (c + (i + 1)) (by omega : (b + k) + 1 = b + (k + 1))
              (castCcTensorRank g ((b + k) + 1) (by omega : (c + i) + 1 = c + (i + 1))
                (slotExtend (I := I) (M := M) g (b + k) (c + i)
                  (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i k))) =
            slotExtend (I := I) (M := M) g (b + k) (c + i)
              (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i k) from by
          rw [castCcTensorRank, castCcTensorSourceRank]]
        rw [operatorFieldComposition_add_left]]
      rw [show (∑ k ∈ Finset.range (i + 1),
            ccOperatorFieldComp (I := I) (M := M) g a (b + (k + 1)) (c + (i + 1))
              (if k + 1 < i + 1 then
                  covGrad (I := I) (M := M) g (b + (k + 1)) (c + i)
                    (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i (k + 1))
                else 0)
              (iteratedCovGrad g a b (k + 1) W)) =
          ∑ k ∈ Finset.range i,
            ccOperatorFieldComp (I := I) (M := M) g a (b + (k + 1)) (c + (i + 1))
              (covGrad (I := I) (M := M) g (b + (k + 1)) (c + i)
                (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i (k + 1)))
              (iteratedCovGrad g a b (k + 1) W) from by
        rw [Finset.sum_range_succ]
        rw [ite_eq_right (by omega : ¬ (i + 1 < i + 1)), operatorFieldComposition_zero_left, add_zero]
        refine Finset.sum_congr rfl (fun k hk => ?_)
        rw [ite_eq_left (by simp only [Finset.mem_range] at hk; omega : k + 1 < i + 1)]]
      rw [Finset.sum_range_succ' (fun k =>
        ccOperatorFieldComp (I := I) (M := M) g a (b + k) (c + (i + 1))
          (covGrad (I := I) (M := M) g (b + k) (c + i)
            (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i k))
          (iteratedCovGrad g a b k W)) i]
      rw [operatorFieldApplicationLeibnizPsi_succ_zero]
      abel


omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem iteratedCovGrad_operatorFieldApply_eq (g : SmoothRiemannianMetric I M) (b s : ℕ)
    (Φ : SmoothCcTensor g b s) (W : SmoothCcTensor g 0 b) (i : ℕ) :
    iteratedCovGrad (I := I) g 0 s i (operatorFieldApply (I := I) (M := M) g b s Φ W) =
      ∑ k ∈ Finset.range (i + 1),
        ccOperatorFieldComp (I := I) (M := M) g 0 (b + k) (s + i)
          (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b s Φ i k)
          (iteratedCovGrad (I := I) g 0 b k W) := by
  rw [← operatorFieldComposition_zero_eq_operatorFieldApply (I := I) (M := M) g b s Φ W]
  exact iteratedCovGrad_operatorFieldComposition_eq (I := I) (M := M) g 0 b s Φ W i

end Spectral
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/OperatorField/Algebra/IteratedApplication.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/SlotExtension/Parallelism.lean ======
section

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Integral.L2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private theorem core_curry_reading (g₀ : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : Integral.L2.SmoothCcTensor g₀ r s) (x : M) (v : E)
    (D : Tensor0SBundle.Tensor0SSpace (r + 1) I x) (v0 : E) :
    (Tensor0SBundle.tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x
        ((show Tensor0SBundle.Tensor0SSpace (r + 1) I x →L[ℝ] Tensor0SBundle.Tensor0SSpace (s + 1) I
          x from
          Analysis.Parabolic.TensorSpectral.tensorCovDerivAt (I := I) (M := M) g₀ (r + 1) (s + 1)
            (DifferentialGeometry.Analysis.Spectral.slotExtend (I := I)
              (M := M) g₀ r s Φ) x v) D))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm v0) =
      (show Tensor0SBundle.Tensor0SSpace r I x →L[ℝ] Tensor0SBundle.Tensor0SSpace s I x from
        Analysis.Parabolic.TensorSpectral.tensorCovDerivAt (I := I) (M := M) g₀ r s Φ x v)
        ((Tensor0SBundle.tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x) D
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm v0)) := by
  classical
  obtain ⟨w, hw⟩ := ContMDiffSection.exists_eq_at (I := I)
    (F := Tensor0SModel (r + 1) ℝ E) (V := fun y : M => Tensor0SSpace (r + 1) I y)
    (n := (⊤ : ℕ∞)) x D
  obtain ⟨Y, hY⟩ := ContMDiffSection.exists_eq_at (I := I)
    (F := E) (V := fun y : M => TangentSpace I y) (n := (⊤ : ℕ∞)) x
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm v0)
  have hwcurry_smooth : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel r ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (Tensor0SModel r ℝ E)
        (E := fun z : M => Tensor0SSpace r I z) y
        ((Tensor0SNabla.curriedSection (I := I) (M := M) (fun z : M => w z) y) (Y y))) := by
    have hcurried : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] Tensor0SModel r ℝ E)) ∞
        (fun y : M => TotalSpace.mk' (E →L[ℝ] Tensor0SModel r ℝ E)
          (E := fun z : M => TangentSpace I z →L[ℝ] Tensor0SSpace r I z) y
          (Tensor0SNabla.curriedSection (I := I) (M := M) (fun z : M => w z) y)) :=
      fun y => TensorMultilinear.contMDiffAt_curriedSection_of_contMDiffAt_section (I := I) (M := M)
        (fun z : M => w z) y (w.contMDiff y)
    exact ContMDiff.clm_bundle_apply (b := id) hcurried Y.contMDiff
  let wcurry : Cₛ^∞⟮I; Tensor0SModel r ℝ E, (fun y : M => Tensor0SSpace r I y)⟯ :=
    ⟨fun y : M => (Tensor0SNabla.curriedSection (I := I) (M := M) (fun z : M => w z) y) (Y y),
      hwcurry_smooth⟩
  set SEΦ := DifferentialGeometry.Analysis.Spectral.slotExtend (I := I) (M := M) g₀ r s Φ with hSEΦ
  have hU_smooth : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel (s + 1) ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (Tensor0SModel (s + 1) ℝ E)
        (E := fun z : M => Tensor0SSpace (s + 1) I z) y
        ((show Tensor0SSpace (r + 1) I y →L[ℝ] Tensor0SSpace (s + 1) I y from SEΦ.toSection y)
          (w y))) :=
    ContMDiff.clm_bundle_apply (b := id) SEΦ.toSection.contMDiff w.contMDiff
  have hU_at : TensorSectionMDiffAt (I := I) (s + 1)
      (fun y : M => (show Tensor0SSpace (r + 1) I y →L[ℝ] Tensor0SSpace (s + 1) I y from
        SEΦ.toSection y) (w y)) x :=
    (hU_smooth x).mdifferentiableAt (by norm_num)
  have hw_at : TensorSectionMDiffAt (I := I) (r + 1) (fun y : M => w y) x :=
    (w.contMDiff x).mdifferentiableAt (by norm_num)
  have hCL_U :=
    DifferentialGeometry.Geometry.Connection.tensor0SCovariantDerivative_curriedSection_hom_leibniz (I := I)
    (M := M) g₀ s
    (fun y : M => (show Tensor0SSpace (r + 1) I y →L[ℝ] Tensor0SSpace (s + 1) I y from SEΦ.toSection
      y) (w y))
    (x := x) hU_at Y ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm v)
  have hCL_w :=
    DifferentialGeometry.Geometry.Connection.tensor0SCovariantDerivative_curriedSection_hom_leibniz (I := I)
    (M := M) g₀ r
    (fun y : M => w y) (x := x) hw_at Y
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm v)
  have hHL_Φ := TensorRSNabla.tensorRSCovariantDerivative_apply (I := I) (M := M) r s
    (LeviCivita (I := I) g₀)
    Φ.toSection wcurry x ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm v)
  have hHL_SE := TensorRSNabla.tensorRSCovariantDerivative_apply (I := I) (M := M) (r + 1) (s + 1)
    (LeviCivita (I := I) g₀)
    SEΦ.toSection w x ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm v)
  have hfun : (fun y : M =>
        (Tensor0SNabla.curriedSection I M
            (fun y : M => (show Tensor0SSpace (r + 1) I y →L[ℝ] Tensor0SSpace (s + 1) I y from
              SEΦ.toSection y) (w y)) y) (Y y)) =
      (fun y : M => (show Tensor0SSpace r I y →L[ℝ] Tensor0SSpace s I y from Φ.toSection y)
        (wcurry y)) := by
    funext y
    change (Tensor0SBundle.tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s y
        ((show Tensor0SSpace (r + 1) I y →L[ℝ] Tensor0SSpace (s + 1) I y from SEΦ.toSection y)
          (w y))) (Y y) =
      (show Tensor0SSpace r I y →L[ℝ] Tensor0SSpace s I y from Φ.toSection y)
        ((Tensor0SBundle.tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r y (w y)) (Y y))
    rw [hSEΦ, DifferentialGeometry.Analysis.Spectral.slotExtend_toSection,
      DifferentialGeometry.Analysis.Spectral.slotExtendFib_apply,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.comp_apply]
  rw [← hw, ← hY,
    Analysis.Parabolic.TensorSpectral.tensorCovDerivAt_def (I := I) (M := M) g₀ (r + 1) (s + 1) SEΦ
      x v,
    Analysis.Parabolic.TensorSpectral.tensorCovDerivAt_def (I := I) (M := M) g₀ r s Φ x v]
  rw [show ((Tensor0SBundle.tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x) (w x)) (Y x) = wcurry x
    from rfl]
  rw [hHL_Φ]
  rw [hHL_SE, map_sub, sub_apply]
  rw [eq_sub_of_add_eq hCL_U.symm]
  rw [hfun]
  rw [hSEΦ, DifferentialGeometry.Analysis.Spectral.slotExtend_toSection,
    DifferentialGeometry.Analysis.Spectral.slotExtendFib_apply,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.comp_apply]
  have hcurU_op : (Tensor0SNabla.curriedSection I M
        (fun y : M => (show Tensor0SSpace (r + 1) I y →L[ℝ] Tensor0SSpace (s + 1) I y from
          SEΦ.toSection y) (w y)) x) =
      (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from Φ.toSection x).comp
        (Tensor0SNabla.curriedSection I M (fun y : M => w y) x) := by
    apply ContinuousLinearMap.ext
    intro t
    change (Tensor0SBundle.tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x
        ((show Tensor0SSpace (r + 1) I x →L[ℝ] Tensor0SSpace (s + 1) I x from SEΦ.toSection x)
          (w x))) t =
      (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from Φ.toSection x)
        ((Tensor0SBundle.tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x (w x)) t)
    rw [hSEΦ, DifferentialGeometry.Analysis.Spectral.slotExtend_toSection,
      DifferentialGeometry.Analysis.Spectral.slotExtendFib_apply,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.comp_apply]
  rw [show (⇑wcurry) = (fun y : M => (Tensor0SNabla.curriedSection I M (fun z : M => w z) y) (Y y))
    from rfl,
    hCL_w, ContinuousLinearMap.map_add]
  rw [hcurU_op, ContinuousLinearMap.comp_apply]
  abel

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem tensorCovDerivAt_slotExtend_eq (g₀ : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : Integral.L2.SmoothCcTensor g₀ r s) (x : M) (v : E) :
    Analysis.Parabolic.TensorSpectral.tensorCovDerivAt (I := I) (M := M) g₀ (r + 1) (s + 1)
        (DifferentialGeometry.Analysis.Spectral.slotExtend (I := I) (M := M) g₀ r s Φ) x v =
      (show Tensor0SBundle.Tensor0SSpace (r + 1) I x →L[ℝ] Tensor0SBundle.Tensor0SSpace (s + 1) I
        x from
        DifferentialGeometry.Analysis.Spectral.slotExtendPointwise (I := I) (M := M) r s x
          (show Tensor0SBundle.Tensor0SSpace r I x →L[ℝ] Tensor0SBundle.Tensor0SSpace s I x from
            Analysis.Parabolic.TensorSpectral.tensorCovDerivAt (I := I) (M := M) g₀ r s Φ x
              v)) := by
  apply ContinuousLinearMap.ext
  intro D
  apply Tensor0SBundle.Tensor0SSpace.toModel_injective
  refine ContinuousMultilinearMap.ext (fun m => ?_)
  rw [show m = Fin.cons (m 0) (Matrix.vecTail m) from (Fin.cons_self_tail m).symm]
  rw [DifferentialGeometry.Analysis.Spectral.slotExtendFib_apply_eval (I := I) (M := M) r s x
    (show Tensor0SBundle.Tensor0SSpace r I x →L[ℝ] Tensor0SBundle.Tensor0SSpace s I x from
      Analysis.Parabolic.TensorSpectral.tensorCovDerivAt (I := I) (M := M) g₀ r s Φ x v)
    D (m 0) (Matrix.vecTail m)]
  rw [← TensorMultilinear.tensor0S_curry_toModel_apply (I := I) (M := M)
    (T := (show Tensor0SBundle.Tensor0SSpace (r + 1) I x →L[ℝ] Tensor0SBundle.Tensor0SSpace (s + 1)
      I x from
      Analysis.Parabolic.TensorSpectral.tensorCovDerivAt (I := I) (M := M) g₀ (r + 1) (s + 1)
        (DifferentialGeometry.Analysis.Spectral.slotExtend (I := I) (M := M) g₀ r s Φ) x v) D)
          (v0 := m 0)
          (vs := Matrix.vecTail m)]
  congr 1
  exact core_curry_reading (I := I) (M := M) g₀ r s Φ x v D (m 0)

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem covGrad_slotExtend_eq_zero_of_covGrad_eq_zero (g₀ : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : Integral.L2.SmoothCcTensor g₀ r s)
    (hΦ : Analysis.Parabolic.TensorSpectral.covGrad (I := I) (M := M) g₀ r s Φ = 0) :
    Analysis.Parabolic.TensorSpectral.covGrad (I := I) (M := M) g₀ (r + 1) (s + 1)
        (DifferentialGeometry.Analysis.Spectral.slotExtend (I := I) (M := M) g₀ r s Φ) = 0 := by
  classical
  have hslotZero : ∀ (y : M),
      DifferentialGeometry.Analysis.Spectral.slotExtendPointwise (I := I) (M := M) r s y
          (0 : Tensor0SBundle.Tensor0SSpace r I y →L[ℝ] Tensor0SBundle.Tensor0SSpace s I y) =
        (0 : Tensor0SBundle.Tensor0SSpace (r + 1) I y →L[ℝ] Tensor0SBundle.Tensor0SSpace (s + 1) I
          y) := by
    intro y
    apply ContinuousLinearMap.ext
    intro D
    rw [DifferentialGeometry.Analysis.Spectral.slotExtendFib_apply, ContinuousLinearMap.zero_comp,
      ContinuousLinearEquiv.map_zero, zero_apply]
  have hdir : ∀ (x : M) (v : E),
      Analysis.Parabolic.TensorSpectral.tensorCovDerivAt (I := I) (M := M) g₀ r s Φ x v = 0 := by
    intro x v
    apply ContinuousLinearMap.ext
    intro D
    apply Tensor0SBundle.Tensor0SSpace.toModel_injective
    refine ContinuousMultilinearMap.ext (fun m => ?_)
    have heval := Analysis.Parabolic.TensorSpectral.covGrad_toSection_apply_eval
      (I := I) (M := M) g₀ r s Φ x D (Fin.cons v m)
    rw [hΦ, Integral.L2.SmoothCcTensor.toSection_zero, ContMDiffSection.coe_zero, Pi.zero_apply,
      zero_apply, Tensor0SBundle.Tensor0SSpace.toModel_zero,
      zero_apply] at heval
    rw [Fin.cons_zero, show (Matrix.vecTail (Fin.cons v m)) = m from funext (fun j => by
      simp [Matrix.vecTail, Fin.cons_succ])] at heval
    beta_reduce
    rw [zero_apply, Tensor0SBundle.Tensor0SSpace.toModel_zero,
      zero_apply]
    exact heval.symm
  apply Integral.L2.SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  apply Tensor0SBundle.Tensor0SSpace.toModel_injective
  refine ContinuousMultilinearMap.ext (fun m => ?_)
  beta_reduce
  rw [Integral.L2.SmoothCcTensor.toSection_zero, ContMDiffSection.coe_zero, Pi.zero_apply,
    zero_apply, Tensor0SBundle.Tensor0SSpace.toModel_zero,
    zero_apply,
    Analysis.Parabolic.TensorSpectral.covGrad_toSection_apply_eval
    (I := I) (M := M) g₀ (r + 1) (s + 1) (DifferentialGeometry.Analysis.Spectral.slotExtend
      (I := I) (M := M) g₀ r s Φ)
    x D m, tensorCovDerivAt_slotExtend_eq (I := I) (M := M) g₀ r s Φ x (m 0), hdir x (m 0),
    hslotZero x, zero_apply, Tensor0SBundle.Tensor0SSpace.toModel_zero,
    zero_apply]

end Spectral
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/SlotExtension/Parallelism.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/OperatorField/Bounds/FiberNormJets.lean ======
section


open DifferentialGeometry.TensorMetric (coframeS coframeS_apply fiberNormSqComponent
  riemannianFiberNormSq riemannianFiberNormSq_add_le riemannianFiberNormSq_nonneg
  riemannianFiberNormSq_sum_le_card_mul riemannianFiberNormSq_zero tensor00Scalar
  tensor00Scalar_apply tensorS_coframe_expansion)

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection


noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.TensorMultilinear
open DifferentialGeometry.TensorRSNabla

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]
variable [CompleteSpace E]

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
    [CompleteSpace E] in
private lemma exists_orthoFrame_basis (g : SmoothRiemannianMetric I M) (x : M) :
    ∃ (e : Fin (Module.finrank ℝ E) → TangentSpace I x)
      (bse : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x)),
      (∀ i : Fin (Module.finrank ℝ E), bse i = e i) ∧
      (∀ a b : Fin (Module.finrank ℝ E),
        g.inner x (e a) (e b) = if a = b then (1 : ℝ) else 0) := by
  classical
  obtain ⟨n, e0, hn, horth0, _hpars, _hrepr⟩ :=
    exists_orthonormal_frame_riemannianFiberNormSq (I := I) (M := M) g 0 0 x
  subst hn
  set e : Fin (Module.finrank ℝ E) → TangentSpace I x := e0 with he_def
  have horth : ∀ a b : Fin (Module.finrank ℝ E),
      g.inner x (e a) (e b) = if a = b then (1 : ℝ) else 0 := horth0
  have he_li : LinearIndependent ℝ e := by
    rw [linearIndependent_iff']
    intro fs c hsum k hk_mem
    have h_zero : g.inner x (e k) (∑ j ∈ fs, c j • e j) = 0 := by rw [hsum]; simp
    rw [map_sum] at h_zero
    have h_pull : ∀ j ∈ fs, g.inner x (e k) (c j • e j) = c j * (if k = j then (1 : ℝ) else 0) := by
      intro j _
      rw [map_smul, horth k j, smul_eq_mul]
    rw [Finset.sum_congr rfl h_pull] at h_zero
    rw [Finset.sum_eq_single k (fun j _ hj => by rw [ite_eq_right (Ne.symm hj), mul_zero])
      (fun hk => absurd hk_mem hk)] at h_zero
    rwa [ite_eq_left rfl, mul_one] at h_zero
  have hcard : Fintype.card (Fin (Module.finrank ℝ E)) =
      Module.finrank ℝ (TangentSpace I x) := by
    rw [Fintype.card_fin]
    rfl
  refine ⟨e, basisOfLinearIndependentOfCardEqFinrank he_li hcard, fun i => ?_, horth⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] [CompleteSpace E] in
theorem riemannianFiberNormSq_eq_sum_componentSq_of_basis
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M) (S : TensorRSSpace r s I x)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (bse : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (hn : n = Module.finrank ℝ E) (hbse : ∀ i : Fin n, bse i = e i)
    (horth : ∀ a b : Fin n, g.inner x (e a) (e b) = if a = b then (1 : ℝ) else 0) :
    riemannianFiberNormSq (I := I) (M := M) g r s x S =
      ∑ K : Fin r → Fin n, ∑ J : Fin s → Fin n,
        (fiberNormSqComponent (I := I) (M := M) g x r s S n e K J) ^ 2 :=
  DifferentialGeometry.TensorMetric.riemannianFiberNormSq_eq_sum_component_sq_of_basis
    (I := I) (M := M) g r s x S e bse hn hbse horth

alias riemannianFiberNormSq_rs_eq_sum_componentSq_of_basis :=
  riemannianFiberNormSq_eq_sum_componentSq_of_basis

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] [CompleteSpace E] in
private lemma fiberNormSqComponent_slotExtendFib_eq
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (A : Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (horth : ∀ i j : Fin n, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0)
    (K' : Fin (r + 1) → Fin n) (J' : Fin (s + 1) → Fin n) :
    fiberNormSqComponent (I := I) (M := M) g x (r + 1) (s + 1)
        (show TensorRSSpace (r + 1) (s + 1) I x from slotExtendPointwise (I := I) (M := M) r s x
          A)
        n e K' J' =
      (if J' 0 = K' 0 then (1 : ℝ) else 0) *
        fiberNormSqComponent (I := I) (M := M) g x r s
          (show TensorRSSpace r s I x from A) n e
          (fun k => K' (Fin.succ k)) (fun k => J' (Fin.succ k)) := by
  classical
  have hcomp : fiberNormSqComponent (I := I) (M := M) g x (r + 1) (s + 1)
        (show TensorRSSpace (r + 1) (s + 1) I x from slotExtendPointwise (I := I) (M := M) r s x
          A)
        n e K' J' =
      Tensor0SSpace.eval
        (slotExtendPointwise (I := I) (M := M) r s x A
          (coframeS (I := I) (M := M) g x (r + 1) e K'))
        (Fin.cons (e (J' 0)) (fun k : Fin s => e (J' (Fin.succ k)))) := by
    rw [show fiberNormSqComponent (I := I) (M := M) g x (r + 1) (s + 1)
          (show TensorRSSpace (r + 1) (s + 1) I x from slotExtendPointwise (I := I) (M := M) r s x
            A)
          n e K' J' =
        Tensor0SSpace.eval
          (slotExtendPointwise (I := I) (M := M) r s x A
            (coframeS (I := I) (M := M) g x (r + 1) e K'))
          (fun k => e (J' k)) from rfl]
    congr 1
    funext k
    refine Fin.cases ?_ (fun i => ?_) k
    · rw [Fin.cons_zero]
    · rw [Fin.cons_succ]
  rw [hcomp]
  rw [slotExtendFib_apply_natural (I := I) (M := M) r s x A
    (coframeS (I := I) (M := M) g x (r + 1) e K') (e (J' 0))
    (fun k : Fin s => e (J' (Fin.succ k)))]
  have hcurry : (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x)
        (coframeS (I := I) (M := M) g x (r + 1) e K') (e (J' 0)) =
      (if J' 0 = K' 0 then (1 : ℝ) else 0) •
        coframeS (I := I) (M := M) g x r e (fun k => K' (Fin.succ k)) := by
    apply tensor0SSpace_ext (𝕜 := ℝ) r x
    intro u
    change Tensor0SSpace.eval
        ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x)
          (coframeS (I := I) (M := M) g x (r + 1) e K') (e (J' 0))) u =
      Tensor0SSpace.eval ((if J' 0 = K' 0 then (1 : ℝ) else 0) •
        coframeS (I := I) (M := M) g x r e (fun k => K' (Fin.succ k))) u
    rw [tensor0S_curry_apply_eval (I := I) (M := M) (n := r)
      (coframeS (I := I) (M := M) g x (r + 1) e K') (e (J' 0)) u]
    rw [Tensor0SSpace.eval_eq]
    rw [coframeS_apply (I := I) (M := M) g x (r + 1) e K' (Fin.cons (e (J' 0)) u)]
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [horth (K' 0) (J' 0)]
    rw [Tensor0SSpace.eval_smul, smul_eq_mul, Tensor0SSpace.eval_eq]
    rw [coframeS_apply (I := I) (M := M) g x r e (fun k => K' (Fin.succ k)) u]
    by_cases h : K' 0 = J' 0
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (fun hc => h hc.symm)]
  rw [hcurry, map_smul, Tensor0SSpace.eval_smul, smul_eq_mul]
  congr 1

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] [CompleteSpace E] in
private lemma riemannianFiberNormSq_slotExtendFib_eq_frame
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (A : Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (bse : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (hn : n = Module.finrank ℝ E) (hbse : ∀ i : Fin n, bse i = e i)
    (horth : ∀ a b : Fin n, g.inner x (e a) (e b) = if a = b then (1 : ℝ) else 0) :
    riemannianFiberNormSq (I := I) (M := M) g (r + 1) (s + 1) x
        (show TensorRSSpace (r + 1) (s + 1) I x from slotExtendPointwise (I := I) (M := M) r s x
          A) =
      (n : ℝ) *
        riemannianFiberNormSq (I := I) (M := M) g r s x (show TensorRSSpace r s I x from A) := by
  classical
  rw [riemannianFiberNormSq_eq_sum_componentSq_of_basis (I := I) (M := M) g (r + 1) (s + 1) x
    (show TensorRSSpace (r + 1) (s + 1) I x from slotExtendPointwise (I := I) (M := M) r s x A)
    e bse hn hbse horth]
  rw [riemannianFiberNormSq_eq_sum_componentSq_of_basis (I := I) (M := M) g r s x
    (show TensorRSSpace r s I x from A) e bse hn hbse horth]
  have hcompsq : ∀ (K' : Fin (r + 1) → Fin n) (J' : Fin (s + 1) → Fin n),
      (fiberNormSqComponent (I := I) (M := M) g x (r + 1) (s + 1)
          (show TensorRSSpace (r + 1) (s + 1) I x from slotExtendPointwise (I := I) (M := M) r s x
            A)
          n e K' J') ^ 2 =
        (if J' 0 = K' 0 then (1 : ℝ) else 0) *
          (fiberNormSqComponent (I := I) (M := M) g x r s (show TensorRSSpace r s I x from A) n e
            (fun k => K' (Fin.succ k)) (fun k => J' (Fin.succ k))) ^ 2 := by
    intro K' J'
    rw [fiberNormSqComponent_slotExtendFib_eq (I := I) (M := M) g r s x A e horth K' J']
    by_cases h : J' 0 = K' 0
    · rw [ite_eq_left h]; ring
    · rw [ite_eq_right h]; ring
  rw [Finset.sum_congr rfl (fun K' _ => Finset.sum_congr rfl (fun J' _ => hcompsq K' J'))]
  set comp : (Fin r → Fin n) → (Fin s → Fin n) → ℝ := fun K J =>
    (fiberNormSqComponent (I := I) (M := M) g x r s (show TensorRSSpace r s I x from A) n e K J) ^ 2
    with hcomp_def
  rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (r + 1) => Fin n))
        (fun pr : Fin n × (Fin r → Fin n) =>
          ∑ J' : Fin (s + 1) → Fin n,
            (if J' 0 = pr.1 then (1 : ℝ) else 0) * comp pr.2 (fun k => J' (Fin.succ k)))
        (fun K' : Fin (r + 1) → Fin n =>
          ∑ J' : Fin (s + 1) → Fin n,
            (if J' 0 = K' 0 then (1 : ℝ) else 0) * comp (fun k => K' (Fin.succ k))
              (fun k => J' (Fin.succ k)))
        (fun pr => by simp [Fin.consEquiv])]
  rw [Fintype.sum_prod_type]
  rw [show (∑ k0 : Fin n, ∑ K : Fin r → Fin n, ∑ J' : Fin (s + 1) → Fin n,
        (if J' 0 = k0 then (1 : ℝ) else 0) * comp K (fun k => J' (Fin.succ k))) =
      ∑ k0 : Fin n, ∑ K : Fin r → Fin n, ∑ J : Fin s → Fin n, comp K J from by
    refine Finset.sum_congr rfl (fun k0 _ => Finset.sum_congr rfl (fun K _ => ?_))
    rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (s + 1) => Fin n))
          (fun pr : Fin n × (Fin s → Fin n) =>
            (if pr.1 = k0 then (1 : ℝ) else 0) * comp K pr.2)
          (fun J' : Fin (s + 1) → Fin n =>
            (if J' 0 = k0 then (1 : ℝ) else 0) * comp K (fun k => J' (Fin.succ k)))
          (fun pr => by simp [Fin.consEquiv])]
    rw [Fintype.sum_prod_type]
    rw [show (∑ j0 : Fin n, ∑ J : Fin s → Fin n, (if j0 = k0 then (1 : ℝ) else 0) * comp K J) =
        ∑ J : Fin s → Fin n, comp K J from by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun J _ => ?_)
      rw [← Finset.sum_mul, Finset.sum_ite_eq' Finset.univ k0 (fun _ => (1 : ℝ)),
        ite_eq_left (Finset.mem_univ k0), one_mul]]]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
    [CompleteSpace E] in
theorem riemannianFiberNormSq_slotExtendFib_eq
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (A : Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x) :
    riemannianFiberNormSq (I := I) (M := M) g (r + 1) (s + 1) x
        (show TensorRSSpace (r + 1) (s + 1) I x from slotExtendPointwise (I := I) (M := M) r s x
          A) =
      (Module.finrank ℝ E : ℝ) *
        riemannianFiberNormSq (I := I) (M := M) g r s x (show TensorRSSpace r s I x from A) := by
  obtain ⟨e, bse, hbse, horth⟩ := exists_orthoFrame_basis (I := I) (M := M) g x
  exact riemannianFiberNormSq_slotExtendFib_eq_frame (I := I) (M := M) g r s x A e bse rfl hbse horth

omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] [CompleteSpace E] in
theorem riemannianFiberNormSq_slotExtend_eq (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : SmoothCcTensor g r s) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g (r + 1) (s + 1) x
        ((slotExtend (I := I) (M := M) g r s Φ).toSection x) =
      (Module.finrank ℝ E : ℝ) *
        riemannianFiberNormSq (I := I) (M := M) g r s x (Φ.toSection x) := by
  rw [slotExtend_toSection (I := I) (M := M) g r s Φ x]
  exact riemannianFiberNormSq_slotExtendFib_eq (I := I) (M := M) g r s x
    (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from Φ.toSection x)

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma fiberNormSqComponent_covGrad_slotExtend_eq_swap
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M) (Φ : SmoothCcTensor g r s)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (K' : Fin (r + 1) → Fin n) (J' : Fin (s + 1 + 1) → Fin n) :
    fiberNormSqComponent (I := I) (M := M) g x (r + 1) (s + 1 + 1)
        ((covGrad (I := I) (M := M) g (r + 1) (s + 1)
          (slotExtend (I := I) (M := M) g r s Φ)).toSection x) n e K' J' =
      fiberNormSqComponent (I := I) (M := M) g x (r + 1) (s + 1 + 1)
        ((slotExtend (I := I) (M := M) g r (s + 1)
          (covGrad (I := I) (M := M) g r s Φ)).toSection x) n e K'
          (J' ∘ Equiv.swap (0 : Fin (s + 1 + 1)) 1) := by
  classical
  have hLHS : fiberNormSqComponent (I := I) (M := M) g x (r + 1) (s + 1 + 1)
        ((covGrad (I := I) (M := M) g (r + 1) (s + 1)
          (slotExtend (I := I) (M := M) g r s Φ)).toSection x) n e K' J' =
      Tensor0SSpace.eval
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
          tensorCovDerivAt (I := I) (M := M) g r s Φ x
            (tangentSpaceModelContinuousLinearEquiv (I := I) x (e (J' 0))))
          ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x)
            (coframeS (I := I) (M := M) g x (r + 1) e K') (e (J' 1))))
        (fun k : Fin s => e (J' (Fin.succ (Fin.succ k)))) := by
    rw [show fiberNormSqComponent (I := I) (M := M) g x (r + 1) (s + 1 + 1)
          ((covGrad (I := I) (M := M) g (r + 1) (s + 1)
            (slotExtend (I := I) (M := M) g r s Φ)).toSection x) n e K' J' =
        Tensor0SSpace.eval
          ((show Tensor0SSpace (r + 1) I x →L[ℝ] Tensor0SSpace (s + 1 + 1) I x from
            (covGrad (I := I) (M := M) g (r + 1) (s + 1)
              (slotExtend (I := I) (M := M) g r s Φ)).toSection x)
            (coframeS (I := I) (M := M) g x (r + 1) e K'))
          (fun k => e (J' k)) from rfl]
    rw [covGrad_toSection_apply_natural (I := I) (M := M) g (r + 1) (s + 1)
      (slotExtend (I := I) (M := M) g r s Φ) x (coframeS (I := I) (M := M) g x (r + 1) e K')
      (fun k => e (J' k))]
    rw [DifferentialGeometry.Analysis.Spectral.tensorCovDerivAt_slotExtend_eq
      (I := I) (M := M) g r s Φ x
        (tangentSpaceModelContinuousLinearEquiv (I := I) x (e (J' 0)))]
    rw [show Matrix.vecTail (fun k => e (J' k)) =
        Fin.cons (e (J' 1))
          (fun k : Fin s => e (J' (Fin.succ (Fin.succ k))))
        from by
      funext k
      refine Fin.cases ?_ (fun i => ?_) k
      · change e (J' (Fin.succ 0)) = _
        rw [Fin.cons_zero]; rfl
      · change e (J' (Fin.succ (Fin.succ i))) = _
        rw [Fin.cons_succ]]
    rw [slotExtendFib_apply_natural (I := I) (M := M) r s x
      (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
        tensorCovDerivAt (I := I) (M := M) g r s Φ x
          (tangentSpaceModelContinuousLinearEquiv (I := I) x (e (J' 0))))
      (coframeS (I := I) (M := M) g x (r + 1) e K') (e (J' 1))
      (fun k : Fin s => e (J' (Fin.succ (Fin.succ k))))]
  have hRHS : fiberNormSqComponent (I := I) (M := M) g x (r + 1) (s + 1 + 1)
        ((slotExtend (I := I) (M := M) g r (s + 1)
          (covGrad (I := I) (M := M) g r s Φ)).toSection x) n e K'
          (J' ∘ Equiv.swap (0 : Fin (s + 1 + 1)) 1) =
      Tensor0SSpace.eval
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
          tensorCovDerivAt (I := I) (M := M) g r s Φ x
            (tangentSpaceModelContinuousLinearEquiv (I := I) x (e (J' 0))))
          ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x)
            (coframeS (I := I) (M := M) g x (r + 1) e K') (e (J' 1))))
        (fun k : Fin s => e (J' (Fin.succ (Fin.succ k)))) := by
    rw [show fiberNormSqComponent (I := I) (M := M) g x (r + 1) (s + 1 + 1)
          ((slotExtend (I := I) (M := M) g r (s + 1)
            (covGrad (I := I) (M := M) g r s Φ)).toSection x) n e K'
            (J' ∘ Equiv.swap (0 : Fin (s + 1 + 1)) 1) =
        Tensor0SSpace.eval
          ((show Tensor0SSpace (r + 1) I x →L[ℝ] Tensor0SSpace (s + 1 + 1) I x from
            (slotExtend (I := I) (M := M) g r (s + 1)
              (covGrad (I := I) (M := M) g r s Φ)).toSection x)
            (coframeS (I := I) (M := M) g x (r + 1) e K'))
          (fun k => e ((J' ∘ Equiv.swap (0 : Fin (s + 1 + 1)) 1) k)) from rfl]
    rw [slotExtend_toSection (I := I) (M := M) g r (s + 1) (covGrad (I := I) (M := M) g r s Φ) x]
    rw [show (fun k => e ((J' ∘ Equiv.swap (0 : Fin (s + 1 + 1)) 1) k)) =
        Fin.cons (e (J' 1))
          (fun k : Fin (s + 1) => e ((J' ∘ Equiv.swap (0 : Fin (s + 1 + 1)) 1)
            (Fin.succ k))) from by
      funext k
      refine Fin.cases ?_ (fun i => ?_) k
      · simp only [Fin.cons_zero, Function.comp_apply]
        rw [Equiv.swap_apply_left]
      · rw [Fin.cons_succ]]
    rw [slotExtendFib_apply_natural (I := I) (M := M) r (s + 1) x
      (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace (s + 1) I x from
        (covGrad (I := I) (M := M) g r s Φ).toSection x)
      (coframeS (I := I) (M := M) g x (r + 1) e K') (e (J' 1))
      (fun k : Fin (s + 1) => e
        ((J' ∘ Equiv.swap (0 : Fin (s + 1 + 1)) 1) (Fin.succ k)))]
    rw [show ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x)
          (coframeS (I := I) (M := M) g x (r + 1) e K') (e (J' 1)) :
          Tensor0SSpace r I x) =
        (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x)
          (coframeS (I := I) (M := M) g x (r + 1) e K') (e (J' 1)) from rfl]
    rw [covGrad_toSection_apply_natural (I := I) (M := M) g r s Φ x
      ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x)
        (coframeS (I := I) (M := M) g x (r + 1) e K') (e (J' 1)))
      (fun k : Fin (s + 1) => e
        ((J' ∘ Equiv.swap (0 : Fin (s + 1 + 1)) 1) (Fin.succ k)))]
    have hdir : e ((J' ∘ Equiv.swap (0 : Fin (s + 1 + 1)) 1) (Fin.succ 0)) =
        e (J' 0) := by
      simp only [Function.comp_apply]
      rw [show (Fin.succ (0 : Fin (s + 1)) : Fin (s + 1 + 1)) = 1 from rfl, Equiv.swap_apply_right]
    have htail : (Matrix.vecTail (fun k : Fin (s + 1) =>
          e ((J' ∘ Equiv.swap (0 : Fin (s + 1 + 1)) 1) (Fin.succ k)))) =
        (fun k : Fin s => e (J' (Fin.succ (Fin.succ k)))) := by
      funext k
      change e ((J' ∘ Equiv.swap (0 : Fin (s + 1 + 1)) 1) (Fin.succ (Fin.succ k))) =
        e (J' (Fin.succ (Fin.succ k)))
      simp only [Function.comp_apply]
      rw [Equiv.swap_apply_of_ne_of_ne]
      · exact (Fin.succ_ne_zero _)
      · rw [show (1 : Fin (s + 1 + 1)) = Fin.succ (0 : Fin (s + 1)) from rfl]
        exact fun h => Fin.succ_ne_zero _ (Fin.succ_injective _ h)
    rw [hdir, htail]
  exact hLHS.trans hRHS.symm

omit [CompleteSpace E] [SigmaCompactSpace M] in
theorem riemannianFiberNormSq_covGrad_slotExtend_eq (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : SmoothCcTensor g r s) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g (r + 1) (s + 1 + 1) x
        ((covGrad (I := I) (M := M) g (r + 1) (s + 1)
          (slotExtend (I := I) (M := M) g r s Φ)).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g (r + 1) (s + 1 + 1) x
        ((slotExtend (I := I) (M := M) g r (s + 1)
          (covGrad (I := I) (M := M) g r s Φ)).toSection x) := by
  classical
  obtain ⟨e, bse, hbse, horth⟩ := exists_orthoFrame_basis (I := I) (M := M) g x
  rw [riemannianFiberNormSq_eq_sum_componentSq_of_basis (I := I) (M := M) g (r + 1) (s + 1 + 1) x _
    e bse rfl
    hbse horth]
  rw [riemannianFiberNormSq_eq_sum_componentSq_of_basis (I := I) (M := M) g (r + 1) (s + 1 + 1) x _
    e bse rfl
    hbse horth]
  refine Finset.sum_congr rfl (fun K' _ => ?_)
  refine Fintype.sum_equiv
    (Equiv.arrowCongr (Equiv.swap (0 : Fin (s + 1 + 1)) 1) (Equiv.refl (Fin (Module.finrank ℝ E))))
    (fun J' : Fin (s + 1 + 1) → Fin (Module.finrank ℝ E) =>
      (fiberNormSqComponent (I := I) (M := M) g x (r + 1) (s + 1 + 1)
        ((covGrad (I := I) (M := M) g (r + 1) (s + 1)
          (slotExtend (I := I) (M := M) g r s Φ)).toSection x) (Module.finrank ℝ E) e K' J') ^ 2)
    (fun J' : Fin (s + 1 + 1) → Fin (Module.finrank ℝ E) =>
      (fiberNormSqComponent (I := I) (M := M) g x (r + 1) (s + 1 + 1)
        ((slotExtend (I := I) (M := M) g r (s + 1)
          (covGrad (I := I) (M := M) g r s Φ)).toSection x) (Module.finrank ℝ E) e K' J') ^ 2)
    (fun J' => ?_)
  have heqv : (Equiv.arrowCongr (Equiv.swap (0 : Fin (s + 1 + 1)) 1)
        (Equiv.refl (Fin (Module.finrank ℝ E)))) J' =
      J' ∘ Equiv.swap (0 : Fin (s + 1 + 1)) 1 := by
    funext a; simp [Equiv.arrowCongr]
  rw [heqv]
  rw [fiberNormSqComponent_covGrad_slotExtend_eq_swap (I := I) (M := M) g r s x Φ e K' J']

omit [CompleteSpace E] [SigmaCompactSpace M] in
theorem riemannianFiberNormSq_covGrad_slotExtend_scale (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : SmoothCcTensor g r s) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g (r + 1) (s + 1 + 1) x
        ((covGrad (I := I) (M := M) g (r + 1) (s + 1)
          (slotExtend (I := I) (M := M) g r s Φ)).toSection x) =
      (Module.finrank ℝ E : ℝ) *
        riemannianFiberNormSq (I := I) (M := M) g r (s + 1) x
          ((covGrad (I := I) (M := M) g r s Φ).toSection x) := by
  rw [riemannianFiberNormSq_covGrad_slotExtend_eq (I := I) (M := M) g r s Φ x]
  exact riemannianFiberNormSq_slotExtend_eq (I := I) (M := M) g r (s + 1) (covGrad (I := I) (M := M) g r s Φ) x

omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] [CompleteSpace E] in
theorem riemannianFiberNormSq_slotExtendIter_eq (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    ∀ (w : ℕ) (Φ : SmoothCcTensor g r s) (x : M),
      riemannianFiberNormSq (I := I) (M := M) g (r + w) (s + w) x
          ((slotExtendIter (I := I) (M := M) g r s w Φ).toSection x) =
        (Module.finrank ℝ E : ℝ) ^ w *
          riemannianFiberNormSq (I := I) (M := M) g r s x (Φ.toSection x) := by
  intro w
  induction w with
  | zero => intro Φ x; simp [slotExtendIter]
  | succ w ih =>
      intro Φ x
      have hrec : slotExtendIter (I := I) (M := M) g r s (w + 1) Φ =
          slotExtend (I := I) (M := M) g (r + w) (s + w)
            (slotExtendIter (I := I) (M := M) g r s w Φ) := rfl
      change riemannianFiberNormSq (I := I) (M := M) g ((r + w) + 1) ((s + w) + 1) x
          ((slotExtendIter (I := I) (M := M) g r s (w + 1) Φ).toSection x) = _
      rw [hrec]
      calc
        _ = (Module.finrank ℝ E : ℝ) *
            riemannianFiberNormSq (I := I) (M := M) g (r + w) (s + w) x
              ((slotExtendIter (I := I) (M := M) g r s w Φ).toSection x) :=
          riemannianFiberNormSq_slotExtend_eq (I := I) (M := M) g (r + w) (s + w)
            (slotExtendIter (I := I) (M := M) g r s w Φ) x
        _ = _ := by rw [ih Φ x, pow_succ]; ring

def tensorRSDomDomCongr {r s : ℕ} {x : M} (σ : Equiv.Perm (Fin s))
    (T : TensorRSSpace r s I x) : TensorRSSpace r s I x :=
  TensorRSSpace.ofCLM
    ((((tensor0SSpaceContinuousLinearEquiv s x).symm.toContinuousLinearMap).comp
        (((ContinuousMultilinearMap.domDomCongrₗᵢ ℝ E ℝ σ).toContinuousLinearEquiv
            : Tensor0SModel s ℝ E ≃L[ℝ] Tensor0SModel s ℝ E).toContinuousLinearMap.comp
          ((tensor0SSpaceContinuousLinearEquiv s x).toContinuousLinearMap))).comp
      (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from T))

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [CompleteSpace E] in
lemma toModel_rsDomDomCongr_apply {r s : ℕ} {x : M} (σ : Equiv.Perm (Fin s))
    (T : TensorRSSpace r s I x) (d : Tensor0SSpace r I x) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from tensorRSDomDomCongr σ T) d) =
      ContinuousMultilinearMap.domDomCongr σ
        (Tensor0SSpace.toModel
          ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from T) d)) := by
  rw [tensorRSDomDomCongr, TensorRSSpace.ofCLM]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  rw [Tensor0SSpace.toModel]
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  rfl

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [CompleteSpace E] in
lemma rsDomDomCongr_apply_eval {r s : ℕ} {x : M} (σ : Equiv.Perm (Fin s))
    (T : TensorRSSpace r s I x) (d : Tensor0SSpace r I x) (v : Fin s → TangentSpace I x) :
    Tensor0SSpace.eval
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
          tensorRSDomDomCongr σ T) d) v =
      Tensor0SSpace.eval
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from T) d)
        (fun k => v (σ k)) := by
  classical
  have hL := toModel_rsDomDomCongr_apply (I := I) (M := M) σ T d
  rw [← Tensor0SSpace.toModel_apply_tangent, hL,
    ContinuousMultilinearMap.domDomCongr_apply,
    Tensor0SSpace.toModel_apply_tangent]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [CompleteSpace E] in
lemma rsDomDomCongr_rsDomDomCongr {r s : ℕ} {x : M} (σ τ : Equiv.Perm (Fin s))
    (T : TensorRSSpace r s I x) :
    tensorRSDomDomCongr (I := I) (M := M) σ (tensorRSDomDomCongr (I := I) (M := M) τ T) =
      tensorRSDomDomCongr (I := I) (M := M) (τ.trans σ) T := by
  apply ContinuousLinearMap.ext
  intro d
  apply tensor0SSpace_ext (𝕜 := ℝ) s x
  intro v
  change Tensor0SSpace.eval _ v = Tensor0SSpace.eval _ v
  calc
    _ = Tensor0SSpace.eval
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
          tensorRSDomDomCongr (I := I) (M := M) τ T) d) (fun k => v (σ k)) :=
      rsDomDomCongr_apply_eval (I := I) (M := M) σ
        (tensorRSDomDomCongr (I := I) (M := M) τ T) d v
    _ = Tensor0SSpace.eval
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from T) d)
        (fun k => v (σ (τ k))) :=
      rsDomDomCongr_apply_eval (I := I) (M := M) τ T d (fun k => v (σ k))
    _ = Tensor0SSpace.eval
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from T) d)
        (fun k => v ((τ.trans σ) k)) := by rfl
    _ = _ := (rsDomDomCongr_apply_eval (I := I) (M := M) (τ.trans σ) T d v).symm

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [CompleteSpace E] in
lemma fiberNormSqComponent_rsDomDomCongr {r s : ℕ} (g : SmoothRiemannianMetric I M) (x : M)
    (σ : Equiv.Perm (Fin s)) (T : TensorRSSpace r s I x)
    {n : ℕ} (e : Fin n → TangentSpace I x) (K : Fin r → Fin n) (J : Fin s → Fin n) :
    fiberNormSqComponent (I := I) (M := M) g x r s (tensorRSDomDomCongr σ T) n e K J =
      fiberNormSqComponent (I := I) (M := M) g x r s T n e K (fun k => J (σ k)) := by
  rw [fiberNormSqComponent, fiberNormSqComponent]
  exact rsDomDomCongr_apply_eval (I := I) (M := M) σ T _ (fun k => e (J k))

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
    [CompleteSpace E] in
theorem riemannianFiberNormSq_domDomCongr_covariant
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (σ : Equiv.Perm (Fin s)) (T : TensorRSSpace r s I x) :
    riemannianFiberNormSq (I := I) (M := M) g r s x (tensorRSDomDomCongr σ T) =
      riemannianFiberNormSq (I := I) (M := M) g r s x T := by
  classical
  obtain ⟨e, bse, hbse, horth⟩ := exists_orthoFrame_basis (I := I) (M := M) g x
  rw [riemannianFiberNormSq_eq_sum_componentSq_of_basis (I := I) (M := M) g r s x
    (tensorRSDomDomCongr σ T)
    e bse rfl hbse horth]
  rw [riemannianFiberNormSq_eq_sum_componentSq_of_basis (I := I) (M := M) g r s x T e bse rfl hbse
    horth]
  refine Finset.sum_congr rfl (fun K _ => ?_)
  refine Fintype.sum_equiv
    (Equiv.arrowCongr σ.symm (Equiv.refl (Fin (Module.finrank ℝ E))))
    (fun J => (fiberNormSqComponent (I := I) (M := M) g x r s (tensorRSDomDomCongr σ T)
      (Module.finrank ℝ E) e K J) ^ 2)
    (fun J => (fiberNormSqComponent (I := I) (M := M) g x r s T
      (Module.finrank ℝ E) e K J) ^ 2)
    (fun J => ?_)
  have heqv : (Equiv.arrowCongr σ.symm (Equiv.refl (Fin (Module.finrank ℝ E)))) J =
      (fun k => J (σ k)) := by
    funext a; simp [Equiv.arrowCongr]
  rw [heqv]
  rw [fiberNormSqComponent_rsDomDomCongr (I := I) (M := M) g x σ T e K J]


omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] [CompleteSpace E] in
private theorem riemannianFiberNormSq_toSection_heq_congr_rs (g : SmoothRiemannianMetric I M)
    {r a b : ℕ} (h : a = b) {Y : SmoothCcTensor g r a} {Z : SmoothCcTensor g r b}
    (hYZ : HEq Y Z) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g r a x (Y.toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g r b x (Z.toSection x) := by
  subst h; rw [eq_of_heq hYZ]


omit [BoundarylessManifold I M] [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
theorem riemannianFiberNormSq_iteratedCovGrad_covGrad_comm_rs (g : SmoothRiemannianMetric I M)
    (r s m : ℕ) (Φ : SmoothCcTensor g r s) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g r ((s + 1) + m) x
        ((iteratedCovGrad g r (s + 1) m (covGrad (I := I) (M := M) g r s Φ)).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g r (s + (m + 1)) x
        ((iteratedCovGrad g r s (m + 1) Φ).toSection x) :=
  riemannianFiberNormSq_toSection_heq_congr_rs g (by omega : (s + 1) + m = s + (m + 1))
    (iteratedCovGrad_covGrad_comm_heq g r s m Φ) x

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma covGrad_slotExtend_toSection_rsDomDomCongr
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (Φ : SmoothCcTensor g r s) (x : M) :
    (covGrad (I := I) (M := M) g (r + 1) (s + 1)
        (slotExtend (I := I) (M := M) g r s Φ)).toSection x =
      tensorRSDomDomCongr (I := I) (M := M) (r := r + 1) (Equiv.swap (0 : Fin (s + 1 + 1)) 1)
        ((slotExtend (I := I) (M := M) g r (s + 1)
          (covGrad (I := I) (M := M) g r s Φ)).toSection x) := by
  classical
  apply ContinuousLinearMap.ext
  intro d
  apply tensor0SSpace_ext (𝕜 := ℝ) (s + 1 + 1) x
  intro m
  refine Eq.trans ?_ (rsDomDomCongr_apply_eval (I := I) (M := M) (r := r + 1)
    (Equiv.swap (0 : Fin (s + 1 + 1)) 1)
    ((slotExtend (I := I) (M := M) g r (s + 1)
      (covGrad (I := I) (M := M) g r s Φ)).toSection x) d m).symm
  change Tensor0SSpace.eval
      ((show Tensor0SSpace (r + 1) I x →L[ℝ] Tensor0SSpace (s + 1 + 1) I x from
        (covGrad (I := I) (M := M) g (r + 1) (s + 1)
          (slotExtend (I := I) (M := M) g r s Φ)).toSection x) d) m =
    Tensor0SSpace.eval
      ((show Tensor0SSpace (r + 1) I x →L[ℝ] Tensor0SSpace (s + 1 + 1) I x from
        (slotExtend (I := I) (M := M) g r (s + 1)
          (covGrad (I := I) (M := M) g r s Φ)).toSection x) d)
      (fun k => m ((Equiv.swap (0 : Fin (s + 1 + 1)) 1) k))
  rw [covGrad_toSection_apply_natural (I := I) (M := M) g (r + 1) (s + 1)
    (slotExtend (I := I) (M := M) g r s Φ) x d m]
  rw [DifferentialGeometry.Analysis.Spectral.tensorCovDerivAt_slotExtend_eq
    (I := I) (M := M) g r s Φ x
      (tangentSpaceModelContinuousLinearEquiv (I := I) x (m 0))]
  rw [show Matrix.vecTail m =
      Fin.cons (m 1) (fun k : Fin s => m (Fin.succ (Fin.succ k))) from by
    funext k
    refine Fin.cases ?_ (fun i => ?_) k
    · change m (Fin.succ 0) = _
      rw [Fin.cons_zero]; rfl
    · change m (Fin.succ (Fin.succ i)) = _
      rw [Fin.cons_succ]]
  rw [slotExtendFib_apply_natural (I := I) (M := M) r s x
    (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
      tensorCovDerivAt (I := I) (M := M) g r s Φ x
        (tangentSpaceModelContinuousLinearEquiv (I := I) x (m 0)))
    d (m 1) (fun k : Fin s => m (Fin.succ (Fin.succ k)))]
  rw [slotExtend_toSection (I := I) (M := M) g r (s + 1) (covGrad (I := I) (M := M) g r s Φ) x]
  rw [show (fun k => m ((Equiv.swap (0 : Fin (s + 1 + 1)) 1) k)) =
      Fin.cons (m 1) (fun k : Fin (s + 1) => m ((Equiv.swap (0 : Fin (s + 1 + 1)) 1) (Fin.succ k)))
      from by
    funext k
    refine Fin.cases ?_ (fun i => ?_) k
    · simp only [Fin.cons_zero]
      rw [Equiv.swap_apply_left]
    · rw [Fin.cons_succ]]
  rw [slotExtendFib_apply_natural (I := I) (M := M) r (s + 1) x
    (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace (s + 1) I x from
      (covGrad (I := I) (M := M) g r s Φ).toSection x)
    d (m 1) (fun k : Fin (s + 1) => m ((Equiv.swap (0 : Fin (s + 1 + 1)) 1) (Fin.succ k)))]
  rw [covGrad_toSection_apply_natural (I := I) (M := M) g r s Φ x
    ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x) d (m 1))
    (fun k : Fin (s + 1) => m ((Equiv.swap (0 : Fin (s + 1 + 1)) 1) (Fin.succ k)))]
  have hdir : m ((Equiv.swap (0 : Fin (s + 1 + 1)) 1) (Fin.succ (0 : Fin (s + 1)))) = m 0 := by
    rw [show (Fin.succ (0 : Fin (s + 1)) : Fin (s + 1 + 1)) = 1 from rfl, Equiv.swap_apply_right]
  have htail : (Matrix.vecTail (fun k : Fin (s + 1) =>
        m ((Equiv.swap (0 : Fin (s + 1 + 1)) 1) (Fin.succ k)))) =
      (fun k : Fin s => m (Fin.succ (Fin.succ k))) := by
    funext k
    change m ((Equiv.swap (0 : Fin (s + 1 + 1)) 1) (Fin.succ (Fin.succ k))) =
      m (Fin.succ (Fin.succ k))
    rw [Equiv.swap_apply_of_ne_of_ne]
    · exact (Fin.succ_ne_zero _)
    · rw [show (1 : Fin (s + 1 + 1)) = Fin.succ (0 : Fin (s + 1)) from rfl]
      exact fun h => Fin.succ_ne_zero _ (Fin.succ_injective _ h)
  rw [hdir, htail]

omit [BoundarylessManifold I M] [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
private lemma covGrad_castCcTensorRank (g : SmoothRiemannianMetric I M) (r : ℕ) {a b : ℕ} (h : a = b)
    (W : SmoothCcTensor g r a) :
    covGrad (I := I) (M := M) g r b
        (DifferentialGeometry.Analysis.Spectral.castCcTensorRank g r h W) =
      DifferentialGeometry.Analysis.Spectral.castCcTensorRank g r (by rw [h] : a + 1 = b + 1)
        (covGrad (I := I) (M := M) g r a W) := by
  subst h; rfl

private lemma heq_swap_zero_one_of_eq {p q : ℕ} (h : p = q) :
    HEq (Equiv.swap (0 : Fin (p + 1)) 1) (Equiv.swap (0 : Fin (q + 1)) 1) := by
  subst h; rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] [CompleteSpace E] in
private lemma succ_step_cast_transposition_eq {r a b : ℕ} (h : a = b)
    (g : SmoothRiemannianMetric I M)
    (P Q : SmoothCcTensor g (r + 1) a) (x : M)
    (sigmaHat swapB : Equiv.Perm (Fin b)) (swapA : Equiv.Perm (Fin a)) (hswap : HEq swapA swapB)
    (hPQ : P.toSection x = tensorRSDomDomCongr (I := I) (M := M) swapA (Q.toSection x)) :
    tensorRSDomDomCongr (I := I) (M := M) sigmaHat
        ((DifferentialGeometry.Analysis.Spectral.castCcTensorRank g (r + 1) h P).toSection x) =
      tensorRSDomDomCongr (I := I) (M := M) (swapB.trans sigmaHat)
        ((DifferentialGeometry.Analysis.Spectral.castCcTensorRank g (r + 1) h Q).toSection
          x) := by
  subst h
  rw [eq_of_heq hswap] at hPQ
  simp only [DifferentialGeometry.Analysis.Spectral.castCcTensorRank]
  rw [hPQ, rsDomDomCongr_rsDomDomCongr]

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
lemma exists_iteratedCovGrad_slotExtend_rsDomDomCongr
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (Φ : SmoothCcTensor g r s) (i : ℕ) :
    ∃ σ : Equiv.Perm (Fin ((s + 1) + i)),
      ∀ x : M,
        (iteratedCovGrad (I := I) g (r + 1) (s + 1) i
            (slotExtend (I := I) (M := M) g r s Φ)).toSection x =
          tensorRSDomDomCongr (I := I) (M := M) σ
            ((DifferentialGeometry.Analysis.Spectral.castCcTensorRank g (r + 1)
              (by omega : (s + i) + 1 = (s + 1) + i)
              (slotExtend (I := I) (M := M) g r (s + i)
                (iteratedCovGrad (I := I) g r s i Φ))).toSection x) := by
  classical
  induction i with
  | zero =>
      refine ⟨Equiv.refl _, fun x => ?_⟩
      rw [iteratedCovGrad_zero, iteratedCovGrad_zero]
      apply ContinuousLinearMap.ext
      intro d
      apply tensor0SSpace_ext (𝕜 := ℝ) ((s + 1) + 0) x
      intro m
      exact (rsDomDomCongr_apply_eval (I := I) (M := M) (r := r + 1)
        (Equiv.refl (Fin ((s + 1) + 0)))
        ((DifferentialGeometry.Analysis.Spectral.castCcTensorRank g (r + 1)
          (by omega : (s + 0) + 1 = (s + 1) + 0)
          (slotExtend (I := I) (M := M) g r (s + 0) Φ)).toSection x) d m).symm
  | succ i ih =>
      obtain ⟨σ, hσ⟩ := ih
      refine ⟨(Equiv.swap (0 : Fin (((s + 1) + i) + 1)) 1).trans
        (Equiv.Perm.decomposeFin.symm (0, σ)), fun x => ?_⟩
      rw [iteratedCovGrad_succ (I := I) g (r + 1) (s + 1) i (slotExtend (I := I) (M := M) g r s Φ)]
      have hcov : (covGrad (I := I) (M := M) g (r + 1) ((s + 1) + i)
            (iteratedCovGrad (I := I) g (r + 1) (s + 1) i
              (slotExtend (I := I) (M := M) g r s Φ))).toSection x =
          tensorRSDomDomCongr (I := I) (M := M) (Equiv.Perm.decomposeFin.symm (0, σ))
            ((covGrad (I := I) (M := M) g (r + 1) ((s + 1) + i)
              (DifferentialGeometry.Analysis.Spectral.castCcTensorRank g (r + 1)
                (by omega : (s + i) + 1 = (s + 1) + i)
                (slotExtend (I := I) (M := M) g r (s + i)
                  (iteratedCovGrad (I := I) g r s i Φ)))).toSection x) := by
        apply ContinuousLinearMap.ext
        intro d
        apply Tensor0SSpace.toModel_injective
        apply ContinuousMultilinearMap.ext
        intro w
        let v : Fin (((s + 1) + i) + 1) → TangentSpace I x :=
          fun j => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (w j)
        have hmodel := covGrad_rs_toModel_domDomCongr (I := I) (M := M) g
          (r + 1) ((s + 1) + i) σ
          (DifferentialGeometry.Analysis.Spectral.castCcTensorRank g (r + 1)
            (by omega : (s + i) + 1 = (s + 1) + i)
            (slotExtend (I := I) (M := M) g r (s + i) (iteratedCovGrad (I := I) g r s i Φ)))
          (iteratedCovGrad (I := I) g (r + 1) (s + 1) i (slotExtend (I := I) (M := M) g r s Φ))
          (fun y d' => by
            have := hσ y
            rw [this]
            exact toModel_rsDomDomCongr_apply (I := I) (M := M) σ _ d') x d v
        have hdomEq := toModel_rsDomDomCongr_apply (I := I) (M := M)
          (Equiv.Perm.decomposeFin.symm (0, σ))
          ((covGrad (I := I) (M := M) g (r + 1) ((s + 1) + i)
            (DifferentialGeometry.Analysis.Spectral.castCcTensorRank g (r + 1)
              (by omega : (s + i) + 1 = (s + 1) + i)
              (slotExtend (I := I) (M := M) g r (s + i)
                (iteratedCovGrad (I := I) g r s i Φ)))).toSection x) d
        have hdom := congrArg (fun F => F
          (fun j => tangentSpaceModelContinuousLinearEquiv (I := I) x (v j))) hdomEq
        have hv : (fun j => tangentSpaceModelContinuousLinearEquiv (I := I) x (v j)) = w := by
          funext j
          exact ContinuousLinearEquiv.apply_symm_apply
            (tangentSpaceModelContinuousLinearEquiv (I := I) x) (w j)
        rw [hv] at hmodel hdom
        exact hmodel.trans hdom.symm
      refine hcov.trans ?_
      rw [covGrad_castCcTensorRank (I := I) (M := M) g (r + 1)
        (by omega : (s + i) + 1 = (s + 1) + i)
        (slotExtend (I := I) (M := M) g r (s + i) (iteratedCovGrad (I := I) g r s i Φ))]
      rw [iteratedCovGrad_succ (I := I) g r s i Φ]
      exact succ_step_cast_transposition_eq (I := I) (M := M)
        (by omega : (s + i) + 1 + 1 = (s + 1) + i + 1) g
        (covGrad (I := I) (M := M) g (r + 1) (s + i + 1)
          (slotExtend (I := I) (M := M) g r (s + i) (iteratedCovGrad (I := I) g r s i Φ)))
        (slotExtend (I := I) (M := M) g r (s + (i + 1))
          (covGrad (I := I) (M := M) g r (s + i) (iteratedCovGrad (I := I) g r s i Φ)))
        x (Equiv.Perm.decomposeFin.symm (0, σ))
        (Equiv.swap (0 : Fin (((s + 1) + i) + 1)) 1)
        (Equiv.swap (0 : Fin (((s + i) + 1) + 1)) 1)
        (heq_swap_zero_one_of_eq (by omega : (s + i) + 1 = (s + 1) + i))
        (covGrad_slotExtend_toSection_rsDomDomCongr (I := I) (M := M) g r (s + i)
          (iteratedCovGrad (I := I) g r s i Φ) x)

omit [SigmaCompactSpace M] [CompleteSpace E] in
theorem riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : SmoothCcTensor g r s) (i : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g (r + 1) ((s + 1) + i) x
        ((iteratedCovGrad (I := I) g (r + 1) (s + 1) i
          (slotExtend (I := I) (M := M) g r s Φ)).toSection x) ≤
      (Module.finrank ℝ E : ℝ) *
        riemannianFiberNormSq (I := I) (M := M) g r (s + i) x
          ((iteratedCovGrad (I := I) g r s i Φ).toSection x) := by
  obtain ⟨σ, hσ⟩ := exists_iteratedCovGrad_slotExtend_rsDomDomCongr (I := I) (M := M) g r s Φ i
  rw [hσ x]
  rw [riemannianFiberNormSq_domDomCongr_covariant (I := I) (M := M) g (r + 1) ((s + 1) + i) x σ
    ((DifferentialGeometry.Analysis.Spectral.castCcTensorRank g (r + 1)
      (by omega : (s + i) + 1 = (s + 1) + i)
      (slotExtend (I := I) (M := M) g r (s + i)
        (iteratedCovGrad (I := I) g r s i Φ))).toSection x)]
  rw [← riemannianFiberNormSq_toSection_heq_congr_rs g (by omega : (s + i) + 1 = (s + 1) + i)
    (DifferentialGeometry.Analysis.Spectral.castCcTensorRank_heq g (r + 1)
      (by omega : (s + i) + 1 = (s + 1) + i)
      (slotExtend (I := I) (M := M) g r (s + i) (iteratedCovGrad (I := I) g r s i Φ))).symm x]
  rw [riemannianFiberNormSq_slotExtend_eq (I := I) (M := M) g r (s + i) (iteratedCovGrad (I := I) g r s i Φ) x]

def diagonalGridGrowthFactor (j : ℕ) : ℝ := (2 * ((Module.finrank ℝ E : ℝ) + 1)) ^ j


omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E] in
theorem operatorFieldApplicationGdiag_nonneg (j : ℕ) : 0 ≤ diagonalGridGrowthFactor (E := E) j := by
  rw [diagonalGridGrowthFactor]; positivity

private lemma diagonalGrid_step_le (n : ℝ) (hn : 0 ≤ n) (j : ℕ) (cΦ cW : ℕ → ℝ)
    (hcΦ : ∀ i, 0 ≤ cΦ i) (hcW : ∀ l, 0 ≤ cW l) :
    (∑ i ∈ Finset.range (j + 1), cΦ (i + 1) * ∑ l ∈ Finset.range (j + 1 - i), cW l) +
        n * ∑ i ∈ Finset.range (j + 1), cΦ i * ∑ l ∈ Finset.range (j + 1 - i), cW (l + 1) ≤
      (n + 1) * ∑ i ∈ Finset.range (j + 1 + 1),
        cΦ i * ∑ l ∈ Finset.range (j + 1 + 1 - i), cW l := by
  classical
  set D : ℝ := ∑ i ∈ Finset.range (j + 1 + 1), cΦ i * ∑ l ∈ Finset.range (j + 1 + 1 - i), cW l
    with hD_def
  have hcell_nn : ∀ i, 0 ≤ cΦ i * ∑ l ∈ Finset.range (j + 1 + 1 - i), cW l := by
    intro i; exact mul_nonneg (hcΦ i) (Finset.sum_nonneg (fun l _ => hcW l))
  have hD_nn : 0 ≤ D := Finset.sum_nonneg (fun i _ => hcell_nn i)
  have hWshift : ∀ m : ℕ, (∑ l ∈ Finset.range m, cW (l + 1)) ≤ ∑ l ∈ Finset.range (m + 1), cW
    l := by
    intro m
    rw [Finset.sum_range_succ' (fun l => cW l) m]
    exact le_add_of_nonneg_right (hcW 0)
  have hA : (∑ i ∈ Finset.range (j + 1), cΦ (i + 1) * ∑ l ∈ Finset.range (j + 1 - i), cW l) ≤
    D := by
    rw [hD_def]
    rw [Finset.sum_range_succ' (fun i => cΦ i * ∑ l ∈ Finset.range (j + 1 + 1 - i), cW l) (j + 1)]
    refine le_trans ?_ (le_add_of_nonneg_right (hcell_nn 0))
    refine Finset.sum_le_sum (fun i hi => ?_)
    have hile : i ≤ j := by simp only [Finset.mem_range] at hi; omega
    refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (hcΦ (i + 1))
    rw [show j + 1 + 1 - (i + 1) = j + 1 - i from by omega]
  have hB : (∑ i ∈ Finset.range (j + 1), cΦ i * ∑ l ∈ Finset.range (j + 1 - i), cW (l + 1)) ≤
    D := by
    rw [hD_def]
    rw [Finset.sum_range_succ (fun i => cΦ i * ∑ l ∈ Finset.range (j + 1 + 1 - i), cW l) (j + 1)]
    refine le_trans ?_ (le_add_of_nonneg_right (hcell_nn (j + 1)))
    refine Finset.sum_le_sum (fun i hi => ?_)
    have hile : i ≤ j := by simp only [Finset.mem_range] at hi; omega
    refine mul_le_mul_of_nonneg_left ?_ (hcΦ i)
    refine le_trans (hWshift (j + 1 - i)) (le_of_eq ?_)
    rw [show j + 1 - i + 1 = j + 1 + 1 - i from by omega]
  calc (∑ i ∈ Finset.range (j + 1), cΦ (i + 1) * ∑ l ∈ Finset.range (j + 1 - i), cW l) +
          n * ∑ i ∈ Finset.range (j + 1), cΦ i * ∑ l ∈ Finset.range (j + 1 - i), cW (l + 1)
      ≤ D + n * D := by
        refine add_le_add hA ?_
        exact mul_le_mul_of_nonneg_left hB hn
    _ = (n + 1) * D := by ring

omit [SigmaCompactSpace M] [CompleteSpace E] in
theorem riemannianFiberNormSq_iteratedCovGrad_operatorFieldComposition_diagonalProductGrid_le (g : SmoothRiemannianMetric I M) :
    ∀ (j a b : ℕ) (Φ : SmoothCcTensor g a b) (W : SmoothCcTensor g 0 a) (x : M),
      riemannianFiberNormSq (I := I) (M := M) g 0 (b + j) x
          ((iteratedCovGrad (I := I) g 0 b j
            (ccOperatorFieldComp (I := I) (M := M) g 0 a b Φ W)).toSection x) ≤
        diagonalGridGrowthFactor (E := E) j *
          ∑ i ∈ Finset.range (j + 1),
            riemannianFiberNormSq (I := I) (M := M) g a (b + i) x
                ((iteratedCovGrad (I := I) g a b i Φ).toSection x) *
              ∑ l ∈ Finset.range (j + 1 - i),
                riemannianFiberNormSq (I := I) (M := M) g 0 (a + l) x
                  ((iteratedCovGrad (I := I) g 0 a l W).toSection x) := by
  intro j
  induction j with
  | zero =>
      intro a b Φ W x
      rw [iteratedCovGrad_zero, diagonalGridGrowthFactor, pow_zero, one_mul]
      rw [Finset.sum_range_one, Finset.sum_range_one, iteratedCovGrad_zero, iteratedCovGrad_zero]
      simp only [Nat.add_zero]
      rw [operatorFieldComposition_toSection (I := I) (M := M) g 0 a b Φ W x]
      have h := riemannianFiberNormSq_compRS_le_mul (I := I) (M := M) g 0 a b x
        (show TensorRSSpace a b I x from Φ.toSection x)
        (show TensorRSSpace 0 a I x from W.toSection x)
      simpa using h
  | succ j ih =>
      intro a b Φ W x
      classical
      rw [← riemannianFiberNormSq_iteratedCovGrad_covGrad_comm_rs (I := I) (M := M) g 0 b j
        (ccOperatorFieldComp (I := I) (M := M) g 0 a b Φ W) x]
      rw [covGrad_operatorFieldComposition_eq (I := I) (M := M) g 0 a b Φ W]
      rw [iteratedCovGrad_add]
      refine le_trans (riemannianFiberNormSq_add_le (I := I) (M := M) g 0 ((b + 1) + j) x
        ((iteratedCovGrad (I := I) g 0 (b + 1) j
          (ccOperatorFieldComp (I := I) (M := M) g 0 a (b + 1)
            (covGrad (I := I) (M := M) g a b Φ) W)).toSection x)
        ((iteratedCovGrad (I := I) g 0 (b + 1) j
          (ccOperatorFieldComp (I := I) (M := M) g 0 (a + 1) (b + 1)
            (slotExtend (I := I) (M := M) g a b Φ)
            (covGrad (I := I) (M := M) g 0 a W))).toSection x)) ?_
      set cΦ : ℕ → ℝ := fun i => riemannianFiberNormSq (I := I) (M := M) g a (b + i) x
        ((iteratedCovGrad (I := I) g a b i Φ).toSection x) with hcΦ_def
      set cW : ℕ → ℝ := fun l => riemannianFiberNormSq (I := I) (M := M) g 0 (a + l) x
        ((iteratedCovGrad (I := I) g 0 a l W).toSection x) with hcW_def
      have hcΦ_nn : ∀ i, 0 ≤ cΦ i := fun i =>
        riemannianFiberNormSq_nonneg (I := I) (M := M) g a (b + i) x _
      have hcW_nn : ∀ l, 0 ≤ cW l := fun l =>
        riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 (a + l) x _
      have hGj_nn : (0 : ℝ) ≤ diagonalGridGrowthFactor (E := E) j := operatorFieldApplicationGdiag_nonneg (E := E) j
      have hn_nn : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := Nat.cast_nonneg _
      have hTermA : riemannianFiberNormSq (I := I) (M := M) g 0 ((b + 1) + j) x
            ((iteratedCovGrad (I := I) g 0 (b + 1) j
              (ccOperatorFieldComp (I := I) (M := M) g 0 a (b + 1)
                (covGrad (I := I) (M := M) g a b Φ) W)).toSection x) ≤
          diagonalGridGrowthFactor (E := E) j *
            ∑ i ∈ Finset.range (j + 1), cΦ (i + 1) * ∑ l ∈ Finset.range (j + 1 - i), cW l := by
        refine le_trans (ih a (b + 1) (covGrad (I := I) (M := M) g a b Φ) W x) ?_
        refine mul_le_mul_of_nonneg_left (le_of_eq (Finset.sum_congr rfl (fun i _ => ?_))) hGj_nn
        rw [hcΦ_def]
        dsimp only
        rw [riemannianFiberNormSq_iteratedCovGrad_covGrad_comm_rs (I := I) (M := M) g a b i Φ x]
      have hTermB : riemannianFiberNormSq (I := I) (M := M) g 0 ((b + 1) + j) x
            ((iteratedCovGrad (I := I) g 0 (b + 1) j
              (ccOperatorFieldComp (I := I) (M := M) g 0 (a + 1) (b + 1)
                (slotExtend (I := I) (M := M) g a b Φ)
                (covGrad (I := I) (M := M) g 0 a W))).toSection x) ≤
          diagonalGridGrowthFactor (E := E) j *
            ((Module.finrank ℝ E : ℝ) *
              ∑ i ∈ Finset.range (j + 1), cΦ i * ∑ l ∈ Finset.range (j + 1 - i), cW (l + 1)) := by
        refine le_trans (ih (a + 1) (b + 1) (slotExtend (I := I) (M := M) g a b Φ)
          (covGrad (I := I) (M := M) g 0 a W) x) ?_
        refine mul_le_mul_of_nonneg_left ?_ hGj_nn
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum (fun i _ => ?_)
        have hWinner : (∑ l ∈ Finset.range (j + 1 - i),
              riemannianFiberNormSq (I := I) (M := M) g 0 ((a + 1) + l) x
                ((iteratedCovGrad (I := I) g 0 (a + 1) l
                  (covGrad (I := I) (M := M) g 0 a W)).toSection x)) =
            ∑ l ∈ Finset.range (j + 1 - i), cW (l + 1) := by
          refine Finset.sum_congr rfl (fun l _ => ?_)
          rw [hcW_def]
          dsimp only
          rw [riemannianFiberNormSq_iteratedCovGrad_covGrad_comm_rs (I := I) (M := M) g 0 a l W x]
        rw [hWinner]
        have hΦle : riemannianFiberNormSq (I := I) (M := M) g (a + 1) ((b + 1) + i) x
              ((iteratedCovGrad (I := I) g (a + 1) (b + 1) i
                (slotExtend (I := I) (M := M) g a b Φ)).toSection x) ≤
            (Module.finrank ℝ E : ℝ) * cΦ i := by
          rw [hcΦ_def]
          dsimp only
          exact riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g a b Φ i x
        calc riemannianFiberNormSq (I := I) (M := M) g (a + 1) ((b + 1) + i) x
                ((iteratedCovGrad (I := I) g (a + 1) (b + 1) i
                  (slotExtend (I := I) (M := M) g a b Φ)).toSection x) *
              ∑ l ∈ Finset.range (j + 1 - i), cW (l + 1)
            ≤ ((Module.finrank ℝ E : ℝ) * cΦ i) * ∑ l ∈ Finset.range (j + 1 - i), cW (l + 1) :=
                mul_le_mul_of_nonneg_right hΦle
                  (Finset.sum_nonneg (fun l _ => hcW_nn (l + 1)))
          _ = (Module.finrank ℝ E : ℝ) * (cΦ i * ∑ l ∈ Finset.range (j + 1 - i), cW (l + 1)) := by
                ring
      refine le_trans (add_le_add
        (mul_le_mul_of_nonneg_left hTermA (by norm_num : (0:ℝ) ≤ 2))
        (mul_le_mul_of_nonneg_left hTermB (by norm_num : (0:ℝ) ≤ 2))) ?_
      set Gj : ℝ := diagonalGridGrowthFactor (E := E) j with hGj_def
      set SA : ℝ := ∑ i ∈ Finset.range (j + 1), cΦ (i + 1) * ∑ l ∈ Finset.range (j + 1 - i), cW l
        with hSA_def
      set SB : ℝ := ∑ i ∈ Finset.range (j + 1), cΦ i * ∑ l ∈ Finset.range (j + 1 - i), cW (l + 1)
        with hSB_def
      set DG : ℝ := ∑ i ∈ Finset.range (j + 1 + 1),
        cΦ i * ∑ l ∈ Finset.range (j + 1 + 1 - i), cW l with hDG_def
      have hstep : SA + (Module.finrank ℝ E : ℝ) * SB ≤ ((Module.finrank ℝ E : ℝ) + 1) * DG := by
        rw [hSA_def, hSB_def, hDG_def]
        exact diagonalGrid_step_le (Module.finrank ℝ E : ℝ) hn_nn j cΦ cW hcΦ_nn hcW_nn
      have hGdiag_succ : diagonalGridGrowthFactor (E := E) (j + 1) =
        (2 * ((Module.finrank ℝ E : ℝ) + 1)) * Gj := by
        rw [hGj_def, diagonalGridGrowthFactor, diagonalGridGrowthFactor, pow_succ]; ring
      rw [hGdiag_succ]
      have hGj_nn' : (0 : ℝ) ≤ Gj := hGj_nn
      nlinarith only [mul_le_mul_of_nonneg_left hstep (by positivity : (0:ℝ) ≤ 2 * Gj), hGj_nn',
        hstep]

omit [SigmaCompactSpace M] [CompleteSpace E] in
theorem riemannianFiberNormSq_iteratedCovGrad_comp_diagonalProductGrid_le
    (g : SmoothRiemannianMetric I M) (b₀ s₀ : ℕ)
    (C : SmoothCcTensor g b₀ s₀) (W : SmoothCcTensor g 0 b₀) (j : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g 0 (s₀ + j) x
        ((iteratedCovGrad (I := I) g 0 s₀ j
          (operatorFieldApply (I := I) (M := M) g b₀ s₀ C W)).toSection x) ≤
      diagonalGridGrowthFactor (E := E) j *
        ∑ i ∈ Finset.range (j + 1),
          riemannianFiberNormSq (I := I) (M := M) g b₀ (s₀ + i) x
              ((iteratedCovGrad (I := I) g b₀ s₀ i C).toSection x) *
            ∑ l ∈ Finset.range (j + 1 - i),
              riemannianFiberNormSq (I := I) (M := M) g 0 (b₀ + l) x
                ((iteratedCovGrad (I := I) g 0 b₀ l W).toSection x) := by
  rw [← operatorFieldComposition_zero_eq_operatorFieldApply (I := I) (M := M) g b₀ s₀ C W]
  exact riemannianFiberNormSq_iteratedCovGrad_operatorFieldComposition_diagonalProductGrid_le (I := I) (M := M) g j b₀ s₀ C W x

private lemma sum_finZeroFun_eq {N : ℕ} (f : (Fin 0 → Fin N) → ℝ) :
    ∑ K : Fin 0 → Fin N, f K = f (fun k : Fin 0 => k.elim0) := by
  refine Finset.sum_eq_single (fun k : Fin 0 => k.elim0) ?_ ?_
  · exact fun K _ hK => absurd (funext (fun k : Fin 0 => k.elim0)) hK
  · exact fun h => absurd (Finset.mem_univ _) h

private lemma sum_consEquiv {N t : ℕ} (F : (Fin (t + 1) → Fin N) → ℝ) :
    ∑ J : Fin (t + 1) → Fin N, F J =
      ∑ j0 : Fin N, ∑ J' : Fin t → Fin N, F (Fin.cons j0 J') := by
  rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (t + 1) => Fin N))
      (fun pr : Fin N × (Fin t → Fin N) => F (Fin.cons pr.1 pr.2)) F
      (fun pr => by simp [Fin.consEquiv])]
  rw [Fintype.sum_prod_type]


omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] [CompleteSpace E] in
private lemma tensor00Scalar_coframe0_eq_one (g : SmoothRiemannianMetric I M) (x : M)
    {N : ℕ} (e : Fin N → TangentSpace I x) (K : Fin 0 → Fin N) :
    tensor00Scalar (I := I) (M := M) x (coframeS (I := I) (M := M) g x 0 e K) = 1 := by
  rw [tensor00Scalar_apply (I := I) (M := M) x _ (fun k : Fin 0 => k.elim0),
    coframeS_apply (I := I) (M := M) g x 0 e K (fun k : Fin 0 => k.elim0)]
  simp


omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] [CompleteSpace E] in
private lemma riemannianFiberNormSq_zero_eq_sum_componentSq
    (g : SmoothRiemannianMetric I M) (x : M) (m : ℕ) (S : TensorRSSpace 0 m I x)
    {N : ℕ} (e : Fin N → TangentSpace I x)
    (bse : Module.Basis (Fin N) ℝ (TangentSpace I x))
    (hn : N = Module.finrank ℝ E) (hbse : ∀ i : Fin N, bse i = e i)
    (horth : ∀ a b : Fin N, g.inner x (e a) (e b) = if a = b then (1 : ℝ) else 0) :
    riemannianFiberNormSq (I := I) (M := M) g 0 m x S =
      ∑ J : Fin m → Fin N,
        (fiberNormSqComponent (I := I) (M := M) g x 0 m S N e (fun k : Fin 0 => k.elim0) J) ^
          2 := by
  rw [riemannianFiberNormSq_eq_sum_componentSq_of_basis (I := I) (M := M) g 0 m x S e bse hn hbse
    horth]
  rw [sum_finZeroFun_eq]

private noncomputable def operatorFieldApplicationSlice (g : SmoothRiemannianMetric I M) (r : ℕ) (x : M)
    {N : ℕ} (e : Fin N → TangentSpace I x) (W : SmoothCcTensor g 0 (r + 1))
    (j0 : Fin N) : TensorRSSpace 0 r I x :=
  (tensor00Scalar (I := I) (M := M) x).smulRight
    (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x
      ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (r + 1) I x from W.toSection x)
        (coframeS (I := I) (M := M) g x 0 e (fun k : Fin 0 => k.elim0)))
      (e j0))


omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] [CompleteSpace E] in
private lemma operatorFieldApplicationSlice_apply_coframe0 (g : SmoothRiemannianMetric I M) (r : ℕ) (x : M)
    {N : ℕ} (e : Fin N → TangentSpace I x) (W : SmoothCcTensor g 0 (r + 1))
    (j0 : Fin N) (K : Fin 0 → Fin N) :
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace r I x from operatorFieldApplicationSlice (I := I) (M := M) g r x e W
      j0)
        (coframeS (I := I) (M := M) g x 0 e K) =
      tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (r + 1) I x from W.toSection x)
          (coframeS (I := I) (M := M) g x 0 e (fun k : Fin 0 => k.elim0)))
        (e j0) := by
  rw [operatorFieldApplicationSlice, ContinuousLinearMap.smulRight_apply,
    tensor00Scalar_coframe0_eq_one (I := I) (M := M) g x e K, one_smul]


omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [CompleteSpace E] in
private lemma fiberNormSqComponent_zero_eq_eval
    (g : SmoothRiemannianMetric I M) (x : M) (m : ℕ) (S : TensorRSSpace 0 m I x)
    {N : ℕ} (e : Fin N → TangentSpace I x) (K : Fin 0 → Fin N) (J : Fin m → Fin N) :
    fiberNormSqComponent (I := I) (M := M) g x 0 m S N e K J =
      Tensor0SSpace.eval
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace m I x from S)
          (coframeS (I := I) (M := M) g x 0 e K))
        (fun k => e (J k)) := rfl

omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] [CompleteSpace E] in
theorem riemannianFiberNormSq_comp_slotExtend_le (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : SmoothCcTensor g r s) (W : SmoothCcTensor g 0 (r + 1)) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x
        ((operatorFieldApply (I := I) (M := M) g (r + 1) (s + 1)
          (slotExtend (I := I) (M := M) g r s Φ) W).toSection x) ≤
      riemannianFiberNormSq (I := I) (M := M) g r s x (Φ.toSection x) *
        riemannianFiberNormSq (I := I) (M := M) g 0 (r + 1) x (W.toSection x) := by
  classical
  obtain ⟨e, bse, hbse, horth⟩ := exists_orthoFrame_basis (I := I) (M := M) g x
  have hdiamond : ∀ (j0 : Fin (Module.finrank ℝ E))
      (J' : Fin s → Fin (Module.finrank ℝ E)),
      fiberNormSqComponent (I := I) (M := M) g x 0 (s + 1)
          ((operatorFieldApply (I := I) (M := M) g (r + 1) (s + 1)
            (slotExtend (I := I) (M := M) g r s Φ) W).toSection x)
          (Module.finrank ℝ E) e (fun k : Fin 0 => k.elim0) (Fin.cons j0 J') =
        fiberNormSqComponent (I := I) (M := M) g x 0 s
          (show TensorRSSpace 0 s I x from
            (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from Φ.toSection x).comp
              (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace r I x from
                operatorFieldApplicationSlice (I := I) (M := M) g r x e W j0))
          (Module.finrank ℝ E) e (fun k : Fin 0 => k.elim0) J' := by
    intro j0 J'
    have hL : fiberNormSqComponent (I := I) (M := M) g x 0 (s + 1)
          ((operatorFieldApply (I := I) (M := M) g (r + 1) (s + 1)
            (slotExtend (I := I) (M := M) g r s Φ) W).toSection x)
          (Module.finrank ℝ E) e (fun k : Fin 0 => k.elim0) (Fin.cons j0 J') =
        Tensor0SSpace.eval
          ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from Φ.toSection x)
            ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x)
              ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (r + 1) I x from W.toSection x)
                (coframeS (I := I) (M := M) g x 0 e (fun k : Fin 0 => k.elim0)))
              (e j0)))
          (fun k : Fin s => e (J' k)) := by
      rw [fiberNormSqComponent_zero_eq_eval (I := I) (M := M) g x (s + 1)
        ((operatorFieldApply (I := I) (M := M) g (r + 1) (s + 1)
          (slotExtend (I := I) (M := M) g r s Φ) W).toSection x) e (fun k : Fin 0 => k.elim0)
        (Fin.cons j0 J')]
      rw [operatorFieldApplication_toSection, slotExtend_toSection, ContinuousLinearMap.comp_apply]
      rw [show (fun k => e ((Fin.cons j0 J' : Fin (s + 1) → Fin (Module.finrank ℝ E)) k)) =
          Fin.cons (e j0) (fun k : Fin s => e (J' k)) from by
        funext k
        rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i, rfl⟩
        · simp only [Fin.cons_zero]
        · simp only [Fin.cons_succ]]
      rw [slotExtendFib_apply_natural (I := I) (M := M) r s x
        (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from Φ.toSection x)
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (r + 1) I x from W.toSection x)
          (coframeS (I := I) (M := M) g x 0 e (fun k : Fin 0 => k.elim0)))
        (e j0) (fun k : Fin s => e (J' k))]
    have hR : fiberNormSqComponent (I := I) (M := M) g x 0 s
          (show TensorRSSpace 0 s I x from
            (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from Φ.toSection x).comp
              (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace r I x from
                operatorFieldApplicationSlice (I := I) (M := M) g r x e W j0))
          (Module.finrank ℝ E) e (fun k : Fin 0 => k.elim0) J' =
        Tensor0SSpace.eval
          ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from Φ.toSection x)
            ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x)
              ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (r + 1) I x from W.toSection x)
                (coframeS (I := I) (M := M) g x 0 e (fun k : Fin 0 => k.elim0)))
              (e j0)))
          (fun k : Fin s => e (J' k)) := by
      rw [fiberNormSqComponent_zero_eq_eval (I := I) (M := M) g x s
        (show TensorRSSpace 0 s I x from
          (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from Φ.toSection x).comp
            (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace r I x from
              operatorFieldApplicationSlice (I := I) (M := M) g r x e W j0)) e (fun k : Fin 0 => k.elim0) J']
      rw [ContinuousLinearMap.comp_apply,
        operatorFieldApplicationSlice_apply_coframe0 (I := I) (M := M) g r x e W j0 (fun k : Fin 0 => k.elim0)]
    rw [hL, hR]
  have hVW : ∀ (j0 : Fin (Module.finrank ℝ E))
      (P : Fin r → Fin (Module.finrank ℝ E)),
      fiberNormSqComponent (I := I) (M := M) g x 0 r
          (operatorFieldApplicationSlice (I := I) (M := M) g r x e W j0)
          (Module.finrank ℝ E) e (fun k : Fin 0 => k.elim0) P =
        fiberNormSqComponent (I := I) (M := M) g x 0 (r + 1) (W.toSection x)
          (Module.finrank ℝ E) e (fun k : Fin 0 => k.elim0) (Fin.cons j0 P) := by
    intro j0 P
    have hL : fiberNormSqComponent (I := I) (M := M) g x 0 r
          (operatorFieldApplicationSlice (I := I) (M := M) g r x e W j0)
          (Module.finrank ℝ E) e (fun k : Fin 0 => k.elim0) P =
        Tensor0SSpace.eval
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (r + 1) I x from W.toSection x)
            (coframeS (I := I) (M := M) g x 0 e (fun k : Fin 0 => k.elim0)))
          (Fin.cons (e j0) (fun k : Fin r => e (P k))) := by
      rw [fiberNormSqComponent_zero_eq_eval (I := I) (M := M) g x r
        (operatorFieldApplicationSlice (I := I) (M := M) g r x e W j0) e (fun k : Fin 0 => k.elim0) P]
      rw [operatorFieldApplicationSlice_apply_coframe0 (I := I) (M := M) g r x e W j0 (fun k : Fin 0 => k.elim0)]
      rw [TensorMultilinear.tensor0S_curry_apply_eval
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (r + 1) I x from W.toSection x)
          (coframeS (I := I) (M := M) g x 0 e (fun k : Fin 0 => k.elim0)))
        (e j0) (fun k : Fin r => e (P k))]
    have hR : fiberNormSqComponent (I := I) (M := M) g x 0 (r + 1) (W.toSection x)
          (Module.finrank ℝ E) e (fun k : Fin 0 => k.elim0) (Fin.cons j0 P) =
        Tensor0SSpace.eval
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (r + 1) I x from W.toSection x)
            (coframeS (I := I) (M := M) g x 0 e (fun k : Fin 0 => k.elim0)))
          (fun k => e ((Fin.cons j0 P : Fin (r + 1) → Fin (Module.finrank ℝ E)) k)) :=
      fiberNormSqComponent_zero_eq_eval (I := I) (M := M) g x (r + 1) (W.toSection x)
        e (fun k : Fin 0 => k.elim0) (Fin.cons j0 P)
    rw [hL, hR]
    congr 1
    funext k
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i, rfl⟩
    · simp only [Fin.cons_zero]
    · simp only [Fin.cons_succ]
  have hLHS : riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x
          ((operatorFieldApply (I := I) (M := M) g (r + 1) (s + 1)
            (slotExtend (I := I) (M := M) g r s Φ) W).toSection x) =
        ∑ j0 : Fin (Module.finrank ℝ E),
          riemannianFiberNormSq (I := I) (M := M) g 0 s x
            (show TensorRSSpace 0 s I x from
              (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from Φ.toSection x).comp
                (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace r I x from
                  operatorFieldApplicationSlice (I := I) (M := M) g r x e W j0)) := by
    rw [riemannianFiberNormSq_zero_eq_sum_componentSq (I := I) (M := M) g x (s + 1)
      ((operatorFieldApply (I := I) (M := M) g (r + 1) (s + 1)
        (slotExtend (I := I) (M := M) g r s Φ) W).toSection x) e bse rfl hbse horth]
    rw [sum_consEquiv]
    refine Finset.sum_congr rfl (fun j0 _ => ?_)
    rw [riemannianFiberNormSq_zero_eq_sum_componentSq (I := I) (M := M) g x s
      (show TensorRSSpace 0 s I x from
        (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from Φ.toSection x).comp
          (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace r I x from
            operatorFieldApplicationSlice (I := I) (M := M) g r x e W j0)) e bse rfl hbse horth]
    refine Finset.sum_congr rfl (fun J' _ => ?_)
    rw [hdiamond j0 J']
  have hsum : ∑ j0 : Fin (Module.finrank ℝ E),
        riemannianFiberNormSq (I := I) (M := M) g 0 r x
          (operatorFieldApplicationSlice (I := I) (M := M) g r x e W j0) =
      riemannianFiberNormSq (I := I) (M := M) g 0 (r + 1) x (W.toSection x) := by
    rw [riemannianFiberNormSq_zero_eq_sum_componentSq (I := I) (M := M) g x (r + 1) (W.toSection x)
      e bse rfl hbse horth]
    rw [sum_consEquiv]
    refine Finset.sum_congr rfl (fun j0 _ => ?_)
    rw [riemannianFiberNormSq_zero_eq_sum_componentSq (I := I) (M := M) g x r
      (operatorFieldApplicationSlice (I := I) (M := M) g r x e W j0) e bse rfl hbse horth]
    refine Finset.sum_congr rfl (fun P _ => ?_)
    rw [hVW j0 P]
  rw [hLHS]
  calc ∑ j0 : Fin (Module.finrank ℝ E),
          riemannianFiberNormSq (I := I) (M := M) g 0 s x
            (show TensorRSSpace 0 s I x from
              (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from Φ.toSection x).comp
                (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace r I x from
                  operatorFieldApplicationSlice (I := I) (M := M) g r x e W j0))
      ≤ ∑ j0 : Fin (Module.finrank ℝ E),
          riemannianFiberNormSq (I := I) (M := M) g r s x (Φ.toSection x) *
            riemannianFiberNormSq (I := I) (M := M) g 0 r x
              (operatorFieldApplicationSlice (I := I) (M := M) g r x e W j0) :=
        Finset.sum_le_sum (fun j0 _ => riemannianFiberNormSq_compRS_le_mul (I := I) (M := M)
          g 0 r s x (Φ.toSection x) (operatorFieldApplicationSlice (I := I) (M := M) g r x e W j0))
    _ = riemannianFiberNormSq (I := I) (M := M) g r s x (Φ.toSection x) *
          ∑ j0 : Fin (Module.finrank ℝ E),
            riemannianFiberNormSq (I := I) (M := M) g 0 r x
              (operatorFieldApplicationSlice (I := I) (M := M) g r x e W j0) := by
        rw [Finset.mul_sum]
    _ = riemannianFiberNormSq (I := I) (M := M) g r s x (Φ.toSection x) *
          riemannianFiberNormSq (I := I) (M := M) g 0 (r + 1) x (W.toSection x) := by
        rw [hsum]

omit [BoundarylessManifold I M] [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
private lemma riemannianFiberNormSq_iteratedCovGrad_order_congr (g : SmoothRiemannianMetric I M)
    (r s : ℕ) {n n' : ℕ} (h : n = n') (S : SmoothCcTensor g r s) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g r (s + n) x
        ((iteratedCovGrad (I := I) g r s n S).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g r (s + n') x
        ((iteratedCovGrad (I := I) g r s n' S).toSection x) := by
  subst h; rfl

omit [BoundarylessManifold I M] [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
private lemma iteratedCovGrad_zero_arg (g : SmoothRiemannianMetric I M) (r s m : ℕ) :
    iteratedCovGrad (I := I) g r s m (0 : SmoothCcTensor g r s) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [iteratedCovGrad_succ, ih, covGrad_zero]


omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E] in
private lemma one_le_operatorFieldApplicationGdiag (j : ℕ) : (1 : ℝ) ≤ diagonalGridGrowthFactor (E := E) j := by
  have hbase : (1 : ℝ) ≤ 2 * ((Module.finrank ℝ E : ℝ) + 1) := by
    have h0 : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := Nat.cast_nonneg _
    linarith
  calc (1 : ℝ) = 1 ^ j := (one_pow j).symm
    _ ≤ (2 * ((Module.finrank ℝ E : ℝ) + 1)) ^ j :=
        pow_le_pow_left₀ (by norm_num) hbase j
    _ = diagonalGridGrowthFactor (E := E) j := by rw [diagonalGridGrowthFactor]


omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E] in
private lemma operatorFieldApplicationGdiag_succ_eq (j : ℕ) :
    diagonalGridGrowthFactor (E := E) (j + 1) =
      2 * ((Module.finrank ℝ E : ℝ) + 1) * diagonalGridGrowthFactor (E := E) j := by
  rw [diagonalGridGrowthFactor, diagonalGridGrowthFactor, pow_succ]
  ring


omit [BoundarylessManifold I M] [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem operatorFieldApplicationLeibnizPsi_zero_right_eq (g : SmoothRiemannianMetric I M) (b c : ℕ)
    (Φ : SmoothCcTensor g b c) (i : ℕ) :
    operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i 0 =
      iteratedCovGrad (I := I) g b c i Φ := by
  induction i with
  | zero => rfl
  | succ i ih =>
      rw [show operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ (i + 1) 0 =
          covGrad (I := I) (M := M) g (b + 0) (c + i)
            (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i 0) from rfl]
      rw [ih]
      rfl


omit [BoundarylessManifold I M] [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma operatorFieldApplicationLeibnizPsi_succ_succ_eq (g : SmoothRiemannianMetric I M) (b c : ℕ)
    (Φ : SmoothCcTensor g b c) (i j : ℕ) :
    operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ (i + 1) (j + 1) =
      (if j + 1 < i + 1 then
          covGrad (I := I) (M := M) g (b + (j + 1)) (c + i)
            (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i (j + 1))
        else 0) +
        slotExtend (I := I) (M := M) g (b + j) (c + i)
          (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i j) := by
  rw [show operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ (i + 1) (j + 1) =
      (if j + 1 < i + 1 then
          covGrad (I := I) (M := M) g (b + (j + 1)) (c + i)
            (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i (j + 1))
        else 0) +
        castCcTensorSourceRank g (c + (i + 1)) (by omega : (b + j) + 1 = b + (j + 1))
          (castCcTensorRank g ((b + j) + 1) (by omega : (c + i) + 1 = c + (i + 1))
            (slotExtend (I := I) (M := M) g (b + j) (c + i)
              (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i j))) from rfl]
  rw [castCcTensorRank, castCcTensorSourceRank]

omit [SigmaCompactSpace M] [CompleteSpace E] in
theorem riemannianFiberNormSq_iteratedCovGrad_operatorFieldApplicationLeibnizPsi_window_le (g : SmoothRiemannianMetric I M) (b c : ℕ)
    (Φ : SmoothCcTensor g b c) :
    ∀ (i k m : ℕ), k ≤ i → ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g (b + k) ((c + i) + m) x
          ((iteratedCovGrad (I := I) g (b + k) (c + i) m
            (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i k)).toSection x) ≤
        diagonalGridGrowthFactor (E := E) i *
          riemannianFiberNormSq (I := I) (M := M) g b (c + ((i - k) + m)) x
            ((iteratedCovGrad (I := I) g b c ((i - k) + m) Φ).toSection x) := by
  intro i
  induction i with
  | zero =>
      intro k m hk x
      obtain rfl : k = 0 := Nat.le_zero.mp hk
      rw [riemannianFiberNormSq_iteratedCovGrad_order_congr (I := I) (M := M) g b c
        (show (0 - 0) + m = m from by omega) Φ x]
      rw [show diagonalGridGrowthFactor (E := E) 0 = (1 : ℝ) from by rw
                                                                       [diagonalGridGrowthFactor,
        pow_zero], one_mul]
      exact le_of_eq rfl
  | succ i ih =>
      intro k m hk x
      cases k with
      | zero =>
          rw [operatorFieldApplicationLeibnizPsi_zero_right_eq (I := I) (M := M) g b c Φ (i + 1)]
          rw [riemannianFiberNormSq_iteratedCovGrad_order_congr (I := I) (M := M) g b c
            (show ((i + 1) - 0) + m = (i + 1) + m from by omega) Φ x]
          have hcomp : riemannianFiberNormSq (I := I) (M := M) g (b + 0) ((c + (i + 1)) + m) x
              ((iteratedCovGrad (I := I) g (b + 0) (c + (i + 1)) m
                (iteratedCovGrad (I := I) g b c (i + 1) Φ)).toSection x) =
              riemannianFiberNormSq (I := I) (M := M) g b (c + ((i + 1) + m)) x
                ((iteratedCovGrad (I := I) g b c ((i + 1) + m) Φ).toSection x) :=
            riemannianFiberNormSq_iteratedCovGrad_comp (I := I) (M := M) g b c (i + 1) m Φ x
          rw [hcomp]
          exact le_mul_of_one_le_left
            (riemannianFiberNormSq_nonneg (I := I) (M := M) g b (c + ((i + 1) + m)) x _)
            (one_le_operatorFieldApplicationGdiag (E := E) (i + 1))
      | succ j =>
          have hji : j ≤ i := by omega
          rw [operatorFieldApplicationLeibnizPsi_succ_succ_eq (I := I) (M := M) g b c Φ i j]
          set Aif := (if j + 1 < i + 1 then
              covGrad (I := I) (M := M) g (b + (j + 1)) (c + i)
                (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i (j + 1))
            else 0) with hAif_def
          set Bse := slotExtend (I := I) (M := M) g (b + j) (c + i)
            (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i j) with hBse_def
          rw [iteratedCovGrad_add (I := I) g (b + (j + 1)) (c + (i + 1)) m Aif Bse]
          rw [show ((iteratedCovGrad (I := I) g (b + (j + 1)) (c + (i + 1)) m Aif +
                iteratedCovGrad (I := I) g (b + (j + 1)) (c + (i + 1)) m Bse).toSection x) =
              (iteratedCovGrad (I := I) g (b + (j + 1)) (c + (i + 1)) m Aif).toSection x +
                (iteratedCovGrad (I := I) g (b + (j + 1)) (c + (i + 1)) m Bse).toSection x from by
            rw [SmoothCcTensor.toSection_add]; rfl]
          refine le_trans (riemannianFiberNormSq_add_le (I := I) (M := M) g (b + (j + 1))
            ((c + (i + 1)) + m) x _ _) ?_
          set R := riemannianFiberNormSq (I := I) (M := M) g b
            (c + (((i + 1) - (j + 1)) + m)) x
            ((iteratedCovGrad (I := I) g b c (((i + 1) - (j + 1)) + m) Φ).toSection x) with hR_def
          have hR_nn : 0 ≤ R := riemannianFiberNormSq_nonneg (I := I) (M := M) g b _ x _
          have hG_nn : (0 : ℝ) ≤ diagonalGridGrowthFactor (E := E) i := operatorFieldApplicationGdiag_nonneg (E := E) i
          have hB : riemannianFiberNormSq (I := I) (M := M) g (b + (j + 1))
              ((c + (i + 1)) + m) x
              ((iteratedCovGrad (I := I) g (b + (j + 1)) (c + (i + 1)) m Bse).toSection x) ≤
              (Module.finrank ℝ E : ℝ) * (diagonalGridGrowthFactor (E := E) i * R) := by
            refine le_trans
              (riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g (b + j) (c + i)
                (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i j) m x)
              (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
            have hbound := ih j m hji x
            rw [riemannianFiberNormSq_iteratedCovGrad_order_congr (I := I) (M := M) g b c
              (show (i - j) + m = ((i + 1) - (j + 1)) + m from by omega) Φ x] at hbound
            exact hbound
          have hA : riemannianFiberNormSq (I := I) (M := M) g (b + (j + 1))
              ((c + (i + 1)) + m) x
              ((iteratedCovGrad (I := I) g (b + (j + 1)) (c + (i + 1)) m Aif).toSection x) ≤
              diagonalGridGrowthFactor (E := E) i * R := by
            rcases lt_or_ge (j + 1) (i + 1) with hlt | hge
            · rw [hAif_def, ite_eq_left hlt]
              have hcomp : riemannianFiberNormSq (I := I) (M := M) g (b + (j + 1))
                  ((c + (i + 1)) + m) x
                  ((iteratedCovGrad (I := I) g (b + (j + 1)) (c + (i + 1)) m
                    (covGrad (I := I) (M := M) g (b + (j + 1)) (c + i)
                      (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i (j + 1)))).toSection x) =
                  riemannianFiberNormSq (I := I) (M := M) g (b + (j + 1))
                    ((c + i) + (1 + m)) x
                    ((iteratedCovGrad (I := I) g (b + (j + 1)) (c + i) (1 + m)
                      (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i (j + 1))).toSection x) :=
                riemannianFiberNormSq_iteratedCovGrad_comp (I := I) (M := M) g (b + (j + 1)) (c + i)
                  1 m
                  (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i (j + 1)) x
              rw [hcomp]
              have hbound := ih (j + 1) (1 + m) (by omega : j + 1 ≤ i) x
              rw [riemannianFiberNormSq_iteratedCovGrad_order_congr (I := I) (M := M) g b c
                (show (i - (j + 1)) + (1 + m) = ((i + 1) - (j + 1)) + m from by omega) Φ x]
                at hbound
              exact hbound
            · have hji' : j = i := by omega
              subst hji'
              rw [hAif_def, ite_eq_right (by omega : ¬ (j + 1 < j + 1))]
              rw [iteratedCovGrad_zero_arg (I := I) (M := M) g (b + (j + 1)) (c + (j + 1)) m]
              rw [show ((0 : SmoothCcTensor g (b + (j + 1)) (c + (j + 1) + m)).toSection x :
                  TensorRSSpace (b + (j + 1)) (c + (j + 1) + m) I x) = 0 from by
                rw [SmoothCcTensor.toSection_zero]; rfl]
              rw [riemannianFiberNormSq_zero (I := I) (M := M) g (b + (j + 1))
                (c + (j + 1) + m) x]
              exact mul_nonneg hG_nn hR_nn
          rw [operatorFieldApplicationGdiag_succ_eq (E := E) i]
          nlinarith only [hA, hB, hR_nn, hG_nn,
            mul_le_mul_of_nonneg_left hA (by norm_num : (0 : ℝ) ≤ 2),
            mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℝ) ≤ 2)]


omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem iteratedCovGrad_operatorFieldApplication_eq_coeffCorner_add_lower (g : SmoothRiemannianMetric I M)
    (b s : ℕ) (Φ : SmoothCcTensor g b s) (W : SmoothCcTensor g 0 b) (i : ℕ) :
    iteratedCovGrad (I := I) g 0 s i (operatorFieldApply (I := I) (M := M) g b s Φ W) =
      operatorFieldApply (I := I) (M := M) g b (s + i) (iteratedCovGrad (I := I) g b s i Φ) W +
        ∑ k ∈ Finset.range i,
          ccOperatorFieldComp (I := I) (M := M) g 0 (b + (k + 1)) (s + i)
            (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b s Φ i (k + 1))
            (iteratedCovGrad (I := I) g 0 b (k + 1) W) := by
  rw [iteratedCovGrad_operatorFieldApply_eq (I := I) (M := M) g b s Φ W i]
  rw [Finset.sum_range_succ' (fun k =>
    ccOperatorFieldComp (I := I) (M := M) g 0 (b + k) (s + i)
      (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b s Φ i k)
      (iteratedCovGrad (I := I) g 0 b k W)) i]
  have hf0 : ccOperatorFieldComp (I := I) (M := M) g 0 (b + 0) (s + i)
      (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b s Φ i 0)
      (iteratedCovGrad (I := I) g 0 b 0 W) =
      operatorFieldApply (I := I) (M := M) g b (s + i) (iteratedCovGrad (I := I) g b s i Φ) W := by
    rw [operatorFieldApplicationLeibnizPsi_zero_right_eq (I := I) (M := M) g b s Φ i]
    exact operatorFieldComposition_zero_eq_operatorFieldApply (I := I) (M := M) g b (s + i)
      (iteratedCovGrad (I := I) g b s i Φ) W
  rw [hf0]
  exact add_comm _ _


omit [SigmaCompactSpace M] [CompleteSpace E] in
theorem riemannianFiberNormSq_iteratedCovGrad_operatorFieldApplication_coeffLower_le (g : SmoothRiemannianMetric I M)
    (b s : ℕ) (Φ : SmoothCcTensor g b s) (W : SmoothCcTensor g 0 b) (i : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g 0 (s + i) x
        ((∑ k ∈ Finset.range i,
          ccOperatorFieldComp (I := I) (M := M) g 0 (b + (k + 1)) (s + i)
            (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b s Φ i (k + 1))
            (iteratedCovGrad (I := I) g 0 b (k + 1) W)).toSection x) ≤
      (i : ℝ) * diagonalGridGrowthFactor (E := E) i *
        ∑ k ∈ Finset.range i,
          riemannianFiberNormSq (I := I) (M := M) g b (s + (i - (k + 1))) x
              ((iteratedCovGrad (I := I) g b s (i - (k + 1)) Φ).toSection x) *
            riemannianFiberNormSq (I := I) (M := M) g 0 (b + (k + 1)) x
              ((iteratedCovGrad (I := I) g 0 b (k + 1) W).toSection x) := by
  rw [SmoothCcTensor.toSection_sum_apply]
  refine le_trans (riemannianFiberNormSq_sum_le_card_mul (I := I) (M := M) g 0 (s + i) x
    (Finset.range i) (fun k =>
      (ccOperatorFieldComp (I := I) (M := M) g 0 (b + (k + 1)) (s + i)
        (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b s Φ i (k + 1))
        (iteratedCovGrad (I := I) g 0 b (k + 1) W)).toSection x)) ?_
  rw [Finset.card_range, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg i)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun k hk => ?_)
  have hk_le : k + 1 ≤ i := by
    simp only [Finset.mem_range] at hk
    omega
  rw [operatorFieldComposition_toSection (I := I) (M := M) g 0 (b + (k + 1)) (s + i)
    (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b s Φ i (k + 1))
    (iteratedCovGrad (I := I) g 0 b (k + 1) W) x]
  refine le_trans (riemannianFiberNormSq_compRS_le_mul (I := I) (M := M) g 0 (b + (k + 1))
    (s + i) x _ _) ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_
    (riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 (b + (k + 1)) x _)
  exact riemannianFiberNormSq_iteratedCovGrad_operatorFieldApplicationLeibnizPsi_window_le (I := I) (M := M) g b s Φ i (k + 1) 0 hk_le x


omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem iteratedCovGrad_operatorFieldComposition_eq_argCorner_add_lower (g : SmoothRiemannianMetric I M)
    (p a b : ℕ) (Θ : SmoothCcTensor g a b) (X : SmoothCcTensor g p a) (i : ℕ) :
    iteratedCovGrad (I := I) g p b i (ccOperatorFieldComp (I := I) (M := M) g p a b Θ X) =
      ccOperatorFieldComp (I := I) (M := M) g p (a + i) (b + i)
          (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g a b Θ i i)
          (iteratedCovGrad (I := I) g p a i X) +
        ∑ k ∈ Finset.range i,
          ccOperatorFieldComp (I := I) (M := M) g p (a + k) (b + i)
            (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g a b Θ i k)
            (iteratedCovGrad (I := I) g p a k X) := by
  rw [iteratedCovGrad_operatorFieldComposition_eq (I := I) (M := M) g p a b Θ X i]
  rw [Finset.sum_range_succ]
  exact add_comm _ _


omit [SigmaCompactSpace M] [CompleteSpace E] in
theorem riemannianFiberNormSq_operatorFieldComposition_argLower_le (g : SmoothRiemannianMetric I M)
    (p a b : ℕ) (Θ : SmoothCcTensor g a b) (X : SmoothCcTensor g p a) (i : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g p (b + i) x
        ((∑ k ∈ Finset.range i,
          ccOperatorFieldComp (I := I) (M := M) g p (a + k) (b + i)
            (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g a b Θ i k)
            (iteratedCovGrad (I := I) g p a k X)).toSection x) ≤
      (i : ℝ) * diagonalGridGrowthFactor (E := E) i *
        ∑ k ∈ Finset.range i,
          riemannianFiberNormSq (I := I) (M := M) g a (b + (i - k)) x
              ((iteratedCovGrad (I := I) g a b (i - k) Θ).toSection x) *
            riemannianFiberNormSq (I := I) (M := M) g p (a + k) x
              ((iteratedCovGrad (I := I) g p a k X).toSection x) := by
  rw [SmoothCcTensor.toSection_sum_apply]
  refine le_trans (riemannianFiberNormSq_sum_le_card_mul (I := I) (M := M) g p (b + i) x
    (Finset.range i) (fun k =>
      (ccOperatorFieldComp (I := I) (M := M) g p (a + k) (b + i)
        (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g a b Θ i k)
        (iteratedCovGrad (I := I) g p a k X)).toSection x)) ?_
  rw [Finset.card_range, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg i)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun k hk => ?_)
  have hk_le : k ≤ i := by
    simp only [Finset.mem_range] at hk
    omega
  rw [operatorFieldComposition_toSection (I := I) (M := M) g p (a + k) (b + i)
    (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g a b Θ i k)
    (iteratedCovGrad (I := I) g p a k X) x]
  refine le_trans (riemannianFiberNormSq_compRS_le_mul (I := I) (M := M) g p (a + k)
    (b + i) x _ _) ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_
    (riemannianFiberNormSq_nonneg (I := I) (M := M) g p (a + k) x _)
  have hbound := riemannianFiberNormSq_iteratedCovGrad_operatorFieldApplicationLeibnizPsi_window_le (I := I) (M := M) g a b Θ i k 0
    hk_le x
  rw [riemannianFiberNormSq_iteratedCovGrad_order_congr (I := I) (M := M) g a b
    (show (i - k) + 0 = i - k from by omega) Θ x] at hbound
  exact hbound

private def slotExtendIterFib (g : SmoothRiemannianMetric I M) (b c : ℕ) (x : M)
    (A : Tensor0SSpace b I x →L[ℝ] Tensor0SSpace c I x) :
    ∀ w : ℕ, Tensor0SSpace (b + w) I x →L[ℝ] Tensor0SSpace (c + w) I x
  | 0 => A
  | (w + 1) => slotExtendPointwise (I := I) (M := M) (b + w) (c + w) x
      (slotExtendIterFib g b c x A w)


omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [CompleteSpace E] in
private lemma fiberNormSqComponent_comp_eq
    (g : SmoothRiemannianMetric I M) (p a c : ℕ) (x : M)
    (Φx : TensorRSSpace a c I x) (Wx : TensorRSSpace p a I x)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (bse : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (hbse : ∀ i : Fin n, bse i = e i)
    (horth : ∀ i j : Fin n, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0)
    (K : Fin p → Fin n) (J : Fin c → Fin n) :
    fiberNormSqComponent (I := I) (M := M) g x p c
        (show TensorRSSpace p c I x from
          (show Tensor0SSpace a I x →L[ℝ] Tensor0SSpace c I x from Φx).comp
            (show Tensor0SSpace p I x →L[ℝ] Tensor0SSpace a I x from Wx)) n e K J =
      ∑ P : Fin a → Fin n,
        fiberNormSqComponent (I := I) (M := M) g x p a Wx n e K P *
          fiberNormSqComponent (I := I) (M := M) g x a c Φx n e P J := by
  classical
  change (show Tensor0SSpace a I x →L[ℝ] Tensor0SSpace c I x from Φx)
      ((show Tensor0SSpace p I x →L[ℝ] Tensor0SSpace a I x from Wx)
        ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin p) ℝ).compContinuousLinearMap
          (fun k => g.inner x (e (K k)))))
      (fun k => e (J k)) = _
  set wval : Tensor0SSpace a I x :=
    (show Tensor0SSpace p I x →L[ℝ] Tensor0SSpace a I x from Wx)
      ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin p) ℝ).compContinuousLinearMap
        (fun k => g.inner x (e (K k)))) with hwval
  have hexp := tensorS_coframe_expansion (I := I) (M := M) g x a e bse hbse horth wval
  conv_lhs => rw [hexp]
  rw [map_sum]
  rw [show (∑ P : Fin a → Fin n,
        (show Tensor0SSpace a I x →L[ℝ] Tensor0SSpace c I x from Φx)
          ((wval (fun k : Fin a => e (P k))) • coframeS (I := I) (M := M) g x a e P)) =
      ∑ P : Fin a → Fin n, (wval (fun k : Fin a => e (P k))) •
        (show Tensor0SSpace a I x →L[ℝ] Tensor0SSpace c I x from Φx)
          (coframeS (I := I) (M := M) g x a e P) from by
    refine Finset.sum_congr rfl (fun P _ => ?_); rw [map_smul]]
  rw [show ((∑ P : Fin a → Fin n, (wval (fun k : Fin a => e (P k))) •
        (show Tensor0SSpace a I x →L[ℝ] Tensor0SSpace c I x from Φx)
          (coframeS (I := I) (M := M) g x a e P)) (fun k => e (J k)) : ℝ) =
      Tensor0SSpace.eval (∑ P : Fin a → Fin n, (wval (fun k : Fin a => e (P k))) •
        (show Tensor0SSpace a I x →L[ℝ] Tensor0SSpace c I x from Φx)
          (coframeS (I := I) (M := M) g x a e P)) (fun k => e (J k)) from rfl]
  rw [Tensor0SSpace.eval_sum]
  refine Finset.sum_congr rfl (fun P _ => ?_)
  rw [Tensor0SSpace.eval_smul]
  have hΦcomp : Tensor0SSpace.eval
      ((show Tensor0SSpace a I x →L[ℝ] Tensor0SSpace c I x from Φx)
        (coframeS (I := I) (M := M) g x a e P)) (fun k => e (J k)) =
      fiberNormSqComponent (I := I) (M := M) g x a c Φx n e P J := rfl
  rw [hΦcomp]
  have hwcomp : wval (fun k : Fin a => e (P k)) =
      fiberNormSqComponent (I := I) (M := M) g x p a Wx n e K P := rfl
  rw [hwcomp, smul_eq_mul]


omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] [CompleteSpace E] in
private lemma sum_sq_component_slotExtendIterFib_le (g : SmoothRiemannianMetric I M) (x : M)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (horth : ∀ i j : Fin n, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0) :
    ∀ (w b c : ℕ) (A : Tensor0SSpace b I x →L[ℝ] Tensor0SSpace c I x)
      (V : (Fin (b + w) → Fin n) → ℝ),
      ∑ J : Fin (c + w) → Fin n,
          (∑ P : Fin (b + w) → Fin n,
            V P * fiberNormSqComponent (I := I) (M := M) g x (b + w) (c + w)
              (show TensorRSSpace (b + w) (c + w) I x from
                slotExtendIterFib (I := I) (M := M) g b c x A w) n e P J) ^ 2 ≤
        (∑ P : Fin (b + w) → Fin n, (V P) ^ 2) *
          ∑ Q : Fin b → Fin n, ∑ L : Fin c → Fin n,
            (fiberNormSqComponent (I := I) (M := M) g x b c
              (show TensorRSSpace b c I x from A) n e Q L) ^ 2 := by
  intro w
  induction w with
  | zero =>
      intro b c A V
      refine le_trans (Finset.sum_le_sum (fun J (_ : J ∈ Finset.univ) =>
        Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) Finset.univ
          (fun P : Fin (b + 0) → Fin n => V P)
          (fun P : Fin (b + 0) → Fin n =>
            fiberNormSqComponent (I := I) (M := M) g x (b + 0) (c + 0)
              (show TensorRSSpace (b + 0) (c + 0) I x from
                slotExtendIterFib (I := I) (M := M) g b c x A 0) n e P J))) ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (le_of_eq ?_)
        (Finset.sum_nonneg (fun P _ => sq_nonneg _))
      rw [Finset.sum_comm]
      rfl
  | succ w ihw =>
      intro b c A V
      set cw : (Fin (b + w) → Fin n) → (Fin (c + w) → Fin n) → ℝ := fun P J =>
        fiberNormSqComponent (I := I) (M := M) g x (b + w) (c + w)
          (show TensorRSSpace (b + w) (c + w) I x from
            slotExtendIterFib (I := I) (M := M) g b c x A w) n e P J with hcw_def
      have hpeel : ∀ (P : Fin (b + (w + 1)) → Fin n) (J : Fin (c + (w + 1)) → Fin n),
          fiberNormSqComponent (I := I) (M := M) g x (b + (w + 1)) (c + (w + 1))
              (show TensorRSSpace (b + (w + 1)) (c + (w + 1)) I x from
                slotExtendIterFib (I := I) (M := M) g b c x A (w + 1)) n e P J =
            (if J 0 = P 0 then (1 : ℝ) else 0) *
              cw (fun k => P (Fin.succ k)) (fun k => J (Fin.succ k)) := fun P J =>
        fiberNormSqComponent_slotExtendFib_eq (I := I) (M := M) g (b + w) (c + w) x
          (slotExtendIterFib (I := I) (M := M) g b c x A w) e horth P J
      have hstep : ∀ J : Fin (c + (w + 1)) → Fin n,
          (∑ P : Fin (b + (w + 1)) → Fin n,
            V P * fiberNormSqComponent (I := I) (M := M) g x (b + (w + 1)) (c + (w + 1))
              (show TensorRSSpace (b + (w + 1)) (c + (w + 1)) I x from
                slotExtendIterFib (I := I) (M := M) g b c x A (w + 1)) n e P J) =
          ∑ P' : Fin (b + w) → Fin n,
            V (Fin.cons (J 0) P') * cw P' (fun k => J (Fin.succ k)) := by
        intro J
        calc (∑ P : Fin (b + (w + 1)) → Fin n,
              V P * fiberNormSqComponent (I := I) (M := M) g x (b + (w + 1)) (c + (w + 1))
                (show TensorRSSpace (b + (w + 1)) (c + (w + 1)) I x from
                  slotExtendIterFib (I := I) (M := M) g b c x A (w + 1)) n e P J)
            = ∑ P : Fin (b + (w + 1)) → Fin n,
                V P * ((if J 0 = P 0 then (1 : ℝ) else 0) *
                  cw (fun k => P (Fin.succ k)) (fun k => J (Fin.succ k))) :=
              Finset.sum_congr rfl (fun P _ => by rw [hpeel P J])
          _ = ∑ pr : Fin n × (Fin (b + w) → Fin n),
                V (Fin.cons pr.1 pr.2) * ((if J 0 = pr.1 then (1 : ℝ) else 0) *
                  cw pr.2 (fun k => J (Fin.succ k))) :=
              (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (b + w + 1) => Fin n))
                (fun pr : Fin n × (Fin (b + w) → Fin n) =>
                  V (Fin.cons pr.1 pr.2) * ((if J 0 = pr.1 then (1 : ℝ) else 0) *
                    cw pr.2 (fun k => J (Fin.succ k))))
                (fun P => V P * ((if J 0 = P 0 then (1 : ℝ) else 0) *
                  cw (fun k => P (Fin.succ k)) (fun k => J (Fin.succ k))))
                (fun pr => by simp [Fin.consEquiv])).symm
          _ = ∑ p₀ : Fin n, ∑ P' : Fin (b + w) → Fin n,
                V (Fin.cons p₀ P') * ((if J 0 = p₀ then (1 : ℝ) else 0) *
                  cw P' (fun k => J (Fin.succ k))) := Fintype.sum_prod_type _
          _ = ∑ P' : Fin (b + w) → Fin n, ∑ p₀ : Fin n,
                V (Fin.cons p₀ P') * ((if J 0 = p₀ then (1 : ℝ) else 0) *
                  cw P' (fun k => J (Fin.succ k))) := Finset.sum_comm
          _ = ∑ P' : Fin (b + w) → Fin n,
                V (Fin.cons (J 0) P') * cw P' (fun k => J (Fin.succ k)) := by
              refine Finset.sum_congr rfl (fun P' _ => ?_)
              simp only [mul_ite, ite_mul, one_mul, zero_mul, mul_zero]
              rw [Finset.sum_ite_eq Finset.univ (J 0) (fun p₀ =>
                V (Fin.cons p₀ P') * cw P' (fun k => J (Fin.succ k)))]
              rw [ite_eq_left (Finset.mem_univ (J 0))]
      calc (∑ J : Fin (c + (w + 1)) → Fin n,
            (∑ P : Fin (b + (w + 1)) → Fin n,
              V P * fiberNormSqComponent (I := I) (M := M) g x (b + (w + 1)) (c + (w + 1))
                (show TensorRSSpace (b + (w + 1)) (c + (w + 1)) I x from
                  slotExtendIterFib (I := I) (M := M) g b c x A (w + 1)) n e P J) ^ 2)
          = ∑ J : Fin (c + (w + 1)) → Fin n,
              (∑ P' : Fin (b + w) → Fin n,
                V (Fin.cons (J 0) P') * cw P' (fun k => J (Fin.succ k))) ^ 2 :=
            Finset.sum_congr rfl (fun J _ => by rw [hstep J])
        _ = ∑ pr : Fin n × (Fin (c + w) → Fin n),
              (∑ P' : Fin (b + w) → Fin n,
                V (Fin.cons pr.1 P') * cw P' pr.2) ^ 2 :=
            (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (c + w + 1) => Fin n))
              (fun pr : Fin n × (Fin (c + w) → Fin n) =>
                (∑ P' : Fin (b + w) → Fin n, V (Fin.cons pr.1 P') * cw P' pr.2) ^ 2)
              (fun J => (∑ P' : Fin (b + w) → Fin n,
                V (Fin.cons (J 0) P') * cw P' (fun k => J (Fin.succ k))) ^ 2)
              (fun pr => by simp [Fin.consEquiv])).symm
        _ = ∑ j₀ : Fin n, ∑ J' : Fin (c + w) → Fin n,
              (∑ P' : Fin (b + w) → Fin n,
                V (Fin.cons j₀ P') * cw P' J') ^ 2 := Fintype.sum_prod_type _
        _ ≤ ∑ j₀ : Fin n,
              ((∑ P' : Fin (b + w) → Fin n, (V (Fin.cons j₀ P')) ^ 2) *
                ∑ Q : Fin b → Fin n, ∑ L : Fin c → Fin n,
                  (fiberNormSqComponent (I := I) (M := M) g x b c
                    (show TensorRSSpace b c I x from A) n e Q L) ^ 2) :=
            Finset.sum_le_sum (fun j₀ _ => ihw b c A (fun P' => V (Fin.cons j₀ P')))
        _ = (∑ j₀ : Fin n, ∑ P' : Fin (b + w) → Fin n, (V (Fin.cons j₀ P')) ^ 2) *
              ∑ Q : Fin b → Fin n, ∑ L : Fin c → Fin n,
                (fiberNormSqComponent (I := I) (M := M) g x b c
                  (show TensorRSSpace b c I x from A) n e Q L) ^ 2 :=
            (Finset.sum_mul _ _ _).symm
        _ = (∑ P : Fin (b + (w + 1)) → Fin n, (V P) ^ 2) *
              ∑ Q : Fin b → Fin n, ∑ L : Fin c → Fin n,
                (fiberNormSqComponent (I := I) (M := M) g x b c
                  (show TensorRSSpace b c I x from A) n e Q L) ^ 2 := by
            refine congrArg (fun t : ℝ => t *
              ∑ Q : Fin b → Fin n, ∑ L : Fin c → Fin n,
                (fiberNormSqComponent (I := I) (M := M) g x b c
                  (show TensorRSSpace b c I x from A) n e Q L) ^ 2) ?_
            exact Eq.trans (Fintype.sum_prod_type
                (fun pr : Fin n × (Fin (b + w) → Fin n) => (V (Fin.cons pr.1 pr.2)) ^ 2)).symm
              (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (b + w + 1) => Fin n))
                (fun pr : Fin n × (Fin (b + w) → Fin n) => (V (Fin.cons pr.1 pr.2)) ^ 2)
                (fun P => (V P) ^ 2)
                (fun pr => by simp [Fin.consEquiv]))


omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
    [CompleteSpace E] in
private theorem riemannianFiberNormSq_comp_slotExtendIterFib_le (g : SmoothRiemannianMetric I M) (x : M)
    (w p b c : ℕ) (A : Tensor0SSpace b I x →L[ℝ] Tensor0SSpace c I x)
    (U : Tensor0SSpace p I x →L[ℝ] Tensor0SSpace (b + w) I x) :
    riemannianFiberNormSq (I := I) (M := M) g p (c + w) x
        (show TensorRSSpace p (c + w) I x from
          (slotExtendIterFib (I := I) (M := M) g b c x A w).comp U) ≤
      riemannianFiberNormSq (I := I) (M := M) g b c x (show TensorRSSpace b c I x from A) *
        riemannianFiberNormSq (I := I) (M := M) g p (b + w) x
          (show TensorRSSpace p (b + w) I x from U) := by
  classical
  obtain ⟨e, bse, hbse, horth⟩ := exists_orthoFrame_basis (I := I) (M := M) g x
  rw [riemannianFiberNormSq_eq_sum_componentSq_of_basis (I := I) (M := M) g p (c + w) x _ e bse rfl
    hbse horth]
  rw [riemannianFiberNormSq_eq_sum_componentSq_of_basis (I := I) (M := M) g b c x _ e bse rfl hbse
    horth]
  rw [riemannianFiberNormSq_eq_sum_componentSq_of_basis (I := I) (M := M) g p (b + w) x _ e bse rfl
    hbse horth]
  have hcomp : ∀ (K : Fin p → Fin (Module.finrank ℝ E))
      (J : Fin (c + w) → Fin (Module.finrank ℝ E)),
      fiberNormSqComponent (I := I) (M := M) g x p (c + w)
          (show TensorRSSpace p (c + w) I x from
            (slotExtendIterFib (I := I) (M := M) g b c x A w).comp U)
          (Module.finrank ℝ E) e K J =
        ∑ P : Fin (b + w) → Fin (Module.finrank ℝ E),
          fiberNormSqComponent (I := I) (M := M) g x p (b + w)
            (show TensorRSSpace p (b + w) I x from U) (Module.finrank ℝ E) e K P *
            fiberNormSqComponent (I := I) (M := M) g x (b + w) (c + w)
              (show TensorRSSpace (b + w) (c + w) I x from
                slotExtendIterFib (I := I) (M := M) g b c x A w)
              (Module.finrank ℝ E) e P J :=
    fun K J => fiberNormSqComponent_comp_eq (I := I) (M := M) g p (b + w) (c + w) x
      (show TensorRSSpace (b + w) (c + w) I x from
        slotExtendIterFib (I := I) (M := M) g b c x A w)
      (show TensorRSSpace p (b + w) I x from U) e bse hbse horth K J
  rw [Finset.sum_congr rfl (fun K (_ : K ∈ Finset.univ) =>
    Finset.sum_congr rfl (fun J (_ : J ∈ Finset.univ) => by rw [hcomp K J]))]
  refine le_trans (Finset.sum_le_sum (fun K (_ : K ∈ Finset.univ) =>
    sum_sq_component_slotExtendIterFib_le (I := I) (M := M) g x e horth w b c A
      (fun P => fiberNormSqComponent (I := I) (M := M) g x p (b + w)
        (show TensorRSSpace p (b + w) I x from U) (Module.finrank ℝ E) e K P))) ?_
  rw [← Finset.sum_mul]
  rw [mul_comm]


omit [BoundarylessManifold I M] [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma operatorFieldApplicationLeibnizPsi_diag_toSection (g : SmoothRiemannianMetric I M) (b c : ℕ)
    (Φ : SmoothCcTensor g b c) (i : ℕ) (x : M) :
    ((operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i i).toSection x :
        Tensor0SSpace (b + i) I x →L[ℝ] Tensor0SSpace (c + i) I x) =
      slotExtendIterFib (I := I) (M := M) g b c x
        (show Tensor0SSpace b I x →L[ℝ] Tensor0SSpace c I x from Φ.toSection x) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
      have hdiag : operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ (i + 1) (i + 1) =
          slotExtend (I := I) (M := M) g (b + i) (c + i)
            (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i i) := by
        rw [operatorFieldApplicationLeibnizPsi_succ_succ_eq (I := I) (M := M) g b c Φ i i]
        rw [ite_eq_right (by omega : ¬ (i + 1 < i + 1)), zero_add]
      rw [hdiag]
      rw [show (slotExtendIterFib (I := I) (M := M) g b c x
            (show Tensor0SSpace b I x →L[ℝ] Tensor0SSpace c I x from Φ.toSection x) (i + 1)) =
          slotExtendPointwise (I := I) (M := M) (b + i) (c + i) x
            (slotExtendIterFib (I := I) (M := M) g b c x
              (show Tensor0SSpace b I x →L[ℝ] Tensor0SSpace c I x from Φ.toSection x) i)
          from rfl]
      rw [← ih]
      rfl

omit [BoundarylessManifold I M] [CompleteSpace E] [SigmaCompactSpace M] in
theorem riemannianFiberNormSq_operatorFieldComposition_operatorFieldApplicationLeibnizPsi_diag_le (g : SmoothRiemannianMetric I M)
    (p b c : ℕ) (Φ : SmoothCcTensor g b c) (i : ℕ)
    (U : SmoothCcTensor g p (b + i)) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g p (c + i) x
        ((ccOperatorFieldComp (I := I) (M := M) g p (b + i) (c + i)
          (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i i) U).toSection x) ≤
      riemannianFiberNormSq (I := I) (M := M) g b c x (Φ.toSection x) *
        riemannianFiberNormSq (I := I) (M := M) g p (b + i) x (U.toSection x) := by
  rw [operatorFieldComposition_toSection (I := I) (M := M) g p (b + i) (c + i)
    (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i i) U x]
  rw [show (show Tensor0SSpace (b + i) I x →L[ℝ] Tensor0SSpace (c + i) I x from
        (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i i).toSection x) =
      slotExtendIterFib (I := I) (M := M) g b c x
        (show Tensor0SSpace b I x →L[ℝ] Tensor0SSpace c I x from Φ.toSection x) i from
    operatorFieldApplicationLeibnizPsi_diag_toSection (I := I) (M := M) g b c Φ i x]
  exact riemannianFiberNormSq_comp_slotExtendIterFib_le (I := I) (M := M) g x i p b c
    (show Tensor0SSpace b I x →L[ℝ] Tensor0SSpace c I x from Φ.toSection x)
    (show Tensor0SSpace p I x →L[ℝ] Tensor0SSpace (b + i) I x from U.toSection x)

omit [SigmaCompactSpace M] [CompleteSpace E] in
theorem riemannianFiberNormSq_iteratedCovGrad_operatorFieldComposition_diagonalProductGrid_rankLeft_le
    (g : SmoothRiemannianMetric I M) :
    ∀ (j p a b : ℕ) (Φ : SmoothCcTensor g a b) (W : SmoothCcTensor g p a) (x : M),
      riemannianFiberNormSq (I := I) (M := M) g p (b + j) x
          ((iteratedCovGrad (I := I) g p b j
            (ccOperatorFieldComp (I := I) (M := M) g p a b Φ W)).toSection x) ≤
        diagonalGridGrowthFactor (E := E) j *
          ∑ i ∈ Finset.range (j + 1),
            riemannianFiberNormSq (I := I) (M := M) g a (b + i) x
                ((iteratedCovGrad (I := I) g a b i Φ).toSection x) *
              ∑ l ∈ Finset.range (j + 1 - i),
                riemannianFiberNormSq (I := I) (M := M) g p (a + l) x
                  ((iteratedCovGrad (I := I) g p a l W).toSection x) := by
  intro j
  induction j with
  | zero =>
      intro p a b Φ W x
      rw [iteratedCovGrad_zero, diagonalGridGrowthFactor, pow_zero, one_mul]
      rw [Finset.sum_range_one, Finset.sum_range_one, iteratedCovGrad_zero, iteratedCovGrad_zero]
      simp only [Nat.add_zero]
      rw [operatorFieldComposition_toSection (I := I) (M := M) g p a b Φ W x]
      have h := riemannianFiberNormSq_compRS_le_mul (I := I) (M := M) g p a b x
        (show TensorRSSpace a b I x from Φ.toSection x)
        (show TensorRSSpace p a I x from W.toSection x)
      simpa using h
  | succ j ih =>
      intro p a b Φ W x
      classical
      rw [← riemannianFiberNormSq_iteratedCovGrad_covGrad_comm_rs (I := I) (M := M) g p b j
        (ccOperatorFieldComp (I := I) (M := M) g p a b Φ W) x]
      rw [covGrad_operatorFieldComposition_eq (I := I) (M := M) g p a b Φ W]
      rw [iteratedCovGrad_add]
      refine le_trans (riemannianFiberNormSq_add_le (I := I) (M := M) g p ((b + 1) + j) x
        ((iteratedCovGrad (I := I) g p (b + 1) j
          (ccOperatorFieldComp (I := I) (M := M) g p a (b + 1)
            (covGrad (I := I) (M := M) g a b Φ) W)).toSection x)
        ((iteratedCovGrad (I := I) g p (b + 1) j
          (ccOperatorFieldComp (I := I) (M := M) g p (a + 1) (b + 1)
            (slotExtend (I := I) (M := M) g a b Φ)
            (covGrad (I := I) (M := M) g p a W))).toSection x)) ?_
      set cΦ : ℕ → ℝ := fun i => riemannianFiberNormSq (I := I) (M := M) g a (b + i) x
        ((iteratedCovGrad (I := I) g a b i Φ).toSection x) with hcΦ_def
      set cW : ℕ → ℝ := fun l => riemannianFiberNormSq (I := I) (M := M) g p (a + l) x
        ((iteratedCovGrad (I := I) g p a l W).toSection x) with hcW_def
      have hcΦ_nn : ∀ i, 0 ≤ cΦ i := fun i =>
        riemannianFiberNormSq_nonneg (I := I) (M := M) g a (b + i) x _
      have hcW_nn : ∀ l, 0 ≤ cW l := fun l =>
        riemannianFiberNormSq_nonneg (I := I) (M := M) g p (a + l) x _
      have hGj_nn : (0 : ℝ) ≤ diagonalGridGrowthFactor (E := E) j := operatorFieldApplicationGdiag_nonneg (E := E) j
      have hn_nn : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := Nat.cast_nonneg _
      have hTermA : riemannianFiberNormSq (I := I) (M := M) g p ((b + 1) + j) x
            ((iteratedCovGrad (I := I) g p (b + 1) j
              (ccOperatorFieldComp (I := I) (M := M) g p a (b + 1)
                (covGrad (I := I) (M := M) g a b Φ) W)).toSection x) ≤
          diagonalGridGrowthFactor (E := E) j *
            ∑ i ∈ Finset.range (j + 1), cΦ (i + 1) * ∑ l ∈ Finset.range (j + 1 - i), cW l := by
        refine le_trans (ih p a (b + 1) (covGrad (I := I) (M := M) g a b Φ) W x) ?_
        refine mul_le_mul_of_nonneg_left (le_of_eq (Finset.sum_congr rfl (fun i _ => ?_))) hGj_nn
        rw [hcΦ_def]
        dsimp only
        rw [riemannianFiberNormSq_iteratedCovGrad_covGrad_comm_rs (I := I) (M := M) g a b i Φ x]
      have hTermB : riemannianFiberNormSq (I := I) (M := M) g p ((b + 1) + j) x
            ((iteratedCovGrad (I := I) g p (b + 1) j
              (ccOperatorFieldComp (I := I) (M := M) g p (a + 1) (b + 1)
                (slotExtend (I := I) (M := M) g a b Φ)
                (covGrad (I := I) (M := M) g p a W))).toSection x) ≤
          diagonalGridGrowthFactor (E := E) j *
            ((Module.finrank ℝ E : ℝ) *
              ∑ i ∈ Finset.range (j + 1), cΦ i * ∑ l ∈ Finset.range (j + 1 - i), cW (l + 1)) := by
        refine le_trans (ih p (a + 1) (b + 1) (slotExtend (I := I) (M := M) g a b Φ)
          (covGrad (I := I) (M := M) g p a W) x) ?_
        refine mul_le_mul_of_nonneg_left ?_ hGj_nn
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum (fun i _ => ?_)
        have hWinner : (∑ l ∈ Finset.range (j + 1 - i),
              riemannianFiberNormSq (I := I) (M := M) g p ((a + 1) + l) x
                ((iteratedCovGrad (I := I) g p (a + 1) l
                  (covGrad (I := I) (M := M) g p a W)).toSection x)) =
            ∑ l ∈ Finset.range (j + 1 - i), cW (l + 1) := by
          refine Finset.sum_congr rfl (fun l _ => ?_)
          rw [hcW_def]
          dsimp only
          rw [riemannianFiberNormSq_iteratedCovGrad_covGrad_comm_rs (I := I) (M := M) g p a l W x]
        rw [hWinner]
        have hΦle : riemannianFiberNormSq (I := I) (M := M) g (a + 1) ((b + 1) + i) x
              ((iteratedCovGrad (I := I) g (a + 1) (b + 1) i
                (slotExtend (I := I) (M := M) g a b Φ)).toSection x) ≤
            (Module.finrank ℝ E : ℝ) * cΦ i := by
          rw [hcΦ_def]
          dsimp only
          exact riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g a b Φ i x
        calc riemannianFiberNormSq (I := I) (M := M) g (a + 1) ((b + 1) + i) x
                ((iteratedCovGrad (I := I) g (a + 1) (b + 1) i
                  (slotExtend (I := I) (M := M) g a b Φ)).toSection x) *
              ∑ l ∈ Finset.range (j + 1 - i), cW (l + 1)
            ≤ ((Module.finrank ℝ E : ℝ) * cΦ i) * ∑ l ∈ Finset.range (j + 1 - i), cW (l + 1) :=
                mul_le_mul_of_nonneg_right hΦle
                  (Finset.sum_nonneg (fun l _ => hcW_nn (l + 1)))
          _ = (Module.finrank ℝ E : ℝ) * (cΦ i * ∑ l ∈ Finset.range (j + 1 - i), cW (l + 1)) := by
                ring
      refine le_trans (add_le_add
        (mul_le_mul_of_nonneg_left hTermA (by norm_num : (0:ℝ) ≤ 2))
        (mul_le_mul_of_nonneg_left hTermB (by norm_num : (0:ℝ) ≤ 2))) ?_
      set Gj : ℝ := diagonalGridGrowthFactor (E := E) j with hGj_def
      set SA : ℝ := ∑ i ∈ Finset.range (j + 1), cΦ (i + 1) * ∑ l ∈ Finset.range (j + 1 - i), cW l
        with hSA_def
      set SB : ℝ := ∑ i ∈ Finset.range (j + 1), cΦ i * ∑ l ∈ Finset.range (j + 1 - i), cW (l + 1)
        with hSB_def
      set DG : ℝ := ∑ i ∈ Finset.range (j + 1 + 1),
        cΦ i * ∑ l ∈ Finset.range (j + 1 + 1 - i), cW l with hDG_def
      have hstep : SA + (Module.finrank ℝ E : ℝ) * SB ≤ ((Module.finrank ℝ E : ℝ) + 1) * DG := by
        rw [hSA_def, hSB_def, hDG_def]
        exact diagonalGrid_step_le (Module.finrank ℝ E : ℝ) hn_nn j cΦ cW hcΦ_nn hcW_nn
      have hGdiag_succ : diagonalGridGrowthFactor (E := E) (j + 1) =
          (2 * ((Module.finrank ℝ E : ℝ) + 1)) * Gj := by
        rw [hGj_def, diagonalGridGrowthFactor, diagonalGridGrowthFactor, pow_succ]; ring
      rw [hGdiag_succ]
      have hGj_nn' : (0 : ℝ) ≤ Gj := hGj_nn
      nlinarith only [mul_le_mul_of_nonneg_left hstep (by positivity : (0:ℝ) ≤ 2 * Gj), hGj_nn',
        hstep]


abbrev rsDomDomCongr {r s : ℕ} {x : M} (σ : Equiv.Perm (Fin s))
    (T : TensorRSSpace r s I x) : TensorRSSpace r s I x :=
  tensorRSDomDomCongr (I := I) (M := M) σ T

abbrev operatorFieldApplicationGdiag (j : ℕ) : ℝ := diagonalGridGrowthFactor (E := E) j

alias operatorFieldApplication_iteratedCovGrad_diagonalProductGrid_le :=
  riemannianFiberNormSq_iteratedCovGrad_comp_diagonalProductGrid_le

end Spectral
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/OperatorField/Bounds/FiberNormJets.lean ======
