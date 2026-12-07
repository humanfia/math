-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Jet/Order/Third.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Path/FirstOrderFifthOrderBounds.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Pairing/TopOrderPathH5Bounds.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Pairing/LowerScaleFifthOrderBounds.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Pairing/GalerkinSobolevFourBounds.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Application.MixedTensorSecondOrderBounds
import Submission.DG.Analysis.Spectral.Tensor.SobolevScale.Jet.Bounds.UniformBochner
import Submission.DG.Analysis.Spectral.Tensor.SobolevScale.Jet.Bochner.LaplacianIterateLadder
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Coefficients.LowOrderJetBounds
import Submission.DG.Analysis.Spectral.Tensor.Estimates.Embedding.H2PointwiseUniform
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Bounds.Uniform.Sobolev.Morrey
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Coefficients.TopOrderH3Bounds
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Grid.ConvexJets
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Pairing.TopOrderH5Bounds
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Path.RemainderConvexBounds
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.CenteredPathPairing
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Pairing.TopPathBounds
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Background.FirstOrder.FixedPairing

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Jet/Order/Third.lean ======
section


set_option autoImplicit false

noncomputable section

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.L2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] in
private theorem norm_iterCovGrad_comp_three
    (g : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g 0 2) :
    ‖covGrad (I := I) (M := M) g 0 4
        (covGrad (I := I) (M := M) g 0 3
          (covGrad (I := I) (M := M) g 0 2 S))‖ =
      ‖iteratedCovGrad (I := I) g 0 2 3 S‖ := by
  rfl

private theorem norm_ccHs_eq_smoothHs_three
    (g : SmoothRiemannianMetric I M) (σ : ℝ)
    (S : SmoothCcTensor g 0 2) :
    ‖ccTensorToHs (I := I) (M := M) g 2 σ S‖ =
      ‖smoothCcToTensorHs (I := I) (M := M) g σ S‖ := by
  have h : ccTensorToHs (I := I) (M := M) g 2 σ S =
      smoothCcToTensorHs (I := I) (M := M) g σ S :=
    TensorHs.ext (funext fun _ => rfl)
  rw [h]

theorem hs_three_le_jet
    (g : SmoothRiemannianMetric I M) {K : ℝ}
    (hact : IsCurvAction0 (I := I) (M := M) g 2 K)
    (S : SmoothCcTensor g 0 2) :
    ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) S‖ ≤
      (2 + 2 * (Module.finrank ℝ E : ℝ) + K) *
        ∑ j ∈ Finset.range 4,
          ‖iteratedCovGrad (I := I) g 0 2 j S‖ := by
  classical
  let L : SmoothCcTensor g 0 2 :=
    oneMinusConnLapSmooth (I := I) g 0 2 S
  let P : SmoothCcTensor g 0 3 :=
    covGrad (I := I) (M := M) g 0 2 S
  let J : ℝ := ∑ j ∈ Finset.range 4,
    ‖iteratedCovGrad (I := I) g 0 2 j S‖
  let d : ℝ := Module.finrank ℝ E
  let N : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) S‖
  have hJ : 0 ≤ J := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hN : 0 ≤ N := norm_nonneg _
  have hpick : ∀ j : ℕ, j < 4 →
      ‖iteratedCovGrad (I := I) g 0 2 j S‖ ≤ J := by
    intro j hj
    dsimp only [J]
    exact Finset.single_le_sum
      (fun i _ => norm_nonneg (iteratedCovGrad (I := I) g 0 2 i S))
      (Finset.mem_range.mpr hj)
  have hlap : ‖rawTensorConnLapSmooth (I := I) g 0 2 S‖ ≤ d * J := by
    refine (rawLap_le_grad2 (I := I) (M := M) g 2 S).trans ?_
    exact mul_le_mul_of_nonneg_left (by simpa using hpick 2 (by norm_num)) hd
  have hL : ‖L‖ ≤ (1 + d) * J := by
    refine (norm_sub_le S (rawTensorConnLapSmooth (I := I) g 0 2 S)).trans ?_
    have hS : ‖S‖ ≤ J := by
      simpa only [iteratedCovGrad_zero] using hpick 0 (by norm_num)
    linarith
  have hcomm : rawTensorConnLapSmooth (I := I) g 0 3 P =
      covGrad (I := I) (M := M) g 0 2
          (rawTensorConnLapSmooth (I := I) g 0 2 S) +
        pointwiseTensorCurv (I := I) (M := M) g 2 S := by
    dsimp only [P]
    rw [pointwiseTensorCurv_commutator_eq (I := I) (M := M) g 2 S]
  have hlapP : ‖rawTensorConnLapSmooth (I := I) g 0 3 P‖ ≤ d * J := by
    refine (rawLap_le_grad2 (I := I) (M := M) g 3 P).trans ?_
    have htop :
        ‖covGrad (I := I) (M := M) g 0 4
            (covGrad (I := I) (M := M) g 0 3 P)‖ ≤ J := by
      dsimp only [P]
      rw [norm_iterCovGrad_comp_three (I := I) (M := M) g S]
      exact hpick 3 (by norm_num)
    exact mul_le_mul_of_nonneg_left htop hd
  have hcurv : ‖pointwiseTensorCurv (I := I) (M := M) g 2 S‖ ≤ K * J := by
    refine hact.bound S |>.trans ?_
    apply mul_le_mul_of_nonneg_left _ hact.nonneg
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (by norm_num)) (fun j _ _ => norm_nonneg _)
  have hgradLap :
      ‖covGrad (I := I) (M := M) g 0 2
          (rawTensorConnLapSmooth (I := I) g 0 2 S)‖ ≤
        (d + K) * J := by
    have hsub := norm_sub_le
      (rawTensorConnLapSmooth (I := I) g 0 3 P)
      (pointwiseTensorCurv (I := I) (M := M) g 2 S)
    rw [show rawTensorConnLapSmooth (I := I) g 0 3 P -
        pointwiseTensorCurv (I := I) (M := M) g 2 S =
      covGrad (I := I) (M := M) g 0 2
        (rawTensorConnLapSmooth (I := I) g 0 2 S) by rw [hcomm]; abel] at hsub
    exact hsub.trans (by linarith)
  have hgradL :
      ‖covGrad (I := I) (M := M) g 0 2 L‖ ≤
        (1 + d + K) * J := by
    rw [show covGrad (I := I) (M := M) g 0 2 L =
        covGrad (I := I) (M := M) g 0 2 S -
          covGrad (I := I) (M := M) g 0 2
            (rawTensorConnLapSmooth (I := I) g 0 2 S) by
      change covGrad (I := I) (M := M) g 0 2
          (S - rawTensorConnLapSmooth (I := I) g 0 2 S) = _
      exact covGrad_sub (I := I) (M := M) g 0 2 S
        (rawTensorConnLapSmooth (I := I) g 0 2 S)]
    refine (norm_sub_le _ _).trans ?_
    have hgrad : ‖covGrad (I := I) (M := M) g 0 2 S‖ ≤ J := by
      simpa only [iteratedCovGrad_succ, iteratedCovGrad_zero] using hpick 1 (by norm_num)
    linarith
  have hodd := smoothCcToTensorHs_odd_norm_sq_eq_toL2_iter_add_covGrad
    (I := I) (M := M) g 1 S
  have hsq : N ^ 2 = ‖L‖ ^ 2 +
      ‖covGrad (I := I) (M := M) g 0 2 L‖ ^ 2 := by
    simpa only [N, L, Nat.reduceMul, Nat.reduceAdd, Nat.cast_ofNat,
      norm_ccHs_eq_smoothHs_three, oneMinusConnLapSmoothIter_succ,
      oneMinusConnLapSmoothIter_zero, SmoothCcTensor.norm_toL2] using hodd
  have hroot : N ≤ ‖L‖ +
      ‖covGrad (I := I) (M := M) g 0 2 L‖ := by
    refine le_of_sq_le_sq ?_ (add_nonneg (norm_nonneg _) (norm_nonneg _))
    rw [hsq]
    calc
      ‖L‖ ^ 2 + ‖covGrad (I := I) (M := M) g 0 2 L‖ ^ 2 ≤
          ‖L‖ ^ 2 + ‖covGrad (I := I) (M := M) g 0 2 L‖ ^ 2 +
            2 * (‖L‖ * ‖covGrad (I := I) (M := M) g 0 2 L‖) :=
        le_add_of_nonneg_right (mul_nonneg (by norm_num)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      _ = (‖L‖ + ‖covGrad (I := I) (M := M) g 0 2 L‖) ^ 2 := by ring
  change N ≤ (2 + 2 * d + K) * J
  calc
    N ≤ ‖L‖ + ‖covGrad (I := I) (M := M) g 0 2 L‖ := hroot
    _ ≤ (1 + d) * J + (1 + d + K) * J := add_le_add hL hgradL
    _ = (2 + 2 * d + K) * J := by ring

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Jet/Order/Third.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Path/FirstOrderFifthOrderBounds.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators RealInnerProductSpace

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq)
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients
open DifferentialGeometry.Analysis.Spectral
  (operatorFieldApply ccTensorToHs ccTensorToHs_smul
    covsum_hs_three h3CovsumC h3CovsumC_nonneg norm_ccHs_eq_smoothHs
    exists_iteratedCovGrad_l2NormSq_le_smoothCcToTensorHs_succ_add_lower
    iteratedCovGrad_comp_norm oneMinusConnLapSmooth)
open DifferentialGeometry.Analysis.Sobolev (iteratedCovGrad)

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private lemma two_mul_le_eps {eta x y : ℝ} (heta : 0 < eta) :
    2 * x * y ≤ eta * x ^ 2 + eta⁻¹ * y ^ 2 := by
  have hinv : 0 ≤ eta⁻¹ := inv_nonneg.mpr heta.le
  have hs := mul_nonneg hinv (sq_nonneg (eta * x - y))
  have hexpand : eta⁻¹ * (eta * x - y) ^ 2 =
      eta * x ^ 2 - 2 * x * y + eta⁻¹ * y ^ 2 := by
    field_simp [ne_of_gt heta]
    ring
  rw [hexpand] at hs
  linarith

private lemma shifted_three_sq_le (a : ℕ → ℝ) :
    ∑ j ∈ Finset.range 3, a (1 + j) ^ 2 ≤
      ∑ j ∈ Finset.range 4, a j ^ 2 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd]
  nlinarith [sq_nonneg (a 0)]

private lemma shifted_four_sq_le (a : ℕ → ℝ) :
    ∑ j ∈ Finset.range 4, a (1 + j) ^ 2 ≤
      ∑ j ∈ Finset.range 5, a j ^ 2 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd]
  nlinarith [sq_nonneg (a 0)]

private lemma low1_first_poly
    {Ca Ct Ksum Cw y q : ℝ}
    (hCa : 0 ≤ Ca) (hKsum : 0 ≤ Ksum)
    (hCw : 0 ≤ Cw) (hy : 0 ≤ y) (hq : 0 ≤ q) :
    Ca * ((Ct * y) ^ 2 * (Ksum * (1 + q ^ 2 + Cw * y ^ 2))) ≤
      (Ca * Ct ^ 2 * Ksum * (1 + Cw)) *
        (y + y * q + y ^ 2) ^ 2 := by
  let P : ℝ := y + y * q + y ^ 2
  let L : ℝ := Ca * Ct ^ 2 * Ksum
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hbase : y ^ 2 + (y * q) ^ 2 ≤ P ^ 2 := by
    dsimp only [P]
    nlinarith only [sq_nonneg y, sq_nonneg (y * q), sq_nonneg (y ^ 2),
      mul_nonneg hy (mul_nonneg hy hq),
      mul_nonneg hy (sq_nonneg y),
      mul_nonneg (mul_nonneg hy hq) (sq_nonneg y)]
  have htop : Cw * (y ^ 2) ^ 2 ≤ Cw * P ^ 2 := by
    apply mul_le_mul_of_nonneg_left _ hCw
    exact pow_le_pow_left₀ (sq_nonneg y) (by
      dsimp only [P]
      nlinarith only [hy, mul_nonneg hy hq, sq_nonneg y]) 2
  calc
    Ca * ((Ct * y) ^ 2 * (Ksum * (1 + q ^ 2 + Cw * y ^ 2))) =
        L * (y ^ 2 + (y * q) ^ 2 + Cw * (y ^ 2) ^ 2) := by
      dsimp only [L]
      ring
    _ ≤ L * (P ^ 2 + Cw * P ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add hbase htop) hL
    _ = (Ca * Ct ^ 2 * Ksum * (1 + Cw)) * P ^ 2 := by
      dsimp only [L]
      ring

private lemma low1_second_poly
    {Ca A0 A1 Cw y q : ℝ}
    (hCa : 0 ≤ Ca) (hCw : 0 ≤ Cw) (hy : 0 ≤ y) (hq : 0 ≤ q) :
    Ca * ((A0 + A1 * y) ^ 2 * (q ^ 2 + Cw * y ^ 2)) ≤
      (2 * Ca * A0 ^ 2) * q ^ 2 +
        (2 * Ca * A1 ^ 2 + 2 * Ca * Cw * (A0 ^ 2 + A1 ^ 2)) *
          (y + y * q + y ^ 2) ^ 2 := by
  let P : ℝ := y + y * q + y ^ 2
  have hyP : y ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ hy (by
    dsimp only [P]
    nlinarith only [mul_nonneg hy hq, sq_nonneg y]) 2
  have hyqP : (y * q) ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ (mul_nonneg hy hq) (by
    dsimp only [P]
    nlinarith only [hy, mul_nonneg hy hq, sq_nonneg y]) 2
  have hy2P : (y ^ 2) ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ (sq_nonneg y) (by
    dsimp only [P]
    nlinarith only [hy, mul_nonneg hy hq, sq_nonneg y]) 2
  have hsum : (A0 + A1 * y) ^ 2 ≤ 2 * (A0 ^ 2 + (A1 * y) ^ 2) := by
    nlinarith only [sq_nonneg (A0 - A1 * y)]
  have hfac : 0 ≤ q ^ 2 + Cw * y ^ 2 :=
    add_nonneg (sq_nonneg q) (mul_nonneg hCw (sq_nonneg y))
  have hraw := mul_le_mul_of_nonneg_right hsum hfac
  have hraw' := mul_le_mul_of_nonneg_left hraw hCa
  have h1 : 2 * Ca * A1 ^ 2 * (y * q) ^ 2 ≤
      2 * Ca * A1 ^ 2 * P ^ 2 :=
    mul_le_mul_of_nonneg_left hyqP
      (mul_nonneg (mul_nonneg (by norm_num) hCa) (sq_nonneg A1))
  have h2 : 2 * Ca * Cw * A0 ^ 2 * y ^ 2 ≤
      2 * Ca * Cw * A0 ^ 2 * P ^ 2 :=
    mul_le_mul_of_nonneg_left hyP
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCa) hCw) (sq_nonneg A0))
  have h3 : 2 * Ca * Cw * A1 ^ 2 * (y ^ 2) ^ 2 ≤
      2 * Ca * Cw * A1 ^ 2 * P ^ 2 :=
    mul_le_mul_of_nonneg_left hy2P
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCa) hCw) (sq_nonneg A1))
  calc
    Ca * ((A0 + A1 * y) ^ 2 * (q ^ 2 + Cw * y ^ 2)) ≤
        Ca * (2 * (A0 ^ 2 + (A1 * y) ^ 2) * (q ^ 2 + Cw * y ^ 2)) := hraw'
    _ = (2 * Ca * A0 ^ 2) * q ^ 2 +
        2 * Ca * A1 ^ 2 * (y * q) ^ 2 +
        2 * Ca * Cw * A0 ^ 2 * y ^ 2 +
        2 * Ca * Cw * A1 ^ 2 * (y ^ 2) ^ 2 := by ring
    _ ≤ (2 * Ca * A0 ^ 2) * q ^ 2 +
        2 * Ca * A1 ^ 2 * P ^ 2 +
        2 * Ca * Cw * A0 ^ 2 * P ^ 2 +
        2 * Ca * Cw * A1 ^ 2 * P ^ 2 := by linarith only [h1, h2, h3]
    _ = (2 * Ca * A0 ^ 2) * q ^ 2 +
        (2 * Ca * A1 ^ 2 + 2 * Ca * Cw * (A0 ^ 2 + A1 ^ 2)) * P ^ 2 := by ring

theorem low1_path_h3
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Lambda : ℝ}
    (hLambda : 1 ≤ Lambda) {delta : ℝ}
    (hdelta0 : 0 ≤ delta) (hdelta_le : delta ≤ 1 / 3) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Lambda →
        (∀ a : ℕ, a ≤ 3 →
          MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Lambda) →
        ∃ D : ℝ, 0 ≤ D ∧
          ∀ (T : SmoothCcTensor g 0 2)
            (hTsymm : ∀ (x : M) (u v : TangentSpace I x),
              ccTensorBilin (I := I) g T x u v =
                ccTensorBilin (I := I) g T x v u)
            (hdelta : gFibreOpBound (I := I) (M := M) g
                (ccTensorBilinSymm (I := I) g T) delta)
              (hdeltaZ : gFibreOpBound (I := I) (M := M) g
                (ccTensorBilinSymm (I := I) g
                  (0 : SmoothCcTensor g 0 2)) delta),
            ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ 1 →
            let D1 := ricciDeTurckRemainderFirstOrderPathIntegral (I := I) (M := M)
              g gBase T 0 (lt_of_le_of_lt hdelta_le (by norm_num))
                hdelta (lt_of_le_of_lt hdelta_le (by norm_num)) hdeltaZ
            let Y := operatorFieldApply (I := I) (M := M) g 3 2 D1
              (iteratedCovGrad (I := I) g 0 2 1 T)
            ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) Y‖ ≤
              C * ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ +
                D *
                  (‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ +
                    ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ *
                      ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ +
                    ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 2) := by
  classical
  obtain ⟨Ca, hCa, happ⟩ :=
    operatorFieldComposition_h3_sup_uniform_bound (I := I) (M := M) gBase Lambda 0 3 2
  obtain ⟨Cm0, hCm0, hmor0⟩ :=
    morreyRS_uniform (I := I) (M := M) hDim gBase hLambda 0 3
  obtain ⟨Cm3, hCm3, hmor3⟩ :=
    morreyRS_uniform (I := I) (M := M) hDim gBase hLambda 3 2
  obtain ⟨B0, B1, hB0, hB1, hcoeff⟩ :=
    ricciDeTurckRemainderFirstOrderPathIntegral_h2_uniform_bound (I := I) (M := M) hDim gBase hLambda
      hdelta0 (lt_of_le_of_lt hdelta_le (by norm_num))
  obtain ⟨Kcurv, hKcurv⟩ :=
    exists_uniform_curvature_action_parameters (I := I) (M := M) gBase hLambda
  let Cj : ℝ := h3CovsumC Kcurv.rankTwo Kcurv.rankThree
  let Ct : ℝ := Cm0 * Cj
  let Ch : ℝ := 2 + 2 * 3 + max 0 Kcurv.rankTwo
  let A0 : ℝ := Cm3 * B0 1
  let A1 : ℝ := Cm3 * B1 1
  let K0 : ℝ := 2 * Ca * A0 ^ 2
  let C : ℝ := 2 * Ch * Real.sqrt K0
  have hCj : 0 ≤ Cj := h3CovsumC_nonneg _ _
  have hCt : 0 ≤ Ct := mul_nonneg hCm0 hCj
  have hCh : 0 ≤ Ch := by
    dsimp only [Ch]
    positivity
  have hA0 : 0 ≤ A0 := mul_nonneg hCm3 (hB0 1 zero_le_one)
  have hA1 : 0 ≤ A1 := mul_nonneg hCm3 (hB1 1 zero_le_one)
  have hK0 : 0 ≤ K0 := by dsimp only [K0]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro g hEq hjet
  obtain ⟨hact2, hact3⟩ := hKcurv.bounds g hEq hjet
  obtain ⟨Kc, hKc, htow⟩ :=
    firstOrderCoefficient_jet_tower_quadratic_background (I := I) (M := M) g gBase
  obtain ⟨Cgap, hCgap, hgap⟩ :=
    exists_iteratedCovGrad_l2NormSq_le_smoothCcToTensorHs_succ_add_lower
      (I := I) (M := M) g 3
  let Cw : ℝ := Cj ^ 2 + Cgap
  let Ksum : ℝ := ∑ i ∈ Finset.range 4, Kc i
  let Kfirst : ℝ := Ca * Ct ^ 2 * Ksum * (1 + Cw)
  let Ksecond : ℝ := 2 * Ca * A1 ^ 2 +
    2 * Ca * Cw * (A0 ^ 2 + A1 ^ 2)
  let K1 : ℝ := Kfirst + Ksecond
  let D : ℝ := 2 * Ch * Real.sqrt K1
  have hCw : 0 ≤ Cw := add_nonneg (sq_nonneg _) hCgap
  have hKsum : 0 ≤ Ksum := Finset.sum_nonneg fun i _ => hKc i
  have hKfirst : 0 ≤ Kfirst := by dsimp only [Kfirst]; positivity
  have hKsecond : 0 ≤ Ksecond := by dsimp only [Ksecond]; positivity
  have hK1 : 0 ≤ K1 := add_nonneg hKfirst hKsecond
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  refine ⟨D, hD, ?_⟩
  intro T hTsymm hdelta hdeltaZ hT2
  let delta_lt : delta < 1 := lt_of_le_of_lt hdelta_le (by norm_num)
  let D1 : SmoothCcTensor g 3 2 := ricciDeTurckRemainderFirstOrderPathIntegral (I := I) (M := M)
    g gBase T 0 delta_lt hdelta delta_lt hdeltaZ
  let W : SmoothCcTensor g 0 3 := iteratedCovGrad (I := I) g 0 2 1 T
  let Y : SmoothCcTensor g 0 2 := operatorFieldApply (I := I) (M := M) g 3 2 D1 W
  let y : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖
  let q : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖
  let P : ℝ := y + y * q + y ^ 2
  have hy : 0 ≤ y := norm_nonneg _
  have hq : 0 ≤ q := norm_nonneg _
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hzeroHs (sigma : ℝ) :
      ccTensorToHs (I := I) (M := M) g 2 sigma
          (0 : SmoothCcTensor g 0 2) = 0 := by
    have h := ccTensorToHs_smul (I := I) (M := M) g 2 sigma 0 T
    simpa using h
  have hTsum : ∑ j ∈ Finset.range 4,
      ‖iteratedCovGrad (I := I) g 0 2 j T‖ ≤ Cj * y := by
    simpa only [Cj, y] using
      covsum_hs_three (I := I) (M := M) g 2 hact2 hact3 T
  have hTlowSq : ∑ j ∈ Finset.range 4,
      ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2 ≤ (Cj * y) ^ 2 := by
    calc
      _ ≤ (∑ j ∈ Finset.range 4,
          ‖iteratedCovGrad (I := I) g 0 2 j T‖) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => norm_nonneg _
      _ ≤ (Cj * y) ^ 2 := pow_le_pow_left₀
        (Finset.sum_nonneg fun j _ => norm_nonneg _) hTsum 2
  have hTtop : ‖iteratedCovGrad (I := I) g 0 2 4 T‖ ^ 2 ≤
      q ^ 2 + Cgap * y ^ 2 := by
    have h := hgap T
    rw [SmoothCcTensor.norm_toL2] at h
    rw [show 3 + 1 = 4 by norm_num,
      show ((3 : ℕ) : ℝ) + 1 = 4 by norm_num,
      show ((3 : ℕ) : ℝ) = 3 by norm_num] at h
    simpa only [Nat.cast_ofNat, norm_ccHs_eq_smoothHs, y, q] using h
  have hTjet5 : ∑ j ∈ Finset.range 5,
      ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2 ≤
        q ^ 2 + Cw * y ^ 2 := by
    rw [Finset.sum_range_succ]
    dsimp only [Cw]
    nlinarith [hTlowSq, hTtop]
  have hWjet : ∑ j ∈ Finset.range 4,
      ‖iteratedCovGrad (I := I) g 0 3 j W‖ ^ 2 ≤
        q ^ 2 + Cw * y ^ 2 := by
    calc
      _ = ∑ j ∈ Finset.range 4,
          ‖iteratedCovGrad (I := I) g 0 2 (1 + j) T‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro j _
        simpa only [W, Nat.reduceAdd, Nat.add_comm] using congrArg (fun z : ℝ => z ^ 2)
          (iteratedCovGrad_comp_norm (I := I) (M := M) g 2 1 j T)
      _ ≤ ∑ j ∈ Finset.range 5,
          ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2 := by
        exact shifted_four_sq_le
          (fun j => ‖iteratedCovGrad (I := I) g 0 2 j T‖)
      _ ≤ q ^ 2 + Cw * y ^ 2 := hTjet5
  have hWlow : ∑ j ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g 0 3 j W‖ ^ 2 ≤ (Cj * y) ^ 2 := by
    calc
      _ = ∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g 0 2 (1 + j) T‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro j _
        simpa only [W, Nat.reduceAdd, Nat.add_comm] using congrArg (fun z : ℝ => z ^ 2)
          (iteratedCovGrad_comp_norm (I := I) (M := M) g 2 1 j T)
      _ ≤ ∑ j ∈ Finset.range 4,
          ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2 := by
        exact shifted_three_sq_le
          (fun j => ‖iteratedCovGrad (I := I) g 0 2 j T‖)
      _ ≤ (Cj * y) ^ 2 := hTlowSq
  have hWpt : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 0 3 x (W.toSection x) ≤
        (Ct * y) ^ 2 := by
    intro x
    calc
      _ ≤ Cm0 ^ 2 * ∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g 0 3 j W‖ ^ 2 :=
        hmor0 g hEq (hjet 1 (by norm_num)) (hjet 2 (by norm_num)) W x
      _ ≤ Cm0 ^ 2 * (Cj * y) ^ 2 :=
        mul_le_mul_of_nonneg_left hWlow (sq_nonneg Cm0)
      _ = (Ct * y) ^ 2 := by dsimp only [Ct]; ring
  have hD1low : ∑ j ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g 3 2 j D1‖ ^ 2 ≤
        (B0 1 + B1 1 * y) ^ 2 := by
    have hraw := hcoeff g hEq hjet T 0 hdelta hdeltaZ 1 y
      zero_le_one hy hT2 (by rw [hzeroHs, norm_zero]; exact zero_le_one)
      (le_refl y) (by rw [hzeroHs, norm_zero]; exact hy)
    simpa only [D1, y] using hraw
  have hD1pt : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 3 2 x (D1.toSection x) ≤
        (A0 + A1 * y) ^ 2 := by
    intro x
    calc
      _ ≤ Cm3 ^ 2 * ∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g 3 2 j D1‖ ^ 2 :=
        hmor3 g hEq (hjet 1 (by norm_num)) (hjet 2 (by norm_num)) D1 x
      _ ≤ Cm3 ^ 2 * (B0 1 + B1 1 * y) ^ 2 :=
        mul_le_mul_of_nonneg_left hD1low (sq_nonneg Cm3)
      _ = (A0 + A1 * y) ^ 2 := by dsimp only [A0, A1]; ring
  have hD1jet : ∑ i ∈ Finset.range 4,
      ‖iteratedCovGrad (I := I) g 3 2 i D1‖ ^ 2 ≤
        Ksum * (1 + q ^ 2 + Cw * y ^ 2) := by
    have hterm : ∀ i ∈ Finset.range 4,
        ‖iteratedCovGrad (I := I) g 3 2 i D1‖ ^ 2 ≤
          Kc i * (1 + q ^ 2 + Cw * y ^ 2) := by
      intro i hiMem
      have hi0 := htow T hTsymm hdelta0 hdelta_le hdelta hdeltaZ i
      have hi : ‖iteratedCovGrad (I := I) g 3 2 i D1‖ ^ 2 ≤
          Kc i * (1 + ∑ j ∈ Finset.range (i + 2),
            ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) := by
        simpa only [D1, delta_lt, RicciDeTurckLowOrder.firstOrderCoefficient_eq] using hi0
      refine hi.trans (mul_le_mul_of_nonneg_left ?_ (hKc i))
      have hisub : ∑ j ∈ Finset.range (i + 2),
          ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2 ≤
            ∑ j ∈ Finset.range 5,
              ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2 := by
        have hi4 := Finset.mem_range.mp hiMem
        apply Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (by omega))
        intro j _ _
        exact sq_nonneg _
      linarith [hisub.trans hTjet5]
    calc
      _ ≤ ∑ i ∈ Finset.range 4,
          Kc i * (1 + q ^ 2 + Cw * y ^ 2) := Finset.sum_le_sum hterm
      _ = Ksum * (1 + q ^ 2 + Cw * y ^ 2) := by
        dsimp only [Ksum]
        rw [Finset.sum_mul]
  have hYjetRaw := happ g hEq D1 W (A0 + A1 * y) (Ct * y)
    (add_nonneg hA0 (mul_nonneg hA1 hy)) (mul_nonneg hCt hy)
    hD1pt hWpt
  have hYjet : ∑ j ∈ Finset.range 4,
      ‖iteratedCovGrad (I := I) g 0 2 j Y‖ ^ 2 ≤
        K0 * q ^ 2 + K1 * P ^ 2 := by
    have hfirst : Ca * ((Ct * y) ^ 2 *
        (Ksum * (1 + q ^ 2 + Cw * y ^ 2))) ≤ Kfirst * P ^ 2 := by
      simpa only [Kfirst, P] using
        low1_first_poly hCa hKsum hCw hy hq
    have hsecond : Ca * ((A0 + A1 * y) ^ 2 *
        (q ^ 2 + Cw * y ^ 2)) ≤ K0 * q ^ 2 + Ksecond * P ^ 2 := by
      simpa only [K0, Ksecond, P] using
        low1_second_poly hCa hCw hy hq
    change (∑ j ∈ Finset.range 4,
      ‖iteratedCovGrad (I := I) g 0 2 j Y‖ ^ 2) ≤ _ at hYjetRaw
    refine hYjetRaw.trans ?_
    have h1 := mul_le_mul_of_nonneg_left hD1jet (sq_nonneg (Ct * y))
    have h2 := mul_le_mul_of_nonneg_left hWjet (sq_nonneg (A0 + A1 * y))
    have h12 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hCa
    have hbound := add_le_add hfirst hsecond
    calc
      Ca * ((Ct * y) ^ 2 * ∑ j ∈ Finset.range 4,
            ‖iteratedCovGrad (I := I) g 3 2 j D1‖ ^ 2 +
          (A0 + A1 * y) ^ 2 * ∑ j ∈ Finset.range 4,
            ‖iteratedCovGrad (I := I) g 0 3 j W‖ ^ 2) ≤
          Ca * ((Ct * y) ^ 2 *
              (Ksum * (1 + q ^ 2 + Cw * y ^ 2)) +
            (A0 + A1 * y) ^ 2 * (q ^ 2 + Cw * y ^ 2)) := h12
      _ = Ca * ((Ct * y) ^ 2 *
            (Ksum * (1 + q ^ 2 + Cw * y ^ 2)) +
          (A0 + A1 * y) ^ 2 * (q ^ 2 + Cw * y ^ 2)) := rfl
      _ = Ca * ((Ct * y) ^ 2 *
            (Ksum * (1 + q ^ 2 + Cw * y ^ 2))) +
          Ca * ((A0 + A1 * y) ^ 2 * (q ^ 2 + Cw * y ^ 2)) := by ring
      _ ≤ Kfirst * P ^ 2 + (K0 * q ^ 2 + Ksecond * P ^ 2) := hbound
      _ = K0 * q ^ 2 + K1 * P ^ 2 := by dsimp only [K1]; ring
  have hYroot : ∑ j ∈ Finset.range 4,
      ‖iteratedCovGrad (I := I) g 0 2 j Y‖ ≤
        2 * (Real.sqrt K0 * q + Real.sqrt K1 * P) := by
    let JY : ℝ := ∑ j ∈ Finset.range 4,
      ‖iteratedCovGrad (I := I) g 0 2 j Y‖
    have hJY : 0 ≤ JY := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hsq := sq_sum_le_card_mul_sum_sq
      (s := Finset.range 4)
      (f := fun j => ‖iteratedCovGrad (I := I) g 0 2 j Y‖)
    have htarget : JY ^ 2 ≤
        (2 * (Real.sqrt K0 * q + Real.sqrt K1 * P)) ^ 2 := by
      rw [show (2 * (Real.sqrt K0 * q + Real.sqrt K1 * P)) ^ 2 =
        4 * (K0 * q ^ 2 + K1 * P ^ 2 +
          2 * Real.sqrt K0 * Real.sqrt K1 * q * P) by
        nlinarith only [Real.sq_sqrt hK0, Real.sq_sqrt hK1]]
      have hcross : 0 ≤ 2 * Real.sqrt K0 * Real.sqrt K1 * q * P :=
        mul_nonneg
          (mul_nonneg
            (mul_nonneg
              (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
              (Real.sqrt_nonneg _)) hq) hP
      simpa only [JY, Finset.card_range, Nat.cast_ofNat] using
        hsq.trans (mul_le_mul_of_nonneg_left
          (hYjet.trans (le_add_of_nonneg_right hcross)) (by norm_num))
    have hrhs : 0 ≤ 2 * (Real.sqrt K0 * q + Real.sqrt K1 * P) :=
      mul_nonneg (by norm_num) (add_nonneg
        (mul_nonneg (Real.sqrt_nonneg _) hq)
        (mul_nonneg (Real.sqrt_nonneg _) hP))
    have := (sq_le_sq₀ hJY hrhs).mp htarget
    simpa only [JY] using this
  have hHs := hs_three_le_jet (I := I) (M := M) g hact2 Y
  change ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) Y‖ ≤ C * q + D * P
  calc
    _ ≤ Ch * ∑ j ∈ Finset.range 4,
        ‖iteratedCovGrad (I := I) g 0 2 j Y‖ := by
      refine hHs.trans ?_
      apply mul_le_mul_of_nonneg_right _
        (Finset.sum_nonneg fun j _ => norm_nonneg _)
      dsimp only [Ch]
      rw [hDim]
      norm_num
    _ ≤ Ch * (2 * (Real.sqrt K0 * q + Real.sqrt K1 * P)) :=
      mul_le_mul_of_nonneg_left hYroot hCh
    _ = C * q + D * P := by dsimp only [C, D]; ring

theorem low1_pair_h5_uniform
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Lambda : ℝ}
    (hLambda : 1 ≤ Lambda) {delta : ℝ}
    (hdelta0 : 0 ≤ delta) (hdelta_le : delta ≤ 1 / 3) :
    ∀ {eta : ℝ}, 0 < eta →
      ∃ G : ℝ, 0 ≤ G ∧
        ∀ g : SmoothRiemannianMetric I M,
          MetricUniformEquivalentOn (I := I) Set.univ gBase g Lambda →
          (∀ a : ℕ, a ≤ 3 →
            MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Lambda) →
          ∃ F : ℝ, 0 ≤ F ∧
            ∀ (T : SmoothCcTensor g 0 2)
              (hTsymm : ∀ (x : M) (u v : TangentSpace I x),
                ccTensorBilin (I := I) g T x u v =
                  ccTensorBilin (I := I) g T x v u)
              (hdelta : gFibreOpBound (I := I) (M := M) g
                (ccTensorBilinSymm (I := I) g T) delta)
              (hdeltaZ : gFibreOpBound (I := I) (M := M) g
                (ccTensorBilinSymm (I := I) g
                  (0 : SmoothCcTensor g 0 2)) delta),
              ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ 1 →
              let D1 := ricciDeTurckRemainderFirstOrderPathIntegral (I := I) (M := M)
                g gBase T 0 (lt_of_le_of_lt hdelta_le (by norm_num))
                  hdelta (lt_of_le_of_lt hdelta_le (by norm_num)) hdeltaZ
              let Y := operatorFieldApply (I := I) (M := M) g 3 2 D1
                (iteratedCovGrad (I := I) g 0 2 1 T)
              2 * |tensorL2Inner (I := I) (M := M) g 0 2
                  (oneMinusConnLapSmooth (I := I) g 0 2
                    (oneMinusConnLapSmooth (I := I) g 0 2
                      (oneMinusConnLapSmooth (I := I) g 0 2 T))).toFun
                  (oneMinusConnLapSmooth (I := I) g 0 2 Y).toFun| ≤
                eta * ‖ccTensorToHs (I := I) (M := M) g 2 (5 : ℝ) T‖ ^ 2 +
                  G * ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 +
                  F *
                    (‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 2 +
                      ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 2 *
                        ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 +
                      ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 4) := by
  intro eta heta
  obtain ⟨C, hC, hpath⟩ := low1_path_h3 (I := I) (M := M)
    hDim gBase hLambda hdelta0 hdelta_le
  let e : ℝ := eta / 2
  let G : ℝ := 2 * eta⁻¹ * C ^ 2
  have he : 0 < e := by dsimp only [e]; positivity
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  refine ⟨G, hG, ?_⟩
  intro g hEq hjet
  obtain ⟨D, hD, hY⟩ := hpath g hEq hjet
  let F : ℝ := 6 * eta⁻¹ * D ^ 2
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  refine ⟨F, hF, ?_⟩
  intro T hTsymm hdelta hdeltaZ hT2
  let delta_lt : delta < 1 := lt_of_le_of_lt hdelta_le (by norm_num)
  let D1 : SmoothCcTensor g 3 2 := ricciDeTurckRemainderFirstOrderPathIntegral (I := I) (M := M)
    g gBase T 0 delta_lt hdelta delta_lt hdeltaZ
  let Y : SmoothCcTensor g 0 2 := operatorFieldApply (I := I) (M := M) g 3 2 D1
    (iteratedCovGrad (I := I) g 0 2 1 T)
  let y : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖
  let q : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖
  let z : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (5 : ℝ) T‖
  let P : ℝ := y + y * q + y ^ 2
  have hy : 0 ≤ y := norm_nonneg _
  have hq : 0 ≤ q := norm_nonneg _
  have hz : 0 ≤ z := norm_nonneg _
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hYP : ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) Y‖ ≤
      C * q + D * P := by
    simpa only [D1, Y, y, q, P, delta_lt] using
      hY T hTsymm hdelta hdeltaZ hT2
  have hpair := oneMinusConnLapSmooth_pair_h5_h3
    (I := I) (M := M) g T Y
  have hraw : 2 * |tensorL2Inner (I := I) (M := M) g 0 2
      (oneMinusConnLapSmooth (I := I) g 0 2
        (oneMinusConnLapSmooth (I := I) g 0 2
          (oneMinusConnLapSmooth (I := I) g 0 2 T))).toFun
      (oneMinusConnLapSmooth (I := I) g 0 2 Y).toFun| ≤
        2 * z * (C * q + D * P) := by
    calc
      _ ≤ 2 * (z * ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) Y‖) :=
        mul_le_mul_of_nonneg_left (by simpa only [z] using hpair) (by norm_num)
      _ ≤ 2 * (z * (C * q + D * P)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hYP hz) (by norm_num)
      _ = 2 * z * (C * q + D * P) := by ring
  have hsplit : 2 * z * (C * q + D * P) =
      2 * z * (C * q) + 2 * z * (D * P) := by ring
  have hY1 := two_mul_le_eps (eta := e) (x := z) (y := C * q) he
  have hY2 := two_mul_le_eps (eta := e) (x := z) (y := D * P) he
  have heinv : e⁻¹ = 2 * eta⁻¹ := by
    dsimp only [e]
    field_simp [ne_of_gt heta]
  have hP2 : P ^ 2 ≤ 3 * (y ^ 2 + y ^ 2 * q ^ 2 + y ^ 4) := by
    dsimp only [P]
    nlinarith [sq_nonneg (y - y * q), sq_nonneg (y - y ^ 2),
      sq_nonneg (y * q - y ^ 2)]
  change 2 * |tensorL2Inner (I := I) (M := M) g 0 2
      (oneMinusConnLapSmooth (I := I) g 0 2
        (oneMinusConnLapSmooth (I := I) g 0 2
          (oneMinusConnLapSmooth (I := I) g 0 2 T))).toFun
      (oneMinusConnLapSmooth (I := I) g 0 2 Y).toFun| ≤
        eta * z ^ 2 + G * q ^ 2 + F * (y ^ 2 + y ^ 2 * q ^ 2 + y ^ 4)
  calc
    _ ≤ 2 * z * (C * q + D * P) := hraw
    _ = 2 * z * (C * q) + 2 * z * (D * P) := hsplit
    _ ≤ (e * z ^ 2 + e⁻¹ * (C * q) ^ 2) +
        (e * z ^ 2 + e⁻¹ * (D * P) ^ 2) := add_le_add hY1 hY2
    _ ≤ eta * z ^ 2 + G * q ^ 2 +
        F * (y ^ 2 + y ^ 2 * q ^ 2 + y ^ 4) := by
      rw [heinv]
      dsimp only [e, G, F]
      have hDP := mul_le_mul_of_nonneg_left hP2 (sq_nonneg D)
      nlinarith [inv_nonneg.mpr heta.le, hDP]

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Path/FirstOrderFifthOrderBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Pairing/TopOrderPathH5Bounds.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle intervalIntegral
open scoped Manifold Topology ContDiff BigOperators RealInnerProductSpace

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Sobolev (iteratedCovGrad)
open DifferentialGeometry.Analysis.Spectral
  (operatorFieldApply ccTensorToHs deTurckMetricPrincipalDefectTotal oneMinusConnLapSmooth metricPrincipalDefectCurvCoeff)

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

theorem ricciDeTurck_remainder_path_pairing_h5_uniform_bound
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∀ {eta : ℝ}, 0 < eta →
      ∃ delta2 R2 : ℝ,
        0 < delta2 ∧ delta2 ≤ 1 / 3 ∧ 0 < R2 ∧ R2 ≤ 1 ∧
        ∀ g : SmoothRiemannianMetric I M,
          MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
          (∀ a : ℕ, a ≤ 3 →
            MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
          ∃ G : ℝ, 0 ≤ G ∧
            ∀ (T : SmoothCcTensor g 0 2)
              (_hTsymm : ∀ (x : M) (u v : TangentSpace I x),
                ccTensorBilin (I := I) g T x u v =
                  ccTensorBilin (I := I) g T x v u)
              {delta : ℝ}, delta ≤ delta2 → 0 ≤ delta →
              ∀ (hdelta_lt : delta < 1)
                (hdelta : gFibreOpBound (I := I) (M := M) g
                  (ccTensorBilinSymm (I := I) g T) delta)
                (hdeltaZ : gFibreOpBound (I := I) (M := M) g
                  (ccTensorBilinSymm (I := I) g
                    (0 : SmoothCcTensor g 0 2)) delta)
                {R : ℝ}, 0 ≤ R → R ≤ R2 →
              ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ R →
              let P0 := ricciDeTurckRemainderZeroOrderPathIntegral (I := I) (M := M) g gBase T 0
                hdelta_lt hdelta hdelta_lt hdeltaZ
              let P2 := rhsTopPathIntegral (I := I) (M := M) g T 0
                hdelta_lt hdelta hdelta_lt hdeltaZ
              let K0 := metricPrincipalDefectCurvCoeff (I := I) g g
              let LT := oneMinusConnLapSmooth (I := I) g 0 2 T
              let HT := iteratedCovGrad (I := I) g 0 2 2 T
              let HLT := iteratedCovGrad (I := I) g 0 2 2 LT
              let B02 :=
                oneMinusConnLapSmooth (I := I) g 0 2
                    (operatorFieldApply (I := I) (M := M) g 2 2 P0 T) +
                  (oneMinusConnLapSmooth (I := I) g 0 2
                      (operatorFieldApply (I := I) (M := M) g 4 2 P2 HT) -
                    operatorFieldApply (I := I) (M := M) g 4 2 P2 HLT)
              let V := oneMinusConnLapSmooth (I := I) g 0 2
                (oneMinusConnLapSmooth (I := I) g 0 2 LT)
              2 * |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun
                    (B02 + operatorFieldApply (I := I) (M := M) g 2 2 K0 LT).toFun| ≤
                eta * ‖ccTensorToHs (I := I) (M := M) g 2 (5 : ℝ) T‖ ^ 2 +
                  G *
                    (‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 +
                      ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 2 *
                        ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 +
                      ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 4) := by
  intro eta heta
  obtain ⟨delta2, R2, hdelta2, hdelta2third, hR2, hR2one, hpoint⟩ :=
    ricciDeTurck_remainder_pairing_h5_uniform_bound (I := I) (M := M) hDim gBase hΛ heta
  refine ⟨delta2, R2, hdelta2, hdelta2third, hR2, hR2one, ?_⟩
  intro g hEq hjet
  obtain ⟨G, hG, hpointG⟩ := hpoint g hEq hjet
  refine ⟨G, hG, ?_⟩
  intro T hTsymm delta hdelta_le hdelta0 hdelta_lt hdelta hdeltaZ R hR hRle hT2
  let P0 := ricciDeTurckRemainderZeroOrderPathIntegral (I := I) (M := M) g gBase T 0
    hdelta_lt hdelta hdelta_lt hdeltaZ
  let P2 := rhsTopPathIntegral (I := I) (M := M) g T 0
    hdelta_lt hdelta hdelta_lt hdeltaZ
  let K0 := metricPrincipalDefectCurvCoeff (I := I) g g
  let LT := oneMinusConnLapSmooth (I := I) g 0 2 T
  let HT := iteratedCovGrad (I := I) g 0 2 2 T
  let HLT := iteratedCovGrad (I := I) g 0 2 2 LT
  let B02 :=
    oneMinusConnLapSmooth (I := I) g 0 2
        (operatorFieldApply (I := I) (M := M) g 2 2 P0 T) +
      (oneMinusConnLapSmooth (I := I) g 0 2
          (operatorFieldApply (I := I) (M := M) g 4 2 P2 HT) -
        operatorFieldApply (I := I) (M := M) g 4 2 P2 HLT)
  let V := oneMinusConnLapSmooth (I := I) g 0 2
    (oneMinusConnLapSmooth (I := I) g 0 2 LT)
  let Js := fun s : ℝ =>
    let gs := metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s
    let R0s := rhsDecomposition0 (I := I) (M := M) g gBase T hdelta hdeltaZ s
    let Qs := fun U : SmoothCcTensor g 0 2 =>
      ricciDeTurckTopOrderBilinearPairingCoefficient (I := I) (M := M) g T U hdelta hdeltaZ
        ricciDecompositionQA ricciDecompositionQB lieDecompositionQ lieDecompositionEps s
    let Zs := operatorFieldApply (I := I) (M := M) g 2 2 (Qs T) T
    let PairComms := oneMinusConnLapSmooth (I := I) g 0 2 Zs -
      operatorFieldApply (I := I) (M := M) g 2 2 (Qs LT) T -
      operatorFieldApply (I := I) (M := M) g 2 2 (Qs T) LT + Zs
    let Cs := deTurckMetricPrincipalDefectTotal (I := I) (M := M) g gs -
      deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g
    oneMinusConnLapSmooth (I := I) g 0 2
        (operatorFieldApply (I := I) (M := M) g 2 2 (R0s + K0) T) +
      PairComms +
      (oneMinusConnLapSmooth (I := I) g 0 2
          (operatorFieldApply (I := I) (M := M) g 4 2 Cs HT) -
        operatorFieldApply (I := I) (M := M) g 4 2 Cs HLT) - Zs
  let Crosss := fun s : ℝ =>
    let Qs := fun U : SmoothCcTensor g 0 2 =>
      ricciDeTurckTopOrderBilinearPairingCoefficient (I := I) (M := M) g T U hdelta hdeltaZ
        ricciDecompositionQA ricciDecompositionQB lieDecompositionQ lieDecompositionEps s
    operatorFieldApply (I := I) (M := M) g 2 2 (Qs LT) T +
      operatorFieldApply (I := I) (M := M) g 2 2 (Qs T) LT
  let f : ℝ → ℝ := fun s => Inner.inner ℝ V (Js s + Crosss s)
  let Cb : ℝ :=
    eta * ‖ccTensorToHs (I := I) (M := M) g 2 (5 : ℝ) T‖ ^ 2 +
      G *
        (‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 +
          ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 2 *
            ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 +
          ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 4)
  obtain ⟨hpair, hfInt⟩ :=
    centeredPathPairing_eq_intervalIntegral_and_intervalIntegrable
      (I := I) (M := M) g gBase T V hTsymm hdelta_lt hdelta hdeltaZ
  have hfInt' : IntervalIntegrable f volume 0 1 := by
    simpa only [f, Js, Crosss, V, LT, HT, HLT, K0] using hfInt
  have hpointwise : ∀ s ∈ Set.Icc (0 : ℝ) 1, 2 * |f s| ≤ Cb := by
    intro s hs
    simpa only [f, Cb, Js, Crosss, V, LT, HT, HLT, K0,
      SmoothCcTensor.inner_def] using
      hpointG T hTsymm hdelta_le hdelta0 hdelta hdeltaZ hs hR hRle hT2
  have habs := intervalIntegral.abs_integral_le_integral_abs
    (μ := volume) (f := f) (a := (0 : ℝ)) (b := 1) (by norm_num)
  have hmono : (∫ s in (0 : ℝ)..1, 2 * |f s|) ≤
      ∫ _s in (0 : ℝ)..1, Cb := by
    exact intervalIntegral.integral_mono_on (by norm_num)
      (hfInt'.abs.const_mul 2) _root_.intervalIntegrable_const hpointwise
  change 2 * |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun
      (B02 + operatorFieldApply (I := I) (M := M) g 2 2 K0 LT).toFun| ≤ Cb
  calc
    2 * |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun
        (B02 + operatorFieldApply (I := I) (M := M) g 2 2 K0 LT).toFun| =
        2 * |∫ s in (0 : ℝ)..1, f s| := by
      rw [← SmoothCcTensor.inner_def]
      generalize hleft : Inner.inner ℝ V
        (B02 + operatorFieldApply (I := I) (M := M) g 2 2 K0 LT) = lhs
        at hpair ⊢
      generalize hright : (∫ s in (0 : ℝ)..1, f s) = rhs at hpair ⊢
      exact congrArg (fun z : ℝ => 2 * |z|) hpair
    _ ≤ 2 * (∫ s in (0 : ℝ)..1, |f s|) :=
      mul_le_mul_of_nonneg_left habs (by norm_num)
    _ = ∫ s in (0 : ℝ)..1, 2 * |f s| := by
      rw [intervalIntegral.integral_const_mul]
    _ ≤ ∫ _s in (0 : ℝ)..1, Cb := hmono
    _ = Cb := by
      rw [intervalIntegral.integral_const]
      norm_num

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Pairing/TopOrderPathH5Bounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Pairing/LowerScaleFifthOrderBounds.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle intervalIntegral
open scoped Manifold Topology ContDiff BigOperators RealInnerProductSpace

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Sobolev (iteratedCovGrad)
open DifferentialGeometry.Analysis.Spectral
  (operatorFieldApply ccTensorToHs ccTensorToHs_smul ccToHs_norm_mono
    deTurckMetricPrincipalDefectTotal oneMinusConnLapSmooth metricPrincipalDefectCurvCoeff)

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

theorem exists_uniform_lower_scale_h5_pairing_bound_with_caps
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∀ {eta : ℝ}, 0 < eta →
      ∃ delta0 : ℝ,
        0 < delta0 ∧ delta0 ≤ 1 / 3 ∧
        ∀ {delta : ℝ}, 0 < delta → delta ≤ delta0 →
        ∃ R0 : ℝ, 0 < R0 ∧ R0 ≤ 1 ∧
        ∀ g : SmoothRiemannianMetric I M,
          MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
          (∀ a : ℕ, a ≤ 3 →
            MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
          ∃ G : ℝ, 0 ≤ G ∧
            ∀ (T : SmoothCcTensor g 0 2)
              (_hTsymm : ∀ (x : M) (u v : TangentSpace I x),
                ccTensorBilin (I := I) g T x u v =
                  ccTensorBilin (I := I) g T x v u)
              (hdelta_lt : delta < 1)
              (hdelta : gFibreOpBound (I := I) (M := M) g
                (ccTensorBilinSymm (I := I) g T) delta)
              (hdeltaZ : gFibreOpBound (I := I) (M := M) g
                (ccTensorBilinSymm (I := I) g
                  (0 : SmoothCcTensor g 0 2)) delta)
              {R : ℝ}, 0 ≤ R → R ≤ R0 →
              ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ R →
              let A := lowerScaleActionCoefficients (I := I) (M := M) g gBase T
                hdelta_lt hdelta hdeltaZ
              let V := oneMinusConnLapSmooth (I := I) g 0 2
                (oneMinusConnLapSmooth (I := I) g 0 2
                  (oneMinusConnLapSmooth (I := I) g 0 2 T))
              2 * |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun
                    (oneMinusConnLapSmooth (I := I) g 0 2
                      (A.secondOrderAction (I := I) (M := M) T +
                        A.firstOrderAction (I := I) (M := M) T)).toFun| ≤
                eta * ‖ccTensorToHs (I := I) (M := M) g 2 (5 : ℝ) T‖ ^ 2 +
                  G *
                    (‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 +
                      ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 2 *
                        ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 +
                      ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 4) := by
  intro eta heta
  let e : ℝ := eta / 3
  have he : 0 < e := by dsimp only [e]; positivity
  obtain ⟨delta0, Re, hdelta0, hdelta0third, hRe, hReone, hedge⟩ :=
    ricciDeTurck_remainder_path_pairing_h5_uniform_bound (I := I) (M := M) hDim gBase hΛ he
  refine ⟨delta0, hdelta0, hdelta0third, ?_⟩
  intro delta hdelta hdelta_le
  have hdeltathird : delta ≤ 1 / 3 := hdelta_le.trans hdelta0third
  obtain ⟨Gl, hGl, hlow⟩ :=
    low1_pair_h5_uniform (I := I) (M := M) hDim gBase hΛ
      hdelta.le hdeltathird he
  obtain ⟨Rt0, Ct, hRt0, hCt, htop⟩ :=
    top_pair_h5_uniform (I := I) (M := M) hDim gBase hΛ
  let Dt : ℝ := 2 * (Ct + 1)
  have hDt : 0 < Dt := by dsimp only [Dt]; positivity
  let Rt : ℝ := min Rt0 (e / Dt)
  have hRt : 0 < Rt := by
    dsimp only [Rt]
    exact lt_min hRt0 (div_pos he hDt)
  let R0 : ℝ := min Re Rt
  have hR0 : 0 < R0 := by
    dsimp only [R0]
    exact lt_min hRe hRt
  have hR0one : R0 ≤ 1 := (min_le_left Re Rt).trans hReone
  refine ⟨R0, hR0, hR0one, ?_⟩
  intro g hEq hjet
  obtain ⟨Ge, hGe, hedgeG⟩ := hedge g hEq hjet
  obtain ⟨Fl, hFl, hlowF⟩ := hlow g hEq hjet
  let G : ℝ := Ge + Gl + Fl
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  refine ⟨G, hG, ?_⟩
  intro T hTsymm hdelta_lt hdeltaT hdeltaZ R hR hRR0 hT2
  let A := lowerScaleActionCoefficients (I := I) (M := M) g gBase T
    hdelta_lt hdeltaT hdeltaZ
  let P0 := ricciDeTurckRemainderZeroOrderPathIntegral (I := I) (M := M) g gBase T 0
    hdelta_lt hdeltaT hdelta_lt hdeltaZ
  let P1 := ricciDeTurckRemainderFirstOrderPathIntegral (I := I) (M := M) g gBase T 0
    hdelta_lt hdeltaT hdelta_lt hdeltaZ
  let P2 := rhsTopPathIntegral (I := I) (M := M) g T 0
    hdelta_lt hdeltaT hdelta_lt hdeltaZ
  let Φ0 := deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g
  let K0 := metricPrincipalDefectCurvCoeff (I := I) g g
  let LT := oneMinusConnLapSmooth (I := I) g 0 2 T
  let HT := iteratedCovGrad (I := I) g 0 2 2 T
  let HLT := iteratedCovGrad (I := I) g 0 2 2 LT
  let B02 :=
    oneMinusConnLapSmooth (I := I) g 0 2
        (operatorFieldApply (I := I) (M := M) g 2 2 P0 T) +
      (oneMinusConnLapSmooth (I := I) g 0 2
          (operatorFieldApply (I := I) (M := M) g 4 2 P2 HT) -
        operatorFieldApply (I := I) (M := M) g 4 2 P2 HLT)
  let Y1 := oneMinusConnLapSmooth (I := I) g 0 2
    (operatorFieldApply (I := I) (M := M) g 3 2 P1
      (iteratedCovGrad (I := I) g 0 2 1 T))
  let Y2 := operatorFieldApply (I := I) (M := M) g 4 2 (P2 - Φ0) HLT
  let X := B02 + operatorFieldApply (I := I) (M := M) g 2 2 K0 LT
  let V := oneMinusConnLapSmooth (I := I) g 0 2
    (oneMinusConnLapSmooth (I := I) g 0 2 LT)
  let y : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖
  let q : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖
  let z : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (5 : ℝ) T‖
  let P : ℝ := q ^ 2 + y ^ 2 * q ^ 2 + y ^ 4
  have hy : 0 ≤ y := norm_nonneg _
  have hq : 0 ≤ q := norm_nonneg _
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hRRe : R ≤ Re := hRR0.trans (min_le_left _ _)
  have hRRt : R ≤ Rt := hRR0.trans (min_le_right _ _)
  have hRRt0 : R ≤ Rt0 := hRRt.trans (min_le_left _ _)
  have hRRsmall : R ≤ e / Dt := hRRt.trans (min_le_right _ _)
  have hDtR : R * Dt ≤ e := (le_div_iff₀ hDt).mp hRRsmall
  have htopCoeff : 2 * (Ct * R) ≤ e := by
    dsimp only [Dt] at hDtR
    nlinarith
  have hcenter := hedgeG T hTsymm (delta := delta) hdelta_le hdelta.le
    hdelta_lt hdeltaT hdeltaZ hR hRRe hT2
  have hRone : R ≤ 1 := hRR0.trans hR0one
  have hlow1 := hlowF T hTsymm hdeltaT hdeltaZ (hT2.trans hRone)
  have hzero : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
      (0 : SmoothCcTensor g 0 2)‖ ≤ R := by
    rw [show (0 : SmoothCcTensor g 0 2) =
        (0 : ℝ) • (0 : SmoothCcTensor g 0 2) from (zero_smul ℝ _).symm,
      ccTensorToHs_smul, zero_smul, norm_zero]
    exact hR
  have htop0 := htop g hEq hjet T (0 : SmoothCcTensor g 0 2)
    hdelta_lt hdeltaT hdelta_lt hdeltaZ hR hRRt0 hT2 hzero T
  have hnf := oneMinusConnectionLaplacian_lowerScaleActionCoefficients_eq_path_terms (I := I) (M := M) g gBase T hTsymm
    hdeltathird hdelta.le hdeltaT hdeltaZ
  have hdecomp :
      oneMinusConnLapSmooth (I := I) g 0 2
          (A.secondOrderAction (I := I) (M := M) T + A.firstOrderAction (I := I) (M := M) T) =
        X + Y1 + Y2 := by
    dsimp only [A, X, Y1, Y2, B02, P0, P1, P2, Φ0, K0, LT, HT, HLT]
    dsimp only at hnf
    rw [sub_eq_iff_eq_add] at hnf
    rw [hnf]
    module
  have htri :
      2 * |Inner.inner ℝ V (X + Y1 + Y2)| ≤
        2 * |Inner.inner ℝ V X| +
          2 * |Inner.inner ℝ V Y1| +
            2 * |Inner.inner ℝ V Y2| := by
    rw [inner_add_right, inner_add_right]
    nlinarith [abs_add_le (Inner.inner ℝ V X) (Inner.inner ℝ V Y1),
      abs_add_le (Inner.inner ℝ V X + Inner.inner ℝ V Y1)
        (Inner.inner ℝ V Y2)]
  have hcenter' : 2 * |Inner.inner ℝ V X| ≤ e * z ^ 2 + Ge * P := by
    simpa only [V, X, B02, P0, P2, K0, LT, HT, HLT, y, q, z, P,
      SmoothCcTensor.inner_def] using hcenter
  have hlow1' : 2 * |Inner.inner ℝ V Y1| ≤
      e * z ^ 2 + Gl * q ^ 2 +
        Fl * (y ^ 2 + y ^ 2 * q ^ 2 + y ^ 4) := by
    simpa only [V, Y1, P1, LT, y, q, z, SmoothCcTensor.inner_def] using hlow1
  have htop0' : 2 * |Inner.inner ℝ V Y2| ≤ e * z ^ 2 := by
    have htop0raw : |Inner.inner ℝ V Y2| ≤ Ct * R * z ^ 2 := by
      simpa only [V, Y2, P2, Φ0, LT, HLT, z,
        SmoothCcTensor.inner_def] using htop0
    calc
      2 * |Inner.inner ℝ V Y2| ≤ 2 * (Ct * R * z ^ 2) :=
        mul_le_mul_of_nonneg_left htop0raw (by norm_num)
      _ = (2 * (Ct * R)) * z ^ 2 := by ring
      _ ≤ e * z ^ 2 :=
        mul_le_mul_of_nonneg_right htopCoeff (sq_nonneg z)
  have hyq : y ≤ q := by
    dsimp only [y, q]
    exact ccToHs_norm_mono (I := I) (M := M) g 2 (by norm_num) T
  have hy2q2 : y ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ hy hyq 2
  have hlowShape : y ^ 2 + y ^ 2 * q ^ 2 + y ^ 4 ≤ P := by
    dsimp only [P]
    linarith
  change 2 * |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun
      (oneMinusConnLapSmooth (I := I) g 0 2
        (A.secondOrderAction (I := I) (M := M) T + A.firstOrderAction (I := I) (M := M) T)).toFun| ≤
    eta * z ^ 2 + G * P
  rw [hdecomp, ← SmoothCcTensor.inner_def]
  calc
    2 * |Inner.inner ℝ
          (oneMinusConnLapSmooth (I := I) g 0 2
            (oneMinusConnLapSmooth (I := I) g 0 2 LT)) (X + Y1 + Y2)| ≤
        2 * |Inner.inner ℝ V X| +
          2 * |Inner.inner ℝ V Y1| + 2 * |Inner.inner ℝ V Y2| := by
      simpa only [V] using htri
    _ ≤ (e * z ^ 2 + Ge * P) +
          (e * z ^ 2 + Gl * q ^ 2 +
            Fl * (y ^ 2 + y ^ 2 * q ^ 2 + y ^ 4)) +
          e * z ^ 2 := by
      gcongr
    _ ≤ eta * z ^ 2 + G * P := by
      have hqP : q ^ 2 ≤ P := by
        dsimp only [P]
        calc
          q ^ 2 ≤ q ^ 2 + y ^ 2 * q ^ 2 :=
            le_add_of_nonneg_right (mul_nonneg (sq_nonneg y) (sq_nonneg q))
          _ ≤ q ^ 2 + y ^ 2 * q ^ 2 + y ^ 4 :=
            le_add_of_nonneg_right (by positivity)
      have hGlP := mul_le_mul_of_nonneg_left hqP hGl
      have hFlP := mul_le_mul_of_nonneg_left hlowShape hFl
      dsimp only [e, G]
      linarith [mul_nonneg hGe hP]

theorem exists_uniform_lower_scale_h5_pairing_bound
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∀ {eta : ℝ}, 0 < eta →
      ∃ delta R0 : ℝ,
        0 < delta ∧ delta ≤ 1 / 3 ∧ 0 < R0 ∧ R0 ≤ 1 ∧
        ∀ g : SmoothRiemannianMetric I M,
          MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
          (∀ a : ℕ, a ≤ 3 →
            MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
          ∃ G : ℝ, 0 ≤ G ∧
            ∀ (T : SmoothCcTensor g 0 2)
              (_hTsymm : ∀ (x : M) (u v : TangentSpace I x),
                ccTensorBilin (I := I) g T x u v =
                  ccTensorBilin (I := I) g T x v u)
              (hdelta_lt : delta < 1)
              (hdelta : gFibreOpBound (I := I) (M := M) g
                (ccTensorBilinSymm (I := I) g T) delta)
              (hdeltaZ : gFibreOpBound (I := I) (M := M) g
                (ccTensorBilinSymm (I := I) g
                  (0 : SmoothCcTensor g 0 2)) delta)
              {R : ℝ}, 0 ≤ R → R ≤ R0 →
              ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ R →
              let A := lowerScaleActionCoefficients (I := I) (M := M) g gBase T
                hdelta_lt hdelta hdeltaZ
              let V := oneMinusConnLapSmooth (I := I) g 0 2
                (oneMinusConnLapSmooth (I := I) g 0 2
                  (oneMinusConnLapSmooth (I := I) g 0 2 T))
              2 * |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun
                    (oneMinusConnLapSmooth (I := I) g 0 2
                      (A.secondOrderAction (I := I) (M := M) T +
                        A.firstOrderAction (I := I) (M := M) T)).toFun| ≤
                eta * ‖ccTensorToHs (I := I) (M := M) g 2 (5 : ℝ) T‖ ^ 2 +
                  G *
                    (‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 +
                      ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 2 *
                        ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 +
                      ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 4) := by
  intro eta heta
  obtain ⟨delta, hdelta, hdeltathird, hpair⟩ :=
    exists_uniform_lower_scale_h5_pairing_bound_with_caps (I := I) (M := M) hDim gBase hΛ heta
  obtain ⟨R0, hR0, hR0one, hpair0⟩ := hpair hdelta le_rfl
  exact ⟨delta, R0, hdelta, hdeltathird, hR0, hR0one, hpair0⟩

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Pairing/LowerScaleFifthOrderBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Pairing/GalerkinSobolevFourBounds.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators RealInnerProductSpace

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral hiding TensorEigenIdx
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral
  (ccTensorToHs finiteEigenComboHs finiteEigenComboHs_coeff oneMinusConnLapSmoothIter
    norm_ccHs_eq_smoothHs oneMinusConnLapSmoothIter_succ
    oneMinusConnLapSmoothIter_zero smoothCcToTensorHs)

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

theorem galerkin_background_action_sobolev_four_pairing_bound_for_smaller_metric_perturbations
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∀ {eta : ℝ}, 0 < eta →
      ∃ delta0 : ℝ,
        0 < delta0 ∧ delta0 ≤ 1 / 3 ∧
        ∀ {delta : ℝ}, 0 < delta → delta ≤ delta0 →
        ∃ R0 : ℝ, 0 < R0 ∧ R0 ≤ 1 ∧
        ∀ g : SmoothRiemannianMetric I M,
          MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
          (∀ a : ℕ, a ≤ 3 →
            MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
          ∃ G : ℝ, 0 ≤ G ∧
            ∀ {R : ℝ} (hR : 0 ≤ R) (_hRR0 : R ≤ R0)
              (hdelta_lt : delta < 1)
              (hreal : ∀ T : SmoothCcTensor g 0 2,
                ‖smoothCcToTensorHs (I := I) (M := M) g
                    (((1 : ℕ) : ℝ) + 1) T‖ ≤ R →
                  gFibreOpBound (I := I) (M := M) g
                    (ccTensorBilinSymm (I := I) g T) delta),
              ∀ (F : Finset (TensorEigenIdx (I := I) (M := M) g 0 2))
                (c : TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ),
                let theta : ℝ := min 1
                  (R / ‖galerkinLowView (I := I) (M := M) g 1
                    (finiteEigenComboHs (I := I) (M := M) g F c
                      (((1 : ℕ) : ℝ) + 2))‖)
                let E3 : ℝ := ∑ i ∈ F,
                  tensorSobolevWeight (I := I) (M := M) i (3 : ℝ) * (c i) ^ 2
                let E4 : ℝ := ∑ i ∈ F,
                  tensorSobolevWeight (I := I) (M := M) i (4 : ℝ) * (c i) ^ 2
                let E5 : ℝ := ∑ i ∈ F,
                  tensorSobolevWeight (I := I) (M := M) i (5 : ℝ) * (c i) ^ 2
                2 * |theta * (∑ i ∈ F,
                    tensorSobolevWeight (I := I) (M := M) i (4 : ℝ) *
                      (c i * (galerkinActionVectorBackground (I := I) (M := M) g gBase
                        hR hdelta_lt hreal F c).coeff i))| ≤
                  eta * E5 + G * (E4 + E3 * E4 + E3 ^ 2) := by
  intro eta heta
  obtain ⟨delta0, hdelta0, hdelta0third, hpair⟩ :=
    exists_uniform_lower_scale_h5_pairing_bound_with_caps (I := I) (M := M) hDim gBase hΛ heta
  refine ⟨delta0, hdelta0, hdelta0third, ?_⟩
  intro delta hdelta hdelta_le
  obtain ⟨R0, hR0, hR0one, hpair0⟩ := hpair hdelta hdelta_le
  have hdeltathird : delta ≤ 1 / 3 := hdelta_le.trans hdelta0third
  refine ⟨R0, hR0, hR0one, ?_⟩
  intro g hEq hjet
  obtain ⟨G, hG, hpairG⟩ := hpair0 g hEq hjet
  refine ⟨G, hG, ?_⟩
  intro R hR hRR0 hdelta_lt hreal F c
  let theta : ℝ := min 1
    (R / ‖galerkinLowView (I := I) (M := M) g 1
      (finiteEigenComboHs (I := I) (M := M) g F c
        (((1 : ℕ) : ℝ) + 2))‖)
  let T : SmoothCcTensor g 0 2 :=
    ccTensor02Symm (I := I) (M := M) g
      (galerkinCoreRep (I := I) (M := M) g R F c)
  let hT := galerkinRepFib (I := I) (M := M) g hR hreal F c
  let hZ := zeroMetricPerturbation_fibre_bound (I := I) (M := M) g hR hreal
  let E3 : ℝ := ∑ i ∈ F,
    tensorSobolevWeight (I := I) (M := M) i (3 : ℝ) * (c i) ^ 2
  let E4 : ℝ := ∑ i ∈ F,
    tensorSobolevWeight (I := I) (M := M) i (4 : ℝ) * (c i) ^ 2
  let E5 : ℝ := ∑ i ∈ F,
    tensorSobolevWeight (I := I) (M := M) i (5 : ℝ) * (c i) ^ 2
  have hE3 : 0 ≤ E3 := by
    dsimp only [E3]
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (tensorSobolevWeight_nonneg (I := I) (M := M) i 3)
        (sq_nonneg (c i))
  have hE4 : 0 ≤ E4 := by
    dsimp only [E4]
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (tensorSobolevWeight_nonneg (I := I) (M := M) i 4)
        (sq_nonneg (c i))
  have hE5 : 0 ≤ E5 := by
    dsimp only [E5]
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (tensorSobolevWeight_nonneg (I := I) (M := M) i 5)
        (sq_nonneg (c i))
  have hT2smooth :
      ‖smoothCcToTensorHs (I := I) (M := M) g (2 : ℝ) T‖ ≤ R := by
    have hraw := symm_h2_of_state (I := I) (M := M) g
      (galerkinCoreRep (I := I) (M := M) g R F c)
      (galerkinCoreRep_ball (I := I) (M := M) g hR F c)
    rw [show (2 : ℝ) = (((1 : ℕ) : ℝ) + 1) by norm_num]
    simpa only [T] using hraw
  have hT2 : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ R := by
    rw [norm_ccHs_eq_smoothHs]
    exact hT2smooth
  have hTsymm : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g T x u v =
        ccTensorBilin (I := I) g T x v u := by
    apply bilin_symm_of_ccTensor02Symm (I := I) (M := M) g
    dsimp only [T]
    exact ccTensor02Symm_idem (I := I) (M := M) g _
  have hmain := hpairG T hTsymm hdelta_lt hT hZ hR hRR0 hT2
  have hdiag := galerkinTermPair4_diag (I := I) (M := M) g gBase hR
    hdelta_lt hdelta.le hdeltathird hreal F c
  have hT3 : ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ≤
      Real.sqrt E3 := by
    rw [norm_ccHs_eq_smoothHs]
    simpa only [T, E3] using galerkinRepHs_le (I := I) (M := M) g 3 hR F c
  have hT4 : ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ≤
      Real.sqrt E4 := by
    rw [norm_ccHs_eq_smoothHs]
    simpa only [T, E4] using galerkinRepHs_le (I := I) (M := M) g 4 hR F c
  have hT5 : ‖ccTensorToHs (I := I) (M := M) g 2 (5 : ℝ) T‖ ≤
      Real.sqrt E5 := by
    rw [norm_ccHs_eq_smoothHs]
    simpa only [T, E5] using galerkinRepHs_le (I := I) (M := M) g 5 hR F c
  have hT3sq : ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 2 ≤ E3 := by
    calc
      _ ≤ (Real.sqrt E3) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hT3 2
      _ = E3 := Real.sq_sqrt hE3
  have hT4sq : ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 ≤ E4 := by
    calc
      _ ≤ (Real.sqrt E4) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hT4 2
      _ = E4 := Real.sq_sqrt hE4
  have hT5sq : ‖ccTensorToHs (I := I) (M := M) g 2 (5 : ℝ) T‖ ^ 2 ≤ E5 := by
    calc
      _ ≤ (Real.sqrt E5) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hT5 2
      _ = E5 := Real.sq_sqrt hE5
  have hT34 :
      ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 2 *
          ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 ≤ E3 * E4 :=
    mul_le_mul hT3sq hT4sq (sq_nonneg _) hE3
  have hT3four : ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 4 ≤
      E3 ^ 2 := by
    nlinarith [sq_nonneg
      (‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 2 - E3)]
  have hrhs :
      eta * ‖ccTensorToHs (I := I) (M := M) g 2 (5 : ℝ) T‖ ^ 2 +
          G * (‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 +
            ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 2 *
              ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 +
            ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 4) ≤
        eta * E5 + G * (E4 + E3 * E4 + E3 ^ 2) := by
    exact add_le_add (mul_le_mul_of_nonneg_left hT5sq heta.le)
      (mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add hT4sq hT34) hT3four) hG)
  change 2 * |theta * (∑ i ∈ F,
      tensorSobolevWeight (I := I) (M := M) i (4 : ℝ) *
        (c i * (galerkinActionVectorBackground (I := I) (M := M) g gBase hR
          hdelta_lt hreal F c).coeff i))| ≤
    eta * E5 + G * (E4 + E3 * E4 + E3 ^ 2)
  calc
    _ = 2 * |tensorL2Inner (I := I) (M := M) g 0 2
        (oneMinusConnLapSmoothIter (I := I) g 0 2 3 T).toFun
        (oneMinusConnLapSmoothIter (I := I) g 0 2 1
          ((lowerScaleActionCoefficients (I := I) (M := M) g gBase T
            hdelta_lt hT hZ).secondOrderAction (I := I) (M := M) T +
            (lowerScaleActionCoefficients (I := I) (M := M) g gBase T
              hdelta_lt hT hZ).firstOrderAction (I := I) (M := M) T)).toFun| := by
      rw [hdiag]
    _ ≤ eta * ‖ccTensorToHs (I := I) (M := M) g 2 (5 : ℝ) T‖ ^ 2 +
          G * (‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 +
            ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 2 *
              ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 +
            ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 4) := by
      simpa only [oneMinusConnLapSmoothIter_succ,
        oneMinusConnLapSmoothIter_zero] using hmain
    _ ≤ eta * E5 + G * (E4 + E3 * E4 + E3 ^ 2) := hrhs

theorem galerkin_background_action_sobolev_four_pairing_bound
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∀ {eta : ℝ}, 0 < eta →
      ∃ delta R0 : ℝ,
        0 < delta ∧ delta ≤ 1 / 3 ∧ 0 < R0 ∧ R0 ≤ 1 ∧
        ∀ g : SmoothRiemannianMetric I M,
          MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
          (∀ a : ℕ, a ≤ 3 →
            MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
          ∃ G : ℝ, 0 ≤ G ∧
            ∀ {R : ℝ} (hR : 0 ≤ R) (_hRR0 : R ≤ R0)
              (hdelta_lt : delta < 1)
              (hreal : ∀ T : SmoothCcTensor g 0 2,
                ‖smoothCcToTensorHs (I := I) (M := M) g
                    (((1 : ℕ) : ℝ) + 1) T‖ ≤ R →
                  gFibreOpBound (I := I) (M := M) g
                    (ccTensorBilinSymm (I := I) g T) delta),
              ∀ (F : Finset (TensorEigenIdx (I := I) (M := M) g 0 2))
                (c : TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ),
                let theta : ℝ := min 1
                  (R / ‖galerkinLowView (I := I) (M := M) g 1
                    (finiteEigenComboHs (I := I) (M := M) g F c
                      (((1 : ℕ) : ℝ) + 2))‖)
                let E3 : ℝ := ∑ i ∈ F,
                  tensorSobolevWeight (I := I) (M := M) i (3 : ℝ) * (c i) ^ 2
                let E4 : ℝ := ∑ i ∈ F,
                  tensorSobolevWeight (I := I) (M := M) i (4 : ℝ) * (c i) ^ 2
                let E5 : ℝ := ∑ i ∈ F,
                  tensorSobolevWeight (I := I) (M := M) i (5 : ℝ) * (c i) ^ 2
                2 * |theta * (∑ i ∈ F,
                    tensorSobolevWeight (I := I) (M := M) i (4 : ℝ) *
                      (c i * (galerkinActionVectorBackground (I := I) (M := M) g gBase
                        hR hdelta_lt hreal F c).coeff i))| ≤
                  eta * E5 + G * (E4 + E3 * E4 + E3 ^ 2) := by
  intro eta heta
  obtain ⟨delta, hdelta, hdeltathird, hpair⟩ :=
    galerkin_background_action_sobolev_four_pairing_bound_for_smaller_metric_perturbations (I := I) (M := M) hDim gBase hΛ heta
  obtain ⟨R0, hR0, hR0one, hpair0⟩ := hpair hdelta le_rfl
  exact ⟨delta, R0, hdelta, hdeltathird, hR0, hR0one, hpair0⟩

theorem galerkin_background_action_sobolev_four_pairing_bound_of_low_view_norm_le_for_smaller_perturbations
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∀ {eta : ℝ}, 0 < eta →
      ∃ delta0 : ℝ,
        0 < delta0 ∧ delta0 ≤ 1 / 3 ∧
        ∀ {delta : ℝ}, 0 < delta → delta ≤ delta0 →
        ∃ R0 : ℝ, 0 < R0 ∧ R0 ≤ 1 ∧
        ∀ g : SmoothRiemannianMetric I M,
          MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
          (∀ a : ℕ, a ≤ 3 →
            MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
          ∃ G : ℝ, 0 ≤ G ∧
            ∀ {R : ℝ} (hR : 0 ≤ R) (_hRR0 : R ≤ R0)
              (hdelta_lt : delta < 1)
              (hreal : ∀ T : SmoothCcTensor g 0 2,
                ‖smoothCcToTensorHs (I := I) (M := M) g
                    (((1 : ℕ) : ℝ) + 1) T‖ ≤ R →
                  gFibreOpBound (I := I) (M := M) g
                    (ccTensorBilinSymm (I := I) g T) delta),
              ∀ (F : Finset (TensorEigenIdx (I := I) (M := M) g 0 2))
                (c : TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ),
                ‖galerkinLowView (I := I) (M := M) g 1
                    (finiteEigenComboHs (I := I) (M := M) g F c
                      (((1 : ℕ) : ℝ) + 2))‖ ≤ R →
                2 * |∑ i ∈ F,
                    tensorSobolevWeight (I := I) (M := M) i (4 : ℝ) *
                      (c i * (galerkinActionVectorBackground (I := I) (M := M) g gBase
                        hR hdelta_lt hreal F c).coeff i)| ≤
                  eta * (∑ i ∈ F,
                    tensorSobolevWeight (I := I) (M := M) i (5 : ℝ) * (c i) ^ 2) +
                  G * ((∑ i ∈ F,
                    tensorSobolevWeight (I := I) (M := M) i (4 : ℝ) * (c i) ^ 2) +
                    (∑ i ∈ F,
                      tensorSobolevWeight (I := I) (M := M) i (3 : ℝ) *
                        (c i) ^ 2) *
                      (∑ i ∈ F,
                        tensorSobolevWeight (I := I) (M := M) i (4 : ℝ) *
                          (c i) ^ 2) +
                    (∑ i ∈ F,
                      tensorSobolevWeight (I := I) (M := M) i (3 : ℝ) *
                        (c i) ^ 2) ^ 2) := by
  intro eta heta
  obtain ⟨delta0, hdelta0, hdelta0third, hpair⟩ :=
    galerkin_background_action_sobolev_four_pairing_bound_for_smaller_metric_perturbations (I := I) (M := M) hDim gBase hΛ heta
  refine ⟨delta0, hdelta0, hdelta0third, ?_⟩
  intro delta hdelta hdelta_le
  obtain ⟨R0, hR0, hR0one, hpair0⟩ := hpair hdelta hdelta_le
  refine ⟨R0, hR0, hR0one, ?_⟩
  intro g hEq hjet
  obtain ⟨G, hG, hpairG⟩ := hpair0 g hEq hjet
  refine ⟨G, hG, ?_⟩
  intro R hR hRR0 hdelta_lt hreal F c hmem
  have hraw := hpairG hR hRR0 hdelta_lt hreal F c
  set q : ℝ := ‖galerkinLowView (I := I) (M := M) g 1
    (finiteEigenComboHs (I := I) (M := M) g F c
      (((1 : ℕ) : ℝ) + 2))‖ with hq
  by_cases hq0 : q = 0
  · have hview : galerkinLowView (I := I) (M := M) g 1
        (finiteEigenComboHs (I := I) (M := M) g F c
          (((1 : ℕ) : ℝ) + 2)) = 0 := by
      exact norm_eq_zero.mp (by simpa only [q] using hq0)
    have hcombo : finiteEigenComboHs (I := I) (M := M) g F c
          (((1 : ℕ) : ℝ) + 2) = 0 := by
      refine tensorHsInclusion_injective (I := I) (M := M) (g := g) (r := 0)
        (s := 2) (show (((1 : ℕ) : ℝ) + 1) ≤ ((1 : ℕ) : ℝ) + 2 by
          norm_num) ?_
      simpa only [galerkinLowView, map_zero] using hview
    have hc : ∀ i ∈ F, c i = 0 := by
      intro i hi
      have hcoeff := congrArg (fun u => u.coeff i) hcombo
      simpa only [finiteEigenComboHs_coeff, ite_eq_left hi, TensorHs.zero_coeff] using hcoeff
    have hE3 : 0 ≤ ∑ i ∈ F,
        tensorSobolevWeight (I := I) (M := M) i (3 : ℝ) * (c i) ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg
        (tensorSobolevWeight_nonneg (I := I) (M := M) i 3) (sq_nonneg _)
    have hE4 : 0 ≤ ∑ i ∈ F,
        tensorSobolevWeight (I := I) (M := M) i (4 : ℝ) * (c i) ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg
        (tensorSobolevWeight_nonneg (I := I) (M := M) i 4) (sq_nonneg _)
    have hE5 : 0 ≤ ∑ i ∈ F,
        tensorSobolevWeight (I := I) (M := M) i (5 : ℝ) * (c i) ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg
        (tensorSobolevWeight_nonneg (I := I) (M := M) i 5) (sq_nonneg _)
    rw [Finset.sum_eq_zero fun i hi => by rw [hc i hi]; ring]
    simpa only [abs_zero, mul_zero] using
      add_nonneg (mul_nonneg heta.le hE5)
        (mul_nonneg hG
          (add_nonneg (add_nonneg hE4 (mul_nonneg hE3 hE4)) (sq_nonneg _)))
  · have hqpos : 0 < q := lt_of_le_of_ne (by positivity) (Ne.symm hq0)
    have hone : (1 : ℝ) ≤ R / q :=
      (one_le_div hqpos).2 (by simpa only [q] using hmem)
    simpa only [q, min_eq_left hone, one_mul] using hraw

theorem galerkin_background_action_sobolev_four_pairing_bound_of_low_view_norm_le
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∀ {eta : ℝ}, 0 < eta →
      ∃ delta R0 : ℝ,
        0 < delta ∧ delta ≤ 1 / 3 ∧ 0 < R0 ∧ R0 ≤ 1 ∧
        ∀ g : SmoothRiemannianMetric I M,
          MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
          (∀ a : ℕ, a ≤ 3 →
            MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
          ∃ G : ℝ, 0 ≤ G ∧
            ∀ {R : ℝ} (hR : 0 ≤ R) (_hRR0 : R ≤ R0)
              (hdelta_lt : delta < 1)
              (hreal : ∀ T : SmoothCcTensor g 0 2,
                ‖smoothCcToTensorHs (I := I) (M := M) g
                    (((1 : ℕ) : ℝ) + 1) T‖ ≤ R →
                  gFibreOpBound (I := I) (M := M) g
                    (ccTensorBilinSymm (I := I) g T) delta),
              ∀ (F : Finset (TensorEigenIdx (I := I) (M := M) g 0 2))
                (c : TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ),
                ‖galerkinLowView (I := I) (M := M) g 1
                    (finiteEigenComboHs (I := I) (M := M) g F c
                      (((1 : ℕ) : ℝ) + 2))‖ ≤ R →
                2 * |∑ i ∈ F,
                    tensorSobolevWeight (I := I) (M := M) i (4 : ℝ) *
                      (c i * (galerkinActionVectorBackground (I := I) (M := M) g gBase
                        hR hdelta_lt hreal F c).coeff i)| ≤
                  eta * (∑ i ∈ F,
                    tensorSobolevWeight (I := I) (M := M) i (5 : ℝ) * (c i) ^ 2) +
                  G * ((∑ i ∈ F,
                    tensorSobolevWeight (I := I) (M := M) i (4 : ℝ) * (c i) ^ 2) +
                    (∑ i ∈ F,
                      tensorSobolevWeight (I := I) (M := M) i (3 : ℝ) *
                        (c i) ^ 2) *
                      (∑ i ∈ F,
                        tensorSobolevWeight (I := I) (M := M) i (4 : ℝ) *
                          (c i) ^ 2) +
                    (∑ i ∈ F,
                      tensorSobolevWeight (I := I) (M := M) i (3 : ℝ) *
                        (c i) ^ 2) ^ 2) := by
  intro eta heta
  obtain ⟨delta, hdelta, hdeltathird, hpair⟩ :=
    galerkin_background_action_sobolev_four_pairing_bound_of_low_view_norm_le_for_smaller_perturbations (I := I) (M := M) hDim gBase hΛ heta
  obtain ⟨R0, hR0, hR0one, hpair0⟩ := hpair hdelta le_rfl
  exact ⟨delta, R0, hdelta, hdeltathird, hR0, hR0one, hpair0⟩

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Pairing/GalerkinSobolevFourBounds.lean ======
