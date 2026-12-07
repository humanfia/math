-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/RicciDeTurckPairing/BackgroundDifferenceSecondDerivativePairingBounds.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Pairing/TopOrderH4Bounds.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Pairing/LowerScaleFourthOrderBounds.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Pairing/GalerkinSobolevThreeBounds.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.CenteredTopOrderCommutator
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Pairing.MixedDerivativeH4Bounds
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Pairing.CurvatureCommutatorH4Bounds
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Pairing.TopKernelBounds
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Pairing.FirstOrderPathBounds
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Background.Lifting.LowerScaleCoefficientBounds
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.CenteredPathPairing
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.LowerScaleSobolevExtensions
import Submission.DG.Analysis.Spectral.Tensor.SobolevScale.Embedding.Inclusion
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Coefficients.LowOrderJetBounds
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Pairing.TopPathBounds
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Background.FirstOrder.FixedPairing

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/RicciDeTurckPairing/BackgroundDifferenceSecondDerivativePairingBounds.lean ======
section


set_option autoImplicit false

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators RealInnerProductSpace

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev (iteratedCovGrad)
open DifferentialGeometry.Analysis.Spectral
  (operatorFieldApply ccTensorToHs deTurckMetricPrincipalDefectTotal metricPerturbationPathFromZero metricComparisonEndomorphism_pairing_balance oneMinusConnLapSmooth
   metricPrincipalDefectCurvCoeff slotExtend)
open DifferentialGeometry.Geometry.Curvature (pointwiseTensorCurv)

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private theorem abs_add_sub_sub_sub_sub_le
    (a b c d e f : ℝ) :
    |a + b - c - d - e - f| ≤ |a| + |b| + |c| + |d| + |e| + |f| := by
  calc
    |a + b - c - d - e - f| ≤ |a + b - c - d - e| + |f| := abs_sub _ _
    _ ≤ (|a + b - c - d| + |e|) + |f| := by
      gcongr
      exact abs_sub _ _
    _ ≤ ((|a + b - c| + |d|) + |e|) + |f| := by
      gcongr
      exact abs_sub _ _
    _ ≤ (((|a + b| + |c|) + |d|) + |e|) + |f| := by
      gcongr
      exact abs_sub _ _
    _ ≤ (((|a| + |b| + |c|) + |d|) + |e|) + |f| := by
      gcongr
      exact abs_add_le a b

theorem edge_center_pairing_abs_of_carrier_bound
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∀ {eta : ℝ}, 0 < eta →
      ∃ delta2 R2 : ℝ,
        0 < delta2 ∧ delta2 ≤ 1 / 3 ∧ 0 < R2 ∧ R2 ≤ 1 ∧
        ∀ g : SmoothRiemannianMetric I M,
          MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
          (∀ a : ℕ, a ≤ 3 →
            MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
          ∃ Gd : ℝ, 0 ≤ Gd ∧
            ∀ (T : SmoothCcTensor g 0 2)
              (_hTsymm : ∀ (x : M) (u v : TangentSpace I x),
                ccTensorBilin (I := I) g T x u v =
                  ccTensorBilin (I := I) g T x v u)
              {delta : ℝ}, delta ≤ delta2 → 0 ≤ delta →
              ∀ (hdelta : gFibreOpBound (I := I) (M := M) g
                  (ccTensorBilinSymm (I := I) g T) delta)
                (hdeltaZ : gFibreOpBound (I := I) (M := M) g
                  (ccTensorBilinSymm (I := I) g
                    (0 : SmoothCcTensor g 0 2)) delta)
                {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
              ∀ {R : ℝ}, 0 ≤ R → R ≤ R2 →
              ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ R →
              ∀ {Lc : ℝ},
              let gs := metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s
              let R0 := rhsDecomposition0 (I := I) (M := M) g gBase T
                hdelta hdeltaZ s
              let K0 := metricPrincipalDefectCurvCoeff (I := I) g g
              let LT := oneMinusConnLapSmooth (I := I) g 0 2 T
              let HT := iteratedCovGrad (I := I) g 0 2 2 T
              let HLT := iteratedCovGrad (I := I) g 0 2 2 LT
              let Q : SmoothCcTensor g 0 2 → SmoothCcTensor g 2 2 := fun U =>
                ricciDeTurckTopOrderBilinearPairingCoefficient (I := I) (M := M) g T U hdelta hdeltaZ
                  ricciDecompositionQA ricciDecompositionQB lieDecompositionQ lieDecompositionEps s
              let Z := operatorFieldApply (I := I) (M := M) g 2 2 (Q T) T
              let Cross :=
                operatorFieldApply (I := I) (M := M) g 2 2 (Q LT) T +
                  operatorFieldApply (I := I) (M := M) g 2 2 (Q T) LT
              let PairComm :=
                oneMinusConnLapSmooth (I := I) g 0 2 Z -
                  operatorFieldApply (I := I) (M := M) g 2 2 (Q LT) T -
                  operatorFieldApply (I := I) (M := M) g 2 2 (Q T) LT + Z
              let C : SmoothCcTensor g 4 2 :=
                deTurckMetricPrincipalDefectTotal (I := I) (M := M) g gs -
                  deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g
              let J :=
                oneMinusConnLapSmooth (I := I) g 0 2
                    (operatorFieldApply (I := I) (M := M) g 2 2 (R0 + K0) T) +
                  PairComm +
                  (oneMinusConnLapSmooth (I := I) g 0 2
                      (operatorFieldApply (I := I) (M := M) g 4 2 C HT) -
                    operatorFieldApply (I := I) (M := M) g 4 2 C HLT) - Z
              let A := RicciDeTurckLowOrder.pathIntegrand
                  (I := I) (M := M) g gBase T hdelta hdeltaZ s + K0
              let V := oneMinusConnLapSmooth (I := I) g 0 2 LT
              2 * |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun
                    (oneMinusConnLapSmooth (I := I) g 0 2
                      (operatorFieldApply (I := I) (M := M) g 2 2 A T)).toFun| ≤
                  (eta / 4) *
                      ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 +
                    Lc →
                2 * |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun
                    (J + Cross).toFun| ≤
                  eta * ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 +
                    Lc + Gd *
                      ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 2 := by
  intro eta heta
  let e : ℝ := eta / 4
  have he : 0 < e := by
    dsimp only [e]
    positivity
  obtain ⟨delta2, hdelta2, hdelta2third, hprincipal⟩ :=
    bcD2_pair_abs_uniform (I := I) (M := M) gBase hΛ he
  obtain ⟨rho, Ccorner, hrho, hCcorner, hcorner⟩ :=
    mixed_derivative_action_pairing_h4_uniform_bound (I := I) (M := M) hDim gBase hΛ
  let R2 : ℝ := min 1 (min rho (e / (Ccorner + 1)))
  have hden : 0 < Ccorner + 1 := by linarith
  have hR2 : 0 < R2 := by
    dsimp only [R2]
    exact lt_min zero_lt_one (lt_min hrho (div_pos he hden))
  have hR2one : R2 ≤ 1 := min_le_left _ _
  refine ⟨delta2, R2, hdelta2, hdelta2third, hR2, hR2one, ?_⟩
  intro g hEq hjet
  obtain ⟨Gd, hGd, hdefect⟩ :=
    curvature_commutator_pairing_h4_uniform_bound (I := I) (M := M) gBase hΛ he g hEq hjet
  refine ⟨Gd, hGd, ?_⟩
  intro T hTsymm delta hdelta_le hdelta0 hdelta hdeltaZ s hs
    R hR hRle hT2 Lc
  dsimp only
  let gs := metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s
  let R0 := rhsDecomposition0 (I := I) (M := M) g gBase T hdelta hdeltaZ s
  let K0 := metricPrincipalDefectCurvCoeff (I := I) g g
  let LT := oneMinusConnLapSmooth (I := I) g 0 2 T
  let HT := iteratedCovGrad (I := I) g 0 2 2 T
  let HLT := iteratedCovGrad (I := I) g 0 2 2 LT
  let Q : SmoothCcTensor g 0 2 → SmoothCcTensor g 2 2 := fun U =>
    ricciDeTurckTopOrderBilinearPairingCoefficient (I := I) (M := M) g T U hdelta hdeltaZ
      ricciDecompositionQA ricciDecompositionQB lieDecompositionQ lieDecompositionEps s
  let Z := operatorFieldApply (I := I) (M := M) g 2 2 (Q T) T
  let Cross := operatorFieldApply (I := I) (M := M) g 2 2 (Q LT) T +
    operatorFieldApply (I := I) (M := M) g 2 2 (Q T) LT
  let PairComm := oneMinusConnLapSmooth (I := I) g 0 2 Z -
    operatorFieldApply (I := I) (M := M) g 2 2 (Q LT) T -
    operatorFieldApply (I := I) (M := M) g 2 2 (Q T) LT + Z
  let C : SmoothCcTensor g 4 2 :=
    deTurckMetricPrincipalDefectTotal (I := I) (M := M) g gs -
      deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g
  let J := oneMinusConnLapSmooth (I := I) g 0 2
      (operatorFieldApply (I := I) (M := M) g 2 2 (R0 + K0) T) +
    PairComm +
    (oneMinusConnLapSmooth (I := I) g 0 2
        (operatorFieldApply (I := I) (M := M) g 4 2 C HT) -
      operatorFieldApply (I := I) (M := M) g 4 2 C HLT) - Z
  let A := RicciDeTurckLowOrder.pathIntegrand
      (I := I) (M := M) g gBase T hdelta hdeltaZ s + K0
  let B : SmoothCcTensor g 4 2 :=
    lieDecomposition2 (I := I) (M := M) g T hdelta hdeltaZ s + C +
      (-2 * s : ℝ) • RicciDeTurckLowOrder.ricciConnectionDifferenceTopOrderCoefficient
        (I := I) (M := M) g gs T
  let G := covGrad (I := I) (M := M) g 0 3
      (pointwiseTensorCurv (I := I) (M := M) g 2 T) +
    pointwiseTensorCurv (I := I) (M := M) g 3
      (covGrad (I := I) (M := M) g 0 2 T)
  let V := oneMinusConnLapSmooth (I := I) g 0 2 LT
  let Tr := DifferentialGeometry.Analysis.Spectral.DeTurck.cometricDoubleTraceField
    (I := I) g 2
  let P20 := operatorFieldApply (I := I) (M := M) g 4 2 Tr
      (operatorFieldApply (I := I) (M := M) g 4 4
        (covGrad (I := I) (M := M) g 4 3
          (covGrad (I := I) (M := M) g 4 2 B)) HT)
  let P11L := operatorFieldApply (I := I) (M := M) g 4 2 Tr
      (operatorFieldApply (I := I) (M := M) g 5 4
        (slotExtend (I := I) (M := M) g 4 3
          (covGrad (I := I) (M := M) g 4 2 B))
        (covGrad (I := I) (M := M) g 0 4 HT))
  let P11R := operatorFieldApply (I := I) (M := M) g 4 2 Tr
      (operatorFieldApply (I := I) (M := M) g 5 4
        (covGrad (I := I) (M := M) g 5 3
          (slotExtend (I := I) (M := M) g 4 2 B))
        (covGrad (I := I) (M := M) g 0 4 HT))
  let Yc := oneMinusConnLapSmooth (I := I) g 0 2
    (operatorFieldApply (I := I) (M := M) g 2 2 A T)
  let Yp := operatorFieldApply (I := I) (M := M) g 4 2 (B - C) HLT
  let Yd := operatorFieldApply (I := I) (M := M) g 4 2 B G
  intro hcarrier
  have hdelta_third : delta ≤ 1 / 3 := hdelta_le.trans hdelta2third
  have hRrho : R ≤ rho :=
    hRle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hRsmall : R ≤ e / (Ccorner + 1) :=
    hRle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hCR : Ccorner * R ≤ e := by
    have hfrac : Ccorner / (Ccorner + 1) ≤ 1 :=
      (div_le_one hden).2 (by linarith)
    calc
      Ccorner * R ≤ Ccorner * (e / (Ccorner + 1)) :=
        mul_le_mul_of_nonneg_left hRsmall hCcorner
      _ = e * (Ccorner / (Ccorner + 1)) := by
        simp only [div_eq_mul_inv]
        ring
      _ ≤ e * 1 := mul_le_mul_of_nonneg_left hfrac he.le
      _ = e := mul_one _
  have hp := hprincipal g hEq hjet T hTsymm hdelta_le hdelta0
    hdelta hdeltaZ hs T
  have hd := hdefect T hTsymm hdelta_third hdelta0 hdelta hdeltaZ hs
  have hk := hcorner g hEq hjet T hTsymm hdelta_third hdelta0
    hdelta hdeltaZ hs hR hRrho hT2
  have hcorners :
      2 * (|tensorL2Inner (I := I) (M := M) g 0 2 V.toFun P20.toFun| +
          |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun P11L.toFun| +
          |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun P11R.toFun|) ≤
        e * ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 := by
    calc
      _ ≤ Ccorner * R *
          ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 := by
        simpa only [B, C, gs, HT, V, Tr, P20, P11L, P11R] using hk
      _ ≤ e * ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hCR (sq_nonneg _)
  have hpeel := ricciDeTurck_remainder_centered_commutator_decomposition (I := I) (M := M) g gBase T hTsymm
    (lt_of_le_of_lt hdelta_third (by norm_num)) hdelta hdeltaZ s hs
  have hgs : metricPerturbationPathFromZero (I := I) (M := M) g T hdelta s = gs :=
    metricComparisonEndomorphism_pairing_balance (I := I) (M := M) g T
      (lt_of_le_of_lt hdelta_third (by norm_num)) hdelta hdeltaZ hs
  dsimp only at hpeel
  rw [hgs] at hpeel
  have hpeel' : J = Yc + Yp - Yd - P20 - P11L - P11R - Cross := by
    simpa only [J, Cross, Yc, Yp, Yd, A, B, C, G, P20, P11L, P11R,
      Tr, PairComm, Z, Q, HLT, HT, LT, K0, R0, gs] using hpeel
  have hnf : J + Cross = Yc + Yp - Yd - P20 - P11L - P11R := by
    rw [hpeel']
    module
  have hinner :
      tensorL2Inner (I := I) (M := M) g 0 2 V.toFun (J + Cross).toFun =
        tensorL2Inner (I := I) (M := M) g 0 2 V.toFun Yc.toFun +
          tensorL2Inner (I := I) (M := M) g 0 2 V.toFun Yp.toFun -
          tensorL2Inner (I := I) (M := M) g 0 2 V.toFun Yd.toFun -
          tensorL2Inner (I := I) (M := M) g 0 2 V.toFun P20.toFun -
          tensorL2Inner (I := I) (M := M) g 0 2 V.toFun P11L.toFun -
          tensorL2Inner (I := I) (M := M) g 0 2 V.toFun P11R.toFun := by
    rw [← SmoothCcTensor.inner_def (I := I) (M := M) V (J + Cross), hnf]
    simp only [inner_add_right, inner_sub_right, SmoothCcTensor.inner_def]
  have habs :
      |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun (J + Cross).toFun| ≤
        |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun Yc.toFun| +
          |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun Yp.toFun| +
          |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun Yd.toFun| +
          |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun P20.toFun| +
          |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun P11L.toFun| +
          |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun P11R.toFun| := by
    rw [hinner]
    exact abs_add_sub_sub_sub_sub_le _ _ _ _ _ _
  have hYp : Yp = operatorFieldApply (I := I) (M := M) g 4 2
      (lieDecomposition2 (I := I) (M := M) g T hdelta hdeltaZ s +
        (-2 * s : ℝ) • RicciDeTurckLowOrder.ricciConnectionDifferenceTopOrderCoefficient
          (I := I) (M := M) g gs T) HLT := by
    dsimp only [Yp, B]
    congr 1
    module
  have hp' :
      2 * |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun Yp.toFun| ≤
        e * ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 := by
    rw [hYp]
    simpa only [V, LT, HLT, gs] using hp
  have hd' :
      2 * |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun Yd.toFun| ≤
        e * ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 +
          Gd * ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 2 := by
    simpa only [Yd, B, C, G, V, LT, gs] using hd
  have hc' :
      2 * |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun Yc.toFun| ≤
        e * ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 +
          Lc := by
    simpa only [Yc, V, A, K0, LT, e] using hcarrier
  have hfirst :
      2 * |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun
        (J + Cross).toFun| ≤ 2 *
        (|tensorL2Inner (I := I) (M := M) g 0 2 V.toFun Yc.toFun| +
          |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun Yp.toFun| +
          |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun Yd.toFun| +
          |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun P20.toFun| +
          |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun P11L.toFun| +
          |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun P11R.toFun|) :=
    mul_le_mul_of_nonneg_left habs (by norm_num)
  have hsecond :
      2 *
        (|tensorL2Inner (I := I) (M := M) g 0 2 V.toFun Yc.toFun| +
          |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun Yp.toFun| +
          |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun Yd.toFun| +
          |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun P20.toFun| +
          |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun P11L.toFun| +
          |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun P11R.toFun|) ≤
        (e + e + e + e) *
          ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 +
        Lc + Gd *
          ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 2 := by
    nlinarith only [hc', hp', hd', hcorners]
  have hthird :
      (e + e + e + e) *
          ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 +
        Lc + Gd *
          ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 2 =
        eta * ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 +
        Lc + Gd *
          ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 2 := by
    dsimp only [e]
    ring
  have hfinal := hfirst.trans (hsecond.trans_eq hthird)
  simpa only [V, LT, J, R0, K0, PairComm, Z, Q, C, gs, Cross] using hfinal

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/RicciDeTurckPairing/BackgroundDifferenceSecondDerivativePairingBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Pairing/TopOrderH4Bounds.lean ======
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
open DifferentialGeometry.Analysis.Sobolev
  (ccTensorToHs_norm_three_sq_le_norm_two_mul_norm_four covariantJetNormSq
    covariantJetNormSq_add_le)
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Sobolev (iteratedCovGrad)
open DifferentialGeometry.Analysis.Spectral
  (operatorFieldApply operatorFieldApplication_add_left operatorFieldComposition_zero_eq_operatorFieldApply operator_field_composition_h2_h2_to_h2_bound ccTensorToHs
   ccTensorToHs_coeff ccTensorToHs_smul deTurckMetricPrincipalDefectTotal hs2_low2 hsJet_le lieCorrectionZeroRiemann
   norm_ccHs_eq_smoothHs oneMinusConnLapSmooth metricPrincipalDefectCurvCoeff smoothCcToTensorHs
   smoothCcToTensorHs_even_norm_eq_toL2_iter)

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

theorem riem_action_h2_split
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ D F : ℝ, 0 < ρ ∧ 0 ≤ D ∧ 0 ≤ F ∧
      ∀ (P : SmoothCcTensor g 0 2) (gP : SmoothRiemannianMetric I M),
        (∀ (x : M) (u v : TangentSpace I x),
          gP.inner x u v = g.inner x u v +
            ccTensorBilinSymm (I := I) g P x u v) →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) P‖ ≤ ρ →
        ∀ (W : SmoothCcTensor g 0 2) (R A : ℝ),
          0 ≤ R → 0 ≤ A →
          ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) P‖ ≤ R →
          covariantJetNormSq (I := I) (M := M) g 2 W ≤ A ^ 2 →
          covariantJetNormSq (I := I) (M := M) g 2
              (operatorFieldApply (I := I) (M := M) g 2 2
                (lieCorrectionZeroRiemann (I := I) (M := M) g gP) W) ≤
            (D * R * A + F * A) ^ 2 := by
  obtain ⟨ρ, Cp, hρ, hCp, hpair⟩ :=
    exists_lieCorrectionZeroRiemann_covariantJetNormSq_difference_bound (I := I) (M := M) hDim g
  obtain ⟨Ca, hCa, happ⟩ :=
    operator_field_composition_h2_h2_to_h2_bound (I := I) (M := M) hDim g 0 2 2
  let J : ℝ := covariantJetNormSq (I := I) (M := M) g 2
    (lieCorrectionZeroRiemann (I := I) (M := M) g g)
  let Q : ℝ := Real.sqrt J
  let D : ℝ := 2 * Ca * Cp
  let F : ℝ := 2 * Ca * Q
  have hJ : 0 ≤ J :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hQ : 0 ≤ Q := Real.sqrt_nonneg _
  refine ⟨ρ, D, F, hρ,
    mul_nonneg (mul_nonneg (by norm_num) hCa) hCp,
    mul_nonneg (mul_nonneg (by norm_num) hCa) hQ, ?_⟩
  intro P gP hPtie hPρ W R A hR hA hPR hW
  let Z : SmoothCcTensor g 2 2 :=
    lieCorrectionZeroRiemann (I := I) (M := M) g gP -
      lieCorrectionZeroRiemann (I := I) (M := M) g g
  let Y₁ : SmoothCcTensor g 0 2 :=
    operatorFieldApply (I := I) (M := M) g 2 2 Z W
  let Y₀ : SmoothCcTensor g 0 2 :=
    operatorFieldApply (I := I) (M := M) g 2 2
      (lieCorrectionZeroRiemann (I := I) (M := M) g g) W
  have hzeroTie : ∀ (x : M) (u v : TangentSpace I x),
      g.inner x u v = g.inner x u v +
        ccTensorBilinSymm (I := I) g
          (0 : SmoothCcTensor g 0 2) x u v := by
    intro x u v
    rw [show (0 : SmoothCcTensor g 0 2) =
        (0 : ℝ) • (0 : SmoothCcTensor g 0 2) from (zero_smul ℝ _).symm,
      ccTensorBilinSymm_smul]
    ring
  have hzeroHs : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
      (0 : SmoothCcTensor g 0 2)‖ ≤ ρ := by
    rw [show (0 : SmoothCcTensor g 0 2) =
        (0 : ℝ) • (0 : SmoothCcTensor g 0 2) from (zero_smul ℝ _).symm,
      ccTensorToHs_smul, zero_smul, norm_zero]
    exact hρ.le
  have hZ : covariantJetNormSq (I := I) (M := M) g 2 Z ≤ (Cp * R) ^ 2 := by
    have hraw := hpair P (0 : SmoothCcTensor g 0 2) gP g
      hPtie hzeroTie hPρ hzeroHs
    have hnorm : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
        (P - (0 : SmoothCcTensor g 0 2))‖ ≤ R := by
      simpa only [sub_zero] using hPR
    exact hraw.trans
      (pow_le_pow_left₀ (mul_nonneg hCp (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hnorm hCp) 2)
  have hY₁ : covariantJetNormSq (I := I) (M := M) g 2 Y₁ ≤
      (Ca * (Cp * R) * A) ^ 2 := by
    simpa only [Y₁, Z, covariantJetNormSq, operatorFieldComposition_zero_eq_operatorFieldApply] using
      happ Z W (Cp * R) A (mul_nonneg hCp hR) hA hZ hW
  have hbase : covariantJetNormSq (I := I) (M := M) g 2
      (lieCorrectionZeroRiemann (I := I) (M := M) g g) ≤ Q ^ 2 := by
    simpa only [J, Q] using (Real.sq_sqrt hJ).symm.le
  have hY₀ : covariantJetNormSq (I := I) (M := M) g 2 Y₀ ≤
      (Ca * Q * A) ^ 2 := by
    simpa only [Y₀, covariantJetNormSq, operatorFieldComposition_zero_eq_operatorFieldApply] using
      happ (lieCorrectionZeroRiemann (I := I) (M := M) g g) W Q A hQ hA hbase hW
  have hsplit :
      operatorFieldApply (I := I) (M := M) g 2 2
          (lieCorrectionZeroRiemann (I := I) (M := M) g gP) W = Y₁ + Y₀ := by
    dsimp only [Y₁, Y₀, Z]
    rw [← operatorFieldApplication_add_left]
    congr 1
    module
  rw [hsplit]
  calc
    covariantJetNormSq (I := I) (M := M) g 2 (Y₁ + Y₀) ≤
        2 * (covariantJetNormSq (I := I) (M := M) g 2 Y₁ +
          covariantJetNormSq (I := I) (M := M) g 2 Y₀) :=
      covariantJetNormSq_add_le (I := I) (M := M) g 2 Y₁ Y₀
    _ ≤ 2 * ((Ca * (Cp * R) * A) ^ 2 + (Ca * Q * A) ^ 2) := by
      gcongr
    _ ≤ (D * R * A + F * A) ^ 2 := by
      dsimp only [D, F]
      nlinarith [sq_nonneg (Ca * (Cp * R) * A),
        sq_nonneg (Ca * Q * A),
        mul_nonneg (mul_nonneg (mul_nonneg hCa hCp) hR) hA,
        mul_nonneg (mul_nonneg hCa hQ) hA]

private theorem hs_two_norm_le_of_low_jet
    (g : SmoothRiemannianMetric I M) (Y : SmoothCcTensor g 0 2)
    {A : ℝ} (hA : 0 ≤ A)
    (hY : covariantJetNormSq (I := I) (M := M) g 2 Y ≤ A ^ 2) :
    ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) Y‖ ≤
      3 * hsTwoJetC (Module.finrank ℝ E) * A := by
  let C : ℝ := hsTwoJetC (Module.finrank ℝ E)
  have hC : 0 ≤ C := hsTwoJetC_nonneg _
  have hterm : ∀ j ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g 0 2 j Y‖ ≤ A := by
    intro j hj
    have hsingle :
        ‖iteratedCovGrad (I := I) g 0 2 j Y‖ ^ 2 ≤
          ∑ i ∈ Finset.range 3,
            ‖iteratedCovGrad (I := I) g 0 2 i Y‖ ^ 2 :=
      Finset.single_le_sum
        (f := fun i => ‖iteratedCovGrad (I := I) g 0 2 i Y‖ ^ 2)
        (fun i _ => sq_nonneg _) hj
    nlinarith [hsingle.trans hY,
      norm_nonneg (iteratedCovGrad (I := I) g 0 2 j Y)]
  have hsum :
      ∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g 0 2 j Y‖ ≤ 3 * A := by
    calc
      _ ≤ ∑ _j ∈ Finset.range 3, A :=
        Finset.sum_le_sum fun j hj => hterm j hj
      _ = 3 * A := by norm_num
  calc
    ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) Y‖ ≤
        C * ∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g 0 2 j Y‖ := by
      simpa only [C] using hs_two_le_jet (I := I) (M := M) g 2 Y
    _ ≤ C * (3 * A) := mul_le_mul_of_nonneg_left hsum hC
    _ = 3 * hsTwoJetC (Module.finrank ℝ E) * A := by
      simp only [C]
      ring

theorem rhs_self_bg_correction_action_h2
    (hDim : Module.finrank ℝ E = 3)
    (g gB : SmoothRiemannianMetric I M)
    (Rcap : ℝ) (hRcap : 0 ≤ Rcap) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ (T : SmoothCcTensor g 0 2)
        {δ : ℝ}, δ ≤ 1 / 3 → 0 ≤ δ →
        ∀ (hδ : gFibreOpBound (I := I) (M := M) g
            (ccTensorBilinSymm (I := I) g T) δ)
          (hδZ : gFibreOpBound (I := I) (M := M) g
            (ccTensorBilinSymm (I := I) g
              (0 : SmoothCcTensor g 0 2)) δ)
          {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ Rcap →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
            (operatorFieldApply (I := I) (M := M) g 2 2
              (RicciDeTurckLowOrder.pathIntegrand (I := I) (M := M)
                  g gB T hδ hδZ s -
                RicciDeTurckLowOrder.pathIntegrand (I := I) (M := M)
                  g g T hδ hδZ s) T)‖ ≤
          D * ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ *
            (1 + ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖) := by
  obtain ⟨C2, hC2, hjet2⟩ := hs2_low2 (I := I) (M := M) g 2
  obtain ⟨C3, hC3, hjet3⟩ := hsJet_le (I := I) (M := M) g 2 3
  obtain ⟨B0, B1, hB0, hB1, hcorr⟩ :=
    exists_lowOrderPathIntegrand_backgroundDifference_covariantJetNormSq_two_tame_bound (I := I) (M := M) hDim g gB
      (hδ₀ := (by norm_num : (1 : ℝ) / 3 < 1))
  obtain ⟨Ca, hCa, happ⟩ :=
    operator_field_composition_h2_h2_to_h2_bound (I := I) (M := M) hDim g 0 2 2
  let R0 : ℝ := C2 * Rcap
  let D : ℝ := 3 * hsTwoJetC (Module.finrank ℝ E) * Ca * C2 *
    (B0 R0 + B1 R0 * C3)
  have hR0 : 0 ≤ R0 := mul_nonneg hC2 hRcap
  have hD : 0 ≤ D := by
    dsimp only [D]
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg
          (mul_nonneg (by norm_num) (hsTwoJetC_nonneg _)) hCa) hC2)
      (add_nonneg (hB0 R0 hR0) (mul_nonneg (hB1 R0 hR0) hC3))
  refine ⟨D, hD, ?_⟩
  intro T δ hδ_le hδ_nonneg hδ hδZ s hs hTcap
  let x : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖
  let y : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖
  let A : ℝ := B0 R0 + B1 R0 * (C3 * y)
  let Q : ℝ := Ca * A * (C2 * x)
  let Y : SmoothCcTensor g 0 2 :=
    operatorFieldApply (I := I) (M := M) g 2 2
      (RicciDeTurckLowOrder.pathIntegrand (I := I) (M := M)
          g gB T hδ hδZ s -
        RicciDeTurckLowOrder.pathIntegrand (I := I) (M := M)
          g g T hδ hδZ s) T
  have hx : 0 ≤ x := norm_nonneg _
  have hy : 0 ≤ y := norm_nonneg _
  have hA : 0 ≤ A := add_nonneg (hB0 R0 hR0)
    (mul_nonneg (hB1 R0 hR0) (mul_nonneg hC3 hy))
  have hQ : 0 ≤ Q := mul_nonneg (mul_nonneg hCa hA) (mul_nonneg hC2 hx)
  have hT2 : covariantJetNormSq (I := I) (M := M) g 2 T ≤ R0 ^ 2 := by
    exact (hjet2 T).trans (pow_le_pow_left₀ (mul_nonneg hC2 hx)
      (mul_le_mul_of_nonneg_left (by simpa only [x] using hTcap) hC2) 2)
  have hT3sum :
      ∑ j ∈ Finset.range 4,
          ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2 ≤ (C3 * y) ^ 2 := by
    exact (Finset.sum_sq_le_sq_sum_of_nonneg
      (fun j _ => norm_nonneg (iteratedCovGrad (I := I) g 0 2 j T))).trans
        (pow_le_pow_left₀
          (Finset.sum_nonneg fun j _ =>
            norm_nonneg (iteratedCovGrad (I := I) g 0 2 j T))
          (by
            have h := hjet3 T
            have hthree : ((3 : ℕ) : ℝ) = (3 : ℝ) := by norm_num
            rw [hthree] at h
            simpa only [y] using h) 2)
  have hcoeff :
      covariantJetNormSq (I := I) (M := M) g 2
          (RicciDeTurckLowOrder.pathIntegrand (I := I) (M := M)
              g gB T hδ hδZ s -
            RicciDeTurckLowOrder.pathIntegrand (I := I) (M := M)
              g g T hδ hδZ s) ≤ A ^ 2 := by
    simpa only [covariantJetNormSq, Nat.reduceAdd, A, mul_assoc] using
      hcorr T hδ_le hδ_nonneg hδ hδZ R0 (C3 * y)
        hR0 (mul_nonneg hC3 hy) hT2 hT3sum s hs
  have hTlow : covariantJetNormSq (I := I) (M := M) g 2 T ≤ (C2 * x) ^ 2 :=
    hjet2 T
  have hY : covariantJetNormSq (I := I) (M := M) g 2 Y ≤ Q ^ 2 := by
    simpa only [Y, Q, operatorFieldComposition_zero_eq_operatorFieldApply] using
      happ
        (RicciDeTurckLowOrder.pathIntegrand (I := I) (M := M)
            g gB T hδ hδZ s -
          RicciDeTurckLowOrder.pathIntegrand (I := I) (M := M)
            g g T hδ hδZ s)
        T A (C2 * x) hA (mul_nonneg hC2 hx) hcoeff hTlow
  have hsp := hs_two_norm_le_of_low_jet (I := I) (M := M) g Y hQ hY
  change ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) Y‖ ≤
    D * x * (1 + y)
  calc
    _ ≤ 3 * hsTwoJetC (Module.finrank ℝ E) * Q := hsp
    _ = 3 * hsTwoJetC (Module.finrank ℝ E) * Ca * C2 *
        (B0 R0 * x + B1 R0 * C3 * x * y) := by
      dsimp only [Q, A]
      ring
    _ ≤ D * x * (1 + y) := by
      dsimp only [D]
      let K : ℝ := 3 * hsTwoJetC (Module.finrank ℝ E) * Ca * C2
      have hK : 0 ≤ K := by
        dsimp only [K]
        exact mul_nonneg
          (mul_nonneg
            (mul_nonneg (by norm_num) (hsTwoJetC_nonneg _)) hCa) hC2
      have hcore : B0 R0 * x + B1 R0 * C3 * x * y ≤
          (B0 R0 + B1 R0 * C3) * x * (1 + y) := by
        nlinarith [mul_nonneg (hB0 R0 hR0) (mul_nonneg hx hy),
          mul_nonneg (mul_nonneg (hB1 R0 hR0) hC3) hx]
      calc
        3 * hsTwoJetC (Module.finrank ℝ E) * Ca * C2 *
              (B0 R0 * x + B1 R0 * C3 * x * y) =
            K * (B0 R0 * x + B1 R0 * C3 * x * y) := by rfl
        _ ≤ K * ((B0 R0 + B1 R0 * C3) * x * (1 + y)) :=
          mul_le_mul_of_nonneg_left hcore hK
        _ = 3 * hsTwoJetC (Module.finrank ℝ E) * Ca * C2 *
              (B0 R0 + B1 R0 * C3) * x * (1 + y) := by
          dsimp only [K]
          ring

theorem ricciDeTurck_low_order_path_action_h2_bound
    (hDim : Module.finrank ℝ E = 3)
    (g gB : SmoothRiemannianMetric I M) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        {δ : ℝ}, 0 ≤ δ → δ ≤ 1 / 3 →
        ∀ (hδ : gFibreOpBound (I := I) (M := M) g
            (ccTensorBilinSymm (I := I) g T) δ)
          (hδZ : gFibreOpBound (I := I) (M := M) g
            (ccTensorBilinSymm (I := I) g
              (0 : SmoothCcTensor g 0 2)) δ)
          {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
            (operatorFieldApply (I := I) (M := M) g 2 2
              (RicciDeTurckLowOrder.pathIntegrand (I := I) (M := M)
                  g gB T hδ hδZ s +
                metricPrincipalDefectCurvCoeff (I := I) g g) T)‖ ≤
          D * ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ *
            (1 + ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 2) := by
  obtain ⟨C2, hC2, hjet2⟩ := hs2_low2 (I := I) (M := M) g 2
  obtain ⟨C3, hC3, hjet3⟩ := hsJet_le (I := I) (M := M) g 2 3
  obtain ⟨K0, K2, hK0, hK2, hself⟩ :=
    selfLowJetQBackground (I := I) (M := M) hDim g gB
  obtain ⟨Ca, hCa, happ⟩ :=
    operator_field_composition_h2_h2_to_h2_bound (I := I) (M := M) hDim g 0 2 2
  let Ks : ℝ := (K0 2 + K2 2 * C3 ^ 2) * (1 + C3 ^ 2)
  let Qs : ℝ := Real.sqrt Ks
  let Jc : ℝ := covariantJetNormSq (I := I) (M := M) g 2
    (metricPrincipalDefectCurvCoeff (I := I) g g)
  let Qc : ℝ := Real.sqrt Jc
  let Q : ℝ := Real.sqrt (2 * (Qs ^ 2 + Qc ^ 2))
  let D : ℝ := 3 * hsTwoJetC (Module.finrank ℝ E) * Ca * Q * C2
  have hKs : 0 ≤ Ks := by
    dsimp only [Ks]
    exact mul_nonneg
      (add_nonneg (hK0 2) (mul_nonneg (hK2 2) (sq_nonneg C3)))
      (add_nonneg (by norm_num) (sq_nonneg C3))
  have hQs : 0 ≤ Qs := Real.sqrt_nonneg _
  have hQs_sq : Qs ^ 2 = Ks := by
    simpa only [Qs] using Real.sq_sqrt hKs
  have hJc : 0 ≤ Jc :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hQc : 0 ≤ Qc := Real.sqrt_nonneg _
  have hQc_sq : Qc ^ 2 = Jc := by
    simpa only [Qc] using Real.sq_sqrt hJc
  have hQ : 0 ≤ Q := Real.sqrt_nonneg _
  have hQ_sq : Q ^ 2 = 2 * (Qs ^ 2 + Qc ^ 2) := by
    simpa only [Q] using Real.sq_sqrt
      (mul_nonneg (by norm_num) (add_nonneg (sq_nonneg Qs) (sq_nonneg Qc)))
  have hD : 0 ≤ D := by
    dsimp only [D]
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg
          (mul_nonneg (by norm_num) (hsTwoJetC_nonneg _)) hCa) hQ) hC2
  refine ⟨D, hD, ?_⟩
  intro T _hT δ hδ0 hδ_le hδ hδZ s hs
  let x : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖
  let y : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖
  let S : SmoothCcTensor g 2 2 :=
    RicciDeTurckLowOrder.pathIntegrand (I := I) (M := M)
      g gB T hδ hδZ s
  let C : SmoothCcTensor g 2 2 := metricPrincipalDefectCurvCoeff (I := I) g g
  let Y : SmoothCcTensor g 0 2 :=
    operatorFieldApply (I := I) (M := M) g 2 2 (S + C) T
  have hx : 0 ≤ x := norm_nonneg _
  have hy : 0 ≤ y := norm_nonneg _
  have hsum3 :
      ∑ j ∈ Finset.range 4,
          ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2 ≤ (C3 * y) ^ 2 := by
    have hsq :
        ∑ j ∈ Finset.range 4,
            ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2 ≤
          (∑ j ∈ Finset.range 4,
            ‖iteratedCovGrad (I := I) g 0 2 j T‖) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg
        (fun j _ => norm_nonneg (iteratedCovGrad (I := I) g 0 2 j T))
    calc
      _ ≤ (∑ j ∈ Finset.range 4,
          ‖iteratedCovGrad (I := I) g 0 2 j T‖) ^ 2 := hsq
      _ ≤ (C3 * y) ^ 2 := pow_le_pow_left₀
        (Finset.sum_nonneg fun j _ =>
          norm_nonneg (iteratedCovGrad (I := I) g 0 2 j T))
        (by
          have h := hjet3 T
          have hthree : ((3 : ℕ) : ℝ) = (3 : ℝ) := by norm_num
          rw [hthree] at h
          simpa only [y] using h) 2
  have hshift :
      ∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g 0 2 (1 + j) T‖ ^ 2 ≤
            (C3 * y) ^ 2 := by
    refine (show
      ∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g 0 2 (1 + j) T‖ ^ 2 ≤
        ∑ j ∈ Finset.range 4,
          ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2 by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero,
        zero_add, Nat.reduceAdd]
      nlinarith [sq_nonneg
        ‖iteratedCovGrad (I := I) g 0 2 0 T‖]).trans hsum3
  have hS : covariantJetNormSq (I := I) (M := M) g 2 S ≤
      (Qs * (1 + y ^ 2)) ^ 2 := by
    refine (hself T _hT hδ0 hδ_le hδ hδZ 2 s hs).trans ?_
    let U : ℝ := ∑ j ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g 0 2 (1 + j) T‖ ^ 2
    let V : ℝ := ∑ j ∈ Finset.range 4,
      ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2
    have hU : U ≤ (C3 * y) ^ 2 := by simpa only [U] using hshift
    have hV : V ≤ (C3 * y) ^ 2 := by simpa only [V] using hsum3
    have hU0 : 0 ≤ U := Finset.sum_nonneg fun j _ => sq_nonneg _
    have hV0 : 0 ≤ V := Finset.sum_nonneg fun j _ => sq_nonneg _
    have hfirst : K0 2 + K2 2 * U ≤
        (K0 2 + K2 2 * C3 ^ 2) * (1 + y ^ 2) := by
      calc
        K0 2 + K2 2 * U ≤ K0 2 + K2 2 * (C3 * y) ^ 2 :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hU (hK2 2))
        _ ≤ (K0 2 + K2 2 * C3 ^ 2) * (1 + y ^ 2) := by
          nlinarith [hK0 2, hK2 2, sq_nonneg C3, sq_nonneg y]
    have hsecond : 1 + V ≤ (1 + C3 ^ 2) * (1 + y ^ 2) := by
      calc
        1 + V ≤ 1 + (C3 * y) ^ 2 := add_le_add le_rfl hV
        _ ≤ (1 + C3 ^ 2) * (1 + y ^ 2) := by
          nlinarith [sq_nonneg C3, sq_nonneg y]
    rw [show (Qs * (1 + y ^ 2)) ^ 2 =
      Ks * (1 + y ^ 2) ^ 2 by rw [mul_pow, hQs_sq]]
    change (K0 2 + K2 2 * U) * (1 + V) ≤
      Ks * (1 + y ^ 2) ^ 2
    calc
      _ ≤ ((K0 2 + K2 2 * C3 ^ 2) * (1 + y ^ 2)) *
          ((1 + C3 ^ 2) * (1 + y ^ 2)) :=
        mul_le_mul hfirst hsecond (add_nonneg (by norm_num) hV0)
          (mul_nonneg
            (add_nonneg (hK0 2) (mul_nonneg (hK2 2) (sq_nonneg C3)))
            (add_nonneg (by norm_num) (sq_nonneg y)))
      _ = Ks * (1 + y ^ 2) ^ 2 := by
        dsimp only [Ks]
        ring
  have hC : covariantJetNormSq (I := I) (M := M) g 2 C ≤
      (Qc * (1 + y ^ 2)) ^ 2 := by
    dsimp only [C]
    change Jc ≤ (Qc * (1 + y ^ 2)) ^ 2
    rw [← hQc_sq]
    exact pow_le_pow_left₀ hQc
      (le_mul_of_one_le_right hQc (by nlinarith [sq_nonneg y])) 2
  have hSC : covariantJetNormSq (I := I) (M := M) g 2 (S + C) ≤
      (Q * (1 + y ^ 2)) ^ 2 := by
    refine (covariantJetNormSq_add_le (I := I) (M := M) g 2 S C).trans ?_
    calc
      2 * (covariantJetNormSq (I := I) (M := M) g 2 S +
          covariantJetNormSq (I := I) (M := M) g 2 C) ≤
          2 * ((Qs * (1 + y ^ 2)) ^ 2 +
            (Qc * (1 + y ^ 2)) ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hS hC) (by norm_num)
      _ = (Q * (1 + y ^ 2)) ^ 2 := by
        calc
          2 * ((Qs * (1 + y ^ 2)) ^ 2 +
              (Qc * (1 + y ^ 2)) ^ 2) =
              2 * (Qs ^ 2 + Qc ^ 2) * (1 + y ^ 2) ^ 2 := by ring
          _ = Q ^ 2 * (1 + y ^ 2) ^ 2 := by rw [hQ_sq]
          _ = (Q * (1 + y ^ 2)) ^ 2 := by ring
  have hT2 : covariantJetNormSq (I := I) (M := M) g 2 T ≤ (C2 * x) ^ 2 := by
    simpa only [x] using hjet2 T
  have hY : covariantJetNormSq (I := I) (M := M) g 2 Y ≤
      (Ca * (Q * (1 + y ^ 2)) * (C2 * x)) ^ 2 := by
    simpa only [Y, operatorFieldComposition_zero_eq_operatorFieldApply] using
      happ (S + C) T (Q * (1 + y ^ 2)) (C2 * x)
        (mul_nonneg hQ (add_nonneg (by norm_num) (sq_nonneg y)))
        (mul_nonneg hC2 hx) hSC hT2
  have hsp := hs_two_norm_le_of_low_jet (I := I) (M := M) g Y
    (mul_nonneg
      (mul_nonneg hCa
        (mul_nonneg hQ (add_nonneg (by norm_num) (sq_nonneg y))))
      (mul_nonneg hC2 hx)) hY
  change ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) Y‖ ≤
    D * x * (1 + y ^ 2)
  calc
    _ ≤ 3 * hsTwoJetC (Module.finrank ℝ E) *
        (Ca * (Q * (1 + y ^ 2)) * (C2 * x)) := hsp
    _ = D * x * (1 + y ^ 2) := by
      dsimp only [D]
      ring

private lemma two_mul_le_eps {eta x y : ℝ} (heta : 0 < eta) :
    2 * x * y ≤ eta * x ^ 2 + eta⁻¹ * y ^ 2 := by
  have hinv : 0 ≤ eta⁻¹ := inv_nonneg.mpr heta.le
  have hs := mul_nonneg hinv (sq_nonneg (eta * x - y))
  have hexpand :
      eta⁻¹ * (eta * x - y) ^ 2 =
        eta * x ^ 2 - 2 * x * y + eta⁻¹ * y ^ 2 := by
    field_simp [ne_of_gt heta]
    ring
  rw [hexpand] at hs
  linarith

theorem fourth_order_energy_pairing_bound_of_h2_polynomial_bound
    (g : SmoothRiemannianMetric I M)
    (T Y : SmoothCcTensor g 0 2)
    {eta D R : ℝ}
    (heta : 0 < eta) (hR1 : R ≤ 1)
    (hT2 : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ R)
    (hY :
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) Y‖ ≤
        D * ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ *
          (1 + ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 2)) :
    2 * |tensorL2Inner (I := I) (M := M) g 0 2
        (oneMinusConnLapSmooth (I := I) g 0 2
          (oneMinusConnLapSmooth (I := I) g 0 2 T)).toFun
        (oneMinusConnLapSmooth (I := I) g 0 2 Y).toFun| ≤
      eta * ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 +
        (eta / 2)⁻¹ * D ^ 2 *
          (‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 2 +
            ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 4) := by
  let x : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖
  let y : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖
  let z : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖
  let e : ℝ := eta / 2
  let LT : SmoothCcTensor g 0 2 :=
    oneMinusConnLapSmooth (I := I) g 0 2 T
  let L2T : SmoothCcTensor g 0 2 :=
    oneMinusConnLapSmooth (I := I) g 0 2 LT
  let LY : SmoothCcTensor g 0 2 :=
    oneMinusConnLapSmooth (I := I) g 0 2 Y
  have hx : 0 ≤ x := norm_nonneg _
  have he : 0 < e := by
    dsimp only [e]
    positivity
  have hxR : x ≤ R := by simpa only [x] using hT2
  have hx1 : x ≤ 1 := hxR.trans hR1
  have hxy : x ≤ y := by
    let S3 := ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T
    have hinc := tensorHsInclusion_norm_le (I := I) (M := M)
      (g := g) (r := 0) (s := 2) (show (2 : ℝ) ≤ 3 by norm_num) S3
    have heq :
        tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
            (show (2 : ℝ) ≤ 3 by norm_num) S3 =
          ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T := by
      ext i
      simp only [S3, tensorHsInclusion_coeff_apply, ccTensorToHs_coeff]
    simpa only [x, y, S3, heq] using hinc
  have hL2T : ‖L2T‖ = z := by
    have heven := smoothCcToTensorHs_even_norm_eq_toL2_iter
      (I := I) (M := M) g 2 T
    change ‖smoothCcToTensorHs (I := I) (M := M) g (4 : ℝ) T‖ =
      ‖SmoothCcTensor.toL2 L2T‖ at heven
    rw [SmoothCcTensor.norm_toL2] at heven
    simpa only [z, norm_ccHs_eq_smoothHs] using heven.symm
  have hLY : ‖LY‖ =
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) Y‖ := by
    have heven := smoothCcToTensorHs_even_norm_eq_toL2_iter
      (I := I) (M := M) g 1 Y
    change ‖smoothCcToTensorHs (I := I) (M := M) g (2 : ℝ) Y‖ =
      ‖SmoothCcTensor.toL2 LY‖ at heven
    rw [SmoothCcTensor.norm_toL2] at heven
    simpa only [norm_ccHs_eq_smoothHs] using heven.symm
  have hpair :
      |tensorL2Inner (I := I) (M := M) g 0 2 L2T.toFun LY.toFun| ≤
        ‖L2T‖ * ‖LY‖ := by
    rw [← SmoothCcTensor.inner_def (I := I) (M := M) L2T LY]
    exact abs_real_inner_le_norm L2T LY
  have hY' :
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) Y‖ ≤
        D * x + D * x * y ^ 2 := by
    simpa only [x, y] using hY.trans_eq (by ring)
  have hfirst : 2 * z * (D * x) ≤
      e * z ^ 2 + e⁻¹ * D ^ 2 * y ^ 2 := by
    have hsq := pow_le_pow_left₀ hx hxy 2
    have hprod : (D * x) ^ 2 ≤ D ^ 2 * y ^ 2 := by
      have hfac := mul_nonneg (sq_nonneg D) (sub_nonneg.mpr hsq)
      nlinarith
    calc
      2 * z * (D * x) ≤ e * z ^ 2 + e⁻¹ * (D * x) ^ 2 :=
        two_mul_le_eps he
      _ ≤ e * z ^ 2 + e⁻¹ * D ^ 2 * y ^ 2 := by
        simpa only [mul_assoc] using add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr he.le))
  have hsecond : 2 * z * (D * x * y ^ 2) ≤
      e * z ^ 2 + e⁻¹ * D ^ 2 * y ^ 4 := by
    have hx2 : x ^ 2 ≤ 1 := by nlinarith
    have hprod : (D * x * y ^ 2) ^ 2 ≤ D ^ 2 * y ^ 4 := by
      have hfac := mul_nonneg (mul_nonneg (sq_nonneg D) (sq_nonneg (y ^ 2)))
        (sub_nonneg.mpr hx2)
      nlinarith [sq_nonneg y]
    calc
      2 * z * (D * x * y ^ 2) ≤
          e * z ^ 2 + e⁻¹ * (D * x * y ^ 2) ^ 2 :=
        two_mul_le_eps he
      _ ≤ e * z ^ 2 + e⁻¹ * D ^ 2 * y ^ 4 := by
        simpa only [mul_assoc] using add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr he.le))
  change
    2 * |tensorL2Inner (I := I) (M := M) g 0 2 L2T.toFun LY.toFun| ≤ _
  calc
    2 * |tensorL2Inner (I := I) (M := M) g 0 2 L2T.toFun LY.toFun| ≤
        2 * (z * ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) Y‖) := by
      rw [← hL2T, ← hLY]
      exact mul_le_mul_of_nonneg_left hpair (by norm_num)
    _ ≤ 2 * z * (D * x + D * x * y ^ 2) := by
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left hY'
          (mul_nonneg (by norm_num) (norm_nonneg _))
    _ = 2 * z * (D * x) + 2 * z * (D * x * y ^ 2) := by ring
    _ ≤ (e * z ^ 2 + e⁻¹ * D ^ 2 * y ^ 2) +
          (e * z ^ 2 + e⁻¹ * D ^ 2 * y ^ 4) :=
      add_le_add hfirst hsecond
    _ = eta * z ^ 2 + (eta / 2)⁻¹ * D ^ 2 * (y ^ 2 + y ^ 4) := by
      dsimp only [e]
      ring

theorem fourth_order_energy_pairing_bound_of_h2_action_bound
    (g : SmoothRiemannianMetric I M)
    (T Y : SmoothCcTensor g 0 2)
    {eta C D R : ℝ}
    (heta : 0 < eta) (hC : 0 ≤ C)
    (hR : 0 ≤ R) (hR1 : R ≤ 1)
    (hT2 : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ R)
    (hY :
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) Y‖ ≤
        D * ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ *
            (1 + ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖) +
          C * ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ *
            ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ *
            (1 + ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖)) :
    2 * |tensorL2Inner (I := I) (M := M) g 0 2
        (oneMinusConnLapSmooth (I := I) g 0 2
          (oneMinusConnLapSmooth (I := I) g 0 2 T)).toFun
        (oneMinusConnLapSmooth (I := I) g 0 2 Y).toFun| ≤
      eta * ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 +
        ((eta / 2)⁻¹ * (D ^ 2 + (D + C) ^ 2)) *
          ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 2 +
        2 * C * R ^ 2 *
          ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 := by
  let x : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖
  let y : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖
  let z : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖
  let e : ℝ := eta / 2
  let LT : SmoothCcTensor g 0 2 :=
    oneMinusConnLapSmooth (I := I) g 0 2 T
  let L2T : SmoothCcTensor g 0 2 :=
    oneMinusConnLapSmooth (I := I) g 0 2 LT
  let LY : SmoothCcTensor g 0 2 :=
    oneMinusConnLapSmooth (I := I) g 0 2 Y
  have hx : 0 ≤ x := norm_nonneg _
  have hz : 0 ≤ z := norm_nonneg _
  have he : 0 < e := by
    dsimp only [e]
    positivity
  have hxR : x ≤ R := by simpa only [x] using hT2
  have hx1 : x ≤ 1 := hxR.trans hR1
  have hxy : x ≤ y := by
    let S3 := ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T
    have hinc := tensorHsInclusion_norm_le (I := I) (M := M)
      (g := g) (r := 0) (s := 2) (show (2 : ℝ) ≤ 3 by norm_num) S3
    have heq :
        tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
            (show (2 : ℝ) ≤ 3 by norm_num) S3 =
          ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T := by
      ext i
      simp only [S3, tensorHsInclusion_coeff_apply, ccTensorToHs_coeff]
    simpa only [x, y, S3, heq] using hinc
  have hinterp : y ^ 2 ≤ x * z := by
    dsimp only [x, y, z]
    exact ccTensorToHs_norm_three_sq_le_norm_two_mul_norm_four
      (I := I) (M := M) g 2 T
  have hL2T : ‖L2T‖ = z := by
    have heven := smoothCcToTensorHs_even_norm_eq_toL2_iter
      (I := I) (M := M) g 2 T
    change ‖smoothCcToTensorHs (I := I) (M := M) g (4 : ℝ) T‖ =
      ‖SmoothCcTensor.toL2 L2T‖ at heven
    rw [SmoothCcTensor.norm_toL2] at heven
    simpa only [z, norm_ccHs_eq_smoothHs] using heven.symm
  have hLY : ‖LY‖ =
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) Y‖ := by
    have heven := smoothCcToTensorHs_even_norm_eq_toL2_iter
      (I := I) (M := M) g 1 Y
    change ‖smoothCcToTensorHs (I := I) (M := M) g (2 : ℝ) Y‖ =
      ‖SmoothCcTensor.toL2 LY‖ at heven
    rw [SmoothCcTensor.norm_toL2] at heven
    simpa only [norm_ccHs_eq_smoothHs] using heven.symm
  have hpair :
      |tensorL2Inner (I := I) (M := M) g 0 2 L2T.toFun LY.toFun| ≤
        ‖L2T‖ * ‖LY‖ := by
    rw [← SmoothCcTensor.inner_def (I := I) (M := M) L2T LY]
    exact abs_real_inner_le_norm L2T LY
  have hY' :
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) Y‖ ≤
        D * x + (D + C) * x * y + C * x * y ^ 2 := by
    simpa only [x, y] using hY.trans_eq (by ring)
  have hfirst : 2 * z * (D * x) ≤
      e * z ^ 2 + e⁻¹ * D ^ 2 * y ^ 2 := by
    have hsq := pow_le_pow_left₀ hx hxy 2
    have hprod : (D * x) ^ 2 ≤ D ^ 2 * y ^ 2 := by
      have hfac := mul_nonneg (sq_nonneg D) (sub_nonneg.mpr hsq)
      nlinarith
    calc
      2 * z * (D * x) ≤ e * z ^ 2 + e⁻¹ * (D * x) ^ 2 :=
        two_mul_le_eps he
      _ ≤ e * z ^ 2 + e⁻¹ * D ^ 2 * y ^ 2 := by
        simpa only [mul_assoc] using add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr he.le))
  have hsecond : 2 * z * ((D + C) * x * y) ≤
      e * z ^ 2 + e⁻¹ * (D + C) ^ 2 * y ^ 2 := by
    have hx2 : x ^ 2 ≤ 1 := by nlinarith
    have hcore : ((D + C) * x * y) ^ 2 ≤
        (D + C) ^ 2 * y ^ 2 := by
      have hfac := mul_nonneg
        (mul_nonneg (sq_nonneg (D + C)) (sq_nonneg y))
        (sub_nonneg.mpr hx2)
      nlinarith
    calc
      2 * z * ((D + C) * x * y) ≤
          e * z ^ 2 + e⁻¹ * ((D + C) * x * y) ^ 2 :=
        two_mul_le_eps he
      _ ≤ e * z ^ 2 + e⁻¹ * (D + C) ^ 2 * y ^ 2 := by
        simpa only [mul_assoc] using add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hcore (inv_nonneg.mpr he.le))
  have hthird : 2 * z * (C * x * y ^ 2) ≤
      2 * C * R ^ 2 * z ^ 2 := by
    have hxy2 : x * y ^ 2 ≤ R ^ 2 * z := by
      calc
        x * y ^ 2 ≤ x * (x * z) :=
          mul_le_mul_of_nonneg_left hinterp hx
        _ ≤ R ^ 2 * z := by
          have hx2 : x ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hx hxR 2
          nlinarith
    nlinarith [mul_nonneg hC hz, mul_nonneg hR hR]
  change
    2 * |tensorL2Inner (I := I) (M := M) g 0 2 L2T.toFun LY.toFun| ≤ _
  calc
    2 * |tensorL2Inner (I := I) (M := M) g 0 2 L2T.toFun LY.toFun| ≤
        2 * (z * ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) Y‖) := by
      rw [← hL2T, ← hLY]
      exact mul_le_mul_of_nonneg_left hpair (by norm_num)
    _ ≤ 2 * z * (D * x + (D + C) * x * y + C * x * y ^ 2) := by
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left hY' (mul_nonneg (by norm_num) hz)
    _ = 2 * z * (D * x) + 2 * z * ((D + C) * x * y) +
          2 * z * (C * x * y ^ 2) := by ring
    _ ≤ (e * z ^ 2 + e⁻¹ * D ^ 2 * y ^ 2) +
          (e * z ^ 2 + e⁻¹ * (D + C) ^ 2 * y ^ 2) +
          2 * C * R ^ 2 * z ^ 2 := by
      exact add_le_add (add_le_add hfirst hsecond) hthird
    _ = eta * z ^ 2 +
          (eta / 2)⁻¹ * (D ^ 2 + (D + C) ^ 2) * y ^ 2 +
          2 * C * R ^ 2 * z ^ 2 := by
      dsimp only [e]
      ring

theorem fourth_order_energy_pairing_bound_of_affine_h2_action_bound
    (g : SmoothRiemannianMetric I M)
    (T Y : SmoothCcTensor g 0 2)
    {eta C D R : ℝ}
    (heta : 0 < eta) (hC : 0 ≤ C)
    (hR : 0 ≤ R) (hR1 : R ≤ 1)
    (hT2 : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ R)
    (hY :
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) Y‖ ≤
        D * ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ *
            (1 + ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖) +
          C * ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ *
            (1 + ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖)) :
    2 * |tensorL2Inner (I := I) (M := M) g 0 2
        (oneMinusConnLapSmooth (I := I) g 0 2
          (oneMinusConnLapSmooth (I := I) g 0 2 T)).toFun
        (oneMinusConnLapSmooth (I := I) g 0 2 Y).toFun| ≤
      eta * ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 +
        ((eta / 2)⁻¹ * (D ^ 2 + 2 * (D ^ 2 + C ^ 2))) *
          ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 2 +
        2 * C * R *
          ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 := by
  let x : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖
  let y : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖
  let z : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖
  let e : ℝ := eta / 2
  let LT : SmoothCcTensor g 0 2 :=
    oneMinusConnLapSmooth (I := I) g 0 2 T
  let L2T : SmoothCcTensor g 0 2 :=
    oneMinusConnLapSmooth (I := I) g 0 2 LT
  let LY : SmoothCcTensor g 0 2 :=
    oneMinusConnLapSmooth (I := I) g 0 2 Y
  have hx : 0 ≤ x := norm_nonneg _
  have hy : 0 ≤ y := norm_nonneg _
  have hz : 0 ≤ z := norm_nonneg _
  have he : 0 < e := by
    dsimp only [e]
    positivity
  have hxR : x ≤ R := by simpa only [x] using hT2
  have hx1 : x ≤ 1 := hxR.trans hR1
  have hxy : x ≤ y := by
    let S3 := ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T
    have hinc := tensorHsInclusion_norm_le (I := I) (M := M)
      (g := g) (r := 0) (s := 2) (show (2 : ℝ) ≤ 3 by norm_num) S3
    have heq :
        tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
            (show (2 : ℝ) ≤ 3 by norm_num) S3 =
          ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T := by
      ext i
      simp only [S3, tensorHsInclusion_coeff_apply, ccTensorToHs_coeff]
    simpa only [x, y, S3, heq] using hinc
  have hinterp : y ^ 2 ≤ x * z := by
    dsimp only [x, y, z]
    exact ccTensorToHs_norm_three_sq_le_norm_two_mul_norm_four
      (I := I) (M := M) g 2 T
  have hL2T : ‖L2T‖ = z := by
    have heven := smoothCcToTensorHs_even_norm_eq_toL2_iter
      (I := I) (M := M) g 2 T
    change ‖smoothCcToTensorHs (I := I) (M := M) g (4 : ℝ) T‖ =
      ‖SmoothCcTensor.toL2 L2T‖ at heven
    rw [SmoothCcTensor.norm_toL2] at heven
    simpa only [z, norm_ccHs_eq_smoothHs] using heven.symm
  have hLY : ‖LY‖ =
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) Y‖ := by
    have heven := smoothCcToTensorHs_even_norm_eq_toL2_iter
      (I := I) (M := M) g 1 Y
    change ‖smoothCcToTensorHs (I := I) (M := M) g (2 : ℝ) Y‖ =
      ‖SmoothCcTensor.toL2 LY‖ at heven
    rw [SmoothCcTensor.norm_toL2] at heven
    simpa only [norm_ccHs_eq_smoothHs] using heven.symm
  have hpair :
      |tensorL2Inner (I := I) (M := M) g 0 2 L2T.toFun LY.toFun| ≤
        ‖L2T‖ * ‖LY‖ := by
    rw [← SmoothCcTensor.inner_def (I := I) (M := M) L2T LY]
    exact abs_real_inner_le_norm L2T LY
  have hY' :
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) Y‖ ≤
        D * x + (D * x + C) * y + C * y ^ 2 := by
    simpa only [x, y] using hY.trans_eq (by ring)
  have hfirst : 2 * z * (D * x) ≤
      e * z ^ 2 + e⁻¹ * D ^ 2 * y ^ 2 := by
    have hsq := pow_le_pow_left₀ hx hxy 2
    have hprod : (D * x) ^ 2 ≤ D ^ 2 * y ^ 2 := by
      have hfac := mul_nonneg (sq_nonneg D) (sub_nonneg.mpr hsq)
      nlinarith
    calc
      2 * z * (D * x) ≤ e * z ^ 2 + e⁻¹ * (D * x) ^ 2 :=
        two_mul_le_eps he
      _ ≤ e * z ^ 2 + e⁻¹ * D ^ 2 * y ^ 2 := by
        simpa only [mul_assoc] using add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr he.le))
  have hsecond : 2 * z * ((D * x + C) * y) ≤
      e * z ^ 2 + e⁻¹ * (2 * (D ^ 2 + C ^ 2)) * y ^ 2 := by
    have hx2 : x ^ 2 ≤ 1 := by nlinarith
    have hcoef : (D * x + C) ^ 2 ≤ 2 * (D ^ 2 + C ^ 2) := by
      nlinarith [sq_nonneg (D * x - C),
        mul_nonneg (sq_nonneg D) (sub_nonneg.mpr hx2)]
    have hcore : ((D * x + C) * y) ^ 2 ≤
        2 * (D ^ 2 + C ^ 2) * y ^ 2 := by
      calc
        ((D * x + C) * y) ^ 2 = (D * x + C) ^ 2 * y ^ 2 := by ring
        _ ≤ 2 * (D ^ 2 + C ^ 2) * y ^ 2 :=
          mul_le_mul_of_nonneg_right hcoef (sq_nonneg y)
    calc
      2 * z * ((D * x + C) * y) ≤
          e * z ^ 2 + e⁻¹ * ((D * x + C) * y) ^ 2 :=
        two_mul_le_eps he
      _ ≤ e * z ^ 2 + e⁻¹ * (2 * (D ^ 2 + C ^ 2)) * y ^ 2 := by
        simpa only [mul_assoc] using add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hcore (inv_nonneg.mpr he.le))
  have hthird : 2 * z * (C * y ^ 2) ≤
      2 * C * R * z ^ 2 := by
    have hy2 : y ^ 2 ≤ R * z := hinterp.trans (by
      exact mul_le_mul_of_nonneg_right hxR hz)
    nlinarith [mul_nonneg hC hz, mul_nonneg hR hz]
  change
    2 * |tensorL2Inner (I := I) (M := M) g 0 2 L2T.toFun LY.toFun| ≤ _
  calc
    2 * |tensorL2Inner (I := I) (M := M) g 0 2 L2T.toFun LY.toFun| ≤
        2 * (z * ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) Y‖) := by
      rw [← hL2T, ← hLY]
      exact mul_le_mul_of_nonneg_left hpair (by norm_num)
    _ ≤ 2 * z * (D * x + (D * x + C) * y + C * y ^ 2) := by
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left hY' (mul_nonneg (by norm_num) hz)
    _ = 2 * z * (D * x) + 2 * z * ((D * x + C) * y) +
          2 * z * (C * y ^ 2) := by ring
    _ ≤ (e * z ^ 2 + e⁻¹ * D ^ 2 * y ^ 2) +
          (e * z ^ 2 + e⁻¹ * (2 * (D ^ 2 + C ^ 2)) * y ^ 2) +
          2 * C * R * z ^ 2 := by
      exact add_le_add (add_le_add hfirst hsecond) hthird
    _ = eta * z ^ 2 +
          (eta / 2)⁻¹ * (D ^ 2 + 2 * (D ^ 2 + C ^ 2)) * y ^ 2 +
          2 * C * R * z ^ 2 := by
      dsimp only [e]
      ring

theorem fourth_order_energy_pairing_bound_of_linear_quadratic_h2_action_bound
    (g : SmoothRiemannianMetric I M)
    (T Y : SmoothCcTensor g 0 2)
    {eta C D E R : ℝ}
    (heta : 0 < eta) (hC : 0 ≤ C)
    (hR : 0 ≤ R) (hR1 : R ≤ 1)
    (hT2 : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ R)
    (hY :
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) Y‖ ≤
        D * ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ *
            (1 + ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖) +
          E * ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ +
          C * ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 2) :
    2 * |tensorL2Inner (I := I) (M := M) g 0 2
        (oneMinusConnLapSmooth (I := I) g 0 2
          (oneMinusConnLapSmooth (I := I) g 0 2 T)).toFun
        (oneMinusConnLapSmooth (I := I) g 0 2 Y).toFun| ≤
      eta * ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 +
        ((eta / 3)⁻¹ * (2 * D ^ 2 + E ^ 2)) *
          ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 2 +
        2 * C * R *
          ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 := by
  let x : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖
  let y : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖
  let z : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖
  let e : ℝ := eta / 3
  let LT : SmoothCcTensor g 0 2 :=
    oneMinusConnLapSmooth (I := I) g 0 2 T
  let L2T : SmoothCcTensor g 0 2 :=
    oneMinusConnLapSmooth (I := I) g 0 2 LT
  let LY : SmoothCcTensor g 0 2 :=
    oneMinusConnLapSmooth (I := I) g 0 2 Y
  have hx : 0 ≤ x := norm_nonneg _
  have hy : 0 ≤ y := norm_nonneg _
  have hz : 0 ≤ z := norm_nonneg _
  have he : 0 < e := by
    dsimp only [e]
    positivity
  have hxR : x ≤ R := by simpa only [x] using hT2
  have hx1 : x ≤ 1 := hxR.trans hR1
  have hxy : x ≤ y := by
    let S3 := ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T
    have hinc := tensorHsInclusion_norm_le (I := I) (M := M)
      (g := g) (r := 0) (s := 2) (show (2 : ℝ) ≤ 3 by norm_num) S3
    have heq :
        tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
            (show (2 : ℝ) ≤ 3 by norm_num) S3 =
          ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T := by
      ext i
      simp only [S3, tensorHsInclusion_coeff_apply, ccTensorToHs_coeff]
    simpa only [x, y, S3, heq] using hinc
  have hinterp : y ^ 2 ≤ x * z := by
    dsimp only [x, y, z]
    exact ccTensorToHs_norm_three_sq_le_norm_two_mul_norm_four
      (I := I) (M := M) g 2 T
  have hL2T : ‖L2T‖ = z := by
    have heven := smoothCcToTensorHs_even_norm_eq_toL2_iter
      (I := I) (M := M) g 2 T
    change ‖smoothCcToTensorHs (I := I) (M := M) g (4 : ℝ) T‖ =
      ‖SmoothCcTensor.toL2 L2T‖ at heven
    rw [SmoothCcTensor.norm_toL2] at heven
    simpa only [z, norm_ccHs_eq_smoothHs] using heven.symm
  have hLY : ‖LY‖ =
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) Y‖ := by
    have heven := smoothCcToTensorHs_even_norm_eq_toL2_iter
      (I := I) (M := M) g 1 Y
    change ‖smoothCcToTensorHs (I := I) (M := M) g (2 : ℝ) Y‖ =
      ‖SmoothCcTensor.toL2 LY‖ at heven
    rw [SmoothCcTensor.norm_toL2] at heven
    simpa only [norm_ccHs_eq_smoothHs] using heven.symm
  have hpair :
      |tensorL2Inner (I := I) (M := M) g 0 2 L2T.toFun LY.toFun| ≤
        ‖L2T‖ * ‖LY‖ := by
    rw [← SmoothCcTensor.inner_def (I := I) (M := M) L2T LY]
    exact abs_real_inner_le_norm L2T LY
  have hY' :
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) Y‖ ≤
        D * x + D * x * y + E * y + C * y ^ 2 := by
    simpa only [x, y] using hY.trans_eq (by ring)
  have hfirst : 2 * z * (D * x) ≤
      e * z ^ 2 + e⁻¹ * D ^ 2 * y ^ 2 := by
    have hsq := pow_le_pow_left₀ hx hxy 2
    have hprod : (D * x) ^ 2 ≤ D ^ 2 * y ^ 2 := by
      have hfac := mul_nonneg (sq_nonneg D) (sub_nonneg.mpr hsq)
      nlinarith
    calc
      2 * z * (D * x) ≤ e * z ^ 2 + e⁻¹ * (D * x) ^ 2 :=
        two_mul_le_eps he
      _ ≤ e * z ^ 2 + e⁻¹ * D ^ 2 * y ^ 2 := by
        simpa only [mul_assoc] using add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr he.le))
  have hsecond : 2 * z * (D * x * y) ≤
      e * z ^ 2 + e⁻¹ * D ^ 2 * y ^ 2 := by
    have hx2 : x ^ 2 ≤ 1 := by nlinarith
    have hprod : (D * x * y) ^ 2 ≤ D ^ 2 * y ^ 2 := by
      have hfac := mul_nonneg (mul_nonneg (sq_nonneg D) (sq_nonneg y))
        (sub_nonneg.mpr hx2)
      nlinarith
    calc
      2 * z * (D * x * y) ≤ e * z ^ 2 + e⁻¹ * (D * x * y) ^ 2 :=
        two_mul_le_eps he
      _ ≤ e * z ^ 2 + e⁻¹ * D ^ 2 * y ^ 2 := by
        simpa only [mul_assoc] using add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr he.le))
  have hthird : 2 * z * (E * y) ≤
      e * z ^ 2 + e⁻¹ * E ^ 2 * y ^ 2 := by
    simpa only [mul_pow, mul_assoc] using
      two_mul_le_eps (x := z) (y := E * y) he
  have hfourth : 2 * z * (C * y ^ 2) ≤
      2 * C * R * z ^ 2 := by
    have hy2 : y ^ 2 ≤ R * z := hinterp.trans
      (mul_le_mul_of_nonneg_right hxR hz)
    nlinarith [mul_nonneg hC hz, mul_nonneg hR hz]
  change
    2 * |tensorL2Inner (I := I) (M := M) g 0 2 L2T.toFun LY.toFun| ≤ _
  calc
    2 * |tensorL2Inner (I := I) (M := M) g 0 2 L2T.toFun LY.toFun| ≤
        2 * (z * ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) Y‖) := by
      rw [← hL2T, ← hLY]
      exact mul_le_mul_of_nonneg_left hpair (by norm_num)
    _ ≤ 2 * z * (D * x + D * x * y + E * y + C * y ^ 2) := by
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left hY' (mul_nonneg (by norm_num) hz)
    _ = 2 * z * (D * x) + 2 * z * (D * x * y) +
          2 * z * (E * y) + 2 * z * (C * y ^ 2) := by ring
    _ ≤ (e * z ^ 2 + e⁻¹ * D ^ 2 * y ^ 2) +
          (e * z ^ 2 + e⁻¹ * D ^ 2 * y ^ 2) +
          (e * z ^ 2 + e⁻¹ * E ^ 2 * y ^ 2) +
          2 * C * R * z ^ 2 := by
      exact add_le_add (add_le_add (add_le_add hfirst hsecond) hthird) hfourth
    _ = eta * z ^ 2 + (eta / 3)⁻¹ * (2 * D ^ 2 + E ^ 2) * y ^ 2 +
          2 * C * R * z ^ 2 := by
      dsimp only [e]
      ring

theorem ricciDeTurck_remainder_pairing_h4_uniform_bound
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
              ∀ (hdelta : gFibreOpBound (I := I) (M := M) g
                  (ccTensorBilinSymm (I := I) g T) delta)
                (hdeltaZ : gFibreOpBound (I := I) (M := M) g
                  (ccTensorBilinSymm (I := I) g
                    (0 : SmoothCcTensor g 0 2)) delta)
                {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
              ∀ {R : ℝ}, 0 ≤ R → R ≤ R2 →
              ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ R →
              let gs := metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s
              let R0 := rhsDecomposition0 (I := I) (M := M) g gBase T
                hdelta hdeltaZ s
              let K0 := metricPrincipalDefectCurvCoeff (I := I) g g
              let LT := oneMinusConnLapSmooth (I := I) g 0 2 T
              let HT := iteratedCovGrad (I := I) g 0 2 2 T
              let HLT := iteratedCovGrad (I := I) g 0 2 2 LT
              let Q : SmoothCcTensor g 0 2 → SmoothCcTensor g 2 2 := fun U =>
                ricciDeTurckTopOrderBilinearPairingCoefficient (I := I) (M := M) g T U hdelta hdeltaZ
                  ricciDecompositionQA ricciDecompositionQB lieDecompositionQ lieDecompositionEps s
              let Z := operatorFieldApply (I := I) (M := M) g 2 2 (Q T) T
              let Cross :=
                operatorFieldApply (I := I) (M := M) g 2 2 (Q LT) T +
                  operatorFieldApply (I := I) (M := M) g 2 2 (Q T) LT
              let PairComm :=
                oneMinusConnLapSmooth (I := I) g 0 2 Z -
                  operatorFieldApply (I := I) (M := M) g 2 2 (Q LT) T -
                  operatorFieldApply (I := I) (M := M) g 2 2 (Q T) LT + Z
              let C : SmoothCcTensor g 4 2 :=
                deTurckMetricPrincipalDefectTotal (I := I) (M := M) g gs -
                  deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g
              let J :=
                oneMinusConnLapSmooth (I := I) g 0 2
                    (operatorFieldApply (I := I) (M := M) g 2 2 (R0 + K0) T) +
                  PairComm +
                  (oneMinusConnLapSmooth (I := I) g 0 2
                      (operatorFieldApply (I := I) (M := M) g 4 2 C HT) -
                    operatorFieldApply (I := I) (M := M) g 4 2 C HLT) - Z
              let V := oneMinusConnLapSmooth (I := I) g 0 2 LT
              2 * |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun
                    (J + Cross).toFun| ≤
                eta * ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 +
                  G * (‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 2 +
                    ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 4) := by
  intro eta heta
  obtain ⟨delta2, R2, hdelta2, hdelta2third, hR2, hR2one, hcenter⟩ :=
    edge_center_pairing_abs_of_carrier_bound (I := I) (M := M)
      hDim gBase hΛ heta
  refine ⟨delta2, R2, hdelta2, hdelta2third, hR2, hR2one, ?_⟩
  intro g hEq hjet
  obtain ⟨Gd, hGd, hcenterG⟩ := hcenter g hEq hjet
  obtain ⟨D, hD, hcarrier⟩ :=
    ricciDeTurck_low_order_path_action_h2_bound (I := I) (M := M) hDim g gBase
  let Gc : ℝ := (eta / 8)⁻¹ * D ^ 2
  let G : ℝ := Gc + Gd
  have hGc : 0 ≤ Gc := by
    dsimp only [Gc]
    exact mul_nonneg (inv_nonneg.mpr (by positivity)) (sq_nonneg D)
  have hG : 0 ≤ G := add_nonneg hGc hGd
  refine ⟨G, hG, ?_⟩
  intro T hTsymm delta hdelta_le hdelta0 hdelta hdeltaZ s hs
    R hR hRle hT2
  let A : SmoothCcTensor g 2 2 :=
    RicciDeTurckLowOrder.pathIntegrand (I := I) (M := M)
        g gBase T hdelta hdeltaZ s +
      metricPrincipalDefectCurvCoeff (I := I) g g
  let Y : SmoothCcTensor g 0 2 :=
    operatorFieldApply (I := I) (M := M) g 2 2 A T
  let y : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖
  have hdelta_third : delta ≤ 1 / 3 := hdelta_le.trans hdelta2third
  have hY := hcarrier T hTsymm hdelta0 hdelta_third
    hdelta hdeltaZ hs
  have hRone : R ≤ 1 := hRle.trans hR2one
  have hpair := fourth_order_energy_pairing_bound_of_h2_polynomial_bound
    (I := I) (M := M) g T Y (eta := eta / 4)
    (by positivity) hRone hT2 (by
      simpa only [A, Y] using hY)
  have hpair' :
      2 * |tensorL2Inner (I := I) (M := M) g 0 2
          (oneMinusConnLapSmooth (I := I) g 0 2
            (oneMinusConnLapSmooth (I := I) g 0 2 T)).toFun
          (oneMinusConnLapSmooth (I := I) g 0 2 Y).toFun| ≤
        (eta / 4) *
            ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 +
          Gc * (y ^ 2 + y ^ 4) := by
    have heq : eta / 4 / 2 = eta / 8 := by ring
    simpa only [Gc, y, heq] using hpair
  have hassembled := hcenterG T hTsymm hdelta_le hdelta0
    hdelta hdeltaZ hs hR hRle hT2 (Lc := Gc * (y ^ 2 + y ^ 4)) (by
      simpa only [Y, A, y] using hpair')
  dsimp only at hassembled ⊢
  have hy4 : 0 ≤ y ^ 4 := by positivity
  calc
    _ ≤ eta * ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 +
        Gc * (y ^ 2 + y ^ 4) + Gd * y ^ 2 := by
      simpa only [y] using hassembled
    _ ≤ eta * ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 +
        G * (y ^ 2 + y ^ 4) := by
      dsimp only [G]
      nlinarith [mul_nonneg hGd hy4]

theorem ricciDeTurck_remainder_path_pairing_h4_uniform_bound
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
              let V := oneMinusConnLapSmooth (I := I) g 0 2 LT
              2 * |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun
                    (B02 + operatorFieldApply (I := I) (M := M) g 2 2 K0 LT).toFun| ≤
                eta * ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 +
                  G * (‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 2 +
                    ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 4) := by
  intro eta heta
  obtain ⟨delta2, R2, hdelta2, hdelta2third, hR2, hR2one, hpoint⟩ :=
    ricciDeTurck_remainder_pairing_h4_uniform_bound (I := I) (M := M) hDim gBase hΛ heta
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
  let V := oneMinusConnLapSmooth (I := I) g 0 2 LT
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
    eta * ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 +
      G * (‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 2 +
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
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Pairing/TopOrderH4Bounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Pairing/LowerScaleFourthOrderBounds.lean ======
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
  (operatorFieldApply ccTensorToHs ccTensorToHs_smul deTurckMetricPrincipalDefectTotal oneMinusConnLapSmooth
   metricPrincipalDefectCurvCoeff)

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

theorem exists_uniform_lower_scale_h4_pairing_bound_with_caps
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
                (oneMinusConnLapSmooth (I := I) g 0 2 T)
              2 * |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun
                    (oneMinusConnLapSmooth (I := I) g 0 2
                      (A.secondOrderAction (I := I) (M := M) T +
                        A.firstOrderAction (I := I) (M := M) T)).toFun| ≤
                eta * ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 +
                  G * (‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 2 +
                    ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 4) := by
  intro eta heta
  let e : ℝ := eta / 3
  have he : 0 < e := by dsimp only [e]; positivity
  obtain ⟨delta0, Re, hdelta0, hdelta0third, hRe, hReone, hedge⟩ :=
    ricciDeTurck_remainder_path_pairing_h4_uniform_bound (I := I) (M := M) hDim gBase hΛ he
  refine ⟨delta0, hdelta0, hdelta0third, ?_⟩
  intro delta hdelta hdelta_le
  have hdeltathird : delta ≤ 1 / 3 := hdelta_le.trans hdelta0third
  have hdeltalt : delta < 1 := lt_of_le_of_lt hdeltathird (by norm_num)
  obtain ⟨Rl, Gl, hRl, hRlone, hGl, hlow⟩ :=
    low1_pair_abs_uniform (I := I) (M := M) hDim gBase hΛ
      hdelta.le hdeltalt he
  obtain ⟨Rt, hRt, htop⟩ :=
    top_pair_abs_uniform (I := I) (M := M) hDim gBase hΛ he
  let R0 : ℝ := min Re (min Rl Rt)
  have hR0 : 0 < R0 := by
    dsimp only [R0]
    exact lt_min hRe (lt_min hRl hRt)
  have hR0one : R0 ≤ 1 := by
    exact (min_le_left Re (min Rl Rt)).trans hReone
  refine ⟨R0, hR0, hR0one, ?_⟩
  intro g hEq hjet
  obtain ⟨Ge, hGe, hedgeG⟩ := hedge g hEq hjet
  let G : ℝ := Ge + Gl
  have hG : 0 ≤ G := add_nonneg hGe hGl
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
  let V := oneMinusConnLapSmooth (I := I) g 0 2 LT
  let y : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖
  let z : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖
  have hRRe : R ≤ Re := hRR0.trans (min_le_left _ _)
  have hRRl : R ≤ Rl := hRR0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hRRt : R ≤ Rt := hRR0.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hcenter := hedgeG T hTsymm (delta := delta) hdelta_le hdelta.le
    hdelta_lt hdeltaT hdeltaZ hR hRRe hT2
  have hlow1 := hlow g hEq hjet T hdeltaT hdeltaZ hR hRRl hT2
  have hzero : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
      (0 : SmoothCcTensor g 0 2)‖ ≤ R := by
    rw [show (0 : SmoothCcTensor g 0 2) =
        (0 : ℝ) • (0 : SmoothCcTensor g 0 2) from (zero_smul ℝ _).symm,
      ccTensorToHs_smul, zero_smul, norm_zero]
    exact hR
  have htop2 := htop g hEq hjet T (0 : SmoothCcTensor g 0 2)
    hdelta_lt hdeltaT hdelta_lt hdeltaZ hR hRRt hT2 hzero T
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
  have hcenter' : 2 * |Inner.inner ℝ V X| ≤ e * z ^ 2 + Ge * (y ^ 2 + y ^ 4) := by
    simpa only [V, X, B02, P0, P2, K0, LT, HT, HLT, y, z,
      SmoothCcTensor.inner_def] using hcenter
  have hlow1' : 2 * |Inner.inner ℝ V Y1| ≤ e * z ^ 2 + Gl * y ^ 2 := by
    simpa only [V, Y1, P1, LT, y, z, SmoothCcTensor.inner_def] using hlow1
  have htop2' : 2 * |Inner.inner ℝ V Y2| ≤ e * z ^ 2 := by
    simpa only [V, Y2, P2, Φ0, LT, HLT, z, SmoothCcTensor.inner_def] using htop2
  change 2 * |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun
      (oneMinusConnLapSmooth (I := I) g 0 2
        (A.secondOrderAction (I := I) (M := M) T + A.firstOrderAction (I := I) (M := M) T)).toFun| ≤
    eta * z ^ 2 + G * (y ^ 2 + y ^ 4)
  rw [hdecomp, ← SmoothCcTensor.inner_def]
  calc
    2 * |Inner.inner ℝ
          (oneMinusConnLapSmooth (I := I) g 0 2 LT) (X + Y1 + Y2)| ≤
        2 * |Inner.inner ℝ V X| +
          2 * |Inner.inner ℝ V Y1| + 2 * |Inner.inner ℝ V Y2| := by
      simpa only [V] using htri
    _ ≤ (e * z ^ 2 + Ge * (y ^ 2 + y ^ 4)) +
          (e * z ^ 2 + Gl * y ^ 2) + e * z ^ 2 := by
      gcongr
    _ ≤ eta * z ^ 2 + G * (y ^ 2 + y ^ 4) := by
      dsimp only [e, G]
      nlinarith [mul_nonneg hGl (sq_nonneg y), mul_nonneg hGl (by positivity)]
    _ = eta * ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 +
          G * (‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 2 +
            ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 4) := by
      rfl

theorem exists_uniform_lower_scale_h4_pairing_bound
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
                (oneMinusConnLapSmooth (I := I) g 0 2 T)
              2 * |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun
                    (oneMinusConnLapSmooth (I := I) g 0 2
                      (A.secondOrderAction (I := I) (M := M) T +
                        A.firstOrderAction (I := I) (M := M) T)).toFun| ≤
                eta * ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 +
                  G * (‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 2 +
                    ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 4) := by
  intro eta heta
  obtain ⟨delta, hdelta, hdeltathird, hpair⟩ :=
    exists_uniform_lower_scale_h4_pairing_bound_with_caps (I := I) (M := M) hDim gBase hΛ heta
  obtain ⟨R0, hR0, hR0one, hpair0⟩ := hpair hdelta le_rfl
  exact ⟨delta, R0, hdelta, hdeltathird, hR0, hR0one, hpair0⟩

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Pairing/LowerScaleFourthOrderBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Pairing/GalerkinSobolevThreeBounds.lean ======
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

theorem galerkin_background_action_sobolev_three_pairing_bound_for_smaller_metric_perturbations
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
                2 * |theta * (∑ i ∈ F,
                    tensorSobolevWeight (I := I) (M := M) i (3 : ℝ) *
                      (c i * (galerkinActionVectorBackground (I := I) (M := M) g gBase
                        hR hdelta_lt hreal F c).coeff i))| ≤
                  eta * E4 + G * (E3 + E3 ^ 2) := by
  intro eta heta
  obtain ⟨delta0, hdelta0, hdelta0third, hpair⟩ :=
    exists_uniform_lower_scale_h4_pairing_bound_with_caps (I := I) (M := M) hDim gBase hΛ heta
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
  have hdiag := galerkinTermPair3_diag (I := I) (M := M) g gBase hR
    hdelta_lt hdelta.le hdeltathird hreal F c
  have hT3 : ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ≤
      Real.sqrt E3 := by
    rw [norm_ccHs_eq_smoothHs]
    simpa only [T, E3] using galerkinRepHs_le (I := I) (M := M) g 3 hR F c
  have hT4 : ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ≤
      Real.sqrt E4 := by
    rw [norm_ccHs_eq_smoothHs]
    simpa only [T, E4] using galerkinRepHs_le (I := I) (M := M) g 4 hR F c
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
  have hT3four : ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 4 ≤
      E3 ^ 2 := by
    nlinarith [sq_nonneg
      (‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 2 - E3)]
  have hrhs :
      eta * ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 +
          G * (‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 2 +
            ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 4) ≤
        eta * E4 + G * (E3 + E3 ^ 2) := by
    exact add_le_add (mul_le_mul_of_nonneg_left hT4sq heta.le)
      (mul_le_mul_of_nonneg_left (add_le_add hT3sq hT3four) hG)
  change 2 * |theta * (∑ i ∈ F,
      tensorSobolevWeight (I := I) (M := M) i (3 : ℝ) *
        (c i * (galerkinActionVectorBackground (I := I) (M := M) g gBase hR
          hdelta_lt hreal F c).coeff i))| ≤ eta * E4 + G * (E3 + E3 ^ 2)
  calc
    _ = 2 * |tensorL2Inner (I := I) (M := M) g 0 2
        (oneMinusConnLapSmoothIter (I := I) g 0 2 2 T).toFun
        (oneMinusConnLapSmoothIter (I := I) g 0 2 1
          ((lowerScaleActionCoefficients (I := I) (M := M) g gBase T
            hdelta_lt hT hZ).secondOrderAction (I := I) (M := M) T +
            (lowerScaleActionCoefficients (I := I) (M := M) g gBase T
              hdelta_lt hT hZ).firstOrderAction (I := I) (M := M) T)).toFun| := by
      rw [hdiag]
    _ ≤ eta * ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 +
          G * (‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 2 +
            ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 4) := by
      simpa only [oneMinusConnLapSmoothIter_succ,
        oneMinusConnLapSmoothIter_zero] using hmain
    _ ≤ eta * E4 + G * (E3 + E3 ^ 2) := hrhs

theorem galerkin_background_action_sobolev_three_pairing_bound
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
                2 * |theta * (∑ i ∈ F,
                    tensorSobolevWeight (I := I) (M := M) i (3 : ℝ) *
                      (c i * (galerkinActionVectorBackground (I := I) (M := M) g gBase
                        hR hdelta_lt hreal F c).coeff i))| ≤
                  eta * E4 + G * (E3 + E3 ^ 2) := by
  intro eta heta
  obtain ⟨delta, hdelta, hdeltathird, hpair⟩ :=
    galerkin_background_action_sobolev_three_pairing_bound_for_smaller_metric_perturbations (I := I) (M := M) hDim gBase hΛ heta
  obtain ⟨R0, hR0, hR0one, hpair0⟩ := hpair hdelta le_rfl
  exact ⟨delta, R0, hdelta, hdeltathird, hR0, hR0one, hpair0⟩

theorem galerkin_background_action_sobolev_three_pairing_bound_of_low_view_norm_le_for_smaller_perturbations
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
                    tensorSobolevWeight (I := I) (M := M) i (3 : ℝ) *
                      (c i * (galerkinActionVectorBackground (I := I) (M := M) g gBase
                        hR hdelta_lt hreal F c).coeff i)| ≤
                  eta * (∑ i ∈ F,
                    tensorSobolevWeight (I := I) (M := M) i (4 : ℝ) * (c i) ^ 2) +
                  G * ((∑ i ∈ F,
                    tensorSobolevWeight (I := I) (M := M) i (3 : ℝ) * (c i) ^ 2) +
                    (∑ i ∈ F,
                      tensorSobolevWeight (I := I) (M := M) i (3 : ℝ) *
                        (c i) ^ 2) ^ 2) := by
  intro eta heta
  obtain ⟨delta0, hdelta0, hdelta0third, hpair⟩ :=
    galerkin_background_action_sobolev_three_pairing_bound_for_smaller_metric_perturbations (I := I) (M := M) hDim gBase hΛ heta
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
    rw [Finset.sum_eq_zero fun i hi => by rw [hc i hi]; ring]
    simpa only [abs_zero, mul_zero] using
      add_nonneg (mul_nonneg heta.le hE4)
        (mul_nonneg hG (add_nonneg hE3
          (sq_nonneg (∑ i ∈ F,
            tensorSobolevWeight (I := I) (M := M) i (3 : ℝ) * (c i) ^ 2))))
  · have hqpos : 0 < q := lt_of_le_of_ne (by positivity) (Ne.symm hq0)
    have hone : (1 : ℝ) ≤ R / q := (one_le_div hqpos).2 (by simpa only [q] using hmem)
    simpa only [q, min_eq_left hone, one_mul] using hraw

theorem galerkin_background_action_sobolev_three_pairing_bound_of_low_view_norm_le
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
                    tensorSobolevWeight (I := I) (M := M) i (3 : ℝ) *
                      (c i * (galerkinActionVectorBackground (I := I) (M := M) g gBase
                        hR hdelta_lt hreal F c).coeff i)| ≤
                  eta * (∑ i ∈ F,
                    tensorSobolevWeight (I := I) (M := M) i (4 : ℝ) * (c i) ^ 2) +
                  G * ((∑ i ∈ F,
                    tensorSobolevWeight (I := I) (M := M) i (3 : ℝ) * (c i) ^ 2) +
                    (∑ i ∈ F,
                      tensorSobolevWeight (I := I) (M := M) i (3 : ℝ) *
                        (c i) ^ 2) ^ 2) := by
  intro eta heta
  obtain ⟨delta, hdelta, hdeltathird, hpair⟩ :=
    galerkin_background_action_sobolev_three_pairing_bound_of_low_view_norm_le_for_smaller_perturbations (I := I) (M := M) hDim gBase hΛ heta
  obtain ⟨R0, hR0, hR0one, hpair0⟩ := hpair hdelta le_rfl
  exact ⟨delta, R0, hdelta, hdeltathird, hR0, hR0one, hpair0⟩

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Pairing/GalerkinSobolevThreeBounds.lean ======
