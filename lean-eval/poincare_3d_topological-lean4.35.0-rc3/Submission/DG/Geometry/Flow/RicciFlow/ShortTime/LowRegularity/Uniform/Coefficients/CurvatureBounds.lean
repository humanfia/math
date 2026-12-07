-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Spectral/Intrinsic/DeTurck/MetricPrincipalDefect/SelfBound.lean, DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/Curvature/GradientSlotBounds.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Application/CovariantDerivativeSlotBounds.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Coefficients/CurvatureBounds.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Spectral.Intrinsic.DeTurck.MetricPrincipalDefect.Defs
import Submission.DG.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.CometricTraceSelf
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.Permutation.FiberNorm
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.Curvature.GradientSlot
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.OperatorField.Bounds.FiberNormJets
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Bounds.Uniform.Curvature.FirstJet
import Submission.DG.Analysis.Spectral.Intrinsic.DeTurck.MetricPrincipalDefect.Symmetry
import Submission.DG.Analysis.Spectral.Intrinsic.Garding.Pairing.FaithfulH1Embedding
import Submission.DG.Analysis.Spectral.Tensor.Estimates.Embedding.H2PointwiseUniform
import Submission.DG.Analysis.Spectral.Tensor.SobolevScale.Jet.Bochner.LaplacianIterateLadder
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Bounds.Uniform.Sobolev.GagliardoNirenberg
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Application.CovariantTensorBounds

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Spectral/Intrinsic/DeTurck/MetricPrincipalDefect/SelfBound.lean ======
section


open DifferentialGeometry.TensorMetric (
  riemannianFiberNormSq riemannianFiberNormSq_add_le
  riemannianFiberNormSq_eq_tensorInnerPointwise riemannianFiberNormSq_nonneg
  riemannianFiberNormSq_sub_le riemannianFiberNormSq_zero tensorInnerPointwise_smul_left
  tensorInnerPointwise_smul_right)

set_option autoImplicit false

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Sobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

def phiSelfC (i : ℕ) : ℝ :=
  if i = 0 then 34 * (Module.finrank ℝ E : ℝ) ^ 6 else 0

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
theorem phiSelfC_nonneg (i : ℕ) : 0 ≤ phiSelfC (E := E) i := by
  by_cases hi : i = 0
  · simp only [phiSelfC, hi, ite_eq_left]
    positivity
  · simp [phiSelfC, hi]

private def selfTraceC (i : ℕ) : ℝ :=
  if i = 0 then (Module.finrank ℝ E : ℝ) ^ 6 else 0

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private theorem phiSelfC_eq (i : ℕ) :
    phiSelfC (E := E) i = 34 * selfTraceC (E := E) i := by
  by_cases hi : i = 0 <;> simp [phiSelfC, selfTraceC, hi]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private theorem selfTraceC_nonneg (i : ℕ) :
    0 ≤ selfTraceC (E := E) i := by
  by_cases hi : i = 0
  · simp only [selfTraceC, hi, ite_eq_left]
    positivity
  · simp [selfTraceC, hi]

omit [SigmaCompactSpace M] in
private theorem doubleTrace_grid
    (g : SmoothRiemannianMetric I M) (i : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g 4 (2 + i) x
        ((iteratedCovGrad (I := I) g 4 2 i
          (cometricDoubleTraceField (I := I) g 2)).toSection x) ≤
      selfTraceC (E := E) i := by
  match i with
  | 0 =>
      rw [iteratedCovGrad_zero]
      simpa only [selfTraceC, ite_eq_left] using
        (cometricTrace_riemannianFiberNormSq (I := I) (M := M) g x)
  | (i' + 1) =>
      rw [iteratedCovGrad_eq_zero_of_covGrad_eq_zero
        (I := I) (M := M) g 4 2
        (cometricDoubleTraceField (I := I) g 2)
        (cometricDoubleTraceField_covGrad_eq_zero (I := I) g 2) i']
      rw [show ((0 : SmoothCcTensor g 4 (2 + (i' + 1))).toSection x) =
          (0 : TensorRSSpace 4 (2 + (i' + 1)) I x) from by
        rw [SmoothCcTensor.toSection_zero]
        rfl]
      rw [riemannianFiberNormSq_zero]
      simp [selfTraceC]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private theorem traceSelf_eq (g : SmoothRiemannianMetric I M) :
    traceHessianCoeff (I := I) (M := M) g g =
      reindexCoefficientInputSlots (I := I) (M := M) g 4 2
        (cometricDoubleTraceField (I := I) g 2) traceHessianSlotPerm := by
  apply DifferentialGeometry.Integral.L2.SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [traceHessianCoeff_toSection, reindexCoefficientInputSlots_toSection]
  apply ContinuousLinearMap.ext
  intro D
  rw [reindexCoefficientInputSlotsFiber_apply, cometricDoubleTraceField_toSection,
    traceHessianFib, ContinuousLinearMap.comp_apply, domDomCongrFib_apply]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private theorem pureSelf_eq (g : SmoothRiemannianMetric I M) :
    cometricDoubleTraceCoefficient (I := I) (M := M) g g =
      cometricDoubleTraceField (I := I) g 2 := by
  apply DifferentialGeometry.Integral.L2.SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [cometricDoubleTraceCoefficient_toSection, cometricDoubleTraceField_toSection]

omit [SigmaCompactSpace M] in
private theorem traceSelf_grid
    (g : SmoothRiemannianMetric I M) (i : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g 4 (2 + i) x
        ((iteratedCovGrad (I := I) g 4 2 i
          (traceHessianCoeff (I := I) (M := M) g g)).toSection x) ≤
      selfTraceC (E := E) i := by
  rw [traceSelf_eq (I := I) (M := M) g]
  rw [DifferentialGeometry.Analysis.Spectral.riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq
    (I := I) (M := M) g 4 2
    (cometricDoubleTraceField (I := I) g 2) traceHessianSlotPerm i x]
  exact doubleTrace_grid (I := I) (M := M) g i x

omit [SigmaCompactSpace M] in
private theorem pureSelf_grid
    (g : SmoothRiemannianMetric I M) (i : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g 4 (2 + i) x
        ((iteratedCovGrad (I := I) g 4 2 i
          (cometricDoubleTraceCoefficient (I := I) (M := M) g g)).toSection x) ≤
      selfTraceC (E := E) i := by
  rw [pureSelf_eq (I := I) (M := M) g]
  exact doubleTrace_grid (I := I) (M := M) g i x

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem riemannianFiberNormSq_smul
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (c : ℝ) (v : TensorRSSpace r s I x) :
    riemannianFiberNormSq (I := I) (M := M) g r s x (c • v) =
      c ^ 2 * riemannianFiberNormSq (I := I) (M := M) g r s x v := by
  rw [riemannianFiberNormSq_eq_tensorInnerPointwise
      (I := I) (M := M) g r s x (c • v),
    riemannianFiberNormSq_eq_tensorInnerPointwise
      (I := I) (M := M) g r s x v]
  rw [TensorRSSpace.toModel_smul, tensorInnerPointwise_smul_left,
    tensorInnerPointwise_smul_right]
  ring

omit [SigmaCompactSpace M] in
private theorem ricciSelf_riemannianFiberNormSq_le
    (g : SmoothRiemannianMetric I M) (i : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g 4 (2 + i) x
        ((iteratedCovGrad (I := I) g 4 2 i
          (ricciDeTurckPrincipalCoefficient (I := I) (M := M) g g)).toSection x) ≤
      (10 / 4 : ℝ) *
        riemannianFiberNormSq (I := I) (M := M) g 4 (2 + i) x
          ((iteratedCovGrad (I := I) g 4 2 i
            (cometricDoubleTraceField (I := I) g 2)).toSection x) := by
  classical
  set R3 := cometricDoubleTraceField (I := I) g 2 with hR3
  set R1 := reindexCoefficientInputSlots (I := I) (M := M) g 4 2 R3 koszulSlotPerm with hR1
  set R2 := reindexCoefficientInputSlots (I := I) (M := M) g 4 2
    (rsDomDomCongrSection (I := I) (M := M) g 4 2
      (Equiv.swap (0 : Fin 2) 1) R3) koszulSlotPerm with hR2
  set A := ricciDeTurckPrincipalCoefficient (I := I) (M := M) g g with hA
  have hid : A + A = R1 + R2 - R3 := by
    rw [hA, hR1, hR2, hR3, ricciSelf_eq (I := I) (M := M) g]
    module
  have hiter :
      iteratedCovGrad (I := I) g 4 2 i A +
          iteratedCovGrad (I := I) g 4 2 i A =
        iteratedCovGrad (I := I) g 4 2 i R1 +
          iteratedCovGrad (I := I) g 4 2 i R2 -
          iteratedCovGrad (I := I) g 4 2 i R3 := by
    rw [← iteratedCovGrad_add, hid, iteratedCovGrad_sub, iteratedCovGrad_add]
  have hsec :
      (iteratedCovGrad (I := I) g 4 2 i A).toSection x +
          (iteratedCovGrad (I := I) g 4 2 i A).toSection x =
        (iteratedCovGrad (I := I) g 4 2 i R1).toSection x +
          (iteratedCovGrad (I := I) g 4 2 i R2).toSection x -
          (iteratedCovGrad (I := I) g 4 2 i R3).toSection x := by
    have hcg := congrArg (fun T : SmoothCcTensor g 4 (2 + i) =>
      (T.toSection x : TensorRSSpace 4 (2 + i) I x)) hiter
    simpa only [SmoothCcTensor.toSection_add, SmoothCcTensor.toSection_sub,
      ContMDiffSection.coe_add, ContMDiffSection.coe_sub,
      Pi.add_apply, Pi.sub_apply] using hcg
  set PA0 := (iteratedCovGrad (I := I) g 4 2 i A).toSection x with hPA0
  set PA := (iteratedCovGrad (I := I) g 4 2 i R1).toSection x with hPA
  set PB := (iteratedCovGrad (I := I) g 4 2 i R2).toSection x with hPB
  set PC := (iteratedCovGrad (I := I) g 4 2 i R3).toSection x with hPC
  have hbA :
      riemannianFiberNormSq (I := I) (M := M) g 4 (2 + i) x PA =
        riemannianFiberNormSq (I := I) (M := M) g 4 (2 + i) x PC := by
    rw [hPA, hPC, hR1]
    exact DifferentialGeometry.Analysis.Spectral.riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq
      (I := I) (M := M) g 4 2 R3 koszulSlotPerm i x
  have hbB :
      riemannianFiberNormSq (I := I) (M := M) g 4 (2 + i) x PB =
        riemannianFiberNormSq (I := I) (M := M) g 4 (2 + i) x PC := by
    rw [hPB, hPC, hR2]
    rw [DifferentialGeometry.Analysis.Spectral.riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq
      (I := I) (M := M) g 4 2
      (rsDomDomCongrSection (I := I) (M := M) g 4 2
        (Equiv.swap (0 : Fin 2) 1) R3) koszulSlotPerm i x]
    exact DifferentialGeometry.Analysis.Spectral.riemannianFiberNormSq_iteratedCovGrad_rs_eq_of_section_domDomCongr
      (I := I) (M := M) g 4 2 (Equiv.swap (0 : Fin 2) 1) R3
      (rsDomDomCongrSection (I := I) (M := M) g 4 2
        (Equiv.swap (0 : Fin 2) 1) R3)
      (fun y d => by
        rw [rsDomDomCongrSection_toSection, toModel_rsDomDomCongr_apply]) i x
  have hnegC :
      riemannianFiberNormSq (I := I) (M := M) g 4 (2 + i) x (-PC) =
        riemannianFiberNormSq (I := I) (M := M) g 4 (2 + i) x PC := by
    rw [← neg_one_smul ℝ PC, riemannianFiberNormSq_smul (I := I) (M := M)]
    norm_num
  have hsum :
      riemannianFiberNormSq (I := I) (M := M) g 4 (2 + i) x
          (PA + PB - PC) ≤
        4 * riemannianFiberNormSq (I := I) (M := M) g 4 (2 + i) x PC +
          4 * riemannianFiberNormSq (I := I) (M := M) g 4 (2 + i) x PC +
          2 * riemannianFiberNormSq (I := I) (M := M) g 4 (2 + i) x PC := by
    have h1 := riemannianFiberNormSq_add_le
      (I := I) (M := M) g 4 (2 + i) x (PA + PB) (-PC)
    have h2 := riemannianFiberNormSq_add_le
      (I := I) (M := M) g 4 (2 + i) x PA PB
    rw [hnegC] at h1
    rw [show PA + PB - PC = (PA + PB) + (-PC) from sub_eq_add_neg _ _]
    linarith [h1, h2, hbA, hbB,
      riemannianFiberNormSq_nonneg (I := I) (M := M) g 4 (2 + i) x PA,
      riemannianFiberNormSq_nonneg (I := I) (M := M) g 4 (2 + i) x PB,
      riemannianFiberNormSq_nonneg (I := I) (M := M) g 4 (2 + i) x PC]
  have hlhs4 :
      riemannianFiberNormSq (I := I) (M := M) g 4 (2 + i) x (PA0 + PA0) =
        4 * riemannianFiberNormSq (I := I) (M := M) g 4 (2 + i) x PA0 := by
    rw [show PA0 + PA0 = (2 : ℝ) • PA0 from (two_smul ℝ PA0).symm,
      riemannianFiberNormSq_smul (I := I) (M := M)]
    norm_num
  have hkey :
      4 * riemannianFiberNormSq (I := I) (M := M) g 4 (2 + i) x PA0 ≤
        10 * riemannianFiberNormSq (I := I) (M := M) g 4 (2 + i) x PC := by
    rw [← hlhs4, hsec]
    linarith [hsum]
  linarith [hkey,
    riemannianFiberNormSq_nonneg (I := I) (M := M) g 4 (2 + i) x PC]

omit [SigmaCompactSpace M] in
private theorem ricciSelf_grid
    (g : SmoothRiemannianMetric I M) (i : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g 4 (2 + i) x
        ((iteratedCovGrad (I := I) g 4 2 i
          (ricciDeTurckPrincipalCoefficient (I := I) (M := M) g g)).toSection x) ≤
      selfTraceC (E := E) i := by
  match i with
  | 0 =>
      let z : ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
        fun _ => 0
      have htie : ∀ (y : M) (v w : TangentSpace I y),
          g.inner y v w = g.inner y v w + z y v w := by
        intro y v w
        simp only [z, zero_apply, add_zero]
      have hz : gFibreOpBound (I := I) (M := M) g z 0 := by
        intro y v w
        simp only [z, zero_apply, abs_zero, zero_mul, le_refl]
      have hricci := riemannianFiberNormSq_ricciDeTurckPrincipalCoefficientFiber_le
        (I := I) (M := M) g g z htie
          (show (0 : ℝ) < 1 by norm_num) (show (0 : ℝ) ≤ 0 by norm_num) hz x
      rw [iteratedCovGrad_zero, ricciDeTurckPrincipalCoefficient_toSection]
      refine hricci.trans (le_of_eq ?_)
      simp only [selfTraceC, ite_eq_left, sub_zero, div_one, mul_one]
      ring
  | (i' + 1) =>
      have hmain := ricciSelf_riemannianFiberNormSq_le (I := I) (M := M) g (i' + 1) x
      have htrace := doubleTrace_grid (I := I) (M := M) g (i' + 1) x
      have htrace_nn := riemannianFiberNormSq_nonneg
        (I := I) (M := M) g 4 (2 + (i' + 1)) x
          ((iteratedCovGrad (I := I) g 4 2 (i' + 1)
            (cometricDoubleTraceField (I := I) g 2)).toSection x)
      simp only [selfTraceC, Nat.succ_ne_zero, ite_false] at htrace ⊢
      linarith

omit [SigmaCompactSpace M] in
theorem phiSelf_grid
    (g : SmoothRiemannianMetric I M) (i : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g 4 (2 + i) x
        ((iteratedCovGrad (I := I) g 4 2 i
          (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g -
            cometricDoubleTraceCoefficient (I := I) (M := M) g g)).toSection x) ≤
      phiSelfC (E := E) i := by
  classical
  let ρA : Equiv.Perm (Fin 4) :=
    traceHessianSlotPerm⁻¹ * deTurckLieSecondOrderDivSlotPermA
  let ρB : Equiv.Perm (Fin 4) :=
    traceHessianSlotPerm⁻¹ * deTurckLieSecondOrderDivSlotPermAT
  set A := (iteratedCovGrad (I := I) g 4 2 i
    (reindexCoefficientInputSlots (I := I) (M := M) g 4 2
      (traceHessianCoeff (I := I) (M := M) g g) ρA)).toSection x with hA
  set B := (iteratedCovGrad (I := I) g 4 2 i
    (reindexCoefficientInputSlots (I := I) (M := M) g 4 2
      (traceHessianCoeff (I := I) (M := M) g g) ρB)).toSection x with hB
  set R := (iteratedCovGrad (I := I) g 4 2 i
    (ricciDeTurckPrincipalCoefficient (I := I) (M := M) g g)).toSection x with hR
  set P := (iteratedCovGrad (I := I) g 4 2 i
    (cometricDoubleTraceCoefficient (I := I) (M := M) g g)).toSection x with hP
  have hsec :
      (iteratedCovGrad (I := I) g 4 2 i
        (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g -
          cometricDoubleTraceCoefficient (I := I) (M := M) g g)).toSection x =
        A + B - (R + R) - P := by
    rw [deTurckMetricPrincipalDefectTotal_eq_reindex (I := I) (M := M) g g,
      iteratedCovGrad_sub, iteratedCovGrad_sub,
      iteratedCovGrad_add, iteratedCovGrad_add,
      SmoothCcTensor.toSection_sub, SmoothCcTensor.toSection_sub,
      SmoothCcTensor.toSection_add, SmoothCcTensor.toSection_add,
      ContMDiffSection.coe_sub, ContMDiffSection.coe_sub,
      ContMDiffSection.coe_add, ContMDiffSection.coe_add,
      Pi.sub_apply, Pi.sub_apply, Pi.add_apply, Pi.add_apply]
  have hAbound :
      riemannianFiberNormSq (I := I) (M := M) g 4 (2 + i) x A ≤
        selfTraceC (E := E) i := by
    rw [hA, DifferentialGeometry.Analysis.Spectral.riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq
      (I := I) (M := M) g 4 2
      (traceHessianCoeff (I := I) (M := M) g g) ρA i x]
    exact traceSelf_grid (I := I) (M := M) g i x
  have hBbound :
      riemannianFiberNormSq (I := I) (M := M) g 4 (2 + i) x B ≤
        selfTraceC (E := E) i := by
    rw [hB, DifferentialGeometry.Analysis.Spectral.riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq
      (I := I) (M := M) g 4 2
      (traceHessianCoeff (I := I) (M := M) g g) ρB i x]
    exact traceSelf_grid (I := I) (M := M) g i x
  have hRbound :
      riemannianFiberNormSq (I := I) (M := M) g 4 (2 + i) x R ≤
        selfTraceC (E := E) i := by
    rw [hR]
    exact ricciSelf_grid (I := I) (M := M) g i x
  have hPbound :
      riemannianFiberNormSq (I := I) (M := M) g 4 (2 + i) x P ≤
        selfTraceC (E := E) i := by
    rw [hP]
    exact pureSelf_grid (I := I) (M := M) g i x
  rw [hsec, phiSelfC_eq (E := E) i]
  have hAB := riemannianFiberNormSq_add_le
    (I := I) (M := M) g 4 (2 + i) x A B
  have hRR := riemannianFiberNormSq_add_le
    (I := I) (M := M) g 4 (2 + i) x R R
  have hmid := riemannianFiberNormSq_sub_le
    (I := I) (M := M) g 4 (2 + i) x (A + B) (R + R)
  have hout := riemannianFiberNormSq_sub_le
    (I := I) (M := M) g 4 (2 + i) x (A + B - (R + R)) P
  linarith [hAB, hRR, hmid, hout, hAbound, hBbound, hRbound, hPbound,
    selfTraceC_nonneg (E := E) i]

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Intrinsic/DeTurck/MetricPrincipalDefect/SelfBound.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/Curvature/GradientSlotBounds.lean ======
section


open DifferentialGeometry.SmoothRiemannianMetric (abs_metric_inner_le_sqrt_metric_quadratic)
open DifferentialGeometry.TensorMetric (coframeS coframeS_apply
  exists_tangent_orthonormalBasis_with_norm_sum fiberNormSqComponent riemannianFiberNormSq)

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [CompactSpace M] [I.Boundaryless] in
omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma coframe_update_le
    (g : SmoothRiemannianMetric I M) (x : M)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (horth : ∀ i j : Fin n,
      g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0)
    (K J : Fin 2 → Fin n) (k : Fin 2) (Q : TangentSpace I x)
    {C : ℝ} (hC : 0 ≤ C)
    (hQ : Real.sqrt (g.inner x Q Q) ≤ C) :
    |Tensor0SSpace.toModel
        (coframeS (I := I) (M := M) g x 2 e K)
        (Function.update (fun l : Fin 2 ↦ e (J l)) k Q)| ≤ C := by
  have hinner : ∀ a : Fin n,
      |g.inner x (e a) Q| ≤ C := by
    intro a
    calc
      |g.inner x (e a) Q| ≤
          Real.sqrt (g.inner x (e a) (e a)) *
            Real.sqrt (g.inner x Q Q) :=
        abs_metric_inner_le_sqrt_metric_quadratic
          (I := I) (M := M) g x (e a) Q
      _ = Real.sqrt (g.inner x Q Q) := by
        rw [horth a a, ite_eq_left rfl, Real.sqrt_one, one_mul]
      _ ≤ C := hQ
  have hdelta : ∀ a b : Fin n,
      |g.inner x (e a) (e b)| ≤ 1 := by
    intro a b
    rw [horth a b]
    split <;> norm_num
  fin_cases k
  · change |Tensor0SSpace.toModel
          (coframeS (I := I) (M := M) g x 2 e K)
          (Function.update (fun l : Fin 2 ↦ e (J l)) 0 Q)| ≤ C
    rw [show Tensor0SSpace.toModel
          (coframeS (I := I) (M := M) g x 2 e K)
          (Function.update (fun l : Fin 2 ↦ e (J l)) 0 Q) =
        coframeS (I := I) (M := M) g x 2 e K
          (Function.update (fun l : Fin 2 ↦ e (J l)) 0 Q) from rfl,
      coframeS_apply, Fin.prod_univ_two, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), abs_mul]
    exact (mul_le_mul (hinner (K 0)) (hdelta (K 1) (J 1))
      (abs_nonneg _) hC).trans_eq (mul_one C)
  · change |Tensor0SSpace.toModel
          (coframeS (I := I) (M := M) g x 2 e K)
          (Function.update (fun l : Fin 2 ↦ e (J l)) 1 Q)| ≤ C
    rw [show Tensor0SSpace.toModel
          (coframeS (I := I) (M := M) g x 2 e K)
          (Function.update (fun l : Fin 2 ↦ e (J l)) 1 Q) =
        coframeS (I := I) (M := M) g x 2 e K
          (Function.update (fun l : Fin 2 ↦ e (J l)) 1 Q) from rfl,
      coframeS_apply, Fin.prod_univ_two,
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Function.update_self, abs_mul]
    exact (mul_le_mul (hdelta (K 0) (J 0)) (hinner (K 1))
      (abs_nonneg _) zero_le_one).trans_eq (one_mul C)

omit [I.Boundaryless] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma gradSlot_comp0_le
    (g : SmoothRiemannianMetric I M) (x : M)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (horth : ∀ i j : Fin n,
      g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0)
    (K : Fin 2 → Fin n) (J : Fin 4 → Fin n)
    {C : ℝ} (hC : 0 ≤ C)
    (hR : ∀ (v w u : TangentSpace I x),
      g.inner x (riemannOp (LeviCivita (I := I) g) x v w u)
          (riemannOp (LeviCivita (I := I) g) x v w u) ≤
        C ^ 2 * g.inner x v v * g.inner x w w * g.inner x u u) :
    |fiberNormSqComponent (I := I) (M := M) g x 2 4
        (show TensorRSSpace 2 4 I x from
          (gradSlotCurvCoeff (I := I) (M := M) g).toSection x)
        n e K J| ≤ 2 * C := by
  let A : Tensor0SSpace 2 I x := coframeS (I := I) (M := M) g x 2 e K
  let m : Fin 2 → TangentSpace I x := ![e (J 2), e (J 3)]
  have htuple : (fun a : Fin 4 ↦ e (J a)) =
      Fin.cons (e (J 0)) (Fin.cons (e (J 1)) m) := by
    funext a
    fin_cases a <;> rfl
  have hcomp : fiberNormSqComponent (I := I) (M := M) g x 2 4
        (show TensorRSSpace 2 4 I x from
          (gradSlotCurvCoeff (I := I) (M := M) g).toSection x)
        n e K J =
      Tensor0SSpace.toModel
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 4 I x from
          (gradSlotCurvCoeff (I := I) (M := M) g).toSection x) A)
        (fun a : Fin 4 ↦ e (J a)) := by
    unfold fiberNormSqComponent A coframeS
    rfl
  rw [hcomp, htuple]
  change |Tensor0SSpace.toModel
      ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 4 I x from
        (gradSlotCurvCoeff (I := I) (M := M) g).toSection x) A)
      (Fin.cons (e (J 0)) (Fin.cons (e (J 1)) m))| ≤ 2 * C
  rw [gradSlotCurv_eval (I := I) (M := M) g x A]
  rw [abs_neg]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  calc
    ∑ k : Fin 2, |Tensor0SSpace.toModel A
        (Function.update m k
          (riemannOp (LeviCivita (I := I) g) x (e (J 0)) (e (J 1)) (m k)))| ≤
        ∑ _k : Fin 2, C := by
      refine Finset.sum_le_sum (fun k _ ↦ ?_)
      apply coframe_update_le (I := I) (M := M) g x e horth K
        ![J 2, J 3] k
      · exact hC
      · have hb := hR (e (J 0)) (e (J 1)) (m k)
        have hunit : ∀ a : Fin 4,
            g.inner x (e (J a)) (e (J a)) = 1 := by
          intro a
          rw [horth (J a) (J a), ite_eq_left rfl]
        have hm : g.inner x (m k) (m k) = 1 := by
          fin_cases k <;> simp [m, hunit]
        rw [hunit 0, hunit 1, hm, mul_one, mul_one, mul_one] at hb
        calc
          Real.sqrt (g.inner x
              (riemannOp (LeviCivita (I := I) g) x
                (e (J 0)) (e (J 1)) (m k))
              (riemannOp (LeviCivita (I := I) g) x
                (e (J 0)) (e (J 1)) (m k))) ≤
              Real.sqrt (C ^ 2) := Real.sqrt_le_sqrt hb
          _ = C := Real.sqrt_sq hC
    _ = 2 * C := by simp

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma gradSlot_comp1_le
    (g : SmoothRiemannianMetric I M) (x : M)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (horth : ∀ i j : Fin n,
      g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0)
    (K : Fin 2 → Fin n) (J : Fin 5 → Fin n)
    {C : ℝ} (hC : 0 ≤ C)
    (hR : ∀ (D X Y Z : TangentSpace I x),
      Real.sqrt (g.inner x
          (nablaRiemannOp (I := I) g x D X Y Z)
          (nablaRiemannOp (I := I) g x D X Y Z)) ≤
        C * Real.sqrt (g.inner x D D) *
          Real.sqrt (g.inner x X X) *
          Real.sqrt (g.inner x Y Y) *
          Real.sqrt (g.inner x Z Z)) :
    |fiberNormSqComponent (I := I) (M := M) g x 2 5
        (show TensorRSSpace 2 5 I x from
          (covGrad (I := I) (M := M) g 2 4
            (gradSlotCurvCoeff (I := I) (M := M) g)).toSection x)
        n e K J| ≤ 2 * C := by
  let A : Tensor0SSpace 2 I x := coframeS (I := I) (M := M) g x 2 e K
  let m : Fin 2 → TangentSpace I x := ![e (J 3), e (J 4)]
  have htuple : (fun a : Fin 5 ↦ e (J a)) =
      Fin.cons (e (J 0))
        (Fin.cons (e (J 1)) (Fin.cons (e (J 2)) m)) := by
    funext a
    fin_cases a <;> rfl
  have hcomp : fiberNormSqComponent (I := I) (M := M) g x 2 5
        (show TensorRSSpace 2 5 I x from
          (covGrad (I := I) (M := M) g 2 4
            (gradSlotCurvCoeff (I := I) (M := M) g)).toSection x)
        n e K J =
      Tensor0SSpace.toModel
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 5 I x from
          (covGrad (I := I) (M := M) g 2 4
            (gradSlotCurvCoeff (I := I) (M := M) g)).toSection x) A)
        (fun a : Fin 5 ↦ e (J a)) := by
    unfold fiberNormSqComponent A coframeS
    rfl
  rw [hcomp, htuple]
  change |Tensor0SSpace.toModel
      ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 5 I x from
        (covGrad (I := I) (M := M) g 2 4
          (gradSlotCurvCoeff (I := I) (M := M) g)).toSection x) A)
      (Fin.cons (e (J 0))
        (Fin.cons (e (J 1)) (Fin.cons (e (J 2)) m)))| ≤ 2 * C
  rw [gradSlot_cov_eval (I := I) (M := M) g x A]
  rw [abs_neg]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  calc
    ∑ k : Fin 2, |Tensor0SSpace.toModel A
        (Function.update m k
          (nablaRiemannOp (I := I) g x
            (e (J 0)) (e (J 1)) (e (J 2)) (m k)))| ≤
        ∑ _k : Fin 2, C := by
      refine Finset.sum_le_sum (fun k _ ↦ ?_)
      apply coframe_update_le (I := I) (M := M) g x e horth K
        ![J 3, J 4] k
      · exact hC
      · have hb := hR (e (J 0)) (e (J 1)) (e (J 2)) (m k)
        have hunit : ∀ a : Fin 5,
            g.inner x (e (J a)) (e (J a)) = 1 := by
          intro a
          rw [horth (J a) (J a), ite_eq_left rfl]
        have hm : g.inner x (m k) (m k) = 1 := by
          fin_cases k <;> simp [m, hunit]
        simpa only [hunit 0, hunit 1, hunit 2, hm,
          Real.sqrt_one, mul_one] using hb
    _ = 2 * C := by simp

omit [I.Boundaryless] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem gradSlot_riemannianFiberNormSq_zero
    (g : SmoothRiemannianMetric I M) {C : ℝ} (hC : 0 ≤ C)
    (hR : ∀ (x : M) (v w u : TangentSpace I x),
      g.inner x (riemannOp (LeviCivita (I := I) g) x v w u)
          (riemannOp (LeviCivita (I := I) g) x v w u) ≤
        C ^ 2 * g.inner x v v * g.inner x w w * g.inner x u u) :
    ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 2 4 x
          ((gradSlotCurvCoeff (I := I) (M := M) g).toSection x) ≤
        (Module.finrank ℝ E : ℝ) ^ 6 * (2 * C) ^ 2 := by
  classical
  intro x
  obtain ⟨n, e, bse, hn, hbse, horth, _hpars, _hexpand, _hrepr⟩ :=
    exists_tangent_orthonormalBasis_with_norm_sum (I := I) (M := M) g x
  have hnE : n = Module.finrank ℝ E := by rw [hn]; rfl
  rw [riemannianFiberNormSq_rs_eq_sum_componentSq_of_basis (I := I) (M := M) g 2 4 x
    (show TensorRSSpace 2 4 I x from
      (gradSlotCurvCoeff (I := I) (M := M) g).toSection x)
    e bse hnE hbse horth]
  calc
    (∑ K : Fin 2 → Fin n, ∑ J : Fin 4 → Fin n,
        (fiberNormSqComponent (I := I) (M := M) g x 2 4
          (show TensorRSSpace 2 4 I x from
            (gradSlotCurvCoeff (I := I) (M := M) g).toSection x)
          n e K J) ^ 2) ≤
        ∑ _K : Fin 2 → Fin n, ∑ _J : Fin 4 → Fin n,
          (2 * C) ^ 2 := by
      refine Finset.sum_le_sum (fun K _ ↦ Finset.sum_le_sum (fun J _ ↦ ?_))
      have ha := gradSlot_comp0_le (I := I) (M := M) g x e horth K J hC
        (fun v w u ↦ hR x v w u)
      exact sq_le_sq' (neg_le_of_abs_le ha) (le_of_abs_le ha)
    _ = (Module.finrank ℝ E : ℝ) ^ 6 * (2 * C) ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
      simp only [hnE, Fintype.card_fin]
      push_cast
      ring

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem gradSlot_riemannianFiberNormSq_one
    (g : SmoothRiemannianMetric I M) {C : ℝ} (hC : 0 ≤ C)
    (hR : ∀ (x : M) (D X Y Z : TangentSpace I x),
      Real.sqrt (g.inner x
          (nablaRiemannOp (I := I) g x D X Y Z)
          (nablaRiemannOp (I := I) g x D X Y Z)) ≤
        C * Real.sqrt (g.inner x D D) *
          Real.sqrt (g.inner x X X) *
          Real.sqrt (g.inner x Y Y) *
          Real.sqrt (g.inner x Z Z)) :
    ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 2 5 x
          ((covGrad (I := I) (M := M) g 2 4
            (gradSlotCurvCoeff (I := I) (M := M) g)).toSection x) ≤
        (Module.finrank ℝ E : ℝ) ^ 7 * (2 * C) ^ 2 := by
  classical
  intro x
  obtain ⟨n, e, bse, hn, hbse, horth, _hpars, _hexpand, _hrepr⟩ :=
    exists_tangent_orthonormalBasis_with_norm_sum (I := I) (M := M) g x
  have hnE : n = Module.finrank ℝ E := by rw [hn]; rfl
  rw [riemannianFiberNormSq_rs_eq_sum_componentSq_of_basis (I := I) (M := M) g 2 5 x
    (show TensorRSSpace 2 5 I x from
      (covGrad (I := I) (M := M) g 2 4
        (gradSlotCurvCoeff (I := I) (M := M) g)).toSection x)
    e bse hnE hbse horth]
  calc
    (∑ K : Fin 2 → Fin n, ∑ J : Fin 5 → Fin n,
        (fiberNormSqComponent (I := I) (M := M) g x 2 5
          (show TensorRSSpace 2 5 I x from
            (covGrad (I := I) (M := M) g 2 4
              (gradSlotCurvCoeff (I := I) (M := M) g)).toSection x)
          n e K J) ^ 2) ≤
        ∑ _K : Fin 2 → Fin n, ∑ _J : Fin 5 → Fin n,
          (2 * C) ^ 2 := by
      refine Finset.sum_le_sum (fun K _ ↦ Finset.sum_le_sum (fun J _ ↦ ?_))
      have ha := gradSlot_comp1_le (I := I) (M := M) g x e horth K J hC
        (fun D X Y Z ↦ hR x D X Y Z)
      exact sq_le_sq' (neg_le_of_abs_le ha) (le_of_abs_le ha)
    _ = (Module.finrank ℝ E : ℝ) ^ 7 * (2 * C) ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
      simp only [hnE, Fintype.card_fin]
      push_cast
      ring

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/Curvature/GradientSlotBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Application/CovariantDerivativeSlotBounds.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq)
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private noncomputable def gradSlotGridC (C₀ C₁ : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then (3 : ℝ) ^ 6 * (2 * C₀) ^ 2
  else (3 : ℝ) ^ 7 * (2 * C₁) ^ 2

theorem gradSlot_grid_uniform
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ C : ℕ → ℝ, (∀ i : ℕ, 0 ≤ C i) ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        (∀ a : ℕ, a ≤ 3 →
          MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
        ∀ (i : ℕ), i < 2 → ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g 2 (4 + i) x
              ((iteratedCovGrad (I := I) g 2 4 i
                (gradSlotCurvCoeff (I := I) (M := M) g)).toSection x) ≤
            C i := by
  classical
  obtain ⟨Kb₀, hKb₀_nonneg, hKb₀⟩ :=
    exists_uniform_riemannOp_LeviCivita_gNorm_bound
      (I := I) (M := M) gBase
  obtain ⟨Kb₁, hKb₁_nonneg, hKb₁⟩ :=
    exists_curvJet_sup (I := I) (M := M) gBase 1
  have hKb₁' : ∀ x : M,
      Real.sqrt (normSq0S (I := I) gBase x 5
        (iterCov (I := I) gBase 4
          (metricRm04 (I := I) (M := M) gBase) 1 x)) ≤ Kb₁ := by
    intro x
    simpa using hKb₁ x
  let C₀ : ℝ :=
    Λ ^ 2 * (riemannDiffC Λ Λ Λ + Real.sqrt Kb₀)
  let C₁ : ℝ := rmOneOpC Λ Kb₀ Kb₁
  let C : ℕ → ℝ := gradSlotGridC C₀ C₁
  have hC₀ : 0 ≤ C₀ := by
    dsimp only [C₀, riemannDiffC]
    positivity
  have hC₁ : 0 ≤ C₁ := by
    dsimp only [C₁]
    exact rmOneOpC_nonneg (le_trans zero_le_one hΛ) hKb₁_nonneg
  refine ⟨C, ?_, ?_⟩
  · intro i
    dsimp only [C, gradSlotGridC]
    split <;> positivity
  · intro g hEq hjet i hi x
    have hcomp : ∀ (y : M) (v : TangentSpace I y),
        Λ⁻¹ * gBase.inner y v v ≤ g.inner y v v ∧
          g.inner y v v ≤ Λ * gBase.inner y v v :=
      fun y v ↦ hEq.2 y (Set.mem_univ y) v
    have hjet₁ := hjet 1 (by norm_num)
    have hjet₂ := hjet 2 (by norm_num)
    have hjet₃ := hjet 3 (by norm_num)
    interval_cases i
    · have hR₀ := uniformCurvSup_of (I := I) (M := M)
        gBase g hΛ hKb₀_nonneg hKb₀ hcomp hjet₁ hjet₂
      have hz := gradSlot_riemannianFiberNormSq_zero (I := I) (M := M) g hC₀ hR₀ x
      rw [hDim] at hz
      with_unfolding_all
        exact hz
    · have hR₁ := uniformRmOpOne_of (I := I) (M := M)
        gBase g hΛ hKb₀_nonneg hKb₀ hKb₁_nonneg hKb₁'
          hcomp hjet₁ hjet₂ hjet₃
      have ho := gradSlot_riemannianFiberNormSq_one (I := I) (M := M) g hC₁ hR₁ x
      rw [hDim] at ho
      with_unfolding_all
        exact ho

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Application/CovariantDerivativeSlotBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Coefficients/CurvatureBounds.lean ======
section


set_option autoImplicit false

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators RealInnerProductSpace

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open _root_.DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.DeTurck

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

theorem phiCurv_jet_uniform
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        (∀ a : ℕ, a ≤ 3 →
          MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
        (∑ j ∈ Finset.range 2,
          ‖iteratedCovGrad (I := I) g 2 2 j
            (metricPrincipalDefectCurvCoeff (I := I) g g)‖ ^ 2) ≤ C ^ 2 := by
  classical
  obtain ⟨Cg, hCg, hgrad⟩ :=
    gradSlot_grid_uniform (I := I) (M := M) hDim gBase hΛ
  obtain ⟨Capp, hCapp, happ⟩ :=
    operatorFieldComposition_h2_uniform_bound (I := I) (M := M) hDim gBase hΛ 2 4 2
  let V : ℝ := volCompareC (E := E) Λ *
    ((riemannianVolumeMeasure (I := I) (M := M) gBase) Set.univ).toReal
  let Ks : ℝ := ∑ i ∈ Finset.range 3, phiSelfC (E := E) i
  let Kg : ℝ := ∑ i ∈ Finset.range 2, Cg i
  let As : ℝ := Real.sqrt (Ks * V)
  let Ag : ℝ := Real.sqrt (Kg * V)
  let C : ℝ := (1 / 2 : ℝ) * Capp * As * Ag
  have hV : 0 ≤ V := by
    dsimp only [V, volCompareC]
    positivity
  have hKs : 0 ≤ Ks := by
    dsimp only [Ks]
    exact Finset.sum_nonneg fun i _ ↦ phiSelfC_nonneg (E := E) i
  have hKg : 0 ≤ Kg := by
    dsimp only [Kg]
    exact Finset.sum_nonneg fun i _ ↦ hCg i
  have hAs : 0 ≤ As := Real.sqrt_nonneg _
  have hAg : 0 ≤ Ag := Real.sqrt_nonneg _
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro g hEq hjet
  have hjet1 := hjet 1 (by norm_num)
  have hjet2 := hjet 2 (by norm_num)
  have hvol := (volumeReal_cross (I := I) (M := M) gBase g hEq).1
  have hvolV :
      ((riemannianVolumeMeasure (I := I) (M := M) g) Set.univ).toReal ≤ V := by
    simpa only [V] using hvol
  let Φ : SmoothCcTensor g 4 2 :=
    deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g -
      cometricDoubleTraceCoefficient (I := I) (M := M) g g
  let G : SmoothCcTensor g 2 4 := gradSwapCurvCoeff (I := I) g
  let Y : SmoothCcTensor g 2 2 :=
    ccOperatorFieldComp (I := I) (M := M) g 2 4 2 Φ G
  have hΦnorm : ∀ i : ℕ, i < 3 →
      ‖iteratedCovGrad (I := I) g 4 2 i Φ‖ ^ 2 ≤
        phiSelfC (E := E) i * V := by
    intro i hi
    refine (norm_le_of_pointwise_fiberNormSq_bound_rs
      (I := I) (M := M) g 4 (2 + i)
      (iteratedCovGrad (I := I) g 4 2 i Φ)
      (phiSelfC (E := E) i) ?_).trans ?_
    · intro x
      simpa only [Φ] using phiSelf_grid (I := I) (M := M) g i x
    · exact mul_le_mul_of_nonneg_left hvolV (phiSelfC_nonneg (E := E) i)
  have hΦ :
      (∑ i ∈ Finset.range 3,
        ‖iteratedCovGrad (I := I) g 4 2 i Φ‖ ^ 2) ≤ As ^ 2 := by
    calc
      _ ≤ ∑ i ∈ Finset.range 3, phiSelfC (E := E) i * V :=
        Finset.sum_le_sum fun i hi ↦ hΦnorm i (Finset.mem_range.mp hi)
      _ = Ks * V := by simp only [Ks, Finset.sum_mul]
      _ = As ^ 2 := by
        dsimp only [As]
        exact (Real.sq_sqrt (mul_nonneg hKs hV)).symm
  have hGnorm : ∀ i : ℕ, i < 2 →
      ‖iteratedCovGrad (I := I) g 2 4 i G‖ ^ 2 ≤ Cg i * V := by
    intro i hi
    refine (norm_le_of_pointwise_fiberNormSq_bound_rs
      (I := I) (M := M) g 2 (4 + i)
      (iteratedCovGrad (I := I) g 2 4 i G) (Cg i) ?_).trans ?_
    · intro x
      simpa only [G, gradSwapCurvCoeff] using hgrad g hEq hjet i hi x
    · exact mul_le_mul_of_nonneg_left hvolV (hCg i)
  have hG :
      (∑ i ∈ Finset.range 2,
        ‖iteratedCovGrad (I := I) g 2 4 i G‖ ^ 2) ≤ Ag ^ 2 := by
    calc
      _ ≤ ∑ i ∈ Finset.range 2, Cg i * V :=
        Finset.sum_le_sum fun i hi ↦ hGnorm i (Finset.mem_range.mp hi)
      _ = Kg * V := by simp only [Kg, Finset.sum_mul]
      _ = Ag ^ 2 := by
        dsimp only [Ag]
        exact (Real.sq_sqrt (mul_nonneg hKg hV)).symm
  have hY := happ g hEq hjet1 hjet2 Φ G As Ag hAs hAg hΦ hG
  have hφ : metricPrincipalDefectCurvCoeff (I := I) g g = (1 / 2 : ℝ) • Y := by
    rfl
  have hYnorm :
      ‖(⟨Y⟩ : SmoothCcTensorH1 g 2 2)‖ ≤ Capp * As * Ag := by
    simpa only [Y] using hY
  have hφnorm :
      ‖(⟨metricPrincipalDefectCurvCoeff (I := I) g g⟩ :
          SmoothCcTensorH1 g 2 2)‖ ≤ C := by
    rw [hφ]
    change ‖(1 / 2 : ℝ) • (⟨Y⟩ : SmoothCcTensorH1 g 2 2)‖ ≤ C
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    simpa only [C, mul_assoc] using
      (mul_le_mul_of_nonneg_left hYnorm (by norm_num : (0 : ℝ) ≤ 1 / 2))
  have hjet_eq :
      (∑ j ∈ Finset.range 2,
        ‖iteratedCovGrad (I := I) g 2 2 j
          (metricPrincipalDefectCurvCoeff (I := I) g g)‖ ^ 2) =
        ‖(⟨metricPrincipalDefectCurvCoeff (I := I) g g⟩ :
          SmoothCcTensorH1 g 2 2)‖ ^ 2 := by
    rw [smooth_cc_tensor_h1_norm_sq_eq_covariant_jet (I := I) (M := M)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      iteratedCovGrad_zero, iteratedCovGrad_succ]
  rw [hjet_eq]
  exact pow_le_pow_left₀ (norm_nonneg _) hφnorm 2

theorem fixed_curv_h1_uniform
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        (∀ a : ℕ, a ≤ 3 →
          MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
        ∀ U : SmoothCcTensor g 0 2,
          ‖ccTensorToHs (I := I) (M := M) g 2 (1 : ℝ)
              (operatorFieldApply (I := I) (M := M) g 2 2
                (metricPrincipalDefectCurvCoeff (I := I) g g) U)‖ ≤
            C * ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ := by
  obtain ⟨Capp, hCapp, happ⟩ :=
    operatorFieldApplication_h1_uniform (I := I) (M := M) hDim gBase hΛ
  obtain ⟨Aφ, hAφ, hφ⟩ :=
    phiCurv_jet_uniform (I := I) (M := M) hDim gBase hΛ
  refine ⟨Capp * Aφ, mul_nonneg hCapp hAφ, ?_⟩
  intro g hEq hjet U
  exact happ g hEq hjet (metricPrincipalDefectCurvCoeff (I := I) g g) U
    Aφ hAφ (hφ g hEq hjet)

theorem curv_pair_abs_uniform
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∀ {η : ℝ}, 0 < η →
      ∃ G : ℝ, 0 ≤ G ∧
        ∀ g : SmoothRiemannianMetric I M,
          MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
          (∀ a : ℕ, a ≤ 3 →
            MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
          ∀ T : SmoothCcTensor g 0 2,
            let K0 := metricPrincipalDefectCurvCoeff (I := I) g g
            let LT := oneMinusConnLapSmooth (I := I) g 0 2 T
            2 * |tensorL2Inner (I := I) (M := M) g 0 2
                (oneMinusConnLapSmooth (I := I) g 0 2 LT).toFun
                (operatorFieldApply (I := I) (M := M) g 2 2 K0 LT).toFun| ≤
              η * ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 +
                G * ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 2 := by
  intro η hη
  obtain ⟨C, hC, hact⟩ :=
    fixed_curv_h1_uniform (I := I) (M := M) hDim gBase hΛ
  let G : ℝ := η⁻¹ * C ^ 2
  have hG : 0 ≤ G := by
    dsimp only [G]
    exact mul_nonneg (inv_nonneg.mpr hη.le) (sq_nonneg C)
  refine ⟨G, hG, ?_⟩
  intro g hEq hjet T
  let K0 : SmoothCcTensor g 2 2 := metricPrincipalDefectCurvCoeff (I := I) g g
  let LT : SmoothCcTensor g 0 2 := oneMinusConnLapSmooth (I := I) g 0 2 T
  let Y : SmoothCcTensor g 0 2 := operatorFieldApply (I := I) (M := M) g 2 2 K0 LT
  let y : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖
  let z : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖
  have hy : 0 ≤ y := norm_nonneg _
  have hz : 0 ≤ z := norm_nonneg _
  have hshift1 :
      ‖ccTensorToHs (I := I) (M := M) g 2 (1 : ℝ) LT‖ = y := by
    dsimp only [LT, y]
    rw [norm_ccHs_eq_smoothHs, norm_ccHs_eq_smoothHs]
    calc
      _ = ‖smoothCcToTensorHs (I := I) (M := M) g ((1 : ℕ) : ℝ)
            (oneMinusConnLapSmooth (I := I) g 0 2 T)‖ :=
        congrArg (fun σ : ℝ => ‖smoothCcToTensorHs (I := I) (M := M) g σ
          (oneMinusConnLapSmooth (I := I) g 0 2 T)‖) (by norm_num)
      _ = ‖smoothCcToTensorHs (I := I) (M := M) g ((1 + 2 : ℕ) : ℝ) T‖ :=
        (smoothCcToTensorHs_add_two_norm_eq_oneMinusConnLap
          (I := I) (M := M) g 1 T).symm
      _ = _ :=
        congrArg (fun σ : ℝ =>
          ‖smoothCcToTensorHs (I := I) (M := M) g σ T‖) (by norm_num)
  have hshift2 :
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) LT‖ = z := by
    dsimp only [LT, z]
    rw [norm_ccHs_eq_smoothHs, norm_ccHs_eq_smoothHs]
    calc
      _ = ‖smoothCcToTensorHs (I := I) (M := M) g ((2 : ℕ) : ℝ)
            (oneMinusConnLapSmooth (I := I) g 0 2 T)‖ :=
        congrArg (fun σ : ℝ => ‖smoothCcToTensorHs (I := I) (M := M) g σ
          (oneMinusConnLapSmooth (I := I) g 0 2 T)‖) (by norm_num)
      _ = ‖smoothCcToTensorHs (I := I) (M := M) g ((2 + 2 : ℕ) : ℝ) T‖ :=
        (smoothCcToTensorHs_add_two_norm_eq_oneMinusConnLap
          (I := I) (M := M) g 2 T).symm
      _ = _ :=
        congrArg (fun σ : ℝ =>
          ‖smoothCcToTensorHs (I := I) (M := M) g σ T‖) (by norm_num)
  have hY :
      ‖ccTensorToHs (I := I) (M := M) g 2 (1 : ℝ) Y‖ ≤ C * z := by
    calc
      _ ≤ C * ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) LT‖ := by
        simpa only [Y, K0] using hact g hEq hjet LT
      _ = C * z := by rw [hshift2]
  have hspec (W : SmoothCcTensor g 0 2) :
      ‖smoothToTensorH1Compl (I := I) (M := M) g 0 2
          (⟨W⟩ : SmoothCcTensorH1 g 0 2)‖ =
        ‖ccTensorToHs (I := I) (M := M) g 2 (1 : ℝ) W‖ := by
    rw [smoothToTensorH1Compl_apply, UniformSpace.Completion.norm_coe]
    have hspectral := cc_h1_jet_sq (I := I) (M := M) g W
    have hintrinsic := smooth_cc_tensor_h1_norm_sq_eq_covariant_jet (I := I) (M := M) g 0 2 W
    nlinarith [
      norm_nonneg (ccTensorToHs (I := I) (M := M) g 2 (1 : ℝ) W),
      norm_nonneg (⟨W⟩ : SmoothCcTensorH1 g 0 2)]
  let u : TensorH1Compl g 0 2 :=
    smoothToTensorH1Compl (I := I) (M := M) g 0 2
      (⟨LT⟩ : SmoothCcTensorH1 g 0 2)
  let v : TensorH1Compl g 0 2 :=
    smoothToTensorH1Compl (I := I) (M := M) g 0 2
      (⟨Y⟩ : SmoothCcTensorH1 g 0 2)
  let Au : TensorL2 0 2 g :=
    ((oneMinusConnLapSmooth (I := I) g 0 2 LT : SmoothCcTensor g 0 2) :
      TensorL2 0 2 g)
  let Av : TensorL2 0 2 g := (Y : TensorL2 0 2 g)
  have hgreen :
      (inner ℝ Au Av : ℝ) = (inner ℝ u v : ℝ) := by
    simpa only [Au, Av, u, v] using
      (oneMinusConnLapSmooth_toL2_inner_eq_h1
        (I := I) (M := M) g 2
        (DifferentialGeometry.Analysis.Elliptic.loweringIntertwiner_two
          (I := I) (M := M) g) LT Y)
  have hgreen' :
      tensorL2Inner (I := I) (M := M) g 0 2
          (oneMinusConnLapSmooth (I := I) g 0 2 LT).toFun Y.toFun =
        (inner ℝ u v : ℝ) := by
    calc
      _ = (inner ℝ (SmoothCcTensor.toL2
              (oneMinusConnLapSmooth (I := I) g 0 2 LT))
            (SmoothCcTensor.toL2 Y) : ℝ) := by
        rw [SmoothCcTensor.inner_toL2]
        exact (SmoothCcTensor.inner_def (I := I) (M := M)
          (oneMinusConnLapSmooth (I := I) g 0 2 LT) Y).symm
      _ = _ := by
        simpa only [SmoothCcTensor.toL2_apply] using hgreen
  have hpair :
      |tensorL2Inner (I := I) (M := M) g 0 2
          (oneMinusConnLapSmooth (I := I) g 0 2 LT).toFun Y.toFun| ≤
        y * (C * z) := by
    calc
      _ = |(inner ℝ u v : ℝ)| := by
        rw [hgreen']
      _ ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm _ _
      _ = ‖ccTensorToHs (I := I) (M := M) g 2 (1 : ℝ) LT‖ *
            ‖ccTensorToHs (I := I) (M := M) g 2 (1 : ℝ) Y‖ := by
        dsimp only [u, v]
        rw [hspec LT, hspec Y]
      _ ≤ y * (C * z) := by
        rw [hshift1]
        exact mul_le_mul_of_nonneg_left hY hy
  have hyoung : 2 * z * (C * y) ≤ η * z ^ 2 + η⁻¹ * (C * y) ^ 2 := by
    have hinv : 0 ≤ η⁻¹ := inv_nonneg.mpr hη.le
    have hs := mul_nonneg hinv (sq_nonneg (η * z - C * y))
    have hexpand :
        η⁻¹ * (η * z - C * y) ^ 2 =
          η * z ^ 2 - 2 * z * (C * y) + η⁻¹ * (C * y) ^ 2 := by
      field_simp [ne_of_gt hη]
      ring
    rw [hexpand] at hs
    linarith
  change
    2 * |tensorL2Inner (I := I) (M := M) g 0 2
        (oneMinusConnLapSmooth (I := I) g 0 2 LT).toFun Y.toFun| ≤
      η * z ^ 2 + G * y ^ 2
  calc
    _ ≤ 2 * (y * (C * z)) :=
      mul_le_mul_of_nonneg_left hpair (by norm_num)
    _ = 2 * z * (C * y) := by ring
    _ ≤ η * z ^ 2 + η⁻¹ * (C * y) ^ 2 := hyoung
    _ = η * z ^ 2 + G * y ^ 2 := by
      dsimp only [G]
      ring

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Coefficients/CurvatureBounds.lean ======
