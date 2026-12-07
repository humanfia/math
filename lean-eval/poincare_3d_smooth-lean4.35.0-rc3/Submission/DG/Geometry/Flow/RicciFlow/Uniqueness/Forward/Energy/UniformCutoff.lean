-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Elliptic/ConnectionLaplacian/IntegrationByParts/WeightedFlux.lean, DifferentialGeometry/Analysis/Elliptic/ConnectionLaplacian/IntegrationByParts/WeightedLaplacian.lean, DifferentialGeometry/Analysis/Integration/Measure/Family/CompactSupportVariation.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Energy/CutoffDivergence.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Energy/LocalRate.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Energy/CutoffTimeDerivative.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Measure/DensityTimeRegularity.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Energy/CutoffInequality.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Energy/UniformCutoff.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Elliptic.ConnectionLaplacian.IntegrationByParts.WeightedDivergence
import Submission.DG.Analysis.Integration.DivergenceTheorem.Global.IntegrationByParts
import Submission.DG.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricIneq
import Submission.DG.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricContinuity
import Submission.DG.Analysis.Integration.Measure.VolumeDensityFamily
import Submission.DG.Analysis.Integration.Integral.CompactSupportDerivative
import Submission.DG.Geometry.Flow.RicciFlow.Uniqueness.Forward.Energy.LocalRemainder
import Submission.DG.Geometry.Flow.RicciFlow.Uniqueness.Forward.Data.SmoothSolutions
import Submission.DG.Geometry.Curvature.Bounds.MixedMetricDerivative
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.Trace

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Elliptic/ConnectionLaplacian/IntegrationByParts/WeightedFlux.lean ======
section


open DifferentialGeometry.TensorMetric (tensorInnerPointwise_eq_inner0S
  tensorInnerPointwise_smul_left)


noncomputable section

namespace DifferentialGeometry.Analysis.Elliptic

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.PDE.RicciFlow (metricNabla0S covDiv0SField)
open scoped Manifold Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless] [SigmaCompactSpace M]

theorem integral_sq_weighted_covDiv0SField_le_of_hasCompactSupport
    (g : SmoothRiemannianMetric I M) {s : ℕ}
    (χ : C^∞⟮I, M; ℝ⟯) (hχ : HasCompactSupport (χ : M → ℝ))
    (S : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) s)
    (U : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) (s + 1))
    {d : M → ℝ} (hd : Continuous d) {C_U ε : ℝ} (hε : 0 < ε)
    (hU : ∀ x ∈ tsupport (χ : M → ℝ), normSq0S (I := I) g x (s + 1) (U x) ≤ C_U * d x) :
    let A := metricNabla0S (I := I) g S
    let B := fun x => (covGradBundleEquiv (I := I) (M := M) 0 s x
      ((mvfderiv (I := I) (χ : M → ℝ) x).smulRight
        (unitScalarRSLiftSection (I := I) (M := M) (fun y => S y) x)))
      (unitZeroSec (I := I) (M := M) x)
    let μ := riemannianVolumeMeasure (I := I) (M := M) g
    2 * (∫ x, χ x ^ 2 * inner0S (I := I) g x s
      (covDiv0SField (I := I) g U x) (S x) ∂μ) ≤
      ε * (∫ x, χ x ^ 2 * normSq0S (I := I) g x (s + 1) (A x) ∂μ) +
      (ε⁻¹ + 2) * C_U * (∫ x, χ x ^ 2 * d x ∂μ) +
      2 * (∫ x, normSq0S (I := I) g x (s + 1) (B x) ∂μ) := by
  classical
  dsimp only
  let A := metricNabla0S (I := I) g S
  let B := fun x => (covGradBundleEquiv (I := I) (M := M) 0 s x
      ((mvfderiv (I := I) (χ : M → ℝ) x).smulRight
        (unitScalarRSLiftSection (I := I) (M := M) (fun y => S y) x)))
      (unitZeroSec (I := I) (M := M) x)
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  have hi {f : M → ℝ} (hf : Continuous f) : Integrable (fun x => χ x ^ 2 * f x) μ := by
    apply Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
      ((χ.contMDiff.continuous.pow 2).mul hf)
    apply HasCompactSupport.mono hχ
    intro x hx hzero
    apply hx
    simp [hzero]
  have hAA := hi (normSq0S_cont (I := I) g A)
  have hAUcont : Continuous (fun x => inner0S (I := I) g x (s + 1) (A x) (U x)) := by
    have heq : (fun x => inner0S (I := I) g x (s + 1) (A x) (U x)) =
        fun x => (normSq0S (I := I) g x (s + 1) ((A + U) x) -
          normSq0S (I := I) g x (s + 1) (A x) -
          normSq0S (I := I) g x (s + 1) (U x)) * (1 / 2 : ℝ) := by
      funext x
      change inner0S (I := I) g x (s + 1) (A x) (U x) =
        (normSq0S (I := I) g x (s + 1) (A x + U x) - _ - _) * _
      rw [_root_.DifferentialGeometry.Tensor0SBundle.normSq0S_add]
      ring
    rw [heq]
    exact (((normSq0S_cont (I := I) g (A + U)).sub
      (normSq0S_cont (I := I) g A)).sub (normSq0S_cont (I := I) g U)).mul continuous_const
  have hAU := hi hAUcont
  have hdens := hi hd
  obtain ⟨Sc, hSc, hSeq⟩ := (unitScalarRSLiftCₛ (I := I) S).exists_compactly_supported_eq_nhdsSet hχ
  obtain ⟨Uc, hUc, hUeq⟩ := (unitScalarRSLiftCₛ (I := I) U).exists_compactly_supported_eq_nhdsSet hχ
  have hsupport {k : ℕ} (F : Cₛ^∞⟮I; TensorRSModel 0 k ℝ E,
      fun x : M => TensorRSSpace 0 k I x⟯)
      (hF : IsCompact (closure {x : M | F x ≠ 0})) :
      HasCompactSupport (fun x => TensorRSSpace.toModel (F x)) := by
    apply HasCompactSupport.of_support_subset_isCompact hF
    intro x hx
    apply subset_closure
    intro hzero
    exact hx (by simp [hzero, TensorRSSpace.toModel_zero])
  let S₀ : SmoothCcTensor g 0 s := ⟨Sc, hsupport Sc hSc⟩
  let U₀ : SmoothCcTensor g 0 (s + 1) := ⟨Uc, hsupport Uc hUc⟩
  let B₀ := prependCovGradSlot (I := I) g 0 s χ S₀
  have hB (x : M) : B₀.toSection x (unitZeroSec (I := I) x) = B x := by
    rw [show B₀ = prependCovGradSlot (I := I) g 0 s χ S₀ from rfl,
      prependCovGradSlot_toSection_apply]
    by_cases hx : x ∈ tsupport (χ : M → ℝ)
    · have hS : ∀ᶠ y in 𝓝 x, Sc y = unitScalarRSLiftCₛ (I := I) S y :=
        (nhds_le_nhdsSet hx) hSeq
      rw [show S₀.toSection x = unitScalarRSLiftCₛ (I := I) S x from hS.self_of_nhds]
      rfl
    · have hzero : mvfderiv (I := I) (χ : M → ℝ) x = 0 := by
        have hev : (χ : M → ℝ) =ᶠ[𝓝 x] (fun _ => 0) :=
          notMem_tsupport_iff_eventuallyEq.mp hx
        have hmfd_zero : mfderiv I 𝓘(ℝ, ℝ) (χ : M → ℝ) x = 0 := by
          rw [hev.mfderiv_eq, mfderiv_const]
          rfl
        simp [mvfderiv, hmfd_zero]
      simp only [B, hzero, ContinuousLinearMap.zero_smulRight, map_zero]
  have hBB : Integrable (fun x => normSq0S (I := I) g x (s + 1) (B x)) μ := by
    refine (B₀.integrable_inner_cross B₀).congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [SmoothCcTensor.toFun_apply, tensorInnerPointwise_eq_inner0S, hB, normSq0S_eq_inner]
  have hBU : Integrable (fun x => χ x * inner0S (I := I) g x (s + 1) (B x) (U x)) μ := by
    have hp := (scalarSmul (I := I) g 0 (s + 1) χ B₀).integrable_inner_cross U₀
    refine hp.congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [scalarSmul_toFun_apply, tensorInnerPointwise_smul_left]
    by_cases hx : x ∈ tsupport (χ : M → ℝ)
    · have hU : ∀ᶠ y in 𝓝 x, Uc y = unitScalarRSLiftCₛ (I := I) U y :=
        (nhds_le_nhdsSet hx) hUeq
      rw [SmoothCcTensor.toFun_apply, SmoothCcTensor.toFun_apply, tensorInnerPointwise_eq_inner0S, hB,
        show U₀.toSection x = unitScalarRSLiftCₛ (I := I) U x from hU.self_of_nhds,
        unitScalarRSLiftCₛ_apply, unitScalarRSLiftSection_apply_unit]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hpoint (x : M) :
      -(2 * (χ x ^ 2 * inner0S (I := I) g x (s + 1) (A x) (U x))) -
        4 * (χ x * inner0S (I := I) g x (s + 1) (B x) (U x)) ≤
      ε * (χ x ^ 2 * normSq0S (I := I) g x (s + 1) (A x)) +
        ((ε⁻¹ + 2) * C_U) * (χ x ^ 2 * d x) +
        2 * normSq0S (I := I) g x (s + 1) (B x) := by
    by_cases hx : x ∈ tsupport (χ : M → ℝ)
    · have hyoung (D F : Tensor0SSpace (s + 1) I x) {c : ℝ} (hc : 0 < c) :
          -(2 * inner0S (I := I) g x (s + 1) D F) ≤
            c * normSq0S (I := I) g x (s + 1) D +
              c⁻¹ * normSq0S (I := I) g x (s + 1) F := by
        have hp := normSq0S_nonneg (I := I) g x (s + 1) (c • D + F)
        rw [_root_.DifferentialGeometry.Tensor0SBundle.normSq0S_add, normSq0S_eq_inner,
          _root_.DifferentialGeometry.Tensor0SBundle.inner0S_smul_left,
          _root_.DifferentialGeometry.Tensor0SBundle.inner0S_smul_right, ← normSq0S_eq_inner,
          _root_.DifferentialGeometry.Tensor0SBundle.inner0S_smul_left] at hp
        have hdiv := div_nonneg hp hc.le
        have heq (a b r : ℝ) : (c * (c * a) + 2 * (c * b) + r) / c =
            c * a + c⁻¹ * r + 2 * b := by
          field_simp
          ring
        rw [heq] at hdiv
        linarith
      have hsmul (c : ℝ) (D : Tensor0SSpace (s + 1) I x) :
          normSq0S (I := I) g x (s + 1) (c • D) =
            c ^ 2 * normSq0S (I := I) g x (s + 1) D := by
        rw [normSq0S_eq_inner, _root_.DifferentialGeometry.Tensor0SBundle.inner0S_smul_left,
          _root_.DifferentialGeometry.Tensor0SBundle.inner0S_smul_right, ← normSq0S_eq_inner]
        ring
      have hmain := hyoung (χ x • A x) (χ x • U x) hε
      rw [_root_.DifferentialGeometry.Tensor0SBundle.inner0S_smul_left,
        _root_.DifferentialGeometry.Tensor0SBundle.inner0S_smul_right, hsmul, hsmul] at hmain
      have hboundary := hyoung (B x) (χ x • U x) (c := 1) (by norm_num)
      rw [_root_.DifferentialGeometry.Tensor0SBundle.inner0S_smul_right, hsmul] at hboundary
      norm_num only [inv_one, one_mul] at hboundary
      have hbound := mul_le_mul_of_nonneg_left (hU x hx)
        (show 0 ≤ (ε⁻¹ + 2) * χ x ^ 2 by positivity)
      nlinarith only [hmain, hboundary, hbound]
    · simp only [image_eq_zero_of_notMem_tsupport hx, zero_pow (by decide : 2 ≠ 0),
        zero_mul, mul_zero, neg_zero, sub_zero, zero_add]
      exact mul_nonneg (by norm_num) (normSq0S_nonneg (I := I) g x (s + 1) (B x))
  have hmono := integral_mono (((hAU.const_mul 2).neg).sub (hBU.const_mul 4))
    (((hAA.const_mul ε).add (hdens.const_mul ((ε⁻¹ + 2) * C_U))).add (hBB.const_mul 2)) hpoint
  simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply] at hmono
  have hleft := integral_sub ((hAU.const_mul 2).neg) (hBU.const_mul 4)
  have hright := integral_add
    ((hAA.const_mul ε).add (hdens.const_mul ((ε⁻¹ + 2) * C_U))) (hBB.const_mul 2)
  have hright' := integral_add (hAA.const_mul ε) (hdens.const_mul ((ε⁻¹ + 2) * C_U))
  simp only [Pi.neg_apply, Pi.add_apply] at hleft hright hright'
  rw [hleft, hright, hright', integral_neg, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at hmono
  have hgreen := integral_sq_weighted_covDiv0SField_eq_neg_metricNabla0S_of_hasCompactSupport
    (I := I) g s χ hχ S U
  change (∫ x, χ x ^ 2 * inner0S (I := I) g x s
      (covDiv0SField (I := I) g U x) (S x) ∂μ) =
    -(∫ x, χ x ^ 2 * inner0S (I := I) g x (s + 1) (A x) (U x) ∂μ) -
      2 * (∫ x, χ x * inner0S (I := I) g x (s + 1) (B x) (U x) ∂μ) at hgreen
  change 2 * (∫ x, χ x ^ 2 * inner0S (I := I) g x s
      (covDiv0SField (I := I) g U x) (S x) ∂μ) ≤
    ε * (∫ x, χ x ^ 2 * normSq0S (I := I) g x (s + 1) (A x) ∂μ) +
      (ε⁻¹ + 2) * C_U * (∫ x, χ x ^ 2 * d x ∂μ) +
      2 * (∫ x, normSq0S (I := I) g x (s + 1) (B x) ∂μ)
  linarith

end DifferentialGeometry.Analysis.Elliptic
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/ConnectionLaplacian/IntegrationByParts/WeightedFlux.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/ConnectionLaplacian/IntegrationByParts/WeightedLaplacian.lean ======
section


open DifferentialGeometry.TensorMetric (tensorInnerPointwise_eq_inner0S
  tensorInnerPointwise_smul_left tensorInnerPointwise_smul_right)


noncomputable section

namespace DifferentialGeometry.Analysis.Elliptic

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral DifferentialGeometry.PDE.RicciFlow
open scoped Manifold Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless] [SigmaCompactSpace M]

theorem integral_sq_weighted_roughLap0SField_le_of_hasCompactSupport
    (g : SmoothRiemannianMetric I M) {s : ℕ}
    (χ : C^∞⟮I, M; ℝ⟯) (hχ : HasCompactSupport (χ : M → ℝ))
    (S : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) s)
    {η : ℝ} (hη : 0 < η) :
    let A := metricNabla0S (I := I) g S
    let B := fun x => (covGradBundleEquiv (I := I) (M := M) 0 s x
      ((mvfderiv (I := I) (χ : M → ℝ) x).smulRight
        (unitScalarRSLiftSection (I := I) (M := M) (fun y => S y) x)))
      (unitZeroSec (I := I) (M := M) x)
    let μ := riemannianVolumeMeasure (I := I) (M := M) g
    (∫ x, χ x ^ 2 * inner0S (I := I) g x s
      (roughLap0SField (I := I) g S x) (S x) ∂μ) ≤
      (η - 1) * (∫ x, χ x ^ 2 * normSq0S (I := I) g x (s + 1) (A x) ∂μ) +
      η⁻¹ * (∫ x, normSq0S (I := I) g x (s + 1) (B x) ∂μ) := by
  classical
  dsimp only
  let A := metricNabla0S (I := I) g S
  let B := fun x => (covGradBundleEquiv (I := I) (M := M) 0 s x
      ((mvfderiv (I := I) (χ : M → ℝ) x).smulRight
        (unitScalarRSLiftSection (I := I) (M := M) (fun y => S y) x)))
      (unitZeroSec (I := I) (M := M) x)
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  obtain ⟨Sc, hSc, hSeq⟩ := (unitScalarRSLiftCₛ (I := I) S).exists_compactly_supported_eq_nhdsSet hχ
  obtain ⟨Ac, hAc, hAeq⟩ := (unitScalarRSLiftCₛ (I := I) A).exists_compactly_supported_eq_nhdsSet hχ
  have hsupport {k : ℕ} (F : Cₛ^∞⟮I; TensorRSModel 0 k ℝ E,
      fun x : M => TensorRSSpace 0 k I x⟯)
      (hF : IsCompact (closure {x : M | F x ≠ 0})) :
      HasCompactSupport (fun x => TensorRSSpace.toModel (F x)) := by
    apply HasCompactSupport.of_support_subset_isCompact hF
    intro x hx
    apply subset_closure
    intro hzero
    exact hx (by simp [hzero, TensorRSSpace.toModel_zero])
  let S₀ : SmoothCcTensor g 0 s := ⟨Sc, hsupport Sc hSc⟩
  let A₀ : SmoothCcTensor g 0 (s + 1) := ⟨Ac, hsupport Ac hAc⟩
  let B₀ := prependCovGradSlot (I := I) g 0 s χ S₀
  have hB (x : M) : B₀.toSection x (unitZeroSec (I := I) x) = B x := by
    rw [show B₀ = prependCovGradSlot (I := I) g 0 s χ S₀ from rfl,
      prependCovGradSlot_toSection_apply]
    by_cases hx : x ∈ tsupport (χ : M → ℝ)
    · have hS : ∀ᶠ y in 𝓝 x, Sc y = unitScalarRSLiftCₛ (I := I) S y :=
        (nhds_le_nhdsSet hx) hSeq
      rw [show S₀.toSection x = unitScalarRSLiftCₛ (I := I) S x from hS.self_of_nhds]
      rfl
    · have hzero : mvfderiv (I := I) (χ : M → ℝ) x = 0 := by
        have hev : (χ : M → ℝ) =ᶠ[𝓝 x] (fun _ => 0) :=
          notMem_tsupport_iff_eventuallyEq.mp hx
        have hmfd_zero : mfderiv I 𝓘(ℝ, ℝ) (χ : M → ℝ) x = 0 := by
          rw [hev.mfderiv_eq, mfderiv_const]
          rfl
        simp [mvfderiv, hmfd_zero]
      simp only [B, hzero, ContinuousLinearMap.zero_smulRight, map_zero]
  have hBB : Integrable (fun x => normSq0S (I := I) g x (s + 1) (B x)) μ := by
    refine (B₀.integrable_inner_cross B₀).congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [SmoothCcTensor.toFun_apply, tensorInnerPointwise_eq_inner0S, hB, normSq0S_eq_inner]
  have hBA : Integrable (fun x => χ x * inner0S (I := I) g x (s + 1) (B x) (A x)) μ := by
    have hp := (scalarSmul (I := I) g 0 (s + 1) χ B₀).integrable_inner_cross A₀
    refine hp.congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [scalarSmul_toFun_apply, tensorInnerPointwise_smul_left]
    by_cases hx : x ∈ tsupport (χ : M → ℝ)
    · have hA : ∀ᶠ y in 𝓝 x, Ac y = unitScalarRSLiftCₛ (I := I) A y :=
        (nhds_le_nhdsSet hx) hAeq
      rw [SmoothCcTensor.toFun_apply, SmoothCcTensor.toFun_apply, tensorInnerPointwise_eq_inner0S, hB,
        show A₀.toSection x = unitScalarRSLiftCₛ (I := I) A x from hA.self_of_nhds,
        unitScalarRSLiftCₛ_apply, unitScalarRSLiftSection_apply_unit]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hAA : Integrable (fun x => χ x ^ 2 * normSq0S (I := I) g x (s + 1) (A x)) μ := by
    let V := scalarSmul (I := I) g 0 (s + 1) χ A₀
    refine (V.integrable_inner_cross V).congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [V]
    rw [scalarSmul_toFun_apply, tensorInnerPointwise_smul_left,
      tensorInnerPointwise_smul_right]
    by_cases hx : x ∈ tsupport (χ : M → ℝ)
    · have hA : ∀ᶠ y in 𝓝 x, Ac y = unitScalarRSLiftCₛ (I := I) A y :=
        (nhds_le_nhdsSet hx) hAeq
      rw [SmoothCcTensor.toFun_apply, tensorInnerPointwise_eq_inner0S,
        show A₀.toSection x = unitScalarRSLiftCₛ (I := I) A x from hA.self_of_nhds,
        unitScalarRSLiftCₛ_apply, unitScalarRSLiftSection_apply_unit, normSq0S_eq_inner]
      ring
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hpoint (x : M) :
      -(2 * (χ x * inner0S (I := I) g x (s + 1) (B x) (A x))) ≤
        η * (χ x ^ 2 * normSq0S (I := I) g x (s + 1) (A x)) +
          η⁻¹ * normSq0S (I := I) g x (s + 1) (B x) := by
    have hp := normSq0S_nonneg (I := I) g x (s + 1) ((η * χ x) • A x + B x)
    rw [_root_.DifferentialGeometry.Tensor0SBundle.normSq0S_add,
      normSq0S_eq_inner,
      _root_.DifferentialGeometry.Tensor0SBundle.inner0S_smul_left,
      _root_.DifferentialGeometry.Tensor0SBundle.inner0S_smul_right,
      ← normSq0S_eq_inner,
      _root_.DifferentialGeometry.Tensor0SBundle.inner0S_smul_left,
      _root_.DifferentialGeometry.Tensor0SBundle.inner0S_comm g x (s + 1) (A x) (B x)] at hp
    have hdiv := div_nonneg hp hη.le
    have halgebra (a b c : ℝ) :
        ((η * χ x) * ((η * χ x) * a) + 2 * ((η * χ x) * b) + c) / η =
          η * (χ x ^ 2 * a) + η⁻¹ * c + 2 * (χ x * b) := by
      field_simp
      ring
    rw [halgebra] at hdiv
    linarith
  have hi := integral_mono ((hBA.const_mul 2).neg)
    ((hAA.const_mul η).add (hBB.const_mul η⁻¹)) hpoint
  simp only [Pi.neg_apply, Pi.add_apply] at hi
  rw [integral_neg, integral_const_mul,
    integral_add (hAA.const_mul η) (hBB.const_mul η⁻¹),
    integral_const_mul, integral_const_mul] at hi
  have hg := integral_sq_weighted_covDiv0SField_eq_neg_metricNabla0S_of_hasCompactSupport
    (I := I) g s χ hχ S A
  change (∫ x, χ x ^ 2 * inner0S (I := I) g x s
      (roughLap0SField (I := I) g S x) (S x) ∂μ) =
    -(∫ x, χ x ^ 2 * normSq0S (I := I) g x (s + 1) (A x) ∂μ) -
      2 * (∫ x, χ x * inner0S (I := I) g x (s + 1) (B x) (A x) ∂μ) at hg
  change (∫ x, χ x ^ 2 * inner0S (I := I) g x s
      (roughLap0SField (I := I) g S x) (S x) ∂μ) ≤
    (η - 1) * (∫ x, χ x ^ 2 * normSq0S (I := I) g x (s + 1) (A x) ∂μ) +
      η⁻¹ * (∫ x, normSq0S (I := I) g x (s + 1) (B x) ∂μ)
  linarith

end DifferentialGeometry.Analysis.Elliptic
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/ConnectionLaplacian/IntegrationByParts/WeightedLaplacian.lean ======

-- ====== begin DifferentialGeometry/Analysis/Integration/Measure/Family/CompactSupportVariation.lean ======
section


noncomputable section

open Bundle Manifold MeasureTheory Set DifferentialGeometry.Tensor.Coordinates
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem hasDerivAt_integral_riemannianMeasureFamily_of_compact_support
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (I := I) (g p.1) α p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) α).baseSet))
    (f : ℝ → M → ℝ)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1
      (fun p : ℝ × M => f p.1 p.2) (J ×ˢ (univ : Set M)))
    {K : Set M} (hK : IsCompact K)
    (hzero : ∀ s ∈ J, ∀ x ∉ K, f s x = 0)
    {t : ℝ} (ht : t ∈ J) :
    HasDerivAt (fun s => ∫ x, f s x ∂riemannianMeasureFamily g s)
      (∫ x, deriv (fun s => f s x) t +
        (1 / 2) * traceTimeDerivMetric (I := I) g t x * f t x
        ∂riemannianMeasureFamily g t) t := by
  let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure (I := I) (M := M) (g t)) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g t)
  let F : ℝ → M → ℝ := fun s x => riemannianVolumeDensity (g t) (g s) x * f s x
  have hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1
      (fun p : ℝ × M => F p.1 p.2) (J ×ˢ (univ : Set M)) :=
    ((riemannianVolumeDensity_family_contMDiffOn (g t) g hJ hg).of_le (by simp)).mul hf
  have hslice {u : ℝ → M → ℝ}
      (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1
        (fun p : ℝ × M => u p.1 p.2) (J ×ˢ (univ : Set M)))
      (s : ℝ) (hs : s ∈ J) (x : M) :
      HasDerivAt (fun r => u r x) (deriv (fun r => u r x) s) s := by
    have hat : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1
        (fun p : ℝ × M => u p.1 p.2) (s, x) :=
      hu.contMDiffAt ((hJ.prod isOpen_univ).mem_nhds ⟨hs, mem_univ x⟩)
    have hline : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (fun r => u r x) s :=
      hat.comp s (contMDiffAt_id.prodMk contMDiffAt_const)
    exact ((contMDiffAt_iff_contDiffAt.mp hline).differentiableAt (by simp)).hasDerivAt
  have hdF : ContinuousOn (fun p : ℝ × M => deriv (fun s => F s p.2) p.1)
      (J ×ˢ (univ : Set M)) := by
    intro p hp
    have hat : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1
        (fun q : ℝ × M => F q.1 q.2) p :=
      hF.contMDiffAt ((hJ.prod isOpen_univ).mem_nhds hp)
    have hdAt : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 0
        (fun q : ℝ × M => deriv (fun s => F s q.2) q.1) p :=
      DifferentialGeometry.timeDeriv_smoothAt hat (by simp)
    exact hdAt.continuousAt.continuousWithinAt
  have hd := DifferentialGeometry.Analysis.hasDerivAt_integral_of_compact_support
    (μ := riemannianVolumeMeasure (I := I) (M := M) (g t)) hJ hK
    (fun s x hs hx => by simp only [F, hzero s hs x hx, mul_zero])
    hF.continuousOn hdF (hslice hF) ht
  have heq (s : ℝ) : (∫ x, f s x ∂riemannianMeasureFamily g s) =
      ∫ x, F s x ∂riemannianVolumeMeasure (I := I) (M := M) (g t) := by
    simpa only [riemannianMeasureFamily_def, smul_eq_mul, F] using
      integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul (g t) (g s) (f s)
  have hder (x : M) : deriv (fun s => F s x) t =
      deriv (fun s => f s x) t + (1 / 2) * traceTimeDerivMetric (I := I) g t x * f t x := by
    have hr := hasDerivAt_riemannianVolumeDensity_of_chartGram_contMDiffOn (g t) hJ hg ht x
    have hp := hr.mul (hslice hf t ht x)
    change HasDerivAt (fun s => F s x) _ t at hp
    rw [hp.deriv, riemannianVolumeDensity_self]
    ring
  simpa only [← heq, hder, riemannianMeasureFamily_def] using hd

end DifferentialGeometry.Integral.Measure
end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Measure/Family/CompactSupportVariation.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Energy/CutoffDivergence.lean ======
section


noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open DifferentialGeometry.TensorMetric
  (metricDiffSq)

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Elliptic DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless] [SigmaCompactSpace M]

theorem forward_uniqueness_integral_cutoff_divergence_le
    (g₁ g₂ : ℝ → SmoothRiemannianMetric I M)
    (χ : C^∞⟮I, M; ℝ⟯) (hχ : HasCompactSupport (χ : M → ℝ)) (t : ℝ)
    {B₂ BP Background ε : ℝ} (hε : 0 < ε)
    (hB₂ : ∀ x ∈ tsupport (χ : M → ℝ),
      normSq0S (I := I) (g₁ t) x 4 (metricRm04At (I := I) (g₂ t) x) ≤ B₂)
    (hBP : ∀ x ∈ tsupport (χ : M → ℝ), normSq0S (I := I) (g₁ t) x 4
      (CovariantDerivative.riemannCurvature04At (I := I) (g₁ t) (metricCov (I := I) (g₂ t))
        (metricCov_smooth (I := I) (g₂ t)) x) ≤ BP)
    (hBackground : ∀ x ∈ tsupport (χ : M → ℝ), normSq0S (I := I) (g₁ t) x 2
      (metricTensorField (I := I) (g₂ t) x) ≤ Background) :
    let S := forwardUniquenessSfield (I := I) g₁ g₂ t
    let U := forwardUniquenessUflux (I := I) g₁ g₂ t
    let A := metricNabla0S (I := I) (g₁ t) S
    let B := fun x => (covGradBundleEquiv (I := I) (M := M) 0 4 x
      ((mvfderiv (I := I) (χ : M → ℝ) x).smulRight
        (unitScalarRSLiftSection (I := I) (M := M) (fun y => S y) x)))
      (unitZeroSec (I := I) (M := M) x)
    let C_U := 32 * (Module.finrank ℝ E : ℝ) ^ 5 * B₂ +
      8 * (Module.finrank ℝ E : ℝ) ^ 10 * (BP * Background)
    let μ := riemannianVolumeMeasure (I := I) (M := M) (g₁ t)
    2 * (∫ x, χ x ^ 2 * inner0S (I := I) (g₁ t) x 4
      (covDiv0SField (I := I) (g₁ t) U x) (S x) ∂μ) ≤
      ε * (∫ x, χ x ^ 2 * normSq0S (I := I) (g₁ t) x 5 (A x) ∂μ) +
      (ε⁻¹ + 2) * C_U * (∫ x, χ x ^ 2 * forwardUniqueDensity (I := I) g₁ g₂ t x ∂μ) +
      2 * (∫ x, normSq0S (I := I) (g₁ t) x 5 (B x) ∂μ) := by
  dsimp only
  refine integral_sq_weighted_covDiv0SField_le_of_hasCompactSupport (I := I) (g₁ t) χ hχ
    (forwardUniquenessSfield (I := I) g₁ g₂ t) (forwardUniquenessUflux (I := I) g₁ g₂ t)
    (dens_continuous (I := I) g₁ g₂ t) hε ?_
  intro x hx
  have hB₂0 : 0 ≤ B₂ := (normSq0S_nonneg (I := I) (g₁ t) x 4 _).trans (hB₂ x hx)
  have hBP0 : 0 ≤ BP := (normSq0S_nonneg (I := I) (g₁ t) x 4 _).trans (hBP x hx)
  have hBackground0 : 0 ≤ Background :=
    (normSq0S_nonneg (I := I) (g₁ t) x 2 _).trans (hBackground x hx)
  have hBP' : normSq0S (I := I) (g₁ t) x 4
      ((forwardUniquenessTf (I := I) g₁ t - forwardUniquenessSfield (I := I) g₁ g₂ t) x) ≤ BP := by
    rw [forwardUniquenessP_eq]
    exact hBP x hx
  exact fluxSlabLe (I := I) g₁ g₂ (forwardUniquenessTf (I := I) g₂)
    (fun z => forwardUniquenessTf (I := I) g₁ z - forwardUniquenessSfield (I := I) g₁ g₂ z)
    t x hB₂0 hBP0 hBackground0 (hB₂ x hx) hBP' (hBackground x hx)

theorem forward_uniqueness_integral_corrected_cutoff_divergence_le
    (g₁ g₂ : ℝ → SmoothRiemannianMetric I M)
    (χ : C^∞⟮I, M; ℝ⟯) (hχ : HasCompactSupport (χ : M → ℝ)) (t : ℝ)
    {C BH B₀ B₁ B₂ BP Background ε : ℝ} (hε : 0 < ε) (hC : 1 ≤ C)
    (hEquiv : ∀ x ∈ tsupport (χ : M → ℝ), ∀ v : TangentSpace I x,
      C⁻¹ * (g₁ t).inner x v v ≤ (g₂ t).inner x v v ∧
        (g₂ t).inner x v v ≤ C * (g₁ t).inner x v v)
    (hBH : ∀ x ∈ tsupport (χ : M → ℝ), metricDiffSq (I := I) (g₁ t) (g₂ t) x ≤ BH)
    (hB₀ : ∀ x ∈ tsupport (χ : M → ℝ),
      normSq0S (I := I) (g₂ t) x 4 (metricRm04At (I := I) (g₂ t) x) ≤ B₀)
    (hB₁ : ∀ x ∈ tsupport (χ : M → ℝ), normSq0S (I := I) (g₂ t) x 5
      (metricNabla0S (I := I) (g₂ t)
        (CovariantDerivative.rm04Section (I := I) (g₂ t) (metricCov (I := I) (g₂ t))
          (metricCov_smooth (I := I) (g₂ t))) x) ≤ B₁)
    (hB₂ : ∀ x ∈ tsupport (χ : M → ℝ),
      normSq0S (I := I) (g₁ t) x 4 (metricRm04At (I := I) (g₂ t) x) ≤ B₂)
    (hBP : ∀ x ∈ tsupport (χ : M → ℝ), normSq0S (I := I) (g₁ t) x 4
      (CovariantDerivative.riemannCurvature04At (I := I) (g₁ t) (metricCov (I := I) (g₂ t))
        (metricCov_smooth (I := I) (g₂ t)) x) ≤ BP)
    (hBackground : ∀ x ∈ tsupport (χ : M → ℝ), normSq0S (I := I) (g₁ t) x 2
      (metricTensorField (I := I) (g₂ t) x) ≤ Background) :
    let n : ℝ := Module.finrank ℝ E
    let S := forwardUniquenessSfield (I := I) g₁ g₂ t
    let U := forwardUniquenessUflux (I := I) g₁ g₂ t -
      forwardUniquenessReloweringFlux (I := I) g₁ g₂ t
    let A := metricNabla0S (I := I) (g₁ t) S
    let B := fun x => (covGradBundleEquiv (I := I) (M := M) 0 4 x
      ((mvfderiv (I := I) (χ : M → ℝ) x).smulRight
        (unitScalarRSLiftSection (I := I) (M := M) (fun y => S y) x)))
      (unitZeroSec (I := I) (M := M) x)
    let C_U := 32 * n ^ 5 * B₂ + 8 * n ^ 10 * (BP * Background)
    let C_V := 4 * n ^ 15 * C ^ 7 * B₁ +
      (16 * n ^ 18 * C ^ 8 + 32 * n ^ 19 * C ^ 6) * B₀ * BH
    let μ := riemannianVolumeMeasure (I := I) (M := M) (g₁ t)
    2 * (∫ x, χ x ^ 2 * inner0S (I := I) (g₁ t) x 4
      (covDiv0SField (I := I) (g₁ t) U x) (S x) ∂μ) ≤
      ε * (∫ x, χ x ^ 2 * normSq0S (I := I) (g₁ t) x 5 (A x) ∂μ) +
      (ε⁻¹ + 2) * (2 * C_U + 2 * C_V) *
        (∫ x, χ x ^ 2 * forwardUniqueDensity (I := I) g₁ g₂ t x ∂μ) +
      2 * (∫ x, normSq0S (I := I) (g₁ t) x 5 (B x) ∂μ) := by
  dsimp only
  refine integral_sq_weighted_covDiv0SField_le_of_hasCompactSupport (I := I) (g₁ t) χ hχ
    (forwardUniquenessSfield (I := I) g₁ g₂ t)
    (forwardUniquenessUflux (I := I) g₁ g₂ t - forwardUniquenessReloweringFlux (I := I) g₁ g₂ t)
    (dens_continuous (I := I) g₁ g₂ t) hε ?_
  intro x hx
  exact forward_uniqueness_corrected_flux_norm_sq_le (I := I) g₁ g₂ t x hC (hEquiv x hx)
    (hBH x hx) (hB₀ x hx) (hB₁ x hx) (hB₂ x hx) (hBP x hx) (hBackground x hx)

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Energy/CutoffDivergence.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Energy/LocalRate.lean ======
section


noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open DifferentialGeometry.TensorMetric
  (metricDiffAt metricDiffSq metricDiffSq_def)

open Bundle Manifold MeasureTheory Set DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold Topology ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]

theorem forward_uniqueness_connection_speed_norm_sq_le
    (g₁ g₂ : ℝ → SmoothRiemannianMetric I M) {a b : ℝ}
    (h1smooth : ∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (I := I) (g₁ p.1) α p.2 i j)
        (Ico a b ×ˢ (trivializationAt E (TangentSpace I) α).baseSet))
    (h2smooth : ∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (I := I) (g₂ p.1) α p.2 i j)
        (Ico a b ×ˢ (trivializationAt E (TangentSpace I) α).baseSet))
    (h1pde : ∀ t ∈ Ico a b, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivWithinAt (fun s => (g₁ s).inner x v w)
        ((-2 : ℝ) * ricciTensor (I := I) (g₁ t) x v w) (Ici a) t)
    (h2pde : ∀ t ∈ Ico a b, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivWithinAt (fun s => (g₂ s).inner x v w)
        ((-2 : ℝ) * ricciTensor (I := I) (g₂ t) x v w) (Ici a) t)
    {t : ℝ} (ht : t ∈ Ioo a b) (x : M)
    {Λric Λ B₁ B₃ : ℝ}
    (hΛric : normSq0S (I := I) (g₁ t) x 2 (metricRicciAt (I := I) (g₁ t) x) ≤ Λric)
    (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ v : TangentSpace I x, (g₁ t).inner x v v ≤ Λ * (g₂ t).inner x v v)
    (hB₁ : normSq0S (I := I) (g₁ t) x 3
      (metricNabla0S (I := I) (g₂ t)
        (CovariantDerivative.ricciSection (I := I) (metricCov (I := I) (g₂ t))
          (metricCov_smooth (I := I) (g₂ t))) x) ≤ B₁)
    (hB₃ : normSq0S (I := I) (g₁ t) x 2 (metricRicciAt (I := I) (g₂ t) x) ≤ B₃) :
    let K : ℝ := 2 * (200 * ((Module.finrank ℝ E : ℝ) ^ 6 + 1))
    let C_A := max (8 * Λric + K * ((1 + Λ) ^ 2 * (B₁ + B₃))) K
    normSq0S (I := I) (g₁ t) x 3
      (connSpeed (I := I) g₁ g₂ (forwardUniquenessAvec (I := I) g₁ g₂) t x) ≤
      C_A * (forwardUniqueDensity (I := I) g₁ g₂ t x +
        normSq0S (I := I) (g₁ t) x 5
          (metricNabla0S (I := I) (g₁ t) (forwardUniquenessSfield (I := I) g₁ g₂ t) x)) := by
  have hab : a < b := ht.1.trans ht.2
  have hΛric0 : 0 ≤ Λric := (normSq0S_nonneg (I := I) (g₁ t) x 2 _).trans hΛric
  have hB₁0 : 0 ≤ B₁ := (normSq0S_nonneg (I := I) (g₁ t) x 3 _).trans hB₁
  have hB₃0 : 0 ≤ B₃ := (normSq0S_nonneg (I := I) (g₁ t) x 2 _).trans hB₃
  let K : ℝ := 2 * (200 * ((Module.finrank ℝ E : ℝ) ^ 6 + 1))
  let L : ℝ := (1 + Λ) ^ 2 * (B₁ + B₃)
  let C_A : ℝ := max (8 * Λric + K * L) K
  let frame := chartFrame I x
  let hframe := chartFrame_isFrame I x
  have hu : IsOpen (trivializationAt E (TangentSpace I) x).baseSet :=
    (trivializationAt E (TangentSpace I) x).open_baseSet
  have hx : x ∈ (trivializationAt E (TangentSpace I) x).baseSet := chartFrame_mem I x
  let Ric₁ : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2 :=
    CovariantDerivative.ricciSection (I := I) (metricCov (I := I) (g₁ t))
      (metricCov_smooth (I := I) (g₁ t))
  let Ric₂ : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2 :=
    CovariantDerivative.ricciSection (I := I) (metricCov (I := I) (g₂ t))
      (metricCov_smooth (I := I) (g₂ t))
  have hRic₁ : ∀ y : M, Ric₁ y = metricRicciAt (I := I) (g₁ t) y := by
    intro y
    exact CovariantDerivative.ricciSection_apply (I := I) (metricCov (I := I) (g₁ t))
      (metricCov_smooth (I := I) (g₁ t)) y
  have hRic₂ : ∀ y : M, Ric₂ y = metricRicciAt (I := I) (g₂ t) y := by
    intro y
    exact CovariantDerivative.ricciSection_apply (I := I) (metricCov (I := I) (g₂ t))
      (metricCov_smooth (I := I) (g₂ t)) y
  have hS : IsRmDiffField (I := I) (g₁ t) (g₂ t) (forwardUniquenessSfield (I := I) g₁ g₂ t) :=
    fun y => forwardUniquenessSfield_apply (I := I) g₁ g₂ t y
  have hgInv₁ : MetricInverseInBasis (I := I) (g₁ t) x (hframe.toBasisAt hx)
      (fun i j => chartFrameInv (I := I) g₁ x t x i j) := by
    have hlocal := localFrameInv_real (I := I) (D := (RealTimeInterval.univ 0))
      (solutionOfMetric (I := I) (D := (RealTimeInterval.univ 0)) g₁)
      (chartFrame I x) (chartFrame_isFrameTop I x)
    simpa [MetricInverseInBasis, InvMetricLocal, chartFrameInv, metricCompInFrame,
      frame, hframe] using hlocal t x hx
  have hgInv₂ : MetricInverseInBasis (I := I) (g₂ t) x (hframe.toBasisAt hx)
      (fun i j => chartFrameInv (I := I) g₂ x t x i j) := by
    have hlocal := localFrameInv_real (I := I) (D := (RealTimeInterval.univ 0))
      (solutionOfMetric (I := I) (D := (RealTimeInterval.univ 0)) g₂)
      (chartFrame I x) (chartFrame_isFrameTop I x)
    simpa [MetricInverseInBasis, InvMetricLocal, chartFrameInv, metricCompInFrame,
      frame, hframe] using hlocal t x hx
  have hNR₁ : ∀ d i j : Fin (Module.finrank Real E),
      chartNablaRic (I := I) g₁ x t x d i j =
        component0S (I := I) (hframe.toBasisAt hx)
          (metricNabla0S (I := I) (g₁ t) Ric₁ x)
          (fun s : Fin 3 => if s = 0 then d else if s = 1 then i else j) := by
    intro d i j
    have hreal := nablaRicReal_frame (I := I) (solutionOfMetric (I := I) (D := (RealTimeInterval.univ 0)) g₁) t
      (chartFrame I x) hframe hu hx d i j
    have hslots :
        (fun s : Fin 3 =>
          (hframe.toBasisAt hx) (if s = 0 then d else if s = 1 then i else j)) =
          DifferentialGeometry.Geometry.Curvature.vec3 (I := I)
            (chartFrame I x d x) (chartFrame I x i x) (chartFrame I x j x) := by
      funext s
      fin_cases s <;>
        simp [DifferentialGeometry.Geometry.Curvature.vec3]
    rw [component0S_apply, hslots, metricNabla0S_apply]
    convert hreal.symm using 1 <;>
      simp [chartNablaRic, Ric₁, nablaRicComp, solutionOfMetric, SolutionOn.family,
        SolutionOn.ricci, SolutionFamily.connection, SolutionFamily.ricci, metricRicci,
        metricCov]
    rfl
  have hNR₂ : ∀ d i j : Fin (Module.finrank Real E),
      chartNablaRic (I := I) g₂ x t x d i j =
        component0S (I := I) (hframe.toBasisAt hx)
          (metricNabla0S (I := I) (g₂ t) Ric₂ x)
          (fun s : Fin 3 => if s = 0 then d else if s = 1 then i else j) := by
    intro d i j
    have hreal := nablaRicReal_frame (I := I) (solutionOfMetric (I := I) (D := (RealTimeInterval.univ 0)) g₂) t
      (chartFrame I x) hframe hu hx d i j
    have hslots :
        (fun s : Fin 3 =>
          (hframe.toBasisAt hx) (if s = 0 then d else if s = 1 then i else j)) =
          DifferentialGeometry.Geometry.Curvature.vec3 (I := I)
            (chartFrame I x d x) (chartFrame I x i x) (chartFrame I x j x) := by
      funext s
      fin_cases s <;>
        simp [DifferentialGeometry.Geometry.Curvature.vec3]
    rw [component0S_apply, hslots, metricNabla0S_apply]
    convert hreal.symm using 1 <;>
      simp [chartNablaRic, Ric₂, nablaRicComp, solutionOfMetric, SolutionOn.family,
        SolutionOn.ricci, SolutionFamily.connection, SolutionFamily.ricci, metricRicci,
        metricCov]
    rfl
  have hΓcoeff := forwardUniquenessGamma (I := I) g₁ g₂ hab h1smooth h2smooth h1pde h2pde
    t ht x
  have hΓ : ∀ i j k : Fin (Module.finrank Real E),
      HasDerivAt
        (fun r : Real =>
          DifferentialGeometry.Tensor.Coordinates.christoffelSymbolInFrame
              (metricCov (I := I) (g₁ r)) frame hframe x i j k -
            DifferentialGeometry.Tensor.Coordinates.christoffelSymbolInFrame
              (metricCov (I := I) (g₂ r)) frame hframe x i j k)
        (christoffelEvolutionRHSInFrame (M := M) (chartFrameInv (I := I) g₁ x)
            (chartNablaRic (I := I) g₁ x) t x i j k -
          christoffelEvolutionRHSInFrame (M := M) (chartFrameInv (I := I) g₂ x)
            (chartNablaRic (I := I) g₂ x) t x i j k) t := by
    intro i j k
    have hval :
        hframe.coeff k x
            ((forwardUniquenessAvec (I := I) g₁ g₂ t x (frame j x)) (frame i x)) =
          christoffelEvolutionRHSInFrame (M := M) (chartFrameInv (I := I) g₁ x)
              (chartNablaRic (I := I) g₁ x) t x i j k -
            christoffelEvolutionRHSInFrame (M := M) (chartFrameInv (I := I) g₂ x)
              (chartNablaRic (I := I) g₂ x) t x i j k := by
      simpa [forwardUniquenessAvec, christoffelDiffSpeed, frame, hframe] using
        (coeff_bilinOfComp (I := I) (chartFrame I x) (chartFrame_isFrame I x) hx
          (fun i j k =>
            christoffelEvolutionRHSInFrame (M := M) (chartFrameInv (I := I) g₁ x)
                (chartNablaRic (I := I) g₁ x) t x i j k -
              christoffelEvolutionRHSInFrame (M := M) (chartFrameInv (I := I) g₂ x)
                (chartNablaRic (I := I) g₂ x) t x i j k) i j k)
    simpa only [frame, hframe, hval] using hΓcoeff i j k
  have hA : ∀ X Y : TangentSpace I x,
      HasDerivAt
        (fun r : Real =>
          CovariantDerivative.difference (metricCov (I := I) (g₁ r))
            (metricCov (I := I) (g₂ r)) x Y X)
        ((forwardUniquenessAvec (I := I) g₁ g₂ t x Y) X) t :=
    fun X Y => connectionDifferenceVec_hasDerivAt (I := I) g₁ g₂ frame hframe hu hx
      (forwardUniquenessAvec (I := I) g₁ g₂ t) hΓcoeff X Y
  have hmain := connectionDifferenceDot_normSq_le (I := I) g₁ g₂ (forwardUniquenessAvec (I := I) g₁ g₂ t)
    frame hframe hu hx (forwardUniquenessSfield (I := I) g₁ g₂ t) hS Ric₁ Ric₂ hRic₁ hRic₂
    (chartFrameInv (I := I) g₁ x) (chartFrameInv (I := I) g₂ x) hgInv₁ hgInv₂
    (chartNablaRic (I := I) g₁ x) (chartNablaRic (I := I) g₂ x) hNR₁ hNR₂ hΓ hA
    hΛric hΛ0 hΛ hB₁ hB₃
  have hmetric0 : 0 ≤ metricDiffSq (I := I) (g₁ t) (g₂ t) x :=
    by
      rw [metricDiffSq_def]
      exact normSq0S_nonneg (I := I) (g₁ t) x 2 _
  have hden0 : 0 ≤ forwardUniqueDensity (I := I) g₁ g₂ t x :=
    density_nonneg (I := I) g₁ g₂ t x
  have hdiss0 : 0 ≤ normSq0S (I := I) (g₁ t) x 5
      (metricNabla0S (I := I) (g₁ t) (forwardUniquenessSfield (I := I) g₁ g₂ t) x) :=
    normSq0S_nonneg (I := I) (g₁ t) x 5 _
  have hpair : metricDiffSq (I := I) (g₁ t) (g₂ t) x +
      connectionDifferenceSq (I := I) (g₁ t) (g₂ t) x ≤
        forwardUniqueDensity (I := I) g₁ g₂ t x := by
    rw [forwardUniqueDensity]
    exact le_add_of_nonneg_right (by
      rw [rmDiffSq_def]
      exact normSq0S_nonneg (I := I) (g₁ t) x 4 _)
  have hconn : connectionDifferenceSq (I := I) (g₁ t) (g₂ t) x ≤
      forwardUniqueDensity (I := I) g₁ g₂ t x :=
    (le_add_of_nonneg_left hmetric0).trans hpair
  have hK0 : 0 ≤ K := by
    dsimp [K]
    positivity
  have hL0 : 0 ≤ L := by
    dsimp [L]
    exact mul_nonneg (sq_nonneg _) (add_nonneg hB₁0 hB₃0)
  have hfirst :
      8 * Λric * connectionDifferenceSq (I := I) (g₁ t) (g₂ t) x ≤
        8 * Λric * forwardUniqueDensity (I := I) g₁ g₂ t x :=
    mul_le_mul_of_nonneg_left hconn (mul_nonneg (by positivity) hΛric0)
  have hsecond :
      K * (nablaRmDiffSq (I := I) (g₁ t) (forwardUniquenessSfield (I := I) g₁ g₂ t) x +
          L * (metricDiffSq (I := I) (g₁ t) (g₂ t) x +
            connectionDifferenceSq (I := I) (g₁ t) (g₂ t) x)) ≤
        K * (normSq0S (I := I) (g₁ t) x 5
            (metricNabla0S (I := I) (g₁ t) (forwardUniquenessSfield (I := I) g₁ g₂ t) x) +
          L * forwardUniqueDensity (I := I) g₁ g₂ t x) := by
    apply mul_le_mul_of_nonneg_left _ hK0
    rw [nablaRmDiffSq, nablaRmDiff]
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hpair hL0)
  calc
    normSq0S (I := I) (g₁ t) x 3
        (connSpeed (I := I) g₁ g₂ (forwardUniquenessAvec (I := I) g₁ g₂) t x) ≤
        8 * Λric * connectionDifferenceSq (I := I) (g₁ t) (g₂ t) x +
          K * (nablaRmDiffSq (I := I) (g₁ t) (forwardUniquenessSfield (I := I) g₁ g₂ t) x +
            L * (metricDiffSq (I := I) (g₁ t) (g₂ t) x +
              connectionDifferenceSq (I := I) (g₁ t) (g₂ t) x)) := by
      simpa [connSpeed, K, L, mul_assoc] using hmain
    _ ≤ 8 * Λric * forwardUniqueDensity (I := I) g₁ g₂ t x +
          K * (normSq0S (I := I) (g₁ t) x 5
              (metricNabla0S (I := I) (g₁ t) (forwardUniquenessSfield (I := I) g₁ g₂ t) x) +
            L * forwardUniqueDensity (I := I) g₁ g₂ t x) :=
      add_le_add hfirst hsecond
    _ = (8 * Λric + K * L) * forwardUniqueDensity (I := I) g₁ g₂ t x +
          K * normSq0S (I := I) (g₁ t) x 5
            (metricNabla0S (I := I) (g₁ t) (forwardUniquenessSfield (I := I) g₁ g₂ t) x) := by ring
    _ ≤ C_A * forwardUniqueDensity (I := I) g₁ g₂ t x +
          C_A * normSq0S (I := I) (g₁ t) x 5
            (metricNabla0S (I := I) (g₁ t) (forwardUniquenessSfield (I := I) g₁ g₂ t) x) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hden0)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hdiss0)
    _ = C_A * (forwardUniqueDensity (I := I) g₁ g₂ t x +
          normSq0S (I := I) (g₁ t) x 5
            (metricNabla0S (I := I) (g₁ t) (forwardUniquenessSfield (I := I) g₁ g₂ t) x)) := by ring

omit [T2Space M] [I.Boundaryless] in
private theorem trace_time_derivative_eq {x : M} {t : Real}
    (g : Real → SmoothRiemannianMetric I M)
    (Q : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (hg : ∀ X Y : TangentSpace I x,
      HasDerivAt (fun r : Real => (g r).inner x X Y)
        ((-2 : Real) * Q (fun a : Fin 2 => if a = 0 then X else Y)) t) :
    traceTimeDerivMetric (I := I) g t x =
      (-2 : Real) * metricTracePair0SAt (I := I) (g t) Q := by
  classical
  have htrace : traceTimeDerivMetric (I := I) g t x =
      Matrix.trace ((chartGramMatrix (I := I) (g t) x x)⁻¹ *
        (Matrix.of fun i j : Fin (Module.finrank Real E) =>
          deriv (fun r : Real => chartGramMatrix (I := I) (g r) x x i j) t)) :=
    traceTimeDerivMetric_eq (I := I) g t x
  have hdG : (Matrix.of fun i j : Fin (Module.finrank Real E) =>
        deriv (fun r : Real => chartGramMatrix (I := I) (g r) x x i j) t) =
      Matrix.of fun i j : Fin (Module.finrank Real E) =>
        (-2 : Real) * Q (fun a : Fin 2 => if a = 0 then chartBasisVecFiber (I := I) x i x
          else chartBasisVecFiber (I := I) x j x) := by
    ext i j
    simpa only [Matrix.of_apply, chartGramMatrix_apply] using
      (hg (chartBasisVecFiber (I := I) x i x) (chartBasisVecFiber (I := I) x j x)).deriv
  have hInvSymm : ∀ i j : Fin (Module.finrank Real E),
      ((chartGramMatrix (I := I) (g t) x x)⁻¹) j i =
        ((chartGramMatrix (I := I) (g t) x x)⁻¹) i j := by
    intro i j
    have hHerm := (chartGramMatrix_isHermitian (I := I) (g t) x x).inv
    simpa only [star_trivial] using hHerm.apply i j
  have hx : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt' x
  have hscalar : metricTracePair0SAt (I := I) (g t) Q =
      ∑ i : Fin (Module.finrank Real E), ∑ j : Fin (Module.finrank Real E),
        ((chartGramMatrix (I := I) (g t) x x)⁻¹) i j *
          Q (fun a : Fin 2 => if a = 0 then chartBasisVecFiber (I := I) x i x
            else chartBasisVecFiber (I := I) x j x) := by
    rw [metricTracePair0SAt_eq_sum_basis (I := I) (g t) (chartBasisFamily (I := I) x hx) _
      (chartInvGram_inverse (I := I) (g t) x hx) Q]
    simp only [chartBasisFamily_apply,
      DifferentialGeometry.Geometry.Operator.chartInvGramMatrix]
    rfl
  rw [htrace, hdG]
  calc
    Matrix.trace ((chartGramMatrix (I := I) (g t) x x)⁻¹ *
        (Matrix.of fun i j : Fin (Module.finrank Real E) =>
          (-2 : Real) * Q (fun a : Fin 2 => if a = 0 then chartBasisVecFiber (I := I) x i x
            else chartBasisVecFiber (I := I) x j x))) =
        Matrix.trace ((Matrix.of fun i j : Fin (Module.finrank Real E) =>
            (-2 : Real) * Q (fun a : Fin 2 => if a = 0 then chartBasisVecFiber (I := I) x i x
              else chartBasisVecFiber (I := I) x j x)) *
          (chartGramMatrix (I := I) (g t) x x)⁻¹) := by
      rw [Matrix.trace_mul_comm]
    _ = ∑ i : Fin (Module.finrank Real E), ∑ j : Fin (Module.finrank Real E),
          ((-2 : Real) * Q (fun a : Fin 2 => if a = 0 then chartBasisVecFiber (I := I) x i x
            else chartBasisVecFiber (I := I) x j x)) *
            ((chartGramMatrix (I := I) (g t) x x)⁻¹) j i := by
      simp [Matrix.trace, Matrix.mul_apply]
    _ = (-2 : Real) * (∑ i : Fin (Module.finrank Real E),
          ∑ j : Fin (Module.finrank Real E),
            ((chartGramMatrix (I := I) (g t) x x)⁻¹) i j *
              Q (fun a : Fin 2 => if a = 0 then chartBasisVecFiber (I := I) x i x
                else chartBasisVecFiber (I := I) x j x)) := by
      simp_rw [hInvSymm]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    _ = (-2 : Real) * metricTracePair0SAt (I := I) (g t) Q := by rw [hscalar]

theorem forward_uniqueness_rate_rest_le
    (g₁ g₂ : ℝ → SmoothRiemannianMetric I M) {a b : ℝ}
    (h1smooth : ∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (I := I) (g₁ p.1) α p.2 i j)
        (Ico a b ×ˢ (trivializationAt E (TangentSpace I) α).baseSet))
    (h2smooth : ∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (I := I) (g₂ p.1) α p.2 i j)
        (Ico a b ×ˢ (trivializationAt E (TangentSpace I) α).baseSet))
    (h1pde : ∀ t ∈ Ico a b, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivWithinAt (fun s => (g₁ s).inner x v w)
        ((-2 : ℝ) * ricciTensor (I := I) (g₁ t) x v w) (Ici a) t)
    (h2pde : ∀ t ∈ Ico a b, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivWithinAt (fun s => (g₂ s).inner x v w)
        ((-2 : ℝ) * ricciTensor (I := I) (g₂ t) x v w) (Ici a) t)
    {t : ℝ} (ht : t ∈ Ioo a b) (x : M)
    {Λric Λ B₁ B₃ δ : ℝ} (hδ : 0 < δ)
    (hΛric : normSq0S (I := I) (g₁ t) x 2 (metricRicciAt (I := I) (g₁ t) x) ≤ Λric)
    (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ v : TangentSpace I x, (g₁ t).inner x v v ≤ Λ * (g₂ t).inner x v v)
    (hB₁ : normSq0S (I := I) (g₁ t) x 3
      (metricNabla0S (I := I) (g₂ t)
        (CovariantDerivative.ricciSection (I := I) (metricCov (I := I) (g₂ t))
          (metricCov_smooth (I := I) (g₂ t))) x) ≤ B₁)
    (hB₃ : normSq0S (I := I) (g₁ t) x 2 (metricRicciAt (I := I) (g₂ t) x) ≤ B₃) :
    let n : ℝ := Module.finrank ℝ E
    let K := 2 * (200 * (n ^ 6 + 1))
    let C_A := max (8 * Λric + K * ((1 + Λ) ^ 2 * (B₁ + B₃))) K
    let C_R := (4 * n ^ 6 + 6 * n ^ 8 + 8 * n ^ 10) * Real.sqrt Λric
    rateRest (I := I) g₁ g₂
      (connSpeed (I := I) g₁ g₂ (forwardUniquenessAvec (I := I) g₁ g₂)) t x ≤
      (C_R + 4 * n ^ 4 + 1 + δ * C_A + δ⁻¹ + Real.sqrt (n * Λric)) *
        forwardUniqueDensity (I := I) g₁ g₂ t x +
      δ * C_A * normSq0S (I := I) (g₁ t) x 5
        (metricNabla0S (I := I) (g₁ t) (forwardUniquenessSfield (I := I) g₁ g₂ t) x) := by
  let n : ℝ := Module.finrank ℝ E
  let K := 2 * (200 * (n ^ 6 + 1))
  let C_A := max (8 * Λric + K * ((1 + Λ) ^ 2 * (B₁ + B₃))) K
  let C_R := (4 * n ^ 6 + 6 * n ^ 8 + 8 * n ^ 10) * Real.sqrt Λric
  let C_Ric := n ^ 4
  let C_V := Real.sqrt (n * Λric)
  let Adot := connSpeed (I := I) g₁ g₂ (forwardUniquenessAvec (I := I) g₁ g₂)
  let Sfield := forwardUniquenessSfield (I := I) g₁ g₂ t
  have hpde := pde_hasDerivAt (I := I) g₁ h1pde ht x
  have hAdot : normSq0S (I := I) (g₁ t) x 3 (Adot t x) ≤
      C_A * (forwardUniqueDensity (I := I) g₁ g₂ t x +
        normSq0S (I := I) (g₁ t) x 5 (metricNabla0S (I := I) (g₁ t) Sfield x)) :=
    forward_uniqueness_connection_speed_norm_sq_le (I := I) g₁ g₂
      h1smooth h2smooth h1pde h2pde ht x hΛric hΛ0 hΛ hB₁ hB₃
  have hRic : normSq0S (I := I) (g₁ t) x 2
      (metricRicciAt (I := I) (g₁ t) x - metricRicciAt (I := I) (g₂ t) x) ≤
      C_Ric * forwardUniqueDensity (I := I) g₁ g₂ t x := ricciSlabLe g₁ g₂ t x
  have hvol : (1 / 2 : ℝ) * traceTimeDerivMetric (I := I) g₁ t x ≤ C_V := by
    have hsq := (tracePairSq_le (I := I) (g₁ t) x (metricRicciAt (I := I) (g₁ t) x)).trans
      (mul_le_mul_of_nonneg_left hΛric (by positivity))
    have habs : |metricTracePair0SAt (I := I) (g₁ t) (metricRicciAt (I := I) (g₁ t) x)| ≤
        Real.sqrt (n * Λric) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq
    rw [trace_time_derivative_eq g₁ (metricRicciAt (I := I) (g₁ t) x) hpde]
    have hneg := (neg_le_abs (metricTracePair0SAt (I := I) (g₁ t)
      (metricRicciAt (I := I) (g₁ t) x))).trans habs
    dsimp only [C_V]
    linarith
  have hreact :
      movingReact0S (I := I) (g₁ t) x 2 (metricRicciAt (I := I) (g₁ t) x)
          (metricDiffAt (I := I) (g₁ t) (g₂ t) x) +
        movingReact0S (I := I) (g₁ t) x 3 (metricRicciAt (I := I) (g₁ t) x)
          (connectionDifferenceLowAt (I := I) (g₁ t) (g₂ t) x) +
        movingReact0S (I := I) (g₁ t) x 4 (metricRicciAt (I := I) (g₁ t) x)
          (rmDiffLowAt (I := I) (g₁ t) (g₂ t) x) ≤
        C_R * forwardUniqueDensity (I := I) g₁ g₂ t x := by
    have hstep (s : ℕ) (W : Tensor0SSpace s I x)
        (hW : normSq0S (I := I) (g₁ t) x s W ≤ forwardUniqueDensity (I := I) g₁ g₂ t x) :
        movingReact0S (I := I) (g₁ t) x s (metricRicciAt (I := I) (g₁ t) x) W ≤
          2 * (s : ℝ) * n ^ (2 * s + 2) * Real.sqrt Λric *
            forwardUniqueDensity (I := I) g₁ g₂ t x := by
      have hcoef : (0 : ℝ) ≤ 2 * (s : ℝ) * n ^ (2 * s + 2) := by positivity
      have hprod := mul_le_mul (Real.sqrt_le_sqrt hΛric) hW
        (normSq0S_nonneg (I := I) (g₁ t) x s W) (Real.sqrt_nonneg Λric)
      refine (le_abs_self _).trans ((movingReactAbs_le (I := I) g₁
        (metricRicciAt (I := I) (g₁ t) x) W hpde).trans ?_)
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hprod hcoef
    have h2 := hstep 2 (metricDiffAt (I := I) (g₁ t) (g₂ t) x)
      (by simpa [metricDiffSq_def] using metricDiffSq_le_dens (I := I) g₁ g₂ t x)
    have h3 := hstep 3 (connectionDifferenceLowAt (I := I) (g₁ t) (g₂ t) x)
      (by simpa [connectionDifferenceSq_def] using connectionDifferenceSq_le_dens (I := I) g₁ g₂ t x)
    have h4 := hstep 4 (rmDiffLowAt (I := I) (g₁ t) (g₂ t) x)
      (by simpa [rmDiffSq_def] using rmDiffSq_le_dens (I := I) g₁ g₂ t x)
    norm_num at h2 h3 h4
    dsimp only [C_R]
    linarith
  have hdens := density_nonneg (I := I) g₁ g₂ t x
  have hhdot : normSq0S (I := I) (g₁ t) x 2 (metricDiffDot (I := I) g₁ g₂ t x) =
      4 * normSq0S (I := I) (g₁ t) x 2
        (metricRicciAt (I := I) (g₁ t) x - metricRicciAt (I := I) (g₂ t) x) := by
    rw [metricDiffDot, normSq0S_smul]
    ring
  have hh : 2 * inner0S (I := I) (g₁ t) x 2 (metricDiffDot (I := I) g₁ g₂ t x)
        (metricDiffAt (I := I) (g₁ t) (g₂ t) x) ≤
      (4 * C_Ric + 1) * forwardUniqueDensity (I := I) g₁ g₂ t x := by
    refine le_trans (two_inner0S_le (I := I) (g₁ t) x 2 _ _) ?_
    have hm : normSq0S (I := I) (g₁ t) x 2 (metricDiffAt (I := I) (g₁ t) (g₂ t) x) =
        metricDiffSq (I := I) (g₁ t) (g₂ t) x := (metricDiffSq_def (I := I) _ _ x).symm
    have hmle := metricDiffSq_le_dens (I := I) g₁ g₂ t x
    have hR := hRic
    have hexp : (4 * C_Ric + 1) * forwardUniqueDensity (I := I) g₁ g₂ t x =
        4 * (C_Ric * forwardUniqueDensity (I := I) g₁ g₂ t x) +
          forwardUniqueDensity (I := I) g₁ g₂ t x := by ring
    rw [hhdot, hm]
    linarith
  have hA : 2 * inner0S (I := I) (g₁ t) x 3 (Adot t x)
        (connectionDifferenceLowAt (I := I) (g₁ t) (g₂ t) x) ≤
      (δ * C_A + δ⁻¹) * forwardUniqueDensity (I := I) g₁ g₂ t x +
        δ * C_A * normSq0S (I := I) (g₁ t) x 5
          (metricNabla0S (I := I) (g₁ t) Sfield x) := by
    refine le_trans (two_inner0S_le_eps (I := I) (g₁ t) x 3 _ _ hδ) ?_
    have hc : normSq0S (I := I) (g₁ t) x 3 (connectionDifferenceLowAt (I := I) (g₁ t) (g₂ t) x) =
        connectionDifferenceSq (I := I) (g₁ t) (g₂ t) x := (connectionDifferenceSq_def (I := I) _ _ x).symm
    have hcle := connectionDifferenceSq_le_dens (I := I) g₁ g₂ t x
    have hAd : δ * normSq0S (I := I) (g₁ t) x 3 (Adot t x) ≤
        δ * (C_A * (forwardUniqueDensity (I := I) g₁ g₂ t x +
          normSq0S (I := I) (g₁ t) x 5
            (metricNabla0S (I := I) (g₁ t) Sfield x))) :=
      mul_le_mul_of_nonneg_left hAdot hδ.le
    have hexp : δ * (C_A * (forwardUniqueDensity (I := I) g₁ g₂ t x +
          normSq0S (I := I) (g₁ t) x 5
            (metricNabla0S (I := I) (g₁ t) Sfield x))) =
        δ * C_A * forwardUniqueDensity (I := I) g₁ g₂ t x +
          δ * C_A * normSq0S (I := I) (g₁ t) x 5
            (metricNabla0S (I := I) (g₁ t) Sfield x) := by ring
    have hcmul : δ⁻¹ * connectionDifferenceSq (I := I) (g₁ t) (g₂ t) x ≤
        δ⁻¹ * forwardUniqueDensity (I := I) g₁ g₂ t x :=
      mul_le_mul_of_nonneg_left hcle (by positivity)
    have hexp2 : (δ * C_A + δ⁻¹) * forwardUniqueDensity (I := I) g₁ g₂ t x =
        δ * C_A * forwardUniqueDensity (I := I) g₁ g₂ t x +
          δ⁻¹ * forwardUniqueDensity (I := I) g₁ g₂ t x := by ring
    rw [hc]
    linarith
  have hv : (1 / 2 : Real) * traceTimeDerivMetric (I := I) g₁ t x *
        forwardUniqueDensity (I := I) g₁ g₂ t x ≤
      C_V * forwardUniqueDensity (I := I) g₁ g₂ t x :=
    mul_le_mul_of_nonneg_right hvol hdens
  have hr := hreact
  have hfinal : (C_R + 4 * C_Ric + 1 + δ * C_A + δ⁻¹ + C_V) *
        forwardUniqueDensity (I := I) g₁ g₂ t x =
      C_R * forwardUniqueDensity (I := I) g₁ g₂ t x +
        ((4 * C_Ric + 1) * forwardUniqueDensity (I := I) g₁ g₂ t x +
          ((δ * C_A + δ⁻¹) * forwardUniqueDensity (I := I) g₁ g₂ t x +
            C_V * forwardUniqueDensity (I := I) g₁ g₂ t x)) := by ring
  rw [rateRest]
  linarith

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Energy/LocalRate.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Energy/CutoffTimeDerivative.lean ======
section


noncomputable section

open Bundle Manifold MeasureTheory Set DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]

theorem forward_uniqueness_cutoff_energy_hasDerivAt
    (g₁ g₂ : ℝ → SmoothRiemannianMetric I M)
    (χ : C^∞⟮I, M; ℝ⟯) (hχ : HasCompactSupport (χ : M → ℝ))
    {a b : ℝ}
    (hjoint₁ : ∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (I := I) (g₁ p.1) α p.2 i j)
        (Ico a b ×ˢ (trivializationAt E (TangentSpace I) α).baseSet))
    (hjoint₂ : ∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (I := I) (g₂ p.1) α p.2 i j)
        (Ico a b ×ˢ (trivializationAt E (TangentSpace I) α).baseSet))
    (hpde₁ : ∀ t ∈ Ico a b, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivWithinAt (fun s => (g₁ s).inner x v w)
        ((-2 : ℝ) * ricciTensor (I := I) (g₁ t) x v w) (Ici a) t)
    (hpde₂ : ∀ t ∈ Ico a b, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivWithinAt (fun s => (g₂ s).inner x v w)
        ((-2 : ℝ) * ricciTensor (I := I) (g₂ t) x v w) (Ici a) t)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt
      (fun s => ∫ x, χ x ^ 2 * forwardUniqueDensity (I := I) g₁ g₂ s x
        ∂riemannianMeasureFamily g₁ s)
      (∫ x, χ x ^ 2 *
        (forwardUniqueDensityDot (I := I) g₁ g₂
          (connSpeed (I := I) g₁ g₂ (forwardUniquenessAvec (I := I) g₁ g₂))
          (rmSpeed (I := I) g₁ g₂ (forwardUniquenessSvec (I := I) g₁ g₂)) t x +
          (1 / 2) * traceTimeDerivMetric (I := I) g₁ t x *
            forwardUniqueDensity (I := I) g₁ g₂ t x)
        ∂riemannianMeasureFamily g₁ t) t := by
  have hab : a < b := ht.1.trans ht.2
  have hg₁ (α : M) (i j : Fin (Module.finrank ℝ E)) :=
    (hjoint₁ α i j).mono (Set.prod_mono Ioo_subset_Ico_self Subset.rfl)
  have hg₂ (α : M) (i j : Fin (Module.finrank ℝ E)) :=
    (hjoint₂ α i j).mono (Set.prod_mono Ioo_subset_Ico_self Subset.rfl)
  have hS₁ := forwardUniquenessIsSolution (I := I) g₁ hab hjoint₁ hpde₁
  have hS₂ := forwardUniquenessIsSolution (I := I) g₂ hab hjoint₂ hpde₂
  have hdens (x : M) := density_hasDerivAt (I := I) g₁ g₂
    (connSpeed (I := I) g₁ g₂ (forwardUniquenessAvec (I := I) g₁ g₂))
    (rmSpeed (I := I) g₁ g₂ (forwardUniquenessSvec (I := I) g₁ g₂))
    (fun X Y => pde_hasDerivAt (I := I) g₁ hpde₁ ht x X Y)
    (fun X Y => pde_hasDerivAt (I := I) g₂ hpde₂ ht x X Y)
    (connSpeed_hasDerivAt (I := I) g₁ g₂ (forwardUniquenessAvec (I := I) g₁ g₂)
      (pde_hasDerivAt (I := I) g₁ hpde₁ ht x)
      (forwardUniquenessGamma (I := I) g₁ g₂ hab hjoint₁ hjoint₂ hpde₁ hpde₂ t ht x))
    (rmSpeed_hasDerivAt (I := I) g₁ g₂ (forwardUniquenessSvec (I := I) g₁ g₂)
      (pde_hasDerivAt (I := I) g₁ hpde₁ ht x)
      (forwardUniquenessRm (I := I) g₁ g₂ hS₁ hS₂ hpde₁ hpde₂ t ht x))
  have hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => χ p.2 ^ 2 * forwardUniqueDensity (I := I) g₁ g₂ p.1 p.2)
      (Ioo a b ×ˢ (univ : Set M)) :=
    ((χ.contMDiff.comp contMDiff_snd).pow 2).contMDiffOn.mul
      (dens_jointContMDiffOn (I := I) g₁ g₂ hg₁ hg₂)
  have hd := hasDerivAt_integral_riemannianMeasureFamily_of_compact_support
    g₁ isOpen_Ioo hg₁ (fun s x => χ x ^ 2 * forwardUniqueDensity (I := I) g₁ g₂ s x)
    (hf.of_le (by simp)) hχ (fun s _ x hx => by simp [image_eq_zero_of_notMem_tsupport hx]) ht
  convert hd using 1
  apply integral_congr_ae
  filter_upwards [] with x
  rw [((hdens x).const_mul (χ x ^ 2)).deriv]
  ring

theorem forward_uniqueness_cutoff_energy_hasDerivAt_on_Ioo
    (g₁ g₂ : ℝ → SmoothRiemannianMetric I M)
    (χ : C^∞⟮I, M; ℝ⟯) (hχ : HasCompactSupport (χ : M → ℝ))
    {a b : ℝ}
    (hjoint₁ : ∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (I := I) (g₁ p.1) α p.2 i j)
        (Ioo a b ×ˢ (trivializationAt E (TangentSpace I) α).baseSet))
    (hjoint₂ : ∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (I := I) (g₂ p.1) α p.2 i j)
        (Ioo a b ×ˢ (trivializationAt E (TangentSpace I) α).baseSet))
    (hpde₁ : ∀ t ∈ Ioo a b, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivWithinAt (fun s => (g₁ s).inner x v w)
        ((-2 : ℝ) * ricciTensor (I := I) (g₁ t) x v w) (Ici a) t)
    (hpde₂ : ∀ t ∈ Ioo a b, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivWithinAt (fun s => (g₂ s).inner x v w)
        ((-2 : ℝ) * ricciTensor (I := I) (g₂ t) x v w) (Ici a) t)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt
      (fun s => ∫ x, χ x ^ 2 * forwardUniqueDensity (I := I) g₁ g₂ s x
        ∂riemannianMeasureFamily g₁ s)
      (∫ x, χ x ^ 2 *
        (forwardUniqueDensityDot (I := I) g₁ g₂
          (connSpeed (I := I) g₁ g₂ (forwardUniquenessAvec (I := I) g₁ g₂))
          (rmSpeed (I := I) g₁ g₂ (forwardUniquenessSvec (I := I) g₁ g₂)) t x +
          (1 / 2) * traceTimeDerivMetric (I := I) g₁ t x *
            forwardUniqueDensity (I := I) g₁ g₂ t x)
        ∂riemannianMeasureFamily g₁ t) t := by
  let a₀ : ℝ := (a + t) / 2
  have haa₀ : a < a₀ := by dsimp only [a₀]; linarith [ht.1]
  have ha₀t : a₀ < t := by dsimp only [a₀]; linarith [ht.1]
  have hsub : Ico a₀ b ⊆ Ioo a b := fun s hs => ⟨haa₀.trans_le hs.1, hs.2⟩
  have hpde₁' : ∀ s ∈ Ico a₀ b, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivWithinAt (fun r => (g₁ r).inner x v w)
        ((-2 : ℝ) * ricciTensor (I := I) (g₁ s) x v w) (Ici a₀) s :=
    fun s hs x v w => (hpde₁ s (hsub hs) x v w).mono fun r hr => haa₀.le.trans hr
  have hpde₂' : ∀ s ∈ Ico a₀ b, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivWithinAt (fun r => (g₂ r).inner x v w)
        ((-2 : ℝ) * ricciTensor (I := I) (g₂ s) x v w) (Ici a₀) s :=
    fun s hs x v w => (hpde₂ s (hsub hs) x v w).mono fun r hr => haa₀.le.trans hr
  exact forward_uniqueness_cutoff_energy_hasDerivAt (I := I) g₁ g₂ χ hχ
    (fun α i j => (hjoint₁ α i j).mono (Set.prod_mono hsub Subset.rfl))
    (fun α i j => (hjoint₂ α i j).mono (Set.prod_mono hsub Subset.rfl))
    hpde₁' hpde₂' ⟨ha₀t, ht.2⟩

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Energy/CutoffTimeDerivative.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Measure/DensityTimeRegularity.lean ======
section


noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open DifferentialGeometry.Tensor.Coordinates
open Bundle Manifold Set
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]

theorem forward_uniqueness_density_dot_continuous
    (g₁ g₂ : ℝ → SmoothRiemannianMetric I M)
    {a b : ℝ}
    (hjoint₁ : ∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (I := I) (g₁ p.1) α p.2 i j)
        (Ico a b ×ˢ (trivializationAt E (TangentSpace I) α).baseSet))
    (hjoint₂ : ∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (I := I) (g₂ p.1) α p.2 i j)
        (Ico a b ×ˢ (trivializationAt E (TangentSpace I) α).baseSet))
    (hpde₁ : ∀ t ∈ Ico a b, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivWithinAt (fun s => (g₁ s).inner x v w)
        ((-2 : ℝ) * ricciTensor (I := I) (g₁ t) x v w) (Ici a) t)
    (hpde₂ : ∀ t ∈ Ico a b, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivWithinAt (fun s => (g₂ s).inner x v w)
        ((-2 : ℝ) * ricciTensor (I := I) (g₂ t) x v w) (Ici a) t)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    Continuous (fun x => forwardUniqueDensityDot (I := I) g₁ g₂
      (connSpeed (I := I) g₁ g₂ (forwardUniquenessAvec (I := I) g₁ g₂))
      (rmSpeed (I := I) g₁ g₂ (forwardUniquenessSvec (I := I) g₁ g₂)) t x) := by
  have hab : a < b := ht.1.trans ht.2
  have hg₁ (α : M) (i j : Fin (Module.finrank ℝ E)) :=
    (hjoint₁ α i j).mono (Set.prod_mono Ioo_subset_Ico_self Subset.rfl)
  have hg₂ (α : M) (i j : Fin (Module.finrank ℝ E)) :=
    (hjoint₂ α i j).mono (Set.prod_mono Ioo_subset_Ico_self Subset.rfl)
  have hS₁ := forwardUniquenessIsSolution (I := I) g₁ hab hjoint₁ hpde₁
  have hS₂ := forwardUniquenessIsSolution (I := I) g₂ hab hjoint₂ hpde₂
  have hdens (x : M) := density_hasDerivAt (I := I) g₁ g₂
    (connSpeed (I := I) g₁ g₂ (forwardUniquenessAvec (I := I) g₁ g₂))
    (rmSpeed (I := I) g₁ g₂ (forwardUniquenessSvec (I := I) g₁ g₂))
    (fun X Y => pde_hasDerivAt (I := I) g₁ hpde₁ ht x X Y)
    (fun X Y => pde_hasDerivAt (I := I) g₂ hpde₂ ht x X Y)
    (connSpeed_hasDerivAt (I := I) g₁ g₂ (forwardUniquenessAvec (I := I) g₁ g₂)
      (pde_hasDerivAt (I := I) g₁ hpde₁ ht x)
      (forwardUniquenessGamma (I := I) g₁ g₂ hab hjoint₁ hjoint₂ hpde₁ hpde₂ t ht x))
    (rmSpeed_hasDerivAt (I := I) g₁ g₂ (forwardUniquenessSvec (I := I) g₁ g₂)
      (pde_hasDerivAt (I := I) g₁ hpde₁ ht x)
      (forwardUniquenessRm (I := I) g₁ g₂ hS₁ hS₂ hpde₁ hpde₂ t ht x))
  have hdenSmooth := dens_jointContMDiffOn (I := I) g₁ g₂ hg₁ hg₂
  have hdCont : ContinuousOn
      (fun p : ℝ × M => deriv (fun s => forwardUniqueDensity (I := I) g₁ g₂ s p.2) p.1)
      (Ioo a b ×ˢ (univ : Set M)) := by
    intro p hp
    have hat : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M => forwardUniqueDensity (I := I) g₁ g₂ q.1 q.2) p :=
      hdenSmooth.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp)
    have hdAt : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M => deriv (fun s => forwardUniqueDensity (I := I) g₁ g₂ s q.2) q.1) p :=
      DifferentialGeometry.timeDeriv_smoothAt hat (by simp)
    exact hdAt.continuousAt.continuousWithinAt
  have hc : Continuous (fun x => deriv (fun s => forwardUniqueDensity (I := I) g₁ g₂ s x) t) := by
    have hslice : Continuous (fun x : M => (t, x)) := continuous_const.prodMk continuous_id
    have hmap : MapsTo (fun x : M => (t, x)) univ (Ioo a b ×ˢ (univ : Set M)) :=
      fun _ _ => ⟨ht, mem_univ _⟩
    have hcomp := hdCont.comp_continuous hslice (fun x => hmap (mem_univ x))
    simpa only [Function.comp_def] using hcomp
  exact hc.congr fun x => (hdens x).deriv

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Measure/DensityTimeRegularity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Energy/CutoffInequality.lean ======
section


noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open DifferentialGeometry.TensorMetric
  (metricDiffSq)

open DifferentialGeometry.Tensor.Coordinates
open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Elliptic DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless] [SigmaCompactSpace M]

theorem forward_uniqueness_cutoff_energy_deriv_le_of_flux_remainder_bounds
    (g₁ g₂ : ℝ → SmoothRiemannianMetric I M)
    (χ : C^∞⟮I, M; ℝ⟯) (hχ : HasCompactSupport (χ : M → ℝ))
    {a b : ℝ}
    (hjoint₁ : ∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (I := I) (g₁ p.1) α p.2 i j)
        (Ico a b ×ˢ (trivializationAt E (TangentSpace I) α).baseSet))
    (hjoint₂ : ∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (I := I) (g₂ p.1) α p.2 i j)
        (Ico a b ×ˢ (trivializationAt E (TangentSpace I) α).baseSet))
    (hpde₁ : ∀ t ∈ Ico a b, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivWithinAt (fun s => (g₁ s).inner x v w)
        ((-2 : ℝ) * ricciTensor (I := I) (g₁ t) x v w) (Ici a) t)
    (hpde₂ : ∀ t ∈ Ico a b, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivWithinAt (fun s => (g₂ s).inner x v w)
        ((-2 : ℝ) * ricciTensor (I := I) (g₂ t) x v w) (Ici a) t)
    {t : ℝ} (ht : t ∈ Ioo a b)
    (Q : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 5)
    {C_U C_rem Λ BRic21 : ℝ}
    (hFlux : ∀ x ∈ tsupport (χ : M → ℝ), normSq0S (I := I) (g₁ t) x 5
      ((forwardUniquenessUflux (I := I) g₁ g₂ t - Q) x) ≤
        C_U * forwardUniqueDensity (I := I) g₁ g₂ t x)
    (hRem : ∀ x ∈ tsupport (χ : M → ℝ), normSq0S (I := I) (g₁ t) x 4
      (forwardUniquenessRem (I := I) g₁ g₂ t x + covDiv0SField (I := I) (g₁ t) Q x) ≤
        C_rem * forwardUniqueDensity (I := I) g₁ g₂ t x)
    (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ x ∈ tsupport (χ : M → ℝ), ∀ v : TangentSpace I x,
      (g₁ t).inner x v v ≤ Λ * (g₂ t).inner x v v)
    (hBRic21 : ∀ x ∈ tsupport (χ : M → ℝ),
      normSq0S (I := I) (g₁ t) x 2 (metricRicciAt (I := I) (g₂ t) x) ≤ BRic21)
    {Λric B₁ η ε δ : ℝ} (hη : 0 < η) (hε : 0 < ε) (hδ : 0 < δ)
    (hΛric : ∀ x ∈ tsupport (χ : M → ℝ),
      normSq0S (I := I) (g₁ t) x 2 (metricRicciAt (I := I) (g₁ t) x) ≤ Λric)
    (hB₁ : ∀ x ∈ tsupport (χ : M → ℝ), normSq0S (I := I) (g₁ t) x 3
      (metricNabla0S (I := I) (g₂ t)
        (CovariantDerivative.ricciSection (I := I) (metricCov (I := I) (g₂ t))
          (metricCov_smooth (I := I) (g₂ t))) x) ≤ B₁) :
    let n : Real := Module.finrank Real E
    let KA : ℝ := 2 * (200 * (n ^ 6 + 1))
    let C_A := max (8 * Λric + KA * ((1 + Λ) ^ 2 * (B₁ + BRic21))) KA
    let C_R := (4 * n ^ 6 + 6 * n ^ 8 + 8 * n ^ 10) * Real.sqrt Λric
    let C_rest := C_R + 4 * n ^ 4 + 1 + δ * C_A + δ⁻¹ + Real.sqrt (n * Λric)
    let S := forwardUniquenessSfield (I := I) g₁ g₂ t
    let A := metricNabla0S (I := I) (g₁ t) S
    let B := fun x => (covGradBundleEquiv (I := I) (M := M) 0 4 x
      ((mvfderiv (I := I) (χ : M → ℝ) x).smulRight
        (unitScalarRSLiftSection (I := I) (M := M) (fun y => S y) x)))
      (unitZeroSec (I := I) (M := M) x)
    let μ := riemannianVolumeMeasure (I := I) (M := M) (g₁ t)
    deriv (fun s => ∫ x, χ x ^ 2 * forwardUniqueDensity (I := I) g₁ g₂ s x
      ∂riemannianMeasureFamily g₁ s) t ≤
      (C_rest + C_rem + 1 + (ε⁻¹ + 2) * C_U) *
        (∫ x, χ x ^ 2 * forwardUniqueDensity (I := I) g₁ g₂ t x ∂μ) +
      (δ * C_A + 2 * η + ε - 2) *
        (∫ x, χ x ^ 2 * normSq0S (I := I) (g₁ t) x 5 (A x) ∂μ) +
      (2 * η⁻¹ + 2) * (∫ x, normSq0S (I := I) (g₁ t) x 5 (B x) ∂μ) := by
  classical
  let n : Real := Module.finrank Real E
  let KA : ℝ := 2 * (200 * (n ^ 6 + 1))
  let C_A := max (8 * Λric + KA * ((1 + Λ) ^ 2 * (B₁ + BRic21))) KA
  let C_R := (4 * n ^ 6 + 6 * n ^ 8 + 8 * n ^ 10) * Real.sqrt Λric
  let C_rest := C_R + 4 * n ^ 4 + 1 + δ * C_A + δ⁻¹ + Real.sqrt (n * Λric)
  let S := forwardUniquenessSfield (I := I) g₁ g₂ t
  let A := metricNabla0S (I := I) (g₁ t) S
  let B := fun x => (covGradBundleEquiv (I := I) (M := M) 0 4 x
    ((mvfderiv (I := I) (χ : M → ℝ) x).smulRight
      (unitScalarRSLiftSection (I := I) (M := M) (fun y => S y) x)))
    (unitZeroSec (I := I) (M := M) x)
  let μ := riemannianVolumeMeasure (I := I) (M := M) (g₁ t)
  let U := forwardUniquenessUflux (I := I) g₁ g₂ t - Q
  let F := fun x => forwardUniquenessRem (I := I) g₁ g₂ t x +
    covDiv0SField (I := I) (g₁ t) Q x
  let Adot := connSpeed (I := I) g₁ g₂ (forwardUniquenessAvec (I := I) g₁ g₂)
  let Sdot := rmSpeed (I := I) g₁ g₂ (forwardUniquenessSvec (I := I) g₁ g₂)
  let R := fun x => forwardUniqueDensityDot (I := I) g₁ g₂ Adot Sdot t x +
    (1 / 2) * traceTimeDerivMetric (I := I) g₁ t x * forwardUniqueDensity (I := I) g₁ g₂ t x
  have hab : a < b := ht.1.trans ht.2
  have hg₁ (α : M) (i j : Fin (Module.finrank ℝ E)) :=
    (hjoint₁ α i j).mono (Set.prod_mono Ioo_subset_Ico_self Subset.rfl)
  have hS₁ := forwardUniquenessIsSolution (I := I) g₁ hab hjoint₁ hpde₁
  have hS₂ := forwardUniquenessIsSolution (I := I) g₂ hab hjoint₂ hpde₂
  have hdotCont := forward_uniqueness_density_dot_continuous (I := I) g₁ g₂
    hjoint₁ hjoint₂ hpde₁ hpde₂ ht
  have htraceCont : Continuous (fun x => traceTimeDerivMetric (I := I) g₁ t x) := by
    have hslice : Continuous (fun x : M => (t, x)) := continuous_const.prodMk continuous_id
    have hmap : MapsTo (fun x : M => (t, x)) univ (Ioo a b ×ˢ (univ : Set M)) :=
      fun _ _ => ⟨ht, mem_univ _⟩
    have hcomp := (continuousOn_traceTimeDerivMetric_of_chartGram_contMDiffOn isOpen_Ioo hg₁).comp_continuous hslice (fun x => hmap (mem_univ x))
    simpa only [Function.comp_def] using hcomp
  have hRcont : Continuous R := hdotCont.add
    ((continuous_const.mul htraceCont).mul (dens_continuous (I := I) g₁ g₂ t))
  have hi {f : M → ℝ} (hf : Continuous f) : Integrable (fun x => χ x ^ 2 * f x) μ := by
    apply Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure (g₁ t)
      ((χ.contMDiff.continuous.pow 2).mul hf)
    apply HasCompactSupport.mono hχ
    intro x hx hzero
    apply hx
    simp [hzero]
  have hiR := hi hRcont
  have hiE := hi (dens_continuous (I := I) g₁ g₂ t)
  have hiD := hi (normSq0S_continuous (I := I) (g₁ t) A)
  have hiL := hi (inner0S_continuous (I := I) (g₁ t)
    (roughLap0SField (I := I) (g₁ t) S) S)
  have hiV := hi (inner0S_continuous (I := I) (g₁ t)
    (covDiv0SField (I := I) (g₁ t) U) S)
  have hdec := forwardUniquenessSdec (I := I) g₁ g₂ hS₁ hS₂ hpde₁ hpde₂ t ht
  have hdecQ (x : M) :
      rmSpeed (I := I) g₁ g₂ (forwardUniquenessSvec (I := I) g₁ g₂) t x =
        roughLap0SField (I := I) (g₁ t) S x +
          covDiv0SField (I := I) (g₁ t) U x + F x := by
    rw [hdec x]
    dsimp only [U, F]
    simp only [covDiv0SField_sub, ContMDiffSection.coe_sub, Pi.sub_apply]
    abel
  have hpoint (x : M) : χ x ^ 2 * R x ≤
      2 * (χ x ^ 2 * inner0S (I := I) (g₁ t) x 4 (roughLap0SField (I := I) (g₁ t) S x) (S x)) +
      2 * (χ x ^ 2 * inner0S (I := I) (g₁ t) x 4 (covDiv0SField (I := I) (g₁ t) U x) (S x)) +
      (C_rest + C_rem + 1) * (χ x ^ 2 * forwardUniqueDensity (I := I) g₁ g₂ t x) +
      (δ * C_A) * (χ x ^ 2 * normSq0S (I := I) (g₁ t) x 5 (A x)) := by
    by_cases hx : x ∈ tsupport (χ : M → ℝ)
    · have hr : rateRest (I := I) g₁ g₂ Adot t x ≤
          C_rest * forwardUniqueDensity (I := I) g₁ g₂ t x +
          δ * C_A * normSq0S (I := I) (g₁ t) x 5 (A x) :=
        forward_uniqueness_rate_rest_le (I := I) g₁ g₂ hjoint₁ hjoint₂ hpde₁ hpde₂ ht x
          hδ (hΛric x hx) hΛ0 (hΛ x hx) (hB₁ x hx) (hBRic21 x hx)
      have hm : normSq0S (I := I) (g₁ t) x 4 (F x) ≤
          C_rem * forwardUniqueDensity (I := I) g₁ g₂ t x := hRem x hx
      have hpair := _root_.DifferentialGeometry.Tensor0SBundle.two_inner0S_le (I := I) (g₁ t) x 4 (F x) (S x)
      have hs : normSq0S (I := I) (g₁ t) x 4 (S x) ≤ forwardUniqueDensity (I := I) g₁ g₂ t x :=
        rmDiffSq_le_dens (I := I) g₁ g₂ t x
      have heq : R x = rateRest (I := I) g₁ g₂ Adot t x +
          2 * inner0S (I := I) (g₁ t) x 4 (roughLap0SField (I := I) (g₁ t) S x) (S x) +
          2 * inner0S (I := I) (g₁ t) x 4 (covDiv0SField (I := I) (g₁ t) U x) (S x) +
          2 * inner0S (I := I) (g₁ t) x 4 (F x) (S x) := by
        dsimp only [R]
        rw [rateIntegrand_eq]
        change rateRest (I := I) g₁ g₂ Adot t x +
          2 * inner0S (I := I) (g₁ t) x 4
            (rmSpeed (I := I) g₁ g₂ (forwardUniquenessSvec (I := I) g₁ g₂) t x) (S x) = _
        rw [hdecQ x, inner0S_add_left, inner0S_add_left]
        ring
      have hloc : R x ≤
          2 * inner0S (I := I) (g₁ t) x 4 (roughLap0SField (I := I) (g₁ t) S x) (S x) +
          2 * inner0S (I := I) (g₁ t) x 4 (covDiv0SField (I := I) (g₁ t) U x) (S x) +
          (C_rest + C_rem + 1) * forwardUniqueDensity (I := I) g₁ g₂ t x +
          δ * C_A * normSq0S (I := I) (g₁ t) x 5 (A x) := by
        rw [heq]
        linarith only [hr, hm, hpair, hs]
      simpa only [mul_add, mul_assoc, mul_left_comm, mul_comm] using
        mul_le_mul_of_nonneg_left hloc (sq_nonneg (χ x))
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have himono := integral_mono hiR
    ((((hiL.const_mul 2).add (hiV.const_mul 2)).add (hiE.const_mul (C_rest + C_rem + 1))).add
      (hiD.const_mul (δ * C_A))) hpoint
  have heq₃ := integral_add
    (((hiL.const_mul 2).add (hiV.const_mul 2)).add (hiE.const_mul (C_rest + C_rem + 1)))
    (hiD.const_mul (δ * C_A))
  have heq₂ := integral_add ((hiL.const_mul 2).add (hiV.const_mul 2))
    (hiE.const_mul (C_rest + C_rem + 1))
  have heq₁ := integral_add (hiL.const_mul 2) (hiV.const_mul 2)
  simp only [Pi.add_apply] at himono heq₃ heq₂ heq₁
  rw [heq₃, heq₂, heq₁, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul] at himono
  have hprin := integral_sq_weighted_roughLap0SField_le_of_hasCompactSupport (I := I) (g₁ t) χ hχ S hη
  have hflux := integral_sq_weighted_covDiv0SField_le_of_hasCompactSupport (I := I)
    (g₁ t) χ hχ S U (dens_continuous (I := I) g₁ g₂ t) hε hFlux
  have hder := forward_uniqueness_cutoff_energy_hasDerivAt (I := I) g₁ g₂ χ hχ hjoint₁ hjoint₂ hpde₁ hpde₂ ht
  change deriv (fun s => ∫ x, χ x ^ 2 * forwardUniqueDensity (I := I) g₁ g₂ s x
      ∂riemannianMeasureFamily g₁ s) t ≤
    (C_rest + C_rem + 1 + (ε⁻¹ + 2) * C_U) *
      (∫ x, χ x ^ 2 * forwardUniqueDensity (I := I) g₁ g₂ t x ∂μ) +
    (δ * C_A + 2 * η + ε - 2) * (∫ x, χ x ^ 2 * normSq0S (I := I) (g₁ t) x 5 (A x) ∂μ) +
    (2 * η⁻¹ + 2) * (∫ x, normSq0S (I := I) (g₁ t) x 5 (B x) ∂μ)
  rw [hder.deriv]
  change (∫ x, χ x ^ 2 * R x ∂μ) ≤ _
  change (∫ x, χ x ^ 2 * inner0S (I := I) (g₁ t) x 4 (roughLap0SField (I := I) (g₁ t) S x) (S x) ∂μ) ≤
    (η - 1) * (∫ x, χ x ^ 2 * normSq0S (I := I) (g₁ t) x 5 (A x) ∂μ) +
    η⁻¹ * (∫ x, normSq0S (I := I) (g₁ t) x 5 (B x) ∂μ) at hprin
  change 2 * (∫ x, χ x ^ 2 * inner0S (I := I) (g₁ t) x 4 (covDiv0SField (I := I) (g₁ t) U x) (S x) ∂μ) ≤
    ε * (∫ x, χ x ^ 2 * normSq0S (I := I) (g₁ t) x 5 (A x) ∂μ) +
    (ε⁻¹ + 2) * C_U * (∫ x, χ x ^ 2 * forwardUniqueDensity (I := I) g₁ g₂ t x ∂μ) +
    2 * (∫ x, normSq0S (I := I) (g₁ t) x 5 (B x) ∂μ) at hflux
  nlinarith only [himono, hprin, hflux]

theorem forward_uniqueness_cutoff_energy_deriv_le
    (g₁ g₂ : ℝ → SmoothRiemannianMetric I M)
    (χ : C^∞⟮I, M; ℝ⟯) (hχ : HasCompactSupport (χ : M → ℝ))
    {a b : ℝ}
    (hjoint₁ : ∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (I := I) (g₁ p.1) α p.2 i j)
        (Ico a b ×ˢ (trivializationAt E (TangentSpace I) α).baseSet))
    (hjoint₂ : ∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (I := I) (g₂ p.1) α p.2 i j)
        (Ico a b ×ˢ (trivializationAt E (TangentSpace I) α).baseSet))
    (hpde₁ : ∀ t ∈ Ico a b, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivWithinAt (fun s => (g₁ s).inner x v w)
        ((-2 : ℝ) * ricciTensor (I := I) (g₁ t) x v w) (Ici a) t)
    (hpde₂ : ∀ t ∈ Ico a b, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivWithinAt (fun s => (g₂ s).inner x v w)
        ((-2 : ℝ) * ricciTensor (I := I) (g₂ t) x v w) (Ici a) t)
    {t : ℝ} (ht : t ∈ Ioo a b)
    {Λ Ce BH BR1 BR2 BP BRic21 B5 B6 BP1 BP2 BR2g2 BRic2g2 B6g2 Background : ℝ}
    (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ x ∈ tsupport (χ : M → ℝ), ∀ v : TangentSpace I x, (g₁ t).inner x v v ≤ Λ * (g₂ t).inner x v v)
    (hCe : 1 ≤ Ce)
    (hEquiv : ∀ x ∈ tsupport (χ : M → ℝ), ∀ v : TangentSpace I x,
      Ce⁻¹ * (g₁ t).inner x v v ≤ (g₂ t).inner x v v ∧
        (g₂ t).inner x v v ≤ Ce * (g₁ t).inner x v v)
    (hBH : ∀ x ∈ tsupport (χ : M → ℝ), metricDiffSq (I := I) (g₁ t) (g₂ t) x ≤ BH)
    (hBR1 : ∀ x ∈ tsupport (χ : M → ℝ), normSq0S (I := I) (g₁ t) x 4 (metricRm04At (I := I) (g₁ t) x) ≤ BR1)
    (hBR2 : ∀ x ∈ tsupport (χ : M → ℝ), normSq0S (I := I) (g₁ t) x 4 (metricRm04At (I := I) (g₂ t) x) ≤ BR2)
    (hBP : ∀ x ∈ tsupport (χ : M → ℝ), normSq0S (I := I) (g₁ t) x 4
      (CovariantDerivative.riemannCurvature04At (I := I) (g₁ t)
        (metricCov (I := I) (g₂ t)) (metricCov_smooth (I := I) (g₂ t)) x) ≤ BP)
    (hBRic21 : ∀ x ∈ tsupport (χ : M → ℝ), normSq0S (I := I) (g₁ t) x 2 (metricRicciAt (I := I) (g₂ t) x) ≤ BRic21)
    (hB5 : ∀ x ∈ tsupport (χ : M → ℝ), normSq0S (I := I) (g₁ t) x 5
      (metricNabla0S (I := I) (g₂ t)
        (CovariantDerivative.rm04Section (I := I) (g₂ t)
          (metricCov (I := I) (g₂ t)) (metricCov_smooth (I := I) (g₂ t))) x) ≤ B5)
    (hB6 : ∀ x ∈ tsupport (χ : M → ℝ), normSq0S (I := I) (g₁ t) x 6
      (metricNabla0S (I := I) (g₂ t) (metricNabla0S (I := I) (g₂ t)
        (CovariantDerivative.rm04Section (I := I) (g₂ t)
          (metricCov (I := I) (g₂ t)) (metricCov_smooth (I := I) (g₂ t)))) x) ≤ B6)
    (hBP1 : ∀ x ∈ tsupport (χ : M → ℝ), normSq0S (I := I) (g₁ t) x 5
      (metricNabla0S (I := I) (g₁ t)
        (CovariantDerivative.rm04Section (I := I) (g₁ t)
          (metricCov (I := I) (g₂ t)) (metricCov_smooth (I := I) (g₂ t))) x) ≤ BP1)
    (hBP2 : ∀ x ∈ tsupport (χ : M → ℝ), normSq0S (I := I) (g₁ t) x 6
      (metricNabla0S (I := I) (g₁ t) (metricNabla0S (I := I) (g₁ t)
        (CovariantDerivative.rm04Section (I := I) (g₁ t)
          (metricCov (I := I) (g₂ t)) (metricCov_smooth (I := I) (g₂ t)))) x) ≤ BP2)
    (hBR2g2 : ∀ x ∈ tsupport (χ : M → ℝ), normSq0S (I := I) (g₂ t) x 4 (metricRm04At (I := I) (g₂ t) x) ≤ BR2g2)
    (hBRic2g2 : ∀ x ∈ tsupport (χ : M → ℝ), normSq0S (I := I) (g₂ t) x 2 (metricRicciAt (I := I) (g₂ t) x) ≤ BRic2g2)
    (hB6g2 : ∀ x ∈ tsupport (χ : M → ℝ), normSq0S (I := I) (g₂ t) x 6
      (metricNabla0S (I := I) (g₂ t) (metricNabla0S (I := I) (g₂ t)
        (CovariantDerivative.rm04Section (I := I) (g₂ t)
          (metricCov (I := I) (g₂ t)) (metricCov_smooth (I := I) (g₂ t)))) x) ≤ B6g2)
    (hBackground : ∀ x ∈ tsupport (χ : M → ℝ), normSq0S (I := I) (g₁ t) x 2 (metricTensorField (I := I) (g₂ t) x) ≤ Background)
    {Λric B₁ η ε δ : ℝ} (hη : 0 < η) (hε : 0 < ε) (hδ : 0 < δ)
    (hΛric : ∀ x ∈ tsupport (χ : M → ℝ),
      normSq0S (I := I) (g₁ t) x 2 (metricRicciAt (I := I) (g₁ t) x) ≤ Λric)
    (hB₁ : ∀ x ∈ tsupport (χ : M → ℝ), normSq0S (I := I) (g₁ t) x 3
      (metricNabla0S (I := I) (g₂ t)
        (CovariantDerivative.ricciSection (I := I) (metricCov (I := I) (g₂ t))
          (metricCov_smooth (I := I) (g₂ t))) x) ≤ B₁) :
    let n : Real := Module.finrank Real E
    let KQ : Real :=
      16 * (4 * n ^ 14 * (2 + 2 * n ^ 6 * BP) * (BR1 + BR2) +
        2 * (6 * n ^ 18 * Λ ^ 2 + 4 * n ^ 22 * Λ ^ 4 * BH) * BR2 ^ 2)
    let KD : Real := 32 * n ^ 6 * (n ^ 4 * BR1 + BRic21)
    let KR0 : Real :=
      200 * n ^ 12 * B5 + 8 * n ^ 10 * Λ ^ 2 * B6 + 16 * KQ + 2 * KD
    let BSpeed : Real :=
      8 * n ^ 6 * B6g2 + 512 * n ^ 14 * BR2g2 ^ 2 +
        72 * n ^ 6 * (BRic2g2 * BR2g2)
    let KG : Real := 8 * n ^ 10 * BP + 2 * Ce ^ 6 * n ^ 6 * BSpeed
    let KL : Real := n ^ 12 * BP2
    let KT : Real := 4 * n ^ 17 * BP1 * Background
    let C_rem : Real := 8 * KR0 + 8 * KG + 4 * KL + 2 * KT
    let KA : ℝ := 2 * (200 * (n ^ 6 + 1))
    let C_A := max (8 * Λric + KA * ((1 + Λ) ^ 2 * (B₁ + BRic21))) KA
    let C_R := (4 * n ^ 6 + 6 * n ^ 8 + 8 * n ^ 10) * Real.sqrt Λric
    let C_rest := C_R + 4 * n ^ 4 + 1 + δ * C_A + δ⁻¹ + Real.sqrt (n * Λric)
    let C_U := 32 * n ^ 5 * BR2 + 8 * n ^ 10 * (BP * Background)
    let S := forwardUniquenessSfield (I := I) g₁ g₂ t
    let A := metricNabla0S (I := I) (g₁ t) S
    let B := fun x => (covGradBundleEquiv (I := I) (M := M) 0 4 x
      ((mvfderiv (I := I) (χ : M → ℝ) x).smulRight
        (unitScalarRSLiftSection (I := I) (M := M) (fun y => S y) x)))
      (unitZeroSec (I := I) (M := M) x)
    let μ := riemannianVolumeMeasure (I := I) (M := M) (g₁ t)
    deriv (fun s => ∫ x, χ x ^ 2 * forwardUniqueDensity (I := I) g₁ g₂ s x
      ∂riemannianMeasureFamily g₁ s) t ≤
      (C_rest + C_rem + 1 + (ε⁻¹ + 2) * C_U) *
        (∫ x, χ x ^ 2 * forwardUniqueDensity (I := I) g₁ g₂ t x ∂μ) +
      (δ * C_A + 2 * η + ε - 2) *
        (∫ x, χ x ^ 2 * normSq0S (I := I) (g₁ t) x 5 (A x) ∂μ) +
      (2 * η⁻¹ + 2) * (∫ x, normSq0S (I := I) (g₁ t) x 5 (B x) ∂μ) := by
  dsimp only
  refine forward_uniqueness_cutoff_energy_deriv_le_of_flux_remainder_bounds (I := I)
    g₁ g₂ χ hχ hjoint₁ hjoint₂ hpde₁ hpde₂ ht 0 ?_ ?_
    hΛ0 hΛ hBRic21 hη hε hδ hΛric hB₁
  · intro x hx
    have hB₂0 : 0 ≤ BR2 := (normSq0S_nonneg (I := I) (g₁ t) x 4 _).trans (hBR2 x hx)
    have hBP0 : 0 ≤ BP := (normSq0S_nonneg (I := I) (g₁ t) x 4 _).trans (hBP x hx)
    have hBackground0 : 0 ≤ Background :=
      (normSq0S_nonneg (I := I) (g₁ t) x 2 _).trans (hBackground x hx)
    have hBP' : normSq0S (I := I) (g₁ t) x 4
        ((forwardUniquenessTf (I := I) g₁ t - forwardUniquenessSfield (I := I) g₁ g₂ t) x) ≤ BP := by
      rw [forwardUniquenessP_eq]
      exact hBP x hx
    rw [sub_zero]
    exact fluxSlabLe (I := I) g₁ g₂ (forwardUniquenessTf (I := I) g₂)
      (fun z => forwardUniquenessTf (I := I) g₁ z - forwardUniquenessSfield (I := I) g₁ g₂ z)
      t x hB₂0 hBP0 hBackground0 (hBR2 x hx) hBP' (hBackground x hx)
  · intro x hx
    have hz : covDiv0SField (I := I) (g₁ t)
        (0 : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 5) = 0 := by
      simpa only [sub_self] using covDiv0SField_sub (I := I) (g₁ t)
        (0 : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 5) 0
    simpa [hz] using forward_uniqueness_remainder_norm_sq_le (I := I) g₁ g₂ t x
      hΛ0 (hΛ x hx) hCe (hEquiv x hx) (hBH x hx) (hBR1 x hx) (hBR2 x hx)
      (hBP x hx) (hBRic21 x hx) (hB5 x hx) (hB6 x hx) (hBP1 x hx) (hBP2 x hx)
      (hBR2g2 x hx) (hBRic2g2 x hx) (hB6g2 x hx) (hBackground x hx)

theorem forward_uniqueness_corrected_cutoff_energy_deriv_le
    (g₁ g₂ : ℝ → SmoothRiemannianMetric I M)
    (χ : C^∞⟮I, M; ℝ⟯) (hχ : HasCompactSupport (χ : M → ℝ))
    {a b : ℝ}
    (hjoint₁ : ∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (I := I) (g₁ p.1) α p.2 i j)
        (Ico a b ×ˢ (trivializationAt E (TangentSpace I) α).baseSet))
    (hjoint₂ : ∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (I := I) (g₂ p.1) α p.2 i j)
        (Ico a b ×ˢ (trivializationAt E (TangentSpace I) α).baseSet))
    (hpde₁ : ∀ t ∈ Ico a b, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivWithinAt (fun s => (g₁ s).inner x v w)
        ((-2 : ℝ) * ricciTensor (I := I) (g₁ t) x v w) (Ici a) t)
    (hpde₂ : ∀ t ∈ Ico a b, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivWithinAt (fun s => (g₂ s).inner x v w)
        ((-2 : ℝ) * ricciTensor (I := I) (g₂ t) x v w) (Ici a) t)
    {t : ℝ} (ht : t ∈ Ioo a b)
    {Λ Ce BH BR1 BR2 BP BRic21 B5 B6 BR2g2 BRic2g2 B6g2 Background : ℝ}
    (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ x ∈ tsupport (χ : M → ℝ), ∀ v : TangentSpace I x, (g₁ t).inner x v v ≤ Λ * (g₂ t).inner x v v)
    (hCe : 1 ≤ Ce)
    (hEquiv : ∀ x ∈ tsupport (χ : M → ℝ), ∀ v : TangentSpace I x,
      Ce⁻¹ * (g₁ t).inner x v v ≤ (g₂ t).inner x v v ∧
        (g₂ t).inner x v v ≤ Ce * (g₁ t).inner x v v)
    (hBH : ∀ x ∈ tsupport (χ : M → ℝ), metricDiffSq (I := I) (g₁ t) (g₂ t) x ≤ BH)
    (hBR1 : ∀ x ∈ tsupport (χ : M → ℝ), normSq0S (I := I) (g₁ t) x 4 (metricRm04At (I := I) (g₁ t) x) ≤ BR1)
    (hBR2 : ∀ x ∈ tsupport (χ : M → ℝ), normSq0S (I := I) (g₁ t) x 4 (metricRm04At (I := I) (g₂ t) x) ≤ BR2)
    (hBP : ∀ x ∈ tsupport (χ : M → ℝ), normSq0S (I := I) (g₁ t) x 4
      (CovariantDerivative.riemannCurvature04At (I := I) (g₁ t)
        (metricCov (I := I) (g₂ t)) (metricCov_smooth (I := I) (g₂ t)) x) ≤ BP)
    (hBRic21 : ∀ x ∈ tsupport (χ : M → ℝ), normSq0S (I := I) (g₁ t) x 2 (metricRicciAt (I := I) (g₂ t) x) ≤ BRic21)
    (hB5 : ∀ x ∈ tsupport (χ : M → ℝ), normSq0S (I := I) (g₁ t) x 5
      (metricNabla0S (I := I) (g₂ t)
        (CovariantDerivative.rm04Section (I := I) (g₂ t)
          (metricCov (I := I) (g₂ t)) (metricCov_smooth (I := I) (g₂ t))) x) ≤ B5)
    (hB6 : ∀ x ∈ tsupport (χ : M → ℝ), normSq0S (I := I) (g₁ t) x 6
      (metricNabla0S (I := I) (g₂ t) (metricNabla0S (I := I) (g₂ t)
        (CovariantDerivative.rm04Section (I := I) (g₂ t)
          (metricCov (I := I) (g₂ t)) (metricCov_smooth (I := I) (g₂ t)))) x) ≤ B6)
    (hBR2g2 : ∀ x ∈ tsupport (χ : M → ℝ), normSq0S (I := I) (g₂ t) x 4 (metricRm04At (I := I) (g₂ t) x) ≤ BR2g2)
    (hBRic2g2 : ∀ x ∈ tsupport (χ : M → ℝ), normSq0S (I := I) (g₂ t) x 2 (metricRicciAt (I := I) (g₂ t) x) ≤ BRic2g2)
    (hB6g2 : ∀ x ∈ tsupport (χ : M → ℝ), normSq0S (I := I) (g₂ t) x 6
      (metricNabla0S (I := I) (g₂ t) (metricNabla0S (I := I) (g₂ t)
        (CovariantDerivative.rm04Section (I := I) (g₂ t)
          (metricCov (I := I) (g₂ t)) (metricCov_smooth (I := I) (g₂ t)))) x) ≤ B6g2)
    (hBackground : ∀ x ∈ tsupport (χ : M → ℝ), normSq0S (I := I) (g₁ t) x 2 (metricTensorField (I := I) (g₂ t) x) ≤ Background)
    {Λric B₁ η ε δ : ℝ} (hη : 0 < η) (hε : 0 < ε) (hδ : 0 < δ)
    (hΛric : ∀ x ∈ tsupport (χ : M → ℝ),
      normSq0S (I := I) (g₁ t) x 2 (metricRicciAt (I := I) (g₁ t) x) ≤ Λric)
    (hB₁ : ∀ x ∈ tsupport (χ : M → ℝ), normSq0S (I := I) (g₁ t) x 3
      (metricNabla0S (I := I) (g₂ t)
        (CovariantDerivative.ricciSection (I := I) (metricCov (I := I) (g₂ t))
          (metricCov_smooth (I := I) (g₂ t))) x) ≤ B₁) :
    let n : Real := Module.finrank Real E
    let KQ : Real :=
      16 * (4 * n ^ 14 * (2 + 2 * n ^ 6 * BP) * (BR1 + BR2) +
        2 * (6 * n ^ 18 * Λ ^ 2 + 4 * n ^ 22 * Λ ^ 4 * BH) * BR2 ^ 2)
    let KD : Real := 32 * n ^ 6 * (n ^ 4 * BR1 + BRic21)
    let KR0 : Real :=
      200 * n ^ 12 * B5 + 8 * n ^ 10 * Λ ^ 2 * B6 + 16 * KQ + 2 * KD
    let BSpeed : Real :=
      8 * n ^ 6 * B6g2 + 512 * n ^ 14 * BR2g2 ^ 2 +
        72 * n ^ 6 * (BRic2g2 * BR2g2)
    let KG : Real := 8 * n ^ 10 * BP + 2 * Ce ^ 6 * n ^ 6 * BSpeed
    let C_rem : Real := 2 * KR0 + 2 * KG
    let KA : ℝ := 2 * (200 * (n ^ 6 + 1))
    let C_A := max (8 * Λric + KA * ((1 + Λ) ^ 2 * (B₁ + BRic21))) KA
    let C_R := (4 * n ^ 6 + 6 * n ^ 8 + 8 * n ^ 10) * Real.sqrt Λric
    let C_rest := C_R + 4 * n ^ 4 + 1 + δ * C_A + δ⁻¹ + Real.sqrt (n * Λric)
    let C_U := 32 * n ^ 5 * BR2 + 8 * n ^ 10 * (BP * Background)
    let C_V := 4 * n ^ 15 * Ce ^ 7 * (Ce ^ 5 * B5) +
      (16 * n ^ 18 * Ce ^ 8 + 32 * n ^ 19 * Ce ^ 6) * BR2g2 * BH
    let S := forwardUniquenessSfield (I := I) g₁ g₂ t
    let A := metricNabla0S (I := I) (g₁ t) S
    let B := fun x => (covGradBundleEquiv (I := I) (M := M) 0 4 x
      ((mvfderiv (I := I) (χ : M → ℝ) x).smulRight
        (unitScalarRSLiftSection (I := I) (M := M) (fun y => S y) x)))
      (unitZeroSec (I := I) (M := M) x)
    let μ := riemannianVolumeMeasure (I := I) (M := M) (g₁ t)
    deriv (fun s => ∫ x, χ x ^ 2 * forwardUniqueDensity (I := I) g₁ g₂ s x
      ∂riemannianMeasureFamily g₁ s) t ≤
      (C_rest + C_rem + 1 + (ε⁻¹ + 2) * (2 * C_U + 2 * C_V)) *
        (∫ x, χ x ^ 2 * forwardUniqueDensity (I := I) g₁ g₂ t x ∂μ) +
      (δ * C_A + 2 * η + ε - 2) *
        (∫ x, χ x ^ 2 * normSq0S (I := I) (g₁ t) x 5 (A x) ∂μ) +
      (2 * η⁻¹ + 2) * (∫ x, normSq0S (I := I) (g₁ t) x 5 (B x) ∂μ) := by
  dsimp only
  refine forward_uniqueness_cutoff_energy_deriv_le_of_flux_remainder_bounds (I := I)
    g₁ g₂ χ hχ hjoint₁ hjoint₂ hpde₁ hpde₂ ht
    (forwardUniquenessReloweringFlux (I := I) g₁ g₂ t) ?_ ?_
    hΛ0 hΛ hBRic21 hη hε hδ hΛric hB₁
  · intro x hx
    have hB5g2 : normSq0S (I := I) (g₂ t) x 5
        (metricNabla0S (I := I) (g₂ t)
          (CovariantDerivative.rm04Section (I := I) (g₂ t)
            (metricCov (I := I) (g₂ t)) (metricCov_smooth (I := I) (g₂ t))) x) ≤ Ce ^ 5 * B5 :=
      (normSq0S_upper_le_of_equiv (I := I) (g₁ t) (g₂ t) x 5 hCe (hEquiv x hx) _).trans
        (mul_le_mul_of_nonneg_left (hB5 x hx) (pow_nonneg (zero_le_one.trans hCe) 5))
    exact forward_uniqueness_corrected_flux_norm_sq_le (I := I) g₁ g₂ t x hCe (hEquiv x hx)
      (hBH x hx) (hBR2g2 x hx) hB5g2 (hBR2 x hx) (hBP x hx) (hBackground x hx)
  · intro x hx
    exact forward_uniqueness_algebraic_remainder_norm_sq_le (I := I) g₁ g₂ t x
      hΛ0 (hΛ x hx) hCe (hEquiv x hx) (hBH x hx) (hBR1 x hx) (hBR2 x hx)
      (hBP x hx) (hBRic21 x hx) (hB5 x hx) (hB6 x hx)
      (hBR2g2 x hx) (hBRic2g2 x hx) (hB6g2 x hx)

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Energy/CutoffInequality.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Energy/UniformCutoff.lean ======
section


noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open DifferentialGeometry.TensorMetric
  (metricDiffSq)

open Bundle Manifold MeasureTheory Set DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless] [SigmaCompactSpace M]

theorem exists_uniform_forward_uniqueness_cutoff_energy_bound_on_Ioo
    (nDim : ℕ) {C R₁ R₂ D₁ D₂ : ℝ} (hC : 1 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
      {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
      {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [T2Space M] [I.Boundaryless] [SigmaCompactSpace M],
      Module.finrank ℝ E = nDim →
      ∀ (g₁ g₂ : ℝ → SmoothRiemannianMetric I M)
        {a b : ℝ},
    (∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (I := I) (g₁ p.1) α p.2 i j)
        (Ioo a b ×ˢ (trivializationAt E (TangentSpace I) α).baseSet)) →
    (∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (I := I) (g₂ p.1) α p.2 i j)
        (Ioo a b ×ˢ (trivializationAt E (TangentSpace I) α).baseSet)) →
    (∀ t ∈ Ioo a b, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivWithinAt (fun s => (g₁ s).inner x v w)
        ((-2 : ℝ) * ricciTensor (I := I) (g₁ t) x v w) (Ici a) t) →
    (∀ t ∈ Ioo a b, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivWithinAt (fun s => (g₂ s).inner x v w)
        ((-2 : ℝ) * ricciTensor (I := I) (g₂ t) x v w) (Ici a) t) →
    (∀ t ∈ Ioo a b, ∀ x : M, ∀ v : TangentSpace I x,
      C⁻¹ * (g₁ t).inner x v v ≤ (g₂ t).inner x v v ∧
        (g₂ t).inner x v v ≤ C * (g₁ t).inner x v v) →
    (∀ t ∈ Ioo a b, ∀ x : M,
      normSq0S (I := I) (g₁ t) x 4 (metricRm04At (I := I) (g₁ t) x) ≤ R₁) →
    (∀ t ∈ Ioo a b, ∀ x : M,
      normSq0S (I := I) (g₂ t) x 4 (metricRm04At (I := I) (g₂ t) x) ≤ R₂) →
    (∀ t ∈ Ioo a b, ∀ x : M, normSq0S (I := I) (g₂ t) x 5
      (metricNabla0S (I := I) (g₂ t)
        (CovariantDerivative.rm04Section (I := I) (g₂ t) (metricCov (I := I) (g₂ t))
          (metricCov_smooth (I := I) (g₂ t))) x) ≤ D₁) →
    (∀ t ∈ Ioo a b, ∀ x : M, normSq0S (I := I) (g₂ t) x 6
      (metricNabla0S (I := I) (g₂ t) (metricNabla0S (I := I) (g₂ t)
        (CovariantDerivative.rm04Section (I := I) (g₂ t) (metricCov (I := I) (g₂ t))
          (metricCov_smooth (I := I) (g₂ t)))) x) ≤ D₂) →
      ∀ (χ : C^∞⟮I, M; ℝ⟯), HasCompactSupport (χ : M → ℝ) →
      ∀ t ∈ Ioo a b,
      let S := forwardUniquenessSfield (I := I) g₁ g₂ t
      let A := metricNabla0S (I := I) (g₁ t) S
      let B := fun x => (covGradBundleEquiv (I := I) (M := M) 0 4 x
        ((mvfderiv (I := I) (χ : M → ℝ) x).smulRight
          (unitScalarRSLiftSection (I := I) (M := M) (fun y => S y) x)))
        (unitZeroSec (I := I) (M := M) x)
      let μ := riemannianVolumeMeasure (I := I) (M := M) (g₁ t)
      deriv (fun s => ∫ x, χ x ^ 2 * forwardUniqueDensity (I := I) g₁ g₂ s x
        ∂riemannianMeasureFamily g₁ s) t ≤
        K * (∫ x, χ x ^ 2 * forwardUniqueDensity (I := I) g₁ g₂ t x ∂μ) -
        (∫ x, χ x ^ 2 * normSq0S (I := I) (g₁ t) x 5 (A x) ∂μ) +
        10 * (∫ x, normSq0S (I := I) (g₁ t) x 5 (B x) ∂μ) := by
  let n : ℝ := nDim
  let Background : ℝ := C ^ 2 * n
  let BH : ℝ := 2 * n + 2 * Background
  let BR2 : ℝ := C ^ 4 * R₂
  let BP : ℝ := n ^ 7 * C ^ 6 * R₂
  let BRic2 : ℝ := n ^ 4 * R₂
  let BRic21 : ℝ := C ^ 2 * BRic2
  let Λric : ℝ := n ^ 4 * R₁
  let B5 : ℝ := C ^ 5 * D₁
  let B6 : ℝ := C ^ 6 * D₂
  let B₁ : ℝ := C ^ 3 * (n ^ 5 * D₁)
  let KQ : ℝ :=
    16 * (4 * n ^ 14 * (2 + 2 * n ^ 6 * BP) * (R₁ + BR2) +
      2 * (6 * n ^ 18 * C ^ 2 + 4 * n ^ 22 * C ^ 4 * BH) * BR2 ^ 2)
  let KD : ℝ := 32 * n ^ 6 * (n ^ 4 * R₁ + BRic21)
  let KR0 : ℝ := 200 * n ^ 12 * B5 + 8 * n ^ 10 * C ^ 2 * B6 + 16 * KQ + 2 * KD
  let BSpeed : ℝ := 8 * n ^ 6 * D₂ + 512 * n ^ 14 * R₂ ^ 2 + 72 * n ^ 6 * (BRic2 * R₂)
  let KG : ℝ := 8 * n ^ 10 * BP + 2 * C ^ 6 * n ^ 6 * BSpeed
  let C_rem : ℝ := 2 * KR0 + 2 * KG
  let KA : ℝ := 2 * (200 * (n ^ 6 + 1))
  let C_A : ℝ := max (8 * Λric + KA * ((1 + C) ^ 2 * (B₁ + BRic21))) KA
  let C_R : ℝ := (4 * n ^ 6 + 6 * n ^ 8 + 8 * n ^ 10) * Real.sqrt Λric
  let δ : ℝ := (4 * (C_A + 1))⁻¹
  let C_rest : ℝ := C_R + 4 * n ^ 4 + 1 + δ * C_A + δ⁻¹ + Real.sqrt (n * Λric)
  let C_U : ℝ := 32 * n ^ 5 * BR2 + 8 * n ^ 10 * (BP * Background)
  let C_V : ℝ := 4 * n ^ 15 * C ^ 7 * (C ^ 5 * B5) +
    (16 * n ^ 18 * C ^ 8 + 32 * n ^ 19 * C ^ 6) * R₂ * BH
  let K₀ : ℝ := C_rest + C_rem + 1 + ((1 / 4 : ℝ)⁻¹ + 2) * (2 * C_U + 2 * C_V)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hCA : 0 ≤ C_A := (show 0 ≤ KA by dsimp [KA]; positivity).trans (le_max_right _ _)
  have hden : 0 < 4 * (C_A + 1) := by positivity
  have hδ : 0 < δ := inv_pos.mpr hden
  have hδCA : δ * C_A ≤ 1 / 4 := by
    change (4 * (C_A + 1))⁻¹ * C_A ≤ 1 / 4
    rw [mul_comm, ← div_eq_mul_inv]
    apply (div_le_iff₀ hden).mpr
    linarith
  refine ⟨max K₀ 0, le_max_right _ _, ?_⟩
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ hdim
  subst nDim
  intro g₁ g₂ a b hjoint₁ hjoint₂ hpde₁ hpde₂ hEquiv hR₁ hR₂ hD₁ hD₂ χ hχ t ht
  have htime : t ∈ Ioo a b := ht
  have heq (x : M) := hEquiv t htime x
  have hsymm (x : M) := metric_equiv_symm (I := I) (g₁ t) (g₂ t) x hC (heq x)
  have htransfer {s : ℕ} (x : M) (T : Tensor0SSpace s I x) {B : ℝ}
      (hT : normSq0S (I := I) (g₂ t) x s T ≤ B) :
      normSq0S (I := I) (g₁ t) x s T ≤ C ^ s * B :=
    (normSq0S_upper_le_of_equiv (I := I) (g₂ t) (g₁ t) x s hC (hsymm x) T).trans
      (mul_le_mul_of_nonneg_left hT (pow_nonneg hC0 s))
  have hself (g : SmoothRiemannianMetric I M) (x : M) :
      normSq0S (I := I) g x 2 (metricTensorField (I := I) g x) = n := by
    obtain ⟨basis, hON⟩ := exists_orthonormal_basis (I := I) g x
    have hinv := metricInverseInBasis_of_orthonormal (I := I) g basis hON
    have hfield : metricTensorField (I := I) g x = metricTensor0S (I := I) g x := by
      ext v
      rw [metricTensorField_apply, metricTensor0S_apply]
    rw [hfield]
    have hcard := normSq0S_metricTensor0S_eq_card (I := I) g basis _ hinv
    rw [Fintype.card_fin, show Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E from rfl] at hcard
    exact hcard
  have hBackground (x : M) : normSq0S (I := I) (g₁ t) x 2
      (metricTensorField (I := I) (g₂ t) x) ≤ Background :=
    htransfer x _ (hself (g₂ t) x).le
  have hBH (x : M) : metricDiffSq (I := I) (g₁ t) (g₂ t) x ≤ BH := by
    have h := _root_.DifferentialGeometry.Tensor0SBundle.normSq0S_sub_le (I := I) (g₁ t) x 2
      (metricTensorField (I := I) (g₁ t) x) (metricTensorField (I := I) (g₂ t) x)
    rw [hself] at h
    change normSq0S (I := I) (g₁ t) x 2
      (metricTensorField (I := I) (g₁ t) x - metricTensorField (I := I) (g₂ t) x) ≤ BH
    calc
      _ ≤ 2 * n + 2 * normSq0S (I := I) (g₁ t) x 2
          (metricTensorField (I := I) (g₂ t) x) := h
      _ ≤ 2 * n + 2 * Background :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (hBackground x) (by norm_num : (0 : ℝ) ≤ 2))
  have hBP (x : M) : normSq0S (I := I) (g₁ t) x 4
      (CovariantDerivative.riemannCurvature04At (I := I) (g₁ t) (metricCov (I := I) (g₂ t))
        (metricCov_smooth (I := I) (g₂ t)) x) ≤ BP :=
    (norm_sq_cross_curvature_le (I := I) (g₁ t) (g₂ t) x hC (heq x)).trans
      (mul_le_mul_of_nonneg_left (hR₂ t htime x) (by positivity))
  have hRic₁ (x : M) : normSq0S (I := I) (g₁ t) x 2 (metricRicciAt (I := I) (g₁ t) x) ≤ Λric :=
    (ricciSq_le_rm04 (I := I) (g₁ t) (g₁ t) x).trans
      (mul_le_mul_of_nonneg_left (hR₁ t htime x) (pow_nonneg hn 4))
  have hRic₂ (x : M) : normSq0S (I := I) (g₂ t) x 2 (metricRicciAt (I := I) (g₂ t) x) ≤ BRic2 :=
    (ricciSq_le_rm04 (I := I) (g₂ t) (g₂ t) x).trans
      (mul_le_mul_of_nonneg_left (hR₂ t htime x) (pow_nonneg hn 4))
  have hD_Ric (x : M) : normSq0S (I := I) (g₂ t) x 3
      (metricNabla0S (I := I) (g₂ t)
        (CovariantDerivative.ricciSection (I := I) (metricCov (I := I) (g₂ t))
          (metricCov_smooth (I := I) (g₂ t))) x) ≤ n ^ 5 * D₁ := by
    let : CompleteSpace E := FiniteDimensional.complete ℝ E
    have hRic : metricRicci (g₂ t) =
        DifferentialGeometry.Tensor.RSTensor.metricTraceCovariantFourField (g₂ t) (metricRm04 (g₂ t)) := by
      simpa only [metricRicci, metricRm04, metricCov] using
        levi_civita_ricci_section_eq_riemann_trace (I := I) (g₂ t)
    have h := iterRic_normSq_le (g₂ t) (metricRm04 (g₂ t)) 1 x
    rw [← hRic] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hD₁ t htime x) (pow_nonneg hn 5))
  let a₀ : ℝ := (a + t) / 2
  have haa₀ : a < a₀ := by dsimp only [a₀]; linarith [ht.1]
  have ha₀t : a₀ < t := by dsimp only [a₀]; linarith [ht.1]
  have hsub : Ico a₀ b ⊆ Ioo a b := fun s hs => ⟨haa₀.trans_le hs.1, hs.2⟩
  have hpde₁' : ∀ s ∈ Ico a₀ b, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivWithinAt (fun r => (g₁ r).inner x v w)
        ((-2 : ℝ) * ricciTensor (I := I) (g₁ s) x v w) (Ici a₀) s :=
    fun s hs x v w => (hpde₁ s (hsub hs) x v w).mono fun r hr => haa₀.le.trans hr
  have hpde₂' : ∀ s ∈ Ico a₀ b, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivWithinAt (fun r => (g₂ r).inner x v w)
        ((-2 : ℝ) * ricciTensor (I := I) (g₂ s) x v w) (Ici a₀) s :=
    fun s hs x v w => (hpde₂ s (hsub hs) x v w).mono fun r hr => haa₀.le.trans hr
  have henergy := forward_uniqueness_corrected_cutoff_energy_deriv_le (I := I)
    g₁ g₂ χ hχ
    (fun α i j => (hjoint₁ α i j).mono (Set.prod_mono hsub Subset.rfl))
    (fun α i j => (hjoint₂ α i j).mono (Set.prod_mono hsub Subset.rfl))
    hpde₁' hpde₂' ⟨ha₀t, ht.2⟩ hC0
    (fun x _ v => (hsymm x v).2) hC (fun x _ => heq x)
    (fun x _ => hBH x) (fun x _ => hR₁ t htime x)
    (fun x _ => htransfer x _ (hR₂ t htime x))
    (fun x _ => hBP x) (fun x _ => htransfer x _ (hRic₂ x))
    (fun x _ => htransfer x _ (hD₁ t htime x))
    (fun x _ => htransfer x _ (hD₂ t htime x))
    (fun x _ => hR₂ t htime x) (fun x _ => hRic₂ x) (fun x _ => hD₂ t htime x)
    (fun x _ => hBackground x) (η := 1 / 4) (ε := 1 / 4) (δ := δ)
    (by norm_num) (by norm_num) hδ (fun x _ => hRic₁ x)
    (fun x _ => htransfer x _ (hD_Ric x))
  let S := forwardUniquenessSfield (I := I) g₁ g₂ t
  let A := metricNabla0S (I := I) (g₁ t) S
  let B := fun x => (covGradBundleEquiv (I := I) (M := M) 0 4 x
    ((mvfderiv (I := I) (χ : M → ℝ) x).smulRight
      (unitScalarRSLiftSection (I := I) (M := M) (fun y => S y) x)))
    (unitZeroSec (I := I) (M := M) x)
  let μ := riemannianVolumeMeasure (I := I) (M := M) (g₁ t)
  let energy : ℝ := ∫ x, χ x ^ 2 * forwardUniqueDensity (I := I) g₁ g₂ t x ∂μ
  let dissipation : ℝ := ∫ x, χ x ^ 2 * normSq0S (I := I) (g₁ t) x 5 (A x) ∂μ
  let boundary : ℝ := ∫ x, normSq0S (I := I) (g₁ t) x 5 (B x) ∂μ
  have henergy0 : 0 ≤ energy := integral_nonneg fun x =>
    mul_nonneg (sq_nonneg (χ x)) (density_nonneg (I := I) g₁ g₂ t x)
  have hdissipation0 : 0 ≤ dissipation := integral_nonneg fun x =>
    mul_nonneg (sq_nonneg (χ x)) (normSq0S_nonneg (I := I) (g₁ t) x 5 (A x))
  change deriv (fun s => ∫ x, χ x ^ 2 * forwardUniqueDensity (I := I) g₁ g₂ s x
      ∂riemannianMeasureFamily g₁ s) t ≤
    K₀ * energy + (δ * C_A + 2 * (1 / 4) + 1 / 4 - 2) * dissipation +
      (2 * (1 / 4 : ℝ)⁻¹ + 2) * boundary at henergy
  change deriv (fun s => ∫ x, χ x ^ 2 * forwardUniqueDensity (I := I) g₁ g₂ s x
      ∂riemannianMeasureFamily g₁ s) t ≤ max K₀ 0 * energy - dissipation + 10 * boundary
  have hcoef : δ * C_A + 2 * (1 / 4) + 1 / 4 - 2 ≤ (-1 : ℝ) := by linarith
  have hdiss := mul_le_mul_of_nonneg_right hcoef hdissipation0
  have hK := mul_le_mul_of_nonneg_right (le_max_left K₀ 0) henergy0
  norm_num only [one_div, inv_inv] at henergy
  linarith only [henergy, hdiss, hK]

theorem forward_uniqueness_cutoff_energy_uniform_bound_on_Ioo
    (g₁ g₂ : ℝ → SmoothRiemannianMetric I M)
    {a b : ℝ}
    (hjoint₁ : ∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (I := I) (g₁ p.1) α p.2 i j)
        (Ioo a b ×ˢ (trivializationAt E (TangentSpace I) α).baseSet))
    (hjoint₂ : ∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (I := I) (g₂ p.1) α p.2 i j)
        (Ioo a b ×ˢ (trivializationAt E (TangentSpace I) α).baseSet))
    (hpde₁ : ∀ t ∈ Ioo a b, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivWithinAt (fun s => (g₁ s).inner x v w)
        ((-2 : ℝ) * ricciTensor (I := I) (g₁ t) x v w) (Ici a) t)
    (hpde₂ : ∀ t ∈ Ioo a b, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivWithinAt (fun s => (g₂ s).inner x v w)
        ((-2 : ℝ) * ricciTensor (I := I) (g₂ t) x v w) (Ici a) t)
    {C R₁ R₂ D₁ D₂ : ℝ} (hC : 1 ≤ C)
    (hEquiv : ∀ t ∈ Ioo a b, ∀ x : M, ∀ v : TangentSpace I x,
      C⁻¹ * (g₁ t).inner x v v ≤ (g₂ t).inner x v v ∧
        (g₂ t).inner x v v ≤ C * (g₁ t).inner x v v)
    (hR₁ : ∀ t ∈ Ioo a b, ∀ x : M,
      normSq0S (I := I) (g₁ t) x 4 (metricRm04At (I := I) (g₁ t) x) ≤ R₁)
    (hR₂ : ∀ t ∈ Ioo a b, ∀ x : M,
      normSq0S (I := I) (g₂ t) x 4 (metricRm04At (I := I) (g₂ t) x) ≤ R₂)
    (hD₁ : ∀ t ∈ Ioo a b, ∀ x : M, normSq0S (I := I) (g₂ t) x 5
      (metricNabla0S (I := I) (g₂ t)
        (CovariantDerivative.rm04Section (I := I) (g₂ t) (metricCov (I := I) (g₂ t))
          (metricCov_smooth (I := I) (g₂ t))) x) ≤ D₁)
    (hD₂ : ∀ t ∈ Ioo a b, ∀ x : M, normSq0S (I := I) (g₂ t) x 6
      (metricNabla0S (I := I) (g₂ t) (metricNabla0S (I := I) (g₂ t)
        (CovariantDerivative.rm04Section (I := I) (g₂ t) (metricCov (I := I) (g₂ t))
          (metricCov_smooth (I := I) (g₂ t)))) x) ≤ D₂) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (χ : C^∞⟮I, M; ℝ⟯), HasCompactSupport (χ : M → ℝ) →
      ∀ t ∈ Ioo a b,
      let S := forwardUniquenessSfield (I := I) g₁ g₂ t
      let A := metricNabla0S (I := I) (g₁ t) S
      let B := fun x => (covGradBundleEquiv (I := I) (M := M) 0 4 x
        ((mvfderiv (I := I) (χ : M → ℝ) x).smulRight
          (unitScalarRSLiftSection (I := I) (M := M) (fun y => S y) x)))
        (unitZeroSec (I := I) (M := M) x)
      let μ := riemannianVolumeMeasure (I := I) (M := M) (g₁ t)
      deriv (fun s => ∫ x, χ x ^ 2 * forwardUniqueDensity (I := I) g₁ g₂ s x
        ∂riemannianMeasureFamily g₁ s) t ≤
        K * (∫ x, χ x ^ 2 * forwardUniqueDensity (I := I) g₁ g₂ t x ∂μ) -
        (∫ x, χ x ^ 2 * normSq0S (I := I) (g₁ t) x 5 (A x) ∂μ) +
        10 * (∫ x, normSq0S (I := I) (g₁ t) x 5 (B x) ∂μ) := by
  obtain ⟨K, hK, hbound⟩ :=
    exists_uniform_forward_uniqueness_cutoff_energy_bound_on_Ioo (Module.finrank ℝ E)
      (R₁ := R₁) (R₂ := R₂) (D₁ := D₁) (D₂ := D₂) hC
  exact ⟨K, hK, hbound rfl g₁ g₂ hjoint₁ hjoint₂ hpde₁ hpde₂ hEquiv hR₁ hR₂ hD₁ hD₂⟩

theorem forward_uniqueness_cutoff_energy_uniform_bound
    (g₁ g₂ : ℝ → SmoothRiemannianMetric I M)
    {a b : ℝ}
    (hjoint₁ : ∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (I := I) (g₁ p.1) α p.2 i j)
        (Ico a b ×ˢ (trivializationAt E (TangentSpace I) α).baseSet))
    (hjoint₂ : ∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (I := I) (g₂ p.1) α p.2 i j)
        (Ico a b ×ˢ (trivializationAt E (TangentSpace I) α).baseSet))
    (hpde₁ : ∀ t ∈ Ico a b, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivWithinAt (fun s => (g₁ s).inner x v w)
        ((-2 : ℝ) * ricciTensor (I := I) (g₁ t) x v w) (Ici a) t)
    (hpde₂ : ∀ t ∈ Ico a b, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivWithinAt (fun s => (g₂ s).inner x v w)
        ((-2 : ℝ) * ricciTensor (I := I) (g₂ t) x v w) (Ici a) t)
    {C R₁ R₂ D₁ D₂ : ℝ} (hC : 1 ≤ C)
    (hEquiv : ∀ t ∈ Ico a b, ∀ x : M, ∀ v : TangentSpace I x,
      C⁻¹ * (g₁ t).inner x v v ≤ (g₂ t).inner x v v ∧
        (g₂ t).inner x v v ≤ C * (g₁ t).inner x v v)
    (hR₁ : ∀ t ∈ Ico a b, ∀ x : M,
      normSq0S (I := I) (g₁ t) x 4 (metricRm04At (I := I) (g₁ t) x) ≤ R₁)
    (hR₂ : ∀ t ∈ Ico a b, ∀ x : M,
      normSq0S (I := I) (g₂ t) x 4 (metricRm04At (I := I) (g₂ t) x) ≤ R₂)
    (hD₁ : ∀ t ∈ Ico a b, ∀ x : M, normSq0S (I := I) (g₂ t) x 5
      (metricNabla0S (I := I) (g₂ t)
        (CovariantDerivative.rm04Section (I := I) (g₂ t) (metricCov (I := I) (g₂ t))
          (metricCov_smooth (I := I) (g₂ t))) x) ≤ D₁)
    (hD₂ : ∀ t ∈ Ico a b, ∀ x : M, normSq0S (I := I) (g₂ t) x 6
      (metricNabla0S (I := I) (g₂ t) (metricNabla0S (I := I) (g₂ t)
        (CovariantDerivative.rm04Section (I := I) (g₂ t) (metricCov (I := I) (g₂ t))
          (metricCov_smooth (I := I) (g₂ t)))) x) ≤ D₂) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (χ : C^∞⟮I, M; ℝ⟯), HasCompactSupport (χ : M → ℝ) →
      ∀ t ∈ Ioo a b,
      let S := forwardUniquenessSfield (I := I) g₁ g₂ t
      let A := metricNabla0S (I := I) (g₁ t) S
      let B := fun x => (covGradBundleEquiv (I := I) (M := M) 0 4 x
        ((mvfderiv (I := I) (χ : M → ℝ) x).smulRight
          (unitScalarRSLiftSection (I := I) (M := M) (fun y => S y) x)))
        (unitZeroSec (I := I) (M := M) x)
      let μ := riemannianVolumeMeasure (I := I) (M := M) (g₁ t)
      deriv (fun s => ∫ x, χ x ^ 2 * forwardUniqueDensity (I := I) g₁ g₂ s x
        ∂riemannianMeasureFamily g₁ s) t ≤
        K * (∫ x, χ x ^ 2 * forwardUniqueDensity (I := I) g₁ g₂ t x ∂μ) -
        (∫ x, χ x ^ 2 * normSq0S (I := I) (g₁ t) x 5 (A x) ∂μ) +
        10 * (∫ x, normSq0S (I := I) (g₁ t) x 5 (B x) ∂μ) := by
  exact forward_uniqueness_cutoff_energy_uniform_bound_on_Ioo g₁ g₂
    (fun α i j => (hjoint₁ α i j).mono (Set.prod_mono Ioo_subset_Ico_self Subset.rfl))
    (fun α i j => (hjoint₂ α i j).mono (Set.prod_mono Ioo_subset_Ico_self Subset.rfl))
    (fun t ht => hpde₁ t (Ioo_subset_Ico_self ht))
    (fun t ht => hpde₂ t (Ioo_subset_Ico_self ht)) hC
    (fun t ht => hEquiv t (Ioo_subset_Ico_self ht))
    (fun t ht => hR₁ t (Ioo_subset_Ico_self ht))
    (fun t ht => hR₂ t (Ioo_subset_Ico_self ht))
    (fun t ht => hD₁ t (Ioo_subset_Ico_self ht))
    (fun t ht => hD₂ t (Ioo_subset_Ico_self ht))

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Energy/UniformCutoff.lean ======
