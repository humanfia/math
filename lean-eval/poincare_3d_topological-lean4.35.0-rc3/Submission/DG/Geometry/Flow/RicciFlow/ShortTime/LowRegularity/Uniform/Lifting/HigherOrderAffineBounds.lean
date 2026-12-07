-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Lifting/LowerScaleSecondOrderFibreBounds.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Lifting/LowerScaleSecondOrderAffineBounds.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Lifting/LowerScaleGalerkinAffineBounds.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Lifting/HigherOrderAffineBounds.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Coefficients.RicciTopOrderBounds
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Coefficients.DeviationSecondOrderBounds
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Energy.RemainderLadder
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Background.Forcing.GalerkinTerms
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Background.Energy.HigherOrder
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Solution.FourthOrderDissipationLimit

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Lifting/LowerScaleSecondOrderFibreBounds.lean ======
section


set_option autoImplicit false

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set Filter Topology DifferentialGeometry.Tensor0SBundle ContinuousLinearMap
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq riemannianFiberNormSq_add_le)
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

theorem secondOrderCoefficient_fibre_bound_uniform
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ ρ K : ℝ, 0 < ρ ∧ 0 ≤ K ∧
      ∀ {δ : ℝ} (hδ_le : δ ≤ 1 / 3) (hδ0 : 0 ≤ δ)
        {R : ℝ}, 0 ≤ R → R ≤ ρ →
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        (∀ a : ℕ, a ≤ 3 →
          MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
        ∀ (T : SmoothCcTensor g 0 2)
          (hT : ∀ (x : M) (u v : TangentSpace I x),
            ccTensorBilin (I := I) g T x u v =
              ccTensorBilin (I := I) g T x v u)
          (hδ : gFibreOpBound (I := I) (M := M) g
              (ccTensorBilinSymm (I := I) g T) δ)
            (hδZ : gFibreOpBound (I := I) (M := M) g
              (ccTensorBilinSymm (I := I) g
                (0 : SmoothCcTensor g 0 2)) δ),
            ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ R →
          ∀ x : M,
            riemannianFiberNormSq (I := I) (M := M) g 4 2 x
                ((lowerScaleActionCoefficients (I := I) (M := M) g gBase T
                  (lt_of_le_of_lt hδ_le (by norm_num)) hδ hδZ).secondOrderCoefficient.toSection x) ≤
              (K * (δ / (1 - δ) ^ 2 + R)) ^ 2 := by
  classical
  obtain ⟨Ktop, hKtop, htop⟩ :=
    RicciDeTurckLowOrder.exists_topOrderKernel_path_riemannianFiberNormSq_le (I := I) (M := M)
  obtain ⟨ρ, Cdev, hρ, hCdev, hdev⟩ :=
    phi_dev_h2_uniform (I := I) (M := M) hDim gBase hΛ
  let K : ℝ := 2 * (Ktop + Cdev)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨ρ, K, hρ, hK, ?_⟩
  intro δ hδ_le hδ0 R hR0 hRρ g hEq hjet T hT hδ hδZ hT2 x
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le (by norm_num)
  let Φ := rhsDecompositionTop (I := I) (M := M) g T hδ hδZ
  let Ψ := RicciDeTurckLowOrder.ricciDeTurckSelfTopOrderCoefficient (I := I) (M := M) g T hδ hδZ
  let C := deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g
  have hSI : Set.uIcc (0 : ℝ) 1 ⊆
      metricPerturbationPathDomain (δ := δ) (δ' := δ) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt
  have hΦ := rhsDecompositionTop_joint (I := I) (M := M) g T hδ_lt hδ hδZ
  have hΨ := RicciDeTurckLowOrder.selfTop_joint (I := I) (M := M) g T hδ hδZ
  have hC := covariantJetJoint_const (I := I) (M := M) g (δ := δ) (δ' := δ) C
  have hKern := covariantJetJoint_sub (I := I) (M := M) g _ _
    (covariantJetJoint_add (I := I) (M := M) g _ _ hΦ hΨ) hC
  rw [RicciDeTurckLowOrder.secondOrderCoefficient_eq (I := I) (M := M) g gBase T hδ_lt hδ hδZ]
  apply path_add_sub_cap (I := I) (M := M) g 4 hSI Φ Ψ C
    hΦ hΨ hKern x (K * (δ / (1 - δ) ^ 2 + R))
    (mul_nonneg hK (add_nonneg (div_nonneg hδ0 (sq_nonneg _)) hR0))
  intro s hs
  let gm := metricPerturbationPath (I := I) g T 0 hδ hδZ s
  let Dtop : SmoothCcTensor g 4 2 :=
    lieDecomposition2 (I := I) (M := M) g T hδ hδZ s +
      (-2 * s : ℝ) • RicciDeTurckLowOrder.ricciConnectionDifferenceTopOrderCoefficient (I := I) (M := M) g gm T
  let Ddev : SmoothCcTensor g 4 2 :=
    deTurckMetricPrincipalDefectTotal (I := I) (M := M) g gm -
      deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g
  let r : ℝ := δ / (1 - δ) ^ 2
  let A : ℝ := Ktop * r
  let B : ℝ := Cdev * R
  let S : ℝ := (Ktop + Cdev) * (r + R)
  have hr : 0 ≤ r := div_nonneg hδ0 (sq_nonneg _)
  have hA : 0 ≤ A := mul_nonneg hKtop hr
  have hB : 0 ≤ B := mul_nonneg hCdev hR0
  have hS : 0 ≤ S := mul_nonneg (add_nonneg hKtop hCdev) (add_nonneg hr hR0)
  have htopS : riemannianFiberNormSq (I := I) (M := M) g 4 2 x
      (Dtop.toSection x) ≤ A ^ 2 := by
    simpa only [Dtop, gm, A, r] using
      htop g T hT hδ_le hδ0 hδ hδZ hs x
  have hzero : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
      (0 : SmoothCcTensor g 0 2)‖ ≤ R := by
    rw [show (0 : SmoothCcTensor g 0 2) =
        (0 : ℝ) • (0 : SmoothCcTensor g 0 2) by simp,
      ccTensorToHs_smul, zero_smul, norm_zero]
    exact hR0
  have hdevS : riemannianFiberNormSq (I := I) (M := M) g 4 2 x
      (Ddev.toSection x) ≤ B ^ 2 := by
    simpa only [Ddev, gm, B] using
      (hdev g hEq hjet T (0 : SmoothCcTensor g 0 2)
        hδ_lt hδ hδ_lt hδZ hR0 hRρ hT2 hzero hs.1 hs.2).1 x
  have hadd := riemannianFiberNormSq_add_le (I := I) (M := M) g 4 2 x
    (Dtop.toSection x) (Ddev.toSection x)
  have hsplit : Φ s + Ψ s - C = Dtop + Ddev := by
    rw [RicciDeTurckLowOrder.topKernel_eq (I := I) (M := M) g T hδ hδZ s]
    dsimp only [Dtop, Ddev, gm]
    module
  rw [hsplit]
  have hAS : A + B ≤ S := by
    dsimp only [A, B, S]
    nlinarith [mul_nonneg hKtop hR0, mul_nonneg hCdev hr]
  have hsq : (A + B) ^ 2 ≤ S ^ 2 :=
    pow_le_pow_left₀ (add_nonneg hA hB) hAS 2
  have hbound : 2 * A ^ 2 + 2 * B ^ 2 ≤ (2 * S) ^ 2 := by
    nlinarith [sq_nonneg (A - B), sq_nonneg S]
  have hraw : riemannianFiberNormSq (I := I) (M := M) g 4 2 x
      ((Dtop + Ddev).toSection x) ≤ 2 * A ^ 2 + 2 * B ^ 2 := by
    simp only [SmoothCcTensor.toSection_add, ContMDiffSection.coe_add, Pi.add_apply] at hadd ⊢
    linarith
  calc
    riemannianFiberNormSq (I := I) (M := M) g 4 2 x
        ((Dtop + Ddev).toSection x) ≤ 2 * A ^ 2 + 2 * B ^ 2 := hraw
    _ ≤ (2 * S) ^ 2 := hbound
    _ = (K * (δ / (1 - δ) ^ 2 + R)) ^ 2 := by
      simp only [K, S, r]
      ring

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Lifting/LowerScaleSecondOrderFibreBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Lifting/LowerScaleSecondOrderAffineBounds.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter Topology DifferentialGeometry.Tensor0SBundle ContinuousLinearMap
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq)
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

theorem secondOrderAction_ladder_affine_uniform
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ ρ K : ℝ, 0 < ρ ∧ 0 ≤ K ∧
      ∀ {δ : ℝ} (hδ_le : δ ≤ 1 / 3) (hδ0 : 0 ≤ δ)
        {R : ℝ}, 0 ≤ R → R ≤ ρ →
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        (∀ a : ℕ, a ≤ 3 →
          MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
        ∃ Clower : ℕ → ℝ, (∀ m, 0 ≤ Clower m) ∧
          ∀ (T : SmoothCcTensor g 0 2)
            (hT : ∀ (x : M) (u v : TangentSpace I x),
              ccTensorBilin (I := I) g T x u v =
                ccTensorBilin (I := I) g T x v u)
            (hδ : gFibreOpBound (I := I) (M := M) g
              (ccTensorBilinSymm (I := I) g T) δ)
            (hδZ : gFibreOpBound (I := I) (M := M) g
              (ccTensorBilinSymm (I := I) g
                (0 : SmoothCcTensor g 0 2)) δ)
            (hT2 : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ R)
            (m : ℕ),
              ‖smoothCcToTensorHs (I := I) (M := M) g (m : ℝ)
                  ((lowerScaleActionCoefficients (I := I) (M := M) g gBase T
                    (lt_of_le_of_lt hδ_le (by norm_num)) hδ hδZ).secondOrderAction
                      (I := I) (M := M) T)‖ ≤
                K * (δ / (1 - δ) ^ 2 + R) *
                    ‖smoothCcToTensorHs (I := I) (M := M) g ((m : ℝ) + 2) T‖ +
                  Clower m *
                    (1 + ‖smoothCcToTensorHs (I := I) (M := M) g (5 : ℝ) T‖) *
                    ‖smoothCcToTensorHs (I := I) (M := M) g ((m : ℝ) + 1) T‖ := by
  classical
  obtain ⟨ρ, K, hρ, hK, hcap⟩ :=
    secondOrderCoefficient_fibre_bound_uniform (I := I) (M := M) hDim gBase hΛ
  refine ⟨ρ, K, hρ, hK, ?_⟩
  intro δ hδ_le hδ0 R hR0 hRρ g hEq hjet
  obtain ⟨Kc, hKc_nn, htower⟩ := secondOrderCoefficient_jet_tower_quadratic (I := I) (M := M) g gBase
  have hε : 0 ≤ K * (δ / (1 - δ) ^ 2 + R) :=
    mul_nonneg hK (add_nonneg (div_nonneg hδ0 (sq_nonneg _)) hR0)
  obtain ⟨Cop, hCop, hop⟩ :=
    operatorFieldApplication_cap_hs_affine_le (I := I) (M := M) g 3 (by omega)
      (K * (δ / (1 - δ) ^ 2 + R)) hε Kc hKc_nn
  refine ⟨Cop, hCop, ?_⟩
  intro T hT hδ hδZ hT2 m
  let A := lowerScaleActionCoefficients (I := I) (M := M) g gBase T
    (lt_of_le_of_lt hδ_le (by norm_num)) hδ hδZ
  have hball : ‖smoothCcToTensorHs (I := I) (M := M) g (((3 : ℕ) : ℝ) + 2) T‖ ≤
      ‖smoothCcToTensorHs (I := I) (M := M) g (5 : ℝ) T‖ :=
    le_of_eq (smoothCcToTensorHs_norm_order_congr (I := I) (M := M) g
      (by push_cast; norm_num) T)
  have hc2pt : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 4 2 x (A.secondOrderCoefficient.toSection x) ≤
        (K * (δ / (1 - δ) ^ 2 + R)) ^ 2 := by
    simpa only [A] using
      hcap hδ_le hδ0 hR0 hRρ g hEq hjet T hT hδ hδZ hT2
  have hc2jet : ∀ i : ℕ,
      ‖iteratedCovGrad (I := I) g 4 2 i A.secondOrderCoefficient‖ ^ 2 ≤
        Kc i * (1 + ∑ j ∈ Finset.range (i + 2),
          ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) := by
    simpa only [A] using htower T hT hδ0 hδ_le hδ hδZ
  have hshape : A.secondOrderAction (I := I) (M := M) T =
      operatorFieldApply (I := I) (M := M) g (2 + 2) 2 A.secondOrderCoefficient
        (iteratedCovGrad (I := I) g 0 2 2 T) := rfl
  change ‖smoothCcToTensorHs (I := I) (M := M) g (m : ℝ)
      (A.secondOrderAction (I := I) (M := M) T)‖ ≤ _
  rw [hshape]
  exact le_trans (hop (norm_nonneg _) A.secondOrderCoefficient T hball hc2pt hc2jet m) (le_of_eq (by ring))

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Lifting/LowerScaleSecondOrderAffineBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Lifting/LowerScaleGalerkinAffineBounds.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter Topology DifferentialGeometry.Tensor0SBundle ContinuousLinearMap
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral hiding TensorEigenIdx
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

theorem exists_uniform_galerkin_action_all_order_affine_bound
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ ρ K : ℝ, 0 < ρ ∧ 0 ≤ K ∧
      ∀ {δ : ℝ} (hδ_le : δ ≤ 1 / 3) (hδ0 : 0 ≤ δ)
        {R : ℝ} (hR0 : 0 ≤ R) (hRρ : R ≤ ρ)
        (g : SmoothRiemannianMetric I M)
        (hEq : MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ)
        (hjet : ∀ a : ℕ, a ≤ 3 →
          MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ)
        (hreal : ∀ T : SmoothCcTensor g 0 2,
          ‖smoothCcToTensorHs (I := I) (M := M) g
              (((1 : ℕ) : ℝ) + 1) T‖ ≤ R →
            gFibreOpBound (I := I) (M := M) g
              (ccTensorBilinSymm (I := I) g T) δ),
        ∃ Ca2 : ℕ → ℝ, ∃ Ca1 : ℝ → ℕ → ℝ,
          (∀ m, 0 ≤ Ca2 m) ∧ (∀ R4 m, 0 ≤ Ca1 R4 m) ∧
          ∀ (F : Finset (TensorEigenIdx (I := I) (M := M) g 0 2))
            (c : TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ)
            {R4 : ℝ},
            Real.sqrt (∑ i ∈ F,
              tensorSobolevWeight (I := I) (M := M) i 4 * (c i) ^ 2) ≤ R4 →
            ∀ m : ℕ,
              Real.sqrt (∑ i ∈ F,
                tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
                  ((galerkinActionVectorBackground (I := I) (M := M) g gBase hR0
                    (lt_of_le_of_lt hδ_le (by norm_num))
                    hreal F c).coeff i) ^ 2) ≤
                K * (δ / (1 - δ) ^ 2 + R) *
                    Real.sqrt (∑ i ∈ F,
                      tensorSobolevWeight (I := I) (M := M) i ((m : ℝ) + 2) *
                        (c i) ^ 2) +
                  (Ca1 R4 m + Ca2 m *
                      (1 + Real.sqrt (∑ i ∈ F,
                        tensorSobolevWeight (I := I) (M := M) i 5 * (c i) ^ 2))) *
                    Real.sqrt (∑ i ∈ F,
                      tensorSobolevWeight (I := I) (M := M) i ((m : ℝ) + 1) *
                        (c i) ^ 2) := by
  classical
  obtain ⟨ρ, K, hρ, hK, ha2⟩ :=
    secondOrderAction_ladder_affine_uniform (I := I) (M := M) hDim gBase hΛ
  refine ⟨ρ, K, hρ, hK, ?_⟩
  intro δ hδ_le hδ0 R hR0 hRρ g hEq hjet hreal
  obtain ⟨Ca2, hCa2, ha2g⟩ := ha2 hδ_le hδ0 hR0 hRρ g hEq hjet
  obtain ⟨Ca1, hCa1, ha1g⟩ := firstOrderAction_ladder_quadratic_background (I := I) (M := M) hDim g gBase
  refine ⟨Ca2, Ca1, hCa2, hCa1, ?_⟩
  intro F c R4 hE4 m
  let T : SmoothCcTensor g 0 2 :=
    ccTensor02Symm (I := I) (M := M) g (galerkinCoreRep (I := I) (M := M) g R F c)
  have hT : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g T x u v =
        ccTensorBilin (I := I) g T x v u := by
    dsimp only [T]
    exact smoothCcTensorBilinForm_ccTensor02Symm_symm (I := I) (M := M) g _
  have hδg : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ := by
    dsimp only [T]
    exact galerkinRepFib (I := I) (M := M) g hR0 hreal F c
  have hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) δ :=
    zeroMetricPerturbation_fibre_bound (I := I) (M := M) g hR0 hreal
  have hT2 : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ R := by
    rw [norm_ccHs_eq_smoothHs]
    calc
      ‖smoothCcToTensorHs (I := I) (M := M) g 2 T‖ =
          ‖smoothCcToTensorHs (I := I) (M := M) g
            (((1 : ℕ) : ℝ) + 1) T‖ :=
        smoothCcToTensorHs_norm_order_congr (I := I) (M := M) g (by norm_num) T
      _ ≤ R := by
        simpa only [T] using symm_h2_of_state (I := I) (M := M) g
          (galerkinCoreRep (I := I) (M := M) g R F c)
          (galerkinCoreRep_ball (I := I) (M := M) g hR0 F c)
  have hT4 : ‖smoothCcToTensorHs (I := I) (M := M) g (4 : ℝ) T‖ ≤ R4 := by
    exact (galerkinRepHs_le (I := I) (M := M) g 4 hR0 F c).trans hE4
  have hT5 : ‖smoothCcToTensorHs (I := I) (M := M) g (5 : ℝ) T‖ ≤
      Real.sqrt (∑ i ∈ F,
        tensorSobolevWeight (I := I) (M := M) i 5 * (c i) ^ 2) :=
    galerkinRepHs_le (I := I) (M := M) g 5 hR0 F c
  have h2 := ha2g T hT hδg hδZ hT2 m
  have h1 := ha1g hδ0 hδ_le T hT hδg hδZ hT4 m
  have htop := galerkinRepHs_le (I := I) (M := M) g ((m : ℝ) + 2) hR0 F c
  have hmid := galerkinRepHs_le (I := I) (M := M) g ((m : ℝ) + 1) hR0 F c
  let A := lowerScaleActionCoefficients (I := I) (M := M) g gBase T
    (lt_of_le_of_lt hδ_le (by norm_num)) hδg hδZ
  have harms : ‖smoothCcToTensorHs (I := I) (M := M) g (m : ℝ)
      (A.secondOrderAction (I := I) (M := M) T + A.firstOrderAction (I := I) (M := M) T)‖ ≤
      K * (δ / (1 - δ) ^ 2 + R) *
          Real.sqrt (∑ i ∈ F,
            tensorSobolevWeight (I := I) (M := M) i ((m : ℝ) + 2) * (c i) ^ 2) +
        (Ca1 R4 m + Ca2 m *
            (1 + Real.sqrt (∑ i ∈ F,
              tensorSobolevWeight (I := I) (M := M) i 5 * (c i) ^ 2))) *
          Real.sqrt (∑ i ∈ F,
            tensorSobolevWeight (I := I) (M := M) i ((m : ℝ) + 1) *
              (c i) ^ 2) := by
    have htri := norm_add_le
      (smoothCcToTensorHs (I := I) (M := M) g (m : ℝ)
        (A.secondOrderAction (I := I) (M := M) T))
      (smoothCcToTensorHs (I := I) (M := M) g (m : ℝ)
        (A.firstOrderAction (I := I) (M := M) T))
    rw [← smoothCcToTensorHs_add] at htri
    dsimp only [A] at htri h2 h1
    have h2' := h2.trans (add_le_add
      (mul_le_mul_of_nonneg_left htop
        (mul_nonneg hK (add_nonneg (div_nonneg hδ0 (sq_nonneg _)) hR0)))
      (mul_le_mul_of_nonneg_left hmid
        (mul_nonneg (hCa2 m) (by positivity))))
    have h1' := h1.trans (mul_le_mul_of_nonneg_left hmid (hCa1 R4 m))
    have h5mul : Ca2 m * (1 + ‖smoothCcToTensorHs (I := I) (M := M) g 5 T‖) ≤
        Ca2 m * (1 + Real.sqrt (∑ i ∈ F,
          tensorSobolevWeight (I := I) (M := M) i 5 * (c i) ^ 2)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hT5) (hCa2 m)
    have h5mid := mul_le_mul_of_nonneg_right h5mul
      (Real.sqrt_nonneg (∑ i ∈ F,
        tensorSobolevWeight (I := I) (M := M) i ((m : ℝ) + 1) * (c i) ^ 2))
    have hlower :
        Ca2 m * (1 + ‖smoothCcToTensorHs (I := I) (M := M) g 5 T‖) *
            Real.sqrt (∑ i ∈ F,
              tensorSobolevWeight (I := I) (M := M) i ((m : ℝ) + 1) * (c i) ^ 2) +
          Ca1 R4 m * Real.sqrt (∑ i ∈ F,
            tensorSobolevWeight (I := I) (M := M) i ((m : ℝ) + 1) * (c i) ^ 2) ≤
        (Ca1 R4 m + Ca2 m * (1 + Real.sqrt (∑ i ∈ F,
          tensorSobolevWeight (I := I) (M := M) i 5 * (c i) ^ 2))) *
            Real.sqrt (∑ i ∈ F,
              tensorSobolevWeight (I := I) (M := M) i ((m : ℝ) + 1) *
                (c i) ^ 2) := by
      calc
        _ ≤ Ca2 m * (1 + Real.sqrt (∑ i ∈ F,
              tensorSobolevWeight (I := I) (M := M) i 5 * (c i) ^ 2)) *
                Real.sqrt (∑ i ∈ F,
                  tensorSobolevWeight (I := I) (M := M) i ((m : ℝ) + 1) *
                    (c i) ^ 2) +
              Ca1 R4 m * Real.sqrt (∑ i ∈ F,
                tensorSobolevWeight (I := I) (M := M) i ((m : ℝ) + 1) *
                  (c i) ^ 2) := add_le_add h5mid le_rfl
        _ = _ := by ring
    linarith [htri, h2', h1', hlower]
  have hmass := cc_partial_le_norm (I := I) (M := M) g 2 (m : ℝ)
    (A.secondOrderAction (I := I) (M := M) T + A.firstOrderAction (I := I) (M := M) T) F
  have hpartial :
      Real.sqrt (∑ i ∈ F, tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
          ((smoothCcToTensorHs (I := I) (M := M) g (m : ℝ)
            (A.secondOrderAction (I := I) (M := M) T +
              A.firstOrderAction (I := I) (M := M) T)).coeff i) ^ 2) ≤
        ‖smoothCcToTensorHs (I := I) (M := M) g (m : ℝ)
          (A.secondOrderAction (I := I) (M := M) T +
            A.firstOrderAction (I := I) (M := M) T)‖ := by
    exact (Real.sqrt_le_sqrt hmass).trans
      (le_of_eq (Real.sqrt_sq (norm_nonneg _)))
  have hgal (i : TensorEigenIdx (I := I) (M := M) g 0 2) :
      (galerkinActionVectorBackground (I := I) (M := M) g gBase hR0
          (lt_of_le_of_lt hδ_le (by norm_num)) hreal F c).coeff i =
        (smoothCcToTensorHs (I := I) (M := M) g (m : ℝ)
          (A.secondOrderAction (I := I) (M := M) T +
            A.firstOrderAction (I := I) (M := M) T)).coeff i := by
    simp only [galerkinActionVectorBackground, smoothCcToTensorHs_coeff, A, T]
  simp_rw [hgal]
  exact hpartial.trans harms

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Lifting/LowerScaleGalerkinAffineBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Lifting/HigherOrderAffineBounds.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral hiding TensorEigenIdx
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Parabolic (zero_mem_lowerState)
open DifferentialGeometry.Analysis.Spectral
  (eigenIdxFinset galerkinEnergy galerkinEnergy_continuousOn galerkinEnergy_nonneg)

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

theorem exists_uniform_higher_order_affine_bounds_at_background
    (g gBase : SmoothRiemannianMetric I M)
    (K : LowRegularityBoundParameters)
    {T Rcap : ℝ} {hT : 0 < T} {hT1 : T ≤ 1}
    (u : MaximalRegularitySolutionSpace (I := I) (M := M) (g := g) (r := 0) (s := 2)
      ((1 : ℕ) : ℝ) T)
    (gforce : timeL2
      (TensorHs (I := I) (M := M) g 0 2 ((1 : ℕ) : ℝ)) T)
    (hsol : IsBackgroundLowRegularitySolutionAt (I := I) (M := M) g gBase K hT hT1
      u gforce Rcap)
    {fseq : ℕ → timeL2
      (TensorHs (I := I) (M := M) g 0 2 ((1 : ℕ) : ℝ)) T}
    (hUcont : ∀ N, ∀ i ∈ eigenIdxFinset (I := I) (M := M) g N,
      ContinuousOn
        (fun t => galerkinSolutionMode (I := I) (M := M) g fseq N t i)
        (Set.Icc (0 : ℝ) T))
    (hUderiv : ∀ N, ∀ t ∈ Set.Ico (0 : ℝ) T,
      ∀ i ∈ eigenIdxFinset (I := I) (M := M) g N,
      HasDerivWithinAt
        (fun s => galerkinSolutionMode (I := I) (M := M) g fseq N s i)
        (-(TensorEigenIdx.lambda (I := I) (M := M) i) *
            galerkinSolutionMode (I := I) (M := M) g fseq N t i +
          galerkinTameForce (I := I) (M := M) g 1
            (lowRegularityStateRadius_pos K.top_nonneg K.slope_nonneg K.outer_pos K.realize_pos).le
            (boundedDeTurckRemainderOnLowerState (I := I) (M := M) g gBase K.threshold_lt K.top_nonneg K.slope_nonneg
              K.outer_pos K.realize_pos hsol.metric_realization)
            (eigenIdxFinset (I := I) (M := M) g N)
            (galerkinSolutionMode (I := I) (M := M) g fseq N t) i)
        (Set.Ici t) t)
    (hUinit : ∀ N i, galerkinSolutionMode (I := I) (M := M) g fseq N 0 i = 0)
    {Φ4 Φ5 Karm : ℝ} {Ca2 : ℕ → ℝ} {Ca1 : ℝ → ℕ → ℝ}
    (hE4 : ∀ N : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T,
      galerkinEnergy (I := I) (M := M)
        (eigenIdxFinset (I := I) (M := M) g N)
        (galerkinSolutionMode (I := I) (M := M) g fseq N) 4 t ≤ Φ4)
    (hE5 : ∀ N : ℕ, ∫ t,
      galerkinEnergy (I := I) (M := M)
        (eigenIdxFinset (I := I) (M := M) g N)
        (galerkinSolutionMode (I := I) (M := M) g fseq N) 5 t
        ∂(timeMeasure T) ≤ Φ5)
    (hKarm : 0 ≤ Karm)
    (hmass : ∀
      (F : Finset (TensorEigenIdx (I := I) (M := M) g 0 2))
      (c : TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ)
      {R4 : ℝ},
      Real.sqrt (∑ i ∈ F,
        tensorSobolevWeight (I := I) (M := M) i 4 * (c i) ^ 2) ≤ R4 →
      ∀ m : ℕ,
        Real.sqrt (∑ i ∈ F,
          tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
            ((galerkinActionVectorBackground (I := I) (M := M) g gBase
              (lowRegularityStateRadius_pos K.top_nonneg K.slope_nonneg K.outer_pos K.realize_pos).le
              K.threshold_lt
              (lowRegularityMetricRealization (I := I) (M := M) g
                (Ctop := K.top) (B1 := K.slope) (ρ := K.outer)
                K.realize_pos.le hsol.metric_realization) F c).coeff i) ^ 2) ≤
          Karm * (K.threshold / (1 - K.threshold) ^ 2 +
              lowRegularityStateRadius K.top K.slope K.outer K.realize) *
            Real.sqrt (∑ i ∈ F,
              tensorSobolevWeight (I := I) (M := M) i ((m : ℝ) + 2) *
                (c i) ^ 2) +
          (Ca1 R4 m + Ca2 m *
              (1 + Real.sqrt (∑ i ∈ F,
                tensorSobolevWeight (I := I) (M := M) i 5 * (c i) ^ 2))) *
            Real.sqrt (∑ i ∈ F,
              tensorSobolevWeight (I := I) (M := M) i ((m : ℝ) + 1) *
                (c i) ^ 2))
    (habs : Karm * (K.threshold / (1 - K.threshold) ^ 2 +
      lowRegularityStateRadius K.top K.slope K.outer K.realize) < 1 / 4) :
    ∀ k : ℕ, ∃ Φ : ℝ, ∀ N : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T,
      galerkinEnergy (I := I) (M := M)
        (eigenIdxFinset (I := I) (M := M) g N)
        (galerkinSolutionMode (I := I) (M := M) g fseq N)
        (5 + (k : ℝ)) t ≤ Φ := by
  classical
  let U : ℕ → ℝ → TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ :=
    galerkinSolutionMode (I := I) (M := M) g fseq
  let R4 : ℝ := Real.sqrt (max Φ4 0)
  have hE4cap : ∀ N : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T,
      Real.sqrt (galerkinEnergy (I := I) (M := M)
        (eigenIdxFinset (I := I) (M := M) g N) (U N) 4 t) ≤ R4 := by
    intro N t ht
    dsimp only [R4, U]
    exact Real.sqrt_le_sqrt ((hE4 N t ht).trans (le_max_left _ _))
  let EE5 : ℕ → ℝ → ℝ := fun N => Set.IccExtend hT.le
    (fun p : Set.Icc (0 : ℝ) T => galerkinEnergy (I := I) (M := M)
      (eigenIdxFinset (I := I) (M := M) g N) (U N) 5 p.1)
  have hEE5c : ∀ N, Continuous (EE5 N) := by
    intro N
    exact Continuous.Icc_extend'
      (galerkinEnergy_continuousOn (I := I) (M := M)
        (eigenIdxFinset (I := I) (M := M) g N) (U N) 5
        (by simpa only [U] using hUcont N)).domRestrict
  have hEE5nn : ∀ N, ∀ s : ℝ, 0 ≤ EE5 N s := fun N s =>
    galerkinEnergy_nonneg (I := I) (M := M) _ _ _ _
  have hEE5eq : ∀ N, ∀ s ∈ Set.Icc (0 : ℝ) T,
      EE5 N s = galerkinEnergy (I := I) (M := M)
        (eigenIdxFinset (I := I) (M := M) g N) (U N) 5 s :=
    fun N s hs => Set.IccExtend_of_mem hT.le _ hs
  let P5 : ℕ → ℝ → ℝ := fun N t => ∫ s in (0 : ℝ)..t, EE5 N s
  have hP5Has : ∀ N, ∀ t : ℝ, HasDerivAt (P5 N) (EE5 N t) t := by
    intro N t
    exact intervalIntegral.integral_hasDerivAt_right
      ((hEE5c N).intervalIntegrable 0 t)
      (hEE5c N).aestronglyMeasurable.stronglyMeasurableAtFilter
      (hEE5c N).continuousAt
  have hP50 : ∀ N, P5 N 0 = 0 := fun N => intervalIntegral.integral_same
  have hP5nn : ∀ N, ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ P5 N t := by
    intro N t ht
    exact intervalIntegral.integral_nonneg ht.1 (fun s _ => hEE5nn N s)
  have hP5cont : ∀ N, ContinuousOn (P5 N) (Set.Icc (0 : ℝ) T) := by
    intro N
    exact (continuous_iff_continuousAt.2
      (fun t => (hP5Has N t).continuousAt)).continuousOn
  have hP5deriv : ∀ N, ∀ t ∈ Set.Ico (0 : ℝ) T,
      HasDerivWithinAt (P5 N)
        (galerkinEnergy (I := I) (M := M)
          (eigenIdxFinset (I := I) (M := M) g N) (U N) 5 t)
        (Set.Ici t) t := by
    intro N t ht
    have h := hP5Has N t
    rw [hEE5eq N t ⟨ht.1, ht.2.le⟩] at h
    exact h.hasDerivWithinAt
  have hP5bd : ∀ N, ∀ t ∈ Set.Icc (0 : ℝ) T, P5 N t ≤ Φ5 := by
    intro N t ht
    have hTint : ∫ s in (0 : ℝ)..T, EE5 N s = ∫ s,
        galerkinEnergy (I := I) (M := M)
          (eigenIdxFinset (I := I) (M := M) g N) (U N) 5 s
          ∂(timeMeasure T) := by
      rw [intervalIntegral.integral_congr
        (g := fun s => galerkinEnergy (I := I) (M := M)
          (eigenIdxFinset (I := I) (M := M) g N) (U N) 5 s)
        (by rw [Set.uIcc_of_le hT.le]; exact fun s hs => hEE5eq N s hs),
        intervalIntegral.integral_of_le hT.le, timeMeasure,
        MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hsplit : P5 N t + ∫ s in t..T, EE5 N s = ∫ s in (0 : ℝ)..T, EE5 N s :=
      intervalIntegral.integral_add_adjacent_intervals
        ((hEE5c N).intervalIntegrable 0 t) ((hEE5c N).intervalIntegrable t T)
    have hrest : 0 ≤ ∫ s in t..T, EE5 N s :=
      intervalIntegral.integral_nonneg ht.2 (fun s _ => hEE5nn N s)
    have hfin := hE5 N
    rw [← hTint] at hfin
    linarith
  have hRpos : 0 < lowRegularityStateRadius K.top K.slope K.outer K.realize :=
    lowRegularityStateRadius_pos K.top_nonneg K.slope_nonneg K.outer_pos K.realize_pos
  let hrealR := lowRegularityMetricRealization (I := I) (M := M) g
    (Ctop := K.top) (B1 := K.slope) (ρ := K.outer) K.realize_pos.le hsol.metric_realization
  obtain ⟨Cseed, hCseed, hseed⟩ := exists_zero_state_deTurck_remainder_spectral_bound (I := I) (M := M) g gBase
    hRpos K.threshold_lt hrealR hsol.smoothCore_continuous
  let α : ℝ := Karm * (K.threshold / (1 - K.threshold) ^ 2 +
    lowRegularityStateRadius K.top K.slope K.outer K.realize)
  have hα : 0 ≤ α := by
    dsimp only [α]
    exact mul_nonneg hKarm (add_nonneg
      (div_nonneg hsol.threshold_nonneg (sq_nonneg _)) hRpos.le)
  intro k
  let m : ℕ := 4 + k
  let A : ℝ := Ca1 R4 m
  let B : ℝ := Ca2 m
  let Cmid : ℝ := 2 * A ^ 2
  let Crid : ℝ := 4 * B ^ 2
  have hCmid : 0 ≤ Cmid := mul_nonneg (by norm_num) (sq_nonneg A)
  have hCrid : 0 ≤ Crid := mul_nonneg (by norm_num) (sq_nonneg B)
  have hclosure : ∀ N : ℕ, ∀ t ∈ Set.Ico (0 : ℝ) T,
      2 * ∑ i ∈ eigenIdxFinset (I := I) (M := M) g N,
          tensorSobolevWeight (I := I) (M := M) i (5 + (k : ℝ)) *
            (U N t i * galerkinTameForce (I := I) (M := M) g 1 hRpos.le
              (boundedDeTurckRemainderOnLowerState (I := I) (M := M) g gBase K.threshold_lt K.top_nonneg K.slope_nonneg
                K.outer_pos K.realize_pos hsol.metric_realization)
              (eigenIdxFinset (I := I) (M := M) g N) (U N t) i) ≤
        (2 * α + 1) * galerkinEnergy (I := I) (M := M)
            (eigenIdxFinset (I := I) (M := M) g N) (U N)
            (5 + (k : ℝ) + 1) t +
          (Cmid + Crid * (1 + galerkinEnergy (I := I) (M := M)
              (eigenIdxFinset (I := I) (M := M) g N) (U N) 5 t)) *
            galerkinEnergy (I := I) (M := M)
              (eigenIdxFinset (I := I) (M := M) g N) (U N)
              (5 + (k : ℝ)) t +
          2 * Cseed (5 + k) * Real.sqrt (galerkinEnergy (I := I) (M := M)
            (eigenIdxFinset (I := I) (M := M) g N) (U N)
            (5 + (k : ℝ)) t) + 0 := by
    intro N t ht
    let F := eigenIdxFinset (I := I) (M := M) g N
    let arm := galerkinActionVectorBackground (I := I) (M := M) g gBase hRpos.le K.threshold_lt hrealR F (U N t)
    let seed := boundedDeTurckRemainderOnLowerState (I := I) (M := M) g gBase K.threshold_lt K.top_nonneg K.slope_nonneg
      K.outer_pos K.realize_pos hsol.metric_realization
      ⟨0, zero_mem_lowerState (I := I) (M := M) g 1 hRpos.le⟩
    let force := galerkinTameForce (I := I) (M := M) g 1 hRpos.le
      (boundedDeTurckRemainderOnLowerState (I := I) (M := M) g gBase K.threshold_lt K.top_nonneg K.slope_nonneg
        K.outer_pos K.realize_pos hsol.metric_realization) F (U N t)
    have hsplit : ∀ i ∈ F, force i = arm.coeff i + seed.coeff i := by
      intro i hi
      dsimp only [force, arm, seed]
      rw [galerkinForceTermBackground (I := I) (M := M) g gBase K.threshold_lt hsol.threshold_nonneg hsol.threshold_le_third
        K.top_nonneg K.slope_nonneg K.outer_pos K.realize_pos hsol.metric_realization hsol.smoothCore_continuous F (U N t) i,
        ite_eq_left hi]
      simp only [galerkinActionVectorBackground]
      module
    have hstatRaw := hseed (5 + k) F
    have hstat : ∑ i ∈ F,
        tensorSobolevWeight (I := I) (M := M) i (5 + (k : ℝ)) *
          (seed.coeff i) ^ 2 ≤ Cseed (5 + k) ^ 2 := by
      simpa only [seed, boundedDeTurckRemainderOnLowerState, Nat.cast_add,
        Nat.cast_ofNat] using hstatRaw
    let E5 : ℝ := galerkinEnergy (I := I) (M := M) F (U N) 5 t
    let q : ℝ := Real.sqrt E5
    let β : ℝ := A + B * (1 + q)
    have hE5nn : 0 ≤ E5 := galerkinEnergy_nonneg (I := I) (M := M) _ _ _ _
    have hq0 : 0 ≤ q := Real.sqrt_nonneg _
    have hq2 : q ^ 2 = E5 := Real.sq_sqrt hE5nn
    have hqbound : (1 + q) ^ 2 ≤ 2 * (1 + E5) := by
      nlinarith [sq_nonneg (q - 1)]
    have hβ : β ^ 2 ≤ Cmid + Crid * (1 + E5) := by
      have hy : (B * (1 + q)) ^ 2 ≤ B ^ 2 * (2 * (1 + E5)) := by
        nlinarith [mul_le_mul_of_nonneg_left hqbound (sq_nonneg B)]
      dsimp only [β, Cmid, Crid]
      nlinarith [sq_nonneg (A - B * (1 + q))]
    have hladder :
        Real.sqrt (∑ i ∈ F,
          tensorSobolevWeight (I := I) (M := M) i ((5 + (k : ℝ)) - 1) *
            (arm.coeff i) ^ 2) ≤
          α * Real.sqrt (∑ i ∈ F,
            tensorSobolevWeight (I := I) (M := M) i ((5 + (k : ℝ)) + 1) *
              (U N t i) ^ 2) +
          β * Real.sqrt (∑ i ∈ F,
            tensorSobolevWeight (I := I) (M := M) i (5 + (k : ℝ)) *
              (U N t i) ^ 2) := by
      have haction :
          galerkinActionVectorBackground (I := I) (M := M) g gBase
              (lowRegularityStateRadius_pos K.top_nonneg K.slope_nonneg
                K.outer_pos K.realize_pos).le K.threshold_lt
              (lowRegularityMetricRealization (I := I) (M := M) g
                (Ctop := K.top) (B1 := K.slope) (ρ := K.outer)
                K.realize_pos.le hsol.metric_realization) F (U N t) = arm := by
        rfl
      rw [← haction]
      have hm := hmass F (U N t) (hE4cap N t (Set.Ico_subset_Icc_self ht)) m
      dsimp only [α, β, A, B, E5, q, m, F] at hm ⊢
      rw [show (5 + (k : ℝ)) - 1 = ((4 + k : ℕ) : ℝ) by push_cast; ring,
        show (5 + (k : ℝ)) + 1 = ((4 + k : ℕ) : ℝ) + 2 by push_cast; ring,
        show (5 + (k : ℝ)) = ((4 + k : ℕ) : ℝ) + 1 by push_cast; ring]
      exact hm
    have hres := two_mul_sum_ladder_le (I := I) (M := M) F (5 + (k : ℝ))
      (U N t) (fun i => arm.coeff i) (fun i => seed.coeff i) force
      (hCseed (5 + k)) (by norm_num : (0 : ℝ) < 1) hsplit hladder hstat
    have hE : 0 ≤ galerkinEnergy (I := I) (M := M) F (U N) (5 + (k : ℝ)) t :=
      galerkinEnergy_nonneg (I := I) (M := M) _ _ _ _
    have hβmul := mul_le_mul_of_nonneg_right hβ hE
    dsimp only [F, force] at hres ⊢
    dsimp only [E5] at hβmul
    unfold galerkinEnergy at hβmul ⊢
    norm_num only [div_one] at hres
    exact hres.trans (by linarith)
  have hinit : ∀ N, galerkinEnergy (I := I) (M := M)
      (eigenIdxFinset (I := I) (M := M) g N) (U N) (5 + (k : ℝ)) 0 ≤ 0 := by
    intro N
    unfold galerkinEnergy
    have hz : ∑ i ∈ eigenIdxFinset (I := I) (M := M) g N,
        tensorSobolevWeight (I := I) (M := M) i (5 + (k : ℝ)) *
          U N 0 i ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      dsimp only [U]
      rw [hUinit N i]
      ring
    rw [hz]
  refine galerkin_rider_bound_at (I := I) (M := M) (g := g)
    (r := 0) (s₀ := 2) (U := U)
    (Fseq := fun N t => galerkinTameForce (I := I) (M := M) g 1 hRpos.le
      (boundedDeTurckRemainderOnLowerState (I := I) (M := M) g gBase K.threshold_lt K.top_nonneg K.slope_nonneg
        K.outer_pos K.realize_pos hsol.metric_realization)
      (eigenIdxFinset (I := I) (M := M) g N) (U N t))
    (sseq := fun N => eigenIdxFinset (I := I) (M := M) g N)
    (T := T) (σ := 5 + (k : ℝ)) (ρ := 5) (Cδ := 2 * α + 1)
    (Cmid := Cmid) (seed := 2 * Cseed (5 + k)) (B0 := 0) (c₀ := 0)
    (Crid := Crid) (B := Φ5) (P := P5)
    (by dsimp only [α] at habs ⊢; nlinarith) hCmid
    (mul_nonneg (by norm_num) (hCseed (5 + k))) le_rfl hCrid
    hP50 hP5nn hP5cont hP5deriv hP5bd
    (by simpa only [U] using hUcont) (by simpa only [U] using hUderiv)
    hclosure hinit

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Lifting/HigherOrderAffineBounds.lean ======
