-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Parametric/ScalarMultiplication.lean, DifferentialGeometry/Analysis/Spectral/Intrinsic/Garding/Scalar/Potential/Basic.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/ScalarUniform.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/ConjugateHeat/Potential/Basic.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Sobolev.TensorHilbert.OperatorField.Parametric.ScalarSmulJet
import Submission.DG.Analysis.Spectral.Tensor.SobolevScale.Jet.Bounds.IteratedCovariantDerivative
import Submission.DG.Analysis.Spectral.Intrinsic.Garding.MetricLaplacianDifference.Core
import Submission.DG.Analysis.Spectral.Intrinsic.CompactResolvent
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.Defs
import Submission.DG.Analysis.Spectral.Tensor.SobolevScale.Parametric.Application
import Submission.DG.Analysis.Spectral.Tensor.SobolevScale.Embedding.SmoothCompactSupportDense
import Submission.DG.Geometry.Flow.RicciFlow.Solution.Basic
import Submission.DG.Analysis.Parabolic.TimeSobolev.Bochner.L2
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Scalar.JointRegularity

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Parametric/ScalarMultiplication.lean ======
section

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Sobolev
    DifferentialGeometry.Analysis.Spectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

theorem smul_hs_uniform (g : SmoothRiemannianMetric I M)
    (zeta : ℝ → C^∞⟮I, M; ℝ⟯) {S K : Set ℝ}
    (hK : IsCompact K) (hKS : K ⊆ S)
    (hzeta : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : M × ℝ ↦ (zeta p.2 : M → ℝ) p.1)
      ((Set.univ : Set M) ×ˢ S)) :
    ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ t, t ∈ K → ∀ U : SmoothCcTensor g 0 0,
        ‖ccTensorToHs (I := I) (M := M) g 0 (n : ℝ)
            (scalarSmul (I := I) (M := M) g 0 0 (zeta t) U)‖ ≤
          C * ‖ccTensorToHs (I := I) (M := M) g 0 (n : ℝ) U‖ := by
  classical
  obtain ⟨D, hD_nn, hD⟩ :=
    smul_jet_uniform (I := I) (M := M) g zeta hK hKS hzeta
  intro n
  obtain ⟨Cout, hCout_nn, hCout⟩ := hs_le_jet (I := I) (M := M) g 0 n
  obtain ⟨Cin, hCin_nn, hCin⟩ := hsJet_le (I := I) (M := M) g 0 n
  let Dsum : ℝ := ∑ j ∈ Finset.range (n + 1), D j
  have hDsum_nn : 0 ≤ Dsum := by
    exact Finset.sum_nonneg fun j _ ↦ hD_nn j
  refine ⟨Cout * Dsum * Cin, by positivity, ?_⟩
  intro t ht U
  let Jin : ℝ := ∑ j ∈ Finset.range (n + 1),
    ‖iteratedCovGrad (I := I) g 0 0 j U‖
  have hterm (j : ℕ) (hj : j ∈ Finset.range (n + 1)) :
      ‖iteratedCovGrad (I := I) g 0 0 j
          (scalarSmul (I := I) (M := M) g 0 0 (zeta t) U)‖ ≤
        D j * Jin := by
    have hjn : j + 1 ≤ n + 1 :=
      Nat.succ_le_succ (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    have hsmall :
        (∑ l ∈ Finset.range (j + 1),
            ‖iteratedCovGrad (I := I) g 0 0 l U‖) ≤ Jin := by
      change
        (∑ l ∈ Finset.range (j + 1),
            ‖iteratedCovGrad (I := I) g 0 0 l U‖) ≤
          ∑ l ∈ Finset.range (n + 1),
            ‖iteratedCovGrad (I := I) g 0 0 l U‖
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono hjn) (fun l _ _ ↦ norm_nonneg _)
    exact (hD t ht U j).trans
      (mul_le_mul_of_nonneg_left hsmall (hD_nn j))
  have hsum :
      (∑ j ∈ Finset.range (n + 1),
          ‖iteratedCovGrad (I := I) g 0 0 j
            (scalarSmul (I := I) (M := M) g 0 0 (zeta t) U)‖) ≤
        Dsum * Jin := by
    calc
      (∑ j ∈ Finset.range (n + 1),
          ‖iteratedCovGrad (I := I) g 0 0 j
            (scalarSmul (I := I) (M := M) g 0 0 (zeta t) U)‖) ≤
          ∑ j ∈ Finset.range (n + 1), D j * Jin := by
            exact Finset.sum_le_sum fun j hj ↦ hterm j hj
      _ = Dsum * Jin := by simp only [Dsum, Finset.sum_mul]
  have hJin : Jin ≤ Cin * ‖ccTensorToHs (I := I) (M := M) g 0 (n : ℝ) U‖ := by
    simpa only [Jin] using hCin U
  calc
    ‖ccTensorToHs (I := I) (M := M) g 0 (n : ℝ)
        (scalarSmul (I := I) (M := M) g 0 0 (zeta t) U)‖ ≤
        Cout * (∑ j ∈ Finset.range (n + 1),
          ‖iteratedCovGrad (I := I) g 0 0 j
            (scalarSmul (I := I) (M := M) g 0 0 (zeta t) U)‖) :=
      hCout _
    _ ≤ Cout * (Dsum * Jin) :=
      mul_le_mul_of_nonneg_left hsum hCout_nn
    _ ≤ Cout *
        (Dsum * (Cin * ‖ccTensorToHs (I := I) (M := M) g 0 (n : ℝ) U‖)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hJin hDsum_nn) hCout_nn
    _ = (Cout * Dsum * Cin) *
        ‖ccTensorToHs (I := I) (M := M) g 0 (n : ℝ) U‖ := by ring

end Spectral
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Parametric/ScalarMultiplication.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Intrinsic/Garding/Scalar/Potential/Basic.lean ======
section

open DifferentialGeometry.TensorMetric (tensorInnerPointwise tensorInnerPointwise_nonneg tensorInnerPointwise_smul_left tensorInnerPointwise_smul_right)
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete Real E
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

abbrev ScalarH1Core (q : SmoothRiemannianMetric I M) :=
  TensorHs.finiteSupportSubmodule
    (I := I) (M := M) (g := q) (r := 0) (s := 0) 1

private noncomputable def scalarSmulLin
    (q : SmoothRiemannianMetric I M) (ζ : C^∞⟮I, M; Real⟯) :
    SmoothCcTensor q 0 0 →ₗ[Real] SmoothCcTensor q 0 0 where
  toFun := scalarSmul (I := I) (M := M) q 0 0 ζ
  map_add' := by
    intro S T
    apply SmoothCcTensor.ext
    apply ContMDiffSection.ext
    intro x
    change (ζ : M → Real) x • (S.toSection x + T.toSection x) =
      (ζ : M → Real) x • S.toSection x +
        (ζ : M → Real) x • T.toSection x
    exact smul_add _ _ _
  map_smul' := by
    intro c S
    apply SmoothCcTensor.ext
    apply ContMDiffSection.ext
    intro x
    change (ζ : M → Real) x • (c • S.toSection x) =
      c • ((ζ : M → Real) x • S.toSection x)
    rw [smul_smul, smul_smul, mul_comm]

noncomputable def scalarPotSec
    (q : SmoothRiemannianMetric I M) (ζ : C^∞⟮I, M; Real⟯) :
    ScalarH1Core (I := I) (M := M) q →ₗ[Real] SmoothCcTensor q 0 0 :=
  (scalarSmulLin (I := I) (M := M) q ζ).comp
    (finiteReprLin (I := I) (M := M) q 0 0 1)

omit [BoundarylessManifold I M] in
theorem scalarPotSec_apply
    (q : SmoothRiemannianMetric I M) (ζ : C^∞⟮I, M; Real⟯)
    (v : ScalarH1Core (I := I) (M := M) q) (x : M) :
    (scalarPotSec (I := I) (M := M) q ζ v).toSection x =
      (ζ : M → Real) x •
        (tensorHsSmoothRepr (I := I) (M := M) v.1 v.2).toSection x := by
  rfl

noncomputable def scalarPotCore
    (q : SmoothRiemannianMetric I M) (ζ : C^∞⟮I, M; Real⟯) :
    ScalarH1Core (I := I) (M := M) q →ₗ[Real] TensorL2 0 0 q :=
  (SmoothCcTensor.toL2 (g := q) (r := 0) (s := 0)).toLinearMap.comp
    (scalarPotSec (I := I) (M := M) q ζ)

omit [BoundarylessManifold I M] in
theorem scalarPotCore_apply
    (q : SmoothRiemannianMetric I M) (ζ : C^∞⟮I, M; Real⟯)
    (v : ScalarH1Core (I := I) (M := M) q) :
    scalarPotCore (I := I) (M := M) q ζ v =
      SmoothCcTensor.toL2
        (scalarSmul (I := I) (M := M) q 0 0 ζ
          (tensorHsSmoothRepr (I := I) (M := M) v.1 v.2)) := by
  rfl

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
private theorem scalarSmul_norm_le
    (q : SmoothRiemannianMetric I M) (ζ : C^∞⟮I, M; Real⟯)
    {C : Real} (hC : 0 ≤ C) (hζ : ∀ x : M, |(ζ : M → Real) x| ≤ C)
    (S : SmoothCcTensor q 0 0) :
    ‖scalarSmul (I := I) (M := M) q 0 0 ζ S‖ ≤ C * ‖S‖ := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) q
  let base : M → Real := fun x =>
    tensorInnerPointwise (I := I) (M := M) q 0 0 x (S.toFun x) (S.toFun x)
  let weighted : M → Real := fun x =>
    tensorInnerPointwise (I := I) (M := M) q 0 0 x
      ((scalarSmul (I := I) (M := M) q 0 0 ζ S).toFun x)
      ((scalarSmul (I := I) (M := M) q 0 0 ζ S).toFun x)
  have hpoint : ∀ x : M, weighted x ≤ C ^ 2 * base x := by
    intro x
    have hsq : ((ζ : M → Real) x) ^ 2 ≤ C ^ 2 := by
      rw [← sq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) hC).2 (hζ x)
    have hbase : 0 ≤ base x :=
      tensorInnerPointwise_nonneg (I := I) (M := M) q 0 0 x (S.toFun x)
    dsimp only [weighted, base]
    rw [scalarSmul_toFun_apply, tensorInnerPointwise_smul_left,
      tensorInnerPointwise_smul_right]
    nlinarith [mul_le_mul_of_nonneg_right hsq hbase]
  have hweighted : Integrable weighted μ := by
    exact (SmoothCcTensor.memL2_toFun
      (scalarSmul (I := I) (M := M) q 0 0 ζ S)).integrable_inner_self
  have hbase : Integrable base μ := by
    exact (SmoothCcTensor.memL2_toFun S).integrable_inner_self
  have hint : (∫ x, weighted x ∂μ) ≤ ∫ x, C ^ 2 * base x ∂μ :=
    integral_mono_ae hweighted (hbase.const_mul (C ^ 2))
      (Filter.Eventually.of_forall hpoint)
  rw [integral_const_mul] at hint
  have hsq :
      ‖scalarSmul (I := I) (M := M) q 0 0 ζ S‖ ^ 2 ≤
        (C * ‖S‖) ^ 2 := by
    simpa only [SmoothCcTensor.norm_def,
      tensorL2Norm_sq_toFun, tensorL2Inner, weighted, base, μ, mul_pow] using hint
  have hrhs : 0 ≤ C * ‖S‖ := mul_nonneg hC (norm_nonneg S)
  nlinarith [norm_nonneg
    (scalarSmul (I := I) (M := M) q 0 0 ζ S)]

omit [BoundarylessManifold I M] in
private theorem finiteRepr_norm
    (q : SmoothRiemannianMetric I M)
    (v : ScalarH1Core (I := I) (M := M) q) :
    ‖tensorHsSmoothRepr (I := I) (M := M) v.1 v.2‖ ≤ ‖v‖ := by
  rw [← SmoothCcTensor.norm_toL2]
  rw [SmoothCcTensor.toL2_apply,
    tensorHsSmoothRepr_toL2 (I := I) (M := M)
      (show (0 : Real) ≤ 1 by norm_num) v.1 v.2,
    tensorHsToL2_apply]
  exact TensorHs.norm_toL2Fun_ofCompact_le (I := I) (M := M)
    (tensorResolventL2_isCompactOperator (I := I) (M := M) q 0 0)
    (show (0 : Real) ≤ 1 by norm_num) v.1

omit [BoundarylessManifold I M] in
theorem scalarPotCore_norm
    (q : SmoothRiemannianMetric I M) (ζ : C^∞⟮I, M; Real⟯)
    {C : Real} (hC : 0 ≤ C) (hζ : ∀ x : M, |(ζ : M → Real) x| ≤ C)
    (v : ScalarH1Core (I := I) (M := M) q) :
    ‖scalarPotCore (I := I) (M := M) q ζ v‖ ≤ C * ‖v‖ := by
  rw [scalarPotCore_apply, SmoothCcTensor.norm_toL2]
  calc
    _ ≤ C * ‖tensorHsSmoothRepr (I := I) (M := M) v.1 v.2‖ :=
      scalarSmul_norm_le (I := I) (M := M) q ζ hC hζ _
    _ ≤ C * ‖v‖ :=
      mul_le_mul_of_nonneg_left (finiteRepr_norm (I := I) (M := M) q v) hC

omit [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
  [IsManifold I ∞ M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M] in
private theorem exists_pot_bound
    (ζ : C^∞⟮I, M; Real⟯) :
    ∃ C : Real, 0 ≤ C ∧ ∀ x : M, |(ζ : M → Real) x| ≤ C := by
  classical
  have hcont : Continuous (fun x : M => |(ζ : M → Real) x|) :=
    continuous_abs.comp ζ.contMDiff.continuous
  have hcompact := (isCompact_univ (X := M)).image hcont
  obtain ⟨C₀, hC₀⟩ := hcompact.bddAbove
  refine ⟨max C₀ 0, le_max_right _ _, fun x => ?_⟩
  exact (hC₀ ⟨x, Set.mem_univ _, rfl⟩).trans (le_max_left _ _)

noncomputable def scalarPotOp
    (q : SmoothRiemannianMetric I M) (ζ : C^∞⟮I, M; Real⟯) :
    TensorHs (I := I) (M := M) q 0 0 1 →L[Real] TensorL2 0 0 q :=
  (scalarPotCore (I := I) (M := M) q ζ).extendOfNorm
    (ScalarH1Core (I := I) (M := M) q).subtype

omit [BoundarylessManifold I M] in
theorem scalarPotOp_apply_scalarH1Core
    (q : SmoothRiemannianMetric I M) (ζ : C^∞⟮I, M; Real⟯)
    (v : ScalarH1Core (I := I) (M := M) q) :
    scalarPotOp (I := I) (M := M) q ζ v.1 =
      scalarPotCore (I := I) (M := M) q ζ v := by
  obtain ⟨C, hC, hζ⟩ := exists_pot_bound (I := I) (M := M) ζ
  have hdense : DenseRange (ScalarH1Core (I := I) (M := M) q).subtype :=
    (tensorHsFiniteSupportSubmodule_dense
      (I := I) (M := M) (g := q) (r := 0) (s := 0) (σ := 1)).denseRange_val
  apply LinearMap.extendOfNorm_eq hdense
  refine ⟨C, ?_⟩
  intro w
  simpa only [Submodule.coe_subtype, Submodule.norm_coe] using
    scalarPotCore_norm (I := I) (M := M) q ζ hC hζ w

omit [BoundarylessManifold I M] in
theorem scalarPotOp_norm
    (q : SmoothRiemannianMetric I M) (ζ : C^∞⟮I, M; Real⟯)
    {C : Real} (hC : 0 ≤ C) (hζ : ∀ x : M, |(ζ : M → Real) x| ≤ C) :
    ‖scalarPotOp (I := I) (M := M) q ζ‖ ≤ C := by
  have hdense : DenseRange (ScalarH1Core (I := I) (M := M) q).subtype :=
    (tensorHsFiniteSupportSubmodule_dense
      (I := I) (M := M) (g := q) (r := 0) (s := 0) (σ := 1)).denseRange_val
  apply LinearMap.opNorm_extendOfNorm_le hdense hC
  intro w
  simpa only [Submodule.coe_subtype, Submodule.norm_coe] using
    scalarPotCore_norm (I := I) (M := M) q ζ hC hζ w

private noncomputable def scalarL2ToH0
    (q : SmoothRiemannianMetric I M) :
    TensorL2 0 0 q →ₗᵢ[Real] TensorHs (I := I) (M := M) q 0 0 0 :=
  (tensorHsZeroEquivL2 (I := I) (M := M)
    (tensorResolventL2_isCompactOperator
      (I := I) (M := M) q 0 0)).symm.toLinearIsometry

noncomputable def scalarPotH0
    (q : SmoothRiemannianMetric I M) (ζ : C^∞⟮I, M; Real⟯) :
    TensorHs (I := I) (M := M) q 0 0 1 →L[Real]
      TensorHs (I := I) (M := M) q 0 0 0 :=
  (scalarL2ToH0 (I := I) (M := M) q).toContinuousLinearMap.comp
    (scalarPotOp (I := I) (M := M) q ζ)

omit [BoundarylessManifold I M] in
@[simp] theorem scalarPotH0_apply
    (q : SmoothRiemannianMetric I M) (ζ : C^∞⟮I, M; Real⟯)
    (v : TensorHs (I := I) (M := M) q 0 0 1) :
    scalarPotH0 (I := I) (M := M) q ζ v =
      (tensorHsZeroEquivL2 (I := I) (M := M)
        (tensorResolventL2_isCompactOperator
          (I := I) (M := M) q 0 0)).symm
        (scalarPotOp (I := I) (M := M) q ζ v) := rfl

omit [BoundarylessManifold I M] in
theorem scalarPotH0_inner_eq_smoothCore
    (q : SmoothRiemannianMetric I M) (ζ : C^∞⟮I, M; Real⟯)
    (u : TensorHs (I := I) (M := M) q 0 0 1)
    (v : ScalarH1Core (I := I) (M := M) q) :
    inner Real
        (tensorHsZeroEquivL2 (I := I) (M := M)
          (tensorResolventL2_isCompactOperator
            (I := I) (M := M) q 0 0)
          (scalarPotH0 (I := I) (M := M) q ζ u))
        (tensorHsToL2 (I := I) (M := M)
          (tensorResolventL2_isCompactOperator
            (I := I) (M := M) q 0 0)
          (show (0 : Real) ≤ 1 by norm_num) v.1) =
      inner Real
        (tensorHsToL2 (I := I) (M := M)
          (tensorResolventL2_isCompactOperator
            (I := I) (M := M) q 0 0)
          (show (0 : Real) ≤ 1 by norm_num) u)
        (scalarPotCore (I := I) (M := M) q ζ v) := by
  let J := tensorHsZeroEquivL2 (I := I) (M := M)
    (tensorResolventL2_isCompactOperator (I := I) (M := M) q 0 0)
  let inc := tensorHsToL2 (I := I) (M := M)
    (tensorResolventL2_isCompactOperator (I := I) (M := M) q 0 0)
    (show (0 : Real) ≤ 1 by norm_num)
  have hdense :
      DenseRange (ScalarH1Core (I := I) (M := M) q).subtype :=
    (tensorHsFiniteSupportSubmodule_dense
      (I := I) (M := M) (g := q) (r := 0) (s := 0) (σ := 1)).denseRange_val
  change inner Real (J (scalarPotH0 (I := I) (M := M) q ζ u))
      (inc v.1) =
    inner Real (inc u) (scalarPotCore (I := I) (M := M) q ζ v)
  refine hdense.induction_on u (isClosed_eq ?_ ?_) ?_
  · exact ((innerSL Real).flip (inc v.1)).continuous.comp
      (J.continuous.comp
        (scalarPotH0 (I := I) (M := M) q ζ).continuous)
  · exact ((innerSL Real).flip
      (scalarPotCore (I := I) (M := M) q ζ v)).continuous.comp
        inc.continuous
  · intro w
    rw [scalarPotH0_apply, LinearIsometryEquiv.apply_symm_apply]
    change inner Real (scalarPotOp (I := I) (M := M) q ζ w.1)
        (inc v.1) =
      inner Real (inc w.1) (scalarPotCore (I := I) (M := M) q ζ v)
    rw [scalarPotOp_apply_scalarH1Core]
    rw [← tensorHsSmoothRepr_toL2 (I := I) (M := M)
        (show (0 : Real) ≤ 1 by norm_num) v.1 v.2,
      ← tensorHsSmoothRepr_toL2 (I := I) (M := M)
        (show (0 : Real) ≤ 1 by norm_num) w.1 w.2,
      scalarPotCore_apply, scalarPotCore_apply]
    change inner Real
        (SmoothCcTensor.toL2
          (scalarSmul (I := I) (M := M) q 0 0 ζ
            (tensorHsSmoothRepr (I := I) (M := M) w.1 w.2)))
        (SmoothCcTensor.toL2
          (tensorHsSmoothRepr (I := I) (M := M) v.1 v.2)) =
      inner Real
        (SmoothCcTensor.toL2
          (tensorHsSmoothRepr (I := I) (M := M) w.1 w.2))
        (SmoothCcTensor.toL2
          (scalarSmul (I := I) (M := M) q 0 0 ζ
            (tensorHsSmoothRepr (I := I) (M := M) v.1 v.2)))
    rw [SmoothCcTensor.inner_toL2, SmoothCcTensor.inner_toL2]
    rw [SmoothCcTensor.inner_def, SmoothCcTensor.inner_def]
    unfold tensorL2Inner
    apply integral_congr_ae
    filter_upwards with x
    rw [scalarSmul_toFun_apply, scalarSmul_toFun_apply,
      tensorInnerPointwise_smul_left,
      tensorInnerPointwise_smul_right]

omit [BoundarylessManifold I M] in
theorem scalarPotH0_norm
    (q : SmoothRiemannianMetric I M) (ζ : C^∞⟮I, M; Real⟯) :
    ‖scalarPotH0 (I := I) (M := M) q ζ‖ =
      ‖scalarPotOp (I := I) (M := M) q ζ‖ := by
  unfold scalarPotH0
  exact (scalarL2ToH0 (I := I) (M := M) q).norm_toContinuousLinearMap_comp

omit [BoundarylessManifold I M] in
private theorem scalarPotCore_sub
    (q : SmoothRiemannianMetric I M) (ζ η : C^∞⟮I, M; Real⟯)
    (v : ScalarH1Core (I := I) (M := M) q) :
    scalarPotCore (I := I) (M := M) q ζ v -
        scalarPotCore (I := I) (M := M) q η v =
      scalarPotCore (I := I) (M := M) q (ζ - η) v := by
  rw [scalarPotCore_apply, scalarPotCore_apply, scalarPotCore_apply, ← map_sub]
  congr 1
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  change (ζ : M → Real) x •
        (tensorHsSmoothRepr (I := I) (M := M) v.1 v.2).toSection x -
      (η : M → Real) x •
        (tensorHsSmoothRepr (I := I) (M := M) v.1 v.2).toSection x =
    ((ζ : M → Real) x - (η : M → Real) x) •
      (tensorHsSmoothRepr (I := I) (M := M) v.1 v.2).toSection x
  exact (sub_smul _ _ _).symm

omit [BoundarylessManifold I M] in
theorem scalarPotCore_sub_norm_le
    (q : SmoothRiemannianMetric I M) (ζ η : C^∞⟮I, M; Real⟯)
    {C : Real} (hC : 0 ≤ C)
    (hζη : ∀ x : M, |(ζ : M → Real) x - (η : M → Real) x| ≤ C)
    (v : ScalarH1Core (I := I) (M := M) q) :
    ‖scalarPotCore (I := I) (M := M) q ζ v -
        scalarPotCore (I := I) (M := M) q η v‖ ≤ C * ‖v‖ := by
  rw [scalarPotCore_sub]
  apply scalarPotCore_norm (I := I) (M := M) q (ζ - η) hC
  intro x
  change |(ζ : M → Real) x - (η : M → Real) x| ≤ C
  exact hζη x

omit [BoundarylessManifold I M] in
theorem scalarPot_pair_norm
    (q : SmoothRiemannianMetric I M) (ζ η : C^∞⟮I, M; Real⟯)
    {C : Real} (hC : 0 ≤ C)
    (hζη : ∀ x : M, |(ζ : M → Real) x - (η : M → Real) x| ≤ C) :
    ‖scalarPotOp (I := I) (M := M) q ζ -
        scalarPotOp (I := I) (M := M) q η‖ ≤ C := by
  have hdense : DenseRange (ScalarH1Core (I := I) (M := M) q).subtype :=
    (tensorHsFiniteSupportSubmodule_dense
      (I := I) (M := M) (g := q) (r := 0) (s := 0) (σ := 1)).denseRange_val
  apply (scalarPotOp (I := I) (M := M) q ζ -
    scalarPotOp (I := I) (M := M) q η).opNorm_le_bound hC
  intro u
  refine hdense.induction_on u ?_ ?_
  · exact isClosed_le
      (scalarPotOp (I := I) (M := M) q ζ -
        scalarPotOp (I := I) (M := M) q η).continuous.norm
      (continuous_const.mul continuous_norm)
  · intro v
    rw [sub_apply]
    simp only [Submodule.coe_subtype]
    rw [scalarPotOp_apply_scalarH1Core (I := I) (M := M) q ζ v,
      scalarPotOp_apply_scalarH1Core (I := I) (M := M) q η v]
    exact scalarPotCore_sub_norm_le (I := I) (M := M) q ζ η hC hζη v

omit [BoundarylessManifold I M] in
theorem scalarPotH0_pair
    (q : SmoothRiemannianMetric I M) (ζ η : C^∞⟮I, M; Real⟯)
    {C : Real} (hC : 0 ≤ C)
    (hζη : ∀ x : M, |(ζ : M → Real) x - (η : M → Real) x| ≤ C) :
    ‖scalarPotH0 (I := I) (M := M) q ζ -
        scalarPotH0 (I := I) (M := M) q η‖ ≤ C := by
  apply (scalarPotH0 (I := I) (M := M) q ζ -
    scalarPotH0 (I := I) (M := M) q η).opNorm_le_bound hC
  intro u
  rw [sub_apply]
  change ‖(scalarL2ToH0 (I := I) (M := M) q)
          (scalarPotOp (I := I) (M := M) q ζ u) -
        (scalarL2ToH0 (I := I) (M := M) q)
          (scalarPotOp (I := I) (M := M) q η u)‖ ≤ C * ‖u‖
  rw [← map_sub, LinearIsometry.norm_map]
  change ‖(scalarPotOp (I := I) (M := M) q ζ -
      scalarPotOp (I := I) (M := M) q η) u‖ ≤ C * ‖u‖
  calc
    _ ≤ ‖scalarPotOp (I := I) (M := M) q ζ -
          scalarPotOp (I := I) (M := M) q η‖ * ‖u‖ :=
      (scalarPotOp (I := I) (M := M) q ζ -
        scalarPotOp (I := I) (M := M) q η).le_opNorm u
    _ ≤ C * ‖u‖ := mul_le_mul_of_nonneg_right
      (scalarPot_pair_norm (I := I) (M := M) q ζ η hC hζη) (norm_nonneg u)

private theorem smulHs_bound
    (q : SmoothRiemannianMetric I M) (ζ : C^∞⟮I, M; Real⟯) (m : ℕ) :
    ∃ C : Real, 0 ≤ C ∧
      ∀ U : SmoothCcTensor q 0 0,
        ‖ccTensorToHs (I := I) (M := M) q 0 (m : Real)
            (scalarSmul (I := I) (M := M) q 0 0 ζ U)‖ ≤
          C * ‖ccTensorToHs (I := I) (M := M) q 0 (m : Real) U‖ := by
  let zeta : Real → C^∞⟮I, M; Real⟯ := fun _ => ζ
  have hzeta :
      ContMDiffOn (I.prod 𝓘(Real, Real)) 𝓘(Real, Real) ∞
        (fun p : M × Real => (zeta p.2 : M → Real) p.1)
        ((Set.univ : Set M) ×ˢ (Set.univ : Set Real)) := by
    exact (ζ.contMDiff.comp contMDiff_fst).contMDiffOn
  obtain ⟨C, hC, hbound⟩ :=
    smul_hs_uniform (I := I) (M := M) q zeta
      (K := ({0} : Set Real)) (S := Set.univ)
      isCompact_singleton (Set.subset_univ _) hzeta m
  refine ⟨C, hC, ?_⟩
  intro U
  simpa only [zeta] using hbound 0 (Set.mem_singleton 0) U

noncomputable def scalarPotHs
    (q : SmoothRiemannianMetric I M) (ζ : C^∞⟮I, M; Real⟯) (m : ℕ) :
    TensorHs (I := I) (M := M) q 0 0 (m : Real) →L[Real]
      TensorHs (I := I) (M := M) q 0 0 (m : Real) :=
  ((ccToHsLin (I := I) (M := M) q 0 (m : Real)).comp
      (scalarSmulLin (I := I) (M := M) q ζ)).extendOfNorm
    (ccToHsLin (I := I) (M := M) q 0 (m : Real))

theorem scalarPotHs_apply_ccTensorToHs
    (q : SmoothRiemannianMetric I M) (ζ : C^∞⟮I, M; Real⟯) (m : ℕ)
    (U : SmoothCcTensor q 0 0) :
    scalarPotHs (I := I) (M := M) q ζ m
        (ccTensorToHs (I := I) (M := M) q 0 (m : Real) U) =
      ccTensorToHs (I := I) (M := M) q 0 (m : Real)
        (scalarSmul (I := I) (M := M) q 0 0 ζ U) := by
  obtain ⟨C, hC, hbound⟩ := smulHs_bound (I := I) (M := M) q ζ m
  have hdense : DenseRange
      (ccToHsLin (I := I) (M := M) q 0 (m : Real)) :=
    ccToHsLin_dense (I := I) (M := M) q 0 (by positivity)
  change
    (((ccToHsLin (I := I) (M := M) q 0 (m : Real)).comp
        (scalarSmulLin (I := I) (M := M) q ζ)).extendOfNorm
      (ccToHsLin (I := I) (M := M) q 0 (m : Real)))
        ((ccToHsLin (I := I) (M := M) q 0 (m : Real)) U) =
      ((ccToHsLin (I := I) (M := M) q 0 (m : Real)).comp
        (scalarSmulLin (I := I) (M := M) q ζ)) U
  apply LinearMap.extendOfNorm_eq hdense
  refine ⟨C, ?_⟩
  intro W
  change ‖ccTensorToHs (I := I) (M := M) q 0 (m : Real)
      (scalarSmul (I := I) (M := M) q 0 0 ζ W)‖ ≤
    C * ‖ccTensorToHs (I := I) (M := M) q 0 (m : Real) W‖
  exact hbound W

theorem scalarPotHs_app
    (q : SmoothRiemannianMetric I M) (ζ : C^∞⟮I, M; Real⟯) (m : ℕ)
    (U : TensorHs (I := I) (M := M) q 0 0 (m : Real)) :
    scalarPotHs (I := I) (M := M) q ζ m U =
      appHs q 0 0 m (scalarCc (I := I) (M := M) q ζ) U := by
  have hdense : DenseRange
      (ccToHsLin (I := I) (M := M) q 0 (m : Real)) :=
    ccToHsLin_dense (I := I) (M := M) q 0 (by positivity)
  refine hdense.induction_on U (isClosed_eq ?_ ?_) ?_
  · exact (scalarPotHs (I := I) (M := M) q ζ m).continuous
  · exact (appHs q 0 0 m (scalarCc (I := I) (M := M) q ζ)).continuous
  · intro W
    simp only [ccToHsLin_apply]
    rw [scalarPotHs_apply_ccTensorToHs, appHs_apply_ccTensorToHs, app_scalarCc]

private theorem ccHs_inc
    (q : SmoothRiemannianMetric I M) {τ σ : Real} (hτσ : τ ≤ σ)
    (U : SmoothCcTensor q 0 0) :
    tensorHsInclusion (I := I) (M := M) (g := q) (r := 0) (s := 0) hτσ
        (ccTensorToHs (I := I) (M := M) q 0 σ U) =
      ccTensorToHs (I := I) (M := M) q 0 τ U := by
  apply TensorHs.ext
  funext i
  simp only [tensorHsInclusion_coeff_apply, ccTensorToHs_coeff]

private theorem scalarPotH0_cc
    (q : SmoothRiemannianMetric I M) (ζ : C^∞⟮I, M; Real⟯)
    (U : SmoothCcTensor q 0 0) :
    scalarPotH0 (I := I) (M := M) q ζ
        (ccTensorToHs (I := I) (M := M) q 0 1 U) =
      ccTensorToHs (I := I) (M := M) q 0 0
        (scalarSmul (I := I) (M := M) q 0 0 ζ U) := by
  have hn1 : ((1 : ℕ) : Real) ≤ (1 : Real) := by norm_num
  have h0n : (0 : Real) ≤ ((1 : ℕ) : Real) := by norm_num
  have hdense : DenseRange (ScalarH1Core (I := I) (M := M) q).subtype :=
    (tensorHsFiniteSupportSubmodule_dense
      (I := I) (M := M) (g := q) (r := 0) (s := 0) (σ := 1)).denseRange_val
  have hcompat (u : TensorHs (I := I) (M := M) q 0 0 1) :
      scalarPotH0 (I := I) (M := M) q ζ u =
        tensorHsInclusion (I := I) (M := M) (g := q) (r := 0) (s := 0)
          h0n
          (scalarPotHs (I := I) (M := M) q ζ 1
            (tensorHsInclusion (I := I) (M := M) (g := q) (r := 0) (s := 0)
              hn1 u)) := by
    refine hdense.induction_on u (isClosed_eq ?_ ?_) ?_
    · exact (scalarPotH0 (I := I) (M := M) q ζ).continuous
    · exact
        (tensorHsInclusion (I := I) (M := M) (g := q) (r := 0) (s := 0)
          h0n).continuous.comp
            ((scalarPotHs (I := I) (M := M) q ζ 1).continuous.comp
              (tensorHsInclusion (I := I) (M := M) (g := q) (r := 0) (s := 0)
                hn1).continuous)
    · intro v
      let S : SmoothCcTensor q 0 0 :=
        tensorHsSmoothRepr (I := I) (M := M) v.1 v.2
      let W : SmoothCcTensor q 0 0 :=
        scalarSmul (I := I) (M := M) q 0 0 ζ S
      have hrepr :
          ccTensorToHs (I := I) (M := M) q 0 1 S = v.1 := by
        simpa only [ccToHsLin_apply, S] using
          ccToHsLin_repr (I := I) (M := M) q 0
            (show (0 : Real) ≤ 1 by norm_num) v.1 v.2
      have hreprn :
          tensorHsInclusion (I := I) (M := M) (g := q) (r := 0) (s := 0)
              hn1 v.1 =
            ccTensorToHs (I := I) (M := M) q 0 ((1 : ℕ) : Real) S := by
        rw [← hrepr]
        exact ccHs_inc (I := I) (M := M) q hn1 S
      calc
        scalarPotH0 (I := I) (M := M) q ζ v.1 =
            (tensorHsZeroEquivL2 (I := I) (M := M)
              (tensorResolventL2_isCompactOperator
                (I := I) (M := M) q 0 0)).symm
              (SmoothCcTensor.toL2 W) := by
          rw [scalarPotH0_apply, scalarPotOp_apply_scalarH1Core, scalarPotCore_apply]
        _ = ccTensorToHs (I := I) (M := M) q 0 0 W := by
          apply TensorHs.ext
          funext i
          rw [tensorHsZeroEquivL2_symm_coeff, ccTensorToHs_coeff]
        _ = tensorHsInclusion (I := I) (M := M) (g := q) (r := 0) (s := 0)
              h0n
              (ccTensorToHs (I := I) (M := M) q 0 ((1 : ℕ) : Real) W) :=
          (ccHs_inc (I := I) (M := M) q
            h0n W).symm
        _ = tensorHsInclusion (I := I) (M := M) (g := q) (r := 0) (s := 0)
              h0n
              (scalarPotHs (I := I) (M := M) q ζ 1
                (ccTensorToHs (I := I) (M := M) q 0 ((1 : ℕ) : Real) S)) := by
          rw [scalarPotHs_apply_ccTensorToHs]
        _ = tensorHsInclusion (I := I) (M := M) (g := q) (r := 0) (s := 0)
              h0n
              (scalarPotHs (I := I) (M := M) q ζ 1
                (tensorHsInclusion (I := I) (M := M) (g := q) (r := 0) (s := 0)
                  hn1 v.1)) := by
          rw [hreprn]
  calc
    scalarPotH0 (I := I) (M := M) q ζ
        (ccTensorToHs (I := I) (M := M) q 0 1 U) =
      tensorHsInclusion (I := I) (M := M) (g := q) (r := 0) (s := 0)
        h0n
        (scalarPotHs (I := I) (M := M) q ζ 1
          (tensorHsInclusion (I := I) (M := M) (g := q) (r := 0) (s := 0)
            hn1 (ccTensorToHs (I := I) (M := M) q 0 1 U))) :=
      hcompat _
    _ = tensorHsInclusion (I := I) (M := M) (g := q) (r := 0) (s := 0)
        h0n
        (ccTensorToHs (I := I) (M := M) q 0 ((1 : ℕ) : Real)
          (scalarSmul (I := I) (M := M) q 0 0 ζ U)) := by
      rw [ccHs_inc (I := I) (M := M) q hn1,
        scalarPotHs_apply_ccTensorToHs]
    _ = ccTensorToHs (I := I) (M := M) q 0 0
        (scalarSmul (I := I) (M := M) q 0 0 ζ U) :=
      ccHs_inc (I := I) (M := M) q h0n _

theorem scalarPotHs_inc
    (q : SmoothRiemannianMetric I M) (ζ : C^∞⟮I, M; Real⟯)
    (m : ℕ) (hm : (1 : Real) ≤ (m : Real))
    (u : TensorHs (I := I) (M := M) q 0 0 (m : Real)) :
    tensorHsInclusion (I := I) (M := M) (g := q) (r := 0) (s := 0)
        (zero_le_one.trans hm)
        (scalarPotHs (I := I) (M := M) q ζ m u) =
      scalarPotH0 (I := I) (M := M) q ζ
        (tensorHsInclusion (I := I) (M := M) (g := q) (r := 0) (s := 0)
          hm u) := by
  have h0m : (0 : Real) ≤ (m : Real) := zero_le_one.trans hm
  have hdense : DenseRange
      (ccToHsLin (I := I) (M := M) q 0 (m : Real)) :=
    ccToHsLin_dense (I := I) (M := M) q 0 h0m
  refine hdense.induction_on u (isClosed_eq ?_ ?_) ?_
  · exact
      (tensorHsInclusion (I := I) (M := M) (g := q) (r := 0) (s := 0)
        h0m).continuous.comp
          (scalarPotHs (I := I) (M := M) q ζ m).continuous
  · exact
      (scalarPotH0 (I := I) (M := M) q ζ).continuous.comp
        (tensorHsInclusion (I := I) (M := M) (g := q) (r := 0) (s := 0)
          hm).continuous
  · intro U
    simp only [ccToHsLin_apply]
    rw [scalarPotHs_apply_ccTensorToHs,
      ccHs_inc (I := I) (M := M) q h0m,
      ccHs_inc (I := I) (M := M) q hm,
      scalarPotH0_cc]

theorem scalarPotHs_uniform
    (q : SmoothRiemannianMetric I M)
    (zeta : Real → C^∞⟮I, M; Real⟯) {S K : Set Real}
    (hK : IsCompact K) (hKS : K ⊆ S)
    (hzeta : ContMDiffOn (I.prod 𝓘(Real, Real)) 𝓘(Real, Real) ∞
      (fun p : M × Real => (zeta p.2 : M → Real) p.1)
      ((Set.univ : Set M) ×ˢ S)) (m : ℕ) :
    ∃ C : Real, 0 ≤ C ∧
      ∀ t, t ∈ K → ‖scalarPotHs (I := I) (M := M) q (zeta t) m‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ :=
    smul_hs_uniform (I := I) (M := M) q zeta hK hKS hzeta m
  refine ⟨C, hC, ?_⟩
  intro t ht
  have hdense : DenseRange
      (ccToHsLin (I := I) (M := M) q 0 (m : Real)) :=
    ccToHsLin_dense (I := I) (M := M) q 0 (by positivity)
  unfold scalarPotHs
  apply LinearMap.opNorm_extendOfNorm_le hdense hC
  intro U
  change ‖ccTensorToHs (I := I) (M := M) q 0 (m : Real)
      (scalarSmul (I := I) (M := M) q 0 0 (zeta t) U)‖ ≤
    C * ‖ccTensorToHs (I := I) (M := M) q 0 (m : Real) U‖
  exact hbound t ht U

end Spectral
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Intrinsic/Garding/Scalar/Potential/Basic.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/ScalarUniform.lean ======
section



open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [CompactSpace M]
variable [SigmaCompactSpace M] [T2Space M]

omit [CompactSpace M] [SigmaCompactSpace M] [T2Space M] in
private theorem time_patch
    (f : Real → M → Real) (K : Set Real)
    (hf : ContinuousOn (fun p : Real × M => f p.1 p.2)
      (K ×ˢ (Set.univ : Set M)))
    (t0 : Real) (hK : K ∈ 𝓝 t0) (x : M)
    {epsilon : Real} (hepsilon : 0 < epsilon) :
    ∃ V : Set Real, V ∈ 𝓝 t0 ∧
      ∃ W : Set M, IsOpen W ∧ x ∈ W ∧
        ∀ t ∈ V, ∀ y ∈ W,
          |f t y - f t0 y| < epsilon := by
  classical
  let F : Real × M → Real := fun p => f p.1 p.2
  have hdom : K ×ˢ (Set.univ : Set M) ∈ 𝓝 (t0, x) :=
    prod_mem_nhds hK Filter.univ_mem
  have hmove : ContinuousAt F (t0, x) := by
    have ht0K : t0 ∈ K := mem_of_mem_nhds hK
    exact (hf (t0, x) ⟨ht0K, Set.mem_univ x⟩).continuousAt hdom
  have hfix :
      ContinuousAt (fun p : Real × M => f t0 p.2) (t0, x) := by
    have hmap :
        ContinuousAt (fun p : Real × M => (t0, p.2)) (t0, x) :=
      continuousAt_const.prodMk continuousAt_snd
    exact ContinuousAt.comp'
      (f := fun p : Real × M => (t0, p.2))
      (g := fun p : Real × M => f p.1 p.2) hmove hmap
  have hdiff :
      ContinuousAt
        (fun p : Real × M =>
          f p.1 p.2 - f t0 p.2) (t0, x) := by
    have heq :
        ((fun p : Real × M => f p.1 p.2) - fun p => f t0 p.2) =
          fun p => f p.1 p.2 - f t0 p.2 := by
      funext p
      rfl
    rw [← heq]
    exact hmove.sub hfix
  have hsmall :
      {p : Real × M |
        |f p.1 p.2 - f t0 p.2| < epsilon} ∈ 𝓝 (t0, x) := by
    exact hdiff.abs.eventually_lt_const (by simpa only [sub_self, abs_zero] using hepsilon)
  obtain ⟨V, W, hVOpen, hTV, hWOpen, hxW, hVW⟩ :=
    mem_nhds_prod_iff'.mp hsmall
  refine ⟨V, hVOpen.mem_nhds hTV, W, hWOpen, hxW, ?_⟩
  intro t ht y hy
  have hty : (t, y) ∈ V ×ˢ W := ⟨ht, hy⟩
  exact hVW hty

omit [SigmaCompactSpace M] in
theorem scalar_uniform
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : D.RegularTime)
    {epsilon : Real} (hepsilon : 0 < epsilon) :
    ∀ᶠ t in 𝓝 (T : Real), ∀ x : M,
      |S.scalar t x - S.scalar (T : Real) x| < epsilon := by
  classical
  have hcarrier : D.carrier ∈ 𝓝 (T : Real) :=
    mem_of_superset (D.regular_isOpen.mem_nhds T.2) D.regular_subset
  choose V hV W hWOpen hxW hloc using
    fun x : M => time_patch S.scalar D.carrier hS.scalarCont
      (T : Real) hcarrier x hepsilon
  obtain ⟨F, _, hF⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set M)).elim_nhds_subcover W
      (fun x _ => (hWOpen x).mem_nhds (hxW x))
  have htime :
      ∀ᶠ t in 𝓝 (T : Real), ∀ x ∈ F, t ∈ V x := by
    exact
      (Finset.eventually_all
        (I := F)
        (l := 𝓝 (T : Real))
        (p := fun x t => t ∈ V x)).2
        (fun x _ => hV x)
  filter_upwards [htime] with t ht
  intro y
  obtain ⟨x, hxF, hyW⟩ :=
    Set.mem_iUnion₂.mp (hF (Set.mem_univ y))
  exact hloc x t (ht x hxF) y hyW

end DifferentialGeometry.PDE.RicciFlow

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/ScalarUniform.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/ConjugateHeat/Potential/Basic.lean ======
section

open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

open Bundle Filter MeasureTheory Set
open scoped Manifold Topology ContDiff ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Entropy


open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete Real E
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

noncomputable def conjCoeff
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (t : Real) :
    C^∞⟮I, M; Real⟯ :=
  ⟨fun x => -metricScalarAt (I := I) (M := M) (S.family.metric t) x,
    (metricScalar_smooth (I := I) (M := M) (S.family.metric t)).neg⟩

omit [NeZero (Module.finrank Real E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] in
@[simp] theorem conjCoeff_apply
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (t : Real) (x : M) :
    (conjCoeff (I := I) (M := M) S t : M → Real) x = -S.scalar t x := by
  rfl

omit [NeZero (Module.finrank Real E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] in
theorem conjCoeff_joint
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) :
    ContMDiffOn ((modelWithCornersSelf Real Real).prod I)
      (modelWithCornersSelf Real Real) ∞
      (fun p : Real × M =>
        (conjCoeff (I := I) (M := M) S p.1 : M → Real) p.2)
      (D.regular ×ˢ (Set.univ : Set M)) := by
  simpa only [conjCoeff_apply] using
    (scalar_joint (I := I) S hS).neg

noncomputable def conjCoeffRev
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (T : Real) :
    M × Real → Real := fun p =>
  (conjCoeff (I := I) (M := M) S (T - p.2) : M → Real) p.1

omit [NeZero (Module.finrank Real E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] in
theorem conjCoeff_rev
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : D.RegularTime) :
    ContMDiffOn (I.prod (modelWithCornersSelf Real Real))
      (modelWithCornersSelf Real Real) ∞
      (conjCoeffRev (I := I) (M := M) S (T : Real))
      ((Set.univ : Set M) ×ˢ {s : Real | (T : Real) - s ∈ D.regular}) := by
  have hmove :
      ContMDiffOn (I.prod (modelWithCornersSelf Real Real))
        ((modelWithCornersSelf Real Real).prod I) ∞
        (fun p : M × Real => ((T : Real) - p.2, p.1))
        ((Set.univ : Set M) ×ˢ {s : Real | (T : Real) - s ∈ D.regular}) := by
    exact ContMDiffOn.prodMk
      (ContMDiffOn.sub contMDiffOn_const contMDiffOn_snd)
      contMDiffOn_fst
  have hfun : conjCoeffRev (I := I) (M := M) S (T : Real) =
      (fun p : Real × M => (conjCoeff (I := I) (M := M) S p.1 : M → Real) p.2) ∘
        (fun p : M × Real => ((T : Real) - p.2, p.1)) := by
    funext p
    rfl
  rw [hfun]
  exact (conjCoeff_joint (I := I) S hS).comp hmove
    (fun p hp => ⟨hp.2, Set.mem_univ p.1⟩)

noncomputable def conjA1
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (T : D.RegularTime) (s : Real) :
    TensorHs (I := I) (M := M) (S.family.metric (T : Real)) 0 0 1 →L[Real]
      TensorHs (I := I) (M := M) (S.family.metric (T : Real)) 0 0 0 :=
  scalarPotH0 (I := I) (M := M) (S.family.metric (T : Real))
    (conjCoeff (I := I) (M := M) S ((T : Real) - s))

omit [BoundarylessManifold I M] in
theorem conjA1_cont
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : D.RegularTime) {A : Set Real}
    (hreg : ∀ s ∈ A, (T : Real) - s ∈ D.regular) :
    ContinuousOn (fun s : Real => conjA1 (I := I) (M := M) S T s) A := by
  let : SeminormedAddCommGroup
      (TensorHs (I := I) (M := M) (S.family.metric (T : Real)) 0 0 1 →L[Real]
        TensorHs (I := I) (M := M) (S.family.metric (T : Real)) 0 0 0) :=
    ContinuousLinearMap.toSeminormedAddCommGroup
  intro s0 hs0
  let K : D.RegularTime := ⟨(T : Real) - s0, hreg s0 hs0⟩
  have hshift :
      Tendsto (fun s : Real => (T : Real) - s)
        (𝓝 s0) (𝓝 (K : Real)) := by
    dsimp only [K]
    simpa only [id_eq] using
      (tendsto_const_nhds.sub
        (tendsto_id : Tendsto (fun s : Real => s) (𝓝 s0) (𝓝 s0)))
  change Tendsto
    (fun s : Real => conjA1 (I := I) (M := M) S T s)
    (𝓝[A] s0) (𝓝 (conjA1 (I := I) (M := M) S T s0))
  rw [Metric.tendsto_nhds]
  intro eta heta
  have heta2 : 0 < eta / 2 := half_pos heta
  have hcoef0 :
      ∀ᶠ t in 𝓝 (K : Real), ∀ x : M,
        |S.scalar t x - S.scalar (K : Real) x| < eta / 2 :=
    scalar_uniform (I := I) S hS K heta2
  have hcoef :
      ∀ᶠ s in 𝓝 s0, ∀ x : M,
        |S.scalar ((T : Real) - s) x -
          S.scalar ((T : Real) - s0) x| < eta / 2 := by
    exact hshift.eventually hcoef0
  filter_upwards [hcoef.filter_mono inf_le_left] with s hs
  rw [dist_eq_norm]
  have hpair := scalarPotH0_pair (I := I) (M := M)
    (S.family.metric (T : Real))
    (conjCoeff (I := I) (M := M) S ((T : Real) - s))
    (conjCoeff (I := I) (M := M) S ((T : Real) - s0)) heta2.le
    (fun x => by
      change |-S.scalar ((T : Real) - s) x -
        -S.scalar ((T : Real) - s0) x| ≤ eta / 2
      rw [neg_sub_neg, abs_sub_comm]
      exact (hs x).le)
  have hop :
      ‖conjA1 (I := I) (M := M) S T s -
          conjA1 (I := I) (M := M) S T s0‖ ≤ eta / 2 := by
    simpa only [conjA1] using hpair
  exact hop.trans_lt (half_lt_self heta)

omit [BoundarylessManifold I M] in
theorem conjA1_short
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : D.RegularTime) :
    ∃ tau : Real, 0 < tau ∧ tau ≤ 1 ∧
      ∃ C1 : NNReal,
        ContinuousOn (fun s : Real => conjA1 (I := I) (M := M) S T s)
          (Set.Icc 0 tau) ∧
        AEStronglyMeasurable
          (fun s : Real => conjA1 (I := I) (M := M) S T s)
          (timeMeasure tau) ∧
        (∀ s ∈ Set.Icc 0 tau,
          ‖conjA1 (I := I) (M := M) S T s‖ ≤ (C1 : Real)) ∧
        ∀ᵐ s ∂timeMeasure tau,
          ‖conjA1 (I := I) (M := M) S T s‖ ≤ (C1 : Real) := by
  let : SeminormedAddCommGroup
      (TensorHs (I := I) (M := M) (S.family.metric (T : Real)) 0 0 1 →L[Real]
        TensorHs (I := I) (M := M) (S.family.metric (T : Real)) 0 0 0) :=
    ContinuousLinearMap.toSeminormedAddCommGroup
  have hshift :
      Tendsto (fun s : Real => (T : Real) - s)
        (𝓝 0) (𝓝 (T : Real)) := by
    simpa only [id_eq, sub_zero] using
      (tendsto_const_nhds.sub
        (tendsto_id : Tendsto (fun s : Real => s) (𝓝 0) (𝓝 0)))
  have hreg :
      ∀ᶠ s in 𝓝 (0 : Real), (T : Real) - s ∈ D.regular :=
    hshift.eventually (D.regular_isOpen.mem_nhds T.2)
  have hcoef :
      ∀ᶠ s in 𝓝 (0 : Real), ∀ x : M,
        |S.scalar ((T : Real) - s) x - S.scalar (T : Real) x| < 1 :=
    hshift.eventually (scalar_uniform (I := I) S hS T zero_lt_one)
  let U : Set Real := {s |
    (T : Real) - s ∈ D.regular ∧
      ∀ x : M,
        |S.scalar ((T : Real) - s) x - S.scalar (T : Real) x| ≤ 1}
  have hU : U ∈ 𝓝 (0 : Real) := by
    change ∀ᶠ s in 𝓝 (0 : Real),
      (T : Real) - s ∈ D.regular ∧
        ∀ x : M,
          |S.scalar ((T : Real) - s) x - S.scalar (T : Real) x| ≤ 1
    filter_upwards [hreg, hcoef] with s hs hc
    exact ⟨hs, fun x => (hc x).le⟩
  obtain ⟨delta, hdelta, hball⟩ := Metric.mem_nhds_iff.mp hU
  let tau : Real := min 1 (delta / 2)
  have htaupos : 0 < tau := by
    dsimp only [tau]
    exact lt_min zero_lt_one (half_pos hdelta)
  have htauone : tau ≤ 1 := min_le_left _ _
  have htaudelta : tau < delta :=
    (min_le_right (1 : Real) (delta / 2)).trans_lt (half_lt_self hdelta)
  have hIccU : Set.Icc (0 : Real) tau ⊆ U := by
    intro s hs
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    exact hs.2.trans_lt htaudelta
  have hgood (s : Real) (hs : s ∈ Set.Icc (0 : Real) tau) :
      (T : Real) - s ∈ D.regular ∧
        ∀ x : M,
          |S.scalar ((T : Real) - s) x - S.scalar (T : Real) x| ≤ 1 := by
    simpa only [U, Set.mem_ofPred_eq] using hIccU hs
  have hRcont : Continuous (fun x : M => |S.scalar (T : Real) x|) := by
    have hscalar := metricScalar_smooth (I := I) (M := M)
      (S.family.metric (T : Real))
    simpa only [SolutionOn.scalar, SolutionFamily.scalar, SolutionOn.family]
      using hscalar.continuous.abs
  have hcompact : IsCompact (Set.range (fun x : M => |S.scalar (T : Real) x|)) :=
    isCompact_range hRcont
  obtain ⟨C0, hC0⟩ := hcompact.bddAbove
  have hC0x (x : M) : |S.scalar (T : Real) x| ≤ C0 :=
    hC0 ⟨x, rfl⟩
  let B : Real := max 0 C0 + 1
  have hB0 : 0 ≤ B := by
    dsimp only [B]
    positivity
  let C1 : NNReal := ⟨B, hB0⟩
  have hcoefBound (s : Real) (hs : s ∈ Set.Icc (0 : Real) tau) (x : M) :
      |(conjCoeff (I := I) (M := M) S ((T : Real) - s) : M → Real) x| ≤ B := by
    rw [conjCoeff_apply, abs_neg]
    calc
      |S.scalar ((T : Real) - s) x| =
          |(S.scalar ((T : Real) - s) x - S.scalar (T : Real) x) +
            S.scalar (T : Real) x| := by
        congr 1
        ring
      _ ≤ |S.scalar ((T : Real) - s) x - S.scalar (T : Real) x| +
          |S.scalar (T : Real) x| := abs_add_le _ _
      _ ≤ 1 + C0 := add_le_add ((hgood s hs).2 x) (hC0x x)
      _ = C0 + 1 := add_comm _ _
      _ ≤ max 0 C0 + 1 := add_le_add (le_max_right 0 C0) le_rfl
      _ = B := rfl
  have hcont :
      ContinuousOn (fun s : Real => conjA1 (I := I) (M := M) S T s)
        (Set.Icc 0 tau) :=
    conjA1_cont (I := I) (M := M) S hS T
      (fun s hs => (hgood s hs).1)
  have hmeas :
      AEStronglyMeasurable
        (fun s : Real => conjA1 (I := I) (M := M) S T s)
        (timeMeasure tau) := by
    unfold timeMeasure
    exact hcont.aestronglyMeasurable measurableSet_Icc
  have hboundOn :
      ∀ s ∈ Set.Icc (0 : Real) tau,
        ‖conjA1 (I := I) (M := M) S T s‖ ≤ (C1 : Real) := by
    intro s hs
    rw [conjA1, scalarPotH0_norm]
    exact scalarPotOp_norm (I := I) (M := M)
      (S.family.metric (T : Real))
      (conjCoeff (I := I) (M := M) S ((T : Real) - s)) hB0
      (hcoefBound s hs)
  have hboundAE :
      ∀ᵐ s ∂timeMeasure tau,
        ‖conjA1 (I := I) (M := M) S T s‖ ≤ (C1 : Real) := by
    unfold timeMeasure
    exact (ae_restrict_iff' measurableSet_Icc).2
      (Eventually.of_forall hboundOn)
  exact ⟨tau, htaupos, htauone, C1, hcont, hmeas, hboundOn, hboundAE⟩

omit [NeZero (Module.finrank Real E)] [I.Boundaryless]
  [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] in
theorem conjCoeff_bound
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : D.RegularTime) :
    ∃ tau : Real, 0 < tau ∧ tau ≤ 1 ∧
      ∃ C : Real, 0 ≤ C ∧
        ∀ s ∈ Set.Icc (0 : Real) tau, ∀ x : M,
          |(conjCoeff (I := I) (M := M) S
            ((T : Real) - s) : M → Real) x| ≤ C := by
  have hshift :
      Tendsto (fun s : Real => (T : Real) - s)
        (𝓝 0) (𝓝 (T : Real)) := by
    simpa only [id_eq, sub_zero] using
      (tendsto_const_nhds.sub
        (tendsto_id : Tendsto (fun s : Real => s) (𝓝 0) (𝓝 0)))
  have hcoef :
      ∀ᶠ s in 𝓝 (0 : Real), ∀ x : M,
        |S.scalar ((T : Real) - s) x - S.scalar (T : Real) x| < 1 :=
    hshift.eventually (scalar_uniform (I := I) S hS T zero_lt_one)
  let U : Set Real := {s |
    ∀ x : M,
      |S.scalar ((T : Real) - s) x - S.scalar (T : Real) x| ≤ 1}
  have hU : U ∈ 𝓝 (0 : Real) := by
    change ∀ᶠ s in 𝓝 (0 : Real),
      ∀ x : M,
        |S.scalar ((T : Real) - s) x - S.scalar (T : Real) x| ≤ 1
    filter_upwards [hcoef] with s hs
    exact fun x => (hs x).le
  obtain ⟨delta, hdelta, hball⟩ := Metric.mem_nhds_iff.mp hU
  let tau : Real := min 1 (delta / 2)
  have htau : 0 < tau := by
    dsimp only [tau]
    exact lt_min zero_lt_one (half_pos hdelta)
  have htau_one : tau ≤ 1 := min_le_left _ _
  have htau_delta : tau < delta :=
    (min_le_right (1 : Real) (delta / 2)).trans_lt
      (half_lt_self hdelta)
  have hgood (s : Real) (hs : s ∈ Set.Icc (0 : Real) tau) : s ∈ U := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    exact hs.2.trans_lt htau_delta
  have hRcont : Continuous (fun x : M => |S.scalar (T : Real) x|) := by
    have hscalar := metricScalar_smooth (I := I) (M := M)
      (S.family.metric (T : Real))
    simpa only [SolutionOn.scalar, SolutionFamily.scalar, SolutionOn.family]
      using hscalar.continuous.abs
  obtain ⟨C0, hC0⟩ := (isCompact_range hRcont).bddAbove
  have hC0x (x : M) : |S.scalar (T : Real) x| ≤ C0 :=
    hC0 ⟨x, rfl⟩
  let C : Real := max 0 C0 + 1
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  refine ⟨tau, htau, htau_one, C, hC, ?_⟩
  intro s hs x
  rw [conjCoeff_apply, abs_neg]
  calc
    |S.scalar ((T : Real) - s) x| =
        |(S.scalar ((T : Real) - s) x - S.scalar (T : Real) x) +
          S.scalar (T : Real) x| := by
      congr 1
      ring
    _ ≤ |S.scalar ((T : Real) - s) x - S.scalar (T : Real) x| +
        |S.scalar (T : Real) x| := abs_add_le _ _
    _ ≤ 1 + C0 := add_le_add (hgood s hs x) (hC0x x)
    _ = C0 + 1 := add_comm _ _
    _ ≤ max 0 C0 + 1 := add_le_add (le_max_right 0 C0) le_rfl
    _ = C := rfl

end DifferentialGeometry.PDE.RicciFlow.Entropy

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/ConjugateHeat/Potential/Basic.lean ======
