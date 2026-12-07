-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Elliptic/ScalarHessGraph.lean, DifferentialGeometry/Analysis/Spectral/Intrinsic/Garding/Scalar/HessianBound.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Elliptic.Lichnerowicz
import Submission.DG.Geometry.Curvature.Bounds.RicciOperatorNorm
import Submission.DG.Analysis.Spectral.Intrinsic.Garding.Scalar.RankZeroRealization
import Submission.DG.Geometry.Connection.MetricCompatibility.Tensor.RankZeroInner
import Submission.DG.Geometry.Curvature.Bochner.OrthonormalFrameTrace
import Submission.DG.Geometry.Operator.Laplacian.LeviCivitaIdentification

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Elliptic/ScalarHessGraph.lean ======
section


open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem scalar_hess_graph
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f),
      ∫ x, chartHessFrobeniusSq (I := I) g f x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) ≤
        (∫ x, (ΔG (I := I) g ⟨_, hf⟩ x) ^ 2
          ∂(riemannianVolumeMeasure (I := I) (M := M) g)) +
        C * ∫ x, normGradSqFun (I := I) g f x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  classical
  obtain ⟨C, hC, hRic⟩ := exists_ricci_bound (I := I) (M := M) g
  refine ⟨C, hC, ?_⟩
  intro f hf
  let fMap : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨f, hf⟩
  let μ : Measure M := riemannianVolumeMeasure (I := I) (M := M) g
  let _ : IsFiniteMeasure μ :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (I := I) (M := M) g
  let Hess : M → ℝ := fun x => chartHessFrobeniusSq (I := I) g f x
  let Ric : M → ℝ := fun x => ricciTensor (I := I) g x
    (gradFun (I := I) g f x) (gradFun (I := I) g f x)
  let Grad : M → ℝ := normGradSqFun (I := I) g f
  let LapSq : M → ℝ := fun x => (ΔG (I := I) g fMap x) ^ 2
  let Cross : M → ℝ := fun x => g.inner x
    (gradFun (I := I) g f x)
    (gradFun (I := I) g (ΔG (I := I) g fMap) x)
  have hΔf : ContMDiff I 𝓘(ℝ, ℝ) ∞ (ΔG (I := I) g fMap) :=
    Δ_g_contMDiff (I := I) g fMap
  let lapMap : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨ΔG (I := I) g fMap, hΔf⟩
  have hHess_cont : Continuous Hess := by
    exact chartHessFrobeniusSq_continuous (I := I) g hf
  have hGrad_cont : Continuous Grad := by
    exact normGradSqFun_continuous (I := I) g hf
  have hLapSq_cont : Continuous LapSq := by
    exact hΔf.continuous.pow 2
  have hCross_cont : Continuous Cross := by
    let Gf : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := gradG (I := I) g fMap
    let GΔf : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := gradG (I := I) g lapMap
    have h := TangentBundle.continuous_g_inner_of_smooth_sections
      (I := I) (M := M) g Gf GΔf
    change Continuous (fun x => g.inner x (Gf x) (GΔf x))
    exact h
  have hRic_cont : Continuous Ric := by
    have hnormLap : Continuous
        (ΔG (I := I) g ⟨_, (normGradSqFun_contMDiff (I := I) g hf)⟩) :=
      (Δ_g_contMDiff (I := I) g ⟨_, (normGradSqFun_contMDiff (I := I) g hf)⟩).continuous
    have heq : Ric = fun x =>
        (ΔG (I := I) g ⟨_, (normGradSqFun_contMDiff (I := I) g hf)⟩ x -
          2 * Hess x - 2 * Cross x) / 2 := by
      funext x
      have hB := bochner_pointwise_concrete_metric (I := I) g hf x
      dsimp only [Ric, Hess, Cross]
      linarith
    rw [heq]
    exact ((hnormLap.sub (continuous_const.mul hHess_cont)).sub
      (continuous_const.mul hCross_cont)).div_const 2
  have integrable_of_cont : ∀ {q : M → ℝ}, Continuous q → Integrable q μ := by
    intro q hq
    exact hq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hHess_int : Integrable Hess μ := integrable_of_cont hHess_cont
  have hRic_int : Integrable Ric μ := integrable_of_cont hRic_cont
  have hGrad_int : Integrable Grad μ := integrable_of_cont hGrad_cont
  have hLapSq_int : Integrable LapSq μ := integrable_of_cont hLapSq_cont
  have hCross_int : Integrable Cross μ := integrable_of_cont hCross_cont
  have hzero :
      ∫ x, ΔG (I := I) g ⟨_, (normGradSqFun_contMDiff (I := I) g hf)⟩ x ∂μ = 0 := by
    exact integral_divergence_eq_zero_of_compact (I := I) g
      (gradG (I := I) g ⟨_, (normGradSqFun_contMDiff (I := I) g hf)⟩)
  have hbochner :
      ∫ x, ΔG (I := I) g ⟨_, (normGradSqFun_contMDiff (I := I) g hf)⟩ x ∂μ =
        ∫ x, (2 * Hess x + 2 * Ric x + 2 * Cross x) ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simpa only [Hess, Ric, Cross] using
      (bochner_pointwise_concrete_metric (I := I) g hf x)
  have hmain :
      0 = 2 * (∫ x, Hess x ∂μ) + 2 * (∫ x, Ric x ∂μ) +
        2 * (∫ x, Cross x ∂μ) := by
    calc
      0 = ∫ x, ΔG (I := I) g ⟨_, (normGradSqFun_contMDiff (I := I) g hf)⟩ x ∂μ := hzero.symm
      _ = ∫ x, (2 * Hess x + 2 * Ric x + 2 * Cross x) ∂μ := hbochner
      _ = 2 * (∫ x, Hess x ∂μ) + 2 * (∫ x, Ric x ∂μ) +
          2 * (∫ x, Cross x ∂μ) := by
        calc
          ∫ x, (2 * Hess x + 2 * Ric x + 2 * Cross x) ∂μ =
              (∫ x, 2 * Hess x + 2 * Ric x ∂μ) +
                ∫ x, 2 * Cross x ∂μ := by
            simpa only [Pi.add_apply] using
              (integral_add
                ((hHess_int.const_mul 2).add (hRic_int.const_mul 2))
                (hCross_int.const_mul 2))
          _ = ((∫ x, 2 * Hess x ∂μ) + ∫ x, 2 * Ric x ∂μ) +
                ∫ x, 2 * Cross x ∂μ := by
            rw [integral_add (hHess_int.const_mul 2) (hRic_int.const_mul 2)]
          _ = 2 * (∫ x, Hess x ∂μ) + 2 * (∫ x, Ric x ∂μ) +
                2 * (∫ x, Cross x ∂μ) := by
            rw [integral_const_mul, integral_const_mul, integral_const_mul]
  have hcross : ∫ x, Cross x ∂μ = -∫ x, LapSq x ∂μ := by
    calc
      ∫ x, Cross x ∂μ =
          ∫ x, g.inner x
            ((gradG (I := I) g lapMap :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
            ((gradG (I := I) g fMap :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x) ∂μ := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
            change g.inner x (gradFun (I := I) g f x)
                (gradFun (I := I) g (ΔG (I := I) g fMap) x) =
              g.inner x
                ((gradG (I := I) g lapMap :
                  Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
                ((gradG (I := I) g fMap :
                  Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
            simp only [grad_g_apply]
            exact g.symm x _ _
      _ = -∫ x, (ΔG (I := I) g fMap x) * (ΔG (I := I) g fMap x) ∂μ :=
        green_first_integral_inner_grad_eq_neg_integral_smul_laplacian
          (I := I) g hΔf hf (HasCompactSupport.of_compactSpace _)
      _ = -∫ x, LapSq x ∂μ := by
        congr 1
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only [LapSq]
        ring
  have hbalance :
      ∫ x, Hess x ∂μ =
        (∫ x, LapSq x ∂μ) - ∫ x, Ric x ∂μ := by
    rw [hcross] at hmain
    linarith
  have hRic_lower : ∀ x : M, -C * Grad x ≤ Ric x := by
    intro x
    have hx := hRic x (gradFun (I := I) g f x)
    have hx' := (abs_le.mp hx).1
    calc
      -C * Grad x = -(C * normGradSqFun (I := I) g f x) := by
        simp only [Grad]
        ring
      _ ≤ Ric x := by
        simpa only [Ric, normGradSqFun_def] using hx'
  have hRic_int_lower :
      -C * (∫ x, Grad x ∂μ) ≤ ∫ x, Ric x ∂μ := by
    have hmono :
        (∫ x, -C * Grad x ∂μ) ≤ ∫ x, Ric x ∂μ :=
      integral_mono_ae (hGrad_int.const_mul (-C)) hRic_int
        (Filter.Eventually.of_forall hRic_lower)
    rwa [integral_const_mul] at hmono
  rw [show riemannianVolumeMeasure (I := I) (M := M) g = μ from rfl]
  change (∫ x, Hess x ∂μ) ≤
    (∫ x, LapSq x ∂μ) + C * ∫ x, Grad x ∂μ
  rw [hbalance]
  linarith

end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/ScalarHessGraph.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Intrinsic/Garding/Scalar/HessianBound.lean ======
section

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem rawLap_repr_delta
    (g : SmoothRiemannianMetric I M)
    (v : TensorHs (I := I) (M := M) g 0 0 2)
    (hv : (Function.support v.coeff).Finite) (x : M) :
    rawTensorConnLap (I := I) g 0 0
        (tensorHsSmoothRepr (I := I) (M := M) v hv).toSection x =
      Tensor0SSpace.toRS0
        ((Tensor0SNabla.tensor0Iso I M x).symm
          (ΔG (I := I) g ⟨_, (reprScalar0_smooth (I := I) (M := M) v hv)⟩ x)) := by
  rw [rawLap_repr_scalar (I := I) (M := M) g v hv x]
  rw [laplacian_levi_eq (I := I) g
    (reprScalar0_smooth (I := I) (M := M) v hv) x]

theorem lap_energy_eq
    (g : SmoothRiemannianMetric I M)
    (v : TensorHs (I := I) (M := M) g 0 0 2)
    (hv : (Function.support v.coeff).Finite) :
    ∫ x, (ΔG (I := I) g ⟨_, (reprScalar0_smooth (I := I) (M := M) v hv)⟩ x) ^ 2
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ‖rawTensorConnLapSmooth (I := I) g 0 0
        (tensorHsSmoothRepr (I := I) (M := M) v hv)‖ ^ 2 := by
  let S : SmoothCcTensor g 0 0 :=
    tensorHsSmoothRepr (I := I) (M := M) v hv
  let L : SmoothCcTensor g 0 0 :=
    rawTensorConnLapSmooth (I := I) g 0 0 S
  change _ = ‖L‖ ^ 2
  rw [SmoothCcTensor.norm_def,
    tensorL2Norm_sq_toFun (I := I) (M := M) g 0 0 L]
  unfold tensorL2Inner
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [L, SmoothCcTensor.toFun_apply,
    rawTensorConnLapSmooth_toSection_apply]
  rw [show rawTensorConnLap (I := I) g 0 0
      (fun y : M => S.toSection y) x =
        Tensor0SSpace.toRS0
          ((Tensor0SNabla.tensor0Iso I M x).symm
            (ΔG (I := I) g ⟨_, (reprScalar0_smooth (I := I) (M := M) v hv)⟩ x)) by
      simpa only [S] using rawLap_repr_delta (I := I) (M := M) g v hv x]
  rw [inner_toRS0_scalar (I := I) (M := M) g x]
  ring

private theorem repr_lap_inner
    (g : SmoothRiemannianMetric I M)
    (v : TensorHs (I := I) (M := M) g 0 0 2)
    (hv : (Function.support v.coeff).Finite) :
    tensorL2Inner (I := I) (M := M) g 0 0
        (rawTensorConnLapSmooth (I := I) g 0 0
          (tensorHsSmoothRepr (I := I) (M := M) v hv)).toFun
        (tensorHsSmoothRepr (I := I) (M := M) v hv).toFun =
      ∫ x, (ΔG (I := I) g ⟨_, (reprScalar0_smooth (I := I) (M := M) v hv)⟩ x) *
        reprScalar0 (I := I) (M := M) v hv x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  unfold tensorL2Inner
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [SmoothCcTensor.toFun_apply,
    rawTensorConnLapSmooth_toSection_apply]
  rw [rawLap_repr_delta (I := I) (M := M) g v hv x]
  have hrepr_x :
      (tensorHsSmoothRepr (I := I) (M := M) v hv).toSection x =
        (Tensor0SField.fromScalarField ∞
          (reprScalar0 (I := I) (M := M) v hv)
          (reprScalar0_smooth (I := I) (M := M) v hv)).toTensorRSField ∞ x := by
    exact congrArg (fun T => T x)
      (repr_eq_lift (I := I) (M := M) v hv).symm
  rw [hrepr_x]
  rw [Tensor0SField.toRS0_eq]
  rw [inner_toRS0_zero (I := I) (M := M) g x]
  have hlap : tensor0SSpaceEvalScalar (𝕜 := ℝ) (I := I) (M := M) x
      ((Tensor0SNabla.tensor0Iso I M x).symm
        (ΔG (I := I) g ⟨_, (reprScalar0_smooth (I := I) (M := M) v hv)⟩ x)) =
      ΔG (I := I) g ⟨_, (reprScalar0_smooth (I := I) (M := M) v hv)⟩ x := by
    exact (Tensor0SNabla.tensor0Iso I M x).apply_symm_apply _
  have hrepr : tensor0SSpaceEvalScalar (𝕜 := ℝ) (I := I) (M := M) x
      (Tensor0SField.fromScalarField ∞
        (reprScalar0 (I := I) (M := M) v hv)
        (reprScalar0_smooth (I := I) (M := M) v hv) x) =
      reprScalar0 (I := I) (M := M) v hv x := by
    rw [Tensor0SSpace.evalScalar_apply]
    change Tensor0SSpace.toModel
      (Tensor0SField.fromScalarField ∞
        (reprScalar0 (I := I) (M := M) v hv)
        (reprScalar0_smooth (I := I) (M := M) v hv) x) Fin.elim0 = _
    exact Tensor0SField.fromScalarField_apply ∞
      (reprScalar0 (I := I) (M := M) v hv)
      (reprScalar0_smooth (I := I) (M := M) v hv) x Fin.elim0
  rw [hlap, hrepr]

theorem grad_energy_eq
    (g : SmoothRiemannianMetric I M)
    (v : TensorHs (I := I) (M := M) g 0 0 2)
    (hv : (Function.support v.coeff).Finite) :
    ∫ x, normGradSqFun (I := I) g
        (reprScalar0 (I := I) (M := M) v hv) x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ‖covGrad (I := I) (M := M) g 0 0
        (tensorHsSmoothRepr (I := I) (M := M) v hv)‖ ^ 2 := by
  let S : SmoothCcTensor g 0 0 :=
    tensorHsSmoothRepr (I := I) (M := M) v hv
  let L : SmoothCcTensor g 0 0 :=
    rawTensorConnLapSmooth (I := I) g 0 0 S
  have hscalar :
      ∫ x, normGradSqFun (I := I) g
          (reprScalar0 (I := I) (M := M) v hv) x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
        -∫ x, reprScalar0 (I := I) (M := M) v hv x *
          ΔG (I := I) g ⟨_, (reprScalar0_smooth (I := I) (M := M) v hv)⟩ x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
    have h := green_first_integral_inner_grad_eq_neg_integral_smul_laplacian
      (I := I) g
      (reprScalar0_smooth (I := I) (M := M) v hv)
      (reprScalar0_smooth (I := I) (M := M) v hv)
      (HasCompactSupport.of_compactSpace _)
    change ∫ x, normGradSqFun (I := I) g
        (reprScalar0 (I := I) (M := M) v hv) x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      -∫ x, reprScalar0 (I := I) (M := M) v hv x *
        ΔG (I := I) g ⟨_, (reprScalar0_smooth (I := I) (M := M) v hv)⟩ x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) at h
    exact h
  have htensor :
      ‖covGrad (I := I) (M := M) g 0 0 S‖ ^ 2 =
        -tensorL2Inner (I := I) (M := M) g 0 0 L.toFun S.toFun := by
    rw [SmoothCcTensor.norm_def,
      tensorL2Norm_sq_toFun (I := I) (M := M) g 0 1
        (covGrad (I := I) (M := M) g 0 0 S)]
    simpa only [L] using
      (tensorL2Inner_covGrad_self_eq_neg_rawConnLap_inner_covariantTensor
        (I := I) (M := M) g 0 S)
  calc
    ∫ x, normGradSqFun (I := I) g
        (reprScalar0 (I := I) (M := M) v hv) x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
        -∫ x, reprScalar0 (I := I) (M := M) v hv x *
          ΔG (I := I) g ⟨_, (reprScalar0_smooth (I := I) (M := M) v hv)⟩ x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) := hscalar
    _ = -∫ x, (ΔG (I := I) g ⟨_, (reprScalar0_smooth (I := I) (M := M) v hv)⟩ x) *
          reprScalar0 (I := I) (M := M) v hv x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
      congr 1
      exact integral_congr_ae
        (Filter.Eventually.of_forall fun x => mul_comm _ _)
    _ = -tensorL2Inner (I := I) (M := M) g 0 0 L.toFun S.toFun := by
      rw [← repr_lap_inner (I := I) (M := M) g v hv]
    _ = ‖covGrad (I := I) (M := M) g 0 0 S‖ ^ 2 := htensor.symm

theorem lap_energy_le
    (g : SmoothRiemannianMetric I M)
    (v : TensorHs (I := I) (M := M) g 0 0 2)
    (hv : (Function.support v.coeff).Finite) :
    ∫ x, (ΔG (I := I) g ⟨_, (reprScalar0_smooth (I := I) (M := M) v hv)⟩ x) ^ 2
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) ≤ ‖v‖ ^ 2 := by
  rw [lap_energy_eq (I := I) (M := M) g v hv]
  have hL := rawLap_repr_norm (I := I) (M := M) g v hv
  rw [SmoothCcTensor.norm_toL2] at hL
  nlinarith [norm_nonneg
    (rawTensorConnLapSmooth (I := I) g 0 0
      (tensorHsSmoothRepr (I := I) (M := M) v hv)), norm_nonneg v]

theorem grad_energy_le
    (g : SmoothRiemannianMetric I M)
    (v : TensorHs (I := I) (M := M) g 0 0 2)
    (hv : (Function.support v.coeff).Finite) :
    ∫ x, normGradSqFun (I := I) g
        (reprScalar0 (I := I) (M := M) v hv) x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) ≤ ‖v‖ ^ 2 := by
  rw [grad_energy_eq (I := I) (M := M) g v hv]
  have hG := grad_repr_norm (I := I) (M := M) g v hv
  rw [SmoothCcTensor.norm_toL2] at hG
  nlinarith [norm_nonneg
    (covGrad (I := I) (M := M) g 0 0
      (tensorHsSmoothRepr (I := I) (M := M) v hv)), norm_nonneg v]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem du_normSq
    (g : SmoothRiemannianMetric I M)
    {f : M -> Real} (hf : ContMDiff I 𝓘(Real, Real) ∞ f) (x : M) :
    normSq0S (I := I) g x 1 (duSec (I := I) f hf x) =
      normGradSqFun (I := I) g f x := by
  rw [duSec_apply, normSq0S_eq_inner,
    inner0S_differential1FormFun_pair_eq_grad_inner]
  rfl

theorem du_energy_le
    (g : SmoothRiemannianMetric I M)
    (v : TensorHs (I := I) (M := M) g 0 0 2)
    (hv : (Function.support v.coeff).Finite) :
    ∫ x, normSq0S (I := I) g x 1
        (duSec (I := I)
          (reprScalar0 (I := I) (M := M) v hv)
          (reprScalar0_smooth (I := I) (M := M) v hv) x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) ≤ ‖v‖ ^ 2 := by
  simpa only [du_normSq] using grad_energy_le (I := I) (M := M) g v hv

theorem hess_energy_le
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (v : TensorHs (I := I) (M := M) g 0 0 2)
        (hv : (Function.support v.coeff).Finite),
        ∫ x, chartHessFrobeniusSq (I := I) g
            (reprScalar0 (I := I) (M := M) v hv) x
            ∂(riemannianVolumeMeasure (I := I) (M := M) g) ≤
          C * ‖v‖ ^ 2 := by
  obtain ⟨C, hC, hgraph⟩ :=
    DifferentialGeometry.Analysis.Laplacian.scalar_hess_graph
      (I := I) (M := M) g
  refine ⟨1 + C, by linarith, ?_⟩
  intro v hv
  have hgraph' := hgraph
    (f := reprScalar0 (I := I) (M := M) v hv)
    (reprScalar0_smooth (I := I) (M := M) v hv)
  have hlap := lap_energy_le (I := I) (M := M) g v hv
  have hgrad := grad_energy_le (I := I) (M := M) g v hv
  calc
    ∫ x, chartHessFrobeniusSq (I := I) g
        (reprScalar0 (I := I) (M := M) v hv) x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) ≤
        (∫ x, (ΔG (I := I) g ⟨_, (reprScalar0_smooth (I := I) (M := M) v hv)⟩ x) ^ 2
            ∂(riemannianVolumeMeasure (I := I) (M := M) g)) +
          C * ∫ x, normGradSqFun (I := I) g
            (reprScalar0 (I := I) (M := M) v hv) x
            ∂(riemannianVolumeMeasure (I := I) (M := M) g) := hgraph'
    _ ≤ ‖v‖ ^ 2 + C * ‖v‖ ^ 2 :=
      add_le_add hlap (mul_le_mul_of_nonneg_left hgrad hC)
    _ = (1 + C) * ‖v‖ ^ 2 := by ring

theorem hessSec_energy_le
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (v : TensorHs (I := I) (M := M) g 0 0 2)
        (hv : (Function.support v.coeff).Finite),
        ∫ x, normSq0S (I := I) g x 2
            (leviHessSec (I := I) g
              (reprScalar0 (I := I) (M := M) v hv)
              (reprScalar0_smooth (I := I) (M := M) v hv) x)
            ∂(riemannianVolumeMeasure (I := I) (M := M) g) ≤
          C * ‖v‖ ^ 2 := by
  obtain ⟨C, hC, hess⟩ := hess_energy_le (I := I) (M := M) g
  refine ⟨C, hC, ?_⟩
  intro v hv
  simpa only [hessSec_normSq] using hess v hv

end Spectral
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Intrinsic/Garding/Scalar/HessianBound.lean ======
