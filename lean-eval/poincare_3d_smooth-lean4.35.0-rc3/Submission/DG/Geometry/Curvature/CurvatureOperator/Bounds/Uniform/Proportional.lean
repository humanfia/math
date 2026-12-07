-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Curvature/CurvatureOperator/TensorAction/UnitEvaluation.lean, DifferentialGeometry/Geometry/Curvature/CurvatureOperator/Bounds/Uniform/FrameEnergy.lean, DifferentialGeometry/Geometry/Curvature/CurvatureOperator/Bounds/Uniform/Proportional.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Connection.ChartTensorNabla.Agreement.Tensor0SRSCovariantDerivativeAgreement
import Submission.DG.Geometry.Connection.TensorNabla.Curvature.Tensor0S
import Submission.DG.Geometry.Curvature.CurvatureOperator.Identities.TensorCommutator
import Submission.DG.Geometry.Curvature.CurvatureOperator.Bounds.Uniform.OperatorNorm
import Submission.DG.Geometry.Curvature.CurvatureOperator.Bounds.Tensor.FiberNorm
import Mathlib.Topology.Order.Compact
import Submission.DG.Geometry.Metric.TensorInner.FiberNorm.Inner
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.Defs

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Curvature/CurvatureOperator/TensorAction/UnitEvaluation.lean ======
section


open DifferentialGeometry.TensorMetric
  (coframeS
    coframeS_apply
    dualTensorFrameS
    dualTensorFrameS_apply
    fiberNormSqComponent
    fiberNormSqSummand
    riemannianFiberNormSq
    riemannianFiberNormSq_eq_sum_componentRS_sq
    tensor00Scalar)

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Connection


noncomputable section


open Bundle Manifold Set FiberBundle NormedSpace Filter CovariantDerivative
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Geometry
namespace Curvature

open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor0SNabla
    DifferentialGeometry.TensorRSNabla

variable {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M]

private local instance tensor0SModelNormedSpace_local {s : ℕ} :
    NormedSpace ℝ (Tensor0SModel s ℝ E) :=
  Tensor0SBundle.tensor0SModelNormedSpace s

private local instance tensor0SModelNormedAddCommGroup_local {s : ℕ} :
    NormedAddCommGroup (Tensor0SModel s ℝ E) := inferInstance

omit [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
    [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] in
private lemma metric_inner_self_nonneg' (g : SmoothRiemannianMetric I M) (x : M)
    (v : TangentSpace I x) : 0 ≤ g.inner x v v := by
  rcases eq_or_ne v 0 with hv0 | hv0
  · rw [hv0]; simp
  · exact (g.pos x v hv0).le

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] in
private lemma exists_smooth_tensor0S_section_eq (t : ℕ) (x : M) (T₀ : Tensor0SSpace t I x) :
    ∃ A : Π b : M, Tensor0SSpace t I b, A x = T₀ ∧
      ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel t ℝ E)) ∞
        (fun b => TotalSpace.mk' (Tensor0SModel t ℝ E)
          (E := fun z : M => Tensor0SSpace t I z) b (A b)) := by
  let _ : TopologicalSpace (TotalSpace (Tensor0SModel t ℝ E) (fun y : M => Tensor0SSpace t I y)) :=
    tensor0SBundleTopology t
  let _ : FiberBundle (Tensor0SModel t ℝ E) (fun y : M => Tensor0SSpace t I y) :=
    tensor0SBundleFiber t
  let _ : VectorBundle ℝ (Tensor0SModel t ℝ E) (fun y : M => Tensor0SSpace t I y) :=
    tensor0SBundle_vector t
  let _ : ContMDiffVectorBundle (∞ : WithTop ℕ∞) (Tensor0SModel t ℝ E)
      (fun y : M => Tensor0SSpace t I y) I := tensor0SBundle_smooth ∞ t
  exact ⟨smoothExtensionFiber (I := I) (F := Tensor0SModel t ℝ E)
      (V := fun b => Tensor0SSpace t I b) x T₀,
    smoothExtensionFiber_eq (I := I) (F := Tensor0SModel t ℝ E)
      (V := fun b => Tensor0SSpace t I b) x T₀,
    smoothExtensionFiber_contMDiff (I := I) (F := Tensor0SModel t ℝ E)
      (V := fun b => Tensor0SSpace t I b) x T₀⟩

omit [CompactSpace M] [I.Boundaryless] in
omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma tensorRSCov_toFun_unitEval (g : SmoothRiemannianMetric I M) (t : ℕ)
    (τ : Π y : M, TensorRSSpace 0 t I y) (x : M) (v : TangentSpace I x)
    (hτ : MDifferentiableAt I (I.prod 𝓘(ℝ, TensorRSModel 0 t ℝ E))
      (fun y : M => TotalSpace.mk' (TensorRSModel 0 t ℝ E)
        (E := fun z : M => TensorRSSpace 0 t I z) y (τ y)) x) :
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace t I x from
        tensorRSCovariantDerivative I M 0 t (LeviCivita (I := I) g) τ x v)
        (unitZeroSec (I := I) (M := M) x) =
      tensor0SCovariantDerivative I M t (LeviCivita (I := I) g)
        (fun y : M => (show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace t I y from τ y)
          (unitZeroSec (I := I) (M := M) y)) x v := by
  have hunit : MDifferentiableAt I (I.prod 𝓘(ℝ, Tensor0SModel 0 ℝ E))
      (fun y : M => TotalSpace.mk' (Tensor0SModel 0 ℝ E)
        (E := fun z : M => Tensor0SSpace 0 I z) y (unitZeroSec (I := I) (M := M) y)) x :=
    ((unitZeroSec (I := I) (M := M)).contMDiff x).mdifferentiableAt (by simp)
  have hV : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) y
        ((smoothExtensionTangent (I := I) x v) y)) x :=
    ((smoothExtensionTangent_contMDiff (I := I) x v) x).mdifferentiableAt (by simp)
  have hkey := tensorRSCovariantDerivative_apply_of_mdifferentiableAt (I := I) (M := M) 0 t
    (LeviCivita (I := I) g) τ (fun y => unitZeroSec (I := I) (M := M) y)
    (smoothExtensionTangent (I := I) x v) hτ hunit hV
  rw [smoothExtensionTangent_eq (I := I) x v] at hkey
  rw [hkey]
  rw [show tensor0SCovariantDerivative I M 0 (LeviCivita (I := I) g)
        (fun y => unitZeroSec (I := I) (M := M) y) x v = 0 from
    tensor0SCovariantDerivative_unitZero_eq_zero (I := I) (M := M)
      (LeviCivita (I := I) g) x v]
  rw [map_zero, sub_zero]

omit [CompactSpace M] [I.Boundaryless] in
omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma riemannSec_tensorRSCov_unitEval (g : SmoothRiemannianMetric I M) (t : ℕ)
    (X W : Π y : M, TangentSpace I y)
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% X))
    (hW : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% W))
    (τ : Π y : M, TensorRSSpace 0 t I y)
    (hτ : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 0 t ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (TensorRSModel 0 t ℝ E)
        (E := fun z : M => TensorRSSpace 0 t I z) y (τ y)))
    (x : M) :
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace t I x from
        riemannSec (tensorCov (I := I) g 0 t) X W τ x)
        (unitZeroSec (I := I) (M := M) x) =
      riemannSec (tensor0SCovariantDerivative I M t (LeviCivita (I := I) g)) X W
        (fun y : M => (show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace t I y from τ y)
          (unitZeroSec (I := I) (M := M) y)) x := by
  classical
  let _ : TopologicalSpace (TotalSpace (TensorRSModel 0 t ℝ E)
      (fun y : M => TensorRSSpace 0 t I y)) := tensorRSBundleTopology 0 t
  let _ : FiberBundle (TensorRSModel 0 t ℝ E) (fun y : M => TensorRSSpace 0 t I y) :=
    tensorRSBundleFiber 0 t
  let _ : VectorBundle ℝ (TensorRSModel 0 t ℝ E) (fun y : M => TensorRSSpace 0 t I y) :=
    tensorRSBundle_vector 0 t
  let _ : ContMDiffVectorBundle (∞ : WithTop ℕ∞) (TensorRSModel 0 t ℝ E)
      (fun y : M => TensorRSSpace 0 t I y) I := tensorRSBundle_smooth ∞ 0 t
  set cov := tensorCov (I := I) g 0 t with hcov_def
  set covS := tensor0SCovariantDerivative I M t (LeviCivita (I := I) g) with hcovS_def
  set A : Π y : M, Tensor0SSpace t I y :=
    fun y => (show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace t I y from τ y)
      (unitZeroSec (I := I) (M := M) y) with hA_def
  have hτ_at : ∀ y : M, MDifferentiableAt I (I.prod 𝓘(ℝ, TensorRSModel 0 t ℝ E))
      (fun z : M => TotalSpace.mk' (TensorRSModel 0 t ℝ E)
        (E := fun w : M => TensorRSSpace 0 t I w) z (τ z)) y :=
    fun y => (hτ y).mdifferentiableAt (by simp)
  have hτ_succ : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 0 t ℝ E)) ((∞ : WithTop ℕ∞) + 1)
      (fun y : M => TotalSpace.mk' (TensorRSModel 0 t ℝ E)
        (E := fun z : M => TensorRSSpace 0 t I z) y (τ y)) := by
    have h_le : ((∞ : WithTop ℕ∞) + 1) ≤ ∞ := by rw [ENat.coe_top_add_one]
    exact hτ.of_le h_le
  have hcovApply_unit : ∀ (Z : Π y : M, TangentSpace I y),
      ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Z) →
      (fun y : M => (show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace t I y from
          covApply cov Z τ y) (unitZeroSec (I := I) (M := M) y)) =
        covApply covS Z A := by
    intro Z _hZ
    funext y
    have := tensorRSCov_toFun_unitEval (I := I) (M := M) g t τ y (Z y) (hτ_at y)
    rw [covApply_apply, covApply_apply]
    exact this
  have hX_at := (hX x).mdifferentiableAt (by simp)
  have hW_at := (hW x).mdifferentiableAt (by simp)
  rw [riemannSec_def, riemannSec_def]
  rw [sub_apply, sub_apply]
  congr 1
  · congr 1
    · have hWτ_at : MDifferentiableAt I (I.prod 𝓘(ℝ, TensorRSModel 0 t ℝ E))
          (fun z : M => TotalSpace.mk' (TensorRSModel 0 t ℝ E)
            (E := fun w : M => TensorRSSpace 0 t I w) z (covApply cov W τ z)) x := by
        have := covApply_mdifferentiableAt_local (cov := cov) (X := W) (Z := τ) (x := x)
          hW_at hτ_succ
        exact this
      have hstep := tensorRSCov_toFun_unitEval (I := I) (M := M) g t (covApply cov W τ) x (X x)
        hWτ_at
      rw [hstep, hcovApply_unit W hW]
    · have hXτ_at : MDifferentiableAt I (I.prod 𝓘(ℝ, TensorRSModel 0 t ℝ E))
          (fun z : M => TotalSpace.mk' (TensorRSModel 0 t ℝ E)
            (E := fun w : M => TensorRSSpace 0 t I w) z (covApply cov X τ z)) x := by
        have := covApply_mdifferentiableAt_local (cov := cov) (X := X) (Z := τ) (x := x)
          hX_at hτ_succ
        exact this
      have hstep := tensorRSCov_toFun_unitEval (I := I) (M := M) g t (covApply cov X τ) x (W x)
        hXτ_at
      rw [hstep, hcovApply_unit X hX]
  · have hstep := tensorRSCov_toFun_unitEval (I := I) (M := M) g t τ x
      (VectorField.mlieBracket I X W x) (hτ_at x)
    rw [hstep]

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem riemannOp_tensorCov_unitScalarRSLift_unitEval
    (g : SmoothRiemannianMetric I M) (t : ℕ) (x : M) (v w : TangentSpace I x)
    (T₀ : Tensor0SSpace t I x) :
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace t I x from
        riemannOp (tensorCov (I := I) g 0 t) x v w
          (unitScalarRSLift (I := I) (M := M) x T₀))
        (unitZeroSec (I := I) (M := M) x) =
      riemannOp (tensor0SCovariantDerivative I M t (LeviCivita (I := I) g)) x v w T₀ := by
  classical
  let _ : TopologicalSpace (TotalSpace (Tensor0SModel t ℝ E)
      (fun y : M => Tensor0SSpace t I y)) := tensor0SBundleTopology t
  let _ : FiberBundle (Tensor0SModel t ℝ E) (fun y : M => Tensor0SSpace t I y) :=
    tensor0SBundleFiber t
  let _ : VectorBundle ℝ (Tensor0SModel t ℝ E) (fun y : M => Tensor0SSpace t I y) :=
    tensor0SBundle_vector t
  let _ : ContMDiffVectorBundle (∞ : WithTop ℕ∞) (Tensor0SModel t ℝ E)
      (fun y : M => Tensor0SSpace t I y) I := tensor0SBundle_smooth ∞ t
  obtain ⟨A, hAx, hA_smooth⟩ := exists_smooth_tensor0S_section_eq (I := I) (M := M) t x T₀
  set Sig : Π y : M, TensorRSSpace 0 t I y :=
    unitScalarRSLiftSection (I := I) (M := M) A with hSig_def
  have hSig_smooth : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 0 t ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (TensorRSModel 0 t ℝ E)
        (E := fun z : M => TensorRSSpace 0 t I z) y (Sig y)) :=
    contMDiff_unitScalarRSLiftSection (I := I) (M := M) A hA_smooth
  set X : Π y : M, TangentSpace I y := smoothExtensionTangent (I := I) x v with hX_def
  set W : Π y : M, TangentSpace I y := smoothExtensionTangent (I := I) x w with hW_def
  have hX_smooth : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% X) :=
    smoothExtensionTangent_contMDiff (I := I) x v
  have hW_smooth : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% W) :=
    smoothExtensionTangent_contMDiff (I := I) x w
  have hXx : X x = v := smoothExtensionTangent_eq (I := I) x v
  have hWx : W x = w := smoothExtensionTangent_eq (I := I) x w
  have hSigx : Sig x = unitScalarRSLift (I := I) (M := M) x T₀ := by
    rw [hSig_def, unitScalarRSLiftSection_apply, hAx]
  have hRS : riemannOp (tensorCov (I := I) g 0 t) x v w
        (unitScalarRSLift (I := I) (M := M) x T₀) =
      riemannSec (tensorCov (I := I) g 0 t) X W Sig x := by
    rw [← hXx, ← hWx, ← hSigx]
    exact riemannOp_apply_smooth (cov := tensorCov (I := I) g 0 t) hX_smooth hW_smooth hSig_smooth
  rw [hRS]
  rw [riemannSec_tensorRSCov_unitEval (I := I) (M := M) g t X W hX_smooth hW_smooth Sig hSig_smooth
    x]
  have hSig_unit : (fun y : M => (show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace t I y from Sig y)
        (unitZeroSec (I := I) (M := M) y)) = A := by
    funext y
    rw [hSig_def]
    exact unitScalarRSLiftSection_apply_unit (I := I) (M := M) A y
  rw [hSig_unit]
  rw [← riemannOp_apply_smooth (cov := tensor0SCovariantDerivative I M t (LeviCivita (I := I) g))
    hX_smooth hW_smooth hA_smooth]
  rw [hXx, hWx, hAx]

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem riemannOp_tensor0SCov_coframeS_apply_eval
    (g : SmoothRiemannianMetric I M) (t : ℕ) (x : M) (v w : TangentSpace I x)
    {n : ℕ} (e : Fin n → TangentSpace I x) (J : Fin t → Fin n)
    (u : Fin t → TangentSpace I x) :
    Tensor0SSpace.eval
        (riemannOp (tensor0SCovariantDerivative I M t (LeviCivita (I := I) g)) x v w
          (coframeS (I := I) (M := M) g x t e J)) u =
      - ∑ k : Fin t,
          ∏ s : Fin t, g.inner x (e (J s))
            (Function.update u k
              (riemannOp (cov := LeviCivita (I := I) g) x v w (u k)) s) := by
  classical
  set X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ContMDiffSection.mk (smoothExtensionTangent (I := I) x v)
      (smoothExtensionTangent_contMDiff (I := I) x v) with hX_def
  set W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ContMDiffSection.mk (smoothExtensionTangent (I := I) x w)
      (smoothExtensionTangent_contMDiff (I := I) x w) with hW_def
  have hXx : (X : Π b : M, TangentSpace I b) x = v := smoothExtensionTangent_eq (I := I) x v
  have hWx : (W : Π b : M, TangentSpace I b) x = w := smoothExtensionTangent_eq (I := I) x w
  obtain ⟨A, hAx, hA_smooth⟩ :=
    exists_smooth_tensor0S_section_eq (I := I) (M := M) t x (coframeS (I := I) (M := M) g x t e J)
  have hop : riemannOp (tensor0SCovariantDerivative I M t (LeviCivita (I := I) g)) x v w
        (coframeS (I := I) (M := M) g x t e J) =
      riemannSec (tensor0SCovariantDerivative I M t (LeviCivita (I := I) g))
        (fun b => X b) (fun b => W b) A x := by
    rw [← hXx, ← hWx, ← hAx]
    exact riemannOp_apply_smooth
      (cov := tensor0SCovariantDerivative I M t (LeviCivita (I := I) g))
      (smoothExtensionTangent_contMDiff (I := I) x v)
      (smoothExtensionTangent_contMDiff (I := I) x w) hA_smooth
  rw [hop]
  rw [riemannSec_tensor0SCov_apply_eval (I := I) g t X W A hA_smooth x u]
  congr 1
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hbase : riemannSec (LeviCivita (I := I) g) (fun b => X b) (fun b => W b)
        (fun b => smoothExtensionTangent (I := I) x (u k) b) x =
      riemannOp (cov := LeviCivita (I := I) g) x v w (u k) := by
    rw [riemannSec_eq_riemannOp_smooth (cov := LeviCivita (I := I) g)
      (X := fun b => X b) (Y := fun b => W b)
      (Z := fun b => smoothExtensionTangent (I := I) x (u k) b)
      (X.contMDiff) (W.contMDiff)
      (smoothExtensionTangent_contMDiff (I := I) x (u k))]
    rw [hXx, hWx, smoothExtensionTangent_eq (I := I) x (u k)]
  change Tensor0SSpace.toModel (A x)
      (Function.update u k (riemannSec (LeviCivita (I := I) g) (fun b => X b) (fun b => W b)
        (fun b => smoothExtensionTangent (I := I) x (u k) b) x)) = _
  rw [hAx]
  rw [show Tensor0SSpace.toModel (coframeS (I := I) (M := M) g x t e J)
        (Function.update u k (riemannSec (LeviCivita (I := I) g) (fun b => X b) (fun b => W b)
          (fun b => smoothExtensionTangent (I := I) x (u k) b) x)) =
      coframeS (I := I) (M := M) g x t e J
        (Function.update u k (riemannSec (LeviCivita (I := I) g) (fun b => X b) (fun b => W b)
          (fun b => smoothExtensionTangent (I := I) x (u k) b) x)) from rfl]
  rw [coframeS_apply]
  refine Finset.prod_congr rfl (fun s _ => ?_)
  rw [hbase]

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem abs_toModel_riemannOp_tensor0SCov_coframeS_le
    (g : SmoothRiemannianMetric I M) (t : ℕ) (x : M) (v w : TangentSpace I x)
    {n : ℕ} (e : Fin n → TangentSpace I x) (J : Fin t → Fin n)
    (m : Fin t → TangentSpace I x)
    (Kbase : ℝ) (hKbase : 0 ≤ Kbase)
    (hKb : ∀ (a b c : TangentSpace I x),
      g.inner x (riemannOp (cov := LeviCivita (I := I) g) x a b c)
          (riemannOp (cov := LeviCivita (I := I) g) x a b c) ≤
        Kbase * g.inner x a a * g.inner x b b * g.inner x c c)
    (hvv : g.inner x v v ≤ 1) (hww : g.inner x w w ≤ 1)
    (horth : ∀ i j : Fin n, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0)
    (hm : ∀ s : Fin t, g.inner x (m s) (m s) ≤ 1) :
    |Tensor0SSpace.eval
        (riemannOp (tensor0SCovariantDerivative I M t (LeviCivita (I := I) g)) x v w
          (coframeS (I := I) (M := M) g x t e J)) m| ≤
      (t : ℝ) * Real.sqrt Kbase := by
  classical
  let cd : InnerProductSpace.Core ℝ (TangentSpace I x) := g.toRiemannianMetric.toCore x
  have hc : ContinuousAt (fun z : TangentSpace I x => cd.inner z z) 0 :=
    g.toRiemannianMetric.continuousAt x
  have hbnd : Bornology.IsVonNBounded ℝ {z : TangentSpace I x |
      RCLike.re (cd.inner z z) < 1} := g.toRiemannianMetric.isVonNBounded x
  let _ : NormedAddCommGroup (TangentSpace I x) :=
    cd.toNormedAddCommGroupOfTopology hc hbnd
  let _ : InnerProductSpace ℝ (TangentSpace I x) :=
    InnerProductSpace.ofCoreOfTopology cd hc hbnd
  have hinner_eq : ∀ a b : TangentSpace I x, (inner ℝ a b : ℝ) = g.inner x a b := fun _ _ => rfl
  have hnorm_sq : ∀ a : TangentSpace I x, ‖a‖ ^ 2 = g.inner x a a := by
    intro a; rw [← hinner_eq a a]; exact (real_inner_self_eq_norm_sq a).symm
  have he_unit : ∀ i : Fin n, ‖e i‖ ≤ 1 := by
    intro i
    have h1 : ‖e i‖ ^ 2 = 1 := by rw [hnorm_sq (e i), horth i i, ite_eq_left rfl]
    nlinarith [norm_nonneg (e i), sq_nonneg (‖e i‖ - 1), h1]
  have hm_unit : ∀ s : Fin t, ‖m s‖ ≤ 1 := by
    intro s
    have h1 : ‖m s‖ ^ 2 ≤ 1 := by rw [hnorm_sq (m s)]; exact hm s
    nlinarith [norm_nonneg (m s), h1]
  have hcurv_norm : ∀ s : Fin t,
      ‖riemannOp (cov := LeviCivita (I := I) g) x v w (m s)‖ ≤ Real.sqrt Kbase := by
    intro s
    have hg := hKb v w (m s)
    rw [← hnorm_sq] at hg
    have hbound : ‖riemannOp (cov := LeviCivita (I := I) g) x v w (m s)‖ ^ 2 ≤ Kbase := by
      refine le_trans hg ?_
      have hvv' : 0 ≤ g.inner x v v := metric_inner_self_nonneg' (I := I) g x v
      have hww' : 0 ≤ g.inner x w w := metric_inner_self_nonneg' (I := I) g x w
      have hmm' : 0 ≤ g.inner x (m s) (m s) := metric_inner_self_nonneg' (I := I) g x (m s)
      calc Kbase * g.inner x v v * g.inner x w w * g.inner x (m s) (m s)
          ≤ Kbase * 1 * 1 * 1 := by
            apply mul_le_mul
            · apply mul_le_mul
              · exact mul_le_mul_of_nonneg_left hvv hKbase
              · exact hww
              · exact hww'
              · exact mul_nonneg hKbase zero_le_one
            · exact hm s
            · exact hmm'
            · exact mul_nonneg (mul_nonneg hKbase zero_le_one) zero_le_one
        _ = Kbase := by ring
    calc ‖riemannOp (cov := LeviCivita (I := I) g) x v w (m s)‖
        = Real.sqrt (‖riemannOp (cov := LeviCivita (I := I) g) x v w (m s)‖ ^ 2) := by
          rw [Real.sqrt_sq (norm_nonneg _)]
      _ ≤ Real.sqrt Kbase := Real.sqrt_le_sqrt hbound
  have hsummand : ∀ k : Fin t,
      |∏ s : Fin t, g.inner x (e (J s))
        (Function.update m k
          (riemannOp (cov := LeviCivita (I := I) g) x v w (m k)) s)| ≤
        Real.sqrt Kbase := by
    intro k
    rw [Finset.abs_prod]
    have hsplit : ∏ s : Fin t, |g.inner x (e (J s))
          (Function.update m k
            (riemannOp (cov := LeviCivita (I := I) g) x v w (m k)) s)| =
        |g.inner x (e (J k))
            (riemannOp (cov := LeviCivita (I := I) g) x v w (m k))| *
          ∏ s ∈ Finset.univ.erase k, |g.inner x (e (J s)) (m s)| := by
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k)]
      rw [Function.update_self]
      rw [mul_comm]
      congr 1
      refine Finset.prod_congr rfl (fun s hs => ?_)
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]
    rw [hsplit]
    have hk_le : |g.inner x (e (J k))
        (riemannOp (cov := LeviCivita (I := I) g) x v w (m k))| ≤ Real.sqrt Kbase := by
      rw [← hinner_eq (e (J k)) (riemannOp (cov := LeviCivita (I := I) g) x v w (m k))]
      refine le_trans (abs_real_inner_le_norm (e (J k)) _) ?_
      calc ‖e (J k)‖ * ‖riemannOp (cov := LeviCivita (I := I) g) x v w (m k)‖
          ≤ 1 * Real.sqrt Kbase :=
            mul_le_mul (he_unit (J k)) (hcurv_norm k) (norm_nonneg _) zero_le_one
        _ = Real.sqrt Kbase := one_mul _
    have hrest_le : ∏ s ∈ Finset.univ.erase k, |g.inner x (e (J s)) (m s)| ≤ 1 := by
      refine Finset.prod_le_one₀ (fun s _ => abs_nonneg _) (fun s _ => ?_)
      rw [← hinner_eq (e (J s)) (m s)]
      refine le_trans (abs_real_inner_le_norm (e (J s)) (m s)) ?_
      calc ‖e (J s)‖ * ‖m s‖ ≤ 1 * 1 :=
            mul_le_mul (he_unit (J s)) (hm_unit s) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    calc |g.inner x (e (J k)) (riemannOp (cov := LeviCivita (I := I) g) x v w (m k))| *
          ∏ s ∈ Finset.univ.erase k, |g.inner x (e (J s)) (m s)|
        ≤ Real.sqrt Kbase * 1 :=
          mul_le_mul hk_le hrest_le (Finset.prod_nonneg (fun s _ => abs_nonneg _))
            (Real.sqrt_nonneg _)
      _ = Real.sqrt Kbase := mul_one _
  rw [riemannOp_tensor0SCov_coframeS_apply_eval (I := I) (M := M) g t x v w e J m]
  rw [abs_neg]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  calc ∑ k : Fin t, |∏ s : Fin t, g.inner x (e (J s))
        (Function.update m k
          (riemannOp (cov := LeviCivita (I := I) g) x v w (m k)) s)|
      ≤ ∑ _k : Fin t, Real.sqrt Kbase := Finset.sum_le_sum (fun k _ => hsummand k)
    _ = (t : ℝ) * Real.sqrt Kbase := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem riemannianFiberNormSq_riemannOp_tensorCov_dualTensorFrameS_le
    (g : SmoothRiemannianMetric I M) (t : ℕ) (x : M)
    {n : ℕ} (e : Fin n → TangentSpace I x) (i j : Fin n) (J : Fin t → Fin n)
    (Kbase : ℝ) (hKbase : 0 ≤ Kbase)
    (hKb : ∀ (a b c : TangentSpace I x),
      g.inner x (riemannOp (cov := LeviCivita (I := I) g) x a b c)
          (riemannOp (cov := LeviCivita (I := I) g) x a b c) ≤
        Kbase * g.inner x a a * g.inner x b b * g.inner x c c)
    (horth : ∀ i j : Fin n, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0) :
    riemannianFiberNormSq (I := I) (M := M) g 0 t x
        (riemannOp (tensorCov (I := I) g 0 t) x (e i) (e j)
          (dualTensorFrameS (I := I) (M := M) g x t e J)) ≤
      (Module.finrank ℝ E : ℝ) ^ t * ((t : ℝ) * Real.sqrt Kbase) ^ 2 := by
  classical
  have hii : g.inner x (e i) (e i) ≤ 1 := by rw [horth i i, ite_eq_left rfl]
  have hjj : g.inner x (e j) (e j) ≤ 1 := by rw [horth j j, ite_eq_left rfl]
  let cd : InnerProductSpace.Core ℝ (TangentSpace I x) := g.toRiemannianMetric.toCore x
  have hc : ContinuousAt (fun z : TangentSpace I x => cd.inner z z) 0 :=
    g.toRiemannianMetric.continuousAt x
  have hbnd : Bornology.IsVonNBounded ℝ {z : TangentSpace I x |
      RCLike.re (cd.inner z z) < 1} := g.toRiemannianMetric.isVonNBounded x
  let _ : NormedAddCommGroup (TangentSpace I x) :=
    cd.toNormedAddCommGroupOfTopology hc hbnd
  let _ : InnerProductSpace ℝ (TangentSpace I x) :=
    InnerProductSpace.ofCoreOfTopology cd hc hbnd
  set nb : ℕ := Module.finrank ℝ (TangentSpace I x) with hnb_def
  set eob : OrthonormalBasis (Fin nb) ℝ (TangentSpace I x) := stdOrthonormalBasis ℝ _ with heob_def
  set eb : Fin nb → TangentSpace I x := fun a => eob a with heb_def
  set K₀ : Fin 0 → Fin nb := fun a => a.elim0 with hK₀
  have hinner_eq : ∀ a b : TangentSpace I x, (inner ℝ a b : ℝ) = g.inner x a b := fun _ _ => rfl
  have hnbE : nb = Module.finrank ℝ E := rfl
  have horthb : ∀ a b : Fin nb, g.inner x (eb a) (eb b) = if a = b then (1 : ℝ) else 0 := by
    intro a b
    have hite := (orthonormal_iff_ite (𝕜 := ℝ) (E := TangentSpace I x)).mp eob.orthonormal a b
    rw [← hinner_eq (eb a) (eb b)]; exact hite
  have hreprT : ∀ S : TensorRSSpace 0 t I x,
      riemannianFiberNormSq (I := I) (M := M) g 0 t x S =
        ∑ K : Fin 0 → Fin nb, ∑ Jp : Fin t → Fin nb,
          fiberNormSqSummand (I := I) (M := M) g x 0 t S nb eb K Jp := fun S => rfl
  set V : TensorRSSpace 0 t I x :=
    riemannOp (tensorCov (I := I) g 0 t) x (e i) (e j)
      (dualTensorFrameS (I := I) (M := M) g x t e J) with hV_def
  rw [riemannianFiberNormSq_eq_sum_componentRS_sq (I := I) (M := M) g x 0 t eb hreprT V]
  have hdual : dualTensorFrameS (I := I) (M := M) g x t e J =
      unitScalarRSLift (I := I) (M := M) x (coframeS (I := I) (M := M) g x t e J) := by
    apply tensorRSSpace_ext (𝕜 := ℝ) 0 t x
    intro τ
    rw [show (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace t I x from
          dualTensorFrameS (I := I) (M := M) g x t e J) τ =
        tensor00Scalar (I := I) (M := M) x τ • coframeS (I := I) (M := M) g x t e J from
      dualTensorFrameS_apply (I := I) (M := M) g x t e J τ]
    rw [show (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace t I x from
          unitScalarRSLift (I := I) (M := M) x (coframeS (I := I) (M := M) g x t e J)) τ =
        (tensor0Iso (I := I) M x τ) • coframeS (I := I) (M := M) g x t e J from
      unitScalarRSLift_apply (I := I) (M := M) x (coframeS (I := I) (M := M) g x t e J) τ]
    congr 1
  have hcomp_eval : ∀ Jp : Fin t → Fin nb,
      fiberNormSqComponent (I := I) (M := M) g x 0 t V nb eb K₀ Jp =
        Tensor0SSpace.eval
          (riemannOp (tensor0SCovariantDerivative I M t (LeviCivita (I := I) g)) x (e i) (e j)
            (coframeS (I := I) (M := M) g x t e J)) (fun s => eb (Jp s)) := by
    intro Jp
    unfold fiberNormSqComponent
    have hω : ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 0) ℝ).compContinuousLinearMap
          (fun a => g.inner x (eb (K₀ a)))) = unitZeroSec (I := I) (M := M) x := by
      apply Tensor0SBundle.Tensor0SSpace.toModel_injective
      apply ContinuousMultilinearMap.ext
      intro mm
      have hL : Tensor0SBundle.Tensor0SSpace.toModel
          ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 0) ℝ).compContinuousLinearMap
            (fun a => g.inner x (eb (K₀ a)))) mm = 1 := by
        rw [show Tensor0SBundle.Tensor0SSpace.toModel
              ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 0) ℝ).compContinuousLinearMap
                (fun a => g.inner x (eb (K₀ a)))) mm =
            ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 0) ℝ).compContinuousLinearMap
                (fun a => g.inner x (eb (K₀ a)))) (fun a : Fin 0 => a.elim0) from by
          apply congrArg; funext a; exact a.elim0]
        rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
          ContinuousMultilinearMap.mkPiAlgebra_apply]
        simp
      have hR : Tensor0SBundle.Tensor0SSpace.toModel (unitZeroSec (I := I) (M := M) x) mm = 1 := by
        rw [unitZeroSec_apply (I := I) (M := M) x,
          Tensor0SBundle.Tensor0SSpace.toModel_ofModel,
          ContinuousMultilinearMap.constOfIsEmpty_apply]
      rw [hL, hR]
    have hω_model :
        ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 0) ℝ).compContinuousLinearMap
            (fun a => g.inner x (eb (K₀ a)))) =
          tensor0SSpaceFiberContinuousLinearEquiv (I := I) (M := M) 0 x
            (unitZeroSec (I := I) (M := M) x) := by
      rw [tensor0SSpaceFiberContinuousLinearEquiv_apply]
      exact hω
    rw [hω_model, ContinuousLinearEquiv.symm_apply_apply, hV_def, hdual]
    rw [riemannOp_tensorCov_unitScalarRSLift_unitEval (I := I) (M := M) g t x (e i) (e j)
      (coframeS (I := I) (M := M) g x t e J)]
  have hbnd_comp : ∀ Jp : Fin t → Fin nb,
      (fiberNormSqComponent (I := I) (M := M) g x 0 t V nb eb K₀ Jp) ^ 2 ≤
        ((t : ℝ) * Real.sqrt Kbase) ^ 2 := by
    intro Jp
    rw [hcomp_eval Jp]
    have hbd := abs_toModel_riemannOp_tensor0SCov_coframeS_le (I := I) (M := M) g t x (e i) (e j)
      e J (fun s => eb (Jp s)) Kbase hKbase hKb hii hjj horth
      (fun s => by rw [horthb (Jp s) (Jp s), ite_eq_left rfl])
    exact sq_le_sq' (neg_le_of_abs_le hbd) (le_of_abs_le hbd)
  calc (∑ K : Fin 0 → Fin nb, ∑ Jp : Fin t → Fin nb,
          (fiberNormSqComponent (I := I) (M := M) g x 0 t V nb eb K Jp) ^ 2)
      = ∑ Jp : Fin t → Fin nb,
          (fiberNormSqComponent (I := I) (M := M) g x 0 t V nb eb K₀ Jp) ^ 2 := by
        rw [Finset.sum_eq_single K₀ (fun K _ hK => absurd (Subsingleton.elim K K₀) hK)
          (fun h => absurd (Finset.mem_univ K₀) h)]
    _ ≤ ∑ _Jp : Fin t → Fin nb, ((t : ℝ) * Real.sqrt Kbase) ^ 2 :=
          Finset.sum_le_sum (fun Jp _ => hbnd_comp Jp)
    _ = (Module.finrank ℝ E : ℝ) ^ t * ((t : ℝ) * Real.sqrt Kbase) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi]
          simp only [Fintype.card_fin, Finset.prod_const, Finset.card_univ, nsmul_eq_mul]
          rw [hnbE]
          push_cast
          ring

theorem
    exists_uniform_riemannOp_tensorCovS_dualFrameEnergy_single_term_bound_of_leviCivitaGNormBound
    (g : SmoothRiemannianMetric I M) (t : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (x : M) {n : ℕ} (e : Fin n → TangentSpace I x),
        (∀ i j : Fin n, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0) →
        ∀ (i j : Fin n) (J : Fin t → Fin n),
          riemannianFiberNormSq (I := I) (M := M) g 0 t x
            (riemannOp (tensorCov (I := I) g 0 t) x (e i) (e j)
              (dualTensorFrameS (I := I) (M := M) g x t e J)) ≤ K := by
  obtain ⟨Kbase, hKbase, hKb⟩ :=
    exists_uniform_riemannOp_LeviCivita_gNorm_bound (g := g)
  refine ⟨(Module.finrank ℝ E : ℝ) ^ t * ((t : ℝ) * Real.sqrt Kbase) ^ 2, ?_, ?_⟩
  · exact mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (sq_nonneg _)
  intro x n e horth i j J
  exact riemannianFiberNormSq_riemannOp_tensorCov_dualTensorFrameS_le (I := I) (M := M) g t x
    e i j J Kbase hKbase (fun a b c => hKb x a b c) horth

end Curvature
end Geometry
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/CurvatureOperator/TensorAction/UnitEvaluation.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/CurvatureOperator/Bounds/Uniform/FrameEnergy.lean ======
section


open DifferentialGeometry.TensorMetric
  (dualTensorFrameS
    fiberNormSqComponent
    fiberNormSqComponent_add
    fiberNormSqComponent_dualTensorFrameS
    fiberNormSqComponent_smul
    fiberNormSqSummand
    fiberNormSqSummand_eq_component_sq
    riemannianFiberNormSq
    riemannianFiberNormSq_eq_tensorInnerPointwise
    riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Tensor.RicciIdentity
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature


noncomputable section


open Bundle Manifold Set FiberBundle NormedSpace Filter CovariantDerivative
open scoped Manifold Topology ContDiff BigOperators RealInnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
private lemma finrank_tensor0SModel_eq_cfec (t : ℕ) :
    Module.finrank ℝ (Tensor0SModel t ℝ E) = (Module.finrank ℝ E) ^ t := by
  induction t with
  | zero =>
      rw [pow_zero, (continuousMultilinearCurryFin0 ℝ E ℝ).toLinearEquiv.finrank_eq]
      exact Module.finrank_self ℝ
  | succ t ih =>
      rw [(continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (t + 1) => E) ℝ).toLinearEquiv.finrank_eq]
      let φ : (E →L[ℝ] Tensor0SModel t ℝ E) ≃ₗ[ℝ] (E →ₗ[ℝ] Tensor0SModel t ℝ E) :=
        { toFun := fun f => f.toLinearMap
          invFun := fun f => LinearMap.toContinuousLinearMap f
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      rw [φ.finrank_eq, Module.finrank_linearMap, ih]
      ring

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma finrank_tensorRSSpace_zero_eq (t : ℕ) (x : M) :
    Module.finrank ℝ (TensorRSSpace 0 t I x) = (Module.finrank ℝ E) ^ t := by
  rw [(tensorRSSpaceContinuousLinearEquiv (𝕜 := ℝ) (E := E) (I := I) (M := M)
    0 t x).toLinearEquiv.finrank_eq]
  change Module.finrank ℝ (Tensor0SModel 0 ℝ E →L[ℝ] Tensor0SModel t ℝ E) = _
  let φ : (Tensor0SModel 0 ℝ E →L[ℝ] Tensor0SModel t ℝ E) ≃ₗ[ℝ]
      (Tensor0SModel 0 ℝ E →ₗ[ℝ] Tensor0SModel t ℝ E) :=
    { toFun := fun f => f.toLinearMap
      invFun := fun f => LinearMap.toContinuousLinearMap f
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [φ.finrank_eq, Module.finrank_linearMap, finrank_tensor0SModel_eq_cfec,
    finrank_tensor0SModel_eq_cfec, pow_zero, one_mul]

omit [CompleteSpace E] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
private lemma orthonormal_riemannianFiberNormSq_exists_basis
    (g : SmoothRiemannianMetric I M) (t : ℕ) (x : M) (ht : 1 ≤ t)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (horth : ∀ i j : Fin n, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0)
    (hrepr : ∀ S : TensorRSSpace 0 t I x,
      riemannianFiberNormSq (I := I) (M := M) g 0 t x S =
        ∑ K : Fin 0 → Fin n, ∑ J : Fin t → Fin n,
          fiberNormSqSummand (I := I) (M := M) g x 0 t S n e K J) :
    ∃ bse : Module.Basis (Fin n) ℝ (TangentSpace I x), ∀ i : Fin n, bse i = e i := by
  classical
  let cd : InnerProductSpace.Core ℝ (TangentSpace I x) := g.toRiemannianMetric.toCore x
  have hc : ContinuousAt (fun v : TangentSpace I x => cd.inner v v) 0 :=
    g.toRiemannianMetric.continuousAt x
  have hbnd : Bornology.IsVonNBounded ℝ {v : TangentSpace I x |
      RCLike.re (cd.inner v v) < 1} :=
    g.toRiemannianMetric.isVonNBounded x
  let nag : NormedAddCommGroup (TangentSpace I x) :=
    cd.toNormedAddCommGroupOfTopology hc hbnd
  let ips : InnerProductSpace ℝ (TangentSpace I x) :=
    InnerProductSpace.ofCoreOfTopology cd hc hbnd
  have hinner_eq : ∀ u v : TangentSpace I x, (inner ℝ u v : ℝ) = g.inner x u v :=
    fun u v => rfl
  set d : ℕ := Module.finrank ℝ (TangentSpace I x) with hd_def
  have hdE : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E := rfl
  have horthonormal : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    intro i j; rw [hinner_eq (e i) (e j)]; exact horth i j
  have hli : LinearIndependent ℝ e := horthonormal.linearIndependent
  have hn_le_d : n ≤ d := by
    have := hli.fintype_card_le_finrank
    simpa using this
  set Φ : TensorRSSpace 0 t I x →ₗ[ℝ] ((Fin t → Fin n) → ℝ) :=
    { toFun := fun T J => fiberNormSqComponent (I := I) (M := M) g x 0 t T n e
        (fun k => k.elim0) J
      map_add' := by
        intro T T'; funext J
        exact fiberNormSqComponent_add (I := I) (M := M) g x 0 t T T' n e _ J
      map_smul' := by
        intro c T; funext J
        rw [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        exact fiberNormSqComponent_smul (I := I) (M := M) g x 0 t c T n e _ J } with hΦ_def
  have hΦ_inj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot]
    rw [LinearMap.ker_eq_bot']
    intro T hT
    have hcomp0 : ∀ J : Fin t → Fin n,
        fiberNormSqComponent (I := I) (M := M) g x 0 t T n e (fun k => k.elim0) J = 0 := by
      intro J; exact congrFun hT J
    have hriemannianFiberNormSq0 : riemannianFiberNormSq (I := I) (M := M) g 0 t x T = 0 := by
      rw [hrepr T]
      refine Finset.sum_eq_zero (fun K _ => Finset.sum_eq_zero (fun J _ => ?_))
      rw [fiberNormSqSummand_eq_component_sq]
      rw [show K = (fun k : Fin 0 => k.elim0) from funext (fun k => k.elim0)]
      rw [hcomp0 J]; ring
    have hpd := riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g 0 t x T
    rw [hriemannianFiberNormSq0] at hpd
    have hTm0 : TensorRSSpace.toModel (𝕜 := ℝ) (E := E) (I := I) (M := M)
        (r := 0) (s := t) (x := x) T = 0 :=
      (DifferentialGeometry.TensorMetric.tensorInnerPointwise_eq_zero_iff (I := I)
        (M := M) g 0 t x _).mp hpd.symm
    have hT0model : TensorRSSpace.toModel (𝕜 := ℝ) (E := E) (I := I) (M := M)
        (r := 0) (s := t) (x := x) T =
      TensorRSSpace.toModel (𝕜 := ℝ) (E := E) (I := I) (M := M)
        (r := 0) (s := t) (x := x) (0 : TensorRSSpace 0 t I x) := by
      rw [hTm0]
      exact (map_zero (tensorRSSpaceContinuousLinearEquiv (𝕜 := ℝ) (E := E) (I := I) (M := M)
        0 t x)).symm
    exact TensorRSSpace.toModel_injective (𝕜 := ℝ) (E := E) (I := I) (M := M) hT0model
  have hdt_le_nt : (d : ℕ) ^ t ≤ n ^ t := by
    have hle := LinearMap.finrank_le_finrank_of_injective hΦ_inj
    rw [finrank_tensorRSSpace_zero_eq (I := I) (M := M) t x, hdE.symm] at hle
    rw [Module.finrank_pi, Fintype.card_pi] at hle
    simp only [Fintype.card_fin] at hle
    calc (d : ℕ) ^ t = Module.finrank ℝ (TangentSpace I x) ^ t := by rw [hd_def]
      _ ≤ n ^ t := by
            convert hle using 2
            simp [Fintype.card_fin]
  have hd_pos : 0 < d := by
    rw [hd_def, hdE]; exact Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E))
  have hd_le_n : d ≤ n := by
    by_contra hlt
    rw [not_le] at hlt
    exact absurd hdt_le_nt (not_le.mpr (Nat.pow_lt_pow_left hlt (by omega)))
  have hcard : Fintype.card (Fin n) = d := by
    rw [Fintype.card_fin]; omega
  have : Nonempty (Fin n) := by
    rw [← Fintype.card_pos_iff, hcard]; exact hd_pos
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hli (by rw [hcard, hd_def]), ?_⟩
  intro i
  rw [coe_basisOfLinearIndependentOfCardEqFinrank]

omit [SigmaCompactSpace M] in
theorem exists_uniform_riemannOp_tensorCovS_dualFrameEnergy_single_term_bound
    (g : SmoothRiemannianMetric I M) (t : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (x : M) {n : ℕ} (e : Fin n → TangentSpace I x),
        (∀ i j : Fin n, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0) →
        ∀ (i j : Fin n) (J : Fin t → Fin n),
          riemannianFiberNormSq (I := I) (M := M) g 0 t x
            (riemannOp (tensorCov (I := I) g 0 t) x (e i) (e j)
              (dualTensorFrameS (I := I) (M := M) g x t e J)) ≤ K :=
  exists_uniform_riemannOp_tensorCovS_dualFrameEnergy_single_term_bound_of_leviCivitaGNormBound
    (I := I) (M := M) g t

omit [SigmaCompactSpace M] in
theorem exists_uniform_riemannOp_tensorCovS_dualFrameEnergy_const
    (g : SmoothRiemannianMetric I M) (t : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (x : M) {n : ℕ} (e : Fin n → TangentSpace I x),
        (∀ i j : Fin n, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0) →
        (∑ i : Fin n, ∑ j : Fin n, ∑ J : Fin t → Fin n,
            riemannianFiberNormSq (I := I) (M := M) g 0 t x
              (riemannOp (tensorCov (I := I) g 0 t) x (e i) (e j)
                (dualTensorFrameS (I := I) (M := M) g x t e J))) ≤ C := by
  classical
  obtain ⟨K, hK_nonneg, hK_term⟩ :=
    exists_uniform_riemannOp_tensorCovS_dualFrameEnergy_single_term_bound (I := I) (M := M) g t
  set d : ℕ := Module.finrank ℝ E with hd_def
  refine ⟨(d : ℝ) ^ (t + 2) * K, ?_, ?_⟩
  · exact mul_nonneg (pow_nonneg (Nat.cast_nonneg d) _) hK_nonneg
  intro x n e horth
  have hn_le_d : n ≤ d := by
    let cd : InnerProductSpace.Core ℝ (TangentSpace I x) := g.toRiemannianMetric.toCore x
    have hc : ContinuousAt (fun v : TangentSpace I x => cd.inner v v) 0 :=
      g.toRiemannianMetric.continuousAt x
    have hbnd : Bornology.IsVonNBounded ℝ {v : TangentSpace I x |
        RCLike.re (cd.inner v v) < 1} :=
      g.toRiemannianMetric.isVonNBounded x
    let nag : NormedAddCommGroup (TangentSpace I x) :=
      cd.toNormedAddCommGroupOfTopology hc hbnd
    let ips : InnerProductSpace ℝ (TangentSpace I x) :=
      InnerProductSpace.ofCoreOfTopology cd hc hbnd
    have hinner_eq : ∀ u v : TangentSpace I x, (inner ℝ u v : ℝ) = g.inner x u v :=
      fun u v => rfl
    have horthonormal : Orthonormal ℝ e := by
      rw [orthonormal_iff_ite]
      intro i j; rw [hinner_eq (e i) (e j)]; exact horth i j
    have hcard := horthonormal.linearIndependent.fintype_card_le_finrank
    have hcardE : Module.finrank ℝ (TangentSpace I x) = d := rfl
    rw [hcardE] at hcard
    simpa using hcard
  have hsum_le_const :
      (∑ i : Fin n, ∑ j : Fin n, ∑ J : Fin t → Fin n,
          riemannianFiberNormSq (I := I) (M := M) g 0 t x
            (riemannOp (tensorCov (I := I) g 0 t) x (e i) (e j)
              (dualTensorFrameS (I := I) (M := M) g x t e J))) ≤
        ∑ _i : Fin n, ∑ _j : Fin n, ∑ _J : Fin t → Fin n, K := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    refine Finset.sum_le_sum (fun j _ => ?_)
    refine Finset.sum_le_sum (fun J _ => ?_)
    exact hK_term x e horth i j J
  refine le_trans hsum_le_const ?_
  have hconst_eq :
      (∑ _i : Fin n, ∑ _j : Fin n, ∑ _J : Fin t → Fin n, K) = (n : ℝ) ^ (t + 2) * K := by
    rw [Finset.sum_const, Finset.sum_const, Finset.sum_const]
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [hconst_eq]
  refine mul_le_mul_of_nonneg_right ?_ hK_nonneg
  exact pow_le_pow_left₀ (Nat.cast_nonneg n) (by exact_mod_cast hn_le_d) (t + 2)

omit [SigmaCompactSpace M] in
theorem exists_continuous_riemannOp_tensorCovS_frameEnergy_bound
    (g : SmoothRiemannianMetric I M) (t : ℕ) :
    ∃ Ccurv : M → ℝ, Continuous Ccurv ∧ (∀ x : M, 0 ≤ Ccurv x) ∧
      ∀ (x : M) {n : ℕ} (e : Fin n → TangentSpace I x),
        (∀ i j : Fin n, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0) →
        (∀ S : TensorRSSpace 0 t I x,
          riemannianFiberNormSq (I := I) (M := M) g 0 t x S =
            ∑ K : Fin 0 → Fin n, ∑ J : Fin t → Fin n,
              fiberNormSqSummand (I := I) (M := M) g x 0 t S n e K J) →
        ∀ T : TensorRSSpace 0 t I x,
          (∑ i : Fin n, ∑ j : Fin n,
              riemannianFiberNormSq (I := I) (M := M) g 0 t x
                (riemannOp (tensorCov (I := I) g 0 t) x (e i) (e j) T)) ≤
            Ccurv x * riemannianFiberNormSq (I := I) (M := M) g 0 t x T := by
  classical
  obtain ⟨C, hC_nonneg, hC_bound⟩ :=
    exists_uniform_riemannOp_tensorCovS_dualFrameEnergy_const (I := I) (M := M) g t
  refine ⟨fun _ => C, continuous_const, fun _ => hC_nonneg, ?_⟩
  intro x n e horth hrepr T
  have hCx_le_C :
      (∑ i : Fin n, ∑ j : Fin n, ∑ J : Fin t → Fin n,
          riemannianFiberNormSq (I := I) (M := M) g 0 t x
            (riemannOp (tensorCov (I := I) g 0 t) x (e i) (e j)
              (dualTensorFrameS (I := I) (M := M) g x t e J))) ≤ C :=
    hC_bound x e horth
  have hriemannianFiberNormSq_nonneg : 0 ≤ riemannianFiberNormSq (I := I) (M := M) g 0 t x T :=
    riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 t x T
  rcases Nat.eq_zero_or_pos t with ht0 | htpos
  · subst ht0
    set J₀ : Fin 0 → Fin n := fun k => k.elim0 with hJ₀
    set φ : TensorRSSpace 0 0 I x → ℝ :=
      fun S => fiberNormSqComponent (I := I) (M := M) g x 0 0 S n e J₀ J₀ with hφ_def
    have hriemannianFiberNormSq_sq : ∀ S : TensorRSSpace 0 0 I x,
        riemannianFiberNormSq (I := I) (M := M) g 0 0 x S = φ S ^ 2 := by
      intro S
      rw [hrepr S]
      rw [Finset.sum_eq_single J₀ (fun K _ hK => absurd (Subsingleton.elim K J₀) hK)
        (fun h => absurd (Finset.mem_univ J₀) h)]
      rw [Finset.sum_eq_single J₀ (fun J _ hJ => absurd (Subsingleton.elim J J₀) hJ)
        (fun h => absurd (Finset.mem_univ J₀) h)]
      simp only [hφ_def]
      rw [fiberNormSqSummand_eq_component_sq]
    have hφ_unit : φ (dualTensorFrameS (I := I) (M := M) g x 0 e J₀) = 1 := by
      simp only [hφ_def]
      rw [fiberNormSqComponent_dualTensorFrameS (I := I) (M := M) g x 0 e horth J₀ J₀ J₀]
      simp
    have hφ_smul : ∀ (a : ℝ) (S : TensorRSSpace 0 0 I x), φ (a • S) = a * φ S := by
      intro a S; simp only [hφ_def]; rw [fiberNormSqComponent_smul]
    have hφ_inj : ∀ S : TensorRSSpace 0 0 I x, φ S = 0 → S = 0 := by
      intro S hS
      have hriemannianFiberNormSq0 : riemannianFiberNormSq (I := I) (M := M) g 0 0 x S = 0 := by
        rw [hriemannianFiberNormSq_sq S, hS]; ring
      have hpd := riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g 0 0 x S
      rw [hriemannianFiberNormSq0] at hpd
      have hSm0 : TensorRSSpace.toModel (𝕜 := ℝ) (E := E) (I := I) (M := M)
          (r := 0) (s := 0) (x := x) S = 0 :=
        (DifferentialGeometry.TensorMetric.tensorInnerPointwise_eq_zero_iff (I := I)
          (M := M) g 0 0 x _).mp hpd.symm
      have : TensorRSSpace.toModel (𝕜 := ℝ) (E := E) (I := I) (M := M)
          (r := 0) (s := 0) (x := x) S =
        TensorRSSpace.toModel (𝕜 := ℝ) (E := E) (I := I) (M := M)
          (r := 0) (s := 0) (x := x) (0 : TensorRSSpace 0 0 I x) := by
        rw [hSm0]; exact (map_zero _).symm
      exact TensorRSSpace.toModel_injective (𝕜 := ℝ) (E := E) (I := I) (M := M) this
    set D := dualTensorFrameS (I := I) (M := M) g x 0 e J₀ with hD_def
    have hT_eq : T = φ T • D := by
      have hdiff : φ (T - φ T • D) = 0 := by
        simp only [hφ_def]
        rw [show (T - φ T • D : TensorRSSpace 0 0 I x) = T + (-(φ T)) • D from by
          rw [neg_smul]; abel]
        rw [fiberNormSqComponent_add, fiberNormSqComponent_smul]
        have hφD : fiberNormSqComponent (I := I) (M := M) g x 0 0 D n e J₀ J₀ = 1 := hφ_unit
        rw [hφD]; ring
      have hTD : T - φ T • D = 0 := hφ_inj _ hdiff
      exact sub_eq_zero.mp hTD
    have hLHS_eq :
        (∑ i : Fin n, ∑ j : Fin n,
            riemannianFiberNormSq (I := I) (M := M) g 0 0 x
              (riemannOp (tensorCov (I := I) g 0 0) x (e i) (e j) T)) =
          φ T ^ 2 *
            ∑ i : Fin n, ∑ j : Fin n,
              riemannianFiberNormSq (I := I) (M := M) g 0 0 x
                (riemannOp (tensorCov (I := I) g 0 0) x (e i) (e j) D) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      conv_lhs => rw [hT_eq, (riemannOp (tensorCov (I := I) g 0 0) x (e i) (e j)).map_smul (φ T) D]
      rw [hriemannianFiberNormSq_sq, hriemannianFiberNormSq_sq]
      have : φ (φ T • riemannOp (tensorCov (I := I) g 0 0) x (e i) (e j) D) =
          φ T * φ (riemannOp (tensorCov (I := I) g 0 0) x (e i) (e j) D) := hφ_smul _ _
      rw [this]; ring
    rw [hLHS_eq, hriemannianFiberNormSq_sq T]
    rw [show (fun _ : M => C) x = C from rfl]
    have hsq_nonneg : (0 : ℝ) ≤ φ T ^ 2 := sq_nonneg _
    have henergy0_le_C :
        (∑ i : Fin n, ∑ j : Fin n,
            riemannianFiberNormSq (I := I) (M := M) g 0 0 x
              (riemannOp (tensorCov (I := I) g 0 0) x (e i) (e j) D)) ≤ C := by
      refine le_trans (le_of_eq ?_) hCx_le_C
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      rw [Finset.sum_eq_single J₀ (fun J _ hJ => absurd (Subsingleton.elim J J₀) hJ)
        (fun h => absurd (Finset.mem_univ J₀) h)]
    rw [mul_comm C (φ T ^ 2)]
    exact mul_le_mul_of_nonneg_left henergy0_le_C hsq_nonneg
  · obtain ⟨bse, hbse⟩ :=
      orthonormal_riemannianFiberNormSq_exists_basis (I := I) (M := M) g t x htpos e horth hrepr
    calc
      (∑ i : Fin n, ∑ j : Fin n,
          riemannianFiberNormSq (I := I) (M := M) g 0 t x
            (riemannOp (tensorCov (I := I) g 0 t) x (e i) (e j) T))
          ≤ (∑ i : Fin n, ∑ j : Fin n, ∑ J : Fin t → Fin n,
              riemannianFiberNormSq (I := I) (M := M) g 0 t x
                (riemannOp (tensorCov (I := I) g 0 t) x (e i) (e j)
                  (dualTensorFrameS (I := I) (M := M) g x t e J))) *
            riemannianFiberNormSq (I := I) (M := M) g 0 t x T :=
            sum_riemannianFiberNormSq_riemannOpS_le_Cx
              (I := I) (M := M) g x t e bse hbse horth hrepr T
      _ ≤ C * riemannianFiberNormSq (I := I) (M := M) g 0 t x T :=
            mul_le_mul_of_nonneg_right hCx_le_C hriemannianFiberNormSq_nonneg

end Elliptic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/CurvatureOperator/Bounds/Uniform/FrameEnergy.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/CurvatureOperator/Bounds/Uniform/Proportional.lean ======
section


open DifferentialGeometry.TensorMetric
  (riemannianFiberNormSq
    riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature


noncomputable section


open Bundle Manifold Set FiberBundle NormedSpace Filter CovariantDerivative
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]


omit [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
    [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma metric_inner_self_nonneg
    (g : SmoothRiemannianMetric I M) (x : M) (v : TangentSpace I x) :
    0 ≤ g.inner x v v := by
  rcases eq_or_ne v 0 with hv0 | hv0
  · rw [hv0]; simp
  · exact (g.pos x v hv0).le

omit [SigmaCompactSpace M] in
theorem exists_continuous_riemannianFiberNormSq_riemannOp_tensorCov_proportional
    (g : SmoothRiemannianMetric I M) (t : ℕ) :
    ∃ Ccurv : M → ℝ, Continuous Ccurv ∧ (∀ x : M, 0 ≤ Ccurv x) ∧
      ∀ (x : M) (v w : TangentSpace I x) (T : TensorRSSpace 0 t I x),
        riemannianFiberNormSq (I := I) (M := M) g 0 t x
            (riemannOp (tensorCov (I := I) g 0 t) x v w T) ≤
          Ccurv x * g.inner x v v * g.inner x w w *
            riemannianFiberNormSq (I := I) (M := M) g 0 t x T := by
  classical
  obtain ⟨Ccurv, hCcurv_cont, hCcurv_nonneg, hCcurv_energy⟩ :=
    exists_continuous_riemannOp_tensorCovS_frameEnergy_bound (I := I) (M := M) g t
  refine ⟨Ccurv, hCcurv_cont, hCcurv_nonneg, ?_⟩
  intro x v w T
  obtain ⟨n, e, horth, hrepr, hvw⟩ :=
    riemannianFiberNormSq_riemannOp_tensorCovS_vw_factor_le (I := I) (M := M) g t x v w T
  have hvv_nonneg : 0 ≤ g.inner x v v := metric_inner_self_nonneg (I := I) (M := M) g x v
  have hww_nonneg : 0 ≤ g.inner x w w := metric_inner_self_nonneg (I := I) (M := M) g x w
  have hvw_nonneg : 0 ≤ g.inner x v v * g.inner x w w := mul_nonneg hvv_nonneg hww_nonneg
  have henergy :
      (∑ i : Fin n, ∑ j : Fin n,
          riemannianFiberNormSq (I := I) (M := M) g 0 t x
            (riemannOp (tensorCov (I := I) g 0 t) x (e i) (e j) T)) ≤
        Ccurv x * riemannianFiberNormSq (I := I) (M := M) g 0 t x T :=
    hCcurv_energy x e horth hrepr T
  calc
    riemannianFiberNormSq (I := I) (M := M) g 0 t x
        (riemannOp (tensorCov (I := I) g 0 t) x v w T)
        ≤ g.inner x v v * g.inner x w w *
            ∑ i : Fin n, ∑ j : Fin n,
              riemannianFiberNormSq (I := I) (M := M) g 0 t x
                (riemannOp (tensorCov (I := I) g 0 t) x (e i) (e j) T) := hvw
    _ ≤ g.inner x v v * g.inner x w w *
            (Ccurv x * riemannianFiberNormSq (I := I) (M := M) g 0 t x T) :=
          mul_le_mul_of_nonneg_left henergy hvw_nonneg
    _ = Ccurv x * g.inner x v v * g.inner x w w *
            riemannianFiberNormSq (I := I) (M := M) g 0 t x T := by ring

omit [SigmaCompactSpace M] in
theorem riemannianFiberNormSq_riemannOp_covGrad_uniform_proportional_bound
    (g : SmoothRiemannianMetric I M) (s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (x : M) (v w : TangentSpace I x) (S : SmoothCcTensor g 0 s),
        riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x
            (riemannOp (tensorCov (I := I) g 0 (s + 1)) x v w
              ((covGrad (I := I) (M := M) g 0 s S).toSection x)) ≤
          C * g.inner x v v * g.inner x w w *
            riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x
              ((covGrad (I := I) (M := M) g 0 s S).toSection x) := by
  classical
  obtain ⟨Ccurv, hCcurv_cont, hCcurv_nonneg, hCcurv_bound⟩ :=
    exists_continuous_riemannianFiberNormSq_riemannOp_tensorCov_proportional
      (I := I) (M := M) g (s + 1)
  have hCpt := (isCompact_univ (X := M)).image hCcurv_cont
  obtain ⟨C₀, hC₀⟩ := hCpt.bddAbove
  refine ⟨max C₀ 0, le_max_right _ _, ?_⟩
  intro x v w S
  have hCcurv_le : Ccurv x ≤ max C₀ 0 :=
    le_trans (hC₀ ⟨x, Set.mem_univ _, rfl⟩) (le_max_left _ _)
  have hfactor_nonneg :
      0 ≤ g.inner x v v * g.inner x w w *
        riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x
          ((covGrad (I := I) (M := M) g 0 s S).toSection x) :=
    mul_nonneg
      (mul_nonneg (metric_inner_self_nonneg (I := I) (M := M) g x v)
        (metric_inner_self_nonneg (I := I) (M := M) g x w))
      (riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 (s + 1) x _)
  calc
    riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x
        (riemannOp (tensorCov (I := I) g 0 (s + 1)) x v w
          ((covGrad (I := I) (M := M) g 0 s S).toSection x))
        ≤ Ccurv x * g.inner x v v * g.inner x w w *
            riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x
              ((covGrad (I := I) (M := M) g 0 s S).toSection x) :=
          hCcurv_bound x v w ((covGrad (I := I) (M := M) g 0 s S).toSection x)
    _ = Ccurv x * (g.inner x v v * g.inner x w w *
            riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x
              ((covGrad (I := I) (M := M) g 0 s S).toSection x)) := by ring
    _ ≤ max C₀ 0 * (g.inner x v v * g.inner x w w *
            riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x
              ((covGrad (I := I) (M := M) g 0 s S).toSection x)) :=
          mul_le_mul_of_nonneg_right hCcurv_le hfactor_nonneg
    _ = max C₀ 0 * g.inner x v v * g.inner x w w *
            riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x
              ((covGrad (I := I) (M := M) g 0 s S).toSection x) := by ring

end Elliptic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/CurvatureOperator/Bounds/Uniform/Proportional.lean ======
