-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Curvature/Bochner/Tensor/Pointwise/FirstOrder/Fiber.lean, DifferentialGeometry/Geometry/Curvature/Bochner/Tensor/Pointwise/FirstOrder/Section.lean, DifferentialGeometry/Analysis/Elliptic/ConnectionLaplacian/Garding/AllOrder.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Curvature.Bochner.Tensor.Pointwise.FirstOrder.Bounds
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.HomTensor.LocalValues
import Submission.DG.Geometry.Metric.TensorInner.FiberNorm.SlotCurry.Reconstruction
import Submission.DG.Geometry.Curvature.RoughLaplacian.RicciTrace.Basic
import Submission.DG.Geometry.Curvature.CurvatureOperator.Ricci.Basic
import Submission.DG.Analysis.Elliptic.ConnectionLaplacian.Garding.IntegratedSecondOrder
import Submission.DG.Analysis.Elliptic.ConnectionLaplacian.Garding.CurvatureCrossTerm
import Submission.DG.Analysis.Elliptic.ConnectionLaplacian.Iterates
import Submission.DG.Analysis.Elliptic.ConnectionLaplacian.SobolevBounds.Intrinsic.RoughLaplacianSecondDerivative
import Submission.DG.Analysis.Sobolev.Embedding.Reverse.Hebey
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.Iterated.Linear
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.OperatorField.Bounds.HomFieldActionJets
import Submission.DG.Analysis.Sobolev.Embedding.ConnectionLaplacian.OrderDropping

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Curvature/Bochner/Tensor/Pointwise/FirstOrder/Fiber.lean ======
section


open DifferentialGeometry.TensorMetric
  (tensor00Scalar
    tensor0SAsRS_apply
    tensor0SToTensorRS)
open DifferentialGeometry.Geometry.Connection.Realization
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Connection


noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Geometry
namespace Curvature

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    in
lemma smoothOrthoFrame_parsevalExpand
    (g : SmoothRiemannianMetric I M) (x : M) (u : TangentSpace I x) :
    u = ∑ a : Fin (Module.finrank ℝ E),
      g.inner x (smoothOrthoFrame (I := I) g x a x) u • (smoothOrthoFrame (I := I) g x a x) := by
  classical
  have : Nonempty (Fin (Module.finrank ℝ E)) :=
    ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E))⟩⟩
  set e : Fin (Module.finrank ℝ E) → TangentSpace I x :=
    fun a => smoothOrthoFrame (I := I) g x a x with he_def
  have horth : ∀ i j : Fin (Module.finrank ℝ E),
      g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0 := fun i j =>
    smoothOrthoFrame_orthonormal_at_center (I := I) g x i j
  have he_li : LinearIndependent ℝ e := by
    rw [linearIndependent_iff']
    intro fs c hsum k hk_mem
    have h_zero : g.inner x (e k) (∑ j ∈ fs, c j • e j) = 0 := by rw [hsum]; simp
    rw [map_sum] at h_zero
    have h_pull : ∀ j ∈ fs, g.inner x (e k) (c j • e j) = c j * (if k = j then (1 : ℝ) else 0) := by
      intro j _
      rw [(g.inner x (e k)).map_smul (c j) (e j), smul_eq_mul, horth k j]
    rw [Finset.sum_congr rfl h_pull, Finset.sum_eq_single_of_mem k hk_mem] at h_zero
    · rwa [ite_eq_left rfl, mul_one] at h_zero
    · intro j _ hjk; rw [ite_eq_right (fun h => hjk h.symm), mul_zero]
  have hcard : Fintype.card (Fin (Module.finrank ℝ E)) = Module.finrank ℝ (TangentSpace I x) := by
    rw [Fintype.card_fin]; rfl
  set bse : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
    basisOfLinearIndependentOfCardEqFinrank he_li hcard with hbse_def
  have hbse_eq : ∀ i, bse i = e i := by
    intro i; rw [hbse_def]; exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank he_li hcard)
      i
  conv_lhs => rw [← bse.sum_repr u]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [hbse_eq a]
  apply congrArg (fun c : ℝ => c • e a)
  have hrepr : g.inner x (e a) u =
      ∑ b : Fin (Module.finrank ℝ E), bse.repr u b * g.inner x (e a) (e b) := by
    conv_lhs => rw [show u = ∑ b : Fin (Module.finrank ℝ E),
      bse.repr u b • bse b from (bse.sum_repr u).symm]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [(g.inner x (e a)).map_smul (bse.repr u b) (bse b), smul_eq_mul, hbse_eq b]
  rw [hrepr, Finset.sum_eq_single a]
  · rw [horth a a, ite_eq_left rfl, mul_one]
  · intro b _ hba; rw [horth a b, ite_eq_right (fun h => hba h.symm), mul_zero]
  · intro h; exact absurd (Finset.mem_univ a) h

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] in
private lemma tensor0SAsRS_add_local {t : ℕ} (x : M) (C D : Tensor0SSpace t I x) :
    tensor0SToTensorRS (I := I) (M := M) x (C + D) =
      tensor0SToTensorRS (I := I) (M := M) x C + tensor0SToTensorRS (I := I) (M := M) x D := by
  apply tensorRSSpace_ext (𝕜 := ℝ) 0 t x
  intro τ
  rw [tensor0SAsRS_apply (I := I) (M := M) x (C + D) τ]
  rw [show (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace t I x from
        tensor0SToTensorRS (I := I) (M := M) x C + tensor0SToTensorRS (I := I) (M := M) x D) τ =
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace t I x from
        tensor0SToTensorRS (I := I) (M := M) x C) τ +
        (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace t I x from
          tensor0SToTensorRS (I := I) (M := M) x D) τ from by
    rw [add_apply]]
  rw [tensor0SAsRS_apply (I := I) (M := M) x C τ, tensor0SAsRS_apply (I := I) (M := M) x D τ,
    smul_add]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] in
private lemma tensor0SAsRS_smul_local {t : ℕ} (x : M) (c : ℝ) (C : Tensor0SSpace t I x) :
    tensor0SToTensorRS (I := I) (M := M) x (c • C) =
      c • tensor0SToTensorRS (I := I) (M := M) x C := by
  apply tensorRSSpace_ext (𝕜 := ℝ) 0 t x
  intro τ
  rw [tensor0SAsRS_apply (I := I) (M := M) x (c • C) τ]
  rw [show (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace t I x from
        c • tensor0SToTensorRS (I := I) (M := M) x C) τ =
      c • (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace t I x from
        tensor0SToTensorRS (I := I) (M := M) x C) τ from by
    rw [smul_apply]]
  rw [tensor0SAsRS_apply (I := I) (M := M) x C τ, smul_comm]

noncomputable def tensorSlotZeroEvalFib (x : M) (s : ℕ)
    (v : TangentSpace I x) :
    TensorRSSpace 0 (s + 1) I x →L[ℝ] TensorRSSpace 0 s I x :=
  have : FiniteDimensional ℝ (TensorRSSpace 0 (s + 1) I x) :=
    inferInstanceAs (FiniteDimensional ℝ (Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x))
  have : T2Space (TensorRSSpace 0 (s + 1) I x) :=
    inferInstanceAs (T2Space (Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x))
  LinearMap.toContinuousLinearMap
    { toFun := fun Wx =>
        tensor0SToTensorRS (I := I) (M := M) x
          (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x
            ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from Wx)
              (unitZeroSec (I := I) (M := M) x)) v)
      map_add' := fun W₁ W₂ => by
        have hval : (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from W₁ + W₂)
            (unitZeroSec (I := I) (M := M) x) =
            (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from W₁)
              (unitZeroSec (I := I) (M := M) x) +
            (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from W₂)
              (unitZeroSec (I := I) (M := M) x) := by
          rw [show (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from W₁ + W₂) =
              (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from W₁) +
                (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from W₂) from rfl,
            add_apply]
        rw [hval, map_add (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x),
          add_apply,
          tensor0SAsRS_add_local (I := I) (M := M) x]
      map_smul' := fun c W => by
        have hval : (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from c • W)
            (unitZeroSec (I := I) (M := M) x) =
            c • (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from W)
              (unitZeroSec (I := I) (M := M) x) := by
          rw [show (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from c • W) =
              c • (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from W) from rfl,
            smul_apply]
        rw [hval, map_smul (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x),
          smul_apply, tensor0SAsRS_smul_local (I := I) (M := M) x]
        rfl }


omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] in
lemma slot0SliceFib_apply (x : M) (s : ℕ) (v : TangentSpace I x)
    (Wx : TensorRSSpace 0 (s + 1) I x) :
    tensorSlotZeroEvalFib (I := I) (M := M) x s v Wx =
      tensor0SToTensorRS (I := I) (M := M) x
        (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from Wx)
            (unitZeroSec (I := I) (M := M) x)) v) := by
  have : FiniteDimensional ℝ (TensorRSSpace 0 (s + 1) I x) :=
    inferInstanceAs (FiniteDimensional ℝ (Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x))
  have : T2Space (TensorRSSpace 0 (s + 1) I x) :=
    inferInstanceAs (T2Space (Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x))
  rw [tensorSlotZeroEvalFib, LinearMap.coe_toContinuousLinearMap']
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] in
lemma slot0SliceFib_eq_covGradBundleEquiv_symm (x : M) (s : ℕ) (v : TangentSpace I x)
    (T : TensorRSSpace 0 (s + 1) I x) :
    tensorSlotZeroEvalFib (I := I) (M := M) x s v T =
      (show TangentSpace I x →L[ℝ] TensorRSSpace 0 s I x from
        (covGradBundleEquiv (I := I) (M := M) 0 s x).symm T) v := by
  classical
  apply tensorRSSpace_ext (𝕜 := ℝ) 0 s x
  intro D
  apply (tensor0SSpaceFiberContinuousLinearEquiv (I := I) s x).injective
  refine ContinuousMultilinearMap.ext (fun m => ?_)
  change Tensor0SSpace.eval _ m = Tensor0SSpace.eval _ m
  rw [slot0SliceFib_apply]
  rw [tensor0SAsRS_apply (I := I) (M := M) x _ D]
  simp only [Tensor0SSpace.eval_smul]
  rw [TensorMultilinear.tensor0S_curry_apply_eval (I := I) (M := M)
      (T := (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from T)
        (unitZeroSec (I := I) (M := M) x)) (v0 := v) (vs := m)]
  rw [covGradBundleEquiv_symm_apply_eval (I := I) (M := M) 0 s x T v D m]
  rw [show (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from T) D =
      tensor00Scalar (I := I) (M := M) x D •
        (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from T)
          (unitZeroSec (I := I) (M := M) x) from by
    conv_lhs => rw [tensor0S_zero_span (I := I) (M := M) x D]
    rw [ContinuousLinearMap.map_smul]]
  simp only [Tensor0SSpace.eval_smul]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
lemma slot0SliceFib_covGrad_eq (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s)
    (x : M) (v : TangentSpace I x) :
    tensorSlotZeroEvalFib (I := I) (M := M) x s v ((covGrad (I := I) (M := M) g 0 s S).toSection x)
      =
      (tensorCov (I := I) g 0 s).toFun (fun y : M => S.toSection y) x v := by
  rw [slot0SliceFib_apply]
  rw [curry_covGrad_unit_eval (I := I) (M := M) g s S x v]
  exact tensor0SAsRS_unit_recover (I := I) (M := M) s x
    ((tensorCov (I := I) g 0 s).toFun (fun y : M => S.toSection y) x v)


omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] in
lemma slot0SliceFib_dir_add (x : M) (s : ℕ) (v v' : TangentSpace I x)
    (Wx : TensorRSSpace 0 (s + 1) I x) :
    tensorSlotZeroEvalFib (I := I) (M := M) x s (v + v') Wx =
      tensorSlotZeroEvalFib (I := I) (M := M) x s v Wx + tensorSlotZeroEvalFib (I := I) (M := M) x s
        v' Wx := by
  rw [slot0SliceFib_apply, slot0SliceFib_apply, slot0SliceFib_apply]
  rw [map_add (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x
    ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from Wx)
      (unitZeroSec (I := I) (M := M) x)))]
  rw [tensor0SAsRS_add_local (I := I) (M := M) x]


omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] in
lemma slot0SliceFib_dir_smul (x : M) (s : ℕ) (c : ℝ) (v : TangentSpace I x)
    (Wx : TensorRSSpace 0 (s + 1) I x) :
    tensorSlotZeroEvalFib (I := I) (M := M) x s (c • v) Wx =
      c • tensorSlotZeroEvalFib (I := I) (M := M) x s v Wx := by
  rw [slot0SliceFib_apply, slot0SliceFib_apply]
  rw [map_smul (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x
    ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from Wx)
      (unitZeroSec (I := I) (M := M) x)))]
  rw [tensor0SAsRS_smul_local (I := I) (M := M) x]

noncomputable def curvatureGradContractionDirLM
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (B : Fin (Module.finrank ℝ E) → Π b : M, TangentSpace I b)
    (x : M) (Wx : TensorRSSpace 0 (s + 1) I x) :
    TangentSpace I x →ₗ[ℝ] TensorRSSpace 0 s I x where
  toFun w := ∑ i : Fin (Module.finrank ℝ E),
    ((2 : ℝ) • riemannOp (tensorCov (I := I) g 0 s) x (B i x) w
        (tensorSlotZeroEvalFib (I := I) (M := M) x s (B i x) Wx) -
      tensorSlotZeroEvalFib (I := I) (M := M) x s
        (riemannOp (LeviCivita (I := I) g) x (B i x) w (B i x)) Wx)
  map_add' w w' := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_add (riemannOp (tensorCov (I := I) g 0 s) x (B i x)) w w',
      add_apply, smul_add]
    rw [map_add (riemannOp (LeviCivita (I := I) g) x (B i x)) w w',
      add_apply, slot0SliceFib_dir_add (I := I) (M := M) x s]
    abel
  map_smul' c w := by
    rw [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_smul (riemannOp (tensorCov (I := I) g 0 s) x (B i x)) c w,
      smul_apply, smul_comm (2 : ℝ) c]
    rw [map_smul (riemannOp (LeviCivita (I := I) g) x (B i x)) c w,
      smul_apply, slot0SliceFib_dir_smul (I := I) (M := M) x s]
    rw [smul_sub]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
@[simp] lemma gradTermDirLM_apply
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (B : Fin (Module.finrank ℝ E) → Π b : M, TangentSpace I b)
    (x : M) (Wx : TensorRSSpace 0 (s + 1) I x) (w : TangentSpace I x) :
    curvatureGradContractionDirLM (I := I) (M := M) g s B x Wx w =
      ∑ i : Fin (Module.finrank ℝ E),
        ((2 : ℝ) • riemannOp (tensorCov (I := I) g 0 s) x (B i x) w
            (tensorSlotZeroEvalFib (I := I) (M := M) x s (B i x) Wx) -
          tensorSlotZeroEvalFib (I := I) (M := M) x s
            (riemannOp (LeviCivita (I := I) g) x (B i x) w (B i x)) Wx) := rfl

noncomputable def curvatureGradContractionDirCLM
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (B : Fin (Module.finrank ℝ E) → Π b : M, TangentSpace I b)
    (x : M) (Wx : TensorRSSpace 0 (s + 1) I x) :
    TangentSpace I x →L[ℝ] TensorRSSpace 0 s I x :=
  haveI : T2Space (TangentSpace I x) := inferInstanceAs (T2Space E)
  haveI : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  LinearMap.toContinuousLinearMap (curvatureGradContractionDirLM (I := I) (M := M) g s B x Wx)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
@[simp] lemma gradTermDirCLM_apply
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (B : Fin (Module.finrank ℝ E) → Π b : M, TangentSpace I b)
    (x : M) (Wx : TensorRSSpace 0 (s + 1) I x) (w : TangentSpace I x) :
    curvatureGradContractionDirCLM (I := I) (M := M) g s B x Wx w =
      ∑ i : Fin (Module.finrank ℝ E),
        ((2 : ℝ) • riemannOp (tensorCov (I := I) g 0 s) x (B i x) w
            (tensorSlotZeroEvalFib (I := I) (M := M) x s (B i x) Wx) -
          tensorSlotZeroEvalFib (I := I) (M := M) x s
            (riemannOp (LeviCivita (I := I) g) x (B i x) w (B i x)) Wx) := by
  rw [curvatureGradContractionDirCLM, LinearMap.coe_toContinuousLinearMap']
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
lemma gradTermDirCLM_value_add
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (B : Fin (Module.finrank ℝ E) → Π b : M, TangentSpace I b)
    (x : M) (W₁ W₂ : TensorRSSpace 0 (s + 1) I x) :
    curvatureGradContractionDirCLM (I := I) (M := M) g s B x (W₁ + W₂) =
      curvatureGradContractionDirCLM (I := I) (M := M) g s B x W₁ + curvatureGradContractionDirCLM
        (I := I) (M := M) g s B x W₂ := by
  apply ContinuousLinearMap.ext
  intro w
  rw [add_apply, gradTermDirCLM_apply, gradTermDirCLM_apply, gradTermDirCLM_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_add (tensorSlotZeroEvalFib (I := I) (M := M) x s (B i x)) W₁ W₂,
    map_add (riemannOp (tensorCov (I := I) g 0 s) x (B i x) w), smul_add,
    map_add (tensorSlotZeroEvalFib (I := I) (M := M) x s
      (riemannOp (LeviCivita (I := I) g) x (B i x) w (B i x))) W₁ W₂]
  abel

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
lemma gradTermDirCLM_value_smul
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (B : Fin (Module.finrank ℝ E) → Π b : M, TangentSpace I b)
    (x : M) (c : ℝ) (W : TensorRSSpace 0 (s + 1) I x) :
    curvatureGradContractionDirCLM (I := I) (M := M) g s B x (c • W) =
      c • curvatureGradContractionDirCLM (I := I) (M := M) g s B x W := by
  apply ContinuousLinearMap.ext
  intro w
  rw [smul_apply, gradTermDirCLM_apply, gradTermDirCLM_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_smul (tensorSlotZeroEvalFib (I := I) (M := M) x s (B i x)) c W,
    map_smul (riemannOp (tensorCov (I := I) g 0 s) x (B i x) w),
    map_smul (tensorSlotZeroEvalFib (I := I) (M := M) x s
      (riemannOp (LeviCivita (I := I) g) x (B i x) w (B i x))) c W]
  rw [smul_sub, smul_comm (2 : ℝ) c]

noncomputable def curvatureGradContractionFib
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (B : Fin (Module.finrank ℝ E) → Π b : M, TangentSpace I b)
    (x : M) :
    TensorRSSpace 0 (s + 1) I x →L[ℝ] TensorRSSpace 0 (s + 1) I x :=
  haveI : FiniteDimensional ℝ (TensorRSSpace 0 (s + 1) I x) :=
    inferInstanceAs (FiniteDimensional ℝ (Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x))
  haveI : T2Space (TensorRSSpace 0 (s + 1) I x) :=
    inferInstanceAs (T2Space (Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x))
  LinearMap.toContinuousLinearMap
    { toFun := fun Wx =>
        covGradBundleEquiv (I := I) (M := M) 0 s x
          (curvatureGradContractionDirCLM (I := I) (M := M) g s B x Wx)
      map_add' := fun W₁ W₂ => by
        rw [gradTermDirCLM_value_add (I := I) (M := M) g s B x W₁ W₂, map_add]
      map_smul' := fun c W => by
        rw [gradTermDirCLM_value_smul (I := I) (M := M) g s B x c W, map_smul]
        rfl }


omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
lemma gradTermFib_apply
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (B : Fin (Module.finrank ℝ E) → Π b : M, TangentSpace I b)
    (x : M) (Wx : TensorRSSpace 0 (s + 1) I x) :
    curvatureGradContractionFib (I := I) (M := M) g s B x Wx =
      covGradBundleEquiv (I := I) (M := M) 0 s x
        (curvatureGradContractionDirCLM (I := I) (M := M) g s B x Wx) := by
  have : FiniteDimensional ℝ (TensorRSSpace 0 (s + 1) I x) :=
    inferInstanceAs (FiniteDimensional ℝ (Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x))
  have : T2Space (TensorRSSpace 0 (s + 1) I x) :=
    inferInstanceAs (T2Space (Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x))
  rw [curvatureGradContractionFib, LinearMap.coe_toContinuousLinearMap']
  rfl

omit [CompactSpace M] in
lemma gradTermFib_covGrad_slice_eq
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s) (x : M)
    (a : Fin (Module.finrank ℝ E)) :
    tensor0SToTensorRS (I := I) (M := M) x
        (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
            curvatureGradContractionFib (I := I) (M := M) g s (smoothOrthoFrame (I := I) g x) x
              ((covGrad (I := I) (M := M) g 0 s S).toSection x))
            (unitZeroSec (I := I) (M := M) x))
          (smoothOrthoFrame (I := I) g x a x)) =
      (2 : ℝ) • ∑ i : Fin (Module.finrank ℝ E),
          riemannSec (tensorCov (I := I) g 0 s) (smoothOrthoFrame (I := I) g x i)
            (smoothOrthoFrame (I := I) g x a)
            (covApply (tensorCov (I := I) g 0 s) (smoothOrthoFrame (I := I) g x i)
              (fun y : M => S.toSection y)) x -
        ∑ i : Fin (Module.finrank ℝ E),
          (tensorCov (I := I) g 0 s).toFun (fun y : M => S.toSection y) x
            (riemannOp (LeviCivita (I := I) g) x (smoothOrthoFrame (I := I) g x i x)
              (smoothOrthoFrame (I := I) g x a x) (smoothOrthoFrame (I := I) g x i x)) := by
  classical
  set B : Fin (Module.finrank ℝ E) → Π b : M, TangentSpace I b :=
    fun i => smoothOrthoFrame (I := I) g x i with hB
  set Wx : TensorRSSpace 0 (s + 1) I x := (covGrad (I := I) (M := M) g 0 s S).toSection x with hWx
  rw [gradTermFib_apply (I := I) (M := M) g s B x Wx]
  rw [tensor0S_curry_covGradBundleEquiv_unit (I := I) (M := M) s x
    (curvatureGradContractionDirCLM (I := I) (M := M) g s B x Wx) (B a x)]
  rw [tensor0SAsRS_unit_recover (I := I) (M := M) s x
    (curvatureGradContractionDirCLM (I := I) (M := M) g s B x Wx (B a x))]
  rw [gradTermDirCLM_apply (I := I) (M := M) g s B x Wx (B a x)]
  rw [Finset.sum_sub_distrib, Finset.smul_sum]
  apply congrArg₂ (fun T U => T - U)
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hWx, slot0SliceFib_covGrad_eq (I := I) (M := M) g s S x (B i x)]
    rw [riemannSec_eq_riemannOp_tensorCov (I := I) g 0 s
      (smoothOrthoFrame_smooth (I := I) g x i) (smoothOrthoFrame_smooth (I := I) g x a)
      (covApplyRS_contMDiff (I := I) g 0 s S.toSection.contMDiff
        (smoothOrthoFrame_smooth (I := I) g x i))]
    rfl
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hWx, slot0SliceFib_covGrad_eq (I := I) (M := M) g s S x
      (riemannOp (LeviCivita (I := I) g) x (B i x) (B a x) (B i x))]


omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] in
lemma slot0SliceFib_section_contMDiff
    (s : ℕ)
    {Y : Π b : M, TensorRSSpace 0 (s + 1) I b}
    (hY : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 0 (s + 1) ℝ E)) ∞
      (fun b : M => TotalSpace.mk' (TensorRSModel 0 (s + 1) ℝ E)
        (E := fun z : M => TensorRSSpace 0 (s + 1) I z) b (Y b)))
    {V : Π b : M, TangentSpace I b}
    (hV : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% V)) :
    ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 0 s ℝ E)) ∞
      (fun b : M => TotalSpace.mk' (TensorRSModel 0 s ℝ E)
        (E := fun z : M => TensorRSSpace 0 s I z) b
        (tensorSlotZeroEvalFib (I := I) (M := M) b s (V b) (Y b))) := by
  have heq : (fun b : M => TotalSpace.mk' (TensorRSModel 0 s ℝ E)
      (E := fun z : M => TensorRSSpace 0 s I z) b
      (tensorSlotZeroEvalFib (I := I) (M := M) b s (V b) (Y b))) =
      (fun b : M => TotalSpace.mk' (TensorRSModel 0 s ℝ E)
        (E := fun z : M => TensorRSSpace 0 s I z) b
        ((show TangentSpace I b →L[ℝ] TensorRSSpace 0 s I b from
          (covGradBundleEquiv (I := I) (M := M) 0 s b).symm (Y b)) (V b))) := by
    funext b
    rw [slot0SliceFib_eq_covGradBundleEquiv_symm (I := I) (M := M) b s (V b) (Y b)]
  rw [heq]
  have hHom : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] TensorRSModel 0 s ℝ E)) ∞
      (fun b : M => TotalSpace.mk' (E →L[ℝ] TensorRSModel 0 s ℝ E)
        (E := fun z : M => TangentSpace I z →L[ℝ] TensorRSSpace 0 s I z) b
        ((covGradBundleEquiv (I := I) (M := M) 0 s b).symm (Y b))) :=
    (covGradBundleEquiv_symm_contMDiff_totalSpace (I := I) (M := M) 0 s).comp hY
  exact ContMDiff.clm_bundle_apply (b := fun b : M => b)
    (ϕ := fun b => (covGradBundleEquiv (I := I) (M := M) 0 s b).symm (Y b))
    (v := fun b => V b) hHom hV

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
lemma gradTermDirCLM_homSection_contMDiff
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    {B : Fin (Module.finrank ℝ E) → Π b : M, TangentSpace I b}
    (hB : ∀ i, ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (B i)))
    {Y : Π b : M, TensorRSSpace 0 (s + 1) I b}
    (hY : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 0 (s + 1) ℝ E)) ∞
      (fun b : M => TotalSpace.mk' (TensorRSModel 0 (s + 1) ℝ E)
        (E := fun z : M => TensorRSSpace 0 (s + 1) I z) b (Y b))) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] TensorRSModel 0 s ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] TensorRSModel 0 s ℝ E)
        (E := fun z : M => TangentSpace I z →L[ℝ] TensorRSSpace 0 s I z) x
        (curvatureGradContractionDirCLM (I := I) (M := M) g s B x (Y x))) := by
  classical
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := E) (V₁ := fun z : M => TangentSpace I z)
    (F₂ := TensorRSModel 0 s ℝ E) (V₂ := fun z : M => TensorRSSpace 0 s I z)
    (φ := fun x => curvatureGradContractionDirCLM (I := I) (M := M) g s B x (Y x))
  intro Z
  have hval : (fun x : M => TotalSpace.mk' (TensorRSModel 0 s ℝ E)
      (E := fun z : M => TensorRSSpace 0 s I z) x
      (curvatureGradContractionDirCLM (I := I) (M := M) g s B x (Y x) (Z x))) =
      (fun x : M => TotalSpace.mk' (TensorRSModel 0 s ℝ E)
        (E := fun z : M => TensorRSSpace 0 s I z) x
        (∑ i : Fin (Module.finrank ℝ E),
          ((2 : ℝ) • riemannOp (tensorCov (I := I) g 0 s) x (B i x) (Z x)
              (tensorSlotZeroEvalFib (I := I) (M := M) x s (B i x) (Y x)) -
            tensorSlotZeroEvalFib (I := I) (M := M) x s
              (riemannOp (LeviCivita (I := I) g) x (B i x) (Z x) (B i x)) (Y x)))) := by
    funext x
    rw [gradTermDirCLM_apply]
  rw [hval]
  refine ContMDiff.sum_section (s := Finset.univ) (fun i _ => ?_)
  have hRarm : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 0 s ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel 0 s ℝ E)
        (E := fun z : M => TensorRSSpace 0 s I z) x
        ((2 : ℝ) • riemannOp (tensorCov (I := I) g 0 s) x (B i x) (Z x)
          (tensorSlotZeroEvalFib (I := I) (M := M) x s (B i x) (Y x)))) := by
    have hslice := slot0SliceFib_section_contMDiff (I := I) (M := M) s hY (hB i)
    have hRsec : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 0 s ℝ E)) ∞
        (fun x : M => TotalSpace.mk' (TensorRSModel 0 s ℝ E)
          (E := fun z : M => TensorRSSpace 0 s I z) x
          (riemannSec (tensorCov (I := I) g 0 s) (B i) Z
            (fun y : M => tensorSlotZeroEvalFib (I := I) (M := M) y s (B i y) (Y y)) x)) :=
      riemannSec_contMDiff (cov := tensorCov (I := I) g 0 s) (hB i) Z.contMDiff hslice
    have hpt : (fun x : M => TotalSpace.mk' (TensorRSModel 0 s ℝ E)
        (E := fun z : M => TensorRSSpace 0 s I z) x
        ((2 : ℝ) • riemannOp (tensorCov (I := I) g 0 s) x (B i x) (Z x)
          (tensorSlotZeroEvalFib (I := I) (M := M) x s (B i x) (Y x)))) =
        (fun x : M => TotalSpace.mk' (TensorRSModel 0 s ℝ E)
          (E := fun z : M => TensorRSSpace 0 s I z) x
          ((2 : ℝ) • riemannSec (tensorCov (I := I) g 0 s) (B i) Z
            (fun y : M => tensorSlotZeroEvalFib (I := I) (M := M) y s (B i y) (Y y)) x)) := by
      funext x
      rw [riemannOp_apply_smooth (cov := tensorCov (I := I) g 0 s) (hB i) Z.contMDiff hslice]
    rw [hpt]
    exact ContMDiff.smul_section (𝕜 := ℝ) (contMDiff_const (c := (2 : ℝ))) hRsec
  have hC5arm : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 0 s ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel 0 s ℝ E)
        (E := fun z : M => TensorRSSpace 0 s I z) x
        (tensorSlotZeroEvalFib (I := I) (M := M) x s
          (riemannOp (LeviCivita (I := I) g) x (B i x) (Z x) (B i x)) (Y x))) := by
    have hdir : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
        (T% (fun x : M => riemannOp (LeviCivita (I := I) g) x (B i x) (Z x) (B i x))) := by
      have hsec : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
          (T% (fun y : M => riemannSec (LeviCivita (I := I) g) (B i) Z (B i) y)) :=
        riemannSec_contMDiff (cov := LeviCivita (I := I) g) (hB i) Z.contMDiff (hB i)
      refine hsec.congr ?_
      intro x
      exact congrArg (TotalSpace.mk' E (E := fun z : M => TangentSpace I z) x)
        (riemannOp_apply_smooth (cov := LeviCivita (I := I) g) (hB i) Z.contMDiff (hB i))
    exact slot0SliceFib_section_contMDiff (I := I) (M := M) s hY hdir
  exact hRarm.sub_section hC5arm

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
lemma gradTermFib_frozen_section_contMDiff
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    {B : Fin (Module.finrank ℝ E) → Π b : M, TangentSpace I b}
    (hB : ∀ i, ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (B i)))
    {Y : Π b : M, TensorRSSpace 0 (s + 1) I b}
    (hY : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 0 (s + 1) ℝ E)) ∞
      (fun b : M => TotalSpace.mk' (TensorRSModel 0 (s + 1) ℝ E)
        (E := fun z : M => TensorRSSpace 0 (s + 1) I z) b (Y b))) :
    ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 0 (s + 1) ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel 0 (s + 1) ℝ E)
        (E := fun z : M => TensorRSSpace 0 (s + 1) I z) x
        (curvatureGradContractionFib (I := I) (M := M) g s B x (Y x))) := by
  have heq : (fun x : M => TotalSpace.mk' (TensorRSModel 0 (s + 1) ℝ E)
      (E := fun z : M => TensorRSSpace 0 (s + 1) I z) x
      (curvatureGradContractionFib (I := I) (M := M) g s B x (Y x))) =
      (fun x : M => TotalSpace.mk' (TensorRSModel 0 (s + 1) ℝ E)
        (E := fun z : M => TensorRSSpace 0 (s + 1) I z) x
        (covGradBundleEquiv (I := I) (M := M) 0 s x
          (curvatureGradContractionDirCLM (I := I) (M := M) g s B x (Y x)))) := by
    funext x
    rw [gradTermFib_apply (I := I) (M := M) g s B x (Y x)]
  rw [heq]
  exact (covGradBundleEquiv_contMDiff_totalSpace (I := I) (M := M) 0 s).comp
    (gradTermDirCLM_homSection_contMDiff (I := I) (M := M) g s hB hY)

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
lemma frameSum_riemannOp_LeviCivita_eq_neg_ricEndoRaised
    (g : SmoothRiemannianMetric I M) (x : M)
    (e : Fin (Module.finrank ℝ E) → TangentSpace I x)
    (horth : ∀ i j : Fin (Module.finrank ℝ E),
      g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0)
    (v : TangentSpace I x) :
    ∑ i : Fin (Module.finrank ℝ E), riemannOp (LeviCivita (I := I) g) x (e i) v (e i) =
      - ricEndoRaisedFib (I := I) g x v := by
  classical
  apply SmoothRiemannianMetric.eq_of_inner_eq (I := I) g
  intro ζ
  rw [map_sum, sum_apply, map_neg]
  have hflip : ∀ i : Fin (Module.finrank ℝ E),
      g.inner x (riemannOp (LeviCivita (I := I) g) x (e i) v (e i)) ζ =
        - g.inner x (riemannOp (LeviCivita (I := I) g) x (e i) v ζ) (e i) := by
    intro i
    have hskew := riemannOp_metric_skew (I := I) g x (e i) v (e i) ζ
    have hsymm : g.inner x (e i) (riemannOp (LeviCivita (I := I) g) x (e i) v ζ) =
        g.inner x (riemannOp (LeviCivita (I := I) g) x (e i) v ζ) (e i) :=
      g.symm x _ _
    rw [hsymm] at hskew
    linarith [hskew]
  rw [Finset.sum_congr rfl (fun i _ => hflip i), Finset.sum_neg_distrib]
  rw [neg_apply, inner_ricEndoRaisedFib (I := I) (M := M) g x v ζ,
    ricciTensor_eq_orthonormal_trace (I := I) g x v ζ e horth]

private noncomputable def curvatureGradContractionBilin
    (g : SmoothRiemannianMetric I M) (s : ℕ) (x : M) (w : TangentSpace I x)
    (Wx : TensorRSSpace 0 (s + 1) I x) (m : Fin s → E) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  haveI : T2Space (TangentSpace I x) := inferInstanceAs (T2Space E)
  haveI : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  letI : TopologicalSpace (TensorRSSpace 0 s I x) :=
    tensorRSSpaceTopologicalSpace 0 s x
  letI : AddCommGroup (TensorRSSpace 0 s I x) := tensorRSSpaceAddCommGroup 0 s x
  letI : Module ℝ (TensorRSSpace 0 s I x) := tensorRSSpaceModule 0 s x
  letI : ContinuousAdd (TensorRSSpace 0 s I x) := tensorRSSpace_continuousAdd 0 s x
  letI : ContinuousSMul ℝ (TensorRSSpace 0 s I x) := tensorRSSpace_continuousSMul 0 s x
  haveI iFD : FiniteDimensional ℝ (TensorRSSpace 0 s I x) :=
    inferInstanceAs (FiniteDimensional ℝ (Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x))
  haveI iT2 : T2Space (TensorRSSpace 0 s I x) :=
    inferInstanceAs (T2Space (Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x))
  let evalCLM : TensorRSSpace 0 s I x →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun T => Tensor0SSpace.toModel
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from T)
            (unitZeroSec (I := I) (M := M) x)) m
        map_add' := fun T T' => by
          simp only [show (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from T + T') =
              (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from T) +
                (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from T') from rfl,
            add_apply, Tensor0SSpace.toModel_add]
        map_smul' := fun c T => by
          simp only [show (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from c • T) =
              c • (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from T) from rfl,
            smul_apply, Tensor0SSpace.toModel_smul,
            smul_apply, RingHom.id_apply] }
  let sliceDirCLM : TangentSpace I x →L[ℝ] TensorRSSpace 0 s I x :=
    LinearMap.toContinuousLinearMap
      { toFun := fun b => tensorSlotZeroEvalFib (I := I) (M := M) x s b Wx
        map_add' := fun b b' => slot0SliceFib_dir_add (I := I) (M := M) x s b b' Wx
        map_smul' := fun c b => slot0SliceFib_dir_smul (I := I) (M := M) x s c b Wx }
  letI : AddCommMonoid (TensorRSSpace 0 s I x →L[ℝ] TensorRSSpace 0 s I x) :=
    ContinuousLinearMap.addCommMonoid
  letI : ContinuousAdd (TensorRSSpace 0 s I x →L[ℝ] TensorRSSpace 0 s I x) :=
    inferInstance
  letI : AddCommMonoid
      (TangentSpace I x →L[ℝ] TensorRSSpace 0 s I x →L[ℝ] TensorRSSpace 0 s I x) :=
    ContinuousLinearMap.addCommMonoid
  LinearMap.toContinuousLinearMap
    { toFun := fun a => evalCLM.comp
        ((riemannOp (tensorCov (I := I) g 0 s) x a w).comp sliceDirCLM)
      map_add' := fun a a' => by
        apply ContinuousLinearMap.ext; intro b
        simp only [add_apply, ContinuousLinearMap.comp_apply,
          (riemannOp (tensorCov (I := I) g 0 s) x).map_add a a']
        exact evalCLM.map_add _ _
      map_smul' := fun c a => by
        apply ContinuousLinearMap.ext; intro b
        simp only [smul_apply, ContinuousLinearMap.comp_apply,
          RingHom.id_apply, (riemannOp (tensorCov (I := I) g 0 s) x).map_smul c a]
        exact evalCLM.map_smul c _ }

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
@[simp] private lemma rTermBilin_apply
    (g : SmoothRiemannianMetric I M) (s : ℕ) (x : M) (w : TangentSpace I x)
    (Wx : TensorRSSpace 0 (s + 1) I x) (m : Fin s → E) (a b : TangentSpace I x) :
    curvatureGradContractionBilin (I := I) (M := M) g s x w Wx m a b =
      Tensor0SSpace.toModel
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
          riemannOp (tensorCov (I := I) g 0 s) x a w
            (tensorSlotZeroEvalFib (I := I) (M := M) x s b Wx))
          (unitZeroSec (I := I) (M := M) x)) m := by
  rw [curvatureGradContractionBilin]
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousLinearMap.comp_apply]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
private lemma gradTermDirCLM_summand_toModel
    (g : SmoothRiemannianMetric I M) (s : ℕ) (x : M)
    (B : Fin (Module.finrank ℝ E) → Π b : M, TangentSpace I b)
    (w : TangentSpace I x) (Wx : TensorRSSpace 0 (s + 1) I x) (m : Fin s → E)
    (i : Fin (Module.finrank ℝ E)) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
          (2 : ℝ) • riemannOp (tensorCov (I := I) g 0 s) x (B i x) w
              (tensorSlotZeroEvalFib (I := I) (M := M) x s (B i x) Wx) -
            tensorSlotZeroEvalFib (I := I) (M := M) x s
              (riemannOp (LeviCivita (I := I) g) x (B i x) w (B i x)) Wx)
          (unitZeroSec (I := I) (M := M) x)) m =
      (2 : ℝ) * curvatureGradContractionBilin (I := I) (M := M) g s x w Wx m (B i x) (B i x) -
        Tensor0SSpace.toModel
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
            tensorSlotZeroEvalFib (I := I) (M := M) x s
              (riemannOp (LeviCivita (I := I) g) x (B i x) w (B i x)) Wx)
            (unitZeroSec (I := I) (M := M) x)) m := by
  rw [show (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
        (2 : ℝ) • riemannOp (tensorCov (I := I) g 0 s) x (B i x) w
            (tensorSlotZeroEvalFib (I := I) (M := M) x s (B i x) Wx) -
          tensorSlotZeroEvalFib (I := I) (M := M) x s
            (riemannOp (LeviCivita (I := I) g) x (B i x) w (B i x)) Wx) =
      (2 : ℝ) • (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
          riemannOp (tensorCov (I := I) g 0 s) x (B i x) w
            (tensorSlotZeroEvalFib (I := I) (M := M) x s (B i x) Wx)) -
        (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
          tensorSlotZeroEvalFib (I := I) (M := M) x s
            (riemannOp (LeviCivita (I := I) g) x (B i x) w (B i x)) Wx) from rfl]
  rw [sub_apply, smul_apply,
    Tensor0SSpace.toModel_sub, Tensor0SSpace.toModel_smul, sub_apply, smul_apply]
  rw [rTermBilin_apply (I := I) (M := M) g s x w Wx m (B i x) (B i x)]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] in
lemma toModel_unit_finsum {ι : Type*} (s : ℕ) (x : M) (fs : Finset ι)
    (T : ι → TensorRSSpace 0 s I x) (m : Fin s → E) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from ∑ i ∈ fs, T i)
          (unitZeroSec (I := I) (M := M) x)) m =
      ∑ i ∈ fs, Tensor0SSpace.toModel
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from T i)
          (unitZeroSec (I := I) (M := M) x)) m := by
  classical
  induction fs using Finset.induction with
  | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      rw [show (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
            (0 : TensorRSSpace 0 s I x)) (unitZeroSec (I := I) (M := M) x) =
          (0 : Tensor0SSpace s I x) from zero_apply _]
      rw [Tensor0SSpace.toModel_zero, zero_apply]
  | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      rw [show (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from T a + ∑ i ∈ t, T i)
            (unitZeroSec (I := I) (M := M) x) =
          (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from T a)
              (unitZeroSec (I := I) (M := M) x) +
            (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from ∑ i ∈ t, T i)
              (unitZeroSec (I := I) (M := M) x) from by
        rw [show (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from T a + ∑ i ∈ t, T i) =
            (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from T a) +
              (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from ∑ i ∈ t, T i) from rfl,
          add_apply]]
      rw [Tensor0SSpace.toModel_add, add_apply, ih]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] in
lemma eval_unit_finsum {ι : Type*} (s : ℕ) (x : M) (fs : Finset ι)
    (T : ι → TensorRSSpace 0 s I x) (m : Fin s → TangentSpace I x) :
    Tensor0SSpace.eval
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from ∑ i ∈ fs, T i)
          (unitZeroSec (I := I) (M := M) x)) m =
      ∑ i ∈ fs, Tensor0SSpace.eval
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from T i)
          (unitZeroSec (I := I) (M := M) x)) m := by
  simpa only [Tensor0SSpace.toModel_apply_tangent] using
    toModel_unit_finsum (I := I) (M := M) s x fs T
      (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (m i))

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
lemma gradTermDirCLM_frame_independent
    (g : SmoothRiemannianMetric I M) (s : ℕ) (x : M)
    (B C : Fin (Module.finrank ℝ E) → Π b : M, TangentSpace I b)
    (hBorth : ∀ i j : Fin (Module.finrank ℝ E),
      g.inner x (B i x) (B j x) = if i = j then (1 : ℝ) else 0)
    (hCorth : ∀ i j : Fin (Module.finrank ℝ E),
      g.inner x (C i x) (C j x) = if i = j then (1 : ℝ) else 0)
    (Wx : TensorRSSpace 0 (s + 1) I x) :
    curvatureGradContractionDirCLM (I := I) (M := M) g s B x Wx =
      curvatureGradContractionDirCLM (I := I) (M := M) g s C x Wx := by
  classical
  apply ContinuousLinearMap.ext
  intro w
  rw [gradTermDirCLM_apply, gradTermDirCLM_apply]
  apply tensorRSSpace_ext (𝕜 := ℝ) 0 s x
  intro D
  apply Tensor0SSpace.toModel_injective
  refine ContinuousMultilinearMap.ext (fun m => ?_)
  have hredD : ∀ F : Fin (Module.finrank ℝ E) → Π b : M, TangentSpace I b,
      Tensor0SSpace.toModel
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
            ∑ i : Fin (Module.finrank ℝ E),
              ((2 : ℝ) • riemannOp (tensorCov (I := I) g 0 s) x (F i x) w
                  (tensorSlotZeroEvalFib (I := I) (M := M) x s (F i x) Wx) -
                tensorSlotZeroEvalFib (I := I) (M := M) x s
                  (riemannOp (LeviCivita (I := I) g) x (F i x) w (F i x)) Wx)) D) m =
        tensor00Scalar (I := I) (M := M) x D *
          ∑ i : Fin (Module.finrank ℝ E),
            Tensor0SSpace.toModel
              ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
                (2 : ℝ) • riemannOp (tensorCov (I := I) g 0 s) x (F i x) w
                    (tensorSlotZeroEvalFib (I := I) (M := M) x s (F i x) Wx) -
                  tensorSlotZeroEvalFib (I := I) (M := M) x s
                    (riemannOp (LeviCivita (I := I) g) x (F i x) w (F i x)) Wx)
                (unitZeroSec (I := I) (M := M) x)) m := by
    intro F
    set T : TensorRSSpace 0 s I x :=
      ∑ i : Fin (Module.finrank ℝ E),
        ((2 : ℝ) • riemannOp (tensorCov (I := I) g 0 s) x (F i x) w
            (tensorSlotZeroEvalFib (I := I) (M := M) x s (F i x) Wx) -
          tensorSlotZeroEvalFib (I := I) (M := M) x s
            (riemannOp (LeviCivita (I := I) g) x (F i x) w (F i x)) Wx) with hT
    have hstep : Tensor0SSpace.toModel
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from T) D) m =
        tensor00Scalar (I := I) (M := M) x D *
          Tensor0SSpace.toModel
            ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from T)
              (unitZeroSec (I := I) (M := M) x)) m := by
      conv_lhs => rw [tensor0S_zero_span (I := I) (M := M) x D]
      rw [ContinuousLinearMap.map_smul]
      simp only [Tensor0SSpace.toModel_smul,
        smul_apply, smul_eq_mul]
    rw [hstep, hT]
    apply congrArg (fun z : ℝ => tensor00Scalar (I := I) (M := M) x D * z)
    exact toModel_unit_finsum (I := I) (M := M) s x Finset.univ
      (fun i => (2 : ℝ) • riemannOp (tensorCov (I := I) g 0 s) x (F i x) w
            (tensorSlotZeroEvalFib (I := I) (M := M) x s (F i x) Wx) -
          tensorSlotZeroEvalFib (I := I) (M := M) x s
            (riemannOp (LeviCivita (I := I) g) x (F i x) w (F i x)) Wx) m
  rw [hredD B, hredD C]
  apply congrArg (fun z : ℝ => tensor00Scalar (I := I) (M := M) x D * z)
  rw [Finset.sum_congr rfl (fun i _ =>
    gradTermDirCLM_summand_toModel (I := I) (M := M) g s x B w Wx m i),
    Finset.sum_congr rfl (fun i _ =>
    gradTermDirCLM_summand_toModel (I := I) (M := M) g s x C w Wx m i)]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  apply congrArg₂ (fun a b : ℝ => a - b)
  · rw [← Finset.mul_sum, ← Finset.mul_sum]
    apply congrArg (fun z : ℝ => 2 * z)
    rw [orthonormal_basis_bilin_trace (I := I) g x
      (curvatureGradContractionBilin (I := I) (M := M) g s x w Wx m)
        (fun i => B i x) hBorth,
      orthonormal_basis_bilin_trace (I := I) g x
        (curvatureGradContractionBilin (I := I) (M := M) g s x w Wx m)
        (fun i => C i x) hCorth]
  · have hsliceSum : ∀ F : Fin (Module.finrank ℝ E) → Π b : M, TangentSpace I b,
        (∑ i : Fin (Module.finrank ℝ E),
            Tensor0SSpace.toModel ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
              tensorSlotZeroEvalFib (I := I) (M := M) x s
                (riemannOp (LeviCivita (I := I) g) x (F i x) w (F i x)) Wx)
              (unitZeroSec (I := I) (M := M) x)) m) =
          Tensor0SSpace.toModel ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
            tensorSlotZeroEvalFib (I := I) (M := M) x s
              (∑ i : Fin (Module.finrank ℝ E),
                riemannOp (LeviCivita (I := I) g) x (F i x) w (F i x)) Wx)
            (unitZeroSec (I := I) (M := M) x)) m := by
      intro F
      let sliceLM : TangentSpace I x →ₗ[ℝ] TensorRSSpace 0 s I x :=
        { toFun := fun v => tensorSlotZeroEvalFib (I := I) (M := M) x s v Wx
          map_add' := fun v v' => slot0SliceFib_dir_add (I := I) (M := M) x s v v' Wx
          map_smul' := fun c v => slot0SliceFib_dir_smul (I := I) (M := M) x s c v Wx }
      have hdir : tensorSlotZeroEvalFib (I := I) (M := M) x s
            (∑ i : Fin (Module.finrank ℝ E),
              riemannOp (LeviCivita (I := I) g) x (F i x) w (F i x)) Wx =
          ∑ i : Fin (Module.finrank ℝ E),
            tensorSlotZeroEvalFib (I := I) (M := M) x s
              (riemannOp (LeviCivita (I := I) g) x (F i x) w (F i x)) Wx :=
        map_sum sliceLM (fun i => riemannOp (LeviCivita (I := I) g) x (F i x) w (F i x))
          Finset.univ
      rw [hdir]
      exact (toModel_unit_finsum (I := I) (M := M) s x Finset.univ
        (fun i => tensorSlotZeroEvalFib (I := I) (M := M) x s
          (riemannOp (LeviCivita (I := I) g) x (F i x) w (F i x)) Wx) m).symm
    rw [hsliceSum B, hsliceSum C]
    rw [frameSum_riemannOp_LeviCivita_eq_neg_ricEndoRaised (I := I) (M := M) g x
        (fun i => B i x) hBorth w,
      frameSum_riemannOp_LeviCivita_eq_neg_ricEndoRaised (I := I) (M := M) g x
        (fun i => C i x) hCorth w]

end Curvature
end Geometry
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/Bochner/Tensor/Pointwise/FirstOrder/Fiber.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/Bochner/Tensor/Pointwise/FirstOrder/Section.lean ======
section


open DifferentialGeometry.TensorMetric
  (tensor00Scalar
    tensor0SAsRS_apply
    tensor0SToTensorRS
    tensor0S_uncurry_cons_eval_orthonormal_natural)
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Connection


noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Geometry
namespace Curvature

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [CompactSpace M] [I.Boundaryless] in
lemma gradTermFib_moving_section_contMDiff
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    {Y : Π b : M, TensorRSSpace 0 (s + 1) I b}
    (hY : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 0 (s + 1) ℝ E)) ∞
      (fun b : M => TotalSpace.mk' (TensorRSModel 0 (s + 1) ℝ E)
        (E := fun z : M => TensorRSSpace 0 (s + 1) I z) b (Y b))) :
    ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 0 (s + 1) ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel 0 (s + 1) ℝ E)
        (E := fun z : M => TensorRSSpace 0 (s + 1) I z) x
        (curvatureGradContractionFib (I := I) (M := M) g s (smoothOrthoFrame (I := I) g x) x
          (Y x))) := by
  classical
  intro x₀
  have hfrozen : ContMDiffAt I (I.prod 𝓘(ℝ, TensorRSModel 0 (s + 1) ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel 0 (s + 1) ℝ E)
        (E := fun z : M => TensorRSSpace 0 (s + 1) I z) x
        (curvatureGradContractionFib (I := I) (M := M) g s (smoothOrthoFrame (I := I) g x₀) x
          (Y x))) x₀ :=
    gradTermFib_frozen_section_contMDiff (I := I) (M := M) g s
      (fun i => smoothOrthoFrame_smooth (I := I) g x₀ i) hY x₀
  refine hfrozen.congr_of_eventuallyEq ?_
  filter_upwards [smoothOrthoFrameNeighborhood_mem_nhds (I := I) (M := M) x₀] with y hy
  refine congrArg (TotalSpace.mk' (TensorRSModel 0 (s + 1) ℝ E)
    (E := fun z : M => TensorRSSpace 0 (s + 1) I z) y) ?_
  rw [gradTermFib_apply, gradTermFib_apply,
    gradTermDirCLM_frame_independent (I := I) (M := M) g s y
      (fun i => smoothOrthoFrame (I := I) g y i) (fun i => smoothOrthoFrame (I := I) g x₀ i)
      (fun i j => smoothOrthoFrame_orthonormal_at_center (I := I) g y i j)
      (fun i j => smoothOrthoFrame_orthonormal (I := I) g x₀ hy i j) (Y y)]

noncomputable def curvatureGradContractionSection
    (g : SmoothRiemannianMetric I M) (s : ℕ) (W : SmoothCcTensor g 0 (s + 1)) :
    SmoothCcTensor g 0 (s + 1) where
  toSection :=
    { toFun := fun x : M =>
        curvatureGradContractionFib (I := I) (M := M) g s (smoothOrthoFrame (I := I) g x) x
          (W.toSection x)
      contMDiff_toFun :=
        gradTermFib_moving_section_contMDiff (I := I) (M := M) g s W.toSection.contMDiff_toFun }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [I.Boundaryless] in
@[simp] lemma curvatureGradContractionSection_toSection
    (g : SmoothRiemannianMetric I M) (s : ℕ) (W : SmoothCcTensor g 0 (s + 1)) (x : M) :
    (curvatureGradContractionSection (I := I) (M := M) g s W).toSection x =
      curvatureGradContractionFib (I := I) (M := M) g s (smoothOrthoFrame (I := I) g x) x
        (W.toSection x) := rfl

noncomputable def curvatureCommutatorRemainderSection
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s) :
    SmoothCcTensor g 0 (s + 1) :=
  pointwiseTensorCurv (I := I) (M := M) g s S -
    curvatureGradContractionSection (I := I) (M := M) g s (covGrad (I := I) (M := M) g 0 s S)

lemma curvatureCommutatorRemainderSection_slice_eq
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s) (x : M)
    (a : Fin (Module.finrank ℝ E)) :
    tensor0SToTensorRS (I := I) (M := M) x
        (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
            (curvatureCommutatorRemainderSection (I := I) (M := M) g s S).toSection x)
            (unitZeroSec (I := I) (M := M) x))
          (smoothOrthoFrame (I := I) g x a x)) =
      ∑ i : Fin (Module.finrank ℝ E),
        nablaTensorCurvSec (I := I) g (tensorCov (I := I) g 0 s)
          (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i)
          (smoothOrthoFrame (I := I) g x a) (fun y : M => S.toSection y) x := by
  classical
  have hsub : (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
        (curvatureCommutatorRemainderSection (I := I) (M := M) g s S).toSection x) =
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
        (pointwiseTensorCurv (I := I) (M := M) g s S).toSection x) -
        (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
          (curvatureGradContractionSection (I := I) (M := M) g s
            (covGrad (I := I) (M := M) g 0 s S)).toSection x) := by
    rw [curvatureCommutatorRemainderSection, SmoothCcTensor.toSection_sub]; rfl
  rw [hsub, sub_apply, map_sub, sub_apply,
    tensor0SAsRS_sub (I := I) (M := M) s x]
  rw [show (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
        (curvatureGradContractionSection (I := I) (M := M) g s
          (covGrad (I := I) (M := M) g 0 s S)).toSection x) =
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
        curvatureGradContractionFib (I := I) (M := M) g s (smoothOrthoFrame (I := I) g x) x
          ((covGrad (I := I) (M := M) g 0 s S).toSection x)) from rfl]
  rw [slot0_read_curv_eq_frameFree (I := I) (M := M) g s S
    (smoothOrthoFrame_smooth (I := I) g x a) x]
  rw [gradTermFib_covGrad_slice_eq (I := I) (M := M) g s S x a]
  abel

lemma curvatureCommutatorRemainderSection_slice_eval_value_local
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s) (x : M)
    (a : Fin (Module.finrank ℝ E)) (m : Fin s → TangentSpace I x) :
    Tensor0SSpace.eval
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
          tensor0SToTensorRS (I := I) (M := M) x
            (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x
              ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
                (curvatureCommutatorRemainderSection (I := I) (M := M) g s S).toSection x)
                (unitZeroSec (I := I) (M := M) x))
              (smoothOrthoFrame (I := I) g x a x)))
          (unitZeroSec (I := I) (M := M) x)) m =
      - ∑ k : Fin s,
          Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g s S x)
            (Function.update m k
              (∑ i : Fin (Module.finrank ℝ E),
                nablaBaseSlotCurv (I := I) g
                  (ContMDiffSection.mk (smoothOrthoFrame (I := I) g x i)
                    (smoothOrthoFrame_smooth (I := I) g x i))
                  (ContMDiffSection.mk (smoothOrthoFrame (I := I) g x i)
                    (smoothOrthoFrame_smooth (I := I) g x i))
                  (ContMDiffSection.mk (smoothOrthoFrame (I := I) g x a)
                    (smoothOrthoFrame_smooth (I := I) g x a)) x (m k))) := by
  classical
  set Ba : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ContMDiffSection.mk (smoothOrthoFrame (I := I) g x a)
      (smoothOrthoFrame_smooth (I := I) g x a) with hBa
  set A : Π b : M, Tensor0SSpace s I b := unitEvalSection (I := I) (M := M) g s S with hA
  rw [show (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
        tensor0SToTensorRS (I := I) (M := M) x
          (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x
            ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
              (curvatureCommutatorRemainderSection (I := I) (M := M) g s S).toSection x)
              (unitZeroSec (I := I) (M := M) x))
            (smoothOrthoFrame (I := I) g x a x))) =
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
        ∑ i : Fin (Module.finrank ℝ E),
          nablaTensorCurvSec (I := I) g (tensorCov (I := I) g 0 s)
            (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i)
            (smoothOrthoFrame (I := I) g x a) (fun y : M => S.toSection y) x) from
    curvatureCommutatorRemainderSection_slice_eq (I := I) (M := M) g s S x a]
  rw [eval_unit_finsum (I := I) (M := M) s x Finset.univ
    (fun i => nablaTensorCurvSec (I := I) g (tensorCov (I := I) g 0 s)
      (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i)
      (smoothOrthoFrame (I := I) g x a) (fun y : M => S.toSection y) x) m]
  have hper : ∀ i : Fin (Module.finrank ℝ E),
      Tensor0SSpace.eval ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
        nablaTensorCurvSec (I := I) g (tensorCov (I := I) g 0 s)
          (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i)
          (smoothOrthoFrame (I := I) g x a) (fun y : M => S.toSection y) x)
        (unitZeroSec (I := I) (M := M) x)) m =
      Tensor0SSpace.eval
        (nablaTensor0SCurv (I := I) g s
          (ContMDiffSection.mk (smoothOrthoFrame (I := I) g x i)
            (smoothOrthoFrame_smooth (I := I) g x i))
          (ContMDiffSection.mk (smoothOrthoFrame (I := I) g x i)
            (smoothOrthoFrame_smooth (I := I) g x i)) Ba A x) m := by
    intro i
    exact nablaTensorCurvSec_tensorRSCov_unitEval (I := I) (M := M) g s
      (ContMDiffSection.mk (smoothOrthoFrame (I := I) g x i)
        (smoothOrthoFrame_smooth (I := I) g x i))
      (ContMDiffSection.mk (smoothOrthoFrame (I := I) g x i)
        (smoothOrthoFrame_smooth (I := I) g x i))
      (ContMDiffSection.mk (smoothOrthoFrame (I := I) g x a)
        (smoothOrthoFrame_smooth (I := I) g x a)) S.toSection x ▸ rfl
  rw [Finset.sum_congr rfl (fun i _ => hper i)]
  rw [frame_sum_nablaTensor0SCurv_diag_baseSlot_eval (I := I) g s Ba A
    (contMDiff_unitEvalSection (I := I) (M := M) g s S) x m]

lemma curvatureCommutatorRemainderSection_value_local
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S₁ S₂ : SmoothCcTensor g 0 s) (x : M)
    (hx : S₁.toSection x = S₂.toSection x) :
    (curvatureCommutatorRemainderSection (I := I) (M := M) g s S₁).toSection x =
      (curvatureCommutatorRemainderSection (I := I) (M := M) g s S₂).toSection x := by
  classical
  apply tensorRSSpace_ext (𝕜 := ℝ) 0 (s + 1) x
  intro D
  apply tensor0SSpace_ext (𝕜 := ℝ) (s + 1) x
  intro v
  have hredD : ∀ T : TensorRSSpace 0 (s + 1) I x,
      ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from T) D) v =
        tensor00Scalar (I := I) (M := M) x D *
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from T)
            (unitZeroSec (I := I) (M := M) x)) v := by
    intro T
    conv_lhs => rw [tensor0S_zero_span (I := I) (M := M) x D]
    rw [ContinuousLinearMap.map_smul]
    simp only [smul_apply, smul_eq_mul]
  rw [hredD, hredD]
  apply congrArg (fun z : ℝ => tensor00Scalar (I := I) (M := M) x D * z)
  obtain ⟨w, m, hcons⟩ : ∃ (w : TangentSpace I x) (m : Fin s → TangentSpace I x),
      v = Fin.cons w m := ⟨v 0, Fin.tail v, (Fin.cons_self_tail v).symm⟩
  subst hcons
  change Tensor0SSpace.eval
      ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
        (curvatureCommutatorRemainderSection (I := I) (M := M) g s S₁).toSection x)
        (unitZeroSec (I := I) (M := M) x)) (Fin.cons w m) =
    Tensor0SSpace.eval
      ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
        (curvatureCommutatorRemainderSection (I := I) (M := M) g s S₂).toSection x)
        (unitZeroSec (I := I) (M := M) x)) (Fin.cons w m)
  rw [tensor0S_uncurry_cons_eval_orthonormal_natural (I := I) g _
    (fun a => smoothOrthoFrame (I := I) g x a x)
    (fun u => smoothOrthoFrame_parsevalExpand (I := I) (M := M) g x u) w m,
    tensor0S_uncurry_cons_eval_orthonormal_natural (I := I) g _
    (fun a => smoothOrthoFrame (I := I) g x a x)
    (fun u => smoothOrthoFrame_parsevalExpand (I := I) (M := M) g x u) w m]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  apply congrArg (fun z : ℝ =>
    g.inner x (smoothOrthoFrame (I := I) g x a x) w • z)
  have hbridge : ∀ S : SmoothCcTensor g 0 s,
      Tensor0SSpace.eval
          (tensor0SCurry (I := I) (M := M) s x
            ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
              (curvatureCommutatorRemainderSection (I := I) (M := M) g s S).toSection x)
              (unitZeroSec (I := I) (M := M) x))
            (smoothOrthoFrame (I := I) g x a x)) m =
        Tensor0SSpace.eval
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
            tensor0SToTensorRS (I := I) (M := M) x
              (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x
                ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
                  (curvatureCommutatorRemainderSection (I := I) (M := M) g s S).toSection x)
                  (unitZeroSec (I := I) (M := M) x))
                (smoothOrthoFrame (I := I) g x a x)))
            (unitZeroSec (I := I) (M := M) x)) m := by
    intro S
    rw [tensor0SAsRS_apply (I := I) (M := M) x _ (unitZeroSec (I := I) (M := M) x),
      tensor00Scalar_unitZeroSec (I := I) (M := M) x, one_smul]
  rw [hbridge S₁, hbridge S₂]
  rw [curvatureCommutatorRemainderSection_slice_eval_value_local (I := I) (M := M) g s S₁ x a m,
    curvatureCommutatorRemainderSection_slice_eval_value_local (I := I) (M := M) g s S₂ x a m]
  rw [show unitEvalSection (I := I) (M := M) g s S₁ x =
      unitEvalSection (I := I) (M := M) g s S₂ x from by
    rw [unitEvalSection_apply, unitEvalSection_apply, hx]]

omit [I.Boundaryless] in
lemma curvatureGradContractionSection_toSection_add
    (g : SmoothRiemannianMetric I M) (s : ℕ) (W₁ W₂ : SmoothCcTensor g 0 (s + 1)) (x : M) :
    (curvatureGradContractionSection (I := I) (M := M) g s (W₁ + W₂)).toSection x =
      (curvatureGradContractionSection (I := I) (M := M) g s W₁).toSection x +
        (curvatureGradContractionSection (I := I) (M := M) g s W₂).toSection x := by
  rw [curvatureGradContractionSection_toSection, curvatureGradContractionSection_toSection, curvatureGradContractionSection_toSection]
  rw [show (W₁ + W₂).toSection x = W₁.toSection x + W₂.toSection x from by
    rw [SmoothCcTensor.toSection_add, ContMDiffSection.coe_add, Pi.add_apply]]
  rw [map_add]

omit [I.Boundaryless] in
lemma curvatureGradContractionSection_toSection_smul
    (g : SmoothRiemannianMetric I M) (s : ℕ) (c : ℝ) (W : SmoothCcTensor g 0 (s + 1)) (x : M) :
    (curvatureGradContractionSection (I := I) (M := M) g s (c • W)).toSection x =
      c • (curvatureGradContractionSection (I := I) (M := M) g s W).toSection x := by
  rw [curvatureGradContractionSection_toSection, curvatureGradContractionSection_toSection]
  rw [show (c • W).toSection x = c • W.toSection x from by
    rw [SmoothCcTensor.toSection_smul, ContMDiffSection.coe_smul, Pi.smul_apply]]
  rw [map_smul]

omit [I.Boundaryless] in
lemma curvatureGradContractionSection_value_local
    (g : SmoothRiemannianMetric I M) (s : ℕ) (W₁ W₂ : SmoothCcTensor g 0 (s + 1)) (x : M)
    (hx : W₁.toSection x = W₂.toSection x) :
    (curvatureGradContractionSection (I := I) (M := M) g s W₁).toSection x =
      (curvatureGradContractionSection (I := I) (M := M) g s W₂).toSection x := by
  rw [curvatureGradContractionSection_toSection, curvatureGradContractionSection_toSection, hx]

omit [I.Boundaryless] in
theorem exists_curvatureGradContractionSection_homTensorRSFieldApply (g : SmoothRiemannianMetric I M) (s : ℕ) :
    ∃ H_R : HomTensorRSField (E := E) (M := M) 0 (s + 1) (s + 1) I,
      ∀ W : SmoothCcTensor g 0 (s + 1),
        curvatureGradContractionSection (I := I) (M := M) g s W =
          homTensorRSFieldApply (I := I) (M := M) g 0 (s + 1) (s + 1) H_R W :=
  exists_value_local_homTensorRSFieldApply (I := I) (M := M) g 0 (s + 1) (s + 1)
    (fun W => curvatureGradContractionSection (I := I) (M := M) g s W)
    (fun W₁ W₂ x => curvatureGradContractionSection_toSection_add (I := I) (M := M) g s W₁ W₂ x)
    (fun c W x => curvatureGradContractionSection_toSection_smul (I := I) (M := M) g s c W x)
    (fun W₁ W₂ x hW => curvatureGradContractionSection_value_local (I := I) (M := M) g s W₁ W₂ x hW)

omit [CompactSpace M] in
lemma pointwiseTensorCurv_toSection_add
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S₁ S₂ : SmoothCcTensor g 0 s) (x : M) :
    (pointwiseTensorCurv (I := I) (M := M) g s (S₁ + S₂)).toSection x =
      (pointwiseTensorCurv (I := I) (M := M) g s S₁).toSection x +
        (pointwiseTensorCurv (I := I) (M := M) g s S₂).toSection x := by
  classical
  have hRoughGrad : rawTensorConnLapSmooth (I := I) g 0 (s + 1)
        (covGrad (I := I) (M := M) g 0 s (S₁ + S₂)) =
      rawTensorConnLapSmooth (I := I) g 0 (s + 1) (covGrad (I := I) (M := M) g 0 s S₁) +
        rawTensorConnLapSmooth (I := I) g 0 (s + 1) (covGrad (I := I) (M := M) g 0 s S₂) := by
    rw [covGrad_add (I := I) (M := M) g 0 s S₁ S₂]
    apply SmoothCcTensor.ext; apply ContMDiffSection.ext; intro y
    rw [SmoothCcTensor.toSection_add, ContMDiffSection.coe_add, Pi.add_apply,
      rawTensorConnLapSmooth_toSection_apply, rawTensorConnLapSmooth_toSection_apply,
      rawTensorConnLapSmooth_toSection_apply]
    rw [show (fun z : M => (covGrad (I := I) (M := M) g 0 s S₁ +
          covGrad (I := I) (M := M) g 0 s S₂).toSection z) =
        (fun z : M => (covGrad (I := I) (M := M) g 0 s S₁).toSection z) +
          (fun z : M => (covGrad (I := I) (M := M) g 0 s S₂).toSection z) from by
      funext z; rw [SmoothCcTensor.toSection_add, ContMDiffSection.coe_add, Pi.add_apply]]
    exact rawTensorConnLap_add (I := I) g 0 (s + 1)
      (fun z => ((covGrad (I := I) (M := M) g 0 s S₁).toSection.contMDiff z).mdifferentiableAt
        (by simp))
      (fun z => ((covGrad (I := I) (M := M) g 0 s S₂).toSection.contMDiff z).mdifferentiableAt
        (by simp))
      (fun z i => (covApplyRS_contMDiff (I := I) g 0 (s + 1)
        (covGrad (I := I) (M := M) g 0 s S₁).toSection.contMDiff
        (smoothOrthoFrame_smooth (I := I) g z i) z).mdifferentiableAt (by simp))
      (fun z i => (covApplyRS_contMDiff (I := I) g 0 (s + 1)
        (covGrad (I := I) (M := M) g 0 s S₂).toSection.contMDiff
        (smoothOrthoFrame_smooth (I := I) g z i) z).mdifferentiableAt (by simp)) y
  have hGradRough : covGrad (I := I) (M := M) g 0 s
        (rawTensorConnLapSmooth (I := I) g 0 s (S₁ + S₂)) =
      covGrad (I := I) (M := M) g 0 s (rawTensorConnLapSmooth (I := I) g 0 s S₁) +
        covGrad (I := I) (M := M) g 0 s (rawTensorConnLapSmooth (I := I) g 0 s S₂) := by
    rw [← covGrad_add (I := I) (M := M) g 0 s]
    refine congrArg (covGrad (I := I) (M := M) g 0 s) ?_
    apply SmoothCcTensor.ext; apply ContMDiffSection.ext; intro y
    rw [SmoothCcTensor.toSection_add, ContMDiffSection.coe_add, Pi.add_apply,
      rawTensorConnLapSmooth_toSection_apply, rawTensorConnLapSmooth_toSection_apply,
      rawTensorConnLapSmooth_toSection_apply]
    rw [show (fun z : M => (S₁ + S₂).toSection z) =
        (fun z : M => S₁.toSection z) + (fun z : M => S₂.toSection z) from by
      funext z; rw [SmoothCcTensor.toSection_add, ContMDiffSection.coe_add, Pi.add_apply]]
    exact rawTensorConnLap_add (I := I) g 0 s
      (fun z => (S₁.toSection.contMDiff z).mdifferentiableAt (by simp))
      (fun z => (S₂.toSection.contMDiff z).mdifferentiableAt (by simp))
      (fun z i => (covApplyRS_contMDiff (I := I) g 0 s S₁.toSection.contMDiff
        (smoothOrthoFrame_smooth (I := I) g z i) z).mdifferentiableAt (by simp))
      (fun z i => (covApplyRS_contMDiff (I := I) g 0 s S₂.toSection.contMDiff
        (smoothOrthoFrame_smooth (I := I) g z i) z).mdifferentiableAt (by simp)) y
  rw [pointwiseTensorCurv_toSection_eq_sub, pointwiseTensorCurv_toSection_eq_sub,
    pointwiseTensorCurv_toSection_eq_sub, hRoughGrad, hGradRough]
  rw [SmoothCcTensor.toSection_add, ContMDiffSection.coe_add, Pi.add_apply,
    SmoothCcTensor.toSection_add, ContMDiffSection.coe_add, Pi.add_apply]
  abel

omit [CompactSpace M] in
lemma pointwiseTensorCurv_toSection_smul
    (g : SmoothRiemannianMetric I M) (s : ℕ) (c : ℝ) (S : SmoothCcTensor g 0 s) (x : M) :
    (pointwiseTensorCurv (I := I) (M := M) g s (c • S)).toSection x =
      c • (pointwiseTensorCurv (I := I) (M := M) g s S).toSection x := by
  classical
  have hRoughGrad : rawTensorConnLapSmooth (I := I) g 0 (s + 1)
        (covGrad (I := I) (M := M) g 0 s (c • S)) =
      c • rawTensorConnLapSmooth (I := I) g 0 (s + 1) (covGrad (I := I) (M := M) g 0 s S) := by
    rw [covGrad_smul (I := I) (M := M) g 0 s c S]
    apply SmoothCcTensor.ext; apply ContMDiffSection.ext; intro y
    rw [SmoothCcTensor.toSection_smul, ContMDiffSection.coe_smul, Pi.smul_apply,
      rawTensorConnLapSmooth_toSection_apply, rawTensorConnLapSmooth_toSection_apply]
    rw [show (fun z : M => (c • covGrad (I := I) (M := M) g 0 s S).toSection z) =
        (fun z : M => c • (covGrad (I := I) (M := M) g 0 s S).toSection z) from by
      funext z; rw [SmoothCcTensor.toSection_smul, ContMDiffSection.coe_smul, Pi.smul_apply]]
    exact rawTensorConnLap_smul (I := I) g 0 (s + 1) c
      (fun z => ((covGrad (I := I) (M := M) g 0 s S).toSection.contMDiff z).mdifferentiableAt
        (by simp))
      (fun z i => (covApplyRS_contMDiff (I := I) g 0 (s + 1)
        (covGrad (I := I) (M := M) g 0 s S).toSection.contMDiff
        (smoothOrthoFrame_smooth (I := I) g z i) z).mdifferentiableAt (by simp)) y
  have hGradRough : covGrad (I := I) (M := M) g 0 s
        (rawTensorConnLapSmooth (I := I) g 0 s (c • S)) =
      c • covGrad (I := I) (M := M) g 0 s (rawTensorConnLapSmooth (I := I) g 0 s S) := by
    rw [← covGrad_smul (I := I) (M := M) g 0 s]
    refine congrArg (covGrad (I := I) (M := M) g 0 s) ?_
    apply SmoothCcTensor.ext; apply ContMDiffSection.ext; intro y
    rw [SmoothCcTensor.toSection_smul, ContMDiffSection.coe_smul, Pi.smul_apply,
      rawTensorConnLapSmooth_toSection_apply, rawTensorConnLapSmooth_toSection_apply]
    rw [show (fun z : M => (c • S).toSection z) =
        (fun z : M => c • S.toSection z) from by
      funext z; rw [SmoothCcTensor.toSection_smul, ContMDiffSection.coe_smul, Pi.smul_apply]]
    exact rawTensorConnLap_smul (I := I) g 0 s c
      (fun z => (S.toSection.contMDiff z).mdifferentiableAt (by simp))
      (fun z i => (covApplyRS_contMDiff (I := I) g 0 s S.toSection.contMDiff
        (smoothOrthoFrame_smooth (I := I) g z i) z).mdifferentiableAt (by simp)) y
  rw [pointwiseTensorCurv_toSection_eq_sub, pointwiseTensorCurv_toSection_eq_sub,
    hRoughGrad, hGradRough]
  rw [SmoothCcTensor.toSection_smul, ContMDiffSection.coe_smul, Pi.smul_apply,
    SmoothCcTensor.toSection_smul, ContMDiffSection.coe_smul, Pi.smul_apply, smul_sub]

lemma curvatureCommutatorRemainderSection_toSection_add
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S₁ S₂ : SmoothCcTensor g 0 s) (x : M) :
    (curvatureCommutatorRemainderSection (I := I) (M := M) g s (S₁ + S₂)).toSection x =
      (curvatureCommutatorRemainderSection (I := I) (M := M) g s S₁).toSection x +
        (curvatureCommutatorRemainderSection (I := I) (M := M) g s S₂).toSection x := by
  rw [curvatureCommutatorRemainderSection, curvatureCommutatorRemainderSection,
    curvatureCommutatorRemainderSection]
  rw [SmoothCcTensor.toSection_sub, SmoothCcTensor.toSection_sub, SmoothCcTensor.toSection_sub,
    ContMDiffSection.coe_sub, ContMDiffSection.coe_sub, ContMDiffSection.coe_sub,
    Pi.sub_apply, Pi.sub_apply, Pi.sub_apply]
  rw [pointwiseTensorCurv_toSection_add (I := I) (M := M) g s S₁ S₂]
  rw [covGrad_add (I := I) (M := M) g 0 s S₁ S₂,
    curvatureGradContractionSection_toSection_add (I := I) (M := M) g s
      (covGrad (I := I) (M := M) g 0 s S₁) (covGrad (I := I) (M := M) g 0 s S₂) x]
  abel

lemma curvatureCommutatorRemainderSection_toSection_smul
    (g : SmoothRiemannianMetric I M) (s : ℕ) (c : ℝ) (S : SmoothCcTensor g 0 s) (x : M) :
    (curvatureCommutatorRemainderSection (I := I) (M := M) g s (c • S)).toSection x =
      c • (curvatureCommutatorRemainderSection (I := I) (M := M) g s S).toSection x := by
  rw [curvatureCommutatorRemainderSection, curvatureCommutatorRemainderSection]
  rw [SmoothCcTensor.toSection_sub, SmoothCcTensor.toSection_sub,
    ContMDiffSection.coe_sub, ContMDiffSection.coe_sub, Pi.sub_apply, Pi.sub_apply]
  rw [pointwiseTensorCurv_toSection_smul (I := I) (M := M) g s c S]
  rw [covGrad_smul (I := I) (M := M) g 0 s c S,
    curvatureGradContractionSection_toSection_smul (I := I) (M := M) g s c
      (covGrad (I := I) (M := M) g 0 s S) x]
  rw [smul_sub]

theorem exists_curvatureCommutatorRemainderSection_homTensorRSFieldApply (g : SmoothRiemannianMetric I M) (s : ℕ) :
    ∃ H_dR : HomTensorRSField (E := E) (M := M) 0 s (s + 1) I,
      ∀ S : SmoothCcTensor g 0 s,
        curvatureCommutatorRemainderSection (I := I) (M := M) g s S =
          homTensorRSFieldApply (I := I) (M := M) g 0 s (s + 1) H_dR S :=
  exists_value_local_homTensorRSFieldApply (I := I) (M := M) g 0 s (s + 1)
    (fun S => curvatureCommutatorRemainderSection (I := I) (M := M) g s S)
    (fun S₁ S₂ x => curvatureCommutatorRemainderSection_toSection_add (I := I) (M := M) g s S₁ S₂ x)
    (fun c S x => curvatureCommutatorRemainderSection_toSection_smul (I := I) (M := M) g s c S x)
    (fun S₁ S₂ x hS => curvatureCommutatorRemainderSection_value_local (I := I) (M := M) g s S₁ S₂ x hS)

theorem exists_pointwiseTensorCurv_firstOrder_homField_section
    (g : SmoothRiemannianMetric I M) (s : ℕ) :
    ∃ (H_R : HomTensorRSField (E := E) (M := M) 0 (s + 1) (s + 1) I)
      (H_dR : HomTensorRSField (E := E) (M := M) 0 s (s + 1) I),
      ∀ S : SmoothCcTensor g 0 s,
        pointwiseTensorCurv (I := I) (M := M) g s S =
          homTensorRSFieldApply (I := I) (M := M) g 0 (s + 1) (s + 1) H_R
            (covGrad (I := I) (M := M) g 0 s S) +
          homTensorRSFieldApply (I := I) (M := M) g 0 s (s + 1) H_dR S := by
  obtain ⟨H_R, hH_R⟩ := exists_curvatureGradContractionSection_homTensorRSFieldApply (I := I) (M := M) (E := E) g s
  obtain ⟨H_dR, hH_dR⟩ := exists_curvatureCommutatorRemainderSection_homTensorRSFieldApply (I := I) (M := M) (E := E) g s
  refine ⟨H_R, H_dR, fun S => ?_⟩
  have hdecomp : pointwiseTensorCurv (I := I) (M := M) g s S =
      curvatureGradContractionSection (I := I) (M := M) g s (covGrad (I := I) (M := M) g 0 s S) +
        curvatureCommutatorRemainderSection (I := I) (M := M) g s S := by
    rw [curvatureCommutatorRemainderSection]
    abel
  rw [hdecomp, hH_R (covGrad (I := I) (M := M) g 0 s S), hH_dR S]

end Curvature
end Geometry
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/Bochner/Tensor/Pointwise/FirstOrder/Section.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/ConnectionLaplacian/Garding/AllOrder.lean ======
section


open DifferentialGeometry.TensorMetric (riemannianFiberNormSq riemannianFiberNormSq_add_le
  riemannianFiberNormSq_nonneg)

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection


noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.Tensor
open DifferentialGeometry.Analysis.Sobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


theorem exists_secondCovGrad_l2NormSq_le_rawConnLap_covariantTensor
    (g : SmoothRiemannianMetric I M) (s : ℕ) :
    ∃ Cg : ℝ, 0 ≤ Cg ∧
      ∀ S : SmoothCcTensor g 0 s,
        tensorL2Norm (I := I) (M := M) g 0 (s + 1 + 1)
            (covGrad (I := I) (M := M) g 0 (s + 1)
              (covGrad (I := I) (M := M) g 0 s S)).toFun ^ 2 ≤
          Cg *
            (tensorL2Norm (I := I) (M := M) g 0 s
                (rawTensorConnLapSmooth (I := I) g 0 s S).toFun ^ 2 +
              tensorL2Norm (I := I) (M := M) g 0 s S.toFun ^ 2) := by
  obtain ⟨Ccross, hCcross, hcross⟩ := exists_integrated_curvatureCrossBound (I := I) (M := M) g s
  refine ⟨2 + 2 * Ccross, by positivity, fun S => ?_⟩
  exact secondCovGrad_l2NormSq_le_of_cross_bound (I := I) (M := M) g s S Ccross hCcross (hcross S)

omit [CompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem norm_iteratedCovGrad_comp
    (g : SmoothRiemannianMetric I M) (s j i : ℕ) (S : SmoothCcTensor g 0 s) :
    ‖iteratedCovGrad g 0 (s + j) i (iteratedCovGrad g 0 s j S)‖ =
      ‖iteratedCovGrad g 0 s (j + i) S‖ := by
  have hsq :
      ‖iteratedCovGrad g 0 (s + j) i (iteratedCovGrad g 0 s j S)‖ ^ 2 =
        ‖iteratedCovGrad g 0 s (j + i) S‖ ^ 2 := by
    rw [← tensorL2Norm_toFun_eq_norm (I := I) (M := M) g
        (iteratedCovGrad g 0 (s + j) i (iteratedCovGrad g 0 s j S)),
      ← tensorL2Norm_toFun_eq_norm (I := I) (M := M) g (iteratedCovGrad g 0 s (j + i) S),
      tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq (I := I) (M := M) g
        ((s + j) + i) (iteratedCovGrad g 0 (s + j) i (iteratedCovGrad g 0 s j S)),
      tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq (I := I) (M := M) g
        (s + (j + i)) (iteratedCovGrad g 0 s (j + i) S)]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    exact riemannianFiberNormSq_iteratedCovGrad_comp (I := I) (M := M) g 0 s j i S x
  have h1 : 0 ≤ ‖iteratedCovGrad g 0 (s + j) i (iteratedCovGrad g 0 s j S)‖ := norm_nonneg _
  have h2 : 0 ≤ ‖iteratedCovGrad g 0 s (j + i) S‖ := norm_nonneg _
  nlinarith [hsq, h1, h2]

theorem exists_iteratedCovGrad_pointwiseTensorCurv_l2Norm_le
    (g : SmoothRiemannianMetric I M) (s : ℕ) :
    ∃ K : ℕ → ℝ, (∀ p, 0 ≤ K p) ∧
      ∀ (p : ℕ) (S : SmoothCcTensor g 0 s),
        ‖iteratedCovGrad g 0 (s + 1) p (pointwiseTensorCurv (I := I) (M := M) g s S)‖ ≤
          K p * ∑ a ∈ Finset.range (p + 2), ‖iteratedCovGrad g 0 s a S‖ := by
  classical
  obtain ⟨H_R, H_dR, hsec⟩ :=
    exists_pointwiseTensorCurv_firstOrder_homField_section (I := I) (M := M) g s
  obtain ⟨ccR, hccR_nn, hccR⟩ :=
    exists_homTensorRSFieldApply_on_jet_iteratedCovGrad_window_bound (I := I) (M := M) g 0 s 1 (s + 1) H_R
  obtain ⟨ccdR, hccdR_nn, hccdR⟩ :=
    exists_homTensorRSFieldApply_on_jet_iteratedCovGrad_window_bound (I := I) (M := M) g 0 s 0 (s + 1) H_dR
  refine ⟨fun p => Real.sqrt (2 * ccR p + 2 * ccdR p), fun p => Real.sqrt_nonneg _,
    fun p S => ?_⟩
  set Kp : ℝ := Real.sqrt (2 * ccR p + 2 * ccdR p) with hKp_def
  have hKp_nn : 0 ≤ Kp := Real.sqrt_nonneg _
  have hKp_sq : Kp ^ 2 = 2 * ccR p + 2 * ccdR p := by
    rw [hKp_def, Real.sq_sqrt (by have := hccR_nn p; have := hccdR_nn p; linarith)]
  set riemannianFiberNormSqS : ℕ → M → ℝ := fun a x =>
    riemannianFiberNormSq (I := I) (M := M) g 0 (s + a) x ((iteratedCovGrad g 0 s a S).toSection x)
    with hriemannianFiberNormSqS_def
  have hriemannianFiberNormSqS_nn : ∀ a x, 0 ≤ riemannianFiberNormSqS a x := fun a x =>
    riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 (s + a) x _
  set AR : SmoothCcTensor g 0 (s + 1) :=
    homTensorRSFieldApply (I := I) (M := M) g 0 (s + 1) (s + 1) H_R
      (covGrad (I := I) (M := M) g 0 s S)
    with hAR_def
  set AdR : SmoothCcTensor g 0 (s + 1) :=
    homTensorRSFieldApply (I := I) (M := M) g 0 s (s + 1) H_dR S with hAdR_def
  have hgradsplit :
      iteratedCovGrad g 0 (s + 1) p (pointwiseTensorCurv (I := I) (M := M) g s S) =
        iteratedCovGrad g 0 (s + 1) p AR + iteratedCovGrad g 0 (s + 1) p AdR := by
    rw [hsec S, ← hAR_def, ← hAdR_def, iteratedCovGrad_add (I := I) (M := M) g 0 (s + 1) p]
  have hpt : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 0 ((s + 1) + p) x
          ((iteratedCovGrad g 0 (s + 1) p (pointwiseTensorCurv (I := I) (M := M) g s S)).toSection
            x) ≤
        Kp ^ 2 * ∑ a ∈ Finset.range (p + 2), riemannianFiberNormSqS a x := by
    intro x
    have happ :
        (iteratedCovGrad g 0 (s + 1) p (pointwiseTensorCurv (I := I) (M := M) g s S)).toSection x =
          (iteratedCovGrad g 0 (s + 1) p AR).toSection x +
            (iteratedCovGrad g 0 (s + 1) p AdR).toSection x := by
      rw [hgradsplit, SmoothCcTensor.toSection_add]; rfl
    rw [happ]
    refine le_trans (riemannianFiberNormSq_add_le (I := I) (M := M) g 0 ((s + 1) + p) x
      ((iteratedCovGrad g 0 (s + 1) p AR).toSection x)
      ((iteratedCovGrad g 0 (s + 1) p AdR).toSection x)) ?_
    have hAR_w : riemannianFiberNormSq (I := I) (M := M) g 0 ((s + 1) + p) x
          ((iteratedCovGrad g 0 (s + 1) p AR).toSection x) ≤
        ccR p * ∑ i ∈ Finset.range (1 + p), riemannianFiberNormSqS (i + 1) x := by
      have h := hccR S p x
      rw [hriemannianFiberNormSqS_def]
      have hcov : iteratedCovGrad g 0 s 1 S = covGrad (I := I) (M := M) g 0 s S := by
        rfl
      rw [hcov] at h
      have hAR_eq :
          homTensorRSFieldApply (I := I) (M := M) g 0 (s + 1) (s + 1) H_R
              (covGrad (I := I) (M := M) g 0 s S) = AR := hAR_def.symm
      rw [hAR_eq] at h
      exact h
    have hAdR_w : riemannianFiberNormSq (I := I) (M := M) g 0 ((s + 1) + p) x
          ((iteratedCovGrad g 0 (s + 1) p AdR).toSection x) ≤
        ccdR p * ∑ i ∈ Finset.range (1 + p), riemannianFiberNormSqS i x := by
      have h := hccdR S p x
      have hreidx : ∀ i, riemannianFiberNormSq (I := I) (M := M) g 0 (s + (i + 0)) x
            ((iteratedCovGrad g 0 s (i + 0) S).toSection x) = riemannianFiberNormSqS i x := by
        intro i; rw [hriemannianFiberNormSqS_def]; simp only [Nat.add_zero]
      rw [Finset.sum_congr rfl (fun i _ => hreidx i)] at h
      rw [iteratedCovGrad_zero] at h
      have hAdR_eq :
          homTensorRSFieldApply (I := I) (M := M) g 0 (s + 0) (s + 1) H_dR S = AdR := by
        change homTensorRSFieldApply (I := I) (M := M) g 0 s (s + 1) H_dR S = AdR
        exact hAdR_def.symm
      rw [hAdR_eq] at h
      exact h
    have hsubR : ∑ i ∈ Finset.range (1 + p), riemannianFiberNormSqS (i + 1) x ≤
        ∑ a ∈ Finset.range (p + 2), riemannianFiberNormSqS a x := by
      have hIco : ∑ i ∈ Finset.range (1 + p), riemannianFiberNormSqS (i + 1) x =
          ∑ a ∈ Finset.Ico 1 (1 + (1 + p)), riemannianFiberNormSqS a x := by
        rw [Finset.sum_Ico_eq_sum_range]
        refine Finset.sum_congr (by congr 1; omega) (fun i _ => by rw [Nat.add_comm 1 i])
      rw [hIco]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun a _ _ => hriemannianFiberNormSqS_nn a x)
      intro a ha
      rw [Finset.mem_Ico] at ha; rw [Finset.mem_range]; omega
    have hsubdR : ∑ i ∈ Finset.range (1 + p), riemannianFiberNormSqS i x ≤
        ∑ a ∈ Finset.range (p + 2), riemannianFiberNormSqS a x := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun a _ _ => hriemannianFiberNormSqS_nn a x)
      intro a ha
      rw [Finset.mem_range] at ha ⊢; omega
    set FULL : ℝ := ∑ a ∈ Finset.range (p + 2), riemannianFiberNormSqS a x with hFULL_def
    have hFULL_nn : 0 ≤ FULL := Finset.sum_nonneg (fun a _ => hriemannianFiberNormSqS_nn a x)
    rw [hKp_sq]
    calc 2 * riemannianFiberNormSq (I := I) (M := M) g 0 ((s + 1) + p) x
              ((iteratedCovGrad g 0 (s + 1) p AR).toSection x) +
            2 * riemannianFiberNormSq (I := I) (M := M) g 0 ((s + 1) + p) x
              ((iteratedCovGrad g 0 (s + 1) p AdR).toSection x)
        ≤ 2 * (ccR p * ∑ i ∈ Finset.range (1 + p), riemannianFiberNormSqS (i + 1) x) +
            2 * (ccdR p * ∑ i ∈ Finset.range (1 + p), riemannianFiberNormSqS i x) :=
          add_le_add (by linarith [hAR_w]) (by linarith [hAdR_w])
      _ ≤ 2 * (ccR p * FULL) + 2 * (ccdR p * FULL) := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsubR (hccR_nn p)) (by norm_num)
          · exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsubdR (hccdR_nn p)) (by norm_num)
      _ = (2 * ccR p + 2 * ccdR p) * FULL := by ring
  have hL2 := tensorL2Norm_le_of_pointwise_fiberNormSq_bound_sum (I := I) (M := M) g
    (c := (s + 1) + p) (p + 2) (fun a => s + a) (fun a => iteratedCovGrad g 0 s a S)
    (iteratedCovGrad g 0 (s + 1) p (pointwiseTensorCurv (I := I) (M := M) g s S)) Kp hKp_nn
    (fun x => by simpa only [hriemannianFiberNormSqS_def] using hpt x)
  simpa only using hL2


private theorem iteratedRoughLapGrad_commutator_l2Norm_le
    (g : SmoothRiemannianMetric I M) (m : ℕ) :
    ∀ s : ℕ, ∃ Cfun : ℕ → ℝ, (∀ p, 0 ≤ Cfun p) ∧
      ∀ (p : ℕ) (S : SmoothCcTensor g 0 s),
        ‖iteratedCovGrad g 0 (s + m) p
            (rawTensorConnLapSmooth (I := I) g 0 (s + m) (iteratedCovGrad g 0 s m S) -
              iteratedCovGrad g 0 s m (rawTensorConnLapSmooth (I := I) g 0 s S))‖ ≤
          Cfun p * ∑ a ∈ Finset.range (m + p + 1), ‖iteratedCovGrad g 0 s a S‖ := by
  induction m with
  | zero =>
    intro s
    refine ⟨fun _ => 0, fun _ => le_refl _, fun p S => ?_⟩
    have hcomm0 :
        rawTensorConnLapSmooth (I := I) g 0 (s + 0) (iteratedCovGrad g 0 s 0 S) -
            iteratedCovGrad g 0 s 0 (rawTensorConnLapSmooth (I := I) g 0 s S) =
          (0 : SmoothCcTensor g 0 (s + 0)) := by
      simp only [iteratedCovGrad_zero, Nat.add_zero, sub_self]
    rw [hcomm0]
    have hz : iteratedCovGrad g 0 (s + 0) p (0 : SmoothCcTensor g 0 (s + 0)) =
        (0 : SmoothCcTensor g 0 (s + 0 + p)) := by
      have := iteratedCovGrad_sub (I := I) (M := M) g 0 (s + 0) p
        (0 : SmoothCcTensor g 0 (s + 0)) (0 : SmoothCcTensor g 0 (s + 0))
      simpa using this
    rw [hz, norm_zero]
    exact mul_nonneg (le_refl 0) (Finset.sum_nonneg (fun a _ => norm_nonneg _))
  | succ m ih =>
    intro s
    obtain ⟨Cm, hCm_nn, hCm⟩ := ih s
    obtain ⟨K, hK_nn, hK⟩ :=
      exists_iteratedCovGrad_pointwiseTensorCurv_l2Norm_le (I := I) (M := M) g (s + m)
    refine ⟨fun p => K p + Cm (p + 1), fun p => add_nonneg (hK_nn p) (hCm_nn (p + 1)),
      fun p S => ?_⟩
    have hsplit :
        rawTensorConnLapSmooth (I := I) g 0 (s + (m + 1)) (iteratedCovGrad g 0 s (m + 1) S) -
            iteratedCovGrad g 0 s (m + 1) (rawTensorConnLapSmooth (I := I) g 0 s S) =
          pointwiseTensorCurv (I := I) (M := M) g (s + m) (iteratedCovGrad g 0 s m S) +
            covGrad (I := I) (M := M) g 0 (s + m)
              (rawTensorConnLapSmooth (I := I) g 0 (s + m) (iteratedCovGrad g 0 s m S) -
                iteratedCovGrad g 0 s m (rawTensorConnLapSmooth (I := I) g 0 s S)) := by
      rw [iteratedCovGrad_succ (I := I) (M := M) g 0 s m S,
        iteratedCovGrad_succ (I := I) (M := M) g 0 s m
          (rawTensorConnLapSmooth (I := I) g 0 s S)]
      change rawTensorConnLapSmooth (I := I) g 0 (s + m + 1)
            (covGrad (I := I) (M := M) g 0 (s + m) (iteratedCovGrad g 0 s m S)) -
          covGrad (I := I) (M := M) g 0 (s + m)
            (iteratedCovGrad g 0 s m (rawTensorConnLapSmooth (I := I) g 0 s S)) =
        pointwiseTensorCurv (I := I) (M := M) g (s + m) (iteratedCovGrad g 0 s m S) +
          covGrad (I := I) (M := M) g 0 (s + m)
            (rawTensorConnLapSmooth (I := I) g 0 (s + m) (iteratedCovGrad g 0 s m S) -
              iteratedCovGrad g 0 s m (rawTensorConnLapSmooth (I := I) g 0 s S))
      rw [pointwiseTensorCurv_commutator_eq (I := I) (M := M) g (s + m)
          (iteratedCovGrad g 0 s m S),
        covGrad_sub (I := I) (M := M) g 0 (s + m)]
      abel
    set comm_m : SmoothCcTensor g 0 (s + m) :=
      rawTensorConnLapSmooth (I := I) g 0 (s + m) (iteratedCovGrad g 0 s m S) -
        iteratedCovGrad g 0 s m (rawTensorConnLapSmooth (I := I) g 0 s S) with hcomm_m
    set gradm : SmoothCcTensor g 0 (s + m) := iteratedCovGrad g 0 s m S with hgradm
    set fullSum : ℝ := ∑ a ∈ Finset.range (m + 1 + p + 1),
      ‖iteratedCovGrad g 0 s a S‖ with hfullSum
    have hfullSum_nn : 0 ≤ fullSum :=
      Finset.sum_nonneg (fun a _ => norm_nonneg _)
    rw [hsplit, iteratedCovGrad_add (I := I) (M := M) g 0 (s + (m + 1)) p]
    refine le_trans (norm_add_le _ _) ?_
    have harm1 :
        ‖iteratedCovGrad g 0 (s + (m + 1)) p
            (pointwiseTensorCurv (I := I) (M := M) g (s + m) gradm)‖ ≤
          K p * fullSum := by
      have hKb := hK p gradm
      have hreindex : ∀ a, ‖iteratedCovGrad g 0 (s + m) a gradm‖ =
          ‖iteratedCovGrad g 0 s (m + a) S‖ := by
        intro a
        rw [hgradm, norm_iteratedCovGrad_comp (I := I) (M := M) g s m a S]
      rw [Finset.sum_congr rfl (fun a _ => hreindex a)] at hKb
      have hsub : ∑ a ∈ Finset.range (p + 2), ‖iteratedCovGrad g 0 s (m + a) S‖ ≤ fullSum := by
        rw [hfullSum]
        have hIco : ∑ a ∈ Finset.range (p + 2), ‖iteratedCovGrad g 0 s (m + a) S‖ =
            ∑ b ∈ Finset.Ico m (m + (p + 2)), ‖iteratedCovGrad g 0 s b S‖ := by
          rw [Finset.sum_Ico_eq_sum_range]
          refine Finset.sum_congr ?_ (fun a _ => rfl)
          congr 1
          omega
        rw [hIco]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun b _ _ => norm_nonneg _)
        intro b hb
        rw [Finset.mem_Ico] at hb
        rw [Finset.mem_range]
        omega
      calc ‖iteratedCovGrad g 0 (s + (m + 1)) p
              (pointwiseTensorCurv (I := I) (M := M) g (s + m) gradm)‖
          ≤ K p * ∑ a ∈ Finset.range (p + 2), ‖iteratedCovGrad g 0 s (m + a) S‖ := hKb
        _ ≤ K p * fullSum := mul_le_mul_of_nonneg_left hsub (hK_nn p)
    have harm2 :
        ‖iteratedCovGrad g 0 (s + (m + 1)) p
            (covGrad (I := I) (M := M) g 0 (s + m) comm_m)‖ ≤
          Cm (p + 1) * fullSum := by
      have hcomp :
          ‖iteratedCovGrad g 0 (s + (m + 1)) p
              (covGrad (I := I) (M := M) g 0 (s + m) comm_m)‖ =
            ‖iteratedCovGrad g 0 (s + m) (p + 1) comm_m‖ := by
        have h := norm_iteratedCovGrad_comp (I := I) (M := M) g (s + m) 1 p comm_m
        rw [Nat.add_comm 1 p] at h
        exact h
      rw [hcomp]
      have hCmb := hCm (p + 1) S
      rw [← hcomm_m] at hCmb
      have hsum_eq : ∑ a ∈ Finset.range (m + (p + 1) + 1), ‖iteratedCovGrad g 0 s a S‖ =
        fullSum := by
        rw [hfullSum, show m + (p + 1) + 1 = m + 1 + p + 1 from by omega]
      rw [hsum_eq] at hCmb
      exact hCmb
    have hfinal : K p * fullSum + Cm (p + 1) * fullSum =
        (K p + Cm (p + 1)) * fullSum := by ring
    calc ‖iteratedCovGrad g 0 (s + (m + 1)) p
            (pointwiseTensorCurv (I := I) (M := M) g (s + m) gradm)‖ +
          ‖iteratedCovGrad g 0 (s + (m + 1)) p
            (covGrad (I := I) (M := M) g 0 (s + m) comm_m)‖
        ≤ K p * fullSum + Cm (p + 1) * fullSum := add_le_add harm1 harm2
      _ = (K p + Cm (p + 1)) * fullSum := hfinal

theorem exists_iteratedRoughLapGrad_commutator_l2Norm_le
    (g : SmoothRiemannianMetric I M) (s m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ S : SmoothCcTensor g 0 s,
        ‖rawTensorConnLapSmooth (I := I) g 0 (s + m) (iteratedCovGrad g 0 s m S) -
            iteratedCovGrad g 0 s m (rawTensorConnLapSmooth (I := I) g 0 s S)‖ ≤
          C * ∑ a ∈ Finset.range (m + 1), ‖iteratedCovGrad g 0 s a S‖ := by
  obtain ⟨Cfun, _hCfun_nn, hbound⟩ :=
    iteratedRoughLapGrad_commutator_l2Norm_le (I := I) (M := M) g m s
  refine ⟨Cfun 0, _hCfun_nn 0, fun S => ?_⟩
  have h := hbound 0 S
  simpa only [iteratedCovGrad_zero, Nat.add_zero, Nat.add_zero] using h

omit [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] in
private theorem rawTensorConnLapIter_rawTensorConnLapSmooth
    (g : SmoothRiemannianMetric I M) (s : ℕ) (i : ℕ) (S : SmoothCcTensor g 0 s) :
    rawTensorConnLapIter (I := I) g 0 s i (rawTensorConnLapSmooth (I := I) g 0 s S) =
      rawTensorConnLapIter (I := I) g 0 s (i + 1) S := by
  induction i with
  | zero => rfl
  | succ n ih =>
    rw [rawTensorConnLapIter_succ (I := I) g 0 s n
          (rawTensorConnLapSmooth (I := I) g 0 s S),
        ih, rawTensorConnLapIter_succ (I := I) g 0 s (n + 1) S]


private theorem exists_iteratedCovGrad_rawConnLap_l2Norm_le
    (g : SmoothRiemannianMetric I M) (a : ℕ) :
    ∀ s : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ S : SmoothCcTensor g 0 s,
        ‖iteratedCovGrad g 0 s a (rawTensorConnLapSmooth (I := I) g 0 s S)‖ ≤
          C * ∑ b ∈ Finset.range (a + 3), ‖iteratedCovGrad g 0 s b S‖ := by
  intro s
  obtain ⟨K, hK_one, hK⟩ :=
    exists_rawConnLap_l2Norm_le_secondCovGrad_l2Norm_covariantTensor (I := I) (M := M) g
  obtain ⟨Cfun, hCfun_nn, hCfun⟩ :=
    iteratedRoughLapGrad_commutator_l2Norm_le (I := I) (M := M) g a s
  have hK_nn : 0 ≤ K := le_trans (by norm_num) hK_one
  refine ⟨K + Cfun 0, add_nonneg hK_nn (hCfun_nn 0), fun S => ?_⟩
  set FULL : ℝ := ∑ b ∈ Finset.range (a + 3), ‖iteratedCovGrad g 0 s b S‖ with hFULL
  have hFULL_nn : 0 ≤ FULL := Finset.sum_nonneg (fun b _ => norm_nonneg _)
  have hlap_second :
      ‖rawTensorConnLapSmooth (I := I) g 0 (s + a) (iteratedCovGrad g 0 s a S)‖ ≤
        K * ‖iteratedCovGrad g 0 s (a + 2) S‖ := by
    have hgen := hK (s + a) (iteratedCovGrad g 0 s a S)
    rw [tensorL2Norm_toFun_eq_norm (I := I) (M := M) g
        (rawTensorConnLapSmooth (I := I) g 0 (s + a) (iteratedCovGrad g 0 s a S)),
      tensorL2Norm_toFun_eq_norm (I := I) (M := M) g
        (covGrad (I := I) (M := M) g 0 (s + a + 1)
          (covGrad (I := I) (M := M) g 0 (s + a) (iteratedCovGrad g 0 s a S)))] at hgen
    have hcomp :
        ‖covGrad (I := I) (M := M) g 0 (s + a + 1)
            (covGrad (I := I) (M := M) g 0 (s + a) (iteratedCovGrad g 0 s a S))‖ =
          ‖iteratedCovGrad g 0 s (a + 2) S‖ := by
      have h := norm_iteratedCovGrad_comp (I := I) (M := M) g s a 2 S
      have heq :
          iteratedCovGrad g 0 (s + a) 2 (iteratedCovGrad g 0 s a S) =
            covGrad (I := I) (M := M) g 0 (s + a + 1)
              (covGrad (I := I) (M := M) g 0 (s + a) (iteratedCovGrad g 0 s a S)) := rfl
      rw [heq] at h
      rw [h]
    rw [hcomp] at hgen
    exact hgen
  have hcomm :
      ‖rawTensorConnLapSmooth (I := I) g 0 (s + a) (iteratedCovGrad g 0 s a S) -
          iteratedCovGrad g 0 s a (rawTensorConnLapSmooth (I := I) g 0 s S)‖ ≤
        Cfun 0 * ∑ b ∈ Finset.range (a + 1), ‖iteratedCovGrad g 0 s b S‖ := by
    have h := hCfun 0 S
    simpa only [iteratedCovGrad_zero, Nat.add_zero] using h
  have htri :
      ‖iteratedCovGrad g 0 s a (rawTensorConnLapSmooth (I := I) g 0 s S)‖ ≤
        ‖rawTensorConnLapSmooth (I := I) g 0 (s + a) (iteratedCovGrad g 0 s a S)‖ +
          ‖rawTensorConnLapSmooth (I := I) g 0 (s + a) (iteratedCovGrad g 0 s a S) -
            iteratedCovGrad g 0 s a (rawTensorConnLapSmooth (I := I) g 0 s S)‖ := by
    have := norm_sub_le
      (rawTensorConnLapSmooth (I := I) g 0 (s + a) (iteratedCovGrad g 0 s a S))
      (rawTensorConnLapSmooth (I := I) g 0 (s + a) (iteratedCovGrad g 0 s a S) -
        iteratedCovGrad g 0 s a (rawTensorConnLapSmooth (I := I) g 0 s S))
    simpa using this
  have hsecond_le : ‖iteratedCovGrad g 0 s (a + 2) S‖ ≤ FULL := by
    rw [hFULL]
    refine Finset.single_le_sum (f := fun b => ‖iteratedCovGrad g 0 s b S‖)
      (fun b _ => norm_nonneg _) ?_
    rw [Finset.mem_range]; omega
  have hsub_le : ∑ b ∈ Finset.range (a + 1), ‖iteratedCovGrad g 0 s b S‖ ≤ FULL := by
    rw [hFULL]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun b _ _ => norm_nonneg _)
    intro b hb; rw [Finset.mem_range] at hb ⊢; omega
  calc ‖iteratedCovGrad g 0 s a (rawTensorConnLapSmooth (I := I) g 0 s S)‖
      ≤ ‖rawTensorConnLapSmooth (I := I) g 0 (s + a) (iteratedCovGrad g 0 s a S)‖ +
          ‖rawTensorConnLapSmooth (I := I) g 0 (s + a) (iteratedCovGrad g 0 s a S) -
            iteratedCovGrad g 0 s a (rawTensorConnLapSmooth (I := I) g 0 s S)‖ := htri
    _ ≤ K * ‖iteratedCovGrad g 0 s (a + 2) S‖ +
          Cfun 0 * ∑ b ∈ Finset.range (a + 1), ‖iteratedCovGrad g 0 s b S‖ :=
        add_le_add hlap_second hcomm
    _ ≤ K * FULL + Cfun 0 * FULL :=
        add_le_add (mul_le_mul_of_nonneg_left hsecond_le hK_nn)
          (mul_le_mul_of_nonneg_left hsub_le (hCfun_nn 0))
    _ = (K + Cfun 0) * FULL := by ring


theorem exists_iteratedCovGrad_rawConnLapIter_l2Norm_le
    (g : SmoothRiemannianMetric I M) (i : ℕ) :
    ∀ s : ℕ, ∃ Cfun : ℕ → ℝ, (∀ p, 0 ≤ Cfun p) ∧
      ∀ (p : ℕ) (S : SmoothCcTensor g 0 s),
        ‖iteratedCovGrad g 0 s p (rawTensorConnLapIter (I := I) g 0 s i S)‖ ≤
          Cfun p * ∑ b ∈ Finset.range (2 * i + p + 1), ‖iteratedCovGrad g 0 s b S‖ := by
  classical
  induction i with
  | zero =>
    intro s
    refine ⟨fun _ => 1, fun _ => by norm_num, fun p S => ?_⟩
    rw [rawTensorConnLapIter_zero, one_mul]
    refine Finset.single_le_sum (f := fun b => ‖iteratedCovGrad g 0 s b S‖)
      (fun b _ => norm_nonneg _) ?_
    rw [Finset.mem_range]; omega
  | succ i ih =>
    intro s
    obtain ⟨Cfun, hCfun_nn, hCfun⟩ := ih s
    set coef : ℕ → ℝ := fun a =>
      (exists_iteratedCovGrad_rawConnLap_l2Norm_le (I := I) (M := M) g a s).choose
      with hcoef_def
    have hcoef_nn : ∀ a, 0 ≤ coef a := fun a =>
      (exists_iteratedCovGrad_rawConnLap_l2Norm_le (I := I) (M := M) g a s).choose_spec.1
    have hcoef_bound : ∀ a (S : SmoothCcTensor g 0 s),
        ‖iteratedCovGrad g 0 s a (rawTensorConnLapSmooth (I := I) g 0 s S)‖ ≤
          coef a * ∑ b ∈ Finset.range (a + 3), ‖iteratedCovGrad g 0 s b S‖ := fun a S =>
      (exists_iteratedCovGrad_rawConnLap_l2Norm_le (I := I) (M := M) g a s).choose_spec.2 S
    refine ⟨fun p => Cfun p * ∑ a ∈ Finset.range (2 * i + p + 1), coef a, fun p => ?_, fun p S =>
      ?_⟩
    · exact mul_nonneg (hCfun_nn p)
        (Finset.sum_nonneg (fun a _ => hcoef_nn a))
    · set FULL : ℝ := ∑ b ∈ Finset.range (2 * (i + 1) + p + 1),
        ‖iteratedCovGrad g 0 s b S‖ with hFULL
      have hFULL_nn : 0 ≤ FULL := Finset.sum_nonneg (fun b _ => norm_nonneg _)
      have hpeel :
          rawTensorConnLapIter (I := I) g 0 s (i + 1) S =
            rawTensorConnLapIter (I := I) g 0 s i (rawTensorConnLapSmooth (I := I) g 0 s S) :=
        (rawTensorConnLapIter_rawTensorConnLapSmooth (I := I) (M := M) g s i S).symm
      rw [hpeel]
      have hih := hCfun p (rawTensorConnLapSmooth (I := I) g 0 s S)
      have hinner :
          ∑ a ∈ Finset.range (2 * i + p + 1),
              ‖iteratedCovGrad g 0 s a (rawTensorConnLapSmooth (I := I) g 0 s S)‖ ≤
            (∑ a ∈ Finset.range (2 * i + p + 1), coef a) * FULL := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum (fun a ha => ?_)
        have haub : a ≤ 2 * i + p := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        have hsub : ∑ b ∈ Finset.range (a + 3), ‖iteratedCovGrad g 0 s b S‖ ≤ FULL := by
          rw [hFULL]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun b _ _ => norm_nonneg _)
          intro b hb; rw [Finset.mem_range] at hb ⊢; omega
        calc ‖iteratedCovGrad g 0 s a (rawTensorConnLapSmooth (I := I) g 0 s S)‖
            ≤ coef a * ∑ b ∈ Finset.range (a + 3), ‖iteratedCovGrad g 0 s b S‖ :=
              hcoef_bound a S
          _ ≤ coef a * FULL := mul_le_mul_of_nonneg_left hsub (hcoef_nn a)
      calc ‖iteratedCovGrad g 0 s p (rawTensorConnLapIter (I := I) g 0 s i
              (rawTensorConnLapSmooth (I := I) g 0 s S))‖
          ≤ Cfun p * ∑ a ∈ Finset.range (2 * i + p + 1),
              ‖iteratedCovGrad g 0 s a (rawTensorConnLapSmooth (I := I) g 0 s S)‖ := hih
        _ ≤ Cfun p * ((∑ a ∈ Finset.range (2 * i + p + 1), coef a) * FULL) :=
            mul_le_mul_of_nonneg_left hinner (hCfun_nn p)
        _ = (Cfun p * ∑ a ∈ Finset.range (2 * i + p + 1), coef a) * FULL := by ring


private theorem exists_rawConnLapIter_covGrad_commutator_l2Norm_le_aux
    (g : SmoothRiemannianMetric I M) (s : ℕ) (i : ℕ) :
    ∃ Cfun : ℕ → ℝ, (∀ p, 0 ≤ Cfun p) ∧
      ∀ (p : ℕ) (S : SmoothCcTensor g 0 s),
        ‖iteratedCovGrad g 0 (s + 1) p
            (rawTensorConnLapIter (I := I) g 0 (s + 1) i (covGrad (I := I) (M := M) g 0 s S) -
              covGrad (I := I) (M := M) g 0 s
                (rawTensorConnLapIter (I := I) g 0 s i S))‖ ≤
          Cfun p * ∑ a ∈ Finset.range (2 * i + p), ‖iteratedCovGrad g 0 s a S‖ := by
  classical
  induction i with
  | zero =>
    refine ⟨fun _ => 0, fun _ => le_refl _, fun p S => ?_⟩
    have hzero :
        rawTensorConnLapIter (I := I) g 0 (s + 1) 0 (covGrad (I := I) (M := M) g 0 s S) -
            covGrad (I := I) (M := M) g 0 s (rawTensorConnLapIter (I := I) g 0 s 0 S) =
          (0 : SmoothCcTensor g 0 (s + 1)) := by
      rw [rawTensorConnLapIter_zero, rawTensorConnLapIter_zero, sub_self]
    rw [hzero]
    have hgz : iteratedCovGrad g 0 (s + 1) p (0 : SmoothCcTensor g 0 (s + 1)) =
        (0 : SmoothCcTensor g 0 (s + 1 + p)) := by
      have := iteratedCovGrad_sub (I := I) (M := M) g 0 (s + 1) p
        (0 : SmoothCcTensor g 0 (s + 1)) (0 : SmoothCcTensor g 0 (s + 1))
      simpa using this
    rw [hgz, norm_zero, zero_mul]
  | succ i ih =>
    obtain ⟨Cfun, hCfun_nn, hCfun⟩ := ih
    obtain ⟨Kcurv, hKcurv_nn, hKcurv⟩ :=
      exists_iteratedCovGrad_pointwiseTensorCurv_l2Norm_le (I := I) (M := M) g s
    obtain ⟨Cmaster, hCmaster_nn, hCmaster⟩ :=
      exists_iteratedCovGrad_rawConnLapIter_l2Norm_le (I := I) (M := M) g i s
    set coefB : ℕ → ℝ := fun p =>
      (exists_iteratedCovGrad_rawConnLap_l2Norm_le (I := I) (M := M) g p (s + 1)).choose
      with hcoefB_def
    have hcoefB_nn : ∀ p, 0 ≤ coefB p := fun p =>
      (exists_iteratedCovGrad_rawConnLap_l2Norm_le (I := I) (M := M) g p (s + 1)).choose_spec.1
    have hcoefB_bound : ∀ p (W : SmoothCcTensor g 0 (s + 1)),
        ‖iteratedCovGrad g 0 (s + 1) p (rawTensorConnLapSmooth (I := I) g 0 (s + 1) W)‖ ≤
          coefB p * ∑ q ∈ Finset.range (p + 3), ‖iteratedCovGrad g 0 (s + 1) q W‖ := fun p W =>
      (exists_iteratedCovGrad_rawConnLap_l2Norm_le (I := I) (M := M) g p (s + 1)).choose_spec.2 W
    refine ⟨fun p =>
        Kcurv p * (∑ a ∈ Finset.range (p + 2), Cmaster a) +
          coefB p * (∑ q ∈ Finset.range (p + 3), Cfun q), fun p => ?_, fun p S => ?_⟩
    · refine add_nonneg (mul_nonneg (hKcurv_nn p)
        (Finset.sum_nonneg (fun a _ => hCmaster_nn a)))
        (mul_nonneg (hcoefB_nn p) (Finset.sum_nonneg (fun q _ => hCfun_nn q)))
    · set Di : SmoothCcTensor g 0 (s + 1) :=
        rawTensorConnLapIter (I := I) g 0 (s + 1) i (covGrad (I := I) (M := M) g 0 s S) -
          covGrad (I := I) (M := M) g 0 s (rawTensorConnLapIter (I := I) g 0 s i S)
        with hDi_def
      set FULL : ℝ := ∑ a ∈ Finset.range (2 * (i + 1) + p), ‖iteratedCovGrad g 0 s a S‖
        with hFULL
      have hFULL_nn : 0 ≤ FULL := Finset.sum_nonneg (fun a _ => norm_nonneg _)
      have hrec :
          rawTensorConnLapIter (I := I) g 0 (s + 1) (i + 1) (covGrad (I := I) (M := M) g 0 s S) -
              covGrad (I := I) (M := M) g 0 s
                (rawTensorConnLapIter (I := I) g 0 s (i + 1) S) =
            pointwiseTensorCurv (I := I) (M := M) g s
                (rawTensorConnLapIter (I := I) g 0 s i S) +
              rawTensorConnLapSmooth (I := I) g 0 (s + 1) Di := by
        have hlapDi :
            rawTensorConnLapSmooth (I := I) g 0 (s + 1) Di =
              rawTensorConnLapIter (I := I) g 0 (s + 1) (i + 1)
                  (covGrad (I := I) (M := M) g 0 s S) -
                rawTensorConnLapSmooth (I := I) g 0 (s + 1)
                  (covGrad (I := I) (M := M) g 0 s
                    (rawTensorConnLapIter (I := I) g 0 s i S)) := by
          rw [hDi_def, rawTensorConnLapSmooth_sub (I := I) (M := M) g 0 (s + 1)]
          rw [rawTensorConnLapIter_succ (I := I) g 0 (s + 1) i
            (covGrad (I := I) (M := M) g 0 s S)]
        have hcomm :
            rawTensorConnLapSmooth (I := I) g 0 (s + 1)
                (covGrad (I := I) (M := M) g 0 s
                  (rawTensorConnLapIter (I := I) g 0 s i S)) =
              covGrad (I := I) (M := M) g 0 s
                  (rawTensorConnLapIter (I := I) g 0 s (i + 1) S) +
                pointwiseTensorCurv (I := I) (M := M) g s
                  (rawTensorConnLapIter (I := I) g 0 s i S) := by
          rw [pointwiseTensorCurv_commutator_eq (I := I) (M := M) g s
            (rawTensorConnLapIter (I := I) g 0 s i S)]
          rw [rawTensorConnLapIter_succ (I := I) g 0 s i S]
        rw [hlapDi, hcomm]
        abel
      rw [hrec, iteratedCovGrad_add (I := I) (M := M) g 0 (s + 1) p]
      refine le_trans (norm_add_le _ _) ?_
      have htermA :
          ‖iteratedCovGrad g 0 (s + 1) p
              (pointwiseTensorCurv (I := I) (M := M) g s
                (rawTensorConnLapIter (I := I) g 0 s i S))‖ ≤
            Kcurv p * (∑ a ∈ Finset.range (p + 2), Cmaster a) * FULL := by
        have hcurv := hKcurv p (rawTensorConnLapIter (I := I) g 0 s i S)
        have hmaster_le :
            ∑ a ∈ Finset.range (p + 2),
                ‖iteratedCovGrad g 0 s a (rawTensorConnLapIter (I := I) g 0 s i S)‖ ≤
              (∑ a ∈ Finset.range (p + 2), Cmaster a) * FULL := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum (fun a ha => ?_)
          have haub : a ≤ p + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          have hmb := hCmaster a S
          have hsub :
              ∑ b ∈ Finset.range (2 * i + a + 1), ‖iteratedCovGrad g 0 s b S‖ ≤ FULL := by
            rw [hFULL]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun b _ _ => norm_nonneg _)
            intro b hb; rw [Finset.mem_range] at hb ⊢; omega
          calc ‖iteratedCovGrad g 0 s a (rawTensorConnLapIter (I := I) g 0 s i S)‖
              ≤ Cmaster a * ∑ b ∈ Finset.range (2 * i + a + 1),
                  ‖iteratedCovGrad g 0 s b S‖ := hmb
            _ ≤ Cmaster a * FULL := mul_le_mul_of_nonneg_left hsub (hCmaster_nn a)
        calc ‖iteratedCovGrad g 0 (s + 1) p
                (pointwiseTensorCurv (I := I) (M := M) g s
                  (rawTensorConnLapIter (I := I) g 0 s i S))‖
            ≤ Kcurv p * ∑ a ∈ Finset.range (p + 2),
                ‖iteratedCovGrad g 0 s a (rawTensorConnLapIter (I := I) g 0 s i S)‖ := hcurv
          _ ≤ Kcurv p * ((∑ a ∈ Finset.range (p + 2), Cmaster a) * FULL) :=
              mul_le_mul_of_nonneg_left hmaster_le (hKcurv_nn p)
          _ = Kcurv p * (∑ a ∈ Finset.range (p + 2), Cmaster a) * FULL := by ring
      have htermB :
          ‖iteratedCovGrad g 0 (s + 1) p
              (rawTensorConnLapSmooth (I := I) g 0 (s + 1) Di)‖ ≤
            coefB p * (∑ q ∈ Finset.range (p + 3), Cfun q) * FULL := by
        have hB := hcoefB_bound p Di
        have hih_le :
            ∑ q ∈ Finset.range (p + 3), ‖iteratedCovGrad g 0 (s + 1) q Di‖ ≤
              (∑ q ∈ Finset.range (p + 3), Cfun q) * FULL := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum (fun q hq => ?_)
          have hqub : q ≤ p + 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
          have hqb := hCfun q S
          rw [← hDi_def] at hqb
          have hsub :
              ∑ a ∈ Finset.range (2 * i + q), ‖iteratedCovGrad g 0 s a S‖ ≤ FULL := by
            rw [hFULL]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun b _ _ => norm_nonneg _)
            intro b hb; rw [Finset.mem_range] at hb ⊢; omega
          calc ‖iteratedCovGrad g 0 (s + 1) q Di‖
              ≤ Cfun q * ∑ a ∈ Finset.range (2 * i + q),
                  ‖iteratedCovGrad g 0 s a S‖ := hqb
            _ ≤ Cfun q * FULL := mul_le_mul_of_nonneg_left hsub (hCfun_nn q)
        calc ‖iteratedCovGrad g 0 (s + 1) p
                (rawTensorConnLapSmooth (I := I) g 0 (s + 1) Di)‖
            ≤ coefB p * ∑ q ∈ Finset.range (p + 3), ‖iteratedCovGrad g 0 (s + 1) q Di‖ := hB
          _ ≤ coefB p * ((∑ q ∈ Finset.range (p + 3), Cfun q) * FULL) :=
              mul_le_mul_of_nonneg_left hih_le (hcoefB_nn p)
          _ = coefB p * (∑ q ∈ Finset.range (p + 3), Cfun q) * FULL := by ring
      calc ‖iteratedCovGrad g 0 (s + 1) p
              (pointwiseTensorCurv (I := I) (M := M) g s
                (rawTensorConnLapIter (I := I) g 0 s i S))‖ +
            ‖iteratedCovGrad g 0 (s + 1) p
              (rawTensorConnLapSmooth (I := I) g 0 (s + 1) Di)‖
          ≤ Kcurv p * (∑ a ∈ Finset.range (p + 2), Cmaster a) * FULL +
              coefB p * (∑ q ∈ Finset.range (p + 3), Cfun q) * FULL :=
            add_le_add htermA htermB
        _ = (Kcurv p * (∑ a ∈ Finset.range (p + 2), Cmaster a) +
              coefB p * (∑ q ∈ Finset.range (p + 3), Cfun q)) * FULL := by ring


theorem exists_rawConnLapIter_covGrad_commutator_l2Norm_le
    (g : SmoothRiemannianMetric I M) (s i : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ S : SmoothCcTensor g 0 s,
        ‖rawTensorConnLapIter (I := I) g 0 (s + 1) i (covGrad (I := I) (M := M) g 0 s S) -
            covGrad (I := I) (M := M) g 0 s (rawTensorConnLapIter (I := I) g 0 s i S)‖ ≤
          C * ∑ a ∈ Finset.range (2 * i), ‖iteratedCovGrad g 0 s a S‖ := by
  obtain ⟨Cfun, hCfun_nn, hbound⟩ :=
    exists_rawConnLapIter_covGrad_commutator_l2Norm_le_aux (I := I) (M := M) g s i
  refine ⟨Cfun 0, hCfun_nn 0, fun S => ?_⟩
  have h := hbound 0 S
  simpa only [iteratedCovGrad_zero, Nat.add_zero] using h

private theorem covGrad_norm_sq_le_rawConnLap_mul_self
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s) :
    ‖covGrad (I := I) (M := M) g 0 s S‖ ^ 2 ≤
      ‖rawTensorConnLapSmooth (I := I) g 0 s S‖ * ‖S‖ := by
  have h := covGrad_l2NormSq_le_rawConnLap_mul_self_covariantTensor (I := I) (M := M) g s S
  rwa [tensorL2Norm_toFun_eq_norm (I := I) (M := M) g (covGrad (I := I) (M := M) g 0 s S),
    tensorL2Norm_toFun_eq_norm (I := I) (M := M) g (rawTensorConnLapSmooth (I := I) g 0 s S),
    tensorL2Norm_toFun_eq_norm (I := I) (M := M) g S] at h

private theorem exists_secondCovGrad_norm_sq_le_rawConnLap
    (g : SmoothRiemannianMetric I M) (s : ℕ) :
    ∃ Cg : ℝ, 0 ≤ Cg ∧
      ∀ S : SmoothCcTensor g 0 s,
        ‖covGrad (I := I) (M := M) g 0 (s + 1) (covGrad (I := I) (M := M) g 0 s S)‖ ^ 2 ≤
          Cg * (‖rawTensorConnLapSmooth (I := I) g 0 s S‖ ^ 2 + ‖S‖ ^ 2) := by
  obtain ⟨Cg, hCg, hbound⟩ := exists_secondCovGrad_l2NormSq_le_rawConnLap_covariantTensor (I := I) (M := M)
    g s
  refine ⟨Cg, hCg, fun S => ?_⟩
  have h := hbound S
  rwa [tensorL2Norm_toFun_eq_norm (I := I) (M := M) g
        (covGrad (I := I) (M := M) g 0 (s + 1) (covGrad (I := I) (M := M) g 0 s S)),
      tensorL2Norm_toFun_eq_norm (I := I) (M := M) g (rawTensorConnLapSmooth (I := I) g 0 s S),
      tensorL2Norm_toFun_eq_norm (I := I) (M := M) g S] at h

omit [CompactSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem covGrad_covGrad_eq_iteratedCovGrad_two
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s) :
    covGrad (I := I) (M := M) g 0 (s + 1) (covGrad (I := I) (M := M) g 0 s S) =
      iteratedCovGrad g 0 s 2 S := rfl

omit [CompactSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem iteratedCovGrad_add_two
    (g : SmoothRiemannianMetric I M) (s j : ℕ) (S : SmoothCcTensor g 0 s) :
    iteratedCovGrad g 0 s (j + 2) S =
      covGrad (I := I) (M := M) g 0 (s + j + 1)
        (covGrad (I := I) (M := M) g 0 (s + j) (iteratedCovGrad g 0 s j S)) := rfl

omit [CompactSpace M] [SigmaCompactSpace M] in
private theorem rawConnLap_iteratedCovGrad_eq_iteratedCovGrad_rawConnLap_add_comm
    (g : SmoothRiemannianMetric I M) (s m : ℕ) (S : SmoothCcTensor g 0 s) :
    rawTensorConnLapSmooth (I := I) g 0 (s + m) (iteratedCovGrad g 0 s m S) =
      iteratedCovGrad g 0 s m (rawTensorConnLapSmooth (I := I) g 0 s S) +
        (rawTensorConnLapSmooth (I := I) g 0 (s + m) (iteratedCovGrad g 0 s m S) -
          iteratedCovGrad g 0 s m (rawTensorConnLapSmooth (I := I) g 0 s S)) := by
  abel

theorem exists_iteratedCovGrad_l2Norm_le_sum_rawConnLapIter
    (g : SmoothRiemannianMetric I M) (s k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (j : ℕ), j ≤ 2 * k → ∀ S : SmoothCcTensor g 0 s,
        tensorL2Norm (I := I) (M := M) g 0 (s + j)
            (iteratedCovGrad g 0 s j S).toFun ≤
          C * ∑ i ∈ Finset.range (k + 1),
            tensorL2Norm (I := I) (M := M) g 0 s
              (rawTensorConnLapIter (I := I) g 0 s i S).toFun := by
  classical
  suffices h : ∀ s : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (j : ℕ), j ≤ 2 * k → ∀ S : SmoothCcTensor g 0 s,
        ‖iteratedCovGrad g 0 s j S‖ ≤
          C * ∑ i ∈ Finset.range (k + 1), ‖rawTensorConnLapIter (I := I) g 0 s i S‖ by
    obtain ⟨C, hC, hbound⟩ := h s
    refine ⟨C, hC, fun j hj S => ?_⟩
    have hb := hbound j hj S
    rw [tensorL2Norm_toFun_eq_norm (I := I) (M := M) g (iteratedCovGrad g 0 s j S)]
    refine le_trans hb (le_of_eq ?_)
    simp only [tensorL2Norm_toFun_eq_norm (I := I) (M := M) g]
  induction k with
  | zero =>
    intro s
    refine ⟨1, by norm_num, fun j hj S => ?_⟩
    have hj0 : j = 0 := by omega
    subst hj0
    rw [iteratedCovGrad_zero, Finset.sum_range_one, rawTensorConnLapIter_zero, one_mul]
  | succ n ih =>
    intro s
    set lapSum : ∀ r : ℕ, SmoothCcTensor g 0 s → ℝ :=
      fun r S => ∑ i ∈ Finset.range (r + 1), ‖rawTensorConnLapIter (I := I) g 0 s i S‖
      with hlapSum_def
    obtain ⟨Cn, hCn_nn, hCn⟩ := ih s
    obtain ⟨Cg, hCg_nn, hgard⟩ := exists_secondCovGrad_norm_sq_le_rawConnLap (I := I) (M := M) g
      (s + 2 * n)
    obtain ⟨Ccomm, hCcomm_nn, hcomm⟩ :=
      exists_iteratedRoughLapGrad_commutator_l2Norm_le (I := I) (M := M) g s (2 * n)
    set P : ℝ := Cn + Ccomm * ((2 * n + 1 : ℕ) : ℝ) * Cn with hP_def
    have hP_nn : 0 ≤ P := by
      have : 0 ≤ Ccomm * ((2 * n + 1 : ℕ) : ℝ) * Cn :=
        mul_nonneg (mul_nonneg hCcomm_nn (by positivity)) hCn_nn
      positivity
    set C2 : ℝ := Real.sqrt (Cg * (P ^ 2 + Cn ^ 2)) with hC2_def
    set C1 : ℝ := Real.sqrt (P * Cn) with hC1_def
    refine ⟨max Cn (max C2 C1), le_trans hCn_nn (le_max_left _ _), fun j hj S => ?_⟩
    have hlapSum_nn : ∀ r, 0 ≤ lapSum r S := fun r =>
      Finset.sum_nonneg (fun i _ => norm_nonneg _)
    have hlapSum_mono : lapSum n S ≤ lapSum (n + 1) S := by
      simp only [hlapSum_def]
      rw [Finset.sum_range_succ
        (fun i => ‖rawTensorConnLapIter (I := I) g 0 s i S‖) (n + 1)]
      have := norm_nonneg (rawTensorConnLapIter (I := I) g 0 s (n + 1) S)
      linarith
    have hgrad_le : ∀ i : ℕ, i ≤ 2 * n → ‖iteratedCovGrad g 0 s i S‖ ≤ Cn * lapSum n S := by
      intro i hi
      have := hCn i hi S
      rwa [hlapSum_def]
    have hgrad_lap_le :
        ‖iteratedCovGrad g 0 s (2 * n) (rawTensorConnLapSmooth (I := I) g 0 s S)‖ ≤
          Cn * lapSum (n + 1) S := by
      have hih := hCn (2 * n) (le_refl _) (rawTensorConnLapSmooth (I := I) g 0 s S)
      have hreindex :
          ∑ i ∈ Finset.range (n + 1),
              ‖rawTensorConnLapIter (I := I) g 0 s i (rawTensorConnLapSmooth (I := I) g 0 s S)‖ ≤
            lapSum (n + 1) S := by
        have hterm : ∀ i ∈ Finset.range (n + 1),
            ‖rawTensorConnLapIter (I := I) g 0 s i (rawTensorConnLapSmooth (I := I) g 0 s S)‖ =
              ‖rawTensorConnLapIter (I := I) g 0 s (i + 1) S‖ := by
          intro i _
          rw [rawTensorConnLapIter_rawTensorConnLapSmooth (I := I) (M := M) g s i S]
        rw [Finset.sum_congr rfl hterm]
        rw [hlapSum_def]
        simp only
        rw [Finset.sum_range_succ' (fun i => ‖rawTensorConnLapIter (I := I) g 0 s i S‖) (n + 1)]
        have : (0 : ℝ) ≤ ‖rawTensorConnLapIter (I := I) g 0 s 0 S‖ := norm_nonneg _
        linarith
      calc ‖iteratedCovGrad g 0 s (2 * n) (rawTensorConnLapSmooth (I := I) g 0 s S)‖
          ≤ Cn * ∑ i ∈ Finset.range (n + 1),
              ‖rawTensorConnLapIter (I := I) g 0 s i (rawTensorConnLapSmooth (I := I) g 0 s S)‖ :=
                hih
        _ ≤ Cn * lapSum (n + 1) S := by
            exact mul_le_mul_of_nonneg_left hreindex hCn_nn
    have hcomm_le :
        ‖rawTensorConnLapSmooth (I := I) g 0 (s + 2 * n) (iteratedCovGrad g 0 s (2 * n) S) -
            iteratedCovGrad g 0 s (2 * n) (rawTensorConnLapSmooth (I := I) g 0 s S)‖ ≤
          Ccomm * ((2 * n + 1 : ℕ) : ℝ) * Cn * lapSum (n + 1) S := by
      have hc := hcomm S
      have hsum_le :
          ∑ a ∈ Finset.range (2 * n + 1), ‖iteratedCovGrad g 0 s a S‖ ≤
            ((2 * n + 1 : ℕ) : ℝ) * (Cn * lapSum n S) := by
        calc ∑ a ∈ Finset.range (2 * n + 1), ‖iteratedCovGrad g 0 s a S‖
            ≤ ∑ _a ∈ Finset.range (2 * n + 1), (Cn * lapSum n S) :=
              Finset.sum_le_sum (fun a ha =>
                hgrad_le a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)))
          _ = ((2 * n + 1 : ℕ) : ℝ) * (Cn * lapSum n S) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      calc ‖rawTensorConnLapSmooth (I := I) g 0 (s + 2 * n) (iteratedCovGrad g 0 s (2 * n) S) -
              iteratedCovGrad g 0 s (2 * n) (rawTensorConnLapSmooth (I := I) g 0 s S)‖
          ≤ Ccomm * ∑ a ∈ Finset.range (2 * n + 1), ‖iteratedCovGrad g 0 s a S‖ := hc
        _ ≤ Ccomm * (((2 * n + 1 : ℕ) : ℝ) * (Cn * lapSum n S)) :=
            mul_le_mul_of_nonneg_left hsum_le hCcomm_nn
        _ ≤ Ccomm * ((2 * n + 1 : ℕ) : ℝ) * Cn * lapSum (n + 1) S := by
            have hmono := mul_le_mul_of_nonneg_left hlapSum_mono
              (by positivity : (0 : ℝ) ≤ Ccomm * ((2 * n + 1 : ℕ) : ℝ) * Cn)
            simpa only [mul_assoc] using hmono
    have hrawlap_grad_le :
        ‖rawTensorConnLapSmooth (I := I) g 0 (s + 2 * n) (iteratedCovGrad g 0 s (2 * n) S)‖ ≤
          P * lapSum (n + 1) S := by
      have hsplit := rawConnLap_iteratedCovGrad_eq_iteratedCovGrad_rawConnLap_add_comm
        (I := I) (M := M) g s (2 * n) S
      rw [hsplit]
      refine le_trans (norm_add_le _ _) ?_
      have := add_le_add hgrad_lap_le hcomm_le
      rw [hP_def]
      calc ‖iteratedCovGrad g 0 s (2 * n) (rawTensorConnLapSmooth (I := I) g 0 s S)‖ +
            ‖rawTensorConnLapSmooth (I := I) g 0 (s + 2 * n) (iteratedCovGrad g 0 s (2 * n) S) -
              iteratedCovGrad g 0 s (2 * n) (rawTensorConnLapSmooth (I := I) g 0 s S)‖
          ≤ Cn * lapSum (n + 1) S +
              Ccomm * ((2 * n + 1 : ℕ) : ℝ) * Cn * lapSum (n + 1) S := this
        _ = (Cn + Ccomm * ((2 * n + 1 : ℕ) : ℝ) * Cn) * lapSum (n + 1) S := by ring
    have hgrad2n_le : ‖iteratedCovGrad g 0 s (2 * n) S‖ ≤ Cn * lapSum (n + 1) S :=
      le_trans (hgrad_le (2 * n) (le_refl _))
        (mul_le_mul_of_nonneg_left hlapSum_mono hCn_nn)
    rcases Nat.lt_or_ge j (2 * n + 1) with hjlt | hjge
    · have hjle : j ≤ 2 * n := Nat.lt_succ_iff.mp hjlt
      calc ‖iteratedCovGrad g 0 s j S‖
          ≤ Cn * lapSum n S := hgrad_le j hjle
        _ ≤ Cn * lapSum (n + 1) S := mul_le_mul_of_nonneg_left hlapSum_mono hCn_nn
        _ = Cn * ∑ i ∈ Finset.range (n + 1 + 1), ‖rawTensorConnLapIter (I := I) g 0 s i S‖ := by
            simp only [hlapSum_def]
        _ ≤ max Cn (max C2 C1) *
              ∑ i ∈ Finset.range (n + 1 + 1), ‖rawTensorConnLapIter (I := I) g 0 s i S‖ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · have hjcase : j = 2 * n + 1 ∨ j = 2 * n + 2 := by omega
      rcases hjcase with hj1 | hj2
      · subst hj1
        have heq : iteratedCovGrad g 0 s (2 * n + 1) S =
            covGrad (I := I) (M := M) g 0 (s + 2 * n) (iteratedCovGrad g 0 s (2 * n) S) := rfl
        have hord1 := covGrad_norm_sq_le_rawConnLap_mul_self (I := I) (M := M) g (s + 2 * n)
          (iteratedCovGrad g 0 s (2 * n) S)
        have hsq : ‖iteratedCovGrad g 0 s (2 * n + 1) S‖ ^ 2 ≤
            (P * Cn) * lapSum (n + 1) S ^ 2 := by
          rw [heq]
          refine le_trans hord1 ?_
          have h1 := hrawlap_grad_le
          have h2 := hgrad2n_le
          have hL := hlapSum_nn (n + 1)
          calc
            ‖rawTensorConnLapSmooth (I := I) g 0 (s + 2 * n)
                (iteratedCovGrad g 0 s (2 * n) S)‖ *
                ‖iteratedCovGrad g 0 s (2 * n) S‖ ≤
                (P * lapSum (n + 1) S) * (Cn * lapSum (n + 1) S) :=
              mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hP_nn hL)
            _ = (P * Cn) * lapSum (n + 1) S ^ 2 := by ring
        have hle : ‖iteratedCovGrad g 0 s (2 * n + 1) S‖ ≤ C1 * lapSum (n + 1) S := by
          rw [hC1_def]
          have hfinal : ‖iteratedCovGrad g 0 s (2 * n + 1) S‖ ^ 2 ≤
              (Real.sqrt (P * Cn) * lapSum (n + 1) S) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (mul_nonneg hP_nn hCn_nn)]
            exact hsq
          exact le_of_sq_le_sq hfinal
            (mul_nonneg (Real.sqrt_nonneg _) (hlapSum_nn (n + 1)))
        calc ‖iteratedCovGrad g 0 s (2 * n + 1) S‖
            ≤ C1 * lapSum (n + 1) S := hle
          _ ≤ max Cn (max C2 C1) * lapSum (n + 1) S :=
              mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _))
                (hlapSum_nn (n + 1))
          _ = max Cn (max C2 C1) *
                ∑ i ∈ Finset.range (n + 1 + 1), ‖rawTensorConnLapIter (I := I) g 0 s i S‖ := by
              simp only [hlapSum_def]
      · subst hj2
        have heq : iteratedCovGrad g 0 s (2 * n + 2) S =
            covGrad (I := I) (M := M) g 0 (s + 2 * n + 1)
              (covGrad (I := I) (M := M) g 0 (s + 2 * n) (iteratedCovGrad g 0 s (2 * n) S)) :=
          iteratedCovGrad_add_two (I := I) (M := M) g s (2 * n) S
        have hord2 := hgard (iteratedCovGrad g 0 s (2 * n) S)
        have hsq : ‖iteratedCovGrad g 0 s (2 * n + 2) S‖ ^ 2 ≤
            (Cg * (P ^ 2 + Cn ^ 2)) * lapSum (n + 1) S ^ 2 := by
          rw [heq]
          refine le_trans hord2 ?_
          have h1 := hrawlap_grad_le
          have h2 := hgrad2n_le
          have hL := hlapSum_nn (n + 1)
          have hb1 : ‖rawTensorConnLapSmooth (I := I) g 0 (s + 2 * n)
              (iteratedCovGrad g 0 s (2 * n) S)‖ ^ 2 ≤ P ^ 2 * lapSum (n + 1) S ^ 2 := by
            have hnn := norm_nonneg (rawTensorConnLapSmooth (I := I) g 0 (s + 2 * n)
              (iteratedCovGrad g 0 s (2 * n) S))
            calc
              ‖rawTensorConnLapSmooth (I := I) g 0 (s + 2 * n)
                  (iteratedCovGrad g 0 s (2 * n) S)‖ ^ 2 ≤
                  (P * lapSum (n + 1) S) ^ 2 := pow_le_pow_left₀ hnn h1 2
              _ = P ^ 2 * lapSum (n + 1) S ^ 2 := by ring
          have hb2 : ‖iteratedCovGrad g 0 s (2 * n) S‖ ^ 2 ≤ Cn ^ 2 * lapSum (n + 1) S ^ 2 := by
            have hnn := norm_nonneg (iteratedCovGrad g 0 s (2 * n) S)
            calc
              ‖iteratedCovGrad g 0 s (2 * n) S‖ ^ 2 ≤
                  (Cn * lapSum (n + 1) S) ^ 2 := pow_le_pow_left₀ hnn h2 2
              _ = Cn ^ 2 * lapSum (n + 1) S ^ 2 := by ring
          calc
            Cg * (‖rawTensorConnLapSmooth (I := I) g 0 (s + 2 * n)
                (iteratedCovGrad g 0 s (2 * n) S)‖ ^ 2 +
                ‖iteratedCovGrad g 0 s (2 * n) S‖ ^ 2) ≤
                Cg * (P ^ 2 * lapSum (n + 1) S ^ 2 +
                  Cn ^ 2 * lapSum (n + 1) S ^ 2) :=
              mul_le_mul_of_nonneg_left (add_le_add hb1 hb2) hCg_nn
            _ = (Cg * (P ^ 2 + Cn ^ 2)) * lapSum (n + 1) S ^ 2 := by ring
        have hle : ‖iteratedCovGrad g 0 s (2 * n + 2) S‖ ≤ C2 * lapSum (n + 1) S := by
          rw [hC2_def]
          have hfinal : ‖iteratedCovGrad g 0 s (2 * n + 2) S‖ ^ 2 ≤
              (Real.sqrt (Cg * (P ^ 2 + Cn ^ 2)) * lapSum (n + 1) S) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt
              (mul_nonneg hCg_nn (add_nonneg (sq_nonneg P) (sq_nonneg Cn)))]
            exact hsq
          exact le_of_sq_le_sq hfinal
            (mul_nonneg (Real.sqrt_nonneg _) (hlapSum_nn (n + 1)))
        calc ‖iteratedCovGrad g 0 s (2 * n + 2) S‖
            ≤ C2 * lapSum (n + 1) S := hle
          _ ≤ max Cn (max C2 C1) * lapSum (n + 1) S :=
              mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _))
                (hlapSum_nn (n + 1))
          _ = max Cn (max C2 C1) *
                ∑ i ∈ Finset.range (n + 1 + 1), ‖rawTensorConnLapIter (I := I) g 0 s i S‖ := by
              simp only [hlapSum_def]


theorem exists_tensorPouSobolevHsNorm_k_le_sum_rawConnLapIter
    (g : SmoothRiemannianMetric I M) (s k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ T : SmoothCcTensor g 0 s,
        (tensorPouSobolevHsNorm (I := I) (M := M) g k T).toReal ≤
          C * ∑ j ∈ Finset.range (k + 1),
            ‖SmoothCcTensor.toL2 (rawTensorConnLapIter (I := I) g 0 s j T)‖ := by
  classical
  obtain ⟨Cb, hCb, hbridge⟩ :=
    exists_tensorPouSobolevHsNorm_toReal_le_iteratedCovGrad_tensorL2Norm_sum
      (I := I) (M := M) g 0 s k
  obtain ⟨Cg, hCg, hgrad⟩ :=
    exists_iteratedCovGrad_l2Norm_le_sum_rawConnLapIter (I := I) (M := M) g s k
  refine ⟨Cb * ((2 * k + 1 : ℕ) : ℝ) * Cg, by positivity, fun T => ?_⟩
  set LapSum : ℝ := ∑ i ∈ Finset.range (k + 1),
    tensorL2Norm (I := I) (M := M) g 0 s
      (rawTensorConnLapIter (I := I) g 0 s i T).toFun with hLapSum_def
  set toL2Sum : ℝ := ∑ j ∈ Finset.range (k + 1),
    ‖SmoothCcTensor.toL2 (rawTensorConnLapIter (I := I) g 0 s j T)‖ with htoL2Sum_def
  have hLapSum_nn : 0 ≤ LapSum :=
    Finset.sum_nonneg (fun i _ => tensorL2Norm_nonneg (I := I) (M := M) g 0 s _)
  have hsum_eq : LapSum = toL2Sum := by
    rw [hLapSum_def, htoL2Sum_def]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [SmoothCcTensor.norm_toL2,
      tensorL2Norm_toFun_eq_norm (I := I) (M := M) g (rawTensorConnLapIter (I := I) g 0 s i T)]
  set Gsum : ℝ := ∑ j ∈ Finset.range (2 * k + 1),
    tensorL2Norm (I := I) (M := M) g 0 (s + j) (iteratedCovGrad g 0 s j T).toFun with hGsum_def
  have hbridge_T : (tensorPouSobolevHsNorm (I := I) (M := M) g k T).toReal ≤ Cb * Gsum :=
    hbridge T
  have hterm_le : ∀ j ∈ Finset.range (2 * k + 1),
      tensorL2Norm (I := I) (M := M) g 0 (s + j) (iteratedCovGrad g 0 s j T).toFun ≤
        Cg * LapSum := by
    intro j hj
    have hjle : j ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [hLapSum_def]
    exact hgrad j hjle T
  have hGsum_le : Gsum ≤ ((2 * k + 1 : ℕ) : ℝ) * (Cg * LapSum) := by
    calc Gsum ≤ ∑ _j ∈ Finset.range (2 * k + 1), (Cg * LapSum) :=
            Finset.sum_le_sum hterm_le
      _ = (Finset.range (2 * k + 1)).card • (Cg * LapSum) := by rw [Finset.sum_const]
      _ = ((2 * k + 1 : ℕ) : ℝ) * (Cg * LapSum) := by
            rw [Finset.card_range, nsmul_eq_mul]
  calc (tensorPouSobolevHsNorm (I := I) (M := M) g k T).toReal
      ≤ Cb * Gsum := hbridge_T
    _ ≤ Cb * (((2 * k + 1 : ℕ) : ℝ) * (Cg * LapSum)) :=
        mul_le_mul_of_nonneg_left hGsum_le hCb
    _ = Cb * ((2 * k + 1 : ℕ) : ℝ) * Cg * LapSum := by ring
    _ = Cb * ((2 * k + 1 : ℕ) : ℝ) * Cg * toL2Sum := by rw [hsum_eq]

end Elliptic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/ConnectionLaplacian/Garding/AllOrder.lean ======
