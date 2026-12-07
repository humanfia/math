-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/Curvature/SlotFreeOperatorBounds.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Application/FreeSlotFirstOrderBounds.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Coefficients/RiemannFirstOrderBounds.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Curvature.CurvatureOperator.Derivatives.SlotFree
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.OperatorField.Bounds.FiberNormJets
import Submission.DG.Geometry.Metric.PointwiseInner.Bounds
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Bounds.Uniform.Curvature.FirstJet
import Submission.DG.Analysis.Sobolev.TensorHilbert.LieCorrection.ZeroOrder.Coefficient.L2JetBound
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.Permutation.FiberNorm
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Bounds.Uniform.Sobolev.GagliardoNirenberg
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Application.MixedTensorFirstSecondOrderBounds
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Coefficients.SecondOrderBounds
import Submission.DG.Analysis.Sobolev.TensorHilbert.LieCorrection.ZeroOrder.Coefficient.Decomposition

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/Curvature/SlotFreeOperatorBounds.lean ======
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
private lemma coframe_one_le
    (g : SmoothRiemannianMetric I M) (x : M)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (horth : ∀ i j : Fin n,
      g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0)
    (K : Fin 1 → Fin n) (m : Fin 1 → TangentSpace I x)
    (Q : TangentSpace I x) {C : ℝ} (hC : 0 ≤ C)
    (hQ : Real.sqrt (g.inner x Q Q) ≤ C) :
    |Tensor0SSpace.toModel
        (coframeS (I := I) (M := M) g x 1 e K)
        (Function.update m 0 Q)| ≤ C := by
  have hinner := abs_metric_inner_le_sqrt_metric_quadratic
    (I := I) (M := M) g x (e (K 0)) Q
  calc
    |Tensor0SSpace.toModel
        (coframeS (I := I) (M := M) g x 1 e K)
        (Function.update m 0 Q)| = |g.inner x (e (K 0)) Q| := by
      rw [show Tensor0SSpace.toModel
            (coframeS (I := I) (M := M) g x 1 e K)
            (Function.update m 0 Q) =
          coframeS (I := I) (M := M) g x 1 e K
            (Function.update m 0 Q) from rfl,
        coframeS_apply, Fin.prod_univ_one, Function.update_self]
    _ ≤ Real.sqrt (g.inner x (e (K 0)) (e (K 0))) *
        Real.sqrt (g.inner x Q Q) := hinner
    _ = Real.sqrt (g.inner x Q Q) * 1 := by
      rw [mul_comm, horth (K 0) (K 0), ite_eq_left rfl, Real.sqrt_one]
    _ ≤ C * 1 := mul_le_mul hQ le_rfl zero_le_one hC
    _ = C := mul_one C

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] [SigmaCompactSpace M] in
private lemma sfOne_eval
    (g : SmoothRiemannianMetric I M) (x : M)
    (A : Tensor0SSpace 1 I x) (u w : TangentSpace I x)
    (m : Fin 1 → TangentSpace I x) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 3 I x from
          (slotFreeOpCc (I := I) (M := M) g 1).toSection x) A)
        (Fin.cons u (Fin.cons w m)) =
      -Tensor0SSpace.toModel A
        (Function.update m 0
          (riemannOp (LeviCivita (I := I) g) x u w (m 0))) := by
  rw [slotFreeOpCc_apply]
  change Tensor0SSpace.toModel
      (curvatureOperatorOnTensorFib (I := I) (M := M) g 1 x A)
      (Fin.cons u (Fin.cons w m)) = _
  have h := slotFreeCurvOpFib_apply_eval (I := I) (M := M) g 1 x A u w m
  rw [Fin.sum_univ_one] at h
  exact h

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma sfOne_cov_eval
    (g : SmoothRiemannianMetric I M) (x : M)
    (A : Tensor0SSpace 1 I x) (d u w : TangentSpace I x)
    (m : Fin 1 → TangentSpace I x) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 4 I x from
          (covGrad (I := I) (M := M) g 1 3
            (slotFreeOpCc (I := I) (M := M) g 1)).toSection x) A)
        (Fin.cons d (Fin.cons u (Fin.cons w m))) =
      -Tensor0SSpace.toModel A
        (Function.update m 0
          (nablaRiemannOp (I := I) g x d u w (m 0))) := by
  have h := covGrad_toSection_apply_eval (I := I) (M := M) g 1 3
    (slotFreeOpCc (I := I) (M := M) g 1) x A
    (Fin.cons d (Fin.cons u (Fin.cons w m)))
  change Tensor0SSpace.toModel
      ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 4 I x from
        (covGrad (I := I) (M := M) g 1 3
          (slotFreeOpCc (I := I) (M := M) g 1)).toSection x) A)
      (Fin.cons d (Fin.cons u (Fin.cons w m))) =
    Tensor0SSpace.toModel
      ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 3 I x from
        tensorCovDerivAt (I := I) (M := M) g 1 3
          (slotFreeOpCc (I := I) (M := M) g 1) x d) A)
      (Fin.cons u (Fin.cons w m)) at h
  rw [h]
  change Tensor0SSpace.toModel
      (TensorRSSpace.toCLM
        (tensorCovDerivAt (I := I) (M := M) g 1 3
          (slotFreeOpCc (I := I) (M := M) g 1) x (show E from d)) A)
      (Fin.cons u (Fin.cons w m)) = _
  rw [tensorCovDerivAt_def]
  change Tensor0SSpace.toModel
      ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 3 I x from
        TensorRSNabla.tensorRSCovariantDerivative I M 1 3
          (LeviCivita (I := I) g)
          (slotFreeOpCc (I := I) (M := M) g 1).toSection x d) A)
      (Fin.cons u (Fin.cons w m)) = _
  change Tensor0SSpace.eval
      ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 3 I x from
        TensorRSNabla.tensorRSCovariantDerivative I M 1 3
          (LeviCivita (I := I) g)
          (slotFreeOpCc (I := I) (M := M) g 1).toSection x d) A)
      (Fin.cons u (Fin.cons w m)) =
    -Tensor0SSpace.eval A
      (Function.update m 0 (nablaRiemannOp (I := I) g x d u w (m 0)))
  simpa only [Fin.sum_univ_one] using
    slotFree_cov_eval (I := I) (M := M) g 1 x d A u w m

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private lemma sfOne_comp0_le
    (g : SmoothRiemannianMetric I M) (x : M)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (horth : ∀ i j : Fin n,
      g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0)
    (K : Fin 1 → Fin n) (J : Fin 3 → Fin n)
    {C : ℝ} (hC : 0 ≤ C)
    (hR : ∀ (v w u : TangentSpace I x),
      g.inner x (riemannOp (LeviCivita (I := I) g) x v w u)
          (riemannOp (LeviCivita (I := I) g) x v w u) ≤
        C ^ 2 * g.inner x v v * g.inner x w w * g.inner x u u) :
    |fiberNormSqComponent (I := I) (M := M) g x 1 3
        (show TensorRSSpace 1 3 I x from
          (slotFreeOpCc (I := I) (M := M) g 1).toSection x)
        n e K J| ≤ C := by
  let A : Tensor0SSpace 1 I x := coframeS (I := I) (M := M) g x 1 e K
  let m : Fin 1 → TangentSpace I x := ![e (J 2)]
  have htuple : (fun a : Fin 3 ↦ e (J a)) =
      Fin.cons (e (J 0)) (Fin.cons (e (J 1)) m) := by
    funext a
    fin_cases a <;> rfl
  have hcomp : fiberNormSqComponent (I := I) (M := M) g x 1 3
        (show TensorRSSpace 1 3 I x from
          (slotFreeOpCc (I := I) (M := M) g 1).toSection x)
        n e K J =
      Tensor0SSpace.toModel
        ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 3 I x from
          (slotFreeOpCc (I := I) (M := M) g 1).toSection x) A)
        (fun a : Fin 3 ↦ e (J a)) := by
    unfold fiberNormSqComponent A coframeS
    rfl
  rw [hcomp, htuple]
  change |Tensor0SSpace.toModel
      ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 3 I x from
        (slotFreeOpCc (I := I) (M := M) g 1).toSection x) A)
      (Fin.cons (e (J 0)) (Fin.cons (e (J 1)) m))| ≤ C
  rw [sfOne_eval, abs_neg]
  refine coframe_one_le (I := I) (M := M) g x e horth K m _ hC ?_
  have hb := hR (e (J 0)) (e (J 1)) (m 0)
  have hunit : ∀ a : Fin 3,
      g.inner x (e (J a)) (e (J a)) = 1 := by
    intro a
    rw [horth (J a) (J a), ite_eq_left rfl]
  have hm : g.inner x (m 0) (m 0) = 1 := by
    simp [m, hunit]
  rw [hunit 0, hunit 1, hm, mul_one, mul_one, mul_one] at hb
  calc
    Real.sqrt (g.inner x
        (riemannOp (LeviCivita (I := I) g) x
          (e (J 0)) (e (J 1)) (m 0))
        (riemannOp (LeviCivita (I := I) g) x
          (e (J 0)) (e (J 1)) (m 0))) ≤
        Real.sqrt (C ^ 2) := Real.sqrt_le_sqrt hb
    _ = C := Real.sqrt_sq hC

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma sfOne_comp1_le
    (g : SmoothRiemannianMetric I M) (x : M)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (horth : ∀ i j : Fin n,
      g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0)
    (K : Fin 1 → Fin n) (J : Fin 4 → Fin n)
    {C : ℝ} (hC : 0 ≤ C)
    (hR : ∀ (D X Y Z : TangentSpace I x),
      Real.sqrt (g.inner x
          (nablaRiemannOp (I := I) g x D X Y Z)
          (nablaRiemannOp (I := I) g x D X Y Z)) ≤
        C * Real.sqrt (g.inner x D D) *
          Real.sqrt (g.inner x X X) *
          Real.sqrt (g.inner x Y Y) *
          Real.sqrt (g.inner x Z Z)) :
    |fiberNormSqComponent (I := I) (M := M) g x 1 4
        (show TensorRSSpace 1 4 I x from
          (covGrad (I := I) (M := M) g 1 3
            (slotFreeOpCc (I := I) (M := M) g 1)).toSection x)
        n e K J| ≤ C := by
  let A : Tensor0SSpace 1 I x := coframeS (I := I) (M := M) g x 1 e K
  let m : Fin 1 → TangentSpace I x := ![e (J 3)]
  have htuple : (fun a : Fin 4 ↦ e (J a)) =
      Fin.cons (e (J 0))
        (Fin.cons (e (J 1)) (Fin.cons (e (J 2)) m)) := by
    funext a
    fin_cases a <;> rfl
  have hcomp : fiberNormSqComponent (I := I) (M := M) g x 1 4
        (show TensorRSSpace 1 4 I x from
          (covGrad (I := I) (M := M) g 1 3
            (slotFreeOpCc (I := I) (M := M) g 1)).toSection x)
        n e K J =
      Tensor0SSpace.toModel
        ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 4 I x from
          (covGrad (I := I) (M := M) g 1 3
            (slotFreeOpCc (I := I) (M := M) g 1)).toSection x) A)
        (fun a : Fin 4 ↦ e (J a)) := by
    unfold fiberNormSqComponent A coframeS
    rfl
  rw [hcomp, htuple]
  change |Tensor0SSpace.toModel
      ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 4 I x from
        (covGrad (I := I) (M := M) g 1 3
          (slotFreeOpCc (I := I) (M := M) g 1)).toSection x) A)
      (Fin.cons (e (J 0))
        (Fin.cons (e (J 1)) (Fin.cons (e (J 2)) m)))| ≤ C
  rw [sfOne_cov_eval, abs_neg]
  refine coframe_one_le (I := I) (M := M) g x e horth K m _ hC ?_
  have hb := hR (e (J 0)) (e (J 1)) (e (J 2)) (m 0)
  have hunit : ∀ a : Fin 4,
      g.inner x (e (J a)) (e (J a)) = 1 := by
    intro a
    rw [horth (J a) (J a), ite_eq_left rfl]
  have hm : g.inner x (m 0) (m 0) = 1 := by
    simp [m, hunit]
  simpa only [hunit 0, hunit 1, hunit 2, hm,
    Real.sqrt_one, mul_one] using hb

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
theorem sfOne_riemannianFiberNormSq_zero
    (g : SmoothRiemannianMetric I M) {C : ℝ} (hC : 0 ≤ C)
    (hR : ∀ (x : M) (v w u : TangentSpace I x),
      g.inner x (riemannOp (LeviCivita (I := I) g) x v w u)
          (riemannOp (LeviCivita (I := I) g) x v w u) ≤
        C ^ 2 * g.inner x v v * g.inner x w w * g.inner x u u) :
    ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 1 3 x
          ((slotFreeOpCc (I := I) (M := M) g 1).toSection x) ≤
        (Module.finrank ℝ E : ℝ) ^ 4 * C ^ 2 := by
  classical
  intro x
  obtain ⟨n, e, bse, hn, hbse, horth, _hpars, _hexpand, _hrepr⟩ :=
    exists_tangent_orthonormalBasis_with_norm_sum (I := I) (M := M) g x
  have hnE : n = Module.finrank ℝ E := by rw [hn]; rfl
  rw [riemannianFiberNormSq_rs_eq_sum_componentSq_of_basis (I := I) (M := M) g 1 3 x
    (show TensorRSSpace 1 3 I x from
      (slotFreeOpCc (I := I) (M := M) g 1).toSection x)
    e bse hnE hbse horth]
  calc
    (∑ K : Fin 1 → Fin n, ∑ J : Fin 3 → Fin n,
        (fiberNormSqComponent (I := I) (M := M) g x 1 3
          (show TensorRSSpace 1 3 I x from
            (slotFreeOpCc (I := I) (M := M) g 1).toSection x)
          n e K J) ^ 2) ≤
        ∑ _K : Fin 1 → Fin n, ∑ _J : Fin 3 → Fin n, C ^ 2 := by
      refine Finset.sum_le_sum (fun K _ ↦ Finset.sum_le_sum (fun J _ ↦ ?_))
      have ha := sfOne_comp0_le (I := I) (M := M) g x e horth K J hC
        (fun v w u ↦ hR x v w u)
      exact sq_le_sq' (neg_le_of_abs_le ha) (le_of_abs_le ha)
    _ = (Module.finrank ℝ E : ℝ) ^ 4 * C ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
      simp only [hnE, Fintype.card_fin]
      push_cast
      ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem sfOne_riemannianFiberNormSq_one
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
      riemannianFiberNormSq (I := I) (M := M) g 1 4 x
          ((covGrad (I := I) (M := M) g 1 3
            (slotFreeOpCc (I := I) (M := M) g 1)).toSection x) ≤
        (Module.finrank ℝ E : ℝ) ^ 5 * C ^ 2 := by
  classical
  intro x
  obtain ⟨n, e, bse, hn, hbse, horth, _hpars, _hexpand, _hrepr⟩ :=
    exists_tangent_orthonormalBasis_with_norm_sum (I := I) (M := M) g x
  have hnE : n = Module.finrank ℝ E := by rw [hn]; rfl
  rw [riemannianFiberNormSq_rs_eq_sum_componentSq_of_basis (I := I) (M := M) g 1 4 x
    (show TensorRSSpace 1 4 I x from
      (covGrad (I := I) (M := M) g 1 3
        (slotFreeOpCc (I := I) (M := M) g 1)).toSection x)
    e bse hnE hbse horth]
  calc
    (∑ K : Fin 1 → Fin n, ∑ J : Fin 4 → Fin n,
        (fiberNormSqComponent (I := I) (M := M) g x 1 4
          (show TensorRSSpace 1 4 I x from
            (covGrad (I := I) (M := M) g 1 3
              (slotFreeOpCc (I := I) (M := M) g 1)).toSection x)
          n e K J) ^ 2) ≤
        ∑ _K : Fin 1 → Fin n, ∑ _J : Fin 4 → Fin n, C ^ 2 := by
      refine Finset.sum_le_sum (fun K _ ↦ Finset.sum_le_sum (fun J _ ↦ ?_))
      have ha := sfOne_comp1_le (I := I) (M := M) g x e horth K J hC
        (fun D X Y Z ↦ hR x D X Y Z)
      exact sq_le_sq' (neg_le_of_abs_le ha) (le_of_abs_le ha)
    _ = (Module.finrank ℝ E : ℝ) ^ 5 * C ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
      simp only [hnE, Fintype.card_fin]
      push_cast
      ring

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/Curvature/SlotFreeOperatorBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Application/FreeSlotFirstOrderBounds.lean ======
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

private noncomputable def sfOneGridC (C₀ C₁ : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then (3 : ℝ) ^ 4 * C₀ ^ 2
  else (3 : ℝ) ^ 5 * C₁ ^ 2

theorem sfOne_grid_uniform
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ C : ℕ → ℝ, (∀ i : ℕ, 0 ≤ C i) ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        (∀ a : ℕ, a ≤ 3 →
          MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
        ∀ (i : ℕ), i < 2 → ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g 1 (3 + i) x
              ((iteratedCovGrad (I := I) g 1 3 i
                (slotFreeOpCc (I := I) (M := M) g 1)).toSection x) ≤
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
  let C : ℕ → ℝ := sfOneGridC C₀ C₁
  have hC₀ : 0 ≤ C₀ := by
    dsimp only [C₀, riemannDiffC]
    positivity
  have hC₁ : 0 ≤ C₁ := by
    dsimp only [C₁]
    exact rmOneOpC_nonneg (le_trans zero_le_one hΛ) hKb₁_nonneg
  refine ⟨C, ?_, ?_⟩
  · intro i
    dsimp only [C, sfOneGridC]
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
      have hz := sfOne_riemannianFiberNormSq_zero (I := I) (M := M) g hC₀ hR₀ x
      rw [hDim] at hz
      with_unfolding_all
        exact hz
    · have hR₁ := uniformRmOpOne_of (I := I) (M := M)
        gBase g hΛ hKb₀_nonneg hKb₀ hKb₁_nonneg hKb₁'
          hcomp hjet₁ hjet₂ hjet₃
      have ho := sfOne_riemannianFiberNormSq_one (I := I) (M := M) g hC₁ hR₁ x
      rw [hDim] at ho
      with_unfolding_all
        exact ho

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Application/FreeSlotFirstOrderBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Coefficients/RiemannFirstOrderBounds.lean ======
section


set_option autoImplicit false

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq)
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma riemRiemannianFiberNormSq_neg
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (v : TensorRSSpace r s I x) :
    riemannianFiberNormSq (I := I) (M := M) g r s x (-v) =
      riemannianFiberNormSq (I := I) (M := M) g r s x v := by
  rw [show (-v) = (-1 : ℝ) • v from by rw [neg_one_smul]]
  rw [DifferentialGeometry.TensorMetric.riemannianFiberNormSq_smul]
  norm_num

omit [CompactSpace M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private lemma riemRiemannianFiberNormSq_iteratedCovGrad_neg
    (g : SmoothRiemannianMetric I M) (r s i : ℕ)
    (Φ : SmoothCcTensor g r s) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g r (s + i) x
        ((iteratedCovGrad (I := I) g r s i (-Φ)).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g r (s + i) x
        ((iteratedCovGrad (I := I) g r s i Φ).toSection x) := by
  rw [iteratedCovGrad_neg]
  change riemannianFiberNormSq (I := I) (M := M) g r (s + i) x
      (-((iteratedCovGrad (I := I) g r s i Φ).toSection x)) = _
  exact riemRiemannianFiberNormSq_neg (I := I) (M := M) g r (s + i) x _

omit [SigmaCompactSpace M] in
private lemma riemPass_riemannianFiberNormSq
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (C : ℕ → ℝ)
    (hgrid : ∀ (i : ℕ), i < 2 → ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 1 (3 + i) x
          ((iteratedCovGrad (I := I) g 1 3 i
            (slotFreeOpCc (I := I) (M := M) g 1)).toSection x) ≤ C i)
    (i : ℕ) (hi : i < 2) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g 2 (4 + i) x
        ((iteratedCovGrad (I := I) g 2 4 i
          (lieCorrectionZeroRiemannLift (I := I) (M := M) g)).toSection x) ≤
      3 * C i := by
  classical
  let X : SmoothCcTensor g 2 4 :=
    reindexCoefficientInputSlots (I := I) (M := M) g 2 4
      (slotExtendIter (I := I) (M := M) g 1 3 1
        (slotFreeOpCc (I := I) (M := M) g 1))
      (Equiv.swap (0 : Fin 2) 1)
  let Y : SmoothCcTensor g 2 4 :=
    rsDomDomCongrSection (I := I) (M := M) g 2 4 lieCorrectionZeroVectorBundleTracePermutation X
  have hpass : lieCorrectionZeroRiemannLift (I := I) (M := M) g = -Y := by
    simpa only [X, Y] using lieCorrectionZeroRiemannLift_eq_decomposition (I := I) (M := M) g
  have hperm :
      riemannianFiberNormSq (I := I) (M := M) g 2 (4 + i) x
          ((iteratedCovGrad (I := I) g 2 4 i Y).toSection x) =
        riemannianFiberNormSq (I := I) (M := M) g 2 (4 + i) x
          ((iteratedCovGrad (I := I) g 2 4 i X).toSection x) := by
    exact DifferentialGeometry.Analysis.Spectral.riemannianFiberNormSq_iteratedCovGrad_rs_eq_of_section_domDomCongr
      (I := I) (M := M) g 2 4 lieCorrectionZeroVectorBundleTracePermutation X Y
      (fun y d => by
        dsimp only [Y]
        rw [rsDomDomCongrSection_toSection,
          toModel_rsDomDomCongr_apply]) i x
  have hsrc :
      riemannianFiberNormSq (I := I) (M := M) g 2 (4 + i) x
          ((iteratedCovGrad (I := I) g 2 4 i X).toSection x) =
        riemannianFiberNormSq (I := I) (M := M) g 2 (4 + i) x
          ((iteratedCovGrad (I := I) g 2 4 i
            (slotExtendIter (I := I) (M := M) g 1 3 1
              (slotFreeOpCc (I := I) (M := M) g 1))).toSection x) := by
    dsimp only [X]
    exact DifferentialGeometry.Analysis.Spectral.riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq
      (I := I) (M := M) g 2 4
      (slotExtendIter (I := I) (M := M) g 1 3 1
        (slotFreeOpCc (I := I) (M := M) g 1))
      (Equiv.swap (0 : Fin 2) 1) i x
  have hext :
      riemannianFiberNormSq (I := I) (M := M) g 2 (4 + i) x
          ((iteratedCovGrad (I := I) g 2 4 i
            (slotExtendIter (I := I) (M := M) g 1 3 1
              (slotFreeOpCc (I := I) (M := M) g 1))).toSection x) ≤
        3 * C i := by
    have h := riemannianFiberNormSq_iteratedCovGrad_slotExtend_le
      (I := I) (M := M) g 1 3
      (slotFreeOpCc (I := I) (M := M) g 1) i x
    rw [hDim] at h
    simpa only [slotExtendIter, Nat.reduceAdd, Nat.cast_ofNat] using
      h.trans (mul_le_mul_of_nonneg_left (hgrid i hi x) (by norm_num))
  calc
    _ = riemannianFiberNormSq (I := I) (M := M) g 2 (4 + i) x
          ((iteratedCovGrad (I := I) g 2 4 i Y).toSection x) := by
        rw [hpass]
        exact riemRiemannianFiberNormSq_iteratedCovGrad_neg (I := I) (M := M) g 2 4 i Y x
    _ = riemannianFiberNormSq (I := I) (M := M) g 2 (4 + i) x
          ((iteratedCovGrad (I := I) g 2 4 i X).toSection x) := hperm
    _ = riemannianFiberNormSq (I := I) (M := M) g 2 (4 + i) x
          ((iteratedCovGrad (I := I) g 2 4 i
            (slotExtendIter (I := I) (M := M) g 1 3 1
              (slotFreeOpCc (I := I) (M := M) g 1))).toSection x) := hsrc
    _ ≤ 3 * C i := hext

theorem lieCorrectionZeroRiemann_h1_uniform_bound
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ g₀ : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g₀ Λ →
        (∀ a : ℕ, a ≤ 3 →
          MetricCovDerivOrderBoundOn (I := I) Set.univ a g₀ gBase Λ) →
        ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2),
          (∀ (y : M) (v w : TangentSpace I y),
            g₁.inner y v w = g₀.inner y v w +
              ccTensorBilinSymm (I := I) g₀ P y v w) →
          ∀ {δ : ℝ}, δ ≤ δ₀ → 0 ≤ δ →
          gFibreOpBound (I := I) (M := M) g₀
              (ccTensorBilinSymm (I := I) g₀ P) δ →
          ∀ (R A : ℝ), 0 ≤ R → 0 ≤ A →
          (∑ j ∈ Finset.range 3,
            ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ R ^ 2 →
          ‖iteratedCovGrad (I := I) g₀ 0 2 3 P‖ ≤ A →
          (∑ i ∈ Finset.range 2,
            ‖iteratedCovGrad (I := I) g₀ 2 2 i
              (lieCorrectionZeroRiemann (I := I) (M := M) g₀ g₁)‖ ^ 2) ≤
            (B0 R + B1 R * A) ^ 2 := by
  classical
  have hΛ0 : 0 ≤ Λ := le_trans (by norm_num) hΛ
  obtain ⟨Cg, hCg, hsf⟩ :=
    sfOne_grid_uniform (I := I) (M := M) hDim gBase hΛ
  obtain ⟨Capp, hCapp, happ⟩ :=
    operatorFieldComposition_h2_uniform_bound (I := I) (M := M) hDim gBase hΛ 2 4 2
  obtain ⟨Bt, hBt, htrace⟩ :=
    trace2_h2_uniform (I := I) (M := M) hDim gBase hΛ0 hδ₀
  let V : ℝ := volCompareC (E := E) Λ *
    ((riemannianVolumeMeasure (I := I) (M := M) gBase) Set.univ).toReal
  let Kp : ℝ := ∑ i ∈ Finset.range 2, 3 * Cg i
  let Ap : ℝ := Real.sqrt (Kp * V)
  let B0 : ℝ → ℝ := fun R => Capp * Bt R * Ap
  let B1 : ℝ → ℝ := fun _ => 0
  have hV : 0 ≤ V := by
    dsimp only [V, volCompareC]
    positivity
  have hKp : 0 ≤ Kp := by
    dsimp only [Kp]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (by norm_num) (hCg i)
  have hAp : 0 ≤ Ap := Real.sqrt_nonneg _
  refine ⟨B0, B1, fun R hR => by
    exact mul_nonneg (mul_nonneg hCapp (hBt R hR)) hAp,
    fun _ _ => le_rfl, ?_⟩
  intro g₀ hEq hjet g₁ P htie δ hδ_le hδ_nonneg hbound
    R A hR hA hP2 htop
  have hjet1 := hjet 1 (by norm_num)
  have hjet2 := hjet 2 (by norm_num)
  have hvol := (volumeReal_cross (I := I) (M := M) gBase g₀ hEq).1
  have hvolV :
      ((riemannianVolumeMeasure (I := I) (M := M) g₀) Set.univ).toReal ≤ V := by
    simpa only [V] using hvol
  let Pass : SmoothCcTensor g₀ 2 4 := lieCorrectionZeroRiemannLift (I := I) (M := M) g₀
  have hPassNorm : ∀ i : ℕ, i < 2 →
      ‖iteratedCovGrad (I := I) g₀ 2 4 i Pass‖ ^ 2 ≤
        (3 * Cg i) * V := by
    intro i hi
    refine (norm_le_of_pointwise_fiberNormSq_bound_rs
      (I := I) (M := M) g₀ 2 (4 + i)
      (iteratedCovGrad (I := I) g₀ 2 4 i Pass) (3 * Cg i) ?_).trans ?_
    · intro x
      simpa only [Pass] using
        riemPass_riemannianFiberNormSq (I := I) (M := M) hDim g₀ Cg
          (hsf g₀ hEq hjet) i hi x
    · exact mul_le_mul_of_nonneg_left hvolV
        (mul_nonneg (by norm_num) (hCg i))
  have hPass :
      (∑ i ∈ Finset.range 2,
        ‖iteratedCovGrad (I := I) g₀ 2 4 i Pass‖ ^ 2) ≤ Ap ^ 2 := by
    calc
      _ ≤ ∑ i ∈ Finset.range 2, (3 * Cg i) * V :=
        Finset.sum_le_sum fun i hi => hPassNorm i (Finset.mem_range.mp hi)
      _ = Kp * V := by simp only [Kp, Finset.sum_mul]
      _ = Ap ^ 2 := by
        dsimp only [Ap]
        exact (Real.sq_sqrt (mul_nonneg hKp hV)).symm
  let Live : SmoothCcTensor g₀ 4 2 :=
    reindexedCometricDoubleTrace (I := I) (M := M) g₀ g₁
  have hLiveRF :
      Live = reindexedPureTrace (I := I) (M := M) g₀ g₁ 2 (Equiv.refl _) := by
    apply SmoothCcTensor.ext
    apply ContMDiffSection.ext
    intro x
    dsimp only [Live]
    change (show Tensor0SSpace 4 I x →L[ℝ] Tensor0SSpace 2 I x from
        (reindexedCometricDoubleTrace (I := I) (M := M) g₀ g₁).toSection x) =
      (show Tensor0SSpace 4 I x →L[ℝ] Tensor0SSpace 2 I x from
        (reindexedPureTrace (I := I) (M := M) g₀ g₁ 2
          (Equiv.refl _)).toSection x)
    rw [reindexedCometricDoubleTrace_toSection, reindexedPureTrace_toSection]
    rfl
  have hLive :
      (∑ i ∈ Finset.range 3,
        ‖iteratedCovGrad (I := I) g₀ 4 2 i Live‖ ^ 2) ≤ (Bt R) ^ 2 := by
    rw [hLiveRF]
    exact htrace g₀ hEq hjet1 hjet2 g₁ P htie
      hδ_le hδ_nonneg hbound (Equiv.refl _) R hR hP2
  let Out : SmoothCcTensor g₀ 2 2 :=
    ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 2 Live Pass
  have hOutNorm :
      ‖(⟨Out⟩ : SmoothCcTensorH1 g₀ 2 2)‖ ≤ Capp * Bt R * Ap := by
    simpa only [Out] using happ g₀ hEq hjet1 hjet2 Live Pass
      (Bt R) Ap (hBt R hR) hAp hLive hPass
  have hOut :
      (∑ i ∈ Finset.range 2,
        ‖iteratedCovGrad (I := I) g₀ 2 2 i Out‖ ^ 2) ≤
        (Capp * Bt R * Ap) ^ 2 := by
    have hsquare := pow_le_pow_left₀
      (norm_nonneg (⟨Out⟩ : SmoothCcTensorH1 g₀ 2 2)) hOutNorm 2
    rw [smooth_cc_tensor_h1_norm_sq_eq_covariant_jet (I := I) (M := M) g₀ 2 2 Out] at hsquare
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      iteratedCovGrad_zero, iteratedCovGrad_succ, Nat.zero_add] using hsquare
  calc
    (∑ i ∈ Finset.range 2,
        ‖iteratedCovGrad (I := I) g₀ 2 2 i
          (lieCorrectionZeroRiemann (I := I) (M := M) g₀ g₁)‖ ^ 2) =
      ∑ i ∈ Finset.range 2,
        ‖iteratedCovGrad (I := I) g₀ 2 2 i Out‖ ^ 2 := by
          rw [lieCorrectionZeroRiemann_eq_ccOperatorFieldComp (I := I) (M := M) g₀ g₁]
          apply Finset.sum_congr rfl
          intro i _
          rw [iteratedCovGrad_neg, norm_neg]
    _ ≤ (Capp * Bt R * Ap) ^ 2 := hOut
    _ = (B0 R + B1 R * A) ^ 2 := by
      simp only [B0, B1, zero_mul, add_zero]

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Coefficients/RiemannFirstOrderBounds.lean ======
