-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Curvature/CurvatureOperator/Bounds/CovariantTwoTensor/FiberNorm.lean, DifferentialGeometry/Geometry/Curvature/SecondOrderDefect/FrameComponentBound.lean, DifferentialGeometry/Geometry/Curvature/SecondOrderDefect/MetricTraceFrame.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Submission.DG.Geometry.Curvature.CurvatureOperator.Bounds.CovariantTwoTensor.FrameExpansion
import Submission.DG.Geometry.Metric.TensorInner.FiberNorm.OrthonormalFrame.TensorRS
import Submission.DG.Geometry.Curvature.RoughLaplacian.Commutator.CurvatureDefect
import Submission.DG.Analysis.Elliptic.ConnectionLaplacian.Garding.PointwiseCurvatureBound
import Submission.DG.Geometry.Metric.TensorInner.FiberNorm.Algebra
import Submission.DG.Geometry.Curvature.CurvatureOperator.Bounds.Tensor.Pointwise
import Submission.DG.Geometry.Curvature.CurvatureOperator.Bounds.Tensor.FiberNorm
import Submission.DG.Geometry.Metric.TensorInner.FiberNorm.Inner
import Submission.DG.Geometry.Curvature.CurvatureOperator.Identities.TensorCommutator
import Submission.DG.Geometry.Operator.Gradient.Basic

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Curvature/CurvatureOperator/Bounds/CovariantTwoTensor/FiberNorm.lean ======
section


open DifferentialGeometry.TensorMetric
  (dualTensorFrame
    exists_tangent_orthonormalBasis_with_norm_sum
    fiberNormSqComponent
    fiberNormSqComponent_smul
    fiberNormSqComponent_sum
    fiberNormSqSummand
    fiberNormSqSummand_eq_component_sq
    riemannianFiberNormSq
    riemannianFiberNormSq_eq_sum_component_sq
    riemannianFiberNormSq_nonneg
    tensor_dualFrame_expansion)
open DifferentialGeometry.Geometry.Curvature

noncomputable section


open Bundle Manifold Set FiberBundle NormedSpace Filter CovariantDerivative
open scoped Manifold Topology ContDiff BigOperators RealInnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]

omit [NeZero (Module.finrank ℝ E)] in
lemma sum_riemannianFiberNormSq_riemannOp_le_Cx
    (g : SmoothRiemannianMetric I M) (x : M)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (bse : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (hbse : ∀ i : Fin n, bse i = e i)
    (horth : ∀ i j : Fin n, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0)
    (hrepr : ∀ S : TensorRSSpace 0 2 I x,
      riemannianFiberNormSq (I := I) (M := M) g 0 2 x S =
        ∑ K : Fin 0 → Fin n, ∑ J : Fin 2 → Fin n,
          fiberNormSqSummand (I := I) (M := M) g x 0 2 S n e K J)
    (T : TensorRSSpace 0 2 I x) :
    (∑ i : Fin n, ∑ j : Fin n,
        riemannianFiberNormSq (I := I) (M := M) g 0 2 x
          (riemannOp (tensorCov (I := I) g 0 2) x (e i) (e j) T)) ≤
      (∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          riemannianFiberNormSq (I := I) (M := M) g 0 2 x
            (riemannOp (tensorCov (I := I) g 0 2) x (e i) (e j)
              (dualTensorFrame (I := I) (M := M) g x e a b))) *
        riemannianFiberNormSq (I := I) (M := M) g 0 2 x T := by
  classical
  let K₀ : Fin 0 → Fin n := fun k => k.elim0
  set R := riemannOp (tensorCov (I := I) g 0 2) x with hR_def
  have hParseval := riemannianFiberNormSq_eq_sum_component_sq
    (I := I) (M := M) g x e hrepr T K₀
  have hTexp := tensor_dualFrame_expansion (I := I) (M := M) g x e bse hbse horth T K₀
  set cT : Fin n × Fin n → ℝ :=
    fun p => fiberNormSqComponent (I := I) (M := M) g x 0 2 T n e K₀ (![p.1, p.2]) with hcT
  have hpair : ∀ i j : Fin n,
      riemannianFiberNormSq (I := I) (M := M) g 0 2 x (R (e i) (e j) T) ≤
        (∑ a : Fin n, ∑ b : Fin n,
            riemannianFiberNormSq (I := I) (M := M) g 0 2 x
              (R (e i) (e j) (dualTensorFrame (I := I) (M := M) g x e a b))) *
          riemannianFiberNormSq (I := I) (M := M) g 0 2 x T := by
    intro i j
    have hRT : R (e i) (e j) T =
        ∑ a : Fin n, ∑ b : Fin n,
          cT (a, b) • R (e i) (e j) (dualTensorFrame (I := I) (M := M) g x e a b) := by
      conv_lhs => rw [hTexp]
      rw [map_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [map_sum]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [ContinuousLinearMap.map_smul]
    rw [hRT]
    rw [hrepr (∑ a : Fin n, ∑ b : Fin n,
      cT (a, b) • R (e i) (e j) (dualTensorFrame (I := I) (M := M) g x e a b))]
    have hterm : ∀ (Kx : Fin 0 → Fin n) (Jx : Fin 2 → Fin n),
        fiberNormSqSummand (I := I) (M := M) g x 0 2
            (∑ a : Fin n, ∑ b : Fin n,
              cT (a, b) • R (e i) (e j) (dualTensorFrame (I := I) (M := M) g x e a b))
            n e Kx Jx ≤
          (∑ p : Fin n × Fin n, cT p ^ 2) *
            ∑ p : Fin n × Fin n,
              fiberNormSqSummand (I := I) (M := M) g x 0 2
                (R (e i) (e j) (dualTensorFrame (I := I) (M := M) g x e p.1 p.2)) n e Kx Jx := by
      intro Kx Jx
      rw [fiberNormSqSummand_eq_component_sq]
      have hcomp :
          fiberNormSqComponent (I := I) (M := M) g x 0 2
              (∑ a : Fin n, ∑ b : Fin n,
                cT (a, b) • R (e i) (e j) (dualTensorFrame (I := I) (M := M) g x e a b))
              n e Kx Jx =
            ∑ p : Fin n × Fin n,
              cT p *
                fiberNormSqComponent (I := I) (M := M) g x 0 2
                  (R (e i) (e j) (dualTensorFrame (I := I) (M := M) g x e p.1 p.2)) n e Kx Jx := by
        rw [show (∑ a : Fin n, ∑ b : Fin n,
              cT (a, b) • R (e i) (e j) (dualTensorFrame (I := I) (M := M) g x e a b)) =
            ∑ p : Fin n × Fin n,
              cT p • R (e i) (e j) (dualTensorFrame (I := I) (M := M) g x e p.1 p.2) from
          (Fintype.sum_prod_type'
            (f := fun a b =>
              cT (a, b) • R (e i) (e j)
                (dualTensorFrame (I := I) (M := M) g x e a b))).symm]
        rw [fiberNormSqComponent_sum]
        refine Finset.sum_congr rfl (fun p _ => ?_)
        rw [fiberNormSqComponent_smul]
      rw [hcomp]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ cT
        (fun p => fiberNormSqComponent (I := I) (M := M) g x 0 2
          (R (e i) (e j) (dualTensorFrame (I := I) (M := M) g x e p.1 p.2)) n e Kx Jx)
    calc
      (∑ Kx : Fin 0 → Fin n, ∑ Jx : Fin 2 → Fin n,
          fiberNormSqSummand (I := I) (M := M) g x 0 2
            (∑ a : Fin n, ∑ b : Fin n,
              cT (a, b) • R (e i) (e j) (dualTensorFrame (I := I) (M := M) g x e a b))
            n e Kx Jx)
          ≤ ∑ Kx : Fin 0 → Fin n, ∑ Jx : Fin 2 → Fin n,
              (∑ p : Fin n × Fin n, cT p ^ 2) *
                ∑ p : Fin n × Fin n,
                  fiberNormSqSummand (I := I) (M := M) g x 0 2
                    (R (e i) (e j) (dualTensorFrame (I := I) (M := M) g x e p.1 p.2))
                    n e Kx Jx := by
            refine Finset.sum_le_sum (fun Kx _ => Finset.sum_le_sum (fun Jx _ => hterm Kx Jx))
      _ = (∑ p : Fin n × Fin n, cT p ^ 2) *
            ∑ Kx : Fin 0 → Fin n, ∑ Jx : Fin 2 → Fin n,
              ∑ p : Fin n × Fin n,
                fiberNormSqSummand (I := I) (M := M) g x 0 2
                  (R (e i) (e j) (dualTensorFrame (I := I) (M := M) g x e p.1 p.2))
                  n e Kx Jx := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun Kx _ => ?_)
            rw [Finset.mul_sum]
      _ = (∑ p : Fin n × Fin n, cT p ^ 2) *
            ∑ p : Fin n × Fin n,
              riemannianFiberNormSq (I := I) (M := M) g 0 2 x
                (R (e i) (e j) (dualTensorFrame (I := I) (M := M) g x e p.1 p.2)) := by
            congr 1
            rw [show (∑ p : Fin n × Fin n,
                  riemannianFiberNormSq (I := I) (M := M) g 0 2 x
                    (R (e i) (e j) (dualTensorFrame (I := I) (M := M) g x e p.1 p.2))) =
                ∑ p : Fin n × Fin n, ∑ Kx : Fin 0 → Fin n, ∑ Jx : Fin 2 → Fin n,
                  fiberNormSqSummand (I := I) (M := M) g x 0 2
                    (R (e i) (e j) (dualTensorFrame (I := I) (M := M) g x e p.1 p.2))
                    n e Kx Jx from by
              refine Finset.sum_congr rfl (fun p _ => ?_)
              rw [hrepr (R (e i) (e j) (dualTensorFrame (I := I) (M := M) g x e p.1 p.2))]]
            rw [show (∑ Kx : Fin 0 → Fin n, ∑ Jx : Fin 2 → Fin n, ∑ p : Fin n × Fin n,
                  fiberNormSqSummand (I := I) (M := M) g x 0 2
                    (R (e i) (e j) (dualTensorFrame (I := I) (M := M) g x e p.1 p.2))
                    n e Kx Jx) =
                ∑ Kx : Fin 0 → Fin n, ∑ p : Fin n × Fin n, ∑ Jx : Fin 2 → Fin n,
                  fiberNormSqSummand (I := I) (M := M) g x 0 2
                    (R (e i) (e j) (dualTensorFrame (I := I) (M := M) g x e p.1 p.2))
                    n e Kx Jx from by
              refine Finset.sum_congr rfl (fun Kx _ => ?_)
              rw [Finset.sum_comm]]
            rw [Finset.sum_comm]
      _ ≤ (∑ a : Fin n, ∑ b : Fin n,
              riemannianFiberNormSq (I := I) (M := M) g 0 2 x
                (R (e i) (e j) (dualTensorFrame (I := I) (M := M) g x e a b))) *
            riemannianFiberNormSq (I := I) (M := M) g 0 2 x T := by
            apply le_of_eq
            rw [show (∑ p : Fin n × Fin n, cT p ^ 2) =
                riemannianFiberNormSq (I := I) (M := M) g 0 2 x T from by
              rw [hParseval, ← Fintype.sum_prod_type' (f := fun a b => cT (a, b) ^ 2)]]
            rw [show (∑ p : Fin n × Fin n,
                  riemannianFiberNormSq (I := I) (M := M) g 0 2 x
                    (R (e i) (e j) (dualTensorFrame (I := I) (M := M) g x e p.1 p.2))) =
                ∑ a : Fin n, ∑ b : Fin n,
                  riemannianFiberNormSq (I := I) (M := M) g 0 2 x
                    (R (e i) (e j) (dualTensorFrame (I := I) (M := M) g x e a b)) from
              Fintype.sum_prod_type'
                (f := fun a b =>
                  riemannianFiberNormSq (I := I) (M := M) g 0 2 x
                    (R (e i) (e j) (dualTensorFrame (I := I) (M := M) g x e a b)))]
            ring
  calc
    (∑ i : Fin n, ∑ j : Fin n,
        riemannianFiberNormSq (I := I) (M := M) g 0 2 x (R (e i) (e j) T))
        ≤ ∑ i : Fin n, ∑ j : Fin n,
            (∑ a : Fin n, ∑ b : Fin n,
                riemannianFiberNormSq (I := I) (M := M) g 0 2 x
                  (R (e i) (e j) (dualTensorFrame (I := I) (M := M) g x e a b))) *
              riemannianFiberNormSq (I := I) (M := M) g 0 2 x T := by
          refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hpair i j))
    _ = (∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
            riemannianFiberNormSq (I := I) (M := M) g 0 2 x
              (R (e i) (e j) (dualTensorFrame (I := I) (M := M) g x e a b))) *
          riemannianFiberNormSq (I := I) (M := M) g 0 2 x T := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.sum_mul]

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_Cx_riemannianFiberNormSq_riemannOp_tensorCov_le
    (g : SmoothRiemannianMetric I M) (x : M) :
    ∃ Cx : ℝ, 0 ≤ Cx ∧
      ∀ (v w : TangentSpace I x) (T : TensorRSSpace 0 2 I x),
        riemannianFiberNormSq (I := I) (M := M) g 0 2 x
            (riemannOp (tensorCov (I := I) g 0 2) x v w T) ≤
          Cx * g.inner x v v * g.inner x w w *
            riemannianFiberNormSq (I := I) (M := M) g 0 2 x T := by
  classical
  obtain ⟨n, e, bse, _hn, hbse, horth, hpars, hexpand, hrepr⟩ :=
    exists_tangent_orthonormalBasis_with_norm_sum (I := I) (M := M) g x
  set R := riemannOp (tensorCov (I := I) g 0 2) x with hR_def
  set Cx : ℝ :=
    ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
      riemannianFiberNormSq (I := I) (M := M) g 0 2 x
        (R (e i) (e j) (dualTensorFrame (I := I) (M := M) g x e a b)) with hCx_def
  have hCx_nonneg : 0 ≤ Cx := by
    rw [hCx_def]
    refine Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
      Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => ?_))))
    exact riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 2 x _
  refine ⟨Cx, hCx_nonneg, ?_⟩
  intro v w T
  have hvv_nonneg : 0 ≤ g.inner x v v := by
    rw [← hpars v]; exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hww_nonneg : 0 ≤ g.inner x w w := by
    rw [← hpars w]; exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hvw : riemannianFiberNormSq (I := I) (M := M) g 0 2 x (R v w T) ≤
      g.inner x v v * g.inner x w w *
        ∑ i : Fin n, ∑ j : Fin n,
          riemannianFiberNormSq (I := I) (M := M) g 0 2 x (R (e i) (e j) T) := by
    rw [hrepr (R v w T)]
    have hterm : ∀ K : Fin 0 → Fin n, ∀ J : Fin 2 → Fin n,
        fiberNormSqSummand (I := I) (M := M) g x 0 2 (R v w T) n e K J ≤
          g.inner x v v * g.inner x w w *
            ∑ i : Fin n, ∑ j : Fin n,
              fiberNormSqSummand (I := I) (M := M) g x 0 2 (R (e i) (e j) T) n e K J :=
      fun K J => fiberNormSqSummand_riemannOp_tensorCov_vw_le
        (I := I) (M := M) g x e hpars hexpand v w T K J
    calc
      (∑ K : Fin 0 → Fin n, ∑ J : Fin 2 → Fin n,
          fiberNormSqSummand (I := I) (M := M) g x 0 2 (R v w T) n e K J)
          ≤ ∑ K : Fin 0 → Fin n, ∑ J : Fin 2 → Fin n,
              g.inner x v v * g.inner x w w *
                ∑ i : Fin n, ∑ j : Fin n,
                  fiberNormSqSummand (I := I) (M := M) g x 0 2 (R (e i) (e j) T) n e K J := by
            exact Finset.sum_le_sum (fun K _ => Finset.sum_le_sum (fun J _ => hterm K J))
      _ = g.inner x v v * g.inner x w w *
            ∑ K : Fin 0 → Fin n, ∑ J : Fin 2 → Fin n,
              ∑ i : Fin n, ∑ j : Fin n,
                fiberNormSqSummand (I := I) (M := M) g x 0 2 (R (e i) (e j) T) n e K J := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun K _ => ?_)
            rw [Finset.mul_sum]
      _ = g.inner x v v * g.inner x w w *
            ∑ i : Fin n, ∑ j : Fin n,
              riemannianFiberNormSq (I := I) (M := M) g 0 2 x (R (e i) (e j) T) := by
            congr 1
            rw [show (∑ i : Fin n, ∑ j : Fin n,
                  riemannianFiberNormSq (I := I) (M := M) g 0 2 x (R (e i) (e j) T)) =
                ∑ i : Fin n, ∑ j : Fin n, ∑ K : Fin 0 → Fin n, ∑ J : Fin 2 → Fin n,
                  fiberNormSqSummand (I := I) (M := M) g x 0 2 (R (e i) (e j) T) n e K J from by
              refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
              rw [hrepr (R (e i) (e j) T)]]
            set F : (Fin 0 → Fin n) → (Fin 2 → Fin n) → Fin n → Fin n → ℝ :=
              fun K J i j =>
                fiberNormSqSummand (I := I) (M := M) g x 0 2 (R (e i) (e j) T) n e K J
              with hF_def
            have hLHS : (∑ K : Fin 0 → Fin n, ∑ J : Fin 2 → Fin n,
                  ∑ i : Fin n, ∑ j : Fin n, F K J i j) =
                ∑ q : (Fin 0 → Fin n) × (Fin 2 → Fin n),
                  ∑ p : Fin n × Fin n, F q.1 q.2 p.1 p.2 := by
              calc
                (∑ K : Fin 0 → Fin n, ∑ J : Fin 2 → Fin n,
                    ∑ i : Fin n, ∑ j : Fin n, F K J i j)
                    = ∑ K : Fin 0 → Fin n, ∑ J : Fin 2 → Fin n,
                        ∑ p : Fin n × Fin n, F K J p.1 p.2 := by
                      refine Finset.sum_congr rfl (fun K _ =>
                        Finset.sum_congr rfl (fun J _ => ?_))
                      exact (Fintype.sum_prod_type' (f := fun i j => F K J i j)).symm
                _ = ∑ q : (Fin 0 → Fin n) × (Fin 2 → Fin n),
                        ∑ p : Fin n × Fin n, F q.1 q.2 p.1 p.2 :=
                      (Fintype.sum_prod_type' (f := fun K J =>
                        ∑ p : Fin n × Fin n, F K J p.1 p.2)).symm
            have hRHS : (∑ i : Fin n, ∑ j : Fin n,
                  ∑ K : Fin 0 → Fin n, ∑ J : Fin 2 → Fin n, F K J i j) =
                ∑ p : Fin n × Fin n,
                  ∑ q : (Fin 0 → Fin n) × (Fin 2 → Fin n), F q.1 q.2 p.1 p.2 := by
              calc
                (∑ i : Fin n, ∑ j : Fin n,
                    ∑ K : Fin 0 → Fin n, ∑ J : Fin 2 → Fin n, F K J i j)
                    = ∑ i : Fin n, ∑ j : Fin n,
                        ∑ q : (Fin 0 → Fin n) × (Fin 2 → Fin n), F q.1 q.2 i j := by
                      refine Finset.sum_congr rfl (fun i _ =>
                        Finset.sum_congr rfl (fun j _ => ?_))
                      exact (Fintype.sum_prod_type' (f := fun K J => F K J i j)).symm
                _ = ∑ p : Fin n × Fin n,
                        ∑ q : (Fin 0 → Fin n) × (Fin 2 → Fin n), F q.1 q.2 p.1 p.2 :=
                      (Fintype.sum_prod_type' (f := fun i j =>
                        ∑ q : (Fin 0 → Fin n) × (Fin 2 → Fin n), F q.1 q.2 i j)).symm
            rw [hLHS, hRHS]
            exact Finset.sum_comm
  have hCxT : (∑ i : Fin n, ∑ j : Fin n,
        riemannianFiberNormSq (I := I) (M := M) g 0 2 x (R (e i) (e j) T)) ≤
      Cx * riemannianFiberNormSq (I := I) (M := M) g 0 2 x T := by
    rw [hCx_def]
    exact sum_riemannianFiberNormSq_riemannOp_le_Cx
      (I := I) (M := M) g x e bse hbse horth hrepr T
  calc
    riemannianFiberNormSq (I := I) (M := M) g 0 2 x (R v w T)
        ≤ g.inner x v v * g.inner x w w *
            ∑ i : Fin n, ∑ j : Fin n,
              riemannianFiberNormSq (I := I) (M := M) g 0 2 x (R (e i) (e j) T) := hvw
    _ ≤ g.inner x v v * g.inner x w w *
            (Cx * riemannianFiberNormSq (I := I) (M := M) g 0 2 x T) := by
          refine mul_le_mul_of_nonneg_left hCxT ?_
          exact mul_nonneg hvv_nonneg hww_nonneg
    _ = Cx * g.inner x v v * g.inner x w w *
            riemannianFiberNormSq (I := I) (M := M) g 0 2 x T := by ring

end Elliptic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/CurvatureOperator/Bounds/CovariantTwoTensor/FiberNorm.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/SecondOrderDefect/FrameComponentBound.lean ======
section


open DifferentialGeometry.TensorMetric
  (riemannianFiberNormSq)
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Connection


noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
    CovariantDerivative
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Geometry
namespace Curvature

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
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

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem riemannSec_covApply_fiberNormSq_le
    (g : SmoothRiemannianMetric I M) (T₀ : SmoothCcTensor g 0 2)
    {X Y : Π b : M, TangentSpace I b} (x : M)
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% X))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Y)) :
    ∃ Cx : ℝ, 0 ≤ Cx ∧
      riemannianFiberNormSq (I := I) (M := M) g 0 2 x
          (riemannSec (tensorCov (I := I) g 0 2) X Y
            (covApply (tensorCov (I := I) g 0 2) X (fun y : M => T₀.toSection y)) x) ≤
        Cx * g.inner x (X x) (X x) * g.inner x (Y x) (Y x) *
          riemannianFiberNormSq (I := I) (M := M) g 0 2 x
            (covApply (tensorCov (I := I) g 0 2) X
              (fun y : M => T₀.toSection y) x) := by
  obtain ⟨Cx, hCx_nonneg, hbound⟩ :=
    exists_Cx_riemannianFiberNormSq_riemannOp_tensorCovS_le (I := I) (M := M) g 2 x
  refine ⟨Cx, hCx_nonneg, ?_⟩
  have hZ := covApplyRS_contMDiff (I := I) g 0 2 (T := fun y : M => T₀.toSection y)
    T₀.toSection.contMDiff (X := X) hX
  rw [riemannSec_eq_riemannOp_smooth (cov := tensorCov (I := I) g 0 2) hX hY hZ]
  exact hbound (X x) (Y x) _

omit [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] in
theorem riemannSec_orthoFrame_covApply_fiberNormSq_le
    (g : SmoothRiemannianMetric I M) (T₀ : SmoothCcTensor g 0 2)
    (i : Fin (Module.finrank ℝ E)) (x : M) :
    ∃ Cx : ℝ, 0 ≤ Cx ∧
      riemannianFiberNormSq (I := I) (M := M) g 0 2 x
          (riemannSec (tensorCov (I := I) g 0 2)
            (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i)
            (covApply (tensorCov (I := I) g 0 2) (smoothOrthoFrame (I := I) g x i)
              (fun y : M => T₀.toSection y)) x) ≤
        Cx * riemannianFiberNormSq (I := I) (M := M) g 0 2 x
            (covApply (tensorCov (I := I) g 0 2) (smoothOrthoFrame (I := I) g x i)
              (fun y : M => T₀.toSection y) x) := by
  obtain ⟨Cx, hCx_nonneg, hbound⟩ :=
    riemannSec_covApply_fiberNormSq_le (I := I) (M := M) g T₀
      (X := smoothOrthoFrame (I := I) g x i) (Y := smoothOrthoFrame (I := I) g x i) x
      (smoothOrthoFrame_smooth (I := I) g x i) (smoothOrthoFrame_smooth (I := I) g x i)
  refine ⟨Cx, hCx_nonneg, ?_⟩
  have hortho : g.inner x (smoothOrthoFrame (I := I) g x i x)
      (smoothOrthoFrame (I := I) g x i x) = 1 := by
    have := smoothOrthoFrame_orthonormal_at_center (I := I) g x i i
    simpa using this
  rw [hortho] at hbound
  simpa using hbound

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem orthoFrame_pair_covApply_commutator
    (g : SmoothRiemannianMetric I M) (T₀ : SmoothCcTensor g 0 2)
    (x : M) (i a : Fin (Module.finrank ℝ E)) :
    covApply (tensorCov (I := I) g 0 2) (smoothOrthoFrame (I := I) g x i)
        (covApply (tensorCov (I := I) g 0 2) (smoothOrthoFrame (I := I) g x a)
          (fun y : M => T₀.toSection y)) =
      covApply (tensorCov (I := I) g 0 2) (smoothOrthoFrame (I := I) g x a)
          (covApply (tensorCov (I := I) g 0 2) (smoothOrthoFrame (I := I) g x i)
            (fun y : M => T₀.toSection y))
        + covApply (tensorCov (I := I) g 0 2)
            (VectorField.mlieBracket I (smoothOrthoFrame (I := I) g x i)
              (smoothOrthoFrame (I := I) g x a)) (fun y : M => T₀.toSection y)
        + (fun b : M => riemannSec (tensorCov (I := I) g 0 2)
            (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x a)
            (fun y : M => T₀.toSection y) b) :=
  covApply_covApply_eq_section (tensorCov (I := I) g 0 2)
    (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x a)
    (fun y : M => T₀.toSection y)

end Curvature
end Geometry
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/SecondOrderDefect/FrameComponentBound.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/SecondOrderDefect/MetricTraceFrame.lean ======
section


open DifferentialGeometry.TensorMetric
  (riemannianFiberNormSq)
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Connection


noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
    CovariantDerivative
open scoped Manifold Topology ContDiff ENNReal BigOperators

open DifferentialGeometry.Geometry.Operator
namespace DifferentialGeometry
namespace Geometry
namespace Curvature

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor0SNabla
open DifferentialGeometry.TensorRSNabla

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

section MetricTraceAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M]

noncomputable def metricTraceHessian
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : Π b : M, TensorRSSpace r s I b) (x : M) :
    TensorRSSpace r s I x :=
  ∑ i : Fin (Module.finrank ℝ E),
    tensorSecondCovDeriv (I := I) g r s
      (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i) T x

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
lemma metricTraceHessian_def
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : Π b : M, TensorRSSpace r s I b) (x : M) :
    metricTraceHessian (I := I) g r s T x =
      ∑ i : Fin (Module.finrank ℝ E),
        tensorSecondCovDeriv (I := I) g r s
          (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i) T x := rfl

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem rawTensorConnLap_eq_metricTraceHessian
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : Π b : M, TensorRSSpace r s I b) (x : M) :
    rawTensorConnLap (I := I) g r s T x = metricTraceHessian (I := I) g r s T x := by
  rw [metricTraceHessian_def]
  exact rawTensorConnLap_eq_frame_trace_secondCovDeriv (I := I) g r s T x

noncomputable def firstSlotHessMap
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Y : Π b : M, TangentSpace I b) (T : Π b : M, TensorRSSpace r s I b) (x : M) :
    TangentSpace I x →L[ℝ] TensorRSSpace r s I x :=
  (tensorCov (I := I) g r s).toFun (covApply (tensorCov (I := I) g r s) Y T) x -
    (tensorCov (I := I) g r s).toFun T x ∘L (LeviCivita (I := I) g).toFun Y x

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma firstSlotHessMap_apply
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Y : Π b : M, TangentSpace I b) (T : Π b : M, TensorRSSpace r s I b) (x : M)
    (v : TangentSpace I x) :
    firstSlotHessMap (I := I) g r s Y T x v =
      (tensorCov (I := I) g r s).toFun (covApply (tensorCov (I := I) g r s) Y T) x v -
        (tensorCov (I := I) g r s).toFun T x ((LeviCivita (I := I) g).toFun Y x v) := by
  rw [firstSlotHessMap]
  simp [sub_apply, ContinuousLinearMap.comp_apply]

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem tensorSecondCovDeriv_eq_firstSlotHessMap
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (X Y : Π b : M, TangentSpace I b) (T : Π b : M, TensorRSSpace r s I b) (x : M) :
    tensorSecondCovDeriv (I := I) g r s X Y T x =
      firstSlotHessMap (I := I) g r s Y T x (X x) := by
  rw [tensorSecondCovDeriv_def, firstSlotHessMap_apply]

omit [CompactSpace M] [I.Boundaryless] in
theorem metricTraceHessian_eq_gWeighted_firstSlot
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : Π b : M, TensorRSSpace r s I b) (x : M) :
    metricTraceHessian (I := I) g r s T x =
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        g.inner x (smoothOrthoFrame (I := I) g x i x)
            (smoothOrthoFrame (I := I) g x j x) •
          firstSlotHessMap (I := I) g r s (smoothOrthoFrame (I := I) g x i) T x
            (smoothOrthoFrame (I := I) g x j x) := by
  classical
  rw [metricTraceHessian_def]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [tensorSecondCovDeriv_eq_firstSlotHessMap]
  rw [show (∑ j : Fin (Module.finrank ℝ E),
        g.inner x (smoothOrthoFrame (I := I) g x i x)
            (smoothOrthoFrame (I := I) g x j x) •
          firstSlotHessMap (I := I) g r s (smoothOrthoFrame (I := I) g x i) T x
            (smoothOrthoFrame (I := I) g x j x)) =
      ∑ j : Fin (Module.finrank ℝ E),
        (if i = j then
          firstSlotHessMap (I := I) g r s (smoothOrthoFrame (I := I) g x i) T x
            (smoothOrthoFrame (I := I) g x j x)
          else 0) from by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [smoothOrthoFrame_orthonormal_at_center (I := I) g x i j]
    by_cases hij : i = j
    · rw [ite_eq_left hij, ite_eq_left hij, one_smul]
    · rw [ite_eq_right hij, ite_eq_right hij, zero_smul]]
  rw [Finset.sum_ite_eq (Finset.univ) i
    (fun j => firstSlotHessMap (I := I) g r s (smoothOrthoFrame (I := I) g x i) T x
      (smoothOrthoFrame (I := I) g x j x))]
  rw [ite_eq_left (Finset.mem_univ i)]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem thirdOrder_ricci_identity_firstSlot
    (g : SmoothRiemannianMetric I M) (T₀ : SmoothCcTensor g 0 2)
    {X Y : Π b : M, TangentSpace I b} {x : M}
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% X))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Y)) :
    firstSlotHessMap (I := I) g 0 3 Y
        (fun y : M => (covGrad (I := I) (M := M) g 0 2 T₀).toSection y) x (X x) -
      firstSlotHessMap (I := I) g 0 3 X
        (fun y : M => (covGrad (I := I) (M := M) g 0 2 T₀).toSection y) x (Y x) =
      riemannOp (tensorCov (I := I) g 0 3) x (X x) (Y x)
        ((covGrad (I := I) (M := M) g 0 2 T₀).toSection x) := by
  rw [← tensorSecondCovDeriv_eq_firstSlotHessMap, ← tensorSecondCovDeriv_eq_firstSlotHessMap]
  exact tensorSecondCovDeriv_antisymm_eq_riemannOp (I := I) g 0 3
    (T := fun y : M => (covGrad (I := I) (M := M) g 0 2 T₀).toSection y)
    hX hY (covGrad_contMDiff_totalSpaceMk (I := I) (M := M) g T₀)

end MetricTraceAlgebra

theorem secondCovGrad_globalL2Bound_of_pointwise_curvatureBound
    (g : SmoothRiemannianMetric I M) (T₀ : SmoothCcTensor g 0 2) (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hpt : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 0 3 x
          ((covGradRoughLapCurv (I := I) (M := M) g T₀).toSection x) ≤
        C₀ ^ 2 *
          (riemannianFiberNormSq (I := I) (M := M) g 0 2 x (T₀.toSection x) +
            riemannianFiberNormSq (I := I) (M := M) g 0 3 x
              ((covGrad (I := I) (M := M) g 0 2 T₀).toSection x) +
            riemannianFiberNormSq (I := I) (M := M) g 0 (3 + 1) x
              ((covGrad (I := I) (M := M) g 0 3
                (covGrad (I := I) (M := M) g 0 2 T₀)).toSection x))) :
    tensorL2Norm (I := I) (M := M) g 0 (3 + 1)
        (covGrad (I := I) (M := M) g 0 3
          (covGrad (I := I) (M := M) g 0 2 T₀)).toFun ^ 2 ≤
      (2 + 3 * C₀ + 2 * C₀ ^ 2) *
        (tensorL2Norm (I := I) (M := M) g 0 2
            (rawTensorConnLapSmooth (I := I) g 0 2 T₀).toFun ^ 2 +
          tensorL2Norm (I := I) (M := M) g 0 2 T₀.toFun ^ 2) :=
  secondCovGrad_l2NormSq_le_rawConnLap_of_pointwise_curv_bound (I := I) (M := M) g T₀ C₀ hC₀ hpt

section ChartInvGramBilinearTrace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] in
private noncomputable def coBchangeChartα (α : M) {b : M}
    (B : Fin (Module.finrank ℝ E) → TangentSpace I b) :
    Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
  Matrix.of fun i k => (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr (trivToE (I := I) α b (B i)) k

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] in
private lemma decompose_in_chartBasisα (α : M) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (B : Fin (Module.finrank ℝ E) → TangentSpace I b) (i : Fin (Module.finrank ℝ E)) :
    B i = ∑ k : Fin (Module.finrank ℝ E),
      coBchangeChartα (I := I) α B i k •
        DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k b := by
  classical
  have hrepr : trivToE (I := I) α b (B i) =
      ∑ k : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr (trivToE (I := I) α b (B i)) k •
          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k : E) :=
    ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).sum_repr (trivToE (I := I) α b (B i))).symm
  calc B i = trivFromE (I := I) α b (trivToE (I := I) α b (B i)) :=
            (trivFromE_trivToE (I := I) α hb (B i)).symm
    _ = trivFromE (I := I) α b
          (∑ k : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr (trivToE (I := I) α b (B i)) k •
              ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k : E)) := by rw [← hrepr]
    _ = ∑ k : Fin (Module.finrank ℝ E),
          coBchangeChartα (I := I) α B i k •
            DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k b := by
          rw [map_sum]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [map_smul]
          rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] in
private lemma bilin_expand_chartBasisα {A : Type*} [AddCommGroup A] [Module ℝ A]
    [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousSMul ℝ A]
    (α : M) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (Hb : TangentSpace I b →L[ℝ] TangentSpace I b →L[ℝ] A)
    (B : Fin (Module.finrank ℝ E) → TangentSpace I b) (i j : Fin (Module.finrank ℝ E)) :
    Hb (B i) (B j) =
      ∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
        (coBchangeChartα (I := I) α B i k *
            coBchangeChartα (I := I) α B j l) •
          Hb (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k b)
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b) := by
  classical
  have hBi := decompose_in_chartBasisα (I := I) α hb B i
  have hBj := decompose_in_chartBasisα (I := I) α hb B j
  rw [show Hb (B i) = ∑ k : Fin (Module.finrank ℝ E),
        coBchangeChartα (I := I) α B i k •
          Hb (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k b) from by
    rw [show Hb (B i) = Hb (∑ k : Fin (Module.finrank ℝ E),
          coBchangeChartα (I := I) α B i k •
            DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k b) from congrArg Hb hBi]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    exact Hb.map_smul _ _]
  rw [sum_apply]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [smul_apply]
  rw [show Hb (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k b) (B j) =
        ∑ l : Fin (Module.finrank ℝ E),
          coBchangeChartα (I := I) α B j l •
            Hb (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k b)
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b) from by
    rw [show Hb (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k b) (B j) =
          Hb (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k b)
            (∑ l : Fin (Module.finrank ℝ E),
              coBchangeChartα (I := I) α B j l •
                DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b) from
      congrArg (Hb (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k b)) hBj]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [(Hb (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k b)).map_smul]]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [smul_smul]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] in
private lemma orthonormal_matrix_form_chartα
    (g : SmoothRiemannianMetric I M) (α : M) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (B : Fin (Module.finrank ℝ E) → TangentSpace I b)
    (hB : ∀ i j : Fin (Module.finrank ℝ E),
      g.inner b (B i) (B j) = if i = j then (1 : ℝ) else 0) :
    coBchangeChartα (I := I) α B *
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b *
          (coBchangeChartα (I := I) α B).transpose =
      (1 : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ) := by
  classical
  ext i j
  have hg : g.inner b (B i) (B j) =
      ∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
        coBchangeChartα (I := I) α B i k *
          coBchangeChartα (I := I) α B j l *
            DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b k l := by
    rw [bilin_expand_chartBasisα (I := I) α hb (g.inner b) B i j]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [smul_eq_mul, ← DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply (I := I) g α b k l, mul_assoc]
  rw [hB i j] at hg
  rw [Matrix.mul_apply]
  rw [show (∑ k, (coBchangeChartα (I := I) α B *
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b) i k *
      (coBchangeChartα (I := I) α B).transpose k j) =
    ∑ k, ∑ l,
      coBchangeChartα (I := I) α B i l *
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b l k *
          coBchangeChartα (I := I) α B j k from
    Finset.sum_congr rfl (fun k _ => by
      rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul])]
  rw [show (1 : Matrix (Fin (Module.finrank ℝ E))
      (Fin (Module.finrank ℝ E)) ℝ) i j = (if i = j then (1 : ℝ) else 0) from by
    rw [Matrix.one_apply]]
  rw [hg, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun l₀ _ => ?_)
  refine Finset.sum_congr rfl (fun k₀ _ => ?_)
  ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] in
private lemma sum_coBchangeChartα_eq_invGram
    (g : SmoothRiemannianMetric I M) (α : M) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (B : Fin (Module.finrank ℝ E) → TangentSpace I b)
    (hB : ∀ i j : Fin (Module.finrank ℝ E),
      g.inner b (B i) (B j) = if i = j then (1 : ℝ) else 0)
    (k l : Fin (Module.finrank ℝ E)) :
    ∑ i : Fin (Module.finrank ℝ E),
      coBchangeChartα (I := I) α B i k *
        coBchangeChartα (I := I) α B i l =
      DifferentialGeometry.Geometry.Operator.chartInvGramMatrix (I := I) g α b k l := by
  classical
  set A : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    coBchangeChartα (I := I) α B with hA_def
  set G : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b with hG_def
  have hAGA : A * G * A.transpose = 1 := by
    rw [hA_def, hG_def]; exact orthonormal_matrix_form_chartα (I := I) g α hb B hB
  have hAGA_right : A * (G * A.transpose) = 1 := by rw [← Matrix.mul_assoc]; exact hAGA
  have hA_left_inv : (G * A.transpose) * A = 1 := (mul_eq_one_comm).mp hAGA_right
  rw [Matrix.mul_assoc] at hA_left_inv
  have hAtA_eq_Ginv : A.transpose * A = G⁻¹ := (Matrix.inv_eq_right_inv hA_left_inv).symm
  have hGinv_eq : G⁻¹ =
      DifferentialGeometry.Geometry.Operator.chartInvGramMatrix (I := I) g α b := by
    have hmul : DifferentialGeometry.Geometry.Operator.chartInvGramMatrix
        (I := I) g α b * G = 1 := by
      rw [hG_def]
      exact DifferentialGeometry.Geometry.Operator.chartInvGramMatrix_mul_chartGramMatrix
        (I := I) g α hb
    exact (Matrix.inv_eq_left_inv hmul).symm
  have heval : (A.transpose * A) k l = G⁻¹ k l := by rw [hAtA_eq_Ginv]
  rw [Matrix.mul_apply] at heval
  rw [show ∑ i, A.transpose k i * A i l = ∑ i, A i k * A i l from
    Finset.sum_congr rfl (fun i _ => by rw [Matrix.transpose_apply])] at heval
  rw [heval, hGinv_eq]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] in
theorem orthonormal_basis_bilin_trace_chartα {A : Type*} [AddCommGroup A] [Module ℝ A]
    [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousSMul ℝ A]
    (g : SmoothRiemannianMetric I M) (α : M) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (Hb : TangentSpace I b →L[ℝ] TangentSpace I b →L[ℝ] A)
    (B : Fin (Module.finrank ℝ E) → TangentSpace I b)
    (hB : ∀ i j : Fin (Module.finrank ℝ E),
      g.inner b (B i) (B j) = if i = j then (1 : ℝ) else 0) :
    ∑ i : Fin (Module.finrank ℝ E), Hb (B i) (B i) =
      ∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.Operator.chartInvGramMatrix (I := I) g α b k l •
          Hb (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k b)
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b) := by
  classical
  rw [show ∑ i : Fin (Module.finrank ℝ E), Hb (B i) (B i) =
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
          (coBchangeChartα (I := I) α B i k *
              coBchangeChartα (I := I) α B i l) •
            Hb (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k b)
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b) from
    Finset.sum_congr rfl (fun i _ =>
      bilin_expand_chartBasisα (I := I) α hb Hb B i i)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [show (∑ i : Fin (Module.finrank ℝ E),
        (coBchangeChartα (I := I) α B i k *
            coBchangeChartα (I := I) α B i l) •
          Hb (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k b)
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b)) =
      (∑ i : Fin (Module.finrank ℝ E),
        coBchangeChartα (I := I) α B i k *
          coBchangeChartα (I := I) α B i l) •
        Hb (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k b)
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b) from by rw [← Finset.sum_smul]]
  rw [sum_coBchangeChartα_eq_invGram (I := I) g α hb B hB k l]

end ChartInvGramBilinearTrace

end Curvature
end Geometry
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/SecondOrderDefect/MetricTraceFrame.lean ======
