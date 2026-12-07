-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Metric/Polarization.lean, DifferentialGeometry/Geometry/Comparison/Variation/Jacobi/CoordinateTransfer.lean, DifferentialGeometry/Geometry/Exponential/Cartan/Norm.lean, DifferentialGeometry/Geometry/Metric/Sphere/Polar/PuncturedCartan.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Metric.Basic
import Submission.DG.Geometry.Comparison.Variation.Jacobi.Coordinates
import Submission.DG.Geometry.Metric.TensorInner.Tangent.NormDiamond
import Submission.DG.Geometry.Comparison.Variation.PerpendicularFrame.Basic
import Submission.DG.Geometry.Curvature.Bounds.RicciOperatorNorm
import Submission.DG.Geometry.Exponential.Intrinsic.Geodesic.Smoothness
import Submission.DG.Geometry.Exponential.Variation.Jacobi
import Submission.DG.Geometry.Exponential.MinimizingGeodesic
import Submission.DG.Geometry.Metric.Coordinates.InnerExpansion
import Mathlib.Analysis.Normed.Module.Connected
import Submission.DG.Geometry.Curvature.Sphere.ConstCurvature
import Submission.DG.Topology.Manifold.InverseFunctionTheorem.Basic
import Submission.DG.Geometry.Metric.Sphere.Polar.RadialLog

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Metric/Polarization.lean ======
section


set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
variable {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
variable {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M']

theorem inner_eq_of_diag
    (g : SmoothRiemannianMetric I M) (g' : SmoothRiemannianMetric I' M')
    (x : M) (x' : M')
    (A : TangentSpace I x →L[ℝ] TangentSpace I' x')
    (hdiag : ∀ u, g'.inner x' (A u) (A u) = g.inner x u u)
    (u v : TangentSpace I x) :
    g'.inner x' (A u) (A v) = g.inner x u v := by
  have hleft :
      g'.inner x' (A (u + v)) (A (u + v)) =
        g'.inner x' (A u) (A u) +
          2 * g'.inner x' (A u) (A v) +
            g'.inner x' (A v) (A v) := by
    rw [map_add, map_add, map_add, add_apply,
      add_apply, g'.symm x' (A v) (A u)]
    ring
  have hright :
      g.inner x (u + v) (u + v) =
        g.inner x u u + 2 * g.inner x u v + g.inner x v v := by
    rw [(g.inner x).map_add u v, add_apply,
      (g.inner x u).map_add u v, (g.inner x v).map_add u v,
      g.symm x v u]
    ring
  have huv := hdiag (u + v)
  rw [hleft, hright, hdiag u, hdiag v] at huv
  linarith

end Riemannian
end Geometry
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Polarization.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Variation/Jacobi/CoordinateTransfer.lean ======
section



open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

open Set Function Manifold Bundle
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace Variation

open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E']
  [NeZero (Module.finrank ℝ E')]
variable {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [I'.Boundaryless]
variable {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] [T2Space M'] [SigmaCompactSpace M']

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)]
  [SigmaCompactSpace M]
  [NeZero (Module.finrank ℝ E')]
  [SigmaCompactSpace M'] in
theorem jacobi_coord_xfer
    {n : WithTop ℕ∞} (hn : 1 ≤ n)
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (g' : SmoothRiemannianMetric I' M') (γ' : ℝ → M') {b : ℝ}
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (F : ι → ∀ s : ℝ, TangentSpace I (γ s))
    (F' : ι → ∀ s : ℝ, TangentSpace I' (γ' s))
    (Y : ∀ s : ℝ, TangentSpace I (γ s))
    (Y' : ∀ s : ℝ, TangentSpace I' (γ' s))
    {C : ℝ} (hC : 0 ≤ C)
    (hγ : ∀ t ∈ Icc (0 : ℝ) b, ContMDiffAt 𝓘(ℝ, ℝ) I n γ t)
    (hγ' : ∀ t ∈ Icc (0 : ℝ) b, ContMDiffAt 𝓘(ℝ, ℝ) I' n γ' t)
    (hFdiff : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ (chartRepAt (I := I) γ (F i) t) t)
    (hFdiff' : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ (chartRepAt (I := I') γ' (F' i) t) t)
    (hFpar : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      covDerivAlong (I := I) g γ (F i) t = 0)
    (hFpar' : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      covDerivAlong (I := I') g' γ' (F' i) t = 0)
    (hON : ∀ t ∈ Icc (0 : ℝ) b, ∀ i j,
      g.inner (γ t) (F i t) (F j t) = if i = j then (1 : ℝ) else 0)
    (hON' : ∀ t ∈ Icc (0 : ℝ) b, ∀ i j,
      g'.inner (γ' t) (F' i t) (F' j t) = if i = j then (1 : ℝ) else 0)
    (hcard : ∀ t ∈ Icc (0 : ℝ) b,
      Fintype.card ι = Module.finrank ℝ (TangentSpace I (γ t)))
    (hcard' : ∀ t ∈ Icc (0 : ℝ) b,
      Fintype.card ι = Module.finrank ℝ (TangentSpace I' (γ' t)))
    (hYdiff : ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ (chartRepAt (I := I) γ Y t) t)
    (hYdiff' : ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ (chartRepAt (I := I') γ' Y' t) t)
    (hDYdiff : ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ (chartRepAt (I := I) γ
        (fun s : ℝ => covDerivAlong (I := I) g γ Y s) t) t)
    (hDYdiff' : ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ (chartRepAt (I := I') γ'
        (fun s : ℝ => covDerivAlong (I := I') g' γ' Y' s) t) t)
    (hJ : ∀ t ∈ Icc (0 : ℝ) b, IsJacobiAt (I := I) g γ Y t)
    (hJ' : ∀ t ∈ Icc (0 : ℝ) b, IsJacobiAt (I := I') g' γ' Y' t)
    (hmatch : ∀ t ∈ Icc (0 : ℝ) b, ∀ i j,
      g.inner (γ t) (F i t)
          ((DifferentialGeometry.Geometry.Curvature.riemannOp
              (DifferentialGeometry.Geometry.Connection.LeviCivita (I := I) g)
              (γ t))
            (F j t) (curveVelocity (I := I) γ t)
            (curveVelocity (I := I) γ t))
        =
      g'.inner (γ' t) (F' i t)
          ((DifferentialGeometry.Geometry.Curvature.riemannOp
              (DifferentialGeometry.Geometry.Connection.LeviCivita (I := I') g')
              (γ' t))
            (F' j t) (curveVelocity (I := I') γ' t)
            (curveVelocity (I := I') γ' t)))
    (hCbound : ∀ t ∈ Icc (0 : ℝ) b, ∀ i j,
      |g.inner (γ t) (F i t)
        ((DifferentialGeometry.Geometry.Curvature.riemannOp
            (DifferentialGeometry.Geometry.Connection.LeviCivita (I := I) g)
            (γ t))
          (F j t) (curveVelocity (I := I) γ t)
          (curveVelocity (I := I) γ t))| ≤ C)
    (h0 : ∀ i,
      g.inner (γ 0) (F i 0) (Y 0) = g'.inner (γ' 0) (F' i 0) (Y' 0))
    (h0' : ∀ i,
      g.inner (γ 0) (F i 0) (covDerivAlong (I := I) g γ Y 0) =
        g'.inner (γ' 0) (F' i 0) (covDerivAlong (I := I') g' γ' Y' 0)) :
    ∀ t ∈ Icc (0 : ℝ) b, ∀ i,
      g.inner (γ t) (F i t) (Y t) = g'.inner (γ' t) (F' i t) (Y' t) := by
  classical
  have hzero := DifferentialGeometry.Analysis.ODE.ode2_pi_zero
    (y := fun t i =>
      g.inner (γ t) (F i t) (Y t) - g'.inner (γ' t) (F' i t) (Y' t))
    (v := fun t i =>
      g.inner (γ t) (F i t) (covDerivAlong (I := I) g γ Y t) -
        g'.inner (γ' t) (F' i t) (covDerivAlong (I := I') g' γ' Y' t))
    (w := fun t i =>
      (- g.inner (γ t) (F i t)
          ((DifferentialGeometry.Geometry.Curvature.riemannOp
              (DifferentialGeometry.Geometry.Connection.LeviCivita
                (I := I) g) (γ t))
            (Y t) (curveVelocity (I := I) γ t) (curveVelocity (I := I) γ t)))
        - (- g'.inner (γ' t) (F' i t)
            ((DifferentialGeometry.Geometry.Curvature.riemannOp
                (DifferentialGeometry.Geometry.Connection.LeviCivita
                  (I := I') g') (γ' t))
              (Y' t) (curveVelocity (I := I') γ' t)
              (curveVelocity (I := I') γ' t))))
    (b := b) (C := C) hC
    (fun i => fun t ht =>
      (((parInner_deriv (I := I) hn g γ (F i) Y t (hγ t ht) (hFdiff i t ht)
          (hYdiff t ht) (hFpar i t ht)).sub
        (parInner_deriv (I := I') hn g' γ' (F' i) Y' t (hγ' t ht)
          (hFdiff' i t ht) (hYdiff' t ht) (hFpar' i t ht))).continuousAt).continuousWithinAt)
    (fun i => fun t ht =>
      (((parInner_d2 (I := I) hn g γ (F i) Y t (hγ t ht) (hFdiff i t ht)
          (hDYdiff t ht) (hFpar i t ht) (hJ t ht)).sub
        (parInner_d2 (I := I') hn g' γ' (F' i) Y' t (hγ' t ht)
          (hFdiff' i t ht) (hDYdiff' t ht) (hFpar' i t ht)
          (hJ' t ht))).continuousAt).continuousWithinAt)
    (fun t ht i => by
      have hIcc : t ∈ Icc (0 : ℝ) b := ⟨ht.1, le_of_lt ht.2⟩
      exact ((parInner_deriv (I := I) hn g γ (F i) Y t (hγ t hIcc)
          (hFdiff i t hIcc) (hYdiff t hIcc) (hFpar i t hIcc)).sub
        (parInner_deriv (I := I') hn g' γ' (F' i) Y' t (hγ' t hIcc)
          (hFdiff' i t hIcc) (hYdiff' t hIcc)
          (hFpar' i t hIcc))).hasDerivWithinAt)
    (fun t ht i => by
      have hIcc : t ∈ Icc (0 : ℝ) b := ⟨ht.1, le_of_lt ht.2⟩
      exact ((parInner_d2 (I := I) hn g γ (F i) Y t (hγ t hIcc)
          (hFdiff i t hIcc) (hDYdiff t hIcc) (hFpar i t hIcc)
          (hJ t hIcc)).sub
        (parInner_d2 (I := I') hn g' γ' (F' i) Y' t (hγ' t hIcc)
          (hFdiff' i t hIcc) (hDYdiff' t hIcc) (hFpar' i t hIcc)
          (hJ' t hIcc))).hasDerivWithinAt)
    (fun t ht i => by
      have hIcc : t ∈ Icc (0 : ℝ) b := ⟨ht.1, le_of_lt ht.2⟩
      have hexp := parInner_curv_expand (I := I) g γ t F Y
        (hON t hIcc) (hcard t hIcc) i
      have hexp' := parInner_curv_expand (I := I') g' γ' t F' Y'
        (hON' t hIcc) (hcard' t hIcc) i
      have hw :
          (- g.inner (γ t) (F i t)
              ((DifferentialGeometry.Geometry.Curvature.riemannOp
                  (DifferentialGeometry.Geometry.Connection.LeviCivita
                    (I := I) g) (γ t))
                (Y t) (curveVelocity (I := I) γ t)
                (curveVelocity (I := I) γ t)))
            - (- g'.inner (γ' t) (F' i t)
                ((DifferentialGeometry.Geometry.Curvature.riemannOp
                    (DifferentialGeometry.Geometry.Connection.LeviCivita
                      (I := I') g') (γ' t))
                  (Y' t) (curveVelocity (I := I') γ' t)
                  (curveVelocity (I := I') γ' t)))
          = ∑ j, (g'.inner (γ' t) (F' j t) (Y' t) -
                  g.inner (γ t) (F j t) (Y t)) *
              g.inner (γ t) (F i t)
                ((DifferentialGeometry.Geometry.Curvature.riemannOp
                    (DifferentialGeometry.Geometry.Connection.LeviCivita
                      (I := I) g) (γ t))
                  (F j t) (curveVelocity (I := I) γ t)
                  (curveVelocity (I := I) γ t)) := by
        rw [neg_sub_neg, hexp, hexp', ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← hmatch t hIcc i j]
        ring
      rw [hw]
      calc
        |∑ j, (g'.inner (γ' t) (F' j t) (Y' t) -
                  g.inner (γ t) (F j t) (Y t)) *
              g.inner (γ t) (F i t)
                ((DifferentialGeometry.Geometry.Curvature.riemannOp
                    (DifferentialGeometry.Geometry.Connection.LeviCivita
                      (I := I) g) (γ t))
                  (F j t) (curveVelocity (I := I) γ t)
                  (curveVelocity (I := I) γ t))|
            ≤ ∑ j, |(g'.inner (γ' t) (F' j t) (Y' t) -
                    g.inner (γ t) (F j t) (Y t)) *
                g.inner (γ t) (F i t)
                  ((DifferentialGeometry.Geometry.Curvature.riemannOp
                      (DifferentialGeometry.Geometry.Connection.LeviCivita
                        (I := I) g) (γ t))
                    (F j t) (curveVelocity (I := I) γ t)
                    (curveVelocity (I := I) γ t))| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, |g'.inner (γ' t) (F' j t) (Y' t) -
                g.inner (γ t) (F j t) (Y t)| * C := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (hCbound t hIcc i j) (abs_nonneg _)
        _ = C * ∑ j, |g.inner (γ t) (F j t) (Y t) -
                g'.inner (γ' t) (F' j t) (Y' t)| := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [abs_sub_comm]
              ring)
    (fun i => by rw [h0 i, sub_self])
    (fun i => by rw [h0' i, sub_self])
  intro t ht i
  exact sub_eq_zero.mp (hzero t ht i)

end Variation
end Riemannian
end Geometry
end DifferentialGeometry
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Variation/Jacobi/CoordinateTransfer.lean ======

-- ====== begin DifferentialGeometry/Geometry/Exponential/Cartan/Norm.lean ======
section


open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

open Set Function Manifold Bundle
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace Exponential

open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Variation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [CompleteSpace E]

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]

variable {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
  [I'.Boundaryless]
variable {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] [T2Space M'] [SigmaCompactSpace M']
  [T2Space (TangentBundle I' M')]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [ConnectedSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

variable
  [RiemannianBundle (fun x : M' ↦ TangentSpace I' x)]
  [PseudoEMetricSpace M'] [IsRiemannianManifold I' M'] [CompleteSpace M']
  [ConnectedSpace M']
  [IsContinuousRiemannianBundle E (fun x : M' ↦ TangentSpace I' x)]

omit [T2Space (TangentBundle I M)]
    [T2Space (TangentBundle I' M')] [ConnectedSpace M] [ConnectedSpace M'] in
theorem expDiff_sq_xfer
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (g' : SmoothRiemannianMetric I' M')
    (hEnorm' : ∀ (x : M') (v : TangentSpace I' x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g'.inner x v v)))
    (p : M) (p' : M') (u w : E)
    (i : E ≃L[ℝ] E)
    (hi : ∀ a b : E, g'.inner p' (i a) (i b) = g.inner p a b)
    (hR : ∀ (x : M) (X Y Z : TangentSpace I x),
      (DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.LeviCivita (I := I) g) x)
        X Y Z =
          g.inner x Y Z • X - g.inner x X Z • Y)
    (hR' : ∀ (x : M') (X Y Z : TangentSpace I' x),
      (DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.LeviCivita (I := I') g') x)
        X Y Z =
          g'.inner x Y Z • X - g'.inner x X Z • Y) :
    g'.inner
        (expMapIntrinsic (I := I') g' hEnorm' p'
          (show TangentSpace I' p' from i u))
        (mfderiv 𝓘(ℝ, E) I'
          (fun v : E => expMapIntrinsic (I := I') g' hEnorm' p'
            (show TangentSpace I' p' from v))
          (i u) (i w))
        (mfderiv 𝓘(ℝ, E) I'
          (fun v : E => expMapIntrinsic (I := I') g' hEnorm' p'
            (show TangentSpace I' p' from v))
          (i u) (i w))
      =
    g.inner
        (expMapIntrinsic (I := I) g hEnorm p
          (show TangentSpace I p from u))
        (mfderiv 𝓘(ℝ, E) I
          (fun v : E => expMapIntrinsic (I := I) g hEnorm p
            (show TangentSpace I p from v))
          u w)
        (mfderiv 𝓘(ℝ, E) I
          (fun v : E => expMapIntrinsic (I := I) g hEnorm p
            (show TangentSpace I p from v))
          u w) := by
  classical
  let _ : Nonempty (Fin (Module.finrank ℝ (TangentSpace I p))) :=
    ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E))⟩⟩
  let Fvar : ℝ → ℝ → M := fun s =>
    intrinsicGeodesic (I := I) g hEnorm p
      (show TangentSpace I p from u + s • w)
  let Fvar' : ℝ → ℝ → M' := fun s =>
    intrinsicGeodesic (I := I') g' hEnorm' p'
      (show TangentSpace I' p' from i u + s • i w)
  let γ : ℝ → M :=
    intrinsicGeodesic (I := I) g hEnorm p
      (show TangentSpace I p from u)
  let γ' : ℝ → M' :=
    intrinsicGeodesic (I := I') g' hEnorm' p'
      (show TangentSpace I' p' from i u)
  let Y : ∀ t : ℝ, TangentSpace I (γ t) := fun t =>
    mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => Fvar s t) 0 (1 : ℝ)
  let Y' : ∀ t : ℝ, TangentSpace I' (γ' t) := fun t =>
    mfderiv 𝓘(ℝ, ℝ) I' (fun s : ℝ => Fvar' s t) 0 (1 : ℝ)
  let V : ∀ t : ℝ, TangentSpace I (γ t) := fun t =>
    mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)
  let V' : ∀ t : ℝ, TangentSpace I' (γ' t) := fun t =>
    mfderiv 𝓘(ℝ, ℝ) I' γ' t (1 : ℝ)
  have hFvar : IsSmoothVariation (I := I) Fvar := by
    change ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I (8 : ℕ)
      (fun q : ℝ × ℝ => Fvar q.1 q.2)
    exact (intrinsicVar_smooth (I := I) g hEnorm p u w).of_le
      ENat.LEInfty.out
  have hFvar' : IsSmoothVariation (I := I') Fvar' := by
    change ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I' (8 : ℕ)
      (fun q : ℝ × ℝ => Fvar' q.1 q.2)
    exact (intrinsicVar_smooth (I := I') g' hEnorm' p' (i u) (i w)).of_le
      ENat.LEInfty.out
  have hcentral : Fvar 0 = γ := by
    funext t
    simp only [Fvar, γ, zero_smul, add_zero]
  have hcentral' : Fvar' 0 = γ' := by
    funext t
    simp only [Fvar', γ', zero_smul, add_zero]
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I (8 : ℕ) γ := by
    have hincl : ContMDiff 𝓘(ℝ, ℝ)
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (8 : ℕ)
        (fun t : ℝ => ((0 : ℝ), t)) :=
      contMDiff_const.prodMk contMDiff_id
    have hs := (hFvar : ContMDiff _ _ _ _).comp hincl
    change ContMDiff 𝓘(ℝ, ℝ) I (8 : ℕ) (Fvar 0) at hs
    rw [hcentral] at hs
    exact hs
  have hγ' : ContMDiff 𝓘(ℝ, ℝ) I' (8 : ℕ) γ' := by
    have hincl : ContMDiff 𝓘(ℝ, ℝ)
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (8 : ℕ)
        (fun t : ℝ => ((0 : ℝ), t)) :=
      contMDiff_const.prodMk contMDiff_id
    have hs := (hFvar' : ContMDiff _ _ _ _).comp hincl
    change ContMDiff 𝓘(ℝ, ℝ) I' (8 : ℕ) (Fvar' 0) at hs
    rw [hcentral'] at hs
    exact hs
  have hγ0 : γ 0 = p := by
    simpa only [γ] using
      intrinsicGeodesic_zero (I := I) g hEnorm p
        (show TangentSpace I p from u)
  have hγ0' : γ' 0 = p' := by
    simpa only [γ'] using
      intrinsicGeodesic_zero (I := I') g' hEnorm' p'
        (show TangentSpace I' p' from i u)
  obtain ⟨basis, hbasis⟩ :=
    DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis
      (I := I) g p
  have hseed : ∀ a b,
      g.inner (γ 0) (basis a) (basis b) =
        if a = b then (1 : ℝ) else 0 := by
    intro a b
    rw [hγ0]
    exact hbasis a b
  have hseed' : ∀ a b,
      g'.inner (γ' 0) (i (basis a)) (i (basis b)) =
        if a = b then (1 : ℝ) else 0 := by
    intro a b
    rw [hγ0']
    with_unfolding_all
      exact (hi (basis a) (basis b)).trans (hbasis a b)
  have hγ2 : ContMDiff 𝓘(ℝ, ℝ) I (2 : ℕ∞) γ :=
    hγ.of_le (by norm_num)
  have hγ2' : ContMDiff 𝓘(ℝ, ℝ) I' (2 : ℕ∞) γ' :=
    hγ'.of_le (by norm_num)
  obtain ⟨frame, hframe0, hframeDiff, hframePar, hframeON⟩ :=
    exists_parallel_frame (I := I) g γ (N := 2) (by norm_num) hγ2
      (by norm_num : (0 : ℝ) < 1) basis hseed
  obtain ⟨frame', hframe0', hframeDiff', hframePar', hframeON'⟩ :=
    exists_parallel_frame (I := I') g' γ' (N := 2) (by norm_num) hγ2'
      (by norm_num : (0 : ℝ) < 1) (fun a => i (basis a)) hseed'
  have hVdiff : ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (chartRepAt (I := I) γ V t) t := by
    intro t _ht
    have h :=
      velocityField_chartRep_differentiableAt (I := I) Fvar hFvar t
    rw [hcentral] at h
    simpa only [V] using h
  have hVdiff' : ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (chartRepAt (I := I') γ' V' t) t := by
    intro t _ht
    have h :=
      velocityField_chartRep_differentiableAt (I := I') Fvar' hFvar' t
    rw [hcentral'] at h
    simpa only [V'] using h
  have hVpar : ∀ t ∈ Icc (0 : ℝ) 1,
      covDerivAlong (I := I) g γ V t = 0 := by
    intro t _ht
    apply covDerivAlong_velocity_eq_zero_of_hasGeodesicEquationAt_C2
      (I := I) g γ t
      (hγ.contMDiffAt.of_le (by norm_num))
    simpa only [γ] using
      intrinsicGeodesic_isGeodesic (I := I) g hEnorm p
        (show TangentSpace I p from u) t
  have hVpar' : ∀ t ∈ Icc (0 : ℝ) 1,
      covDerivAlong (I := I') g' γ' V' t = 0 := by
    intro t _ht
    apply covDerivAlong_velocity_eq_zero_of_hasGeodesicEquationAt_C2
      (I := I') g' γ' t
      (hγ'.contMDiffAt.of_le (by norm_num))
    simpa only [γ'] using
      intrinsicGeodesic_isGeodesic (I := I') g' hEnorm' p'
        (show TangentSpace I' p' from i u) t
  have hV0 : (V 0 : E) = u := by
    simpa only [V, γ] using
      intrinsicGeodesic_mfderiv_zero (I := I) g hEnorm p
        (show TangentSpace I p from u)
  have hV0' : (V' 0 : E) = i u := by
    simpa only [V', γ'] using
      intrinsicGeodesic_mfderiv_zero (I := I') g' hEnorm' p'
        (show TangentSpace I' p' from i u)
  have hvelCoord : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a,
      g.inner (γ t) (frame a t) (V t) = g.inner p (basis a) u := by
    intro t ht a
    have hconst :=
      parallel_transport_preserves_inner_product (I := I) g γ
        (N := 2) (by norm_num) hγ2
        (frame a) V (hframeDiff a) hVdiff (hframePar a) hVpar t ht
    rw [hframe0 a, hγ0] at hconst
    simpa only [hV0] using hconst
  have hvelCoord' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a,
      g'.inner (γ' t) (frame' a t) (V' t) =
        g.inner p (basis a) u := by
    intro t ht a
    have hconst :=
      parallel_transport_preserves_inner_product (I := I') g' γ'
        (N := 2) (by norm_num) hγ2'
        (frame' a) V' (hframeDiff' a) hVdiff' (hframePar' a) hVpar' t ht
    rw [hframe0' a, hγ0'] at hconst
    rw [show V' 0 = i u from hV0'] at hconst
    exact hconst.trans (hi (basis a) u)
  have hspeed : ∀ t : ℝ,
      g.inner (γ t) (V t) (V t) = g.inner p u u := by
    intro t
    change g.inner
        (intrinsicGeodesic (I := I) g hEnorm p
          (show TangentSpace I p from u) t)
        (mfderiv 𝓘(ℝ, ℝ) I
          (intrinsicGeodesic (I := I) g hEnorm p
            (show TangentSpace I p from u)) t (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) I
          (intrinsicGeodesic (I := I) g hEnorm p
            (show TangentSpace I p from u)) t (1 : ℝ)) =
      g.inner p (show TangentSpace I p from u)
        (show TangentSpace I p from u)
    exact intrinsicGeodesic_speedSq_eq (I := I) g hEnorm p
      (show TangentSpace I p from u) t
  have hspeed' : ∀ t : ℝ,
      g'.inner (γ' t) (V' t) (V' t) = g.inner p u u := by
    intro t
    have hs :=
      intrinsicGeodesic_speedSq_eq (I := I') g' hEnorm' p'
        (show TangentSpace I' p' from i u) t
    change g'.inner
        (intrinsicGeodesic (I := I') g' hEnorm' p'
          (show TangentSpace I' p' from i u) t)
        (mfderiv 𝓘(ℝ, ℝ) I'
          (intrinsicGeodesic (I := I') g' hEnorm' p'
            (show TangentSpace I' p' from i u)) t (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) I'
          (intrinsicGeodesic (I := I') g' hEnorm' p'
            (show TangentSpace I' p' from i u)) t (1 : ℝ)) =
      g.inner p (show TangentSpace I p from u)
        (show TangentSpace I p from u)
    exact hs.trans (hi u u)
  let a0 : Fin (Module.finrank ℝ (TangentSpace I p)) →
      Fin (Module.finrank ℝ (TangentSpace I p)) → ℝ := fun a b =>
    g.inner p u u * (if a = b then 1 else 0) -
      g.inner p (basis b) u * g.inner p (basis a) u
  have hcoef : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a b,
      g.inner (γ t) (frame a t)
          ((DifferentialGeometry.Geometry.Curvature.riemannOp
              (DifferentialGeometry.Geometry.Connection.LeviCivita (I := I) g)
              (γ t))
            (frame b t) (V t) (V t))
        = a0 a b := by
    intro t ht a b
    rw [hR]
    simp only [map_sub, map_smul, smul_eq_mul]
    rw [hspeed t, hframeON t ht a b, hvelCoord t ht b, hvelCoord t ht a]
  have hcoef' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a b,
      g'.inner (γ' t) (frame' a t)
          ((DifferentialGeometry.Geometry.Curvature.riemannOp
              (DifferentialGeometry.Geometry.Connection.LeviCivita (I := I') g')
              (γ' t))
            (frame' b t) (V' t) (V' t))
        = a0 a b := by
    intro t ht a b
    rw [hR']
    simp only [map_sub, map_smul, smul_eq_mul]
    rw [hspeed' t, hframeON' t ht a b, hvelCoord' t ht b, hvelCoord' t ht a]
  let C : ℝ := ∑ a, ∑ b, |a0 a b|
  have hC : 0 ≤ C :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hCbound : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a b,
      |g.inner (γ t) (frame a t)
        ((DifferentialGeometry.Geometry.Curvature.riemannOp
            (DifferentialGeometry.Geometry.Connection.LeviCivita (I := I) g)
            (γ t))
          (frame b t) (V t) (V t))| ≤ C := by
    intro t ht a b
    rw [hcoef t ht a b]
    calc
      |a0 a b| ≤ ∑ b', |a0 a b'| :=
        Finset.single_le_sum
          (s := Finset.univ)
          (f := fun b' => |a0 a b'|)
          (fun b' _ => abs_nonneg (a0 a b'))
          (Finset.mem_univ b)
      _ ≤ ∑ a', ∑ b', |a0 a' b'| :=
        Finset.single_le_sum
          (s := Finset.univ)
          (f := fun a' => ∑ b', |a0 a' b'|)
          (fun a' _ => Finset.sum_nonneg fun b' _ => abs_nonneg (a0 a' b'))
          (Finset.mem_univ a)
      _ = C := rfl
  have hYdiff : ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (chartRepAt (I := I) γ Y t) t := by
    intro t _ht
    have h :=
      variationField_chartRep_differentiableAt (I := I) Fvar hFvar t
    rw [hcentral] at h
    change DifferentiableAt ℝ (chartRepAt (I := I) γ Y t) t at h
    exact h
  have hYdiff' : ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (chartRepAt (I := I') γ' Y' t) t := by
    intro t _ht
    have h :=
      variationField_chartRep_differentiableAt (I := I') Fvar' hFvar' t
    rw [hcentral'] at h
    change DifferentiableAt ℝ (chartRepAt (I := I') γ' Y' t) t at h
    exact h
  have hDYdiff : ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (chartRepAt (I := I) γ
        (fun s => covDerivAlong (I := I) g γ Y s) t) t := by
    intro t _ht
    have h := variationField_covDeriv_chartRep_differentiableAt
      (I := I) g Fvar hFvar t
    rw [hcentral] at h
    change DifferentiableAt ℝ (chartRepAt (I := I) γ
      (fun s => covDerivAlong (I := I) g γ Y s) t) t at h
    exact h
  have hDYdiff' : ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (chartRepAt (I := I') γ'
        (fun s => covDerivAlong (I := I') g' γ' Y' s) t) t := by
    intro t _ht
    have h := variationField_covDeriv_chartRep_differentiableAt
      (I := I') g' Fvar' hFvar' t
    rw [hcentral'] at h
    change DifferentiableAt ℝ (chartRepAt (I := I') γ'
      (fun s => covDerivAlong (I := I') g' γ' Y' s) t) t at h
    exact h
  have hJ : ∀ t ∈ Icc (0 : ℝ) 1, IsJacobiAt (I := I) g γ Y t := by
    intro t _ht
    simpa only [γ, Y, Fvar, zero_smul, add_zero] using
      intrinsic_jacobi (I := I) g hEnorm p u w t
  have hJ' : ∀ t ∈ Icc (0 : ℝ) 1, IsJacobiAt (I := I') g' γ' Y' t := by
    intro t _ht
    simpa only [γ', Y', Fvar', zero_smul, add_zero] using
      intrinsic_jacobi (I := I') g' hEnorm' p' (i u) (i w) t
  have hY0 : Y 0 = 0 := by
    have hconst : (fun s : ℝ => Fvar s 0) = fun _ : ℝ => p := by
      funext s
      exact intrinsicGeodesic_zero (I := I) g hEnorm p
        (show TangentSpace I p from u + s • w)
    simp only [Y]
    rw [hconst, mfderiv_const]
    rfl
  have hY0' : Y' 0 = 0 := by
    have hconst : (fun s : ℝ => Fvar' s 0) = fun _ : ℝ => p' := by
      funext s
      exact intrinsicGeodesic_zero (I := I') g' hEnorm' p'
        (show TangentSpace I' p' from i u + s • i w)
    simp only [Y']
    rw [hconst, mfderiv_const]
    rfl
  have hD0 : (covDerivAlong (I := I) g γ Y 0 : E) = w := by
    simpa only [γ, Y, Fvar, zero_smul, add_zero] using
      intrinsic_jacobi_d0 (I := I) g hEnorm p u w
  have hD0' : (covDerivAlong (I := I') g' γ' Y' 0 : E) = i w := by
    simpa only [γ', Y', Fvar', zero_smul, add_zero] using
      intrinsic_jacobi_d0 (I := I') g' hEnorm' p' (i u) (i w)
  have hcoord : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a,
      g.inner (γ t) (frame a t) (Y t) =
        g'.inner (γ' t) (frame' a t) (Y' t) := by
    apply jacobi_coord_xfer (I := I) (I' := I') (n := (8 : ℕ))
      (by norm_num) g γ g' γ' frame frame' Y Y' hC
      (fun t _ => hγ.contMDiffAt) (fun t _ => hγ'.contMDiffAt)
      hframeDiff hframeDiff' hframePar hframePar' hframeON hframeON'
      (fun _ _ => by rw [Fintype.card_fin]; rfl)
      (fun _ _ => by rw [Fintype.card_fin]; rfl)
      hYdiff hYdiff' hDYdiff hDYdiff' hJ hJ'
      (fun t ht a b => (hcoef t ht a b).trans (hcoef' t ht a b).symm)
      hCbound
    · intro a
      rw [hY0, hY0']
      simp
    · intro a
      rw [show covDerivAlong (I := I) g γ Y 0 = w from hD0,
        show covDerivAlong (I := I') g' γ' Y' 0 = i w from hD0',
        hframe0 a, hframe0' a, hγ0, hγ0']
      with_unfolding_all
        exact (hi (basis a) w).symm
  have hnormY :
      g'.inner (γ' 1) (Y' 1) (Y' 1) =
        g.inner (γ 1) (Y 1) (Y 1) := by
    rw [inner_self_eq_sum_sq (I := I') g' (γ' 1)
        (by rw [Fintype.card_fin]; rfl)
        (fun a => frame' a 1) (hframeON' 1 (by norm_num)),
      inner_self_eq_sum_sq (I := I) g (γ 1)
        (by rw [Fintype.card_fin]; rfl)
        (fun a => frame a 1) (hframeON 1 (by norm_num))]
    exact Finset.sum_congr rfl fun a _ => by
      rw [hcoord 1 (by norm_num) a]
  have hYone := intrinsic_jacobi_one (I := I) g hEnorm p u w
  have hYone' :=
    intrinsic_jacobi_one (I := I') g' hEnorm' p' (i u) (i w)
  dsimp only [Y, Y', Fvar, Fvar'] at hnormY
  rw [hYone, hYone'] at hnormY
  dsimp only [γ, γ', expMapIntrinsic] at hnormY
  exact hnormY

end Exponential
end Riemannian
end Geometry
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Exponential/Cartan/Norm.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/Sphere/Polar/PuncturedCartan.lean ======
section



open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

open Bundle Filter Function Manifold Metric Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry
namespace Geometry

open Riemannian.Exponential

variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  [FiniteDimensional ℝ A]
variable {n : ℕ} [Fact (Module.finrank ℝ A = n + 1)] [NeZero n]

private instance sphereModel_neZero :
    NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := by
  rw [finrank_euclideanSpace_fin]
  infer_instance

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable
  [RiemannianBundle
    (fun x : sphere (0 : A) 1 => TangentSpace (𝓡 n) x)]
  [PseudoEMetricSpace (sphere (0 : A) 1)]
  [@CompleteSpace (sphere (0 : A) 1)
    (@PseudoEMetricSpace.toUniformSpace _ ‹PseudoEMetricSpace (sphere (0 : A) 1)›)]
  [IsRiemannianManifold (𝓡 n) (sphere (0 : A) 1)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun x : sphere (0 : A) 1 => TangentSpace (𝓡 n) x)]

variable {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} [J.Boundaryless]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold J ∞ N] [T2Space N] [SigmaCompactSpace N]
  [T2Space (TangentBundle J N)]

variable [RiemannianBundle (fun x : N => TangentSpace J x)]
  [PseudoEMetricSpace N] [IsRiemannianManifold J N] [CompleteSpace N]
  [ConnectedSpace N]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun x : N => TangentSpace J x)]

def punctCartan
    (g : SmoothRiemannianMetric J N)
    (hEnorm : DifferentialGeometry.Geometry.Riemannian.IsMetricNorm (I := J) (M := N) g)
    (p' : N) (i : EuclideanSpace ℝ (Fin n) ≃L[ℝ]
      EuclideanSpace ℝ (Fin n))
    (p x : sphere (0 : A) 1) : N :=
  expMapIntrinsic (I := J) g hEnorm p'
    (show TangentSpace J p' from i (roundLog (n := n) p x))

omit [FiniteDimensional ℝ A]
  [RiemannianBundle (fun x : sphere (0 : A) 1 => TangentSpace (𝓡 n) x)]
  [PseudoEMetricSpace (sphere (0 : A) 1)]
  [@CompleteSpace (sphere (0 : A) 1)
    (@PseudoEMetricSpace.toUniformSpace _ ‹PseudoEMetricSpace (sphere (0 : A) 1)›)]
  [IsRiemannianManifold (𝓡 n) (sphere (0 : A) 1)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun x : sphere (0 : A) 1 => TangentSpace (𝓡 n) x)]
  [T2Space (TangentBundle J N)] [ConnectedSpace N] in
@[simp] theorem punctCartan_self
    (g : SmoothRiemannianMetric J N)
    (hEnorm : DifferentialGeometry.Geometry.Riemannian.IsMetricNorm (I := J) (M := N) g)
    (p' : N) (i : EuclideanSpace ℝ (Fin n) ≃L[ℝ]
      EuclideanSpace ℝ (Fin n))
    (p : sphere (0 : A) 1) :
    punctCartan g hEnorm p' i p p = p' := by
  simp only [punctCartan, roundLog_self, map_zero]
  exact expMapIntrinsic_zero (I := J) g hEnorm p'

omit [T2Space (TangentBundle J N)] [ConnectedSpace N] in
theorem punctCartan_smooth
    (hRound : ∀ (x : sphere (0 : A) 1) (w : TangentSpace (𝓡 n) x),
      ‖w‖ₑ = ENNReal.ofReal
        (Real.sqrt ((roundMetric (E := A) (n := n)).inner x w w)))
    (g : SmoothRiemannianMetric J N)
    (hEnorm : DifferentialGeometry.Geometry.Riemannian.IsMetricNorm (I := J) (M := N) g)
    (p' : N) (i : EuclideanSpace ℝ (Fin n) ≃L[ℝ]
      EuclideanSpace ℝ (Fin n))
    (p : sphere (0 : A) 1) :
    ContMDiffOn (𝓡 n) J ∞
      (punctCartan g hEnorm p' i p) {x | x ≠ -p} := by
  have hlog :
      ContMDiffOn (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
        (roundLog (n := n) p) {x | x ≠ -p} :=
    roundLog_smooth hRound p
  have hi :
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
        (fun u : EuclideanSpace ℝ (Fin n) => i u) :=
    i.contDiff.contMDiff
  have hmid :
      ContMDiffOn (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
        ((fun u : EuclideanSpace ℝ (Fin n) => i u) ∘
          roundLog (n := n) p) {x | x ≠ -p} :=
    hi.comp_contMDiffOn hlog
  have hexp :
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) J ∞
        (fun u : EuclideanSpace ℝ (Fin n) =>
          expMapIntrinsic (I := J) g hEnorm p'
            (show TangentSpace J p' from u)) :=
    intrinsicFiber_smooth (I := J) g hEnorm p'
  change ContMDiffOn (𝓡 n) J ∞
    ((fun u : EuclideanSpace ℝ (Fin n) =>
        expMapIntrinsic (I := J) g hEnorm p'
          (show TangentSpace J p' from u)) ∘
      (fun u : EuclideanSpace ℝ (Fin n) => i u) ∘
        roundLog (n := n) p) {x | x ≠ -p}
  exact hexp.comp_contMDiffOn hmid

omit [T2Space (TangentBundle J N)] [ConnectedSpace N] in
theorem punctCartan_mfd
    (hRound : ∀ (x : sphere (0 : A) 1) (w : TangentSpace (𝓡 n) x),
      ‖w‖ₑ = ENNReal.ofReal
        (Real.sqrt ((roundMetric (E := A) (n := n)).inner x w w)))
    (g : SmoothRiemannianMetric J N)
    (hEnorm : DifferentialGeometry.Geometry.Riemannian.IsMetricNorm (I := J) (M := N) g)
    (p' : N) (i : EuclideanSpace ℝ (Fin n) ≃L[ℝ]
      EuclideanSpace ℝ (Fin n))
    (p : sphere (0 : A) 1) :
    mfderiv (𝓡 n) J (punctCartan g hEnorm p' i p) p =
      (i : EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n)) := by
  let logf : sphere (0 : A) 1 → EuclideanSpace ℝ (Fin n) :=
    roundLog (n := n) p
  let midf : sphere (0 : A) 1 → EuclideanSpace ℝ (Fin n) :=
    fun x => i (logf x)
  let expf : EuclideanSpace ℝ (Fin n) → N := fun u =>
    expMapIntrinsic (I := J) g hEnorm p'
      (show TangentSpace J p' from u)
  have hmidEq : midf = (fun u : EuclideanSpace ℝ (Fin n) => i u) ∘ logf := rfl
  have hpunctEq : punctCartan g hEnorm p' i p = expf ∘ midf := rfl
  have hpneg : p ≠ -p := ne_neg_of_mem_unit_sphere ℝ p
  have hUopen : IsOpen {x : sphere (0 : A) 1 | x ≠ -p} := by
    change IsOpen (({-p} : Set (sphere (0 : A) 1))ᶜ)
    exact isOpen_compl_singleton
  have hlog :
      MDifferentiableAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) logf p :=
    ((roundLog_smooth hRound p).contMDiffAt
      (hUopen.mem_nhds hpneg)).mdifferentiableAt (by simp)
  have hiDiff :
      MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (fun u : EuclideanSpace ℝ (Fin n) => i u) (logf p) :=
    i.mdifferentiableAt
  have hmid :
      MDifferentiableAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) midf p := by
    rw [hmidEq]
    exact hiDiff.comp p hlog
  have hexp :
      MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) J expf (midf p) :=
    (intrinsicFiber_smooth (I := J) g hEnorm p').contMDiffAt.mdifferentiableAt
      (by simp)
  have hmidDeriv :
      mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) midf p =
        (i : EuclideanSpace ℝ (Fin n) →L[ℝ]
          EuclideanSpace ℝ (Fin n)) := by
    rw [hmidEq]
    have hchain :=
      mfderiv_comp
        (I := 𝓡 n) (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
        (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) p hiDiff hlog
    rw [ContinuousLinearEquiv.mfderiv_eq,
      roundLog_mfd_self hRound p] at hchain
    exact hchain
  have hmid0 : midf p = 0 := by
    simp only [midf, logf, roundLog_self, map_zero]
  have hexp0 :
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) J expf 0 =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
    simpa only [expf] using
      mfderiv_expMapIntrinsic_at_zero (I := J) g hEnorm p'
  have hchain :=
    mfderiv_comp
      (I := 𝓡 n) (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
      (I'' := J) p hexp hmid
  rw [hmid0, hexp0, hmidDeriv] at hchain
  rw [hpunctEq]
  apply tangentLinearMapToModel_injective
  rw [hchain]
  rfl

omit [T2Space (TangentBundle J N)]
  [ConnectedSpace N] in
theorem punctCartan_sq
    (hRound : ∀ (x : sphere (0 : A) 1) (w : TangentSpace (𝓡 n) x),
      ‖w‖ₑ = ENNReal.ofReal
        (Real.sqrt ((roundMetric (E := A) (n := n)).inner x w w)))
    (g : SmoothRiemannianMetric J N)
    (hEnorm : DifferentialGeometry.Geometry.Riemannian.IsMetricNorm (I := J) (M := N) g)
    (p : sphere (0 : A) 1) (p' : N)
    (i : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hi : ∀ a b : EuclideanSpace ℝ (Fin n),
      g.inner p' (i a) (i b) =
        (roundMetric (E := A) (n := n)).inner p a b)
    (hR : ∀ (x : N) (X Y Z : TangentSpace J x),
      (DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.LeviCivita (I := J) g) x)
        X Y Z =
          g.inner x Y Z • X - g.inner x X Z • Y)
    {x : sphere (0 : A) 1} (hx : x ≠ -p)
    (Y : TangentSpace (𝓡 n) x) :
    g.inner (punctCartan g hEnorm p' i p x)
        (mfderiv (𝓡 n) J (punctCartan g hEnorm p' i p) x Y)
        (mfderiv (𝓡 n) J (punctCartan g hEnorm p' i p) x Y) =
      (roundMetric (E := A) (n := n)).inner x Y Y := by
  have hfr : 1 < Module.finrank ℝ A := by
    rw [show Module.finrank ℝ A = n + 1 from Fact.out]
    exact Nat.succ_lt_succ (Nat.pos_of_ne_zero (NeZero.ne n))
  let : ConnectedSpace (sphere (0 : A) 1) :=
    { toPreconnectedSpace :=
        Subtype.preconnectedSpace
          (isPreconnected_sphere
            (Module.one_lt_rank_of_one_lt_finrank hfr) (0 : A) 1)
      toNonempty := ⟨p⟩ }
  let logf : sphere (0 : A) 1 → EuclideanSpace ℝ (Fin n) :=
    roundLog (n := n) p
  let midf : sphere (0 : A) 1 → EuclideanSpace ℝ (Fin n) :=
    fun z => i (logf z)
  let expf : EuclideanSpace ℝ (Fin n) → sphere (0 : A) 1 := fun u =>
    expMapIntrinsic (I := 𝓡 n) (roundMetric (E := A) (n := n))
      hRound p (show TangentSpace (𝓡 n) p from u)
  let expf' : EuclideanSpace ℝ (Fin n) → N := fun u =>
    expMapIntrinsic (I := J) g hEnorm p'
      (show TangentSpace J p' from u)
  have hmidEq : midf = (fun z : EuclideanSpace ℝ (Fin n) => i z) ∘ logf := rfl
  have hpunctEq : punctCartan g hEnorm p' i p = expf' ∘ midf := rfl
  let u : EuclideanSpace ℝ (Fin n) := logf x
  let w : EuclideanSpace ℝ (Fin n) :=
    mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) logf x Y
  let U : Set (sphere (0 : A) 1) := {z | z ≠ -p}
  have hUopen : IsOpen U := by
    change IsOpen (({-p} : Set (sphere (0 : A) 1))ᶜ)
    exact isOpen_compl_singleton
  have hxU : x ∈ U := hx
  have hlogInf :
      ContMDiffAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ logf x := by
    exact (roundLog_smooth hRound p).contMDiffAt
      (hUopen.mem_nhds hxU)
  have hlog :
      MDifferentiableAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) logf x :=
    hlogInf.mdifferentiableAt (by simp)
  have hiDiff :
      MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (fun z : EuclideanSpace ℝ (Fin n) => i z) (logf x) :=
    i.mdifferentiableAt
  have hmid :
      MDifferentiableAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) midf x := by
    rw [hmidEq]
    exact hiDiff.comp x hlog
  have hexpInf :
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) J ∞ expf' (midf x) :=
    (intrinsicFiber_smooth (I := J) g hEnorm p').contMDiffAt
  have hexp' :
      MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) J expf' (midf x) :=
    hexpInf.mdifferentiableAt (by simp)
  have hmidDeriv :
      mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) midf x Y =
        i w := by
    rw [hmidEq]
    have hchain :=
      mfderiv_comp_apply
        (I := 𝓡 n) (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
        (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
        (g := fun z : EuclideanSpace ℝ (Fin n) => i z)
        (f := logf) (x := x) hiDiff hlog Y
    rw [ContinuousLinearEquiv.mfderiv_eq] at hchain
    exact hchain
  have hmapDeriv :
      mfderiv (𝓡 n) J (punctCartan g hEnorm p' i p) x Y =
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) J expf'
          (i u) (i w) := by
    rw [hpunctEq]
    have hchain :=
      mfderiv_comp_apply
        (I := 𝓡 n) (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
        (I'' := J) (g := expf') (f := midf) (x := x)
        hexp' hmid Y
    rw [hmidDeriv] at hchain
    exact hchain
  have hexp0Inf :
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) ∞ expf u :=
    (intrinsicFiber_smooth (I := 𝓡 n)
      (roundMetric (E := A) (n := n)) hRound p).contMDiffAt
  have hexp0 :
      MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) expf u :=
    hexp0Inf.mdifferentiableAt (by simp)
  have hident : (expf ∘ logf) =ᶠ[𝓝 x] id := by
    refine eventuallyEq_of_mem (hUopen.mem_nhds hxU) ?_
    intro z hz
    simpa only [expf, logf, Function.comp_apply, id_eq] using
      round_exp_log_ne hRound p z hz
  have hright :
      ((mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n)
          expf u w : TangentSpace (𝓡 n) (expf u)) :
        EuclideanSpace ℝ (Fin n)) = (Y : EuclideanSpace ℝ (Fin n)) := by
    have hchain :=
      mfderiv_comp_apply
        (I := 𝓡 n) (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
        (I'' := 𝓡 n) (g := expf) (f := logf) (x := x)
        hexp0 hlog Y
    rw [hident.mfderiv_eq, mfderiv_id] at hchain
    change _ = (ContinuousLinearMap.id ℝ (TangentSpace (𝓡 n) x)) Y
    exact hchain.symm
  have hbase : expf u = x := by
    simpa only [expf, u, logf] using round_exp_log_ne hRound p x hx
  have htransfer :=
    expDiff_sq_xfer
      (I := 𝓡 n) (I' := J)
      (roundMetric (E := A) (n := n)) hRound g hEnorm p p' u w i hi
      (round_riemann_one (E := A) (n := n)) hR
  have htransfer' :
      g.inner (expf' (i u))
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) J expf' (i u) (i w))
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) J expf' (i u) (i w)) =
        (roundMetric (E := A) (n := n)).inner (expf u)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) expf u w)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) expf u w) := by
    simpa only [expf, expf'] using htransfer
  have hsource :
      (roundMetric (E := A) (n := n)).inner (expf u)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) expf u w)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) expf u w) =
        (roundMetric (E := A) (n := n)).inner x Y Y := by
    rw [hbase] at hright ⊢
    rw [hright]
  rw [hmapDeriv]
  change
    g.inner (expf' (i u))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) J expf' (i u) (i w))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) J expf' (i u) (i w)) =
      (roundMetric (E := A) (n := n)).inner x Y Y
  exact htransfer'.trans hsource

omit [T2Space (TangentBundle J N)]
  [ConnectedSpace N] in
theorem punctCartan_inner
    (hRound : ∀ (x : sphere (0 : A) 1) (w : TangentSpace (𝓡 n) x),
      ‖w‖ₑ = ENNReal.ofReal
        (Real.sqrt ((roundMetric (E := A) (n := n)).inner x w w)))
    (g : SmoothRiemannianMetric J N)
    (hEnorm : DifferentialGeometry.Geometry.Riemannian.IsMetricNorm (I := J) (M := N) g)
    (p : sphere (0 : A) 1) (p' : N)
    (i : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hi : ∀ a b : EuclideanSpace ℝ (Fin n),
      g.inner p' (i a) (i b) =
        (roundMetric (E := A) (n := n)).inner p a b)
    (hR : ∀ (x : N) (X Y Z : TangentSpace J x),
      (DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.LeviCivita (I := J) g) x)
        X Y Z =
          g.inner x Y Z • X - g.inner x X Z • Y)
    {x : sphere (0 : A) 1} (hx : x ≠ -p)
    (Y Z : TangentSpace (𝓡 n) x) :
    g.inner (punctCartan g hEnorm p' i p x)
        (mfderiv (𝓡 n) J (punctCartan g hEnorm p' i p) x Y)
        (mfderiv (𝓡 n) J (punctCartan g hEnorm p' i p) x Z) =
      (roundMetric (E := A) (n := n)).inner x Y Z := by
  exact Riemannian.inner_eq_of_diag
    (roundMetric (E := A) (n := n)) g x
    (punctCartan g hEnorm p' i p x)
    (mfderiv (𝓡 n) J (punctCartan g hEnorm p' i p) x)
    (punctCartan_sq hRound g hEnorm p p' i hi hR hx) Y Z

omit [T2Space (TangentBundle J N)]
  [ConnectedSpace N] in
theorem punctCartan_local
    (hRound : ∀ (x : sphere (0 : A) 1) (w : TangentSpace (𝓡 n) x),
      ‖w‖ₑ = ENNReal.ofReal
        (Real.sqrt ((roundMetric (E := A) (n := n)).inner x w w)))
    (g : SmoothRiemannianMetric J N)
    (hEnorm : DifferentialGeometry.Geometry.Riemannian.IsMetricNorm (I := J) (M := N) g)
    (p : sphere (0 : A) 1) (p' : N)
    (i : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hi : ∀ a b : EuclideanSpace ℝ (Fin n),
      g.inner p' (i a) (i b) =
        (roundMetric (E := A) (n := n)).inner p a b)
    (hR : ∀ (x : N) (X Y Z : TangentSpace J x),
      (DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.LeviCivita (I := J) g) x)
        X Y Z =
          g.inner x Y Z • X - g.inner x X Z • Y) :
    IsLocalDiffeomorphOn (𝓡 n) J ∞
      (punctCartan g hEnorm p' i p) {x | x ≠ -p} := by
  let U : Set (sphere (0 : A) 1) := {x | x ≠ -p}
  have hU : IsOpen U := by
    change IsOpen (({-p} : Set (sphere (0 : A) 1))ᶜ)
    exact isOpen_compl_singleton
  apply Coordinates.contMDiffOn_isLocalDiffeomorphOn_infty hU
  · exact punctCartan_smooth hRound g hEnorm p' i p
  · intro x hx
    have hmdiff :
        MDifferentiableAt (𝓡 n) J (punctCartan g hEnorm p' i p) x :=
      ((punctCartan_smooth hRound g hEnorm p' i p).contMDiffAt
        (hU.mem_nhds hx)).mdifferentiableAt (by simp)
    let L : EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n) :=
      mfderiv (𝓡 n) J (punctCartan g hEnorm p' i p) x
    have hLinj : Function.Injective L := by
      intro v w hvw
      by_contra hvw'
      have hne : v - w ≠ 0 := sub_ne_zero.mpr hvw'
      have hzero :
          (roundMetric (E := A) (n := n)).inner x (v - w) (v - w) = 0 := by
        rw [← punctCartan_sq hRound g hEnorm p p' i hi hR hx (v - w)]
        change g.inner (punctCartan g hEnorm p' i p x)
          (L (v - w)) (L (v - w)) = 0
        rw [map_sub, hvw, sub_self]
        exact map_zero
          (g.inner (punctCartan g hEnorm p' i p x) 0)
      exact (ne_of_gt
        ((roundMetric (E := A) (n := n)).pos x (v - w) hne)) hzero
    have hLsurj : Function.Surjective L :=
      LinearMap.surjective_of_injective hLinj
    let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ]
        EuclideanSpace ℝ (Fin n) :=
      ContinuousLinearEquiv.ofBijective L
        (LinearMap.ker_eq_bot.mpr hLinj)
        (LinearMap.range_eq_top.mpr hLsurj)
    have hLinv : L.IsInvertible := by
      rw [← show (e : EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n)) = L by
          simp only [e, ContinuousLinearEquiv.coe_ofBijective]]
      exact ContinuousLinearMap.isInvertible_equiv
    change
      (mfderiv (𝓡 n) J (punctCartan g hEnorm p' i p) x).IsInvertible
        at hLinv
    rw [hmdiff.mfderiv,
      ModelWithCorners.Boundaryless.range_eq_univ,
      fderivWithin_univ] at hLinv
    exact hLinv

end Geometry
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Sphere/Polar/PuncturedCartan.lean ======
