-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Curvature/TimeDerivative.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Curvature/AlgebraicBridge.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Uniqueness.Forward.Connection.TimeDerivative
import Submission.DG.Geometry.Flow.RicciFlow.Uniqueness.Forward.Curvature.Difference
import Submission.DG.Geometry.Curvature.Metric.LeviCivita
import Submission.DG.Geometry.Flow.RicciFlow.Estimates.Uhlenbeck.Frame
import Submission.DG.Geometry.Connection.TensorNabla.Tensor0S.MetricConnectionDifference
import Submission.DG.Geometry.Metric.TensorInner.Tensor0S.Algebra.IndexRaising
import Submission.DG.Geometry.Curvature.MetricPairing

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Curvature/TimeDerivative.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open DifferentialGeometry.Geometry.Curvature

open Bundle DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

section RaisedDifference

variable {x : M}

omit [FiniteDimensional ℝ E] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
private theorem tensor02_sub_left
    (q : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (u₁ u₂ Z : TangentSpace I x) :
    Tensor0SSpace.eval q (fun a : Fin 2 => if a = 0 then u₁ - u₂ else Z) =
      Tensor0SSpace.eval q (fun a : Fin 2 => if a = 0 then u₁ else Z) -
        Tensor0SSpace.eval q (fun a : Fin 2 => if a = 0 then u₂ else Z) := by
  let m : Fin 2 → TangentSpace I x := fun _ => Z
  have hu (u : TangentSpace I x) :
      Function.update m 0 u = (fun a : Fin 2 => if a = 0 then u else Z) := by
    funext a
    fin_cases a <;> simp [m]
  let R := tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x q
  change R (fun a : Fin 2 => if a = 0 then u₁ - u₂ else Z) =
    R (fun a : Fin 2 => if a = 0 then u₁ else Z) -
      R (fun a : Fin 2 => if a = 0 then u₂ else Z)
  simpa only [hu] using R.map_update_sub m 0 u₁ u₂

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
private theorem metricField_slot0 (g : SmoothRiemannianMetric I M) (x : M)
    (u Z : TangentSpace I x) :
    Tensor0SSpace.eval (metricTensorField (I := I) g x)
        (fun a : Fin 2 => if a = 0 then u else Z) =
      g.inner x u Z := by
  rw [Tensor0SSpace.eval_eq, metricTensorField_apply]
  simp

private instance instContMDiffMetricCov (g : SmoothRiemannianMetric I M) :
    CovariantDerivative.ContMDiffCovariantDerivative (metricCov (I := I) g) ∞ :=
  CovariantDerivative.contMDiffCovariantDerivativeOn_univ_iff.mp
    (metricCov_smooth (I := I) g isOpen_univ)

def rmDiffVec (g₁ g₂ : SmoothRiemannianMetric I M) (x : M) :
    TangentSpace I x →L[Real] TangentSpace I x →L[Real] TangentSpace I x →L[Real]
      TangentSpace I x :=
  DifferentialGeometry.Geometry.Curvature.riemannOp (metricCov (I := I) g₁) x -
    DifferentialGeometry.Geometry.Curvature.riemannOp (metricCov (I := I) g₂) x

omit [SigmaCompactSpace M] in
@[simp]
theorem rmDiffVec_self (g : SmoothRiemannianMetric I M) (x : M) :
    rmDiffVec (I := I) g g x = 0 := by
  rw [rmDiffVec]
  exact sub_self (DifferentialGeometry.Geometry.Curvature.riemannOp (metricCov (I := I) g) x)

omit [SigmaCompactSpace M] in
theorem rmDiffLowAt_eq_lowerTri (g₁ g₂ : SmoothRiemannianMetric I M) (x : M) :
    rmDiffLowAt (I := I) g₁ g₂ x =
      lowerTri (I := I) (metricTensorField (I := I) g₁ x) (rmDiffVec (I := I) g₁ g₂ x) := by
  classical
  apply (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 4 x).injective
  apply ContinuousMultilinearMap.ext
  intro v
  change Tensor0SSpace.eval (rmDiffLowAt (I := I) g₁ g₂ x) v =
    Tensor0SSpace.eval
      (lowerTri (I := I) (metricTensorField (I := I) g₁ x) (rmDiffVec (I := I) g₁ g₂ x)) v
  have hv : DifferentialGeometry.Geometry.Curvature.vec4 (I := I) (v 0) (v 1) (v 2) (v 3) = v := by
    funext i
    fin_cases i <;> simp [DifferentialGeometry.Geometry.Curvature.vec4]
  have h₁ :
      Tensor0SSpace.eval
          (DifferentialGeometry.Geometry.Curvature.CovariantDerivative.riemannCurvature04At
            (I := I) g₁ (metricCov (I := I) g₁) (metricCov_smooth (I := I) g₁) x) v =
        g₁.inner x (v 3)
          (DifferentialGeometry.Geometry.Curvature.riemannOp (metricCov (I := I) g₁) x
            (v 0) (v 1) (v 2)) := by
    have h :=
      DifferentialGeometry.Geometry.Curvature.CovariantDerivative.riemannCurvature04At_apply_const
        (I := I) g₁ (metricCov (I := I) g₁) (metricCov_smooth (I := I) g₁) (v 0) (v 1) (v 2) (v 3)
    rw [DifferentialGeometry.connectionRiemannCurvatureField_tangentConst_eq_riemannOp
      (I := I) (metricCov (I := I) g₁) (metricCov_smooth (I := I) g₁) x (v 0) (v 1) (v 2),
      hv] at h
    change Tensor0SSpace.eval
      (DifferentialGeometry.Geometry.Curvature.CovariantDerivative.riemannCurvature04At
        (I := I) g₁ (metricCov (I := I) g₁) (metricCov_smooth (I := I) g₁) x) v = _ at h
    exact h
  have h₂ :
      Tensor0SSpace.eval
          (DifferentialGeometry.Geometry.Curvature.CovariantDerivative.riemannCurvature04At
            (I := I) g₁ (metricCov (I := I) g₂) (metricCov_smooth (I := I) g₂) x) v =
        g₁.inner x (v 3)
          (DifferentialGeometry.Geometry.Curvature.riemannOp (metricCov (I := I) g₂) x
            (v 0) (v 1) (v 2)) := by
    have h :=
      DifferentialGeometry.Geometry.Curvature.CovariantDerivative.riemannCurvature04At_apply_const
        (I := I) g₁ (metricCov (I := I) g₂) (metricCov_smooth (I := I) g₂) (v 0) (v 1) (v 2) (v 3)
    rw [DifferentialGeometry.connectionRiemannCurvatureField_tangentConst_eq_riemannOp
      (I := I) (metricCov (I := I) g₂) (metricCov_smooth (I := I) g₂) x (v 0) (v 1) (v 2),
      hv] at h
    change Tensor0SSpace.eval
      (DifferentialGeometry.Geometry.Curvature.CovariantDerivative.riemannCurvature04At
        (I := I) g₁ (metricCov (I := I) g₂) (metricCov_smooth (I := I) g₂) x) v = _ at h
    exact h
  have hsub : Tensor0SSpace.eval (rmDiffLowAt (I := I) g₁ g₂ x) v =
      Tensor0SSpace.eval
          (DifferentialGeometry.Geometry.Curvature.CovariantDerivative.riemannCurvature04At
            (I := I) g₁ (metricCov (I := I) g₁) (metricCov_smooth (I := I) g₁) x) v -
        Tensor0SSpace.eval
          (DifferentialGeometry.Geometry.Curvature.CovariantDerivative.riemannCurvature04At
            (I := I) g₁ (metricCov (I := I) g₂) (metricCov_smooth (I := I) g₂) x) v := by
    rw [rmDiffLowAt, Tensor0SSpace.eval_sub]
  have hvec : ((rmDiffVec (I := I) g₁ g₂ x (v 0)) (v 1)) (v 2) =
      DifferentialGeometry.Geometry.Curvature.riemannOp (metricCov (I := I) g₁) x
          (v 0) (v 1) (v 2) -
        DifferentialGeometry.Geometry.Curvature.riemannOp (metricCov (I := I) g₂) x
          (v 0) (v 1) (v 2) := rfl
  have hlin : ∀ u₁ u₂ : TangentSpace I x,
      g₁.inner x (u₁ - u₂) (v 3) = g₁.inner x u₁ (v 3) - g₁.inner x u₂ (v 3) := by
    intro u₁ u₂
    rw [← metricField_slot0 (I := I) g₁ x u₁ (v 3), ← metricField_slot0 (I := I) g₁ x u₂ (v 3),
      ← metricField_slot0 (I := I) g₁ x (u₁ - u₂) (v 3), tensor02_sub_left]
  rw [hsub, h₁, h₂, lowerTri_apply, metricField_slot0, hvec, hlin,
    g₁.symm x (v 3)
      (DifferentialGeometry.Geometry.Curvature.riemannOp (metricCov (I := I) g₁) x
        (v 0) (v 1) (v 2)),
    g₁.symm x (v 3)
      (DifferentialGeometry.Geometry.Curvature.riemannOp (metricCov (I := I) g₂) x
        (v 0) (v 1) (v 2))]

end RaisedDifference

section Speed

def rmDiffDot (g₁ g₂ : Real → SmoothRiemannianMetric I M)
    (Sdot : (x : M) →
      TangentSpace I x →L[Real] TangentSpace I x →L[Real] TangentSpace I x →L[Real]
        TangentSpace I x)
    (t : Real) (x : M) :
    Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 4 x :=
  (-2 : Real) •
      lowerTri (I := I) (metricRicciAt (I := I) (g₁ t) x)
        (rmDiffVec (I := I) (g₁ t) (g₂ t) x) +
    lowerTri (I := I) (metricTensorField (I := I) (g₁ t) x) (Sdot x)

omit [SigmaCompactSpace M] in
theorem rmDiffDot_apply (g₁ g₂ : Real → SmoothRiemannianMetric I M)
    (Sdot : (x : M) →
      TangentSpace I x →L[Real] TangentSpace I x →L[Real] TangentSpace I x →L[Real]
        TangentSpace I x)
    (t : Real) (x : M) (v : Fin 4 -> TangentSpace I x) :
    Tensor0SSpace.eval (rmDiffDot (I := I) g₁ g₂ Sdot t x) v =
      (-2 : Real) * Tensor0SSpace.eval (metricRicciAt (I := I) (g₁ t) x)
          (fun a : Fin 2 => if a = 0 then
            ((rmDiffVec (I := I) (g₁ t) (g₂ t) x (v 0)) (v 1)) (v 2) else v 3) +
        (g₁ t).inner x (((Sdot x (v 0)) (v 1)) (v 2)) (v 3) := by
  have hadd :
      Tensor0SSpace.eval (rmDiffDot (I := I) g₁ g₂ Sdot t x) v =
        Tensor0SSpace.eval ((-2 : Real) •
            lowerTri (I := I) (metricRicciAt (I := I) (g₁ t) x)
              (rmDiffVec (I := I) (g₁ t) (g₂ t) x)) v +
          Tensor0SSpace.eval
            (lowerTri (I := I) (metricTensorField (I := I) (g₁ t) x) (Sdot x)) v := by
    rw [rmDiffDot, Tensor0SSpace.eval_add]
  have hsmul :
      Tensor0SSpace.eval ((-2 : Real) •
          lowerTri (I := I) (metricRicciAt (I := I) (g₁ t) x)
            (rmDiffVec (I := I) (g₁ t) (g₂ t) x)) v =
        (-2 : Real) •
          Tensor0SSpace.eval
            (lowerTri (I := I) (metricRicciAt (I := I) (g₁ t) x)
              (rmDiffVec (I := I) (g₁ t) (g₂ t) x)) v := by
    rw [Tensor0SSpace.eval_smul]
  rw [hadd, hsmul, lowerTri_apply, lowerTri_apply, smul_eq_mul, metricField_slot0]

end Speed

section

variable {x : M}

omit [SigmaCompactSpace M] in
theorem rmDiffLow_hasDerivAt
    (g₁ g₂ : Real → SmoothRiemannianMetric I M)
    (Sdot : (x : M) →
      TangentSpace I x →L[Real] TangentSpace I x →L[Real] TangentSpace I x →L[Real]
        TangentSpace I x)
    {t : Real}
    (hPDE₁ : ∀ X Y : TangentSpace I x,
      HasDerivAt (fun r : Real => (g₁ r).inner x X Y)
        ((-2 : Real) * metricRicciAt (I := I) (g₁ t) x
          (fun a : Fin 2 => if a = 0 then X else Y)) t)
    (hRm : ∀ X Y Z : TangentSpace I x,
      HasDerivAt
        (fun r : Real => ((rmDiffVec (I := I) (g₁ r) (g₂ r) x X) Y) Z)
        (((Sdot x X) Y) Z) t)
    (v : Fin 4 -> TangentSpace I x) :
    HasDerivAt (fun r : Real =>
        Tensor0SSpace.eval (rmDiffLowAt (I := I) (g₁ r) (g₂ r) x) v)
      (Tensor0SSpace.eval (rmDiffDot (I := I) g₁ g₂ Sdot t x) v) t := by
  classical
  set b : Module.Basis
      (Fin (Module.finrank Real (TangentSpace I x))) Real (TangentSpace I x) :=
    Module.finBasis Real (TangentSpace I x) with hb
  set F : Real → TangentSpace I x := fun r =>
    ((rmDiffVec (I := I) (g₁ r) (g₂ r) x (v 0)) (v 1)) (v 2) with hF
  set Fdot : TangentSpace I x := ((Sdot x (v 0)) (v 1)) (v 2) with hFdot
  have hFderiv : HasDerivAt F Fdot t := hRm (v 0) (v 1) (v 2)
  have hcomp : ∀ k, HasDerivAt (fun r : Real => b.repr (F r) k) (b.repr Fdot k) t := by
    intro k
    have hL : HasDerivAt (fun r : Real =>
        (LinearMap.toContinuousLinearMap (b.coord k)) (F r))
        ((LinearMap.toContinuousLinearMap (b.coord k)) Fdot) t :=
      (LinearMap.toContinuousLinearMap (b.coord k)).hasFDerivAt.comp_hasDerivAt t hFderiv
    simpa using hL
  have hmet : ∀ k, HasDerivAt
      (fun r : Real => (g₁ r).inner x (b k) (v 3))
      ((-2 : Real) * metricRicciAt (I := I) (g₁ t) x
        (fun a : Fin 2 => if a = 0 then b k else v 3)) t := fun k => hPDE₁ (b k) (v 3)
  have hsum : ∀ r : Real,
      Tensor0SSpace.eval (rmDiffLowAt (I := I) (g₁ r) (g₂ r) x) v =
        ∑ k, b.repr (F r) k * (g₁ r).inner x (b k) (v 3) := by
    intro r
    rw [rmDiffLowAt_eq_lowerTri, lowerTri_apply,
      show ((rmDiffVec (I := I) (g₁ r) (g₂ r) x (v 0)) (v 1)) (v 2) = F r from rfl]
    have hexp := tensor02_expand (I := I)
      (metricTensorField (I := I) (g₁ r) x) b (F r) (v 3)
    change Tensor0SSpace.eval (metricTensorField (I := I) (g₁ r) x)
        (fun a : Fin 2 => if a = 0 then F r else v 3) = _ at hexp
    rw [hexp]
    exact Finset.sum_congr rfl fun k _ => by
      change b.repr (F r) k * Tensor0SSpace.eval (metricTensorField (I := I) (g₁ r) x)
        (fun a : Fin 2 => if a = 0 then b k else v 3) = _
      rw [metricField_slot0]
  have hderiv : HasDerivAt (fun r : Real => ∑ k, b.repr (F r) k * (g₁ r).inner x (b k) (v 3))
      (∑ k, (b.repr Fdot k * (g₁ t).inner x (b k) (v 3) +
        b.repr (F t) k * ((-2 : Real) * metricRicciAt (I := I) (g₁ t) x
          (fun a : Fin 2 => if a = 0 then b k else v 3)))) t :=
    HasDerivAt.fun_sum fun k _ => (hcomp k).mul (hmet k)
  have hval :
      (∑ k, (b.repr Fdot k * (g₁ t).inner x (b k) (v 3) +
        b.repr (F t) k * ((-2 : Real) * metricRicciAt (I := I) (g₁ t) x
          (fun a : Fin 2 => if a = 0 then b k else v 3)))) =
        Tensor0SSpace.eval (rmDiffDot (I := I) g₁ g₂ Sdot t x) v := by
    rw [Finset.sum_add_distrib, rmDiffDot_apply]
    have hg : (∑ k, b.repr Fdot k * (g₁ t).inner x (b k) (v 3)) =
        (g₁ t).inner x Fdot (v 3) := by
      rw [← metricField_slot0 (I := I) (g₁ t) x Fdot (v 3)]
      have hexp := tensor02_expand (I := I)
        (metricTensorField (I := I) (g₁ t) x) b Fdot (v 3)
      change Tensor0SSpace.eval (metricTensorField (I := I) (g₁ t) x)
          (fun a : Fin 2 => if a = 0 then Fdot else v 3) = _ at hexp
      rw [hexp]
      exact Finset.sum_congr rfl fun k _ => by
        change b.repr Fdot k * (g₁ t).inner x (b k) (v 3) =
          b.repr Fdot k * Tensor0SSpace.eval (metricTensorField (I := I) (g₁ t) x)
            (fun a : Fin 2 => if a = 0 then b k else v 3)
        rw [metricField_slot0]
    have hr : (∑ k, b.repr (F t) k * ((-2 : Real) * metricRicciAt (I := I) (g₁ t) x
          (fun a : Fin 2 => if a = 0 then b k else v 3))) =
        (-2 : Real) * metricRicciAt (I := I) (g₁ t) x
          (fun a : Fin 2 => if a = 0 then F t else v 3) := by
      rw [tensor02_expand (I := I) (metricRicciAt (I := I) (g₁ t) x) b (F t) (v 3),
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hg, hr]
    rw [show F t = ((rmDiffVec (I := I) (g₁ t) (g₂ t) x (v 0)) (v 1)) (v 2) from rfl,
      show Fdot = ((Sdot x (v 0)) (v 1)) (v 2) from rfl]
    have hric : metricRicciAt (I := I) (g₁ t) x
          (fun a : Fin 2 => if a = 0 then
            ((rmDiffVec (I := I) (g₁ t) (g₂ t) x (v 0)) (v 1)) (v 2) else v 3) =
        Tensor0SSpace.eval (metricRicciAt (I := I) (g₁ t) x)
          (fun a : Fin 2 => if a = 0 then
            ((rmDiffVec (I := I) (g₁ t) (g₂ t) x (v 0)) (v 1)) (v 2) else v 3) := rfl
    rw [hric]
    ring
  have := hderiv.congr_deriv hval
  simpa only [hsum] using this

end

section DivergenceForm

variable {Idx : Type*} [Fintype Idx]

def frameVec4 (frame : Idx -> (y : M) -> TangentSpace I y) (x : M) (i j k l : Idx) :
    Fin 4 -> TangentSpace I x :=
  DifferentialGeometry.Geometry.Curvature.vec4 (I := I)
    (frame i x) (frame j x) (frame k x) (frame l x)

omit [TopologicalSpace M] [SigmaCompactSpace M] [T2Space M] in
theorem driftDiff_split (Ric₁ Ric₂ : MatrixComp M Idx) (Rm₁ Rm₂ : FourComp M Idx)
    (t : Real) (x : M) (i j k l : Idx) :
    riemann04RicciDriftInFrame Ric₁ Rm₁ t x i j k l -
        riemann04RicciDriftInFrame Ric₂ Rm₂ t x i j k l =
      riemann04RicciDriftInFrame (fun s y a b => Ric₁ s y a b - Ric₂ s y a b) Rm₁ t x i j k l +
        riemann04RicciDriftInFrame Ric₂
          (fun s y a b c d => Rm₁ s y a b c d - Rm₂ s y a b c d) t x i j k l := by
  classical
  simp only [riemann04RicciDriftInFrame, sub_mul, mul_sub, Finset.sum_sub_distrib]
  ring

def rmDotRem (g₁ g₂ : SmoothRiemannianMetric I M)
    (T₂ : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4)
    (Rm₁ Rm₂ B₁ B₂ : FourComp M Idx) (Ric₁ Ric₂ : MatrixComp M Idx)
    (frame : Idx -> (y : M) -> TangentSpace I y)
    (t : Real) (x : M) (i j k l : Idx) : Real :=
  lapDiffRem (I := I) g₁ g₂ T₂ x (frameVec4 (I := I) frame x i j k l) -
    2 * ((B₁ t x i j k l - B₂ t x i j k l) - (B₁ t x i j l k - B₂ t x i j l k) +
      (B₁ t x i k j l - B₂ t x i k j l) - (B₁ t x i l j k - B₂ t x i l j k)) -
    (riemann04RicciDriftInFrame Ric₁ Rm₁ t x i j k l -
      riemann04RicciDriftInFrame Ric₂ Rm₂ t x i j k l)

end DivergenceForm

section LaplacianAlgebra

variable {s : ℕ}

omit [SigmaCompactSpace M] [BoundarylessManifold I M] in
theorem roughLap0SField_sub (g : SmoothRiemannianMetric I M)
    (T U : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s) :
    roughLap0SField (I := I) g (T - U) =
      roughLap0SField (I := I) g T - roughLap0SField (I := I) g U := by
  rw [roughLap0SField, roughLap0SField, roughLap0SField, metricNabla0S_sub,
    covDiv0SField_sub]

omit [SigmaCompactSpace M] [BoundarylessManifold I M] in
theorem roughLapSub_apply (g : SmoothRiemannianMetric I M)
    (T U : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s) (x : M) (v : Fin s -> TangentSpace I x) :
    roughLap0SField (I := I) g (T - U) x v =
      roughLap0SField (I := I) g T x v - roughLap0SField (I := I) g U x v := by
  have hfield : roughLap0SField (I := I) g (T - U) x =
      roughLap0SField (I := I) g T x - roughLap0SField (I := I) g U x := by
    rw [roughLap0SField_sub]; rfl
  rw [hfield]
  exact Tensor0SSpace.sub_apply (I := I) s x _ _ v

omit [SigmaCompactSpace M] [BoundarylessManifold I M] in
theorem lapDiffFlux_apply_vec (g₁ g₂ : SmoothRiemannianMetric I M)
    (T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s) (x : M) (v : Fin s -> TangentSpace I x) :
    roughLap0SField (I := I) g₁ T x v - roughLap0SField (I := I) g₂ T x v =
      covDiv0SField (I := I) g₁ (lapDiffFlux (I := I) g₁ g₂ T) x v +
        lapDiffRem (I := I) g₁ g₂ T x v := by
  have hf := lapDiff_eq_div_flux (I := I) g₁ g₂ T
  have hx₁ : (roughLap0SField (I := I) g₁ T - roughLap0SField (I := I) g₂ T) x =
      roughLap0SField (I := I) g₁ T x - roughLap0SField (I := I) g₂ T x := rfl
  have hx₂ : (covDiv0SField (I := I) g₁ (lapDiffFlux (I := I) g₁ g₂ T) +
      lapDiffRem (I := I) g₁ g₂ T) x =
      covDiv0SField (I := I) g₁ (lapDiffFlux (I := I) g₁ g₂ T) x +
        lapDiffRem (I := I) g₁ g₂ T x := rfl
  have h : roughLap0SField (I := I) g₁ T x - roughLap0SField (I := I) g₂ T x =
      covDiv0SField (I := I) g₁ (lapDiffFlux (I := I) g₁ g₂ T) x +
        lapDiffRem (I := I) g₁ g₂ T x := by
    rw [← hx₁, ← hx₂, hf]
  have hl : (roughLap0SField (I := I) g₁ T x -
      roughLap0SField (I := I) g₂ T x) v =
      roughLap0SField (I := I) g₁ T x v - roughLap0SField (I := I) g₂ T x v :=
    Tensor0SSpace.sub_apply (I := I) s x _ _ v
  have hr : (covDiv0SField (I := I) g₁ (lapDiffFlux (I := I) g₁ g₂ T) x +
      lapDiffRem (I := I) g₁ g₂ T x) v =
      covDiv0SField (I := I) g₁ (lapDiffFlux (I := I) g₁ g₂ T) x v +
        lapDiffRem (I := I) g₁ g₂ T x v :=
    Tensor0SSpace.add_apply (I := I) s x _ _ v
  rw [← hl, ← hr, h]

end LaplacianAlgebra

section Capstone

variable {Idx : Type*} [Fintype Idx]

omit [SigmaCompactSpace M] [BoundarylessManifold I M] in
theorem rmDiffComp_deriv
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (g₁ g₂ : SmoothRiemannianMetric I M)
    (T₁ T₂ : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4)
    (Rm₁ Rm₂ roughLapRm₁ roughLapRm₂ B₁ B₂ : FourComp M Idx)
    (Ric₁ Ric₂ : MatrixComp M Idx)
    (frame : Idx -> (y : M) -> TangentSpace I y)
    (hev₁ : Riemann04BTensorWithRicciDriftEvolutionInFrameOn (D := D) Rm₁ roughLapRm₁ B₁ Ric₁)
    (hev₂ : Riemann04BTensorWithRicciDriftEvolutionInFrameOn (D := D) Rm₂ roughLapRm₂ B₂ Ric₂)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x : M) (i j k l : Idx)
    (hL₁ : roughLapRm₁ (t : Real) x i j k l =
      roughLap0SField (I := I) g₁ T₁ x (frameVec4 (I := I) frame x i j k l))
    (hL₂ : roughLapRm₂ (t : Real) x i j k l =
      roughLap0SField (I := I) g₂ T₂ x (frameVec4 (I := I) frame x i j k l)) :
    HasDerivWithinAt (fun r : Real => Rm₁ r x i j k l - Rm₂ r x i j k l)
      (roughLap0SField (I := I) g₁ (T₁ - T₂) x (frameVec4 (I := I) frame x i j k l) +
        covDiv0SField (I := I) g₁ (lapDiffFlux (I := I) g₁ g₂ T₂) x
          (frameVec4 (I := I) frame x i j k l) +
        rmDotRem (I := I) g₁ g₂ T₂ Rm₁ Rm₂ B₁ B₂ Ric₁ Ric₂ frame (t : Real) x i j k l)
      D.carrier (t : Real) := by
  have hsub := (hev₁ t x i j k l).sub (hev₂ t x i j k l)
  refine hsub.congr_deriv ?_
  have hlap :
      roughLapRm₁ (t : Real) x i j k l - roughLapRm₂ (t : Real) x i j k l =
        roughLap0SField (I := I) g₁ (T₁ - T₂) x (frameVec4 (I := I) frame x i j k l) +
          covDiv0SField (I := I) g₁ (lapDiffFlux (I := I) g₁ g₂ T₂) x
            (frameVec4 (I := I) frame x i j k l) +
          lapDiffRem (I := I) g₁ g₂ T₂ x (frameVec4 (I := I) frame x i j k l) := by
    rw [hL₁, hL₂]
    have hk := lapDiffFlux_apply_vec (I := I) g₁ g₂ T₂ x
      (frameVec4 (I := I) frame x i j k l)
    have hd := roughLapSub_apply (I := I) g₁ T₁ T₂ x (frameVec4 (I := I) frame x i j k l)
    linarith [hk, hd]
  rw [rmDotRem]
  linarith [hlap]

omit [SigmaCompactSpace M] [BoundarylessManifold I M] in
theorem rmLowComp_deriv
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (g₁ g₂ : Real → SmoothRiemannianMetric I M)
    (T₁ T₂ : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4)
    (Rm₁ Rm₂ roughLapRm₁ roughLapRm₂ B₁ B₂ : FourComp M Idx)
    (Ric₁ Ric₂ : MatrixComp M Idx)
    (frame : Idx -> (y : M) -> TangentSpace I y)
    (hev₁ : Riemann04BTensorWithRicciDriftEvolutionInFrameOn (D := D) Rm₁ roughLapRm₁ B₁ Ric₁)
    (hev₂ : Riemann04BTensorWithRicciDriftEvolutionInFrameOn (D := D) Rm₂ roughLapRm₂ B₂ Ric₂)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x : M) (i j k l : Idx)
    (hL₁ : roughLapRm₁ (t : Real) x i j k l =
      roughLap0SField (I := I) (g₁ (t : Real)) T₁ x (frameVec4 (I := I) frame x i j k l))
    (hL₂ : roughLapRm₂ (t : Real) x i j k l =
      roughLap0SField (I := I) (g₂ (t : Real)) T₂ x (frameVec4 (I := I) frame x i j k l))
    (hreal : ∀ r : Real, Rm₁ r x i j k l - Rm₂ r x i j k l =
      rmDiffLowAt (I := I) (g₁ r) (g₂ r) x (frameVec4 (I := I) frame x i j k l)) :
    HasDerivWithinAt
      (fun r : Real =>
        rmDiffLowAt (I := I) (g₁ r) (g₂ r) x (frameVec4 (I := I) frame x i j k l))
      (roughLap0SField (I := I) (g₁ (t : Real)) (T₁ - T₂) x
          (frameVec4 (I := I) frame x i j k l) +
        covDiv0SField (I := I) (g₁ (t : Real))
          (lapDiffFlux (I := I) (g₁ (t : Real)) (g₂ (t : Real)) T₂) x
          (frameVec4 (I := I) frame x i j k l) +
        rmDotRem (I := I) (g₁ (t : Real)) (g₂ (t : Real)) T₂ Rm₁ Rm₂ B₁ B₂ Ric₁ Ric₂ frame
          (t : Real) x i j k l)
      D.carrier (t : Real) := by
  have h := rmDiffComp_deriv (I := I) (g₁ (t : Real)) (g₂ (t : Real)) T₁ T₂
    Rm₁ Rm₂ roughLapRm₁ roughLapRm₂ B₁ B₂ Ric₁ Ric₂ frame hev₁ hev₂ t x i j k l hL₁ hL₂
  have hfun : (fun r : Real => Rm₁ r x i j k l - Rm₂ r x i j k l) =
      (fun r : Real =>
        rmDiffLowAt (I := I) (g₁ r) (g₂ r) x (frameVec4 (I := I) frame x i j k l)) :=
    funext hreal
  rw [← hfun]
  exact h

end Capstone

end DifferentialGeometry.PDE.RicciFlow

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Curvature/TimeDerivative.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Curvature/AlgebraicBridge.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open DifferentialGeometry.TensorMetric (raiseAt raiseAt_eq raiseAt_lower sharpFlat)

open Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

section Raise

variable {Idx : Type*} [Fintype Idx] {x : M}

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
private theorem metField0 (g : SmoothRiemannianMetric I M) (x : M)
    (u Z : TangentSpace I x) :
    metricTensorField (I := I) g x (fun i : Fin 2 => if i = 0 then u else Z) =
      g.inner x u Z := by
  rw [metricTensorField_apply]; simp

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
private theorem inner_expand (g : SmoothRiemannianMetric I M)
    (basis : Module.Basis Idx Real (TangentSpace I x)) (W Z : TangentSpace I x) :
    g.inner x W Z = ∑ p : Idx, basis.repr W p * g.inner x (basis p) Z := by
  classical
  rw [← metField0 (I := I) g x W Z,
    tensor02_expand (I := I) (metricTensorField (I := I) g x) basis W Z]
  exact Finset.sum_congr rfl fun p _ => by rw [metField0]

private theorem mulVanish_deriv {f A : Real -> Real} {A' : Real} {s : Set Real} {t : Real}
    (hf : ContinuousWithinAt f s t) (hA : HasDerivWithinAt A A' s t) (hA0 : A t = 0) :
    HasDerivWithinAt (fun r : Real => f r * A r) (f t * A') s t := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at hA ⊢
  have hslope : ∀ r : Real,
      slope (fun y : Real => f y * A y) t r = f r * slope A t r := by
    intro r
    simp only [slope_def_field, hA0]
    ring
  refine Filter.Tendsto.congr (fun r => (hslope r).symm) ?_
  exact Filter.Tendsto.mul (hf.mono Set.sdiff_subset) hA

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem vecCurve_deriv
    (g : Real -> SmoothRiemannianMetric I M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (V : Real -> TangentSpace I x) (a : Idx -> Real)
    (Ric : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    {s : Set Real} {t : Real}
    (hcont : ContinuousWithinAt V s t)
    (hPDE : ∀ X Y : TangentSpace I x,
      HasDerivWithinAt (fun r : Real => (g r).inner x X Y)
        ((-2 : Real) * Ric (fun i : Fin 2 => if i = 0 then X else Y)) s t)
    (hlow : ∀ l : Idx,
      HasDerivWithinAt (fun r : Real => (g r).inner x (V r) (basis l)) (a l) s t) :
    HasDerivWithinAt V
      (raiseAt (I := I) (g t) x basis
        (fun l : Idx => a l +
          2 * Ric (fun i : Fin 2 => if i = 0 then V t else basis l))) s t := by
  classical
  have hc : ∀ p : Idx, ContinuousWithinAt (fun r : Real => basis.repr (V r) p) s t := by
    intro p
    have h := (LinearMap.toContinuousLinearMap
      (basis.coord p)).continuous.continuousAt.comp_continuousWithinAt hcont
    simpa [Function.comp_def, Module.Basis.coord_apply] using h
  have hfroz : ∀ l : Idx,
      HasDerivWithinAt (fun r : Real => (g t).inner x (V r) (basis l))
        (a l + 2 * Ric (fun i : Fin 2 => if i = 0 then V t else basis l)) s t := by
    intro l
    have hsplit : ∀ r : Real,
        (g t).inner x (V r) (basis l) =
          (g r).inner x (V r) (basis l) +
            ∑ p : Idx, basis.repr (V r) p *
              ((g t).inner x (basis p) (basis l) - (g r).inner x (basis p) (basis l)) := by
      intro r
      have hd : (∑ p : Idx, basis.repr (V r) p *
            ((g t).inner x (basis p) (basis l) - (g r).inner x (basis p) (basis l))) =
          (g t).inner x (V r) (basis l) - (g r).inner x (V r) (basis l) := by
        rw [inner_expand (I := I) (g t) basis (V r) (basis l),
          inner_expand (I := I) (g r) basis (V r) (basis l), ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun p _ => by ring
      rw [hd]; ring
    have hterm : ∀ p : Idx, HasDerivWithinAt
        (fun r : Real => basis.repr (V r) p *
          ((g t).inner x (basis p) (basis l) - (g r).inner x (basis p) (basis l)))
        (basis.repr (V t) p *
          (2 * Ric (fun i : Fin 2 => if i = 0 then basis p else basis l))) s t := by
      intro p
      refine mulVanish_deriv (hc p) ?_ (sub_self _)
      have hsub := (hasDerivWithinAt_const t s
        ((g t).inner x (basis p) (basis l))).sub (hPDE (basis p) (basis l))
      exact hsub.congr_deriv (by ring)
    have hsum : HasDerivWithinAt
        (fun r : Real => ∑ p : Idx, basis.repr (V r) p *
          ((g t).inner x (basis p) (basis l) - (g r).inner x (basis p) (basis l)))
        (∑ p : Idx, basis.repr (V t) p *
          (2 * Ric (fun i : Fin 2 => if i = 0 then basis p else basis l))) s t :=
      HasDerivWithinAt.fun_sum fun p _ => hterm p
    have hval : (∑ p : Idx, basis.repr (V t) p *
          (2 * Ric (fun i : Fin 2 => if i = 0 then basis p else basis l))) =
        2 * Ric (fun i : Fin 2 => if i = 0 then V t else basis l) := by
      rw [tensor02_expand (I := I) Ric basis (V t) (basis l), Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    have hfun : (fun r : Real => (g t).inner x (V r) (basis l)) =
        (fun r : Real => (g r).inner x (V r) (basis l) +
          ∑ p : Idx, basis.repr (V r) p *
            ((g t).inner x (basis p) (basis l) - (g r).inner x (basis p) (basis l))) :=
      funext hsplit
    rw [hfun, ← hval]
    exact (hlow l).add hsum
  have hV : ∀ r : Real,
      V r = ∑ p : Idx, (∑ l : Idx, basisInvMetric (I := I) (g t) x basis p l *
        ((g t).inner x (V r) (basis l))) • basis p := by
    intro r
    have h := raiseAt_lower (I := I) (g t) x basis (V r)
    rw [raiseAt_eq] at h
    exact h.symm
  have hderiv : HasDerivWithinAt
      (fun r : Real => ∑ p : Idx, (∑ l : Idx, basisInvMetric (I := I) (g t) x basis p l *
          ((g t).inner x (V r) (basis l))) • basis p)
      (∑ p : Idx, (∑ l : Idx, basisInvMetric (I := I) (g t) x basis p l *
          (a l + 2 * Ric (fun i : Fin 2 => if i = 0 then V t else basis l))) • basis p) s t :=
    HasDerivWithinAt.fun_sum fun p _ =>
      (HasDerivWithinAt.fun_sum fun l _ => (hfroz l).const_mul _).smul_const (basis p)
  rw [raiseAt_eq]
  exact hderiv.congr (fun y _ => hV y) (hV t)

end Raise

section Curvature

variable {Idx : Type*} [Fintype Idx] {x : M}

omit [SigmaCompactSpace M] in
theorem rmVec_deriv
    (g : Real -> SmoothRiemannianMetric I M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (X Y Z : TangentSpace I x) (rhs : Idx -> Real)
    (Ric : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    {s : Set Real} {t : Real}
    (hcont : ContinuousWithinAt
      (fun r : Real =>
        DifferentialGeometry.Geometry.Curvature.riemannOp (metricCov (I := I) (g r)) x X Y Z)
      s t)
    (hPDE : ∀ U W : TangentSpace I x,
      HasDerivWithinAt (fun r : Real => (g r).inner x U W)
        ((-2 : Real) * Ric (fun i : Fin 2 => if i = 0 then U else W)) s t)
    (hev : ∀ l : Idx,
      HasDerivWithinAt
        (fun r : Real => metricRm04At (I := I) (g r) x
          (DifferentialGeometry.Geometry.Curvature.vec4 (I := I) X Y Z (basis l)))
        (rhs l) s t) :
    HasDerivWithinAt
      (fun r : Real =>
        DifferentialGeometry.Geometry.Curvature.riemannOp (metricCov (I := I) (g r)) x X Y Z)
      (raiseAt (I := I) (g t) x basis
        (fun l : Idx => rhs l +
          2 * Ric (fun i : Fin 2 => if i = 0 then
            DifferentialGeometry.Geometry.Curvature.riemannOp
              (metricCov (I := I) (g t)) x X Y Z
            else basis l))) s t := by
  refine vecCurve_deriv (I := I) g basis _ rhs Ric hcont hPDE ?_
  intro l
  have h := hev l
  simpa only [metricRm04At_inner (I := I)] using h

omit [SigmaCompactSpace M] in
theorem rmVecComp_deriv
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (g : Real -> SmoothRiemannianMetric I M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (Rm04 roughLapRm04 B : FourComp M Idx) (ricciOneUp : MatrixComp M Idx)
    (Ric : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (hev : Riemann04BTensorWithRicciDriftEvolutionInFrameOn (D := D)
      Rm04 roughLapRm04 B ricciOneUp)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (i j k : Idx)
    (hcont : ContinuousWithinAt
      (fun r : Real =>
        DifferentialGeometry.Geometry.Curvature.riemannOp (metricCov (I := I) (g r)) x
          (basis i) (basis j) (basis k))
      D.carrier (t : Real))
    (hPDE : ∀ U W : TangentSpace I x,
      HasDerivWithinAt (fun r : Real => (g r).inner x U W)
        ((-2 : Real) * Ric (fun q : Fin 2 => if q = 0 then U else W))
        D.carrier (t : Real))
    (hreal : ∀ (r : Real) (l : Idx),
      Rm04 r x i j k l =
        metricRm04At (I := I) (g r) x
          (DifferentialGeometry.Geometry.Curvature.vec4 (I := I)
            (basis i) (basis j) (basis k) (basis l))) :
    HasDerivWithinAt
      (fun r : Real =>
        DifferentialGeometry.Geometry.Curvature.riemannOp (metricCov (I := I) (g r)) x
          (basis i) (basis j) (basis k))
      (raiseAt (I := I) (g (t : Real)) x basis
        (fun l : Idx =>
          (roughLapRm04 (t : Real) x i j k l -
              2 * (B (t : Real) x i j k l - B (t : Real) x i j l k +
                B (t : Real) x i k j l - B (t : Real) x i l j k) -
              riemann04RicciDriftInFrame ricciOneUp Rm04 (t : Real) x i j k l) +
            2 * Ric (fun q : Fin 2 => if q = 0 then
              DifferentialGeometry.Geometry.Curvature.riemannOp
                (metricCov (I := I) (g (t : Real))) x (basis i) (basis j) (basis k)
              else basis l)))
      D.carrier (t : Real) := by
  refine rmVec_deriv (I := I) g basis (basis i) (basis j) (basis k) _ Ric hcont hPDE ?_
  intro l
  have h := hev t x i j k l
  have hfun : (fun r : Real => Rm04 r x i j k l) =
      (fun r : Real => metricRm04At (I := I) (g r) x
        (DifferentialGeometry.Geometry.Curvature.vec4 (I := I)
          (basis i) (basis j) (basis k) (basis l))) :=
    funext fun r => hreal r l
  rw [hfun] at h
  exact h

omit [SigmaCompactSpace M] in
theorem rmDiffVec_deriv
    (g₁ g₂ : Real -> SmoothRiemannianMetric I M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (X Y Z : TangentSpace I x) (rhs₁ rhs₂ : Idx -> Real)
    (Ric₁ Ric₂ : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    {s : Set Real} {t : Real}
    (hcont₁ : ContinuousWithinAt
      (fun r : Real =>
        DifferentialGeometry.Geometry.Curvature.riemannOp (metricCov (I := I) (g₁ r)) x X Y Z)
      s t)
    (hcont₂ : ContinuousWithinAt
      (fun r : Real =>
        DifferentialGeometry.Geometry.Curvature.riemannOp (metricCov (I := I) (g₂ r)) x X Y Z)
      s t)
    (hPDE₁ : ∀ U W : TangentSpace I x,
      HasDerivWithinAt (fun r : Real => (g₁ r).inner x U W)
        ((-2 : Real) * Ric₁ (fun q : Fin 2 => if q = 0 then U else W)) s t)
    (hPDE₂ : ∀ U W : TangentSpace I x,
      HasDerivWithinAt (fun r : Real => (g₂ r).inner x U W)
        ((-2 : Real) * Ric₂ (fun q : Fin 2 => if q = 0 then U else W)) s t)
    (hev₁ : ∀ l : Idx,
      HasDerivWithinAt
        (fun r : Real => metricRm04At (I := I) (g₁ r) x
          (DifferentialGeometry.Geometry.Curvature.vec4 (I := I) X Y Z (basis l)))
        (rhs₁ l) s t)
    (hev₂ : ∀ l : Idx,
      HasDerivWithinAt
        (fun r : Real => metricRm04At (I := I) (g₂ r) x
          (DifferentialGeometry.Geometry.Curvature.vec4 (I := I) X Y Z (basis l)))
        (rhs₂ l) s t) :
    HasDerivWithinAt (fun r : Real => rmDiffVec (I := I) (g₁ r) (g₂ r) x X Y Z)
      (raiseAt (I := I) (g₁ t) x basis
          (fun l : Idx => rhs₁ l +
            2 * Ric₁ (fun q : Fin 2 => if q = 0 then
              DifferentialGeometry.Geometry.Curvature.riemannOp
                (metricCov (I := I) (g₁ t)) x X Y Z
              else basis l)) -
        raiseAt (I := I) (g₂ t) x basis
          (fun l : Idx => rhs₂ l +
            2 * Ric₂ (fun q : Fin 2 => if q = 0 then
              DifferentialGeometry.Geometry.Curvature.riemannOp
                (metricCov (I := I) (g₂ t)) x X Y Z
              else basis l))) s t := by
  have hfun : (fun r : Real => rmDiffVec (I := I) (g₁ r) (g₂ r) x X Y Z) =
      (fun r : Real =>
        DifferentialGeometry.Geometry.Curvature.riemannOp
            (metricCov (I := I) (g₁ r)) x X Y Z -
          DifferentialGeometry.Geometry.Curvature.riemannOp
            (metricCov (I := I) (g₂ r)) x X Y Z) := rfl
  rw [hfun]
  exact (rmVec_deriv (I := I) g₁ basis X Y Z rhs₁ Ric₁ hcont₁ hPDE₁ hev₁).sub
    (rmVec_deriv (I := I) g₂ basis X Y Z rhs₂ Ric₂ hcont₂ hPDE₂ hev₂)

end Curvature

section ReLower

variable {x : M}

omit [SigmaCompactSpace M] in
theorem mixLow_eq_rm04 (g₁ g₂ : SmoothRiemannianMetric I M) (x : M)
    (X Y Z W : TangentSpace I x) :
    metricRm04At (I := I) g₂ x
        (DifferentialGeometry.Geometry.Curvature.vec4 (I := I) X Y Z
          (sharpFlat (I := I) g₁ g₂ x W)) =
      g₁.inner x
        (DifferentialGeometry.Geometry.Curvature.riemannOp (metricCov (I := I) g₂) x X Y Z)
        W := by
  set V : TangentSpace I x :=
    DifferentialGeometry.Geometry.Curvature.riemannOp (metricCov (I := I) g₂) x X Y Z with hV
  set S : TangentSpace I x := sharpFlat (I := I) g₁ g₂ x W with hSdef
  have hflat : tangentFlatEquiv (I := I) g₂ x S = tangentFlatEquiv (I := I) g₁ x W := by
    rw [hSdef]
    change tangentFlatEquiv (I := I) g₂ x
      ((tangentFlatEquiv (I := I) g₂ x).symm
        ((tangentFlatEquiv (I := I) g₁ x) W)) = _
    exact (tangentFlatEquiv (I := I) g₂ x).apply_symm_apply _
  calc metricRm04At (I := I) g₂ x
        (DifferentialGeometry.Geometry.Curvature.vec4 (I := I) X Y Z S)
      = g₂.inner x V S := metricRm04At_inner (I := I) g₂ x X Y Z S
    _ = g₂.inner x S V := g₂.symm x V S
    _ = tangentFlatEquiv (I := I) g₂ x S V :=
        (tangentFlatEquiv_apply (I := I) g₂ x S V).symm
    _ = tangentFlatEquiv (I := I) g₁ x W V := by rw [hflat]
    _ = g₁.inner x W V := tangentFlatEquiv_apply (I := I) g₁ x W V
    _ = g₁.inner x V W := g₁.symm x W V

end ReLower

section Commutator

variable {s : ℕ}

def lapCommFlux (g : SmoothRiemannianMetric I M)
    (L : ∀ k : ℕ, Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) k ->
      Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) k)
    (T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s) :
    Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 1) :=
  metricNabla0S (I := I) g (L s T) - L (s + 1) (metricNabla0S (I := I) g T)

def lapCommRem (g : SmoothRiemannianMetric I M)
    (L : ∀ k : ℕ, Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) k ->
      Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) k)
    (T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s) :
    Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s :=
  covDiv0SField (I := I) g (L (s + 1) (metricNabla0S (I := I) g T)) -
    L s (covDiv0SField (I := I) g (metricNabla0S (I := I) g T))

omit [SigmaCompactSpace M] [BoundarylessManifold I M] in
theorem lapComm_eq_div_flux (g : SmoothRiemannianMetric I M)
    (L : ∀ k : ℕ, Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) k ->
      Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) k)
    (T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s) :
    roughLap0SField (I := I) g (L s T) - L s (roughLap0SField (I := I) g T) =
      covDiv0SField (I := I) g (lapCommFlux (I := I) g L T) +
        lapCommRem (I := I) g L T := by
  rw [lapCommFlux, covDiv0SField_sub, lapCommRem, roughLap0SField, roughLap0SField]
  abel

omit [SigmaCompactSpace M] [BoundarylessManifold I M] in
theorem lapComm_self (g : SmoothRiemannianMetric I M)
    (L : ∀ k : ℕ, Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) k ->
      Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) k)
    (T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (hflux : lapCommFlux (I := I) g L T = 0) (hrem : lapCommRem (I := I) g L T = 0) :
    roughLap0SField (I := I) g (L s T) = L s (roughLap0SField (I := I) g T) := by
  have h := lapComm_eq_div_flux (I := I) g L T
  rw [hflux, hrem, add_zero] at h
  have hz : covDiv0SField (I := I) g
      (0 : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) (s + 1)) = 0 := by
    have := covDiv0SField_sub (I := I) g
      (0 : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) (s + 1)) 0
    simpa using this
  rw [hz] at h
  exact sub_eq_zero.mp h

end Commutator

end DifferentialGeometry.PDE.RicciFlow

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Curvature/AlgebraicBridge.lean ======
