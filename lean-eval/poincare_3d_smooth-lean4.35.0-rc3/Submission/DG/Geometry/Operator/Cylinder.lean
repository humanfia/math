-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Connection/Cylinder.lean, DifferentialGeometry/Geometry/Operator/Cylinder.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Connection.Product
import Submission.DG.Geometry.Metric.Cylinder
import Submission.DG.Geometry.Connection.ChartBridge.Scalar.Hessian
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Submission.DG.Geometry.Operator.Laplacian.LeviCivitaIdentification

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Connection/Cylinder.lean ======
section


set_option autoImplicit false
noncomputable section
open Bundle Manifold DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.VectorField
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Connection

private def standardLine : SmoothRiemannianMetric 𝓘(ℝ) ℝ where
  inner := (riemannianMetricVectorSpace ℝ).inner
  symm := (riemannianMetricVectorSpace ℝ).symm
  pos := (riemannianMetricVectorSpace ℝ).pos
  isVonNBounded := (riemannianMetricVectorSpace ℝ).isVonNBounded
  contMDiff := (riemannianMetricVectorSpace ℝ).contMDiff.of_le le_top

private def lineConst (c : ℝ) : ContMDiffSection 𝓘(ℝ) ℝ ∞ (TangentSpace 𝓘(ℝ) : ℝ → Type _) where
  toFun _ := c
  contMDiff_toFun := by
    apply (contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ)).mpr
    exact contDiff_const

private theorem lineConst_one_parallel (x v : ℝ) :
    leviCivitaConnectionOfMetric standardLine (lineConst 1) x v = 0 := by
  have h := (leviCivitaConnectionOfMetric_isMetricCompatible standardLine).mvfderiv_inner v
    ((lineConst 1).contMDiff.mdifferentiable (by simp) x)
    ((lineConst 1).contMDiff.mdifferentiable (by simp) x)
  let a : ℝ := by exact leviCivitaConnectionOfMetric standardLine (lineConst 1) x v
  change mvfderiv 𝓘(ℝ) (fun _ : ℝ => (1 : ℝ) * 1) x v = 1 * a + a * 1 at h
  simp only [mvfderiv_const, one_mul, mul_one] at h
  change (0 : ℝ) = a + a at h
  change a = 0
  linarith

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem leviCivita_cylinderAxis (g : SmoothRiemannianMetric I M) (x : M × ℝ)
    (v : TangentSpace (I.prod 𝓘(ℝ)) x) :
    leviCivitaConnectionOfMetric (cylinderMetric g) cylinderAxis x v = 0 := by
  have h := leviCivita_productVectorField_apply g standardLine
    (0 : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) (lineConst 1) x v
  have hemetric : g.prod standardLine = cylinderMetric g := rfl
  rw [hemetric] at h
  have hefield : (productVectorField
      (0 : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) (lineConst 1) :
      ∀ y, TangentSpace (I.prod 𝓘(ℝ)) y) = cylinderAxis := rfl
  rw [hefield] at h
  change leviCivitaConnectionOfMetric (cylinderMetric g) cylinderAxis x v =
    (leviCivitaConnectionOfMetric g (0 : ∀ y, TangentSpace I y) x.1 v.1,
      leviCivitaConnectionOfMetric standardLine (lineConst 1) x.2 v.2) at h
  rw [h, lineConst_one_parallel]
  have hzero := (LeviCivita g).zero
  change leviCivitaConnectionOfMetric g (0 : ∀ y, TangentSpace I y) = 0 at hzero
  rw [hzero]
  rfl

theorem hessFun_height_cylinderMetric [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (x : M × ℝ)
    (v w : TangentSpace (I.prod 𝓘(ℝ)) x) :
    hessFun (cylinderMetric g) Prod.snd x v w = 0 := by
  rw [hessFun_eq_cov_grad _ contMDiff_snd]
  have hgrad : (fun y : M × ℝ => gradFun (cylinderMetric g) Prod.snd y) = cylinderAxis :=
    funext (gradFun_height_eq_cylinderAxis g)
  rw [hgrad]
  change (cylinderMetric g).inner x
    (leviCivitaConnectionOfMetric (cylinderMetric g) cylinderAxis x v) w = 0
  rw [leviCivita_cylinderAxis, map_zero, zero_apply]

end DifferentialGeometry.Geometry.Connection
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/Cylinder.lean ======

-- ====== begin DifferentialGeometry/Geometry/Operator/Cylinder.lean ======
section


set_option autoImplicit false
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Operator
variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {f : ℝ → ℝ}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
private theorem mvfderiv_comp_height (hf : ContDiff ℝ ∞ f) (x : M × ℝ)
    (v : TangentSpace (I.prod 𝓘(ℝ)) x) :
    mvfderiv (I.prod 𝓘(ℝ)) (fun y : M × ℝ => f y.2) x v = deriv f x.2 * v.2 := by
  have hd := (hf.differentiable (by simp)) x.2
  have h := mvfderiv_comp_apply (I := 𝓘(ℝ)) (I' := I.prod 𝓘(ℝ))
    (f := Prod.snd) (g := f) x hd.mdifferentiableAt mdifferentiableAt_snd v
  rw [mvfderiv_real_model_eq_fderiv, hd.hasDerivAt.hasFDerivAt.fderiv] at h
  rw [mfderiv_snd] at h
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at h
  change mvfderiv (I.prod 𝓘(ℝ)) (fun y : M × ℝ => f y.2) x v = v.2 * deriv f x.2 at h
  exact h.trans (mul_comm _ _)

theorem gradFun_comp_height_cylinderMetric (g : SmoothRiemannianMetric I M)
    (hf : ContDiff ℝ ∞ f) (x : M × ℝ) :
    gradFun (cylinderMetric g) (fun y : M × ℝ => f y.2) x =
      deriv f x.2 • cylinderAxis x := by
  have h := gradientFun_comp (cylinderMetric g)
    ((hf.differentiable (by simp)) x.2) mdifferentiableAt_snd
  simpa only [gradient_eq_gradFun, gradFun_height_eq_cylinderAxis] using h

theorem inner_gradFun_comp_height_cylinderMetric (g : SmoothRiemannianMetric I M)
    (hf : ContDiff ℝ ∞ f) (x : M × ℝ) :
    (cylinderMetric g).inner x (gradFun (cylinderMetric g) (fun y : M × ℝ => f y.2) x)
      (gradFun (cylinderMetric g) (fun y : M × ℝ => f y.2) x) = (deriv f x.2) ^ 2 := by
  rw [gradFun_comp_height_cylinderMetric g hf,
    ((cylinderMetric g).inner x).map_smul (deriv f x.2) (cylinderAxis x), smul_apply,
    ((cylinderMetric g).inner x (cylinderAxis x)).map_smul (deriv f x.2) (cylinderAxis x),
    cylinderMetric_axis_unit]
  simp only [smul_eq_mul, mul_one, pow_two]

private theorem cov_gradFun_comp_height (g : SmoothRiemannianMetric I M)
    (hf : ContDiff ℝ ∞ f) (x : M × ℝ) (v : TangentSpace (I.prod 𝓘(ℝ)) x) :
    (LeviCivita (cylinderMetric g)).toFun
      (fun y : M × ℝ => gradFun (cylinderMetric g) (fun p : M × ℝ => f p.2) y) x v =
        (deriv (deriv f) x.2 * v.2) • cylinderAxis x := by
  have hd := (contDiff_infty_iff_deriv.mp hf).2
  have haxis := (contMDiff_cylinderAxis (I := I) (M := M)).mdifferentiable (by simp) x
  have hcoeff : MDifferentiableAt (I.prod 𝓘(ℝ)) 𝓘(ℝ)
      (fun y : M × ℝ => deriv f y.2) x :=
    (hd.contMDiff.comp contMDiff_snd).mdifferentiable (by simp) x
  have hgrad : (fun y : M × ℝ => gradFun (cylinderMetric g) (fun p : M × ℝ => f p.2) y) =
      (fun y : M × ℝ => deriv f y.2) • cylinderAxis :=
    funext (gradFun_comp_height_cylinderMetric g hf)
  rw [hgrad]
  have h := congrArg (fun L => L v)
    ((LeviCivita (cylinderMetric g)).isCovariantDerivativeOnUniv.leibniz haxis hcoeff)
  change (LeviCivita (cylinderMetric g)).toFun
      ((fun y : M × ℝ => deriv f y.2) • cylinderAxis) x v = _ at h
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] at h
  change _ = deriv f x.2 •
      leviCivitaConnectionOfMetric (cylinderMetric g) cylinderAxis x v +
        mvfderiv (I.prod 𝓘(ℝ)) (fun y : M × ℝ => deriv f y.2) x v • cylinderAxis x at h
  rw [leviCivita_cylinderAxis, smul_zero, zero_add, mvfderiv_comp_height hd] at h
  exact h

theorem hessFun_comp_height_cylinderMetric [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (hf : ContDiff ℝ ∞ f) (x : M × ℝ)
    (v w : TangentSpace (I.prod 𝓘(ℝ)) x) :
    hessFun (cylinderMetric g) (fun y : M × ℝ => f y.2) x v w =
      deriv (deriv f) x.2 * v.2 * w.2 := by
  apply (hessFun_eq_cov_grad (cylinderMetric g)
    (show ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun y : M × ℝ => f y.2)
      from hf.contMDiff.comp contMDiff_snd) x v w).trans
  rw [cov_gradFun_comp_height g hf, map_smul, smul_apply, cylinderMetric_axis_inner]
  have hz : mvfderiv (I.prod 𝓘(ℝ)) Prod.snd x w = w.2 := by
    simpa using mvfderiv_comp_height (I := I) (f := id) contDiff_id x w
  rw [hz]
  rfl

private theorem laplacian_height (g : SmoothRiemannianMetric I M) (x : M × ℝ) :
    laplacian (LeviCivita (cylinderMetric g)) (cylinderMetric g) Prod.snd x = 0 := by
  have hgrad : gradientFun (cylinderMetric g) Prod.snd = cylinderAxis :=
    funext (gradFun_height_eq_cylinderAxis g)
  rw [laplacian, hgrad, divergence]
  have hz : (LeviCivita (cylinderMetric g)).toFun cylinderAxis x = 0 := by
    ext v
    exact leviCivita_cylinderAxis g x v
  rw [hz]
  exact map_zero _

theorem laplacian_comp_height_cylinderMetric (g : SmoothRiemannianMetric I M)
    (hf : ContDiff ℝ ∞ f) (x : M × ℝ) :
    laplacian (LeviCivita (cylinderMetric g)) (cylinderMetric g)
      (fun y : M × ℝ => f y.2) x = deriv (deriv f) x.2 := by
  have hd := (contDiff_infty_iff_deriv.mp hf).2
  have hs : MDiffAt (T% fun y : M × ℝ => gradientFun (cylinderMetric g) Prod.snd y) x := by
    simpa only [gradient_eq_gradFun, gradFun_height_eq_cylinderAxis] using
      (contMDiff_cylinderAxis (I := I) (M := M)).mdifferentiable (by simp) x
  have h := laplacian_comp (LeviCivita (cylinderMetric g)) (cylinderMetric g)
    (hf.differentiable (by simp)) ((hd.differentiable (by simp)) x.2)
    (fun _ => mdifferentiableAt_snd) hs
  rw [laplacian_height, gradient_eq_gradFun, gradFun_height_eq_cylinderAxis,
    cylinderMetric_axis_unit, mul_zero, zero_add, mul_one] at h
  exact h

theorem laplaceBeltrami_comp_height_cylinderMetric [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (hf : ContDiff ℝ ∞ f) (x : M × ℝ) :
    ΔG (cylinderMetric g) ⟨fun y : M × ℝ => f y.2, hf.contMDiff.comp contMDiff_snd⟩ x =
      deriv (deriv f) x.2 := by
  rw [← laplacian_levi_eq]
  exact laplacian_comp_height_cylinderMetric g hf x

end DifferentialGeometry.Geometry.Operator
end
end
-- ====== end DifferentialGeometry/Geometry/Operator/Cylinder.lean ======
