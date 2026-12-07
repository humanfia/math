import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.SurfaceCurvature
import Submission.Obl.SphereFlow__conformal_surface_rounding.Curvature

open Set Bundle CovariantDerivative LeanEval.Geometry.SphereTheorem
open scoped Topology Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

open Submission.Obl.SphereFlow__conformal_surface_rounding
open Submission.Obl.constant_curvature_sphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

/-- The conformal curvature formula allows a variable prescribed curvature. -/
theorem conformal_curvature_of_frame_hessian
    (hdim : Module.finrank ℝ E = 2) (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    {u K : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    [ContMDiffCovariantDerivative (confCov I cov u) ∞]
    (hL : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ∀ x : M, inner ℝ (X x) (X x) = 1 → inner ℝ (Y x) (Y x) = 1 →
        inner ℝ (X x) (Y x) = 0 →
      (mvfderiv I (fun y => mvfderiv I u y (X y)) x (X x) - mvfderiv I u x (cov X x (X x))) +
      (mvfderiv I (fun y => mvfderiv I u y (Y y)) x (Y x) - mvfderiv I u x (cov Y x (Y x))) =
        inner ℝ (curv cov X Y Y x) (X x) - K x * Real.exp (2 * u x))
    {X Y : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)))
    (hY : ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x))) (x : M)
    (hXX : (confMetric I u).inner x (X x) (X x) = 1)
    (hYY : (confMetric I u).inner x (Y x) (Y x) = 1)
    (hXY : (confMetric I u).inner x (X x) (Y x) = 0) :
    (confMetric I u).inner x (curv (confCov I cov u) X Y Y x) (X x) = K x := by
  let c := Real.exp (u x)
  let P : (y : M) → TangentSpace I y := c • X
  let Q : (y : M) → TangentSpace I y := c • Y
  have hc : c ≠ 0 := (Real.exp_pos (u x)).ne'
  have he : Real.exp (2 * u x) = c ^ 2 := by
    dsimp only [c]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hP : ContMDiff I I.tangent ∞ (fun y => TotalSpace.mk' E y (P y)) :=
    hX.const_smul_section
  have hQ : ContMDiff I I.tangent ∞ (fun y => TotalSpace.mk' E y (Q y)) :=
    hY.const_smul_section
  rw [confMetric_inner, he] at hXX hYY hXY ⊢
  have hPP : inner ℝ (P x) (P x) = 1 := by
    dsimp only [P, Pi.smul_apply]
    rw [real_inner_smul_left, real_inner_smul_right]
    nlinarith only [hXX]
  have hQQ : inner ℝ (Q x) (Q x) = 1 := by
    dsimp only [Q, Pi.smul_apply]
    rw [real_inner_smul_left, real_inner_smul_right]
    nlinarith only [hYY]
  have hPQ : inner ℝ (P x) (Q x) = 0 := by
    dsimp only [P, Q, Pi.smul_apply]
    rw [real_inner_smul_left, real_inner_smul_right]
    nlinarith only [hXY]
  have hcore := inner_curv_confCov cov htor hmet hu hP hQ x hPP hQQ hPQ
  have hpar := parseval_two hdim (P x) (Q x) (grad I u x) hPP hQQ hPQ
  rw [inner_grad, inner_grad, inner_grad] at hpar
  have hLap := hL P Q hP hQ x hPP hQQ hPQ
  rw [he] at hLap
  have htor' := confCov_torsion cov u htor
  have hscale : inner ℝ (curv (confCov I cov u) P Q Q x) (P x) =
      c ^ 4 * inner ℝ (curv (confCov I cov u) X Y Y x) (X x) := by
    rw [← curvatureForm_apply (confCov I cov u) htor' hP hQ hQ,
      ← curvatureForm_apply (confCov I cov u) htor' hX hY hY]
    dsimp only [P, Q, Pi.smul_apply]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  have hz : c ^ 2 * (c ^ 2 * inner ℝ (curv (confCov I cov u) X Y Y x) (X x) - K x) = 0 := by
    linear_combination hcore - hscale - hLap - hpar
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (pow_ne_zero 2 hc))

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
