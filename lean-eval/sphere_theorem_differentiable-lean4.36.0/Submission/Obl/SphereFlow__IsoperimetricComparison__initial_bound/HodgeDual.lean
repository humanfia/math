import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.ExteriorDual

open Set Filter Bundle VectorField CovariantDerivative LeanEval.Geometry.SphereTheorem
open scoped Topology Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound

open Submission.Obl.constant_curvature_sphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

theorem contMDiffOn_direction {U : Set M} (hU : IsOpen U)
    {v : M → ℝ} (hv : ContMDiff I 𝓘(ℝ) ∞ v)
    {X : (x : M) → TangentSpace I x}
    (hX : ContMDiffOn I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) U) :
    ContMDiffOn I 𝓘(ℝ) ∞ (fun x => mvfderiv I v x (X x)) U := by
  have ht := hv.contMDiff_tangentMap (m := ∞) (by simp)
  exact (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ)).comp_contMDiffOn
    (ht.comp_contMDiffOn hX)

/-- The metric dual of the Hodge dual of a scalar differential. -/
noncomputable def hodgeDual {U : Set M} (s : SurfaceFrame (I := I) U) (v : M → ℝ)
    (x : M) : TangentSpace I x :=
  mvfderiv I v x (s.first x) • s.second x - mvfderiv I v x (s.second x) • s.first x

theorem contMDiffOn_hodgeDual {U : Set M} (hU : IsOpen U)
    (s : SurfaceFrame (I := I) U) {v : M → ℝ} (hv : ContMDiff I 𝓘(ℝ) ∞ v) :
    ContMDiffOn I I.tangent ∞ (fun x => TotalSpace.mk' E x (hodgeDual s v x)) U :=
  ((contMDiffOn_direction hU hv s.smooth_first).smul_section s.smooth_second).sub_section
    ((contMDiffOn_direction hU hv s.smooth_second).smul_section s.smooth_first)

lemma hodgeDual_inner {U : Set M} (s : SurfaceFrame (I := I) U) (v : M → ℝ)
    (x : M) (w : TangentSpace I x) :
    inner ℝ (hodgeDual s v x) w = mvfderiv I v x (s.first x) * inner ℝ (s.second x) w -
      mvfderiv I v x (s.second x) * inner ℝ (s.first x) w := by
  simp only [hodgeDual, inner_sub_left, real_inner_smul_left]

noncomputable def frameLaplacian
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {U : Set M} (s : SurfaceFrame (I := I) U) (v : M → ℝ) (x : M) : ℝ :=
  (mvfderiv I (fun y => mvfderiv I v y (s.first y)) x (s.first x) -
    mvfderiv I v x (cov s.first x (s.first x))) +
  (mvfderiv I (fun y => mvfderiv I v y (s.second y)) x (s.second x) -
    mvfderiv I v x (cov s.second x (s.second x)))

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

/-- Exterior differentiation of the Hodge dual is the scalar Laplacian times
the oriented area form. -/
theorem metricCurl_hodgeDual (hdim : Module.finrank ℝ E = 2)
    (hmet : IsMetricCompatible cov) {U : Set M} (hU : IsOpen U)
    (s : SurfaceFrame (I := I) U) {v : M → ℝ} (hv : ContMDiff I 𝓘(ℝ) ∞ v)
    {x : M} (hx : x ∈ U) :
    metricCurl cov (hodgeDual s v) x (s.first x) (s.second x) = frameLaplacian cov s v x := by
  have hX := (s.smooth_first.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hY := (s.smooth_second.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have ha := ((contMDiffOn_direction hU hv s.smooth_first).contMDiffAt
    (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hb := ((contMDiffOn_direction hU hv s.smooth_second).contMDiffAt
    (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hcov : cov (hodgeDual s v) x =
      (mvfderiv I (fun y => mvfderiv I v y (s.first y)) x).smulRight (s.second x) +
        mvfderiv I v x (s.first x) • cov s.second x -
      ((mvfderiv I (fun y => mvfderiv I v y (s.second y)) x).smulRight (s.first x) +
        mvfderiv I v x (s.second x) • cov s.first x) := by
    change cov ((fun y => mvfderiv I v y (s.first y)) • s.second -
      (fun y => mvfderiv I v y (s.second y)) • s.first) x = _
    rw [cov_sub cov (ha.smul_section hY) (hb.smul_section hX)]
    rw [cov.isCovariantDerivativeOnUniv.leibniz hY ha,
      cov.isCovariantDerivativeOnUniv.leibniz hX hb]
    abel
  have hXY : inner ℝ (s.second x) (s.first x) = 0 := by
    rw [real_inner_comm (s.first x) (s.second x)]
    exact (s.orthonormal x hx).2.2
  unfold metricCurl frameLaplacian
  rw [hcov, (s.cov_first_second cov hdim hmet hU hx (s.first x)).1,
    (s.cov_first_second cov hdim hmet hU hx (s.second x)).2]
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    inner_sub_left, inner_add_left, real_inner_smul_left, map_smul, smul_eq_mul,
    (s.orthonormal x hx).1, (s.orthonormal x hx).2.1, (s.orthonormal x hx).2.2, hXY]
  have hXX := (s.cov_first_second cov hdim hmet hU hx (s.first x)).1
  have hYY := (s.cov_first_second cov hdim hmet hU hx (s.second x)).2
  have hYX := (s.cov_first_second cov hdim hmet hU hx (s.first x)).2
  have hXY' := (s.cov_first_second cov hdim hmet hU hx (s.second x)).1
  rw [hXX, hYY, hYX, hXY']
  simp only [real_inner_smul_left, (s.orthonormal x hx).1, (s.orthonormal x hx).2.1,
    (s.orthonormal x hx).2.2, hXY]
  ring

end Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
