import Submission.Obl.constant_curvature_sphere.MetricCurvature

open Bundle CovariantDerivative VectorField LeanEval.Geometry.SphereTheorem
open scoped Manifold ContDiff

namespace Submission.Obl.constant_curvature_sphere

section Extension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- A linear choice of global smooth extensions of all vectors in one tangent fiber. -/
noncomputable def linearSmoothExtension (x : M) :
    TangentSpace I x →ₗ[ℝ] (∀ y : M, TangentSpace I y) :=
  (Module.finBasis ℝ (TangentSpace I x)).constr ℝ fun i ↦
    (Submission.Seed.SphereBridge.exists_smooth_vectorField_eq
      ((Module.finBasis ℝ (TangentSpace I x)) i)).choose

theorem contMDiff_linearSmoothExtension (x : M) (v : TangentSpace I x) :
    ContMDiff I I.tangent ∞ (T% (linearSmoothExtension x v)) := by
  unfold linearSmoothExtension
  rw [Module.Basis.constr_apply_fintype]
  simp only [Finset.sum_apply]
  apply ContMDiff.sum_section
  intro i _
  exact contMDiff_const.smul_section
    (Submission.Seed.SphereBridge.exists_smooth_vectorField_eq
      ((Module.finBasis ℝ (TangentSpace I x)) i)).choose_spec.1

theorem linearSmoothExtension_self (x : M) (v : TangentSpace I x) :
    linearSmoothExtension x v x = v := by
  unfold linearSmoothExtension
  rw [Module.Basis.constr_apply_fintype]
  simp only [Finset.sum_apply, Pi.smul_apply]
  simp_rw [(Submission.Seed.SphereBridge.exists_smooth_vectorField_eq _).choose_spec.2]
  exact (Module.finBasis ℝ (TangentSpace I x)).sum_equivFun v

end Extension

section Tensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

/-- The metric curvature tensor as a four-linear form on a tangent fiber. -/
noncomputable def curvatureForm (htor : cov.torsion = 0) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ := by
  let L := linearSmoothExtension (I := I) x
  have hL (a : TangentSpace I x) : ContMDiff I I.tangent ∞ (T% (L a)) :=
    contMDiff_linearSmoothExtension x a
  have hdL (a : TangentSpace I x) : MDifferentiableAt I I.tangent (T% (L a)) x :=
    (hL a x).mdifferentiableAt (by simp)
  let T (a b : TangentSpace I x) : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun c d ↦ inner ℝ (curv cov (L a) (L b) (L c) x) d)
      (fun c c' d ↦ by
        rw [map_add, curv_add_third cov htor (hL a) (hL b) (hL c) (hL c'), inner_add_left])
      (fun t c d ↦ by
        rw [map_smul, curv_smul_third cov htor (hL a) (hL b) (hL c), real_inner_smul_left]
        rfl)
      (fun c d d' ↦ inner_add_right _ _ _)
      (fun t c d ↦ by rw [real_inner_smul_right]; rfl)
  refine LinearMap.mk₂ ℝ T ?_ ?_ ?_ ?_
  · intro a a' b
    ext c d
    simp only [T, LinearMap.mk₂_apply, LinearMap.add_apply, map_add]
    rw [(tensorial_curv_first cov (L b) (hL c) x).add (hdL a) (hdL a'), inner_add_left]
  · intro t a b
    ext c d
    simp only [T, LinearMap.mk₂_apply, LinearMap.smul_apply, map_smul, smul_eq_mul]
    have hs : curv cov (t • L a) (L b) (L c) x = t • curv cov (L a) (L b) (L c) x := by
      simpa only [Pi.smul_def, Pi.smul_def'] using
        (tensorial_curv_first cov (L b) (hL c) x).smul
          (f := fun _ ↦ t) mdifferentiableAt_const (hdL a)
    rw [hs, real_inner_smul_left]
  · intro a b b'
    ext c d
    simp only [T, LinearMap.mk₂_apply, LinearMap.add_apply, map_add]
    rw [(tensorial_curv_second cov (L a) (hL c) x).add (hdL b) (hdL b'), inner_add_left]
  · intro t a b
    ext c d
    simp only [T, LinearMap.mk₂_apply, LinearMap.smul_apply, map_smul, smul_eq_mul]
    have hs : curv cov (L a) (t • L b) (L c) x = t • curv cov (L a) (L b) (L c) x := by
      simpa only [Pi.smul_def, Pi.smul_def'] using
        (tensorial_curv_second cov (L a) (hL c) x).smul
          (f := fun _ ↦ t) mdifferentiableAt_const (hdL b)
    rw [hs, real_inner_smul_left]

/-- Evaluation of the pointwise four-linear form on smooth vector fields. -/
theorem curvatureForm_apply (htor : cov.torsion = 0)
    {X Y Z : ∀ x : M, TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (T% X))
    (hY : ContMDiff I I.tangent ∞ (T% Y))
    (hZ : ContMDiff I I.tangent ∞ (T% Z)) (x : M) (w : TangentSpace I x) :
    curvatureForm cov htor x (X x) (Y x) (Z x) w = inner ℝ (curv cov X Y Z x) w := by
  change inner ℝ (curv cov (linearSmoothExtension x (X x))
    (linearSmoothExtension x (Y x)) (linearSmoothExtension x (Z x)) x) w = _
  rw [curv_congr cov htor (contMDiff_linearSmoothExtension x (X x)) hX
    (contMDiff_linearSmoothExtension x (Y x)) hY
    (contMDiff_linearSmoothExtension x (Z x)) hZ
    (linearSmoothExtension_self x _) (linearSmoothExtension_self x _)
    (linearSmoothExtension_self x _)]

variable [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- Sectional curvature one identifies the entire pointwise curvature tensor. -/
theorem curvatureForm_eq_round (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hK : ∀ (X Y : ∀ y : M, TangentSpace I y),
      ContMDiff I I.tangent ∞ (T% X) → ContMDiff I I.tangent ∞ (T% Y) →
      ∀ x, inner ℝ (X x) (X x) = 1 → inner ℝ (Y x) (Y x) = 1 →
      inner ℝ (X x) (Y x) = 0 → inner ℝ (curv cov X Y Y x) (X x) = 1) (x : M) :
    curvatureForm cov htor x = roundCurvatureForm := by
  let L := linearSmoothExtension (I := I) x
  have hL (v : TangentSpace I x) := contMDiff_linearSmoothExtension (I := I) x v
  have heL (v : TangentSpace I x) : L v x = v := linearSmoothExtension_self x v
  apply curvature_eq_round_of_orthonormal_one
  · intro a b c d
    change inner ℝ (curv cov (L a) (L b) (L c) x) d =
      -inner ℝ (curv cov (L b) (L a) (L c) x) d
    rw [curv_swap cov (L a) (L b), inner_neg_left]
  · intro a b c d
    change inner ℝ (curv cov (L a) (L b) (L c) x) d =
      -inner ℝ (curv cov (L a) (L b) (L d) x) c
    simpa only [L, linearSmoothExtension_self] using
      inner_curv_skew_last cov hmet htor (hL a) (hL b) (hL c) (hL d) x
  · intro a b c d
    change inner ℝ (curv cov (L a) (L b) (L c) x) d +
      inner ℝ (curv cov (L b) (L c) (L a) x) d +
      inner ℝ (curv cov (L c) (L a) (L b) x) d = 0
    have h := congrArg (fun v : TangentSpace I x ↦ inner ℝ v d)
      (curv_first_bianchi cov htor (hL a) (hL b) (hL c) x)
    simpa only [inner_add_left, inner_zero_left] using h
  · intro a b ha hb hab
    change inner ℝ (curv cov (L a) (L b) (L b) x) a = 1
    have haa : inner ℝ (L a x) (L a x) = 1 := by simpa only [heL] using ha
    have hbb : inner ℝ (L b x) (L b x) = 1 := by simpa only [heL] using hb
    have habb : inner ℝ (L a x) (L b x) = 0 := by simpa only [heL] using hab
    simpa only [heL] using hK (L a) (L b) (hL a) (hL b) x haa hbb habb

/-- The vector-valued curvature identity of a unit sphere, under the weak sectional test. -/
theorem curv_eq_round (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hK : ∀ (X Y : ∀ y : M, TangentSpace I y),
      ContMDiff I I.tangent ∞ (T% X) → ContMDiff I I.tangent ∞ (T% Y) →
      ∀ x, inner ℝ (X x) (X x) = 1 → inner ℝ (Y x) (Y x) = 1 →
      inner ℝ (X x) (Y x) = 0 → inner ℝ (curv cov X Y Y x) (X x) = 1)
    {X Y Z : ∀ y : M, TangentSpace I y}
    (hX : ContMDiff I I.tangent ∞ (T% X))
    (hY : ContMDiff I I.tangent ∞ (T% Y))
    (hZ : ContMDiff I I.tangent ∞ (T% Z)) (x : M) :
    curv cov X Y Z x = inner ℝ (Y x) (Z x) • X x - inner ℝ (X x) (Z x) • Y x := by
  apply ext_inner_right ℝ
  intro w
  rw [← curvatureForm_apply cov htor hX hY hZ x w,
    curvatureForm_eq_round cov htor hmet hK, roundCurvatureForm_apply,
    inner_sub_left, real_inner_smul_left, real_inner_smul_left]

end Tensor

section WeakMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Constant sectional curvature one implies the full curvature formula, with the original
weak smoothness hypothesis on the metric. -/
theorem curv_eq_of_sectional_curvature_one
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ∀ X Y : ∀ y : M, TangentSpace I y,
      ContMDiff I I.tangent ∞ (T% X) → ContMDiff I I.tangent ∞ (T% Y) →
      ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ g.inner y (X y) (Y y)))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : ContMDiffCovariantDerivative cov ∞) (htor : cov.torsion = 0)
    (hmet : @IsMetricCompatible E _ _ H _ I M _ _ _ ⟨g⟩ cov)
    (hK : ∀ (X Y : ∀ y : M, TangentSpace I y),
      ContMDiff I I.tangent ∞ (T% X) → ContMDiff I I.tangent ∞ (T% Y) →
      ∀ x, g.inner x (X x) (X x) = 1 → g.inner x (Y x) (Y x) = 1 →
      g.inner x (X x) (Y x) = 0 → g.inner x (curv cov X Y Y x) (X x) = 1)
    (X Y Z : ∀ y : M, TangentSpace I y)
    (hX : ContMDiff I I.tangent ∞ (T% X))
    (hY : ContMDiff I I.tangent ∞ (T% Y))
    (hZ : ContMDiff I I.tangent ∞ (T% Z)) (x : M) :
    curv cov X Y Z x = g.inner x (Y x) (Z x) • X x - g.inner x (X x) (Z x) • Y x := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  let := smooth_tangentMetric_of_weak g hg
  let := hcov
  exact curv_eq_round cov htor hmet hK hX hY hZ x

end WeakMetric

end Submission.Obl.constant_curvature_sphere
