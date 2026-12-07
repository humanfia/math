import Submission.Obl.constant_curvature_sphere.WeakMetric
import Submission.Obl.constant_curvature_sphere.Constancy
import ChallengeDeps

open Bundle CovariantDerivative LeanEval.Geometry.SphereTheorem
open scoped Manifold ContDiff

namespace Submission.Obl.constant_curvature_sphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]

/-- A parallel section of the spherical connection on the direct sum of the trivial line
bundle with the tangent bundle. -/
structure SphericalPair (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) where
  scalar : M → ℝ
  vector : ∀ x : M, TangentSpace I x
  scalar_smooth : ContMDiff I 𝓘(ℝ) ∞ scalar
  vector_smooth : ContMDiff I I.tangent ∞ (T% vector)
  scalar_deriv : ∀ x v, mvfderiv I scalar x v = inner ℝ v (vector x)
  vector_deriv : ∀ x v, cov vector x v = -scalar x • v

namespace SphericalPair

variable {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

/-- The value of a spherical pair, with the direct-sum inner product. -/
def value (p : SphericalPair cov) (x : M) : WithLp 2 (ℝ × TangentSpace I x) :=
  WithLp.toLp 2 (p.scalar x, p.vector x)

theorem inner_value (p q : SphericalPair cov) (x : M) :
    inner ℝ (p.value x) (q.value x) =
      p.scalar x * q.scalar x + inner ℝ (p.vector x) (q.vector x) := by
  simp only [value, WithLp.prod_inner_apply, RCLike.inner_apply, conj_trivial]
  ring

variable [FiniteDimensional ℝ E] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- Pairing two spherical parallel sections has zero differential. -/
theorem mvfderiv_inner_value (hmet : IsMetricCompatible cov) (p q : SphericalPair cov) (x : M) :
    mvfderiv I (fun y ↦ inner ℝ (p.value y) (q.value y)) x = 0 := by
  simp_rw [inner_value]
  have hinner : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ inner ℝ (p.vector y) (q.vector y)) :=
    (isContMDiffRiemannianBundle_iff_inner (I := I) (F := E) (V := TangentSpace I)).mp
      inferInstance _ _ p.vector_smooth q.vector_smooth
  have hp := (p.scalar_smooth x).mdifferentiableAt (by simp)
  have hq := (q.scalar_smooth x).mdifferentiableAt (by simp)
  have hi := (hinner x).mdifferentiableAt (by simp)
  change mvfderiv I ((p.scalar * q.scalar) +
    (fun y ↦ inner ℝ (p.vector y) (q.vector y))) x = 0
  rw [mvfderiv_add (hp.mul hq) hi, mvfderiv_mul hp hq]
  ext v
  simp only [add_apply, smul_apply, smul_eq_mul, p.scalar_deriv, q.scalar_deriv,
    hmet _ _ p.vector_smooth q.vector_smooth, p.vector_deriv, q.vector_deriv,
    real_inner_smul_left, real_inner_smul_right, zero_apply]
  rw [real_inner_comm v (p.vector x)]
  ring

/-- The direct-sum inner product of two spherical parallel sections is constant. -/
theorem inner_value_eq [I.Boundaryless] [PreconnectedSpace M]
    (hmet : IsMetricCompatible cov) (p q : SphericalPair cov) (x y : M) :
    inner ℝ (p.value x) (q.value x) = inner ℝ (p.value y) (q.value y) := by
  have hs : ContMDiff I 𝓘(ℝ) ∞ (fun z ↦ inner ℝ (p.value z) (q.value z)) := by
    simp_rw [inner_value]
    apply (p.scalar_smooth.mul q.scalar_smooth).add
    exact (isContMDiffRiemannianBundle_iff_inner (I := I) (F := E) (V := TangentSpace I)).mp
      inferInstance _ _ p.vector_smooth q.vector_smooth
  exact eq_of_mvfderiv_eq_zero (hs.mdifferentiable (by simp)) (mvfderiv_inner_value hmet p q) x y

end SphericalPair

end Submission.Obl.constant_curvature_sphere
