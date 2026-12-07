import Submission.Obl.constant_curvature_sphere.LocalMetric
import Submission.Obl.constant_curvature_sphere.Constancy

open Bundle CovariantDerivative LeanEval.Geometry.SphereTheorem Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.constant_curvature_sphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]

/-- A solution of the spherical parallel-section equations on a set. -/
structure LocalSphericalPair (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (U : Set M) where
  scalar : M → ℝ
  vector : ∀ x : M, TangentSpace I x
  scalar_smooth : ContMDiffOn I 𝓘(ℝ) ∞ scalar U
  vector_smooth : ContMDiffOn I I.tangent ∞ (T% vector) U
  scalar_deriv : ∀ x ∈ U, ∀ w : TangentSpace I x, mvfderiv I scalar x w = inner ℝ w (vector x)
  vector_deriv : ∀ x ∈ U, ∀ w : TangentSpace I x, cov vector x w = -scalar x • w

namespace LocalSphericalPair

variable {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} {U V : Set M}

/-- Restrict the equations to a smaller set. -/
def restrict (p : LocalSphericalPair cov U) (hVU : V ⊆ U) : LocalSphericalPair cov V where
  scalar := p.scalar
  vector := p.vector
  scalar_smooth := p.scalar_smooth.mono hVU
  vector_smooth := p.vector_smooth.mono hVU
  scalar_deriv := fun x hx ↦ p.scalar_deriv x (hVU hx)
  vector_deriv := fun x hx ↦ p.vector_deriv x (hVU hx)

/-- Difference of local solutions on an open set. -/
noncomputable def sub (p q : LocalSphericalPair cov U) (hU : IsOpen U) : LocalSphericalPair cov U where
  scalar := p.scalar - q.scalar
  vector := p.vector - q.vector
  scalar_smooth := p.scalar_smooth.sub q.scalar_smooth
  vector_smooth := p.vector_smooth.sub_section q.vector_smooth
  scalar_deriv := by
    intro x hx w
    have hp := (p.scalar_smooth.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
    have hq := (q.scalar_smooth.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
    rw [mvfderiv_sub hp hq]
    simp only [sub_apply, p.scalar_deriv x hx, q.scalar_deriv x hx, Pi.sub_apply, inner_sub_right]
  vector_deriv := by
    intro x hx w
    have hp := (p.vector_smooth.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
    have hq := (q.vector_smooth.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
    have hn := ((q.vector_smooth.const_smul_section (a := (-1 : ℝ))).contMDiffAt
      (hU.mem_nhds hx)).mdifferentiableAt (by simp)
    have he : p.vector - q.vector = p.vector + (-1 : ℝ) • q.vector := by
      ext y
      simp [sub_eq_add_neg]
    rw [he, cov.isCovariantDerivativeOnUniv.add hp hn,
      cov.isCovariantDerivativeOnUniv.smul_const (-1) hq]
    simp only [add_apply, smul_apply, p.vector_deriv x hx, q.vector_deriv x hx, Pi.sub_apply]
    module

/-- Squared length in the spherical bundle. -/
noncomputable def energy (p : LocalSphericalPair cov U) (x : M) : ℝ :=
  p.scalar x * p.scalar x + inner ℝ (p.vector x) (p.vector x)

variable [FiniteDimensional ℝ E] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- The spherical length of a local parallel section is smooth. -/
theorem energy_smooth (p : LocalSphericalPair cov U) (hU : IsOpen U) :
    ContMDiffOn I 𝓘(ℝ) ∞ p.energy U :=
  (p.scalar_smooth.mul p.scalar_smooth).add
    (contMDiffOn_inner_fields hU p.vector_smooth p.vector_smooth)

/-- Metric compatibility conserves spherical length. -/
theorem energy_deriv (hmet : IsMetricCompatible cov) (p : LocalSphericalPair cov U)
    (hU : IsOpen U) {x : M} (hx : x ∈ U) : mvfderiv I p.energy x = 0 := by
  have hp := (p.scalar_smooth.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hi := ((contMDiffOn_inner_fields hU p.vector_smooth p.vector_smooth).contMDiffAt
    (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  change mvfderiv I (p.scalar * p.scalar + (fun y ↦ inner ℝ (p.vector y) (p.vector y))) x = 0
  rw [mvfderiv_add (hp.mul hp) hi, mvfderiv_mul hp hp]
  ext w
  simp only [add_apply, smul_apply, smul_eq_mul, p.scalar_deriv x hx,
    metricCompatible_on cov hmet hU p.vector_smooth p.vector_smooth hx,
    p.vector_deriv x hx, real_inner_smul_left, real_inner_smul_right, zero_apply]
  rw [real_inner_comm (p.vector x) w]
  ring

variable [I.Boundaryless]

/-- A local parallel section vanishing at a point vanishes as a germ. -/
theorem eventually_zero (hmet : IsMetricCompatible cov) (p : LocalSphericalPair cov U)
    (hU : IsOpen U) {x : M} (hx : x ∈ U) (hs : p.scalar x = 0) (hv : p.vector x = 0) :
    ∀ᶠ y in 𝓝 x, p.scalar y = 0 ∧ p.vector y = 0 := by
  have he := eventually_eq_of_mvfderiv_eq_zero_on hU (p.energy_smooth hU)
    (fun y hy ↦ p.energy_deriv hmet hU hy) hx
  have he₀ : p.energy x = 0 := by simp [energy, hs, hv]
  filter_upwards [he] with y hy
  rw [he₀] at hy
  change p.scalar y * p.scalar y + inner ℝ (p.vector y) (p.vector y) = 0 at hy
  have hi := real_inner_self_nonneg (x := p.vector y)
  have hsq : p.scalar y ^ 2 = 0 := by nlinarith [sq_nonneg (p.scalar y)]
  have hs' : p.scalar y = 0 := sq_eq_zero_iff.mp hsq
  refine ⟨hs', ?_⟩
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  simpa only [hs', zero_mul, zero_add] using hy

/-- Uniqueness of local parallel sections from their value at a point. -/
theorem eventuallyEq (hmet : IsMetricCompatible cov) (p q : LocalSphericalPair cov U)
    (hU : IsOpen U) {x : M} (hx : x ∈ U) (hs : p.scalar x = q.scalar x)
    (hv : p.vector x = q.vector x) :
    ∀ᶠ y in 𝓝 x, p.scalar y = q.scalar y ∧ p.vector y = q.vector y := by
  have hh := (p.sub q hU).eventually_zero hmet hU hx
    (by change p.scalar x - q.scalar x = 0; exact sub_eq_zero.mpr hs)
    (by change p.vector x - q.vector x = 0; exact sub_eq_zero.mpr hv)
  filter_upwards [hh] with y hy
  exact ⟨sub_eq_zero.mp hy.1, sub_eq_zero.mp hy.2⟩

end LocalSphericalPair
end Submission.Obl.constant_curvature_sphere
