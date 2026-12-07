import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Ricci

/-! Classical short-time existence in dimension at most one. In those dimensions
alternation forces every curvature representative to vanish. -/

open Bundle
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- Every representative of the geometric curvature is alternating in its first
two arguments. Only the repeated-argument form is needed below. -/
lemma GeometryWitness.curvature_self
    {g : RiemannianMetric (TangentSpace I : M → Type _)}
    {c : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}
    (h : GeometryWitness g c R) (x : M) (u w : E) : R x u u w = 0 := by
  let X := smoothExtension (I := I) x u
  let Z := smoothExtension (I := I) x w
  have hcurv := h.2.2.2 X X Z X.contMDiff X.contMDiff Z.contMDiff x
  simp only [X, Z, smoothExtension_apply] at hcurv
  rw [hcurv]
  simp [LeanEval.Geometry.SphereTheorem.curv, VectorField.mlieBracket_self] <;> rfl

/-- The curvature tensor vanishes whenever the tangent dimension is at most one. -/
lemma GeometryWitness.curvature_zero_of_finrank_le_one
    {g : RiemannianMetric (TangentSpace I : M → Type _)}
    {c : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}
    (h : GeometryWitness g c R) (hdim : Module.finrank ℝ E ≤ 1) : R = 0 := by
  obtain ⟨e, he⟩ := finrank_le_one_iff.mp hdim
  funext x
  ext u v w
  obtain ⟨a, rfl⟩ := he u
  obtain ⟨b, rfl⟩ := he v
  simp only [map_smul, LinearMap.smul_apply,
    h.curvature_self, smul_zero, Pi.zero_apply, LinearMap.zero_apply]

variable [I.Boundaryless] [CompactSpace M]

lemma ricciForm_zero_of_finrank_le_one
    (g : RiemannianMetric (TangentSpace I : M → Type _)) (hg : SmoothMetric g)
    (hdim : Module.finrank ℝ E ≤ 1) (x : M) (v : TangentSpace I x) :
    ricciForm g hg x v = 0 := by
  unfold ricciForm
  rw [(metricGeometry g hg).property.curvature_zero_of_finrank_le_one hdim]
  have hz : (((0 : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E).flip v).flip v) = 0 := by
    ext u
    rfl
  simpa only [Pi.zero_apply, hz, map_zero]

/-- The full frozen flow conclusion holds in dimensions zero and one. -/
theorem short_time_of_finrank_le_one
    (g₀ : RiemannianMetric (TangentSpace I : M → Type _)) (hg₀ : SmoothMetric g₀)
    (hdim : Module.finrank ℝ E ≤ 1) :
    ∃ (T : ℝ) (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
      (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
      (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E),
      0 < T ∧ g 0 = g₀ ∧ ClassicalFlow T g c R :=
  short_time_of_ricci_zero g₀ hg₀ (ricciForm_zero_of_finrank_le_one g₀ hg₀ hdim)

end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
