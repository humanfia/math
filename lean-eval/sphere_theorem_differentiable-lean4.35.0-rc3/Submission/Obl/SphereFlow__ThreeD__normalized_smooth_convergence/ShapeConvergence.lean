import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.Anisotropy
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.EndpointRates

/-!
# Convergence of ratios of diagonal metric pairings

The supplied pinching estimate controls the difference of logarithmic derivatives
of any two nonzero directions at the same point by an integrable power. Thus their
logarithmic ratio converges, uniformly over points and directions. This controls
the conformal shape without asserting convergence of the scalar scale.
-/

open Set Filter
open scoped Topology

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

section Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The trace quadratic form scales quadratically. -/
lemma trace_quadratic_smul (R : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (a : ℝ) (v : E) :
    LinearMap.trace ℝ E ((R.flip (a • v)).flip (a • v)) =
      a * a * LinearMap.trace ℝ E ((R.flip v).flip v) := by
  have he : ((R.flip (a • v)).flip (a • v)) =
      (a * a) • ((R.flip v).flip v) := by
    ext u
    simp [LinearMap.flip_apply, smul_smul]
  rw [he, map_smul, smul_eq_mul]

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Unit normalization of a nonzero tangent vector and its trace value. -/
lemma exists_unit_with_trace_quotient
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (R : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (x : M) (v : TangentSpace I x) (hv : v ≠ 0) :
    ∃ u : TangentSpace I x, g.inner x u u = 1 ∧
      LinearMap.trace ℝ E ((R.flip u).flip u) =
        LinearMap.trace ℝ E ((R.flip v).flip v) / g.inner x v v := by
  have hp : 0 < g.inner x v v := g.pos x v hv
  have hss : Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x v v) = g.inner x v v :=
    Real.mul_self_sqrt hp.le
  refine ⟨(Real.sqrt (g.inner x v v))⁻¹ • v, ?_, ?_⟩
  · simp only [map_smul, smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← mul_inv, hss, inv_mul_cancel₀ hp.ne']
  · calc
      _ = (Real.sqrt (g.inner x v v))⁻¹ * (Real.sqrt (g.inner x v v))⁻¹ *
          LinearMap.trace ℝ E ((R.flip v).flip v) := trace_quadratic_smul R _ v
      _ = _ := by rw [← mul_inv, hss]; ring

/-- An anisotropy estimate for unit directions controls the difference of the
logarithmic time derivatives of two arbitrary nonzero directions. -/
lemma log_ratio_derivative_bound_of_anisotropy
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (R : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (x : M) {d K α : ℝ} (hd : 0 < d)
    (haniso : ∀ u w : TangentSpace I x, g.inner x u u = 1 → g.inner x w w = 1 →
      |2 * d * LinearMap.trace ℝ E ((R.flip u).flip u) -
          2 * d * LinearMap.trace ℝ E ((R.flip w).flip w)| ≤ K * d ^ α)
    (v w : TangentSpace I x) (hv : v ≠ 0) (hw : w ≠ 0) :
    |(-2 * LinearMap.trace ℝ E ((R.flip v).flip v)) / g.inner x v v -
        (-2 * LinearMap.trace ℝ E ((R.flip w).flip w)) / g.inner x w w| ≤
      K * d ^ (α - 1) := by
  obtain ⟨u, hu, hQu⟩ := exists_unit_with_trace_quotient g R x v hv
  obtain ⟨z, hz, hQz⟩ := exists_unit_with_trace_quotient g R x w hw
  have h := haniso u z hu hz
  rw [hQu, hQz] at h
  have he : (-2 * LinearMap.trace ℝ E ((R.flip v).flip v)) / g.inner x v v -
        (-2 * LinearMap.trace ℝ E ((R.flip w).flip w)) / g.inner x w w =
      -(2 * d * (LinearMap.trace ℝ E ((R.flip v).flip v) / g.inner x v v) -
        2 * d * (LinearMap.trace ℝ E ((R.flip w).flip w) / g.inner x w w)) / d := by
    field_simp
    ring
  rw [he, abs_div, abs_neg, abs_of_pos hd]
  calc
    _ ≤ (K * d ^ α) / d := div_le_div_of_nonneg_right h hd.le
    _ = K * d ^ (α - 1) := by rw [Real.rpow_sub_one hd.ne']; ring

end Algebra

section Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The logarithmic ratios of diagonal pairings converge uniformly on all pairs
of nonzero tangent vectors at the same point, with a positive-power rate. -/
theorem exists_uniform_log_ratio_limit
    (T : ℝ) (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)
    (hdim : Module.finrank ℝ E = 3)
    (hflow : ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
      HasDerivWithinAt (fun s => (g s).inner x v v)
        (-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v)) (Ico 0 T) t)
    {δ C : ℝ} (hδ : 0 < δ)
    (hpin : ∀ t ∈ Ico 0 T, ∀ x (v w : TangentSpace I x),
      (g t).inner x v v = 1 → (g t).inner x w w = 1 →
      |LinearMap.trace ℝ E (((R t x).flip v).flip v) -
          LinearMap.trace ℝ E (((R t x).flip w).flip w)| ≤
        C * LinearMap.trace ℝ E (((R t x).flip w).flip w) ^ (1 - δ))
    (hsec : ∀ ε : ℝ, 0 < ε → ∃ t₀ ∈ Ico 0 T,
      ∀ t ∈ Ico t₀ T, ∀ x (u v : TangentSpace I x),
        |4 * (T - t) * (g t).inner x (R t x u v v) u -
            ((g t).inner x u u * (g t).inner x v v - (g t).inner x u v ^ 2)| ≤
          ε * ((g t).inner x u u * (g t).inner x v v)) :
    ∃ a A α : ℝ, a ∈ Ico 0 T ∧ 0 ≤ A ∧ 0 < α ∧
      ∃ L : ((x : M) × (TangentSpace I x × TangentSpace I x)) → ℝ,
        TendstoUniformlyOn (fun t p =>
          Real.log ((g t).inner p.1 p.2.1 p.2.1) - Real.log ((g t).inner p.1 p.2.2 p.2.2))
          L (𝓝[<] T) {p | p.2.1 ≠ 0 ∧ p.2.2 ≠ 0} ∧
        ∀ t ∈ Ioo a T, ∀ x (v w : TangentSpace I x), v ≠ 0 → w ≠ 0 →
          |Real.log ((g t).inner x v v) - Real.log ((g t).inner x w w) - L ⟨x, v, w⟩| ≤
            A * (T - t) ^ α := by
  obtain ⟨α, K, hα, hK, a, ha, haniso⟩ :=
    normalized_ricci_anisotropy_decay T g R hdim hδ hpin hsec
  let f : ℝ → ((x : M) × (TangentSpace I x × TangentSpace I x)) → ℝ := fun t p =>
    Real.log ((g t).inner p.1 p.2.1 p.2.1) - Real.log ((g t).inner p.1 p.2.2 p.2.2)
  let f' : ℝ → ((x : M) × (TangentSpace I x × TangentSpace I x)) → ℝ := fun t p =>
    (-2 * LinearMap.trace ℝ E (((R t p.1).flip p.2.1).flip p.2.1)) /
        (g t).inner p.1 p.2.1 p.2.1 -
      (-2 * LinearMap.trace ℝ E (((R t p.1).flip p.2.2).flip p.2.2)) /
        (g t).inner p.1 p.2.2 p.2.2
  have hf : ∀ p ∈ {p | p.2.1 ≠ 0 ∧ p.2.2 ≠ 0}, ∀ t ∈ Ioo a T,
      HasDerivAt (fun s => f s p) (f' t p) t := by
    intro p hp t ht
    have ht0 : t ∈ Ico 0 T := ⟨ha.1.trans ht.1.le, ht.2⟩
    have htn : Ico (0 : ℝ) T ∈ 𝓝 t := Ico_mem_nhds (ha.1.trans_lt ht.1) ht.2
    exact (((hflow t ht0 p.1 p.2.1).hasDerivAt htn).log
      ((g t).pos p.1 p.2.1 hp.1).ne').sub
      (((hflow t ht0 p.1 p.2.2).hasDerivAt htn).log ((g t).pos p.1 p.2.2 hp.2).ne')
  have hb : ∀ t ∈ Ioo a T, ∀ p ∈ {p | p.2.1 ≠ 0 ∧ p.2.2 ≠ 0},
      ‖f' t p‖ ≤ K * (T - t) ^ (α - 1) := by
    intro t ht p hp
    exact log_ratio_derivative_bound_of_anisotropy (g t) (R t p.1) p.1
      (sub_pos.mpr ht.2) (haniso t ⟨ht.1.le, ht.2⟩ p.1) p.2.1 p.2.2 hp.1 hp.2
  obtain ⟨L, hL, hrate⟩ := exists_uniformLimit_with_power_rate f f' ha.2 hK hα hf hb
  refine ⟨a, K / α, α, ha, div_nonneg hK hα.le, hα, L, hL, ?_⟩
  intro t ht x v w hv hw
  exact hrate t ht ⟨x, v, w⟩ ⟨hv, hw⟩

end Flow

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
