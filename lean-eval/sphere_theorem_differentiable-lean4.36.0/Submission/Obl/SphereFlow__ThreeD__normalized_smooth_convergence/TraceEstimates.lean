import Mathlib

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open scoped BigOperators

/-- Summing a uniform sectional roundness estimate over an orthonormal basis gives
its Ricci counterpart. No curvature symmetries are needed for this estimate. -/
lemma trace_roundness_of_sectional_roundness
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V) (a ε : ℝ)
    (hsec : ∀ u v : V,
      |a * inner ℝ (R u v v) u -
          (inner ℝ u u * inner ℝ v v - inner ℝ u v ^ 2)| ≤
        ε * (inner ℝ u u * inner ℝ v v)) (v : V) :
    |a * LinearMap.trace ℝ V ((R.flip v).flip v) -
        ((Module.finrank ℝ V : ℝ) - 1) * inner ℝ v v| ≤
      (Module.finrank ℝ V : ℝ) * ε * inner ℝ v v := by
  classical
  let b := stdOrthonormalBasis ℝ V
  have hsum : (∑ i, (inner ℝ (b i) (b i) * inner ℝ v v -
      inner ℝ (b i) v ^ 2)) =
      ((Module.finrank ℝ V : ℝ) - 1) * inner ℝ v v := by
    simp only [Finset.sum_sub_distrib]
    rw [b.sum_sq_inner_right]
    simp [sub_mul]
  calc
    |a * LinearMap.trace ℝ V ((R.flip v).flip v) -
        ((Module.finrank ℝ V : ℝ) - 1) * inner ℝ v v| =
        |∑ i, (a * inner ℝ (R (b i) v v) (b i) -
          (inner ℝ (b i) (b i) * inner ℝ v v - inner ℝ (b i) v ^ 2))| := by
      rw [LinearMap.trace_eq_sum_inner _ b, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hsum]
      simp only [LinearMap.flip_apply, real_inner_comm]
    _ ≤ ∑ i, |a * inner ℝ (R (b i) v v) (b i) -
          (inner ℝ (b i) (b i) * inner ℝ v v - inner ℝ (b i) v ^ 2)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (Module.finrank ℝ V), ε *
        (inner ℝ (b i) (b i) * inner ℝ v v) :=
      Finset.sum_le_sum (fun i _ => hsec (b i) v)
    _ = (Module.finrank ℝ V : ℝ) * ε * inner ℝ v v := by
      simp [mul_assoc]

section Metric

open scoped Bundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The preceding trace estimate for a Riemannian metric on a tangent space. -/
lemma metric_trace_roundness_of_sectional_roundness
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (R : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (x : M) (a ε : ℝ)
    (hsec : ∀ u v : TangentSpace I x,
      |a * g.inner x (R u v v) u -
          (g.inner x u u * g.inner x v v - g.inner x u v ^ 2)| ≤
        ε * (g.inner x u u * g.inner x v v)) (v : TangentSpace I x) :
    |a * LinearMap.trace ℝ E ((R.flip v).flip v) -
        ((Module.finrank ℝ E : ℝ) - 1) * g.inner x v v| ≤
      (Module.finrank ℝ E : ℝ) * ε * g.inner x v v := by
  let : Bundle.RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  exact trace_roundness_of_sectional_roundness (V := TangentSpace I x) R a ε hsec v

/-- Uniform sectional roundness implies uniform Ricci roundness at the extinction
scale in dimension three. The error tolerance absorbs the sum over the basis. -/
lemma ricci_roundness_of_sectional_roundness
    (T : ℝ) (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)
    (hdim : Module.finrank ℝ E = 3)
    (hsec : ∀ ε : ℝ, 0 < ε → ∃ t₀ ∈ Set.Ico 0 T,
      ∀ t ∈ Set.Ico t₀ T, ∀ x (u v : TangentSpace I x),
        |4 * (T - t) * (g t).inner x (R t x u v v) u -
            ((g t).inner x u u * (g t).inner x v v - (g t).inner x u v ^ 2)| ≤
          ε * ((g t).inner x u u * (g t).inner x v v)) :
    ∀ ε : ℝ, 0 < ε → ∃ t₀ ∈ Set.Ico 0 T,
      ∀ t ∈ Set.Ico t₀ T, ∀ x (v : TangentSpace I x),
        |2 * (T - t) * LinearMap.trace ℝ E (((R t x).flip v).flip v) -
            (g t).inner x v v| ≤ ε * (g t).inner x v v := by
  intro ε hε
  obtain ⟨t₀, ht₀, h⟩ := hsec (2 * ε / 3) (by positivity)
  refine ⟨t₀, ht₀, ?_⟩
  intro t ht x v
  have hb := metric_trace_roundness_of_sectional_roundness
    (g t) (R t x) x (4 * (T - t)) (2 * ε / 3) (h t ht x) v
  rw [hdim] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have heq : 4 * (T - t) * LinearMap.trace ℝ E (((R t x).flip v).flip v) -
      2 * (g t).inner x v v =
      2 * (2 * (T - t) * LinearMap.trace ℝ E (((R t x).flip v).flip v) -
        (g t).inner x v v) := by ring
  rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hb
  linarith

end Metric

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
