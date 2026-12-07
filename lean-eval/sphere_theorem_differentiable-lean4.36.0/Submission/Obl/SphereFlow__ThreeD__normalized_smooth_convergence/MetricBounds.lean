import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.JetReduction

/-! Uniform metric comparison from the integrable normalized Ricci defect. -/

open Set Filter
open scoped Topology

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- For a positive symmetric bilinear form, a quadratic bound controls its
operator norm. No inner-product norm is imposed on the coordinate space. -/
lemma norm_bilinear_le_of_quadratic_bound (p : E →L[ℝ] E →L[ℝ] ℝ)
    (hs : ∀ u v, p u v = p v u) (hp : ∀ u, 0 ≤ p u u)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ u, p u u ≤ C * ‖u‖ ^ 2) : ‖p‖ ≤ C := by
  letI : PreInnerProductSpace.Core ℝ E :=
    { inner := fun u v => p u v
      conj_inner_symm := fun u v => by simpa using hs v u
      re_inner_nonneg := hp
      add_left := by intros; simp only [map_add, add_apply]
      smul_left := by intros; simp only [map_smul, smul_apply, RCLike.conj_to_real, smul_eq_mul] }
  apply p.opNorm_le_bound₂ hC
  intro u v
  have hcs := InnerProductSpace.Core.inner_mul_inner_self_le (𝕜 := ℝ) u v
  change ‖p u v‖ * ‖p v u‖ ≤ p u u * p v v at hcs
  rw [hs v u] at hcs
  have hsq : ‖p u v‖ ^ 2 ≤ (C * ‖u‖ * ‖v‖) ^ 2 := by
    calc
      _ ≤ p u u * p v v := by simpa only [pow_two] using hcs
      _ ≤ (C * ‖u‖ ^ 2) * (C * ‖v‖ ^ 2) :=
        mul_le_mul (hb u) (hb v) (hp v) (by positivity)
      _ = _ := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- The same power rate that prevents collapse also bounds the normalized metric
from above by a fixed multiple of its initial metric. -/
lemma normalized_metric_upper_bound_of_ricci_defect
    (T : ℝ) (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (hT : 0 < T)
    (hflow : ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
      HasDerivWithinAt (fun s => (g s).inner x v v)
        (-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v)) (Ico 0 T) t)
    (hdefect : ∃ C α : ℝ, 0 ≤ C ∧ 0 < α ∧
      ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
        |2 * (T - t) * LinearMap.trace ℝ E (((R t x).flip v).flip v) -
            (g t).inner x v v| ≤ C * (T - t) ^ α * (g t).inner x v v) :
    ∃ K : ℝ, 0 < K ∧ ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
      (4 * (T - t))⁻¹ * (g t).inner x v v ≤ K * (g 0).inner x v v := by
  obtain ⟨C, α, hC, hα, he⟩ := hdefect
  refine ⟨Real.exp ((C / α) * T ^ α) / (4 * T), by positivity, ?_⟩
  intro t ht x v
  let q : ℝ → ℝ := fun s => (4 * (T - s))⁻¹ * (g s).inner x v v
  let q' : ℝ → ℝ := fun s =>
    ((g s).inner x v v - 2 * (T - s) *
      LinearMap.trace ℝ E (((R s x).flip v).flip v)) / (4 * (T - s) ^ 2)
  have hq : ∀ s ∈ Ico 0 T, 0 ≤ q s := fun s hs =>
    mul_nonneg (inv_nonneg.mpr (by linarith [hs.2])) (((g s).toCore x).re_inner_nonneg v)
  have hd : ∀ s ∈ Ico 0 T, HasDerivWithinAt q (q' s) (Ico 0 T) s :=
    fun s hs => hasDerivWithinAt_normalized_pairing (hflow s hs x v) hs.2
  have hb : ∀ s ∈ Ico 0 T, |q' s| ≤ C * (T - s) ^ (α - 1) * q s := by
    intro s hs
    have h := abs_normalized_derivative_le hs.2 (he s hs x v)
    have heq : (C * (T - s) ^ α) / (T - s) = C * (T - s) ^ (α - 1) := by
      rw [Real.rpow_sub_one (sub_pos.mpr hs.2).ne']
      ring
    rw [heq] at h
    exact h
  have h := upper_bound_of_relative_power_derivative hT hC hα hq hd hb t ht
  simpa only [q, sub_zero, div_eq_mul_inv, mul_assoc] using h

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
