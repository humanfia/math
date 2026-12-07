import Mathlib

open Set Metric

namespace Submission.Obl.SphereFlow__PoissonSurface__weak_solution

/-- A continuous family of strictly positive quadratic forms has a uniform
coercivity constant on each compact set. No inner product on the model space
or symmetry of the quadratic form is needed for this estimate. -/
lemma compact_coercivity
    {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V]
    {K : Set X} (hK : IsCompact K) {B : X → V →L[ℝ] V →L[ℝ] ℝ}
    (hB : ContinuousOn B K)
    (hpos : ∀ x ∈ K, ∀ v : V, v ≠ 0 → 0 < B x v v) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ v : V, c * ‖v‖ ^ 2 ≤ B x v v := by
  classical
  let S := K ×ˢ sphere (0 : V) 1
  have hS : IsCompact S := hK.prod (isCompact_sphere 0 1)
  have hc : ContinuousOn (fun p : X × V => B p.1 p.2 p.2) S := by
    exact ((hB.comp (continuousOn_fst (s := S)) (fun p hp => hp.1)).clm_apply
      continuousOn_snd).clm_apply continuousOn_snd
  by_cases hn : S.Nonempty
  · obtain ⟨p, hp, hmin⟩ := hS.exists_isMinOn hn hc
    have hpv : p.2 ≠ 0 := by
      have hnorm : ‖p.2‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hp.2
      intro hz
      simp [hz] at hnorm
    refine ⟨B p.1 p.2 p.2, hpos p.1 hp.1 p.2 hpv, ?_⟩
    intro x hx v
    by_cases hv : v = 0
    · simp [hv]
    have hnrm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    have hvu : ‖v‖⁻¹ • v ∈ sphere (0 : V) 1 := by
      simpa [mem_sphere, dist_zero_right] using norm_smul_inv_norm (𝕜 := ℝ) hv
    have hm := hmin (show (x, ‖v‖⁻¹ • v) ∈ S from ⟨hx, hvu⟩)
    have hm' := mul_le_mul_of_nonneg_right hm (sq_nonneg ‖v‖)
    simpa only [map_smul, smul_apply, smul_eq_mul] using
      (show B p.1 p.2 p.2 * ‖v‖ ^ 2 ≤ B x (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) * ‖v‖ ^ 2 from hm')
      |>.trans_eq (by
        simp only [map_smul, smul_apply, smul_eq_mul]
        field_simp)
  · refine ⟨1, zero_lt_one, ?_⟩
    intro x hx v
    have hv : v = 0 := by
      by_contra hv
      exact hn ⟨(x, ‖v‖⁻¹ • v), hx, by
        simpa [mem_sphere, dist_zero_right] using norm_smul_inv_norm (𝕜 := ℝ) hv⟩
    simp [hv]

/-- Uniform positivity for an inverse metric acting on covectors. -/
lemma compact_dual_coercivity
    {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V]
    {K : Set X} (hK : IsCompact K) {Q : X → (V →L[ℝ] ℝ) →L[ℝ] V}
    (hQ : ContinuousOn Q K)
    (hpos : ∀ x ∈ K, ∀ v : V →L[ℝ] ℝ, v ≠ 0 → 0 < v (Q x v)) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ v : V →L[ℝ] ℝ,
      c * ‖v‖ ^ 2 ≤ v (Q x v) := by
  classical
  let S := K ×ˢ sphere (0 : V →L[ℝ] ℝ) 1
  have hS : IsCompact S := hK.prod (isCompact_sphere 0 1)
  have hc : ContinuousOn (fun p : X × (V →L[ℝ] ℝ) => p.2 (Q p.1 p.2)) S := by
    exact continuousOn_snd.clm_apply
      ((hQ.comp (continuousOn_fst (s := S)) (fun p hp => hp.1)).clm_apply continuousOn_snd)
  by_cases hn : S.Nonempty
  · obtain ⟨p, hp, hmin⟩ := hS.exists_isMinOn hn hc
    have hpv : p.2 ≠ 0 := by
      have hnorm : ‖p.2‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hp.2
      intro hz
      simp [hz] at hnorm
    refine ⟨p.2 (Q p.1 p.2), hpos p.1 hp.1 p.2 hpv, ?_⟩
    intro x hx v
    by_cases hv : v = 0
    · simp [hv]
    have hnrm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    have hvu : ‖v‖⁻¹ • v ∈ sphere (0 : V →L[ℝ] ℝ) 1 := by
      simpa [mem_sphere, dist_zero_right] using norm_smul_inv_norm (𝕜 := ℝ) hv
    have hm := hmin (show (x, ‖v‖⁻¹ • v) ∈ S from ⟨hx, hvu⟩)
    have hm' := mul_le_mul_of_nonneg_right hm (sq_nonneg ‖v‖)
    exact hm'.trans_eq (by
      simp only [map_smul, smul_apply, smul_eq_mul]
      field_simp)
  · refine ⟨1, zero_lt_one, ?_⟩
    intro x hx v
    have hv : v = 0 := by
      by_contra hv
      exact hn ⟨(x, ‖v‖⁻¹ • v), hx, by
        simpa [mem_sphere, dist_zero_right] using norm_smul_inv_norm (𝕜 := ℝ) hv⟩
    simp [hv]

end Submission.Obl.SphereFlow__PoissonSurface__weak_solution
