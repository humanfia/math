import Submission.Port.RealIrreducible
import Mathlib
import Submission.LeanPool.RiemannMappingTheorem.DerivInj

/-!
# Injective entire functions are affine

If `k : ℂ → ℂ` is entire and injective, then `t ↦ 1 / (k (1/t) - k 0)` is bounded near `0`
(open mapping at `0`), so it has a removable singularity there. Either its value at `0` is
nonzero, and `k` is bounded near `∞`, or it vanishes at `0` and is injective near `0`, so its
derivative there is nonzero (`deriv_ne_zero_of_inj`), and `k` grows at most linearly. In both
cases `dslope k 0` is a bounded entire function, hence constant (Liouville).
-/

open Complex Metric Filter Topology Set

namespace Submission.Obl.periodic_escaping_access_fundamental_loop

/-- An entire function of at most linear growth is affine. -/
theorem affine_of_linear_growth {k : ℂ → ℂ} (hk : Differentiable ℂ k) {A ρ : ℝ}
    (h : ∀ ξ : ℂ, ρ ≤ ‖ξ‖ → ‖k ξ - k 0‖ ≤ A * ‖ξ‖) :
    ∃ α β : ℂ, ∀ ξ, k ξ = α * ξ + β := by
  have hd : Differentiable ℂ (dslope k 0) := by
    have := (differentiableOn_dslope (c := (0 : ℂ)) (s := univ) univ_mem).2
      hk.differentiableOn
    exact fun x => (this x (mem_univ x)).differentiableAt univ_mem
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (max ρ 1)).exists_bound_of_continuousOn
    hd.continuous.continuousOn
  have hb : Bornology.IsBounded (range (dslope k 0)) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨max M A, ?_⟩
    rintro _ ⟨ξ, rfl⟩
    by_cases hξ : ‖ξ‖ ≤ max ρ 1
    · exact (hM ξ (by rwa [mem_closedBall, dist_zero_right])).trans (le_max_left _ _)
    · push Not at hξ
      have hpos : 0 < ‖ξ‖ := lt_of_lt_of_le one_pos ((le_max_right ρ 1).trans hξ.le)
      have hξ0 : ξ ≠ 0 := norm_pos_iff.1 hpos
      rw [dslope_of_ne _ hξ0, slope_def_field, sub_zero, norm_div]
      rw [div_le_iff₀ hpos]
      exact (h ξ ((le_max_left ρ 1).trans hξ.le)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hpos.le)
  refine ⟨dslope k 0 0, k 0, fun ξ => ?_⟩
  have h1 := sub_smul_dslope k 0 ξ
  rw [hd.apply_eq_apply_of_bounded hb ξ 0, sub_zero, smul_eq_mul] at h1
  linear_combination -h1

private theorem inv_dist_lt {δ : ℝ} {ξ : ℂ} (hδ : 0 < δ) (hξpos : 0 < ‖ξ‖)
    (hδξ : 2 / δ ≤ ‖ξ‖) : dist ξ⁻¹ 0 < δ := by
  rw [dist_zero_right, norm_inv, inv_lt_comm₀ hξpos hδ]
  have : 1 / δ < 2 / δ := div_lt_div_of_pos_right (by norm_num) hδ
  rw [one_div] at this
  linarith

/-- An injective entire function is affine. -/
theorem affine_of_injective_entire {k : ℂ → ℂ} (hk : Differentiable ℂ k)
    (hinj : Function.Injective k) : ∃ α β : ℂ, ∀ ξ, k ξ = α * ξ + β := by
  -- open mapping at `0`
  have h1 : k '' ball 0 1 ∈ 𝓝 (k 0) := by
    rcases (hk.analyticAt 0).eventually_constant_or_nhds_le_map_nhds with h | h
    · exfalso
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp h
      have h2 : k ((ε / 2 : ℝ) : ℂ) = k 0 := hball (by
        rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
        linarith)
      have h3 := hinj h2
      rw [Complex.ofReal_eq_zero] at h3
      linarith
    · exact h (image_mem_map (ball_mem_nhds 0 one_pos))
  obtain ⟨r, hr, hrball⟩ := Metric.mem_nhds_iff.mp h1
  -- far points stay away from `k 0`
  have h2 : ∀ ξ : ℂ, 1 ≤ ‖ξ‖ → r ≤ ‖k ξ - k 0‖ := by
    intro ξ hξ
    by_contra hlt
    push Not at hlt
    obtain ⟨ζ, hζ, hkζ⟩ := hrball (by rw [mem_ball, dist_eq_norm]; exact hlt)
    have := hinj hkζ
    subst this
    rw [mem_ball, dist_zero_right] at hζ
    linarith
  have hne : ∀ t : ℂ, t ≠ 0 → k t⁻¹ - k 0 ≠ 0 := by
    intro t ht h0
    have := hinj (sub_eq_zero.1 h0)
    exact ht (inv_eq_zero.1 this)
  -- the reciprocal at `∞`
  set g : ℂ → ℂ := fun t => (k t⁻¹ - k 0)⁻¹ with hg
  have hgd : DifferentiableOn ℂ g (ball 0 1 \ {0}) := by
    intro t ht
    have ht0 : t ≠ 0 := ht.2
    have h3 : DifferentiableAt ℂ (fun t => k t⁻¹ - k 0) t :=
      ((hk _).comp t (differentiableAt_inv ht0)).sub_const _
    exact (h3.inv (hne t ht0)).differentiableWithinAt
  have hgb : ∀ t : ℂ, t ∈ ball (0 : ℂ) 1 \ {0} → ‖g t‖ ≤ r⁻¹ := by
    intro t ht
    have ht0 : t ≠ 0 := ht.2
    have ht1 : ‖t‖ < 1 := by simpa using ht.1
    have h3 : 1 ≤ ‖t⁻¹‖ := by
      rw [norm_inv]
      exact one_le_inv₀ (norm_pos_iff.2 ht0) |>.2 ht1.le
    simp only [hg, norm_inv]
    exact inv_anti₀ hr (h2 _ h3)
  have hgB : BddAbove (norm ∘ g '' (ball 0 1 \ {0})) := by
    refine ⟨r⁻¹, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact hgb t ht
  set G := Function.update g 0 (limUnder (𝓝[≠] (0 : ℂ)) g) with hG
  have hGd : DifferentiableOn ℂ G (ball 0 1) :=
    differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds 0 one_pos) hgd hgB
  have hGg : ∀ t : ℂ, t ≠ 0 → G t = g t := fun t ht => Function.update_of_ne ht _ _
  have hGc : ContinuousAt G 0 :=
    (hGd.differentiableAt (ball_mem_nhds 0 one_pos)).continuousAt
  -- a linear growth bound in both cases
  obtain ⟨A, ρ, hgrowth⟩ : ∃ A ρ : ℝ, ∀ ξ : ℂ, ρ ≤ ‖ξ‖ → ‖k ξ - k 0‖ ≤ A * ‖ξ‖ := by
    by_cases hG0 : G 0 = 0
    · -- `G` is injective near `0`, so its derivative there is nonzero
      have hGinj : InjOn G (ball 0 1) := by
        intro t₁ ht₁ t₂ ht₂ heq
        by_cases h₁ : t₁ = 0
        · by_cases h₂ : t₂ = 0
          · rw [h₁, h₂]
          · exfalso
            rw [h₁, hG0, hGg t₂ h₂] at heq
            exact inv_ne_zero (hne t₂ h₂) heq.symm
        · by_cases h₂ : t₂ = 0
          · exfalso
            rw [h₂, hG0, hGg t₁ h₁] at heq
            exact inv_ne_zero (hne t₁ h₁) heq
          · rw [hGg t₁ h₁, hGg t₂ h₂] at heq
            have h3 := hinj (sub_left_inj.1 (inv_inj.1 heq))
            exact inv_inj.1 h3
      have hd0 : deriv G 0 ≠ 0 :=
        deriv_ne_zero_of_inj isOpen_ball hGd hGinj (mem_ball_self one_pos)
      set d := deriv G 0 with hd
      have hGder : HasDerivAt G d 0 :=
        (hGd.differentiableAt (ball_mem_nhds 0 one_pos)).hasDerivAt
      have hdpos : 0 < ‖d‖ := norm_pos_iff.2 hd0
      have hlo := hGder.isLittleO
      obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff.mp
        (hlo.def (by positivity : (0 : ℝ) < ‖d‖ / 2))
      refine ⟨2 / ‖d‖, max (2 / δ) 1, fun ξ hξ => ?_⟩
      have hξ1 : 1 ≤ ‖ξ‖ := (le_max_right _ _).trans hξ
      have hξpos : 0 < ‖ξ‖ := by linarith
      have hξ0 : ξ ≠ 0 := norm_pos_iff.1 hξpos
      have hδξ : 2 / δ ≤ ‖ξ‖ := (le_max_left _ _).trans hξ
      have ht : dist ξ⁻¹ 0 < δ := inv_dist_lt hδ hξpos hδξ
      have hb := hδb ht
      simp only [sub_zero, hG0, smul_eq_mul] at hb
      -- `‖G ξ⁻¹‖ ≥ ‖d‖/2 ‖ξ⁻¹‖`
      have hlow : ‖d‖ / 2 * ‖ξ⁻¹‖ ≤ ‖G ξ⁻¹‖ := by
        have h3 : ‖ξ⁻¹ * d‖ ≤ ‖G ξ⁻¹ - ξ⁻¹ * d‖ + ‖G ξ⁻¹‖ := by
          have := norm_sub_le (G ξ⁻¹) (G ξ⁻¹ - ξ⁻¹ * d)
          rw [sub_sub_cancel] at this
          linarith [norm_sub_rev (G ξ⁻¹) (G ξ⁻¹ - ξ⁻¹ * d)]
        rw [norm_mul] at h3
        nlinarith [norm_nonneg ξ⁻¹]
      rw [hGg _ (inv_ne_zero hξ0)] at hlow
      have hgξ : ‖g ξ⁻¹‖ = ‖k ξ - k 0‖⁻¹ := by
        simp only [hg, inv_inv, norm_inv]
      rw [hgξ, norm_inv] at hlow
      have hkpos : 0 < ‖k ξ - k 0‖ := by
        have := hne ξ⁻¹ (inv_ne_zero hξ0)
        rw [inv_inv] at this
        exact norm_pos_iff.2 this
      rw [le_inv_comm₀ (by positivity) hkpos] at hlow
      calc ‖k ξ - k 0‖ ≤ (‖d‖ / 2 * ‖ξ‖⁻¹)⁻¹ := hlow
        _ = 2 / ‖d‖ * ‖ξ‖ := by field_simp
    · -- `k` is bounded near `∞`
      set L := G 0 with hL
      have hLpos : 0 < ‖L‖ := norm_pos_iff.2 hG0
      obtain ⟨δ, hδ, hδb⟩ := Metric.continuousAt_iff.mp hGc (‖L‖ / 2) (by positivity)
      refine ⟨2 / ‖L‖, max (2 / δ) 1, fun ξ hξ => ?_⟩
      have hξ1 : 1 ≤ ‖ξ‖ := (le_max_right _ _).trans hξ
      have hξpos : 0 < ‖ξ‖ := by linarith
      have hξ0 : ξ ≠ 0 := norm_pos_iff.1 hξpos
      have hδξ : 2 / δ ≤ ‖ξ‖ := (le_max_left _ _).trans hξ
      have ht : dist ξ⁻¹ 0 < δ := inv_dist_lt hδ hξpos hδξ
      have hb := hδb ht
      rw [dist_eq_norm, hGg _ (inv_ne_zero hξ0)] at hb
      have hlow : ‖L‖ / 2 ≤ ‖g ξ⁻¹‖ := by
        have := norm_sub_norm_le L (g ξ⁻¹)
        rw [norm_sub_rev] at this
        linarith
      have hgξ : ‖g ξ⁻¹‖ = ‖k ξ - k 0‖⁻¹ := by
        simp only [hg, inv_inv, norm_inv]
      rw [hgξ] at hlow
      have hkpos : 0 < ‖k ξ - k 0‖ := by
        have := hne ξ⁻¹ (inv_ne_zero hξ0)
        rw [inv_inv] at this
        exact norm_pos_iff.2 this
      rw [le_inv_comm₀ (by positivity) hkpos] at hlow
      calc ‖k ξ - k 0‖ ≤ (‖L‖ / 2)⁻¹ := hlow
        _ = 2 / ‖L‖ * 1 := by field_simp
        _ ≤ 2 / ‖L‖ * ‖ξ‖ := by gcongr
  exact affine_of_linear_growth hk hgrowth

end Submission.Obl.periodic_escaping_access_fundamental_loop
