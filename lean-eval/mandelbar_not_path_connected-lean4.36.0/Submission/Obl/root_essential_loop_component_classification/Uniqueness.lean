import Submission.Port.RealIrreducible
import Mathlib

/-!
# Injective entire functions commuting with `+1` are translations

Proof.
1. `Θ` is not constant (it is injective), so `deriv Θ b ≠ 0` for some `b`.
2. (Casorati–Weierstrass at `∞` from injectivity.) By the open mapping theorem
   (`AnalyticOnNhd.is_constant_or_isOpen`) `Θ '' ball b 1` is open, so it contains a ball
   `B(Θ b, δ)`. By injectivity `‖Θ ξ - Θ b‖ ≥ δ` for `‖ξ - b‖ ≥ 1`.
3. `D := dslope Θ b` is entire (`Complex.differentiableOn_dslope`) and zero-free (`D b = Θ' b ≠ 0`,
   and injectivity elsewhere), so `E := D⁻¹` is entire, and
   `‖E ξ‖ = ‖ξ - b‖ / ‖Θ ξ - Θ b‖ ≤ ‖ξ - b‖ / δ` for `‖ξ - b‖ ≥ 1`: `E` has linear growth.
4. Cauchy estimates on large circles bound `deriv E`, so by Liouville `E` is affine; being
   zero-free it is constant. Hence `D` is constant and `Θ` is affine; `Θ (ξ + 1) = Θ ξ + 1` forces
   the slope to be `1`.
-/

open Complex Filter Topology Set Metric

namespace Submission.Obl.root_essential_loop_component_classification

/-- An entire function with at most linear growth `‖f ξ‖ ≤ M + K ‖ξ - b‖` is affine. -/
private lemma affine_of_linear_growth {f : ℂ → ℂ} (hf : Differentiable ℂ f) {b : ℂ} {M K : ℝ}
    (hM : 0 ≤ M) (hK : 0 < K) (hb : ∀ ξ, ‖f ξ‖ ≤ M + K * ‖ξ - b‖) :
    ∀ ξ, f ξ = f b + deriv f b * (ξ - b) := by
  -- the derivative is bounded by `2 K` (Cauchy estimates on large circles)
  have hder : ∀ z, ‖deriv f z‖ ≤ 2 * K := by
    intro z
    set R : ℝ := M / K + ‖z - b‖ + 1 with hR
    have hRpos : 0 < R := by positivity
    have hsph : ∀ ξ ∈ sphere z R, ‖f ξ‖ ≤ 2 * K * R := by
      intro ξ hξ
      rw [mem_sphere_iff_norm] at hξ
      have hMK : M = K * (M / K) := by field_simp
      have htri : ‖ξ - b‖ ≤ ‖ξ - z‖ + ‖z - b‖ := norm_sub_le_norm_sub_add_norm_sub ξ z b
      calc ‖f ξ‖ ≤ M + K * ‖ξ - b‖ := hb ξ
        _ ≤ M + K * (‖ξ - z‖ + ‖z - b‖) := by gcongr
        _ = K * (M / K) + K * (R + ‖z - b‖) := by rw [hξ, ← hMK]
        _ ≤ 2 * K * R := by
          rw [hR]
          have : 0 ≤ M / K := by positivity
          nlinarith
    have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hRpos hf.diffContOnCl hsph
    calc ‖deriv f z‖ ≤ 2 * K * R / R := this
      _ = 2 * K := by field_simp
  -- Liouville: the derivative is constant
  have hconst : ∀ z, deriv f z = deriv f b := by
    intro z
    apply hf.deriv.apply_eq_apply_of_bounded
    rw [isBounded_iff_forall_norm_le]
    exact ⟨2 * K, by rintro _ ⟨z, rfl⟩; exact hder z⟩
  -- `f - α (· - b)` has zero derivative
  set α := deriv f b
  have hg : Differentiable ℂ (fun ξ => f ξ - α * (ξ - b)) := by fun_prop
  have hgd : ∀ ξ, deriv (fun ξ => f ξ - α * (ξ - b)) ξ = 0 := by
    intro ξ
    have h1 : HasDerivAt (fun ξ => f ξ - α * (ξ - b)) (deriv f ξ - α * 1) ξ :=
      (hf ξ).hasDerivAt.sub (((hasDerivAt_id ξ).sub_const b).const_mul α)
    rw [h1.deriv, hconst ξ]
    ring
  intro ξ
  have := is_const_of_deriv_eq_zero hg hgd ξ b
  simp only [sub_self, mul_zero, sub_zero] at this
  linear_combination this

theorem exists_add_const_of_injective_of_add_one {Θ : ℂ → ℂ} (hd : Differentiable ℂ Θ)
    (hinj : Function.Injective Θ) (hper : ∀ ξ, Θ (ξ + 1) = Θ ξ + 1) :
    ∃ c₀ : ℂ, ∀ ξ, Θ ξ = ξ + c₀ := by
  -- Step 1: some point with nonzero derivative
  obtain ⟨b, hb⟩ : ∃ b, deriv Θ b ≠ 0 := by
    by_contra h
    push Not at h
    have := is_const_of_deriv_eq_zero hd h 0 1
    exact zero_ne_one (hinj this)
  -- Step 2: open mapping
  have hopen : IsOpen (Θ '' ball b 1) := by
    rcases AnalyticOnNhd.is_constant_or_isOpen (U := univ) (fun z _ => hd.analyticAt z)
      isPreconnected_univ with ⟨w, hw⟩ | h
    · exfalso
      exact zero_ne_one (hinj ((hw 0 trivial).trans (hw 1 trivial).symm))
    · exact h _ (subset_univ _) isOpen_ball
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen (Θ b) ⟨b, mem_ball_self one_pos, rfl⟩
  have hfar : ∀ ξ, 1 ≤ ‖ξ - b‖ → δ ≤ ‖Θ ξ - Θ b‖ := by
    intro ξ hξ
    by_contra hlt
    push Not at hlt
    obtain ⟨η, hη, hηeq⟩ := hball (mem_ball_iff_norm.mpr hlt)
    have := hinj hηeq
    subst this
    rw [mem_ball_iff_norm] at hη
    linarith
  -- Step 3: `D = dslope Θ b` is entire and zero-free
  set D := dslope Θ b with hD
  have hDd : Differentiable ℂ D := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope univ_mem).mpr hd.differentiableOn
  have hDne : ∀ ξ, D ξ ≠ 0 := by
    intro ξ
    rcases eq_or_ne ξ b with rfl | hne
    · rw [hD, dslope_same]; exact hb
    · rw [hD, dslope_of_ne _ hne, slope_def_field]
      exact div_ne_zero (sub_ne_zero.mpr (hinj.ne hne)) (sub_ne_zero.mpr hne)
  -- Step 4: `E = D⁻¹` is entire
  set E := fun ξ => (D ξ)⁻¹ with hE
  have hEd : Differentiable ℂ E := fun ξ => (hDd ξ).inv (hDne ξ)
  -- Step 5: linear growth bound for `E`
  obtain ⟨M, hM⟩ : ∃ M, ∀ ξ ∈ closedBall b 1, ‖E ξ‖ ≤ M :=
    (isCompact_closedBall b 1).exists_bound_of_continuousOn hEd.continuous.continuousOn
  have hbound : ∀ ξ, ‖E ξ‖ ≤ max M 0 + δ⁻¹ * ‖ξ - b‖ := by
    intro ξ
    by_cases hξ : ‖ξ - b‖ ≤ 1
    · have h1 := hM ξ (mem_closedBall_iff_norm.mpr hξ)
      have h2 : 0 ≤ δ⁻¹ * ‖ξ - b‖ := by positivity
      linarith [le_max_left M 0]
    · push Not at hξ
      have hne : ξ ≠ b := by rintro rfl; simp at hξ; linarith
      have h1 : E ξ = (ξ - b) / (Θ ξ - Θ b) := by
        simp [hE, hD, dslope_of_ne _ hne, slope_def_field]
      have h2 := hfar ξ hξ.le
      rw [h1, norm_div]
      calc ‖ξ - b‖ / ‖Θ ξ - Θ b‖ ≤ ‖ξ - b‖ / δ := by gcongr
        _ = δ⁻¹ * ‖ξ - b‖ := by ring
        _ ≤ max M 0 + δ⁻¹ * ‖ξ - b‖ := by linarith [le_max_right M 0]
  -- Step 6: `E` is affine
  have haff := affine_of_linear_growth hEd (le_max_right M 0) (inv_pos.mpr hδ) hbound
  -- Step 7: `E` is zero-free, so its slope vanishes
  have hα : deriv E b = 0 := by
    by_contra hα
    have hz := haff (b - E b / deriv E b)
    have : E (b - E b / deriv E b) = 0 := by rw [hz]; field_simp; ring
    exact inv_ne_zero (hDne _) this
  -- Step 8: `D` is constant
  have hDconst : ∀ ξ, D ξ = D b := by
    intro ξ
    have := haff ξ
    rw [hα, zero_mul, add_zero] at this
    exact inv_injective this
  -- Step 9: `Θ` is affine
  have hΘ : ∀ ξ, Θ ξ = Θ b + D b * (ξ - b) := by
    intro ξ
    rcases eq_or_ne ξ b with rfl | hne
    · simp
    · have h1 := hDconst ξ
      rw [hD, dslope_of_ne _ hne, slope_def_field] at h1
      have h2 : ξ - b ≠ 0 := sub_ne_zero.mpr hne
      rw [← hD] at h1
      field_simp at h1
      linear_combination h1
  -- Step 10: the slope is `1`
  have h1 : D b = 1 := by
    have := hper b
    rw [hΘ (b + 1), hΘ b] at this
    linear_combination this
  refine ⟨Θ b - b, fun ξ => ?_⟩
  rw [hΘ ξ, h1]
  ring

end Submission.Obl.root_essential_loop_component_classification
