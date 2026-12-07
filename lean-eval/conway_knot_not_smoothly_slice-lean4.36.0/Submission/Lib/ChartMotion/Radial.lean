import Mathlib

noncomputable section

namespace Submission.Lib.ChartMotion

open Filter Set Function Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def radialMap (p : ℝ → ℝ) (x : E) : E := (p ‖x‖ / ‖x‖) • x

private theorem norm_radialMap (p : ℝ ≃o ℝ) (hp : p 0 = 0) (x : E) :
    ‖radialMap p x‖ = p ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx, radialMap, hp]
  · have h : 0 ≤ p ‖x‖ := hp ▸ p.monotone (norm_nonneg x)
    simp only [radialMap, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg h (norm_nonneg x)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx)]

private theorem continuous_radialMap (p : ℝ ≃o ℝ) (hp : p 0 = 0) :
    Continuous (radialMap (E := E) p) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    have hc : Tendsto (fun x : E => p ‖x‖) (𝓝 0) (𝓝 0) := by
      simpa only [ContinuousAt, Function.comp_def, norm_zero, hp] using
        (p.continuous.comp continuous_norm).continuousAt (x := (0 : E))
    have hh : Tendsto (radialMap (E := E) p) (𝓝 0) (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [norm_radialMap p hp] using hc)
    simpa only [ContinuousAt, radialMap, norm_zero, hp, zero_div, zero_smul] using hh
  · exact (((p.continuous.comp continuous_norm).continuousAt.div continuous_norm.continuousAt
      (norm_ne_zero_iff.mpr hx)).smul continuousAt_id)

private theorem radialMap_leftInverse (p : ℝ ≃o ℝ) (hp : p 0 = 0) :
    LeftInverse (radialMap (E := E) p.symm) (radialMap p) := by
  intro x
  by_cases hx : x = 0
  · simp [hx, radialMap]
  · have hn := norm_ne_zero_iff.mpr hx
    have hu : p ‖x‖ ≠ 0 := fun h => hn (p.injective (h.trans hp.symm))
    rw [radialMap, norm_radialMap p hp, p.symm_apply_apply, radialMap, smul_smul,
      show ‖x‖ / p ‖x‖ * (p ‖x‖ / ‖x‖) = 1 by field_simp, one_smul]

/-- Every increasing radial reparametrization fixing zero acts by homeomorphisms. -/
def radialHomeomorph (p : ℝ ≃o ℝ) (hp : p 0 = 0) : E ≃ₜ E := {
  toFun := radialMap p
  invFun := radialMap p.symm
  left_inv := radialMap_leftInverse p hp
  right_inv := radialMap_leftInverse p.symm (p.symm_apply_eq.mpr hp.symm)
  continuous_toFun := continuous_radialMap p hp
  continuous_invFun := continuous_radialMap p.symm (p.symm_apply_eq.mpr hp.symm) }

theorem norm_radialHomeomorph (p : ℝ ≃o ℝ) (hp : p 0 = 0) (x : E) :
    ‖radialHomeomorph p hp x‖ = p ‖x‖ := norm_radialMap p hp x

theorem radialHomeomorph_of_fixed (p : ℝ ≃o ℝ) (hp : p 0 = 0) {x : E} (hx : p ‖x‖ = ‖x‖) :
    radialHomeomorph p hp x = x := by
  by_cases h : x = 0
  · change (p ‖x‖ / ‖x‖) • x = x
    simp [h]
  · change (p ‖x‖ / ‖x‖) • x = x
    simp [hx, norm_ne_zero_iff.mpr h]

/-- Radial shift supported in the band from radius two to eighteen. -/
def collarShift (r : ℝ) : ℝ := min r (max ((r+2)/2) (max (r-2) ((3*r-18)/2)))

/-- Round contraction supported inside radius eight. -/
def coreShift (r : ℝ) : ℝ := min r (max (r/2) ((9*r-56)/2))

theorem collarShift_small {r : ℝ} (hr : r ≤ 2) : collarShift r = r :=
  min_eq_left ((show r ≤ (r+2)/2 by linarith).trans (le_max_left _ _))

theorem collarShift_large {r : ℝ} (hr : 18 ≤ r) : collarShift r = r :=
  min_eq_left ((show r ≤ (3*r-18)/2 by linarith).trans
    ((le_max_right _ _).trans (le_max_right _ _)))

theorem collarShift_le (r : ℝ) : collarShift r ≤ r := min_le_left _ _

theorem collarShift_drop {r : ℝ} (h1 : 5 ≤ r) (h2 : r ≤ 14) : collarShift r ≤ r - 1 :=
  (min_le_right _ _).trans (max_le (by linarith) (max_le (by linarith) (by linarith)))

theorem collarShift_lower (r : ℝ) : r - 2 ≤ collarShift r :=
  le_min (by linarith) ((le_max_left _ _).trans (le_max_right _ _))

theorem coreShift_small {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 7) : coreShift r = r/2 := by
  unfold coreShift
  rw [max_eq_left (by linarith), min_eq_right (by linarith)]

theorem coreShift_large {r : ℝ} (hr : 8 ≤ r) : coreShift r = r :=
  min_eq_left ((show r ≤ (9*r-56)/2 by linarith).trans (le_max_right _ _))

theorem coreShift_le (r : ℝ) : coreShift r ≤ r := min_le_left _ _

theorem collarShift_isOrderIso : ∃ p : ℝ ≃o ℝ, ∀ r, p r = collarShift r := by
  have hi : StrictMono collarShift := by
    intro x y h
    exact min_lt_min h (max_lt_max (by linarith) (max_lt_max (by linarith) (by linarith)))
  have hc : Continuous collarShift := by unfold collarShift; fun_prop
  have ht : collarShift =ᶠ[atTop] id := by
    filter_upwards [eventually_ge_atTop (18 : ℝ)] with r hr
    exact collarShift_large hr
  have hb : collarShift =ᶠ[atBot] id := by
    filter_upwards [eventually_le_atBot (2 : ℝ)] with r hr
    exact collarShift_small hr
  exact ⟨hi.orderIsoOfSurjective _ (hc.surjective (tendsto_id.congr' ht.symm)
    (tendsto_id.congr' hb.symm)), fun _ => rfl⟩

theorem coreShift_isOrderIso : ∃ p : ℝ ≃o ℝ, ∀ r, p r = coreShift r := by
  have hi : StrictMono coreShift := by
    intro x y h
    exact min_lt_min h (max_lt_max (by linarith) (by linarith))
  have hc : Continuous coreShift := by unfold coreShift; fun_prop
  have ht : coreShift =ᶠ[atTop] id := by
    filter_upwards [eventually_ge_atTop (8 : ℝ)] with r hr
    exact coreShift_large hr
  have hb : coreShift =ᶠ[atBot] id := by
    filter_upwards [eventually_le_atBot (0 : ℝ)] with r hr
    exact min_eq_left ((show r ≤ r/2 by linarith).trans (le_max_left _ _))
  exact ⟨hi.orderIsoOfSurjective _ (hc.surjective (tendsto_id.congr' ht.symm)
    (tendsto_id.congr' hb.symm)), fun _ => rfl⟩

end Submission.Lib.ChartMotion
