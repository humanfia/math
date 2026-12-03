import Mathlib

/-!
# Thin rectangles along the tangent

A Lipschitz potential `F s t` (transverse coordinate `s`, tangent time `t`) whose increments
`F s h - F s (-h)` on almost every transverse level are `2 h G` up to an error `E h s`, has the
boundary slope `G` on the line `s = 0` when the normalized error on the thin rectangles
`[0, α h] × [-h, h]` tends to zero for every `α > 0`.

The estimate follows the idea of session x0319's `ContactTangential.tangent_boundary_error_le`
(o054 branch `x0319`, `Submission/Obl/br3_unit_shape_cap_transport/ContactTangential.lean`),
restated here with an a.e. error bound in place of the slice derivative; the Lean is our own.
-/

namespace Submission.Obl.br3_weak_contact_tangential_trace_identity

open Filter Set MeasureTheory
open scoped NNReal Topology

/-- Thin-rectangle estimate: transverse Lipschitz control and an a.e. increment bound on the
levels `s ∈ [0, r]` bound the increment on the boundary line `s = 0`. -/
theorem thin_rectangle_bound {F : ℝ → ℝ → ℝ} {K : ℝ}
    (hF : ∀ s t, |F s t - F 0 t| ≤ K * |s|) {t₁ t₂ X r : ℝ} (hr : 0 ≤ r) {E : ℝ → ℝ}
    (hE : IntervalIntegrable E volume 0 r)
    (hbound : ∀ᵐ s, s ∈ Icc 0 r → |F s t₂ - F s t₁ - X| ≤ E s) :
    r * |F 0 t₂ - F 0 t₁ - X| ≤ (∫ s in (0:ℝ)..r, E s) + K * r ^ 2 := by
  have hpt : (fun _ : ℝ => |F 0 t₂ - F 0 t₁ - X|) ≤ᵐ[volume.restrict (Icc 0 r)]
      (fun s => E s + 2 * K * s) := by
    change ∀ᵐ s ∂(volume.restrict (Icc 0 r)), |F 0 t₂ - F 0 t₁ - X| ≤ E s + 2 * K * s
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hbound] with s hs hsI
    have h1 := hF s t₂
    have h2 := hF s t₁
    have h3 := hs hsI
    rw [abs_of_nonneg hsI.1] at h1 h2
    rw [abs_le] at h1 h2 h3 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have hlin : IntervalIntegrable (fun s : ℝ => 2 * K * s) volume 0 r :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 r
  have hmono := intervalIntegral.integral_mono_ae_restrict hr intervalIntegrable_const
    (hE.add hlin) hpt
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add hE hlin,
    intervalIntegral.integral_const_mul, integral_id] at hmono
  simp only [smul_eq_mul, sub_zero] at hmono
  nlinarith

/-- The symmetric difference quotient of a differentiable function. -/
theorem symmetric_slope_tendsto {f : ℝ → ℝ} {H : ℝ} (hf : HasDerivAt f H 0) :
    Tendsto (fun h => (f h - f (-h)) / (2 * h)) (𝓝[>] 0) (𝓝 H) := by
  have hneg : HasDerivAt (fun t => f (-t)) (-H) 0 := by
    have h := hf.comp_of_eq (0 : ℝ) (hasDerivAt_neg (0 : ℝ)) (by simp)
    simpa only [Function.comp_def, mul_neg, mul_one] using h
  have hg := (hf.sub hneg).tendsto_slope_zero_right
  have hlim := hg.const_mul (1 / 2 : ℝ)
  rw [show (1 / 2 : ℝ) * (H - -H) = H by ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  simp only [Pi.sub_apply, zero_add, neg_zero, sub_self, sub_zero, smul_eq_mul]
  have hh' : h ≠ 0 := ne_of_gt hh
  field_simp

/-- The boundary slope equals the constant `G` once the normalized increment errors on all thin
rectangles `[0, α h] × [-h, h]` vanish. -/
theorem eq_of_thin_rectangles {F : ℝ → ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ s t, |F s t - F 0 t| ≤ K * |s|) {H G : ℝ}
    (hH : Tendsto (fun h => (F 0 h - F 0 (-h)) / (2 * h)) (𝓝[>] 0) (𝓝 H))
    (E : ℝ → ℝ → ℝ)
    (hgood : ∀ᶠ h in 𝓝[>] (0:ℝ), (∀ r, 0 ≤ r → IntervalIntegrable (E h) volume 0 r) ∧
      ∀ᵐ s, |F s h - F s (-h) - 2 * h * G| ≤ E h s)
    (hrect : ∀ α : ℝ, 0 < α →
      Tendsto (fun h => (∫ s in (0:ℝ)..α * h, E h s) / (2 * h * (α * h))) (𝓝[>] 0) (𝓝 0)) :
    H = G := by
  have hbound : ∀ α : ℝ, 0 < α → |H - G| ≤ K * α / 2 := by
    intro α hα
    have hev : ∀ᶠ h in 𝓝[>] (0:ℝ), |(F 0 h - F 0 (-h)) / (2 * h) - G| ≤
        (∫ s in (0:ℝ)..α * h, E h s) / (2 * h * (α * h)) + K * α / 2 := by
      filter_upwards [hgood, self_mem_nhdsWithin] with h hh hpos
      have hpos : 0 < h := hpos
      have hr : 0 ≤ α * h := (mul_pos hα hpos).le
      have hb := thin_rectangle_bound hF (t₁ := -h) (t₂ := h) (X := 2 * h * G) hr
        (hh.1 _ hr) (hh.2.mono fun s hs _ => hs)
      have h2h : 0 < 2 * h := by positivity
      have hden : 0 < 2 * h * (α * h) := by positivity
      have heq : (F 0 h - F 0 (-h)) / (2 * h) - G = (F 0 h - F 0 (-h) - 2 * h * G) / (2 * h) := by
        field_simp
      have hL : |(F 0 h - F 0 (-h)) / (2 * h) - G| =
          (α * h) * |F 0 h - F 0 (-h) - 2 * h * G| / (2 * h * (α * h)) := by
        rw [heq, abs_div, abs_of_pos h2h]
        field_simp
      have hR : (∫ s in (0:ℝ)..α * h, E h s) / (2 * h * (α * h)) + K * α / 2 =
          ((∫ s in (0:ℝ)..α * h, E h s) + K * (α * h) ^ 2) / (2 * h * (α * h)) := by
        field_simp
      rw [hL, hR]
      exact div_le_div_of_nonneg_right hb hden.le
    have hleft : Tendsto (fun h => |(F 0 h - F 0 (-h)) / (2 * h) - G|) (𝓝[>] 0)
        (𝓝 |H - G|) := (hH.sub_const G).abs
    have hright := (hrect α hα).add_const (K * α / 2)
    rw [zero_add] at hright
    exact le_of_tendsto_of_tendsto hleft hright hev
  have hzero : |H - G| ≤ 0 := by
    apply le_of_forall_pos_le_add
    intro ε hε
    have h := hbound (2 * ε / (K + 1)) (by positivity)
    have hle : K * (2 * ε / (K + 1)) / 2 ≤ ε := by
      rw [show K * (2 * ε / (K + 1)) / 2 = ε * (K / (K + 1)) by field_simp]
      have : K / (K + 1) ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
      nlinarith
    linarith
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hzero (abs_nonneg _)))

end Submission.Obl.br3_weak_contact_tangential_trace_identity
