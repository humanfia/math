import Mathlib

namespace Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization

/-- The one-dimensional estimate used on parallel curvature components.
Only a finite interval of length `r` is needed. -/
theorem derivative_bound_of_second_bound
    (f f₁ f₂ : ℝ → ℝ) (a b r t : ℝ) (hr : 0 < r)
    (hf : ∀ x, HasDerivAt f (f₁ x) x)
    (hf₁ : ∀ x, HasDerivAt f₁ (f₂ x) x)
    (hbound : ∀ x, |f x| ≤ a)
    (hsecond : ∀ x, |f₂ x| ≤ b) :
    |f₁ t| ≤ 2 * a / r + b * r := by
  have hb : 0 ≤ b := (abs_nonneg (f₂ t)).trans (hsecond t)
  have htr : t < t + r := by linarith
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f₁ htr
    (fun x _ => (hf x).continuousAt.continuousWithinAt) (fun x _ => hf x)
  have hdiff : |f₁ c - f₁ t| ≤ b * |c - t| := by
    have hh := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun x _ => (hf₁ x).differentiableAt)
      (fun x _ => by simpa only [(hf₁ x).deriv, Real.norm_eq_abs] using hsecond x)
      (show t ∈ (Set.univ : Set ℝ) by trivial)
      (show c ∈ (Set.univ : Set ℝ) by trivial)
    simpa only [Real.norm_eq_abs] using hh
  have hct : |c - t| ≤ r := by rw [abs_of_pos (sub_pos.mpr hc.1)]; linarith [hc.2]
  have hfc : |f₁ c| ≤ 2 * a / r := by
    rw [hslope, show t + r - t = r by ring, abs_div, abs_of_pos hr]
    apply div_le_div_of_nonneg_right _ hr.le
    calc
      |f (t + r) - f t| ≤ |f (t + r)| + |f t| := abs_sub _ _
      _ ≤ 2 * a := by linarith [hbound (t + r), hbound t]
  calc
    |f₁ t| ≤ |f₁ c| + |f₁ c - f₁ t| := by
      simpa only [sub_sub_cancel] using abs_sub (f₁ c) (f₁ c - f₁ t)
    _ ≤ 2 * a / r + b * r := add_le_add hfc (hdiff.trans (mul_le_mul_of_nonneg_left hct hb))

/-- Uniform second derivative control gives a modulus from small amplitude
to a small first derivative. The chosen modulus depends only on the bounds. -/
theorem derivative_small_of_second_bound (b δ : ℝ) (hb : 0 ≤ b) (hδ : 0 < δ) :
    ∃ a : ℝ, 0 < a ∧ ∀ f f₁ f₂ : ℝ → ℝ,
      (∀ x, HasDerivAt f (f₁ x) x) →
      (∀ x, HasDerivAt f₁ (f₂ x) x) →
      (∀ x, |f x| ≤ a) → (∀ x, |f₂ x| ≤ b) → ∀ t, |f₁ t| ≤ δ := by
  let r := δ / (2 * (b + 1))
  have hb₁ : 0 < b + 1 := by linarith
  have hr : 0 < r := div_pos hδ (mul_pos (by norm_num) hb₁)
  refine ⟨δ * r / 4, by positivity, ?_⟩
  intro f f₁ f₂ hf hf₁ hbound hsecond t
  have hh := derivative_bound_of_second_bound f f₁ f₂ (δ * r / 4) b r t hr
    hf hf₁ hbound hsecond
  have ha : 2 * (δ * r / 4) / r = δ / 2 := by field_simp; ring
  rw [ha] at hh
  have hbr : b * r ≤ δ / 2 := by
    have heq : 2 * (b + 1) * r = δ := by
      dsimp [r]
      field_simp
    nlinarith
  linarith

end Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization
