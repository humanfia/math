import Mathlib

/-!
# Approximate roots of a hidden quadratic

For `f(W) = A + B W + C W²` with `|f(w)| ≤ ε` and `|f'(w)| ≥ b > 0` at a point `w`:
* low curvature (`8 |C| ε ≤ b²`): `f` has an exact root `w*` with `|w - w*| ≤ 2ε/b` and
  `f'(w*)` of the sign of `f'(w)`;
* high curvature (`C ≠ 0`): `w` lies within `|f'(w)| / (2|C|)` of the vertex `-B/(2C)`.

The curvature `C` of a hidden test of total degree two is a global constant, so each true
label is either of low curvature (its incidences lie near exact root branches) or of high
curvature (its incidences lie near the vertex sheet `-B/(2C)`, affine in the base). This is
the case split of the native-signal regularity of projected groups (paper Section 8.2).

Adapted from: here:o200 (session x0701, Submission/Obl/k4_finite_projected_horizontal_candidates/RootPerturbation.lean).
-/

namespace Submission.Lib.K4ProjectedGroups

noncomputable section

/-- The high curvature case: distance to the vertex. -/
theorem dist_vertex_eq {B C w : ℝ} (hC : C ≠ 0) :
    |w - (-B / (2 * C))| = |B + 2 * C * w| / (2 * |C|) := by
  have h2C : (2 * C) ≠ 0 := mul_ne_zero two_ne_zero hC
  have : w - (-B / (2 * C)) = (B + 2 * C * w) / (2 * C) := by field_simp; ring
  rw [this, abs_div, abs_mul, abs_two]

/-- The low curvature case: an exact root nearby, on the branch of the same derivative sign. -/
theorem exists_root_near {A B C w ε b : ℝ} (hb : 0 < b) (hε : 0 ≤ ε)
    (hf : |A + B * w + C * w ^ 2| ≤ ε) (hd : b ≤ |B + 2 * C * w|) (hcurv : 8 * |C| * ε ≤ b ^ 2) :
    ∃ w' : ℝ, A + B * w' + C * w' ^ 2 = 0 ∧ |w - w'| ≤ 2 * ε / b ∧
      0 < (B + 2 * C * w') * (B + 2 * C * w) := by
  -- shift to the point: f(w + h) = f₀ + d h + C h²
  set f₀ := A + B * w + C * w ^ 2 with hf₀
  set d := B + 2 * C * w with hd'
  have hdpos : 0 < |d| := lt_of_lt_of_le hb hd
  have hd0 : d ≠ 0 := abs_pos.mp hdpos
  have key : ∀ h : ℝ, A + B * (w + h) + C * (w + h) ^ 2 = f₀ + d * h + C * h ^ 2 := by
    intro h; simp only [hf₀, hd']; ring
  -- the root of `f₀ + d h + C h²` of small modulus
  by_cases hC : C = 0
  · refine ⟨w + (-f₀ / d), ?_, ?_, ?_⟩
    · rw [key, hC]; field_simp; ring
    · rw [show w - (w + -f₀ / d) = f₀ / d by ring, abs_div]
      calc |f₀| / |d| ≤ ε / b := div_le_div₀ hε hf hb hd
        _ ≤ 2 * ε / b := by
          apply div_le_div_of_nonneg_right _ hb.le; linarith
    · have hB0 : B ≠ 0 := by
        intro hB; apply hd0; rw [hd', hB, hC]; ring
      rw [hC]; simp only [zero_mul, mul_zero, add_zero]
      rw [show d = B by rw [hd', hC]; ring]
      exact mul_self_pos.mpr hB0
  · -- discriminant d² - 4 C f₀ ≥ d²/2 > 0
    have hdisc : d ^ 2 / 2 ≤ d ^ 2 - 4 * C * f₀ := by
      have h1 : |4 * C * f₀| ≤ 4 * |C| * ε := by
        rw [abs_mul, abs_mul]; norm_num
        exact mul_le_mul_of_nonneg_left hf (by positivity)
      have h2 : b ^ 2 ≤ d ^ 2 := by
        rw [← sq_abs d]; exact pow_le_pow_left₀ hb.le hd 2
      have := (abs_le.mp h1).2
      nlinarith [neg_abs_le (4 * C * f₀)]
    have hd2 : 0 < d ^ 2 := by positivity
    have hDpos : 0 < d ^ 2 - 4 * C * f₀ := by linarith
    set s := Real.sqrt (d ^ 2 - 4 * C * f₀) with hs
    have hs2 : s ^ 2 = d ^ 2 - 4 * C * f₀ := Real.sq_sqrt hDpos.le
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    -- the small root: h = -2 f₀ / (d + sign(d) s)
    set e := if 0 ≤ d then d + s else d - s with he
    have he_abs : |d| ≤ |e| := by
      by_cases hd0' : 0 ≤ d
      · simp only [he, hd0', ite_true]; rw [abs_of_nonneg hd0', abs_of_nonneg (by linarith)]
        linarith
      · simp only [he, hd0', ite_false]; push Not at hd0'
        rw [abs_of_neg hd0', abs_of_neg (by linarith)]; linarith
    have he0 : e ≠ 0 := by
      intro h; rw [h, abs_zero] at he_abs; linarith
    -- e * e' = 4 C f₀ where e' is the conjugate; the root is h = -2 f₀ / e
    set h := -2 * f₀ / e with hh
    have hroot : f₀ + d * h + C * h ^ 2 = 0 := by
      have hlin : e ^ 2 - 2 * d * e + 4 * C * f₀ = 0 := by
        by_cases hd0' : 0 ≤ d
        · simp only [he, hd0', ite_true]; nlinarith [hs2]
        · simp only [he, hd0', ite_false]; nlinarith [hs2]
      have hval : f₀ + d * h + C * h ^ 2 = f₀ * (e ^ 2 - 2 * d * e + 4 * C * f₀) / e ^ 2 := by
        simp only [hh]
        field_simp
        ring
      rw [hval, hlin, mul_zero, zero_div]
    refine ⟨w + h, by rw [key, hroot], ?_, ?_⟩
    · rw [show w - (w + h) = -h by ring, abs_neg, hh, abs_div, abs_mul]
      norm_num
      rw [div_le_div_iff₀ (abs_pos.mpr he0) hb]
      calc 2 * |f₀| * b ≤ 2 * ε * b := by
            apply mul_le_mul_of_nonneg_right _ hb.le; linarith
        _ ≤ 2 * ε * |e| := by
            apply mul_le_mul_of_nonneg_left (hd.trans he_abs) (by positivity)
    · -- derivative at the root: d + 2 C h, same sign as d since |2 C h| ≤ |d|/2
      have hsmall : |2 * C * h| ≤ |d| / 2 := by
        rw [hh, show 2 * C * (-2 * f₀ / e) = -(4 * C * f₀) / e by ring, abs_div, abs_neg]
        rw [div_le_iff₀ (abs_pos.mpr he0)]
        have h1 : |4 * C * f₀| ≤ 4 * |C| * ε := by
          rw [abs_mul, abs_mul]; norm_num
          exact mul_le_mul_of_nonneg_left hf (by positivity)
        have h2 : 4 * |C| * ε ≤ b ^ 2 / 2 := by linarith
        have h3 : b ^ 2 / 2 ≤ |d| / 2 * |e| := by
          have := hd.trans he_abs
          nlinarith [abs_nonneg e]
        linarith
      have hsum : d + 2 * C * h = B + 2 * C * (w + h) := by simp only [hd']; ring
      rw [← hsum]
      rcases lt_or_gt_of_ne hd0 with hneg | hpos
      · have := abs_le.mp hsmall
        rw [abs_of_neg hneg] at this
        nlinarith [this.1, this.2]
      · have := abs_le.mp hsmall
        rw [abs_of_pos hpos] at this
        nlinarith [this.1, this.2]

end

end Submission.Lib.K4ProjectedGroups
