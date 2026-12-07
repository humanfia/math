import Mathlib
import ChallengeDeps

open LeanEval.KnotTheory.Quadrisecant

namespace Submission.Obl.qsec_c1_isotopy_of_clean_crossing

/-- The retained arc and three chords, parametrized with the original period. -/
noncomputable def polygon (r : ℝ → Space) (δ a b t : ℝ) : Space :=
  let q := t - (⌊t / period⌋ : ℝ) * period
  let w := b - a
  if q ≤ δ then r a + (q / δ) • (r (a + δ) - r a)
  else if q ≤ w - δ then r (a + q)
  else if q ≤ w then
    r (b - δ) + ((q - (w - δ)) / δ) • (r b - r (b - δ))
  else r b + ((q - w) / (period - w)) • (r a - r b)

/-- A triangle with its first two edges assigned duration `δ`. -/
noncomputable def triangle (p₀ p₁ p₂ : Space) (δ t : ℝ) : Space :=
  let q := t - (⌊t / period⌋ : ℝ) * period
  if q ≤ δ then p₀ + (q / δ) • (p₁ - p₀)
  else if q ≤ 2 * δ then p₁ + ((q - δ) / δ) • (p₂ - p₁)
  else p₂ + ((q - 2 * δ) / (period - 2 * δ)) • (p₀ - p₂)

/-- The box average, whose first derivative is a difference quotient. -/
noncomputable def average (ε : ℝ) (f : ℝ → Space) (t : ℝ) : Space :=
  ((2 * ε)⁻¹ : ℝ) • (∫ u in t - ε..t + ε, f u)

/-- At the lower boundary, the middle arc disappears and the formulas coincide. -/
theorem polygon_eq_triangle (r : ℝ → Space) (δ a b : ℝ) (hw : b - a = 2 * δ) :
    polygon r δ a b = triangle (r a) (r (a + δ)) (r b) δ := by
  have hb : b - δ = a + δ := by linarith
  have hδ : 2 * δ - δ = δ := by ring
  funext t
  by_cases hq : t - (⌊t / period⌋ : ℝ) * period ≤ δ
  · simp [polygon, triangle, hq]
  · simp [polygon, triangle, hw, hb, hδ, hq]

end Submission.Obl.qsec_c1_isotopy_of_clean_crossing
