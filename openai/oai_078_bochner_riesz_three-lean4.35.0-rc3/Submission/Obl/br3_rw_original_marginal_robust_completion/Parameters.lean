import Submission.Obl.br3_rw_two_scale_projection_exclusion.Final
namespace Submission.Obl.br3_rw_original_marginal_robust_completion
open Submission.Obl.br3_rw_two_scale_projection_exclusion

/-- Choose the small loss after epsilon, with reserves for all deletions and shifted bins. -/
theorem exists_completion_parameters (η h ζ ε : ℝ) (hη : 0 < η) (hh : 0 < h)
    (hζ : 0 < ζ) (hε : 0 < ε) (_hζη : 4 * ζ ≤ η) :
    ∃ θ D : ℝ, 0 < θ ∧ 0 < D ∧ θ ≤ ε ∧ 2 * θ ≤ η ∧
    ∀ r : ℝ, 0 < r → r < D → r < 1 →
      ((r * r) ^ ε + 2 * (r * r) ^ ζ + (r * r) ^ (h / 2) ≤ (r * r) ^ θ) ∧
      (∀ a : ℝ, 2 * r ^ (-a + h) < r ^ (-a + h / 4)) := by
  let m := min ε (min ζ (min (h / 2) (η / 2)))
  have hm : 0 < m := lt_min hε (lt_min hζ (lt_min (by positivity) (by positivity)))
  have hmε : m ≤ ε := min_le_left _ _
  have hmζ : m ≤ ζ := (min_le_right _ _).trans (min_le_left _ _)
  have hmh : m ≤ h / 2 := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have hmη : m ≤ η / 2 := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))
  let θ := m / 4
  have hθ : 0 < θ := by dsimp [θ]; positivity
  obtain ⟨D₁, hD₁, H₁⟩ := exists_small_rpow 4 (6 * θ) (by positivity)
  obtain ⟨D₂, hD₂, H₂⟩ := exists_small_rpow 4 (3 * h / 4) (by positivity)
  refine ⟨θ, min D₁ D₂, hθ, lt_min hD₁ hD₂, ?_, ?_, ?_⟩
  · dsimp only [θ]; linarith
  · dsimp only [θ]; linarith
  · intro r hr hrD hr1
    have h₁ := H₁ r hr (lt_of_lt_of_le hrD (min_le_left _ _))
    have h₂ := H₂ r hr (lt_of_lt_of_le hrD (min_le_right _ _))
    have hδ : 0 < r * r := mul_pos hr hr
    have hδ1 : r * r ≤ 1 := by nlinarith
    constructor
    · have hεpow : (r * r) ^ ε ≤ (r * r) ^ (4 * θ) :=
        Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by dsimp only [θ]; linarith)
      have hζpow : (r * r) ^ ζ ≤ (r * r) ^ (4 * θ) :=
        Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by dsimp only [θ]; linarith)
      have hhpow : (r * r) ^ (h / 2) ≤ (r * r) ^ (4 * θ) :=
        Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by dsimp only [θ]; linarith)
      have hp : 4 * (r * r) ^ (4 * θ) ≤ (r * r) ^ θ := by
        rw [mul_self_rpow hr, mul_self_rpow hr]
        convert mul_rpow_add_le (x := 2 * θ) hr h₁ using 1 <;> (congr 2; ring)
      linarith
    · intro a
      have hp : 4 * r ^ (-a + h) ≤ r ^ (-a + h / 4) := by
        convert mul_rpow_add_le (x := -a + h / 4) hr h₂ using 1 <;> (congr 2; ring)
      have hz := Real.rpow_pos_of_pos hr (-a + h)
      linarith
end Submission.Obl.br3_rw_original_marginal_robust_completion
