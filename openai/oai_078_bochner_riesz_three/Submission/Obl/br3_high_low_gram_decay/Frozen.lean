import Submission.Obl.br3_high_low_gram_decay.GramDecay

/-!
# The frozen form of the Gram decay

Specialization of `gram_radial` to the fine half-width `2ρ` and the coarse half-width
`Kρ - ρ/2`, with the amplitude `Kρ`.
-/

namespace Submission.Obl.br3_high_low_gram_decay

open MeasureTheory

/-- `R / max R d` is monotone in `R > 0`. -/
theorem div_max_mono {R R' d : ℝ} (hR : 0 < R) (hRR' : R ≤ R') :
    R / max R d ≤ R' / max R' d := by
  have hR' : 0 < R' := hR.trans_le hRR'
  rcases le_total d R with hd | hd
  · rw [max_eq_left hd, max_eq_left (hd.trans hRR'), div_self hR.ne', div_self hR'.ne']
  · rw [max_eq_right hd]
    have hdpos : 0 < d := hR.trans_le hd
    rcases le_total d R' with hd' | hd'
    · rw [max_eq_left hd', div_self hR'.ne']
      exact (div_le_one hdpos).mpr hd
    · rw [max_eq_right hd']
      exact div_le_div_of_nonneg_right hRR' hdpos.le

theorem frozen_gram_decay : ∃ (χ : ℝ → ℝ) (A : ℝ), 1 ≤ A ∧ Continuous χ ∧
    (∀ t : ℝ, 0 ≤ χ t) ∧ (∀ t : ℝ, |t| ≤ 2 → χ t = 1) ∧ (∀ t : ℝ, 3 ≤ |t| → χ t = 0) ∧
    ∀ ρ K : ℝ, 0 < ρ → 4 ≤ K → K * ρ ≤ 1 →
    ∀ H : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ → ℝ,
    (∀ (l : EuclideanSpace ℝ (Fin 2)) (y : ℝ × ℝ),
      H l y = (Set.Icc (-(2 * ρ)) (2 * ρ)).indicator (fun _ : ℝ => (1 : ℝ))
        (y.2 - l 0 * y.1 - l 1) - (2 * ρ / (K * ρ - ρ / 2)) *
        (Set.Icc (-(K * ρ - ρ / 2)) (K * ρ - ρ / 2)).indicator (fun _ : ℝ => (1 : ℝ))
          (y.2 - l 0 * y.1 - l 1)) →
    ∀ l l' : EuclideanSpace ℝ (Fin 2), (|l 0| ≤ 1 ∧ |l 1| ≤ 1) → (|l' 0| ≤ 1 ∧ |l' 1| ≤ 1) →
    (MeasureTheory.Integrable (fun y : ℝ × ℝ => χ y.1 * (H l y * H l' y))
      MeasureTheory.volume ∧
    |∫ y : ℝ × ℝ, χ y.1 * (H l y * H l' y)| ≤
      A * (K * ρ) * (K * ρ / max (K * ρ) (dist l l')) ^ 3) := by
  obtain ⟨C₂, hC₂, hrad⟩ := gram_radial
  refine ⟨window, max C₂ 1, le_max_right _ _, window_continuous, window_nonneg,
    fun t ht => window_eq_one ht, fun t ht => window_eq_zero ht, ?_⟩
  intro ρ K hρ hK _hKρ H hH l l' _hl _hl'
  have ha : 0 < 2 * ρ := by positivity
  have haR : 2 * ρ ≤ K * ρ - ρ / 2 := by nlinarith
  have hR : 0 < K * ρ - ρ / 2 := ha.trans_le haR
  have hHeq : ∀ m y, H m y = tube (2 * ρ) (K * ρ - ρ / 2) m y := by
    intro m y; rw [hH]; rfl
  have hfun : (fun y : ℝ × ℝ => window y.1 * (H l y * H l' y)) =
      fun y => window y.1 * (tube (2 * ρ) (K * ρ - ρ / 2) l y *
        tube (2 * ρ) (K * ρ - ρ / 2) l' y) := by
    funext y; rw [hHeq, hHeq]
  refine ⟨?_, ?_⟩
  · rw [hfun]; exact gram_integrand_integrable ha.le haR l l'
  · rw [hfun]
    change |gram (2 * ρ) (K * ρ - ρ / 2) l l'| ≤ _
    have h1 := hrad (2 * ρ) (K * ρ - ρ / 2) ha haR l l'
    have hle : K * ρ - ρ / 2 ≤ K * ρ := by linarith
    have h2 := div_max_mono (d := dist l l') hR hle
    have h3 : ((K * ρ - ρ / 2) / max (K * ρ - ρ / 2) (dist l l')) ^ 3 ≤
        (K * ρ / max (K * ρ) (dist l l')) ^ 3 :=
      pow_le_pow_left₀ (div_nonneg hR.le (hR.le.trans (le_max_left _ _))) h2 3
    have h4 : C₂ * (K * ρ - ρ / 2) ≤ max C₂ 1 * (K * ρ) :=
      mul_le_mul (le_max_left _ _) hle hR.le (hC₂.le.trans (le_max_left _ _))
    calc |gram (2 * ρ) (K * ρ - ρ / 2) l l'| ≤
          C₂ * (K * ρ - ρ / 2) * ((K * ρ - ρ / 2) / max (K * ρ - ρ / 2) (dist l l')) ^ 3 := h1
      _ ≤ max C₂ 1 * (K * ρ) * (K * ρ / max (K * ρ) (dist l l')) ^ 3 :=
          mul_le_mul h4 h3 (by positivity) (by positivity)

end Submission.Obl.br3_high_low_gram_decay
