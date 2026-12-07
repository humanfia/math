import Submission.Obl.k4_scalar_guarded_tangent_preparation.DensityMass
import Submission.Obl.k4_profile_density_bounds.Asymptotics

namespace Submission.Obl.k4_scalar_guarded_tangent_preparation

open MeasureTheory Filter Set
open scoped ENNReal

/-- A profile cannot have a negative exponent when subpower portions of
the ORIGINAL law admit arbitrarily small positive-power density ceilings.
The retained portions need not have the same density as the original law. -/
theorem nonnegative_profile_of_retained_ceilings
    {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    (N : ℕ → ℝ) (hN : ∀ k, 2 ≤ N k) (hNt : Tendsto N atTop atTop)
    (W : ℕ → ℕ) (ω : (k : ℕ) → Fin (W k) → ℝ≥0∞)
    (μ : (k : ℕ) → Fin (W k) → Measure Ω) (reference : Measure Y)
    (obs : ℕ → Ω → Y) (hobs : ∀ k, Measurable (obs k))
    (g : (k : ℕ) → Fin (W k) → Y → ℝ≥0∞) (hg : ∀ k i, Measurable (g k i))
    (hlaw : ∀ k i, (μ k i).map (obs k) = reference.withDensity (g k i))
    (hmass : ∀ k, (∑ i, ω k i * μ k i univ) ≤ 1) (f : ℝ)
    (htail : ∀ τ : ℝ, 0 < τ → ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop,
      (∑ i, ω k i * μ k i {x | g k i (obs k x) < ENNReal.ofReal (N k ^ (-f - τ))}) ≤
        ENNReal.ofReal (N k ^ (-c)))
    (hmasks : ∀ τ : ℝ, 0 < τ →
      ∃ ρ : (k : ℕ) → Fin (W k) → Measure Ω,
        (∀ k i, ρ k i ≤ μ k i) ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
          ENNReal.ofReal (N k ^ (-ε)) ≤ ∑ i, ω k i * ρ k i univ) ∧
        ∀ᶠ k in atTop, ∀ i,
          (ρ k i).map (obs k) ≤ ENNReal.ofReal (N k ^ τ) • reference) :
    0 ≤ f := by
  by_contra! hf
  let τ := -f / 4
  have hτ : 0 < τ := by dsimp only [τ]; linarith
  obtain ⟨c, hc, hbad⟩ := htail τ hτ
  obtain ⟨ρ, hρ, hret, hcap⟩ := hmasks τ hτ
  let ε := min τ (c / 2)
  have hε : 0 < ε := lt_min hτ (by positivity)
  have hετ : ε ≤ τ := min_le_left _ _
  have hεc : ε ≤ c / 2 := min_le_right _ _
  have hexp : f + 2 * τ < -ε := by dsimp only [τ] at hετ ⊢; linarith
  have hfirst := Submission.Obl.k4_profile_density_bounds.eventually_const_mul_rpow_lt
    hNt (show -c < -ε by linarith) (2 : ℝ)
  have hsecond := Submission.Obl.k4_profile_density_bounds.eventually_const_mul_rpow_lt
    hNt hexp (2 : ℝ)
  have hfalse : ∀ᶠ (k : ℕ) in atTop, False := by
    filter_upwards [hret ε hε, hcap, hbad, hfirst, hsecond] with k hkret hkcap hkbad hkfirst hksecond
    have hN0 : 0 < N k := by linarith [hN k]
    have hq : ENNReal.ofReal (N k ^ τ) ≤
        ENNReal.ofReal (N k ^ (f + 2 * τ)) * ENNReal.ofReal (N k ^ (-f - τ)) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hN0.le _), ← Real.rpow_add hN0]
      have heq : f + 2 * τ + (-f - τ) = τ := by ring
      rw [heq]
    have hupper := weighted_current_mass_le_original_lower_tail (μ k) (ρ k) (hρ k)
      reference (obs k) (hobs k) (g k) (hg k) (hlaw k) (ω k)
      (ENNReal.ofReal (N k ^ τ)) (ENNReal.ofReal (N k ^ (-f - τ)))
      (ENNReal.ofReal (N k ^ (f + 2 * τ))) hkcap hq
    have hle : ENNReal.ofReal (N k ^ (-ε)) ≤
        ENNReal.ofReal (N k ^ (-c)) + ENNReal.ofReal (N k ^ (f + 2 * τ)) := by
      apply hkret.trans
      apply hupper.trans
      exact add_le_add hkbad (by simpa only [mul_one] using
        (mul_le_mul le_rfl (hmass k) bot_le bot_le :
          ENNReal.ofReal (N k ^ (f + 2 * τ)) * (∑ i, ω k i * μ k i univ) ≤
            ENNReal.ofReal (N k ^ (f + 2 * τ)) * 1))
    have hreal := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)).mpr hle
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hN0.le (-ε)),
      ENNReal.toReal_ofReal (Real.rpow_nonneg hN0.le (-c)),
      ENNReal.toReal_ofReal (Real.rpow_nonneg hN0.le (f + 2 * τ))] at hreal
    linarith
  obtain ⟨k, hk⟩ := hfalse.exists
  exact hk

end Submission.Obl.k4_scalar_guarded_tangent_preparation
