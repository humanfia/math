import Submission.Obl.br3_isotropic_uniform_rate_gap.ZeroAspect
import Submission.Obl.br3_fixed_shape_cap_standardization.FixedShape

namespace Submission.Obl.br3_isotropic_uniform_rate_gap

open Finset
open Submission.Lib.BR3Transport
open Submission.Obl.br3_fixed_shape_cap_standardization

/-- The input rate, independent of the cap weight, survives the duration and
common-depth normalizations. The error is uniform on compact positive durations. -/
theorem fixed_rate_uniform {γ β K τ κ : ℝ}
    (H : ∀ E : ℝ, 0 ≤ E → UniformRate γ β E)
    (hκ : 0 < κ) (hτ : 0 < τ) (hτK : τ ≤ K) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e < min e₀ 1 →
    ∀ t L : ℝ, τ ≤ t → t ≤ L → L ≤ K →
    ∀ B A : ℝ, 0 ≤ B → B ≤ A → A + t ≤ L →
    ∀ n m : ℕ, ∀ (p : Fin n → Fin m → ℝ) (μ : Fin n → ℝ) (ν : Fin m → ℝ)
      (V A₀ : Fin n → ℂ) (c : Fin m → ℝ) (r z w : Fin m → ℂ) (h : ℝ),
    (∀ i j, 0 ≤ p i j) → (∑ i, ∑ j, p i j) = 1 →
    (∀ i, μ i = ∑ j, p i j) → (∀ j, ν j = ∑ i, p i j) →
    (∀ j, c j ∈ Set.Icc (0 : ℝ) 1 ∧ ‖r j‖ = 1) →
    (∀ j k, c j ≠ c k → e ^ t ≤ |c j - c k|) →
    (∀ i j, 0 < p i j →
      InRectangle (V i) (z j) (r j) (e ^ B) (e ^ A) ∧
      InRectangle (A₀ i + c j • V i) (w j) (r j) (e ^ (B + t)) (e ^ (A + t))) →
    CapMassBound e γ L μ V A₀ h →
      (1 + γ) * B + (1 - γ) * A - logTransport p μ ν c / Real.log (1 / e) ≤
        h + β * t + κ := by
  have hK : 0 < K := hτ.trans_le hτK
  let loss := κ / (2 * K)
  have hloss : 0 < loss := div_pos hκ (by positivity)
  have hlossK : loss * K = κ / 2 := by dsimp [loss]; field_simp
  obtain ⟨ρ₀, hρ₀, Hρ⟩ := H (K / τ) (div_nonneg hK.le hτ.le) loss hloss
  obtain ⟨e₁, he₁, He₁⟩ := exists_precision_threshold (C := Real.log 14641)
    (κ := κ / 2) (by positivity)
  let e₂ := (min ρ₀ 1) ^ (1 / τ)
  have he₂ : 0 < e₂ := Real.rpow_pos_of_pos (lt_min hρ₀ zero_lt_one) _
  refine ⟨min e₁ e₂, lt_min he₁ he₂, ?_⟩
  intro e he he₀ t L hτt htL hLK B A hB hBA hAL n m p μ ν V A₀ c r z w h
    hp hprob hrow hcol hc hsep hcompat hroot
  have he1 : e < 1 := he₀.trans_le (min_le_right _ _)
  have hee₁ : e < min e₁ 1 := lt_min
    (he₀.trans_le ((min_le_left _ _).trans (min_le_left _ _))) he1
  have hee₂ : e < e₂ := he₀.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have ht : 0 < t := hτ.trans_le hτt
  have hρ : e ^ t < min ρ₀ 1 := by
    calc
      e ^ t ≤ e ^ τ := Real.rpow_le_rpow_of_exponent_ge he he1.le hτt
      _ < e₂ ^ τ := Real.rpow_lt_rpow he.le hee₂ hτ
      _ = min ρ₀ 1 := by
        dsimp [e₂]
        rw [← Real.rpow_mul (le_min hρ₀.le zero_le_one)]
        rw [one_div_mul_cancel hτ.ne', Real.rpow_one]
  have hαE : (A - B) / t ≤ K / τ := by
    apply (div_le_div_iff₀ ht hτ).mpr
    calc
      (A - B) * τ ≤ K * τ := mul_le_mul_of_nonneg_right (by linarith) hτ.le
      _ ≤ K * t := mul_le_mul_of_nonneg_left hτt hK.le
  have hunit : UnitCase γ (β - γ + loss) (K / τ) (e ^ t) :=
    Hρ (e ^ t) (Real.rpow_pos_of_pos he t) hρ
  have hh := fixed_shape_bound he he1 ht hB hBA hAL hαE hunit
    p μ ν V A₀ c r z w hp hprob hrow hcol hc hsep hcompat hroot
  have herr := He₁ e he hee₁
  have hlosst : loss * t ≤ κ / 2 := by
    rw [← hlossK]
    exact mul_le_mul_of_nonneg_left (htL.trans hLK) hloss.le
  nlinarith only [hh, herr, hlosst]

end Submission.Obl.br3_isotropic_uniform_rate_gap
