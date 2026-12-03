import Submission.Obl.br3_fixed_shape_cap_standardization.FixedShape

namespace Submission.Obl.br3_fixed_shape_cap_standardization

open Finset
open Submission.Lib.BR3Transport

set_option linter.unusedVariables false

/-- The threshold in the normalized estimate is uniform over durations
bounded below by a positive constant. -/
theorem normalized_to_fixed : NormalizedEstimate → FixedEstimate := by
  intro H γ κ K τ D hγ hγ1 hκ hτ hτK hD
  have hK : 0 < K := hτ.trans_le hτK
  let δ := κ / (2 * K)
  have hδ : 0 < δ := div_pos hκ (by positivity)
  have hδK : δ * K = κ / 2 := by dsimp [δ]; field_simp
  obtain ⟨ρ₀, hρ₀, Hρ⟩ := H γ δ (K / τ) hγ hγ1 hδ (div_nonneg hK.le hτ.le)
  obtain ⟨e₁, he₁, He₁⟩ := exists_precision_threshold (C := Real.log 14641) (κ := κ / 2)
    (by positivity)
  let e₂ := (min ρ₀ 1) ^ (1 / τ)
  have he₂ : 0 < e₂ := Real.rpow_pos_of_pos (lt_min hρ₀ zero_lt_one) _
  refine ⟨min e₁ e₂, lt_min he₁ he₂, ?_⟩
  intro e he he₀ t L hτt htL hLK b a hb hba hatL n m p μ ν V A₀ c r z w h
    hp hprob hrow hcol hnorm hc hsep hcompat hroot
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
  have hαE : (a - b) / t ≤ K / τ := by
    apply (div_le_div_iff₀ ht hτ).mpr
    calc
      (a - b) * τ ≤ K * τ := mul_le_mul_of_nonneg_right (by linarith) hτ.le
      _ ≤ K * t := mul_le_mul_of_nonneg_left hτt hK.le
  have hunit : UnitCase γ δ (K / τ) (e ^ t) := Hρ (e ^ t) (Real.rpow_pos_of_pos he t) hρ
  have hcomp : ∀ i j, 0 < p i j →
      InRectangle (V i) (z j) (r j) (e ^ b) (e ^ a) ∧
      InRectangle (A₀ i + c j • V i) (w j) (r j) (e ^ (b + t)) (e ^ (a + t)) := by
    intro i j hij
    have hh := hcompat i j hij
    exact ⟨⟨hh.1, hh.2.1⟩, ⟨hh.2.2.1, hh.2.2.2⟩⟩
  have hh := fixed_shape_bound he he1 ht hb hba hatL hαE hunit
    p μ ν V A₀ c r z w hp hprob hrow hcol hc hsep hcomp hroot
  have herr := He₁ e he hee₁
  have hδt : δ * t ≤ κ / 2 := by
    rw [← hδK]
    exact mul_le_mul_of_nonneg_left (htL.trans hLK) hδ.le
  change (1 + γ) * b + (1 - γ) * a - logTransport p μ ν c / Real.log (1 / e) ≤ _
  linarith

end Submission.Obl.br3_fixed_shape_cap_standardization
