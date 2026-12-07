/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/ApertureBound.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0448, commit 46fd597623c5.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/ApertureBound.lean.
The source includes the work of x0291 and the attributed x0237 standardization adapters.
Relocated to o134 by x0483; the imports and namespace now belong to this obligation.
-/

import Submission.Lib.BR3RateModel
import Submission.Obl.br3_fixed_shape_cap_standardization.FixedShape

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset
open Submission.Lib.BR3RateModel
open Submission.Lib.BR3Transport (InRectangle)

/-- One finite aperture test before its duration and common width are normalized. -/
structure ApertureTable (γ e t L b a : ℝ) where
  n : ℕ
  m : ℕ
  p : Fin n → Fin m → ℝ
  μ : Fin n → ℝ
  ν : Fin m → ℝ
  V : Fin n → ℂ
  A₀ : Fin n → ℂ
  c : Fin m → ℝ
  r : Fin m → ℂ
  z : Fin m → ℂ
  w : Fin m → ℂ
  level : ℝ
  nonneg : ∀ i j, 0 ≤ p i j
  prob : (∑ i, ∑ j, p i j) = 1
  row : ∀ i, μ i = ∑ j, p i j
  col : ∀ j, ν j = ∑ i, p i j
  time : ∀ j, c j ∈ Set.Icc (0 : ℝ) 1 ∧ ‖r j‖ = 1
  sep : ∀ j k, c j ≠ c k → e ^ t ≤ |c j - c k|
  width : ∀ i j, 0 < p i j →
    InRectangle (V i) (z j) (r j) (e ^ b) (e ^ a) ∧
    InRectangle (A₀ i + c j • V i) (w j) (r j) (e ^ (b + t)) (e ^ (a + t))
  cap : CapMassBound e γ L μ V A₀ level

noncomputable def ApertureTable.score {γ e t L b a : ℝ}
    (F : ApertureTable γ e t L b a) : ℝ :=
  (1 + γ) * b + (1 - γ) * a - logTransport F.p F.μ F.ν F.c / Real.log (1 / e)

/-- The accepted fixed-shape standardization also works with an arbitrary
additive rate beta, while the cap weights keep the original gamma. -/
theorem aperture_bound_on_aspect {γ β E K τ κ : ℝ}
    (hκ : 0 < κ) (hτ : 0 < τ) (hτK : τ ≤ K)
    (H : FiniteBound γ β E) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e < min e₀ 1 →
      ∀ t L b a : ℝ, τ ≤ t → t ≤ L → L ≤ K →
        0 ≤ b → b ≤ a → a + t ≤ L → (a - b) / t ≤ E →
        ∀ F : ApertureTable γ e t L b a, F.score ≤ F.level + β * t + κ := by
  have hK : 0 < K := hτ.trans_le hτK
  let δ := κ / (2 * K)
  have hδ : 0 < δ := div_pos hκ (by positivity)
  have hδK : δ * K = κ / 2 := by dsimp [δ]; field_simp
  obtain ⟨ρ₀, hρ₀, Hρ⟩ := (finiteBound_iff_expanded γ β E).mp H δ hδ
  obtain ⟨e₁, he₁, He₁⟩ := Submission.Lib.BR3Transport.exists_precision_threshold
    (C := Real.log 14641) (κ := κ / 2) (by positivity)
  let e₂ := (min ρ₀ 1) ^ (1 / τ)
  have he₂ : 0 < e₂ := Real.rpow_pos_of_pos (lt_min hρ₀ zero_lt_one) _
  refine ⟨min e₁ e₂, lt_min he₁ he₂, ?_⟩
  intro e he he₀ t L b a hτt htL hLK hb hba hatL hαE F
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
        rw [← Real.rpow_mul (le_min hρ₀.le zero_le_one), one_div_mul_cancel hτ.ne',
          Real.rpow_one]
  have hunit : Submission.Obl.br3_fixed_shape_cap_standardization.UnitCase
      γ (β - γ + δ) E (e ^ t) := by
    intro a ha haE n m p μ ν V A₀ c r z w h hp hprob hrow hcol hnorm hc hsep hcompat hroot
    have hh := Hρ (e ^ t) (Real.rpow_pos_of_pos he t) hρ a ha haE n m
      p μ ν V A₀ c r z w h hp hprob hrow hcol hnorm hc hsep hcompat hroot
    linarith
  have hh := Submission.Obl.br3_fixed_shape_cap_standardization.fixed_shape_bound
    he he1 ht hb hba hatL hαE hunit F.p F.μ F.ν F.V F.A₀ F.c F.r F.z F.w
    F.nonneg F.prob F.row F.col F.time F.sep F.width F.cap
  have hδt : δ * t ≤ κ / 2 := by
    rw [← hδK]
    exact mul_le_mul_of_nonneg_left (htL.trans hLK) hδ.le
  have herr := He₁ e he hee₁
  change (1 + γ) * b + (1 - γ) * a -
    Submission.Obl.br3_fixed_shape_cap_standardization.logTransport F.p F.μ F.ν F.c /
      Real.log (1 / e) ≤ _ at hh
  change (1 + γ) * b + (1 - γ) * a -
    Submission.Obl.br3_fixed_shape_cap_standardization.logTransport F.p F.μ F.ν F.c /
      Real.log (1 / e) ≤ _
  nlinarith

/-- A convenient bound when only a compact horizon and positive minimum
duration have been fixed. -/
theorem aperture_bound_of_finiteBound {γ β K τ κ : ℝ}
    (hκ : 0 < κ) (hτ : 0 < τ) (hτK : τ ≤ K)
    (H : FiniteBound γ β (K / τ)) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e < min e₀ 1 →
      ∀ t L b a : ℝ, τ ≤ t → t ≤ L → L ≤ K →
        0 ≤ b → b ≤ a → a + t ≤ L →
        ∀ F : ApertureTable γ e t L b a, F.score ≤ F.level + β * t + κ := by
  obtain ⟨e₀, he₀, H₀⟩ := aperture_bound_on_aspect hκ hτ hτK H
  refine ⟨e₀, he₀, ?_⟩
  intro e he hesmall t L b a hτt htL hLK hb hba hatL F
  apply H₀ e he hesmall t L b a hτt htL hLK hb hba hatL _ F
  have ht : 0 < t := hτ.trans_le hτt
  have hK : 0 < K := hτ.trans_le hτK
  apply (div_le_div_iff₀ ht hτ).mpr
  calc
    (a - b) * τ ≤ K * τ := mul_le_mul_of_nonneg_right (by linarith) hτ.le
    _ ≤ K * t := mul_le_mul_of_nonneg_left hτt hK.le

end Submission.Obl.br3_selected_profile_affine_block_laws
