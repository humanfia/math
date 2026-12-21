import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.WindowMultiplicity
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.WindowGeometry
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.WindowNumerics

/-!
Count original bands in a REAL common hidden window by full marked-reference
floors and the actual original path list. Only the physical base-region volume
and the genuine whole-reference window need to be supplied by the geometry.
There is no fiber filling or simultaneous-occupancy premise.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open scoped ENNReal BigOperators

noncomputable section

theorem actual_original_window_cardinality {d : ProblemData} {S η : ℝ}
    (hd : d.Valid S η) (k : ℕ) (w : Fin (d.W k))
    {m Mp Dp : ℕ} {p : OriginalPath (d.W k)} {κ₁ δ₀ σ : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f
      κ₁ m s δ₀ Mp Dp σ)
    (j : ℕ) {r : ℝ} (hr : 0 ≤ r) (hrL : r ≤ d.L) (τ : ℝ)
    (ρ : Measure Incidence)
    (hρ : ρ ≤ ENNReal.ofReal (d.ω k w) • d.incidenceMeasure k w)
    (Q : Finset (Fin p.C)) (events : Fin p.C → Set Incidence)
    (hlevel : ∀ b ∈ Q, p.lev b = j) (hworld : ∀ b ∈ Q, p.world b = w)
    (hevents : ∀ b ∈ Q, MeasurableSet (events b))
    (hsub : ∀ b ∈ Q, events b ⊆ p.counted b)
    {θ C : ℝ} (hθ : 0 < θ) (hC : 0 ≤ C) (hω : 0 < d.ω k w)
    (hfloor : ∀ b ∈ Q, ENNReal.ofReal θ *
      originalReference p (d.ω k) (d.ν k) b ≤ ρ (events b))
    (center : Base → ℝ) (hcenter : Measurable center)
    (region : Set Base) (hregion : MeasurableSet region)
    (hvolume : volume region ≤ ENNReal.ofReal (C * (((2 : ℝ) ^ p.T j)⁻¹) ^ 3))
    (hgood : ∀ᵐ z ∂ρ.restrict (⋃ b ∈ Q, events b),
      (observation (d.B k w) (delta (d.N k) r) z).1 ∈ region ∧
      |d.B k w * point z.1 z.2 3 -
        center (observation (d.B k w) (delta (d.N k) r) z).1| ≤ delta (d.N k) r ∧
      d.g k w r (observation (d.B k w) (delta (d.N k) r) z) ≤
        ENNReal.ofReal (d.N k ^ (-d.f r + τ))) :
    (Q.card : ℝ) ≤ (3 * p.κ ^ 2 * C / θ) *
      d.N k ^ (d.f (p.r j) - d.f r + τ + 2 * δ₀ * d.L) := by
  have hN : 1 ≤ d.N k := (by norm_num : (1 : ℝ) ≤ 2).trans (hd.1 k)
  have hN0 : 0 < d.N k := zero_lt_one.trans_le hN
  have hκ : 0 ≤ p.κ := zero_le_one.trans hp.one_le_slack
  have hlow := original_reference_card_lower hp hN j w Q hlevel hworld
  have hcap := actual_overlapping_reference_window_capacity hd k w hp j hr hrL τ
    ρ hρ Q events hlevel hworld hevents hsub (ENNReal.ofReal θ) hfloor
    center hcenter region hregion hgood
  rw [show 2 * δ₀ * d.L = 2 * (δ₀ * d.L) by ring]
  apply window_count_of_weighted_capacity (fine := d.f (p.r j)) (coarse := d.f r)
    (τ := τ) (error := δ₀ * d.L) (count := Q.card) hN0 hκ hθ hω
    (by positivity : 0 < ((2 : ℝ) ^ p.T j)⁻¹) hC
  calc
    _ ≤ ENNReal.ofReal θ * (ENNReal.ofReal p.κ *
        ∑ b ∈ Q, originalReference p (d.ω k) (d.ν k) b) := by
          simpa only [mul_assoc] using mul_le_mul' (le_refl (ENNReal.ofReal θ)) hlow
    _ = ENNReal.ofReal p.κ * (ENNReal.ofReal θ *
        ∑ b ∈ Q, originalReference p (d.ω k) (d.ν k) b) := by ring
    _ ≤ ENNReal.ofReal p.κ * (ENNReal.ofReal p.κ *
        ((ENNReal.ofReal (d.ω k w) * ENNReal.ofReal (d.N k ^ (-d.f r + τ))) *
          3 * volume region)) := mul_le_mul' le_rfl hcap
    _ = (ENNReal.ofReal p.κ) ^ 2 *
        ((ENNReal.ofReal (d.ω k w) * ENNReal.ofReal (d.N k ^ (-d.f r + τ))) *
          3 * volume region) := by ring
    _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' le_rfl hvolume)

end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
