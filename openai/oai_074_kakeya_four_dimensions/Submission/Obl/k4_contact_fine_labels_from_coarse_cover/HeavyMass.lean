-- Adapted from this LOT tree, o241, session x0834, branch x0834 at 511ef044.
-- Original file: Submission/Obl/k4_contact_equal_rate_affine_palettes/HeavyMass.lean
import Submission.Obl.k4_contact_fine_labels_from_coarse_cover.ModelScales
import Submission.Obl.k4_profile_density_bounds.Asymptotics

namespace Submission.Obl.k4_contact_fine_labels_from_coarse_cover.Model

open Set MeasureTheory Filter

variable {α : Type*} [MeasurableSpace α] (p : Model α)

/-- A state heavy against its FULL original label reference has an absolute
fixed-power mass floor. The cutoff may include an arbitrary subpower palette. -/
theorem eventually_heavy_original_floor (hp : p.Valid)
    (H : ℕ → ℝ) (hH : ∀ k, 1 ≤ H k)
    (hHsub : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, H k ≤ p.N k ^ ε)
    {s η : ℝ} (hs : 0 < s) (hη : 0 < η) :
    ∀ᶠ k in atTop, ∀ i : Fin (p.n k s), p.Label k s i →
      (2 : ℝ) ^ p.T k s ≤ p.K k * p.N k ^ (p.κ * s) →
      ∀ C : Set (α × ℝ),
        ENNReal.ofReal (η / (p.K k * H k)) *
            (ENNReal.ofReal (p.q k s) * p.ν k (p.A k s i)) ≤ p.μ k C →
        ENNReal.ofReal (p.N k ^ (-6 * s)) ≤ p.μ k C := by
  have hsmall := Submission.Obl.k4_profile_density_bounds.eventually_subpower_mul_rpow_lt
    (fun k => (by linarith [hp.N_ge k] : 1 ≤ p.N k)) hp.N_lim hp.K_ge hp.K_sub 5
    (show s / 2 < s by linarith) (inv_pos.mpr hη).le
  filter_upwards [hsmall, hHsub (s / 2) (by linarith)] with k hsmall hHk
  intro i hi hres C hfloor
  have hN := Valid.N_pos p hp k
  have hK := Valid.K_pos p hp k
  have hHp : 0 < H k := by linarith [hH k]
  have hsmall' : p.K k ^ 5 * H k ≤ η * p.N k ^ s := by
    have h := mul_le_mul_of_nonneg_left hHk (show 0 ≤ η⁻¹ * p.K k ^ 5 by positivity)
    have h' : η⁻¹ * p.K k ^ 5 * H k ≤ p.N k ^ s := h.trans hsmall.le
    have hm := mul_le_mul_of_nonneg_left h' hη.le
    simpa only [← mul_assoc, mul_inv_cancel₀ hη.ne', one_mul] using hm
  have hscale : p.N k ^ (-6 * s) ≤
      η / (p.K k * H k) * ((p.K k)⁻¹ ^ (4 : ℕ) *
        p.N k ^ (-(p.d + 4 * p.κ) * s)) := by
    have hpower : p.N k ^ s * p.N k ^ (-6 * s) = p.N k ^ (-5 * s) := by
      rw [← Real.rpow_add hN]
      congr 1
      ring
    have hmul : p.N k ^ (-6 * s) * (p.K k ^ 5 * H k) ≤ η * p.N k ^ (-5 * s) := by
      calc
        _ = (p.K k ^ 5 * H k) * p.N k ^ (-6 * s) := mul_comm _ _
        _ ≤ (η * p.N k ^ s) * p.N k ^ (-6 * s) :=
          mul_le_mul_of_nonneg_right hsmall' (Real.rpow_nonneg hN.le (-6 * s))
        _ = η * (p.N k ^ s * p.N k ^ (-6 * s)) := mul_assoc _ _ _
        _ = _ := by rw [hpower]
    have hlow : p.N k ^ (-5 * s) ≤ p.N k ^ (-(p.d + 4 * p.κ) * s) := by
      apply Real.rpow_le_rpow_of_exponent_le (by linarith [hp.N_ge k])
      have hcoef : p.d + 4 * p.κ ≤ 5 := by linarith [hp.d_lt_one, hp.κ_le_one]
      nlinarith [mul_nonneg (sub_nonneg.mpr hcoef) hs.le]
    have hmul' := hmul.trans (mul_le_mul_of_nonneg_left hlow hη.le)
    have hdiv := (le_div_iff₀ (mul_pos (pow_pos hK 5) hHp)).mpr hmul'
    convert hdiv using 1; field_simp
  calc
    _ ≤ ENNReal.ofReal (η / (p.K k * H k)) *
        ENNReal.ofReal ((p.K k)⁻¹ ^ (4 : ℕ) * p.N k ^ (-(p.d + 4 * p.κ) * s)) := by
      rw [← ENNReal.ofReal_mul (div_pos hη (mul_pos hK hHp)).le]
      exact ENNReal.ofReal_le_ofReal hscale
    _ ≤ ENNReal.ofReal (η / (p.K k * H k)) *
        (ENNReal.ofReal (p.q k s) * p.ν k (p.A k s i)) :=
      mul_le_mul le_rfl (label_reference_floor p hp hi hres) bot_le bot_le
    _ ≤ _ := hfloor

end Submission.Obl.k4_contact_fine_labels_from_coarse_cover.Model
