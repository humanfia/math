import Submission.Obl.k4_narrow_projected_row_parents.Model
import Submission.Obl.k4_marked_scalar_grid_selection.MassTrimming

namespace Submission.Obl.k4_narrow_projected_row_parents

open MeasureTheory Set Filter

/-- A fixed power exceptional set costs at most half a subpower residual floor. -/
theorem eventually_retain_subpower_mass {Ω : Type*} [MeasurableSpace Ω]
    (N H : ℕ → ℝ) (hN : ∀ k, 1 ≤ N k) (hNt : Tendsto N atTop atTop)
    (hH : ∀ k, 1 ≤ H k) (hsub : Model.Subpow N H)
    (μ ζ : ℕ → Measure Ω) (hζ : ∀ k, ζ k ≤ μ k)
    (hmass : ∀ k, ENNReal.ofReal ((H k)⁻¹) ≤ ζ k univ)
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ k in atTop, ∀ Bad : Set Ω, μ k Bad ≤ ENNReal.ofReal (N k ^ (-c)) →
      ENNReal.ofReal ((2 * H k)⁻¹) ≤ ζ k Badᶜ := by
  have hsmall := Submission.Obl.k4_profile_density_bounds.eventually_subpower_mul_rpow_lt
    hN hNt hH hsub 1 (show -c < 0 by linarith) (show (0 : ℝ) ≤ 2 by norm_num)
  filter_upwards [hsmall] with k hk Bad hBad
  simp only [pow_one, Real.rpow_zero] at hk
  have hHpos : 0 < H k := by linarith [hH k]
  have hsmall' : N k ^ (-c) ≤ (2 * H k)⁻¹ := by
    apply le_of_lt
    simpa only [mul_one] using
      (lt_inv_mul_iff₀ (show 0 < 2 * H k by positivity)).mpr hk
  apply Submission.Obl.k4_marked_scalar_grid_selection.half_mass_floor
    (ζ k) univ Badᶜ hHpos (hmass k)
  calc ζ k univ ≤ ζ k Badᶜ + ζ k Bad := by
         simpa only [compl_union_self] using measure_union_le (μ := ζ k) Badᶜ Bad
       _ ≤ ζ k Badᶜ + ENNReal.ofReal ((2 * H k)⁻¹) :=
         add_le_add le_rfl ((hζ k Bad).trans (hBad.trans (ENNReal.ofReal_le_ofReal hsmall')))

end Submission.Obl.k4_narrow_projected_row_parents
