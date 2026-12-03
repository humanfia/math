import Submission.Obl.k4_narrow_projected_row_parents.Model
import Submission.Obl.k4_profile_density_bounds.Asymptotics

namespace Submission.Obl.k4_narrow_projected_row_parents

open Filter

/-- The projected interval error and the velocity-bin error fit inside the
fixed normalized row accuracy whenever both exponent gaps are positive. -/
theorem eventually_normalized_slope_error
    (N H K β : ℕ → ℝ) (hN : ∀ k, 1 ≤ N k) (hNt : Tendsto N atTop atTop)
    (hH : ∀ k, 1 ≤ H k) (hHsub : Model.Subpow N H)
    (hK : ∀ k, 1 ≤ K k) (hKsub : Model.Subpow N K)
    {B transverse e mesh : ℝ} (hgap : e + transverse < B)
    (hmesh : e + transverse < mesh)
    (hβ : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, β k ≤ N k ^ (-B + δ)) :
    ∀ᶠ k in atTop, 2 * H k * β k + K k * N k ^ (-mesh) ≤
      N k ^ (-transverse) * N k ^ (-e) := by
  let δ : ℝ := (B - transverse - e) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have h1 := Submission.Obl.k4_profile_density_bounds.eventually_subpower_mul_rpow_lt
    hN hNt hH hHsub 1 (show -B + δ < -transverse - e by dsimp [δ]; linarith)
    (show (0 : ℝ) ≤ 4 by norm_num)
  have h2 := Submission.Obl.k4_profile_density_bounds.eventually_subpower_mul_rpow_lt
    hN hNt hK hKsub 1 (show -mesh < -transverse - e by linarith)
    (show (0 : ℝ) ≤ 2 by norm_num)
  filter_upwards [hβ δ hδ, h1, h2] with k hk h1k h2k
  simp only [pow_one] at h1k h2k
  have hH0 : 0 ≤ H k := zero_le_one.trans (hH k)
  have hβ' : 2 * H k * β k ≤ 2 * H k * N k ^ (-B + δ) :=
    mul_le_mul_of_nonneg_left hk (by positivity)
  rw [← Real.rpow_add (show 0 < N k by linarith [hN k])]
  have hid : -transverse + -e = -transverse - e := by ring
  rw [hid]
  nlinarith

end Submission.Obl.k4_narrow_projected_row_parents
