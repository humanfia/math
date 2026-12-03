/-
Adapted from: here:o040
Source: Submission/Obl/br3_transport_of_cap_bounds/PairedProjectionCover.lean,
branch x0145 through eba1ea21. Earlier attributions are retained below.
-/

import Submission.Lib.BR3OriginalMiddle.PairedCoordinateCodes

namespace Submission.Lib.BR3OriginalMiddle

open Finset FiniteBlocks
open scoped Classical

/-- The actual finite paired parent gives the two finest-scale errors
needed for linearizing every free-label projection. -/
theorem paired_parent_bin_errors {Ω : Type*} {ρ u v α : ℝ} (hρ : 0 < ρ)
    (X Y0 W0 Z0 Y1 W1 Z1 : Ω → ℝ)
    (hY : ∀ P, Y1 P = Y0 P + α * u * X P)
    (hW : ∀ P, W1 P = W0 P + α * v * X P)
    (P : Ω) (a : PairedCoordinateCode) (b : ℤ)
    (hXcode : pairedNewFrameCodes ρ u v X Y0 W0 Z0 Y1 W1 Z1 1 0 P = a)
    (hNcode : bin ρ (pairedNormal u v Y0 W0 P) = b) :
    |X P - (a 0 : ℝ) * ρ| ≤ ρ ∧
      |stripNormal u v 0 0 (Y1 P) (W1 P) - (b : ℝ) * ρ| ≤ ρ := by
  have hx := congrFun hXcode 0
  change bin ρ (X P) = a 0 at hx
  constructor
  · simpa only [hx] using abs_sub_bin_le hρ (X P)
  · have hnormal := paired_normal_eq (hY P) (hW P)
    change |stripNormal u v 0 0 (Y1 P) (W1 P) - (b : ℝ) * ρ| ≤ _
    rw [hnormal]
    have herr := abs_sub_bin_le hρ (pairedNormal u v Y0 W0 P)
    rw [hNcode] at herr
    exact herr

/-- Dividing the point coordinates by four leaves room for all finite
slice and target-grid errors within the ORIGINAL projection precision. -/
theorem paired_projection_point_bound {u v Y W Z : ℝ}
    (hunit : u ^ 2 + v ^ 2 = 1) (hY : |Y| ≤ 1 / 2) (hW : |W| ≤ 1 / 2)
    (hZ : |Z| ≤ 1 / 2) :
    |stripAlong u v 0 0 Y W / 4| ≤ 1 ∧ |Z / 4| ≤ 1 := by
  have hL := (strip_rotated_coordinates_bound hunit hY hW).1
  constructor
  · rw [abs_div]
    norm_num
    linarith only [hL]
  · rw [abs_div]
    norm_num
    linarith only [hZ]

theorem paired_projection_slope_bound {u v dc dr : ℝ}
    (hunit : u ^ 2 + v ^ 2 = 1) (hc : |dc| ≤ 1 / 2) (hr : |dr| ≤ 1 / 2) :
    |-stripFlip u v dc dr| ≤ 1 := by
  simpa only [abs_neg] using (strip_rotated_slope_bound hunit hc hr).1

/-- The ORIGINAL target Z bins cover the scalar projections on a finite
paired parent. Every current incidence must be an original neighbor.
The cover has at most the original number of Z bins: slicing and
linearization introduce no new target neighbors or rate loss. -/
theorem paired_projection_cover_from_original_bins {Ω Θ : Type*}
    (original : Θ → Finset Ω) (G : Ω → Θ → Prop)
    (X Y W Z : Ω → ℝ) (target : Ω → Θ → ℝ) (dc dr : Θ → ℝ)
    {ρ u v x0 n0 : ℝ} (hρ : 0 < ρ) (hunit : u ^ 2 + v ^ 2 = 1)
    (hc : ∀ θ, |dc θ| ≤ 1 / 2) (hr : ∀ θ, |dr θ| ≤ 1 / 2)
    (hsource : ∀ P θ, G P θ → P ∈ original θ)
    (hX : ∀ P θ, G P θ → |X P - x0| ≤ ρ)
    (hN : ∀ P θ, G P θ → |stripNormal u v 0 0 (Y P) (W P) - n0| ≤ ρ)
    (hshear : ∀ P θ, G P θ → target P θ =
      Z P + dc θ * W P + dr θ * Y P + dc θ * dr θ * X P) (θ : Θ) :
    ∃ S : Finset ℝ, S.card ≤ ((original θ).image (fun P => bin ρ (target P θ))).card ∧
      ∀ P, G P θ → ∃ c ∈ S,
        |Z P / 4 - (-stripFlip u v (dc θ) (dr θ)) *
          (stripAlong u v 0 0 (Y P) (W P) / 4) - c| ≤ ρ := by
  let translation := (v * dr θ - u * dc θ) * n0 + dc θ * dr θ * x0
  let bins := (original θ).image (fun P => bin ρ (target P θ))
  let center : ℤ → ℝ := fun k => ((k : ℝ) * ρ - translation) / 4
  refine ⟨bins.image center, card_image_le, ?_⟩
  intro P hP
  refine ⟨center (bin ρ (target P θ)), mem_image_of_mem center
    (mem_image_of_mem (fun P => bin ρ (target P θ)) (hsource P θ hP)), ?_⟩
  have hs := strip_sliced_projection_error (Z := Z P) hunit hρ.le (hc θ) (hr θ) (hX P θ hP) (hN P θ hP)
  rw [← hshear P θ hP] at hs
  have hpred : |target P θ -
      (Z P + stripFlip u v (dc θ) (dr θ) * stripAlong u v 0 0 (Y P) (W P) + translation)| ≤ 2 * ρ := by
    simpa only [translation, add_assoc] using hs
  have hbin := abs_sub_bin_le hρ (target P θ)
  have hnear : |(Z P + stripFlip u v (dc θ) (dr θ) * stripAlong u v 0 0 (Y P) (W P) + translation) -
      (bin ρ (target P θ) : ℝ) * ρ| ≤ 3 * ρ := by
    calc
      _ ≤ |(Z P + stripFlip u v (dc θ) (dr θ) * stripAlong u v 0 0 (Y P) (W P) + translation) - target P θ| +
        |target P θ - (bin ρ (target P θ) : ℝ) * ρ| := abs_sub_le _ _ _
      _ ≤ 2 * ρ + ρ := add_le_add (by simpa only [abs_sub_comm] using hpred) hbin
      _ = _ := by ring
  have heq : Z P / 4 - (-stripFlip u v (dc θ) (dr θ)) *
      (stripAlong u v 0 0 (Y P) (W P) / 4) - center (bin ρ (target P θ)) =
      ((Z P + stripFlip u v (dc θ) (dr θ) * stripAlong u v 0 0 (Y P) (W P) + translation) -
        (bin ρ (target P θ) : ℝ) * ρ) / 4 := by dsimp only [center]; ring
  rw [heq, abs_div]
  norm_num
  linarith only [hnear, hρ]

end Submission.Lib.BR3OriginalMiddle
