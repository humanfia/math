/-
Adapted from: here:o040
Source: Submission/Obl/br3_transport_of_cap_bounds/FiniteAffineProjectionCover.lean,
branch x0145 through f1e1d91f (OriginalFrameProducts from the same session).
Earlier attributions are retained below.
-/

import Submission.Lib.BR3OriginalMiddle.PairedCoordinateCodes

namespace Submission.Lib.BR3OriginalMiddle

open Finset FiniteBlocks
open scoped Classical

/-- An affine comparison with ORIGINAL target bins gives a projection
cover. A small known coefficient is paid only by an explicit finite
neighbor count, never by adding uncertified target neighbors. -/
theorem affine_projection_cover_from_original_bins {Ω : Type*}
    (original : Finset Ω) (G : Ω → Prop) (projection target : Ω → ℝ)
    {ρ β translation C : ℝ} (hρ : 0 < ρ) (hβ : β ≠ 0) (N : ℕ)
    (hN : C + 1 ≤ (N : ℝ) * |β|)
    (hsource : ∀ P, G P → P ∈ original)
    (herror : ∀ P, G P → |β * projection P - (target P - translation)| ≤ C * ρ) :
    ∃ S : Finset ℝ, S.card ≤ (2 * N + 1) * (original.image (fun P => bin ρ (target P))).card ∧
      ∀ P, G P → ∃ c ∈ S, |projection P - c| ≤ ρ := by
  let bins := original.image (fun P => bin ρ (target P))
  let pred : ℤ → ℝ := fun k => ((k : ℝ) * ρ - translation) / β
  let neighbors : ℤ → Finset ℤ := fun k => Icc (⌊pred k / ρ⌋ - (N : ℤ)) (⌊pred k / ρ⌋ + N)
  let codes := bins.biUnion neighbors
  have hcard (k : ℤ) : (neighbors k).card = 2 * N + 1 := by
    dsimp only [neighbors]
    rw [Int.card_Icc]
    omega
  refine ⟨codes.image (fun k : ℤ => (k : ℝ) * ρ), ?_, ?_⟩
  · calc
      _ ≤ codes.card := card_image_le
      _ ≤ ∑ k ∈ bins, (neighbors k).card := card_biUnion_le
      _ = (2 * N + 1) * bins.card := by simp [hcard, Nat.mul_comm]
  · intro P hP
    let k := bin ρ (target P)
    have hround : |target P - (k : ℝ) * ρ| ≤ ρ := abs_sub_bin_le hρ _
    have habs : 0 < |β| := abs_pos.mpr hβ
    have hcombined : |β * (projection P - pred k)| ≤ (C + 1) * ρ := by
      calc
        _ = |(β * projection P - (target P - translation)) + (target P - (k : ℝ) * ρ)| := by
          congr 1
          dsimp only [pred]
          field_simp [hβ] <;> ring
        _ ≤ |β * projection P - (target P - translation)| + |target P - (k : ℝ) * ρ| := abs_add_le _ _
        _ ≤ C * ρ + ρ := add_le_add (herror P hP) hround
        _ = _ := by ring
    have hnear : |projection P - pred k| ≤ (N : ℝ) * ρ := by
      apply (mul_le_mul_iff_right₀ habs).mp
      calc
        _ = |β * (projection P - pred k)| := (abs_mul _ _).symm
        _ ≤ (C + 1) * ρ := hcombined
        _ ≤ ((N : ℝ) * |β|) * ρ := mul_le_mul_of_nonneg_right hN hρ.le
        _ = _ := by ring
    have hdist : |projection P / ρ - pred k / ρ| ≤ (N : ℝ) := by
      rw [← sub_div, abs_div, abs_of_pos hρ]
      exact (div_le_iff₀ hρ).mpr hnear
    have hfloor := floor_mem_integer_neighbors N hdist
    have hcode : bin ρ (projection P) ∈ codes := mem_biUnion.mpr
      ⟨k, mem_image_of_mem (fun P => bin ρ (target P)) (hsource P hP), hfloor⟩
    exact ⟨(bin ρ (projection P) : ℝ) * ρ, mem_image_of_mem _ hcode, abs_sub_bin_le hρ _⟩

end Submission.Lib.BR3OriginalMiddle
