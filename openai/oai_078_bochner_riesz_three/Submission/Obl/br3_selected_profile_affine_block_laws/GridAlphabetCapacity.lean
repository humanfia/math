/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/GridAlphabetCapacity.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, current commit b8e8179.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/GridAlphabetCapacity.lean. Written in this workspace by x0559 and the authors attributed below.
Original attributions retained below; relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit cad7e04d0ac834b513c8aa681591e54946b0a571.
Source: Submission/Obl/br3_transport_of_cap_bounds/GridAlphabetCapacity.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.DataBounds

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset
open scoped Classical

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω] {d : ℕ}

/-- The logarithmic alphabet of bounded finite physical grid observations
has a capacity bound independent of the sample size. Only their maximum
requested depth and the coordinate bound enter. -/
theorem dataDepthGrid_log_card_bound {ρ B : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hB : 0 ≤ B)
    (L : Fin d → ℝ) (hLB : ∀ k, L k ≤ B) (data : Ω → Fin d → ℝ)
    (N : ℕ) (hdata : ∀ ω k, |data ω k| ≤ (N : ℝ)) :
    Real.log ((univ.image (dataDepthGrid ρ L data)).card : ℝ) ≤
      (d : ℝ) * (B * Real.log (1 / ρ) + Real.log 2 + Real.log ((2 * N + 1 : ℕ) : ℝ)) := by
  let q : ℕ := 2 ^ parameterDepthLevel ρ B
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ parameterDepthLevel ρ B := one_le_pow₀ (by norm_num)
  have hpoint (ω : Ω) (k : Fin d) : |dataDepthGrid ρ L data ω k| ≤ (N * q : ℕ) := by
    have hscale : (2 : ℝ) ^ parameterDepthLevel ρ (L k) ≤ (2 : ℝ) ^ parameterDepthLevel ρ B :=
      pow_le_pow_right₀ (by norm_num) (parameterDepthLevel_mono hρ hρ1 (hLB k))
    have hscaled : |(2 : ℝ) ^ parameterDepthLevel ρ (L k) * data ω k| ≤ ((N * q : ℕ) : ℝ) := by
      calc
        _ = (2 : ℝ) ^ parameterDepthLevel ρ (L k) * |data ω k| := by rw [abs_mul, abs_of_pos (by positivity)]
        _ ≤ (2 : ℝ) ^ parameterDepthLevel ρ (L k) * N := mul_le_mul_of_nonneg_left (hdata ω k) (by positivity)
        _ ≤ (2 : ℝ) ^ parameterDepthLevel ρ B * N := mul_le_mul_of_nonneg_right hscale (Nat.cast_nonneg _)
        _ = _ := by dsimp only [q]; push_cast; ring
    exact floor_abs_le_nat (N * q) hscaled
  have hcard := finite_grid_image_card_le (dataDepthGrid ρ L data) (N * q) hpoint
  have hpos : 0 < (univ.image (dataDepthGrid ρ L data)).card := card_pos.mpr
    ⟨dataDepthGrid ρ L data (Classical.choice inferInstance), mem_image_of_mem _ (mem_univ _)⟩
  have hsize : ((2 * (N * q) + 1 : ℕ) : ℝ) ≤
      ((2 * N + 1 : ℕ) : ℝ) * (2 : ℝ) ^ parameterDepthLevel ρ B := by
    dsimp only [q]
    push_cast
    nlinarith only [hpow]
  have hcapacity : (parameterDepthLevel ρ B : ℝ) * Real.log 2 ≤ B * Real.log (1 / ρ) + Real.log 2 := by
    have h := scalarDepthBin_log_capacity hρ hρ1 (a := 0) (b := B) hB
    simpa only [parameterDepthLevel_zero, Nat.sub_zero, sub_zero, Nat.cast_pow, Nat.cast_ofNat,
      Real.log_pow] using h
  calc
    _ ≤ Real.log ((((2 * (N * q) + 1) ^ d : ℕ)) : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr hpos) (by exact_mod_cast hcard)
    _ = (d : ℝ) * Real.log ((2 * (N * q) + 1 : ℕ) : ℝ) := by rw [Nat.cast_pow, Real.log_pow]
    _ ≤ (d : ℝ) * Real.log (((2 * N + 1 : ℕ) : ℝ) * (2 : ℝ) ^ parameterDepthLevel ρ B) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hsize) (Nat.cast_nonneg _)
    _ = (d : ℝ) * (Real.log ((2 * N + 1 : ℕ) : ℝ) + (parameterDepthLevel ρ B : ℝ) * Real.log 2) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    _ ≤ (d : ℝ) * (Real.log ((2 * N + 1 : ℕ) : ℝ) + (B * Real.log (1 / ρ) + Real.log 2)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hcapacity) (Nat.cast_nonneg _)
    _ = _ := by ring

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
