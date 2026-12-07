/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/AnglePrefixAlphabet.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.ComplexGrid
import Submission.Obl.br3_particle_predictable_angle_localization.AngleGrid

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset
open Submission.Obl.br3_fixed_shape_cap_standardization (gridIndex)
open Submission.Obl.br3_particle_predictable_angle_localization

noncomputable def anglePrefixValues {m : ℕ} (s : ℝ) (R : Fin m → ℂ) : Finset (ℤ × ℤ) := by
  classical
  exact univ.image (fun j => gridIndex (16 * s) (R j))

abbrev AnglePrefixAlphabet {m : ℕ} (s : ℝ) (R : Fin m → ℂ) := ↥(anglePrefixValues s R)

noncomputable def anglePrefixValue {m : ℕ} (s : ℝ) (R : Fin m → ℂ) (j : Fin m) :
    AnglePrefixAlphabet s R := by
  classical
  exact ⟨gridIndex (16 * s) (R j), mem_image_of_mem _ (mem_univ j)⟩

/-- No matter how many original aperture labels have the same normal
prefix, one projective near-neighborhood has at most242 observed values. -/
theorem anglePrefixValue_near_card {m : ℕ} {s : ℝ} (hs : 0 < s)
    (R : Fin m → ℂ) (hR : ∀ j, ‖R j‖ = 1) (j : Fin m) :
    ((univ.filter (fun k => |(R j * star (R k)).im| ≤ s)).image (anglePrefixValue s R)).card ≤ 242 := by
  classical
  have hsubset : ((univ.filter (fun k => |(R j * star (R k)).im| ≤ s)).image
      (fun k => gridIndex (16 * s) (R k))) ⊆ angleMenu s (R j) := by
    intro q hq
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hq
    exact gridIndex_mem_angleMenu hs (hR j) (hR k) ((mem_filter.mp hk).2.trans (by linarith))
  have hcard : ((univ.filter (fun k => |(R j * star (R k)).im| ≤ s)).image (anglePrefixValue s R)).card =
      ((univ.filter (fun k => |(R j * star (R k)).im| ≤ s)).image (fun k => gridIndex (16 * s) (R k))).card := by
    have hh := card_image_of_injective
      ((univ.filter (fun k => |(R j * star (R k)).im| ≤ s)).image (anglePrefixValue s R))
      (Subtype.val_injective : Function.Injective (Subtype.val : AnglePrefixAlphabet s R → ℤ × ℤ))
    rw [image_image] at hh
    exact hh.symm
  rw [hcard]
  exact (card_le_card hsubset).trans (angleMenu_card s (R j))

/-- The full normal-prefix alphabet has polynomial cardinality in the
inverse prefix width, independently of the aperture alphabet. -/
theorem anglePrefixValues_card_le {m : ℕ} {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (R : Fin m → ℂ) (hR : ∀ j, ‖R j‖ = 1) :
    ((anglePrefixValues s R).card : ℝ) ≤ (4 / s) ^ 2 := by
  classical
  let K : ℕ := ⌈1 / (16 * s)⌉₊
  have hK : 1 ≤ (K : ℝ) * (16 * s) := (div_le_iff₀ (by positivity : 0 < 16 * s)).mp (Nat.le_ceil _)
  have hsub : anglePrefixValues s R ⊆ complexCellNeighbors (0, 0) K := by
    intro q hq
    obtain ⟨j, _, rfl⟩ := mem_image.mp hq
    have hh := complexCell_mem_neighbors (by positivity : 0 < 16 * s) K
      (z := R j) (w := 0) (by simpa only [sub_zero, hR j] using hK)
    simpa only [complexCell, gridIndex, Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex,
      Complex.zero_re, Complex.zero_im, zero_div, Int.floor_zero] using hh
  have hc : ((anglePrefixValues s R).card : ℝ) ≤ ((2 * K + 1 : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast (card_le_card hsub).trans_eq (card_complexCellNeighbors (0, 0) K)
  have hceil : (K : ℝ) ≤ 1 / (16 * s) + 1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 / (16 * s))).le
  have hKs : (K : ℝ) * s ≤ 1 / 16 + s := by
    have hh := mul_le_mul_of_nonneg_right hceil hs.le
    have he : (1 / (16 * s) + 1) * s = 1 / 16 + s := by field_simp
    exact hh.trans_eq he
  have hbound : (2 * (K : ℝ) + 1) ≤ 4 / s := (le_div_iff₀ hs).mpr (by nlinarith)
  calc
    _ ≤ (2 * (K : ℝ) + 1) ^ 2 := by simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hc
    _ ≤ (4 / s) ^ 2 := by gcongr

/-- A bounded depth gives the exponential alphabet bound needed by the
finite list-error entropy estimate. -/
theorem anglePrefixAlphabet_log_card {m : ℕ} [Nonempty (Fin m)] {ρ d K : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hd : 0 ≤ d) (hdK : d ≤ K)
    (hell : 1 ≤ Real.log (1 / ρ)) (R : Fin m → ℂ) (hR : ∀ j, ‖R j‖ = 1) :
    Real.log (Fintype.card (AnglePrefixAlphabet (ρ ^ d) R)) ≤
      (Real.log 16 + 2 * K) * Real.log (1 / ρ) := by
  classical
  have hs : 0 < ρ ^ d := Real.rpow_pos_of_pos hρ d
  have hs1 : ρ ^ d ≤ 1 := Real.rpow_le_one hρ.le hρ1.le hd
  have hnonempty : (anglePrefixValues (ρ ^ d) R).Nonempty := by
    obtain ⟨j⟩ := ‹Nonempty (Fin m)›
    exact ⟨_, mem_image_of_mem _ (mem_univ j)⟩
  have hcpos : (0 : ℝ) < (anglePrefixValues (ρ ^ d) R).card := by exact_mod_cast card_pos.mpr hnonempty
  have hc := Real.log_le_log hcpos (anglePrefixValues_card_le hs hs1 R hR)
  have heq : Real.log ((4 / ρ ^ d) ^ 2) = Real.log 16 + 2 * d * Real.log (1 / ρ) := by
    rw [Real.log_pow, Real.log_div (by norm_num : (4 : ℝ) ≠ 0) hs.ne', Real.log_rpow hρ]
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.log_pow]
    simp only [one_div, Real.log_inv]
    ring
  rw [heq] at hc
  rw [Fintype.card_coe]
  have hlog16 : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left hell hlog16,
    mul_le_mul_of_nonneg_right hdK (show 0 ≤ Real.log (1 / ρ) by linarith)]

end Submission.Obl.br3_selected_profile_affine_block_laws
