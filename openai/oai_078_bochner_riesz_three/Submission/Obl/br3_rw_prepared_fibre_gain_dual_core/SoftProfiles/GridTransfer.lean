/-
Adapted from this LOT tree, o005, session x0114, commit 00d0a13c298df97ae07d05c68ae0ed41bcc29f15.
Source: Submission/Obl/br3_ren_wang/SoftProfiles/GridTransfer.lean.
Only the owned module and namespace prefix changes. Existing provenance is retained below.
-/
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.CardFreeLower
import Submission.Lib.BR3PreparedDualGain
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.PrefixConversion

namespace Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles

open Finset
open Submission.Obl.br3_rw_regularize (Plane blockGrid blockGrid_div blockGrid_injective)

/-- Any coarser bit grid factors through a finer block grid. -/
theorem bit_grid_card_le (P : Finset Plane) (N k j : ℕ) (hjk : j ≤ N * k) :
    (P.image (blockGrid 1 j)).card ≤ (P.image (blockGrid N k)).card := by
  have heq : Submission.Obl.br3_rw_regularize.blockGrid 1 (N * k) =
      Submission.Obl.br3_rw_regularize.blockGrid N k := by
    funext x i
    simp only [Submission.Obl.br3_rw_regularize.blockGrid, Nat.one_mul]
  simpa only [heq] using
    Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.binary_grid_card_mono
      j (N * k) hjk P

/-- A block-prefix upper bound controls every dyadic bit depth. The only
coefficient depends on the original block length. The terminal injection
handles grids finer than the original terminal scale. -/
theorem prefix_cap_at_bit_depth {N n : ℕ} {ρ η d : ℝ} {P : Finset Plane}
    (hρ : 0 < ρ) (hd : 0 ≤ d)
    (hscale : 1 / (2 : ℝ) ^ (N * n) ≤ ρ / 4)
    (hsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y)
    (hprefix : ∀ k : ℕ, k ≤ n → ((P.image (blockGrid N k)).card : ℝ) ≤
      ρ ^ (-η) * ((2 : ℝ) ^ (N * k)) ^ d) (j : ℕ) :
    ((P.image (blockGrid 1 j)).card : ℝ) ≤
      ((2 : ℝ) ^ N) ^ d * ρ ^ (-η) * ((2 : ℝ) ^ j) ^ d := by
  classical
  have hB : 1 ≤ ((2 : ℝ) ^ N) ^ d :=
    Real.one_le_rpow (one_le_pow₀ (by norm_num)) hd
  by_cases hjn : j ≤ N * n
  · let hex : ∃ k : ℕ, j ≤ N * k := ⟨n, hjn⟩
    let k := Nat.find hex
    have hjk : j ≤ N * k := Nat.find_spec hex
    have hkn : k ≤ n := Nat.find_min' hex hjn
    have hkj : N * k ≤ j + N := by
      by_cases hk : k = 0
      · simp only [hk, Nat.mul_zero]
        omega
      · have hprev : ¬ j ≤ N * (k - 1) := Nat.find_min hex (by dsimp [k]; omega)
        have heq : N * k = N * (k - 1) + N := by
          calc
            N * k = N * ((k - 1) + 1) := by congr 1; omega
            _ = _ := by rw [Nat.mul_add, Nat.mul_one]
        omega
    have hpow : ((2 : ℝ) ^ (N * k)) ^ d ≤
        ((2 : ℝ) ^ N) ^ d * ((2 : ℝ) ^ j) ^ d := by
      calc
        _ ≤ ((2 : ℝ) ^ (j + N)) ^ d := Real.rpow_le_rpow (by positivity)
          (pow_le_pow_right₀ (by norm_num) hkj) hd
        _ = _ := by rw [pow_add, Real.mul_rpow (by positivity) (by positivity)]; ring
    calc
      _ ≤ ((P.image (blockGrid N k)).card : ℝ) := Nat.cast_le.mpr (bit_grid_card_le P N k j hjk)
      _ ≤ ρ ^ (-η) * ((2 : ℝ) ^ (N * k)) ^ d := hprefix k hkn
      _ ≤ ρ ^ (-η) * (((2 : ℝ) ^ N) ^ d * ((2 : ℝ) ^ j) ^ d) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := by ring
  · have hnj : N * n ≤ j := by omega
    have hcard : (P.card : ℝ) ≤ ρ ^ (-η) * ((2 : ℝ) ^ (N * n)) ^ d := by
      simpa only [card_image_of_injOn (blockGrid_injective N n ρ hρ hscale P hsep)] using hprefix n le_rfl
    calc
      _ ≤ (P.card : ℝ) := Nat.cast_le.mpr card_image_le
      _ ≤ ρ ^ (-η) * ((2 : ℝ) ^ (N * n)) ^ d := hcard
      _ ≤ ρ ^ (-η) * ((2 : ℝ) ^ j) ^ d := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (pow_le_pow_right₀ (by norm_num) hnj) hd) (by positivity)
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_right hB
          (show 0 ≤ ρ ^ (-η) * ((2 : ℝ) ^ j) ^ d by positivity)
        convert hh using 1 <;> ring

/-- Negating a coordinate splits one floor cell into at most two cells. -/
theorem floor_neg_two_cases (u : ℝ) :
    ⌊-u⌋ = -⌊u⌋ ∨ ⌊-u⌋ = -⌊u⌋ - 1 := by
  have hlo := Int.le_floor_add_floor u (-u)
  have hhi := Int.le_floor_add u (-u)
  simp only [add_neg_cancel, Int.floor_zero, zero_sub] at hlo hhi
  omega

/-- Intercept reflection changes the number of occupied cells by at most
an absolute factor two, including points on cell boundaries. -/
theorem reflected_grid_card_le (P : Finset Plane) (J k : ℕ) :
    ((P.image Submission.Lib.BR3PreparedDualGain.dual).image (blockGrid J k)).card ≤
      2 * (P.image (blockGrid J k)).card := by
  classical
  let flip : (Fin 2 → ℤ) × ℤ → Fin 2 → ℤ := fun z => ![z.1 0, -z.1 1 - z.2]
  let S := (P.image (blockGrid J k)).product ({0, 1} : Finset ℤ)
  have hsub : (P.image Submission.Lib.BR3PreparedDualGain.dual).image (blockGrid J k) ⊆
      S.image flip := by
    intro b hb
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hb
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
    obtain hneg | hneg := floor_neg_two_cases ((2 : ℝ) ^ (J * k) * x 1)
    · apply mem_image.mpr
      refine ⟨(blockGrid J k x, 0), mem_product.mpr ⟨mem_image_of_mem _ hx, by simp⟩, ?_⟩
      funext i
      fin_cases i
      · rfl
      · change -⌊(2 : ℝ) ^ (J * k) * x 1⌋ - 0 = ⌊(2 : ℝ) ^ (J * k) * (-x 1)⌋
        simpa only [sub_zero, mul_neg] using hneg.symm
    · apply mem_image.mpr
      refine ⟨(blockGrid J k x, 1), mem_product.mpr ⟨mem_image_of_mem _ hx, by simp⟩, ?_⟩
      funext i
      fin_cases i
      · rfl
      · change -⌊(2 : ℝ) ^ (J * k) * x 1⌋ - 1 = ⌊(2 : ℝ) ^ (J * k) * (-x 1)⌋
        simpa only [mul_neg] using hneg.symm
  calc
    _ ≤ (S.image flip).card := card_le_card hsub
    _ ≤ S.card := card_image_le
    _ = _ := by simp [S, card_product, mul_comm]

/-- Transfer the original point-prefix allowance to the reflected ambient
set in an arbitrary new block grid. All extra cost depends on the ORIGINAL
block length, and can be paid by its small-scale cutoff. -/
theorem reflected_prefix_cap {N n : ℕ} {ρ η d : ℝ} {P : Finset Plane}
    (hρ : 0 < ρ) (hd : 0 ≤ d)
    (hscale : 1 / (2 : ℝ) ^ (N * n) ≤ ρ / 4)
    (hsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y)
    (hprefix : ∀ k : ℕ, k ≤ n → ((P.image (blockGrid N k)).card : ℝ) ≤
      ρ ^ (-η) * ((2 : ℝ) ^ (N * k)) ^ d) (J k : ℕ) :
    (((P.image Submission.Lib.BR3PreparedDualGain.dual).image (blockGrid J k)).card : ℝ) ≤
      (2 * ((2 : ℝ) ^ N) ^ d) * ρ ^ (-η) * ((2 : ℝ) ^ (J * k)) ^ d := by
  have h := prefix_cap_at_bit_depth hρ hd hscale hsep hprefix (J * k)
  have heq : blockGrid 1 (J * k) = blockGrid J k := by
    funext x i
    simp only [blockGrid, Nat.one_mul]
  rw [heq] at h
  calc
    _ ≤ (2 : ℝ) * (P.image (blockGrid J k)).card := by
      exact_mod_cast reflected_grid_card_le P J k
    _ ≤ 2 * (((2 : ℝ) ^ N) ^ d * ρ ^ (-η) * ((2 : ℝ) ^ (J * k)) ^ d) :=
      mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := by ring

/-- Pay the original block coefficient before changing to an arbitrary
new grid and the doubled dual incidence width. -/
theorem reflected_prefix_allowance {d ψ : ℝ} (hd : 0 ≤ d) (hψ : 0 < ψ) (N : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ η : ℝ, η ≤ ψ / 2 → ∀ n : ℕ, 1 / (2 : ℝ) ^ (N * n) ≤ ρ / 4 →
      ∀ P : Finset Plane,
      (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) →
      (∀ k : ℕ, k ≤ n → ((P.image (blockGrid N k)).card : ℝ) ≤
        ρ ^ (-η) * ((2 : ℝ) ^ (N * k)) ^ d) →
      ∀ J k : ℕ,
        (((P.image Submission.Lib.BR3PreparedDualGain.dual).image (blockGrid J k)).card : ℝ) ≤
          (2 * ρ) ^ (-ψ) * ((2 : ℝ) ^ (J * k)) ^ d := by
  obtain ⟨D, hD, hsmall⟩ := Submission.Obl.br3_weighted_graph_separation.exists_small_power
    (show 0 < ψ / 2 by positivity)
    (show 0 < (2 * ((2 : ℝ) ^ N) ^ d) * (2 : ℝ) ^ ψ by positivity)
  refine ⟨D, hD, ?_⟩
  intro ρ hρ hρD hρ1 η hη n hscale P hsep hprefix J k
  have hcoef := Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Pruning.doubling_tolerance
    hρ hρ1.le hη (show 0 ≤ 2 * ((2 : ℝ) ^ N) ^ d by positivity) (hsmall ρ hρ hρD)
  exact (reflected_prefix_cap hρ hd hscale hsep hprefix J k).trans
    (mul_le_mul_of_nonneg_right hcoef (by positivity))

/-- The original point-prefix allowance transfers to every new binary
or block grid at twice the precision. Only the original block length
enters the small-scale cutoff. -/
theorem original_prefix_allowance {d ψ : ℝ} (hd : 0 ≤ d) (hψ : 0 < ψ) (N : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ η : ℝ, η ≤ ψ / 2 → ∀ n : ℕ, 1 / (2 : ℝ) ^ (N * n) ≤ ρ / 4 →
      ∀ P : Finset Plane,
      (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) →
      (∀ k : ℕ, k ≤ n → ((P.image (blockGrid N k)).card : ℝ) ≤
        ρ ^ (-η) * ((2 : ℝ) ^ (N * k)) ^ d) →
      ∀ J k : ℕ,
        ((P.image (blockGrid J k)).card : ℝ) ≤
          (2 * ρ) ^ (-ψ) * ((2 : ℝ) ^ (J * k)) ^ d := by
  obtain ⟨D, hD, hsmall⟩ := Submission.Obl.br3_weighted_graph_separation.exists_small_power
    (show 0 < ψ / 2 by positivity)
    (show 0 < ((2 : ℝ) ^ N) ^ d * (2 : ℝ) ^ ψ by positivity)
  refine ⟨D, hD, ?_⟩
  intro ρ hρ hρD hρ1 η hη n hscale P hsep hprefix J k
  have hcoef := Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Pruning.doubling_tolerance
    hρ hρ1.le hη (show 0 ≤ ((2 : ℝ) ^ N) ^ d by positivity) (hsmall ρ hρ hρD)
  have hh := prefix_cap_at_bit_depth hρ hd hscale hsep hprefix (J * k)
  have heq : blockGrid 1 (J * k) = blockGrid J k := by
    funext x i
    simp only [blockGrid, Nat.one_mul]
  rw [heq] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right hcoef (by positivity))

end Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles
