/-
Adapted from this LOT tree, o164, integrated origin/x0774 commit 6b0cf09c5e847b2040d26728e5280abfa0753319.
Source: Submission/Obl/br3_rw_uncapped_point_window_transfer/PrefixConversion.lean.
This includes x0608's strict-interior proof and the peer helpers it imports.
Existing attribution comments are retained; only the local module and namespace
prefixes are changed for o207.
-/
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.RegularB

set_option autoImplicit false

namespace Submission.Obl.br3_rw_uncapped_point_window_transfer_interior

open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_regularize (blockGrid)

/-- Refining a dyadic grid cannot decrease its occupied-cell count. -/
theorem binary_grid_card_mono (a b : ℕ) (hab : a ≤ b) (P : Finset Plane) :
    (P.image (blockGrid 1 a)).card ≤ (P.image (blockGrid 1 b)).card := by
  classical
  let parent : (Fin 2 → ℤ) → Fin 2 → ℤ :=
    fun v i => v i / ((2 ^ (b - a) : ℕ) : ℤ)
  have hparent (x : Plane) : parent (blockGrid 1 b x) = blockGrid 1 a x := by
    funext i
    simpa only [parent, Nat.one_mul] using
      Submission.Obl.br3_rw_regularize.blockGrid_div 1 a b hab x i
  have heq : (P.image (blockGrid 1 b)).image parent = P.image (blockGrid 1 a) := by
    rw [Finset.image_image]
    congr 1
    funext x
    exact hparent x
  rw [← heq]
  exact Finset.card_image_le

/-- Bounds on a finite list of block prefixes control every binary prefix
once the same bound holds for the total population at the endpoint. -/
theorem binary_prefixes_of_finite_block {ρ ψ ψ' d : ℝ} {N n : ℕ}
    (hρ : 0 < ρ) (hd : 0 ≤ d) (hN : 0 < N)
    (hbudget : ρ ^ (-ψ') * ((2 : ℝ) ^ N) ^ d ≤ ρ ^ (-ψ))
    (P : Finset Plane)
    (hsize : (P.card : ℝ) ≤ ρ ^ (-ψ') * ((2 : ℝ) ^ (N * n)) ^ d)
    (hprefix : ∀ k : ℕ, k ≤ n → ((P.image (blockGrid N k)).card : ℝ) ≤
      ρ ^ (-ψ') * ((2 : ℝ) ^ (N * k)) ^ d) :
    BinaryPrefixes ρ ψ d P := by
  classical
  have hgrid (k : ℕ) : blockGrid 1 (N * k) = blockGrid N k := by
    funext x i
    simp only [blockGrid, Nat.one_mul]
  have hallowance : ρ ^ (-ψ') ≤ ρ ^ (-ψ) := by
    exact (le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow (one_le_pow₀ (by norm_num)) hd)).trans hbudget
  intro j
  by_cases hj : j < N * n
  · let k := j / N + 1
    have hkn : k ≤ n := by
      have hh : j / N < n := (Nat.div_lt_iff_lt_mul hN).mpr (by
        simpa only [Nat.mul_comm] using hj)
      dsimp [k]
      omega
    have hmod : j % N < N := Nat.mod_lt j hN
    have hdecomp := Nat.mod_add_div j N
    have hjk : j ≤ N * k := by
      dsimp [k]
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have hkj : N * k ≤ j + N := by
      dsimp [k]
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have hcount : (P.image (blockGrid 1 j)).card ≤ (P.image (blockGrid N k)).card := by
      simpa only [hgrid] using binary_grid_card_mono j (N * k) hjk P
    have hpow : ((2 : ℝ) ^ (N * k)) ^ d ≤
        ((2 : ℝ) ^ N) ^ d * ((2 : ℝ) ^ j) ^ d := by
      calc
        _ ≤ ((2 : ℝ) ^ (j + N)) ^ d :=
          Real.rpow_le_rpow (by positivity)
            (pow_le_pow_right₀ (by norm_num) hkj) hd
        _ = _ := by rw [pow_add, Real.mul_rpow (by positivity) (by positivity)]; ring
    calc
      ((P.image (blockGrid 1 j)).card : ℝ) ≤ (P.image (blockGrid N k)).card :=
        Nat.cast_le.mpr hcount
      _ ≤ ρ ^ (-ψ') * ((2 : ℝ) ^ (N * k)) ^ d := hprefix k hkn
      _ ≤ ρ ^ (-ψ') * (((2 : ℝ) ^ N) ^ d * ((2 : ℝ) ^ j) ^ d) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (ρ ^ (-ψ') * ((2 : ℝ) ^ N) ^ d) * ((2 : ℝ) ^ j) ^ d := by ring
      _ ≤ ρ ^ (-ψ) * ((2 : ℝ) ^ j) ^ d :=
        mul_le_mul_of_nonneg_right hbudget (by positivity)
  · have hnj : N * n ≤ j := le_of_not_gt hj
    calc
      ((P.image (blockGrid 1 j)).card : ℝ) ≤ P.card := Nat.cast_le.mpr Finset.card_image_le
      _ ≤ ρ ^ (-ψ') * ((2 : ℝ) ^ (N * n)) ^ d := hsize
      _ ≤ ρ ^ (-ψ) * ((2 : ℝ) ^ j) ^ d := by
        exact mul_le_mul hallowance
          (Real.rpow_le_rpow (by positivity) (pow_le_pow_right₀ (by norm_num) hnj) hd)
          (by positivity) (by positivity)

/-- Separation supplies the endpoint population condition in the preceding
conversion, with no additional loss. -/
theorem binary_prefixes_of_block {ρ ψ ψ' d : ℝ} {N n : ℕ}
    (hρ : 0 < ρ) (hd : 0 ≤ d) (hN : 0 < N)
    (hfine : 1 / (2 : ℝ) ^ (N * n) ≤ ρ / 4)
    (hbudget : ρ ^ (-ψ') * ((2 : ℝ) ^ N) ^ d ≤ ρ ^ (-ψ))
    (P : Finset Plane)
    (hsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y)
    (hprefix : ∀ k : ℕ, k ≤ n → ((P.image (blockGrid N k)).card : ℝ) ≤
      ρ ^ (-ψ') * ((2 : ℝ) ^ (N * k)) ^ d) :
    BinaryPrefixes ρ ψ d P := by
  have hcard : (P.image (blockGrid N n)).card = P.card :=
    Finset.card_image_of_injOn
      (Submission.Obl.br3_rw_regularize.blockGrid_injective N n ρ hρ hfine P hsep)
  apply binary_prefixes_of_finite_block hρ hd hN hbudget P _ hprefix
  simpa only [hcard] using hprefix n le_rfl

end Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
