-- Adapted from this LOT tree, o202, x0830 commit 11caf62074d3354e94c3b311610821986352b46a.
-- Source: Submission/Obl/br3_rw_fibre_excess_with_chosen_point_allowance/ReflectedPrefixes.lean.
-- Existing source and provenance comments are retained below.
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Duality
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.PrefixConversion

/-!
# Original point allowances on reflected grids

A reflected dyadic cell has at most two possible labels for each original
cell, including points on grid boundaries. This allows original point control
to be used for the line union of an actual reflected dual configuration.
-/

namespace Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.PrefixRigidity

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Duality (reflect)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior (BinaryPrefixes)

private theorem reflected_label (N k : ℕ) (x : Plane) :
    blockGrid N k (reflect x) = ![blockGrid N k x 0, -blockGrid N k x 1] ∨
      blockGrid N k (reflect x) = ![blockGrid N k x 0, -blockGrid N k x 1 - 1] := by
  let z := (2 : ℝ) ^ (N * k) * x 1
  have hceil : ⌈z⌉ = ⌊z⌋ ∨ ⌈z⌉ = ⌊z⌋ + 1 := by
    have := Int.floor_le_ceil z
    have := Int.ceil_le_floor_add_one z
    omega
  rcases hceil with hc | hc
  · left
    ext i
    fin_cases i
    · rfl
    · change ⌊(2 : ℝ) ^ (N * k) * (-x 1)⌋ = -⌊z⌋
      rw [mul_neg, Int.floor_neg, hc]
  · right
    ext i
    fin_cases i
    · rfl
    · change ⌊(2 : ℝ) ^ (N * k) * (-x 1)⌋ = -⌊z⌋ - 1
      rw [mul_neg, Int.floor_neg, hc]
      omega

/-- The intercept reflection costs at most two occupied dyadic cells per
original cell. No generic-position or off-boundary hypothesis is needed. -/
theorem reflected_prefix_card (N k : ℕ) (P : Finset Plane) :
    ((P.image reflect).image (blockGrid N k)).card ≤
      2 * (P.image (blockGrid N k)).card := by
  classical
  let V : (Fin 2 → ℤ) → Finset (Fin 2 → ℤ) := fun c =>
    {![c 0, -c 1], ![c 0, -c 1 - 1]}
  have hsub : (P.image reflect).image (blockGrid N k) ⊆
      (P.image (blockGrid N k)).biUnion V := by
    intro c hc
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hc
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    refine mem_biUnion.mpr ⟨blockGrid N k x, mem_image_of_mem _ hx, ?_⟩
    simpa only [V, mem_insert, mem_singleton] using reflected_label N k x
  calc
    _ ≤ ((P.image (blockGrid N k)).biUnion V).card := card_le_card hsub
    _ ≤ ∑ c ∈ P.image (blockGrid N k), (V c).card := card_biUnion_le
    _ ≤ ∑ _c ∈ P.image (blockGrid N k), 2 := by
      apply sum_le_sum
      intro c _
      change ({![c 0, -c 1], ![c 0, -c 1 - 1]} : Finset (Fin 2 → ℤ)).card ≤ 2
      exact (card_insert_le _ _).trans (by simp)
    _ = _ := by simp [Nat.mul_comm]

/-- All binary levels of the reflected original point set obey the chosen
allowance, after an arbitrarily small extra loss. The cutoff is independent
of both the old and the newly chosen block length. -/
theorem reflected_binary_prefixes {ψ ν d : ℝ} (hν : 0 < ν) :
    ∃ D : ℝ, 0 < D ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D →
      ∀ P : Finset Plane, BinaryPrefixes ρ ψ d P →
        BinaryPrefixes ρ (ψ + ν) d (P.image reflect) := by
  classical
  obtain ⟨D, hD, hsmall⟩ := Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
    hν (show (0 : ℝ) < 2 by norm_num)
  refine ⟨D, hD, ?_⟩
  intro ρ hρ hρD P hP j
  have hcost : (2 : ℝ) ≤ ρ ^ (-ν) := by
    have hh := mul_le_mul_of_nonneg_right (hsmall ρ hρ hρD)
      (Real.rpow_nonneg hρ.le (-ν))
    simpa only [mul_assoc, ← Real.rpow_add hρ, add_neg_cancel,
      Real.rpow_zero, mul_one, one_mul] using hh
  have hcard : (((P.image reflect).image (blockGrid 1 j)).card : ℝ) ≤
      2 * ((P.image (blockGrid 1 j)).card : ℝ) := by
    exact_mod_cast reflected_prefix_card 1 j P
  calc
    _ ≤ 2 * ((P.image (blockGrid 1 j)).card : ℝ) := hcard
    _ ≤ 2 * (ρ ^ (-ψ) * ((2 : ℝ) ^ j) ^ d) :=
      mul_le_mul_of_nonneg_left (hP j) (by norm_num)
    _ ≤ ρ ^ (-ν) * (ρ ^ (-ψ) * ((2 : ℝ) ^ j) ^ d) :=
      mul_le_mul_of_nonneg_right hcost (by positivity)
    _ = ρ ^ (-(ψ + ν)) * ((2 : ℝ) ^ j) ^ d := by
      rw [← mul_assoc, ← Real.rpow_add hρ]
      congr 1
      ring

/-- Transfer a finite original block allowance to every binary level of
the reflected points. Separation supplies the terminal population bound;
neither an extra population hypothesis nor the new regularizer's block
length occurs in this statement. -/
theorem reflected_binary_prefixes_of_original {ε d : ℝ}
    (hε : 0 < ε) (hd : 0 ≤ d) (N : ℕ) (hN : 0 < N) :
    ∃ D : ℝ, 0 < D ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D →
      ∀ n : ℕ, 1 / (2 : ℝ) ^ (N * n) ≤ ρ / 4 →
      ∀ P : Finset Plane,
        (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) →
        (∀ k : ℕ, k ≤ n → ((P.image (blockGrid N k)).card : ℝ) ≤
          ρ ^ (-(ε / 4)) * ((2 : ℝ) ^ (N * k)) ^ d) →
        BinaryPrefixes ρ ε d (P.image reflect) := by
  obtain ⟨DR, hDR, hreflect⟩ :=
    reflected_binary_prefixes (ψ := ε / 2) (d := d) (show 0 < ε / 2 by positivity)
  obtain ⟨DB, hDB, hsmall⟩ := Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
    (show 0 < ε / 4 by positivity) (show 0 < ((2 : ℝ) ^ N) ^ d by positivity)
  refine ⟨min DR DB, lt_min hDR hDB, ?_⟩
  intro ρ hρ hρD n hn P hsep hprefix
  have hbudget : ρ ^ (-(ε / 4)) * ((2 : ℝ) ^ N) ^ d ≤ ρ ^ (-(ε / 2)) := by
    calc
      _ = (((2 : ℝ) ^ N) ^ d * ρ ^ (ε / 4)) * ρ ^ (-(ε / 2)) := by
        rw [mul_assoc, ← Real.rpow_add hρ,
          show ε / 4 + -(ε / 2) = -(ε / 4) by ring]
        ring
      _ ≤ 1 * ρ ^ (-(ε / 2)) := mul_le_mul_of_nonneg_right
        (hsmall ρ hρ (hρD.trans_le (min_le_right _ _))) (by positivity)
      _ = _ := one_mul _
  have hbinary :=
    Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.binary_prefixes_of_block
      hρ hd hN hn hbudget P hsep hprefix
  have hbound := hreflect ρ hρ (hρD.trans_le (min_le_left _ _)) P hbinary
  convert hbound using 1 <;> ring

end Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.PrefixRigidity
