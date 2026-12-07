-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/PrefixNonconcentration.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/PrefixNonconcentration.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.Narrow.Model
import Submission.Obl.br3_rw_multiscale_of_expansion.Windows

/-!
Lower occupied-prefix counts of an exactly regular original set give
ball bounds down to the selected prefix mesh. This applies to the FULL
original pencil, including all its root cells, and needs no information
below that mesh.
-/

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.Narrow

open Finset
open Submission.Lib.BR3Incidence (Plane Nonconcentrated)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion
  (mesh mesh_pos cell cells window_ball_card_le_all card_eq_cells_mul_population)

/-- A full original set inherits nonconcentration at its coarse mesh
from just the lower prefix counts up to that mesh. -/
theorem nonconcentrated_of_prefix_counts {N b : ℕ} {S : Finset Plane}
    (hS : S.Nonempty) {σ K : ℝ} (hσ : 0 ≤ σ) (hK : 1 ≤ K)
    (hreg : ∀ j ≤ b, ∀ x ∈ S, ∀ y ∈ S,
      (cell S (blockGrid N j) x).card = (cell S (blockGrid N j) y).card)
    (hcount : ∀ j ≤ b, ((S.image (blockGrid N 0)).card : ℝ) ≤
      K * (mesh N j) ^ σ * (S.image (blockGrid N j)).card) :
    Nonconcentrated (mesh N b) σ (9 * K * ((2 : ℝ) ^ N) ^ σ) S := by
  classical
  obtain ⟨x₀, hx₀⟩ := hS
  let p : ℕ → ℕ := fun j => (cell S (blockGrid N j) x₀).card
  have hpop : ∀ j ≤ b, ∀ x ∈ S, (cell S (blockGrid N j) x).card = p j :=
    fun j hj x hx => hreg j hj x hx x₀ hx₀
  have htotal (j : ℕ) (hj : j ≤ b) :
      (S.card : ℝ) = ((S.image (blockGrid N j)).card : ℝ) * p j := by
    exact_mod_cast card_eq_cells_mul_population S (blockGrid N j) x₀ hx₀
      (fun x hx => hpop j hj x hx)
  have hH₀ : (0 : ℝ) < (S.image (blockGrid N 0)).card :=
    Nat.cast_pos.mpr ((show S.Nonempty from ⟨x₀, hx₀⟩).image _).card_pos
  have hprofile : ∀ j, 0 ≤ j → j ≤ b →
      (p j : ℝ) ≤ K * (mesh N j / mesh N 0) ^ σ * p 0 := by
    intro j _ hj
    have hm := mul_le_mul_of_nonneg_right (hcount j hj) (Nat.cast_nonneg (p j))
    have hh : ((S.image (blockGrid N 0)).card : ℝ) * p j ≤
        ((S.image (blockGrid N 0)).card : ℝ) * (K * (mesh N j) ^ σ * p 0) := by
      calc
        _ ≤ (K * (mesh N j) ^ σ * (S.image (blockGrid N j)).card) * p j := hm
        _ = K * (mesh N j) ^ σ * (((S.image (blockGrid N j)).card : ℝ) * p j) := by ring
        _ = K * (mesh N j) ^ σ * (((S.image (blockGrid N 0)).card : ℝ) * p 0) := by
          rw [← htotal j hj, htotal 0 (Nat.zero_le b)]
        _ = _ := by ring
    have hpj := (mul_le_mul_iff_right₀ hH₀).mp hh
    simpa only [mesh, Nat.mul_zero, pow_zero, div_one] using hpj
  intro z r hr _
  let B := S.filter (fun y => dist y z ≤ r)
  let C : ℝ := (9 * K * ((2 : ℝ) ^ N) ^ σ) * r ^ σ * p 0
  have hr0 : 0 < r := (mesh_pos N b).trans_le hr
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hfiber : ∀ c ∈ B.image (blockGrid N 0),
      ((B.filter (fun y => blockGrid N 0 y = c)).card : ℝ) ≤ C := by
    intro c hc
    obtain ⟨x, hxB, rfl⟩ := mem_image.mp hc
    have hx := (mem_filter.mp hxB).1
    have he : B.filter (fun y => blockGrid N 0 y = blockGrid N 0 x) =
        (cell S (blockGrid N 0) x).filter (fun y => dist y z ≤ r) := by
      ext y
      simp only [B, cell, mem_filter]
      tauto
    rw [he]
    have hh := window_ball_card_le_all N 0 b (Nat.zero_le b) S p hpop
      hσ hK hprofile hx z hr
    rw [hpop 0 (Nat.zero_le b) x hx] at hh
    simpa only [mesh, Nat.mul_zero, pow_zero, div_one, C] using hh
  have heq : (B.card : ℝ) =
      ∑ c ∈ B.image (blockGrid N 0), ((B.filter (fun y => blockGrid N 0 y = c)).card : ℝ) := by
    exact_mod_cast card_eq_sum_card_image (blockGrid N 0) B
  have hB : (B.card : ℝ) ≤ ((S.image (blockGrid N 0)).card : ℝ) * C := by
    calc
      _ = ∑ c ∈ B.image (blockGrid N 0), ((B.filter (fun y => blockGrid N 0 y = c)).card : ℝ) := heq
      _ ≤ ∑ _c ∈ B.image (blockGrid N 0), C := sum_le_sum hfiber
      _ = ((B.image (blockGrid N 0)).card : ℝ) * C := by simp
      _ ≤ ((S.image (blockGrid N 0)).card : ℝ) * C :=
        mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (card_le_card (image_subset_image (filter_subset _ _)))) hC
  change (B.card : ℝ) ≤ _
  calc
    _ ≤ ((S.image (blockGrid N 0)).card : ℝ) * C := hB
    _ = (9 * K * ((2 : ℝ) ^ N) ^ σ) * r ^ σ *
        (((S.image (blockGrid N 0)).card : ℝ) * p 0) := by dsimp only [C]; ring
    _ = _ := by rw [← htotal 0 (Nat.zero_le b)]

end Submission.Obl.br3_ren_wang.Narrow
