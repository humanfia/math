/-
Adapted from this LOT tree, o164, integrated origin/x0774 commit 6b0cf09c5e847b2040d26728e5280abfa0753319.
Source: Submission/Obl/br3_rw_uncapped_point_window_transfer/MI/TerminalReserve.lean.
This includes x0608's strict-interior proof and the peer helpers it imports.
Existing attribution comments are retained; only the local module and namespace
prefixes are changed for o207.
-/
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.WindowPrefixes
import Submission.Lib.BR3SpatialTrees

set_option autoImplicit false

namespace Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI

open Finset
open Submission.Lib.BR3Incidence (Plane Nonconcentrated)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos mesh_mono mesh_succ)
open scoped Classical

/-- The original block grid has at most its planar capacity of new labels. -/
theorem occupied_count_succ_le (N k : ℕ) (P : Finset Plane) :
    (P.image (blockGrid N (k + 1))).card ≤
      (P.image (blockGrid N k)).card * 2 ^ (2 * N) := by
  exact Submission.Lib.BR3SpatialTrees.image_card_le_parents_mul_branch
    P P (Subset.refl _) (blockGrid N k) (blockGrid N (k + 1)) _
    (fun x _ => Submission.Obl.br3_rw_regularize.blockGrid_branching N k P x)

/-- Deleting any fixed number of terminal blocks has only its explicit
ambient-capacity cost. No regularity is needed. -/
theorem occupied_count_add_le (N k j : ℕ) (P : Finset Plane) :
    (P.image (blockGrid N (k + j))).card ≤
      (P.image (blockGrid N k)).card * 2 ^ (2 * N * j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      _ = (P.image (blockGrid N ((k + j) + 1))).card := by rw [Nat.add_assoc]
      _ ≤ (P.image (blockGrid N (k + j))).card * 2 ^ (2 * N) := occupied_count_succ_le N _ P
      _ ≤ ((P.image (blockGrid N k)).card * 2 ^ (2 * N * j)) * 2 ^ (2 * N) :=
        Nat.mul_le_mul_right _ ih
      _ = _ := by rw [Nat.mul_succ, pow_add]; ring

/-- At a sufficiently small original scale at least three grid levels are
available for the geometric terminal reserve. -/
theorem three_le_terminal_depth (N n : ℕ) {ρ : ℝ}
    (hsmall : ρ < 4 * mesh N 2) (hfine : mesh N n ≤ ρ / 4) : 3 ≤ n := by
  by_contra h
  have hn : n ≤ 2 := by omega
  have hh := (mesh_mono N hn).trans hfine
  linarith

/-- Three terminal blocks suffice to put every selected point-window
endpoint above the original incidence scale, including block length one. -/
theorem original_scale_lt_reserved_mesh (N n : ℕ) (hN : 0 < N) (hn : 3 ≤ n)
    {ρ : ℝ} (hprev : ρ / 4 < mesh N (n - 1)) : ρ < mesh N (n - 3) := by
  have hB : (2 : ℝ) ≤ (2 : ℝ) ^ N := by
    simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 1 ≤ N by omega))
  have hB2 : (4 : ℝ) ≤ ((2 : ℝ) ^ N) ^ 2 := by nlinarith
  have heq : mesh N (n - 3) = ((2 : ℝ) ^ N) ^ 2 * mesh N (n - 1) := by
    have hn1 : n - 1 = (n - 3) + 2 := by omega
    rw [hn1, mesh_succ N (n - 3), mesh_succ N (n - 3 + 1)]
    ring
  rw [heq]
  have hh := mul_le_mul_of_nonneg_right hB2 (mesh_pos N (n - 1)).le
  linarith

/-- Exact terminal injectivity and three ambient branching bounds retain
the full original point population up to a fixed factor depending on N. -/
theorem reserved_occupied_count (N n : ℕ) (hn : 3 ≤ n) {ρ : ℝ} (hρ : 0 < ρ)
    (hfine : mesh N n ≤ ρ / 4) (P : Finset Plane)
    (hsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) :
    P.card ≤ (P.image (blockGrid N (n - 3))).card * 2 ^ (6 * N) := by
  have hinj := Submission.Obl.br3_rw_regularize.blockGrid_injective N n ρ hρ hfine P hsep
  have hh := occupied_count_add_le N (n - 3) 3 P
  have hnEq : n - 3 + 3 = n := by omega
  rw [hnEq, card_image_of_injOn hinj] at hh
  convert hh using 1 <;> ring

/-- The Frostman lower population remains visible at the reserved endpoint. -/
theorem reserved_occupied_lower (N n : ℕ) (hn : 3 ≤ n) {ρ η d : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hfine : mesh N n ≤ ρ / 4)
    (P : Finset Plane) (hP : P.Nonempty)
    (hsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y)
    (hnc : Nonconcentrated ρ d (ρ ^ (-η)) P) :
    ρ ^ (η - d) / (2 : ℝ) ^ (6 * N) ≤
      ((P.image (blockGrid N (n - 3))).card : ℝ) := by
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ (6 * N))).mpr
  have hh : (P.card : ℝ) ≤ (P.image (blockGrid N (n - 3))).card * (2 : ℝ) ^ (6 * N) := by
    exact_mod_cast reserved_occupied_count N n hn hρ hfine P hsep
  exact (hnc.card_lower hρ hρ1 hP).trans hh

end Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI
