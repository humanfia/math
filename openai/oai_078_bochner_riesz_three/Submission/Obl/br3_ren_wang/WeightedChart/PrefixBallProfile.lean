-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- WeightedChart/PrefixBallProfile.lean; existing attribution follows.
-- Adapted from this LOT tree, o209/x0826, commit 028dcf8400f2aa2126ef54c04435bef51b4b8bda.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/ChartProfileTransport.lean.
-- Only the two exact one-level population lemmas are adapted here.
import Submission.Obl.br3_rw_multiscale_of_expansion.Profiles
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.ModelBridge

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion
  (mesh cell cells mem_cell grid_cell_dist_lt cell_nonempty card_eq_cells_mul_population)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI (RegAt)

/-- A one-scale ball bound gives a lower occupied-cell count. All roots
are counted; only the actual equal populations at this level are used. -/
theorem one_le_prefix_card_of_ball_cap (N j : ℕ) (Q : Finset Plane) (hQ : Q.Nonempty)
    (hreg : RegAt N j Q) {A : ℝ}
    (hball : ∀ x ∈ Q,
      ((Q.filter (fun y => dist y x ≤ 2 * mesh N j)).card : ℝ) ≤ A * Q.card) :
    1 ≤ A * (Q.image (blockGrid N j)).card := by
  classical
  obtain ⟨x, hx⟩ := hQ
  have hpop : ((cell Q (blockGrid N j) x).card : ℝ) ≤ A * Q.card := by
    apply le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hball x hx)
    intro y hy
    obtain ⟨hyQ, heq⟩ := mem_cell.mp hy
    exact mem_filter.mpr ⟨hyQ, (grid_cell_dist_lt N j heq).le⟩
  have hcount := card_eq_cells_mul_population Q (blockGrid N j) x hx
    (fun y hy => hreg y hy x hx)
  have hp : 0 < ((cell Q (blockGrid N j) x).card : ℝ) :=
    Nat.cast_pos.mpr (cell_nonempty hx).card_pos
  rw [hcount, Nat.cast_mul] at hpop
  have hh : (1 : ℝ) * (cell Q (blockGrid N j) x).card ≤
      (A * (Q.image (blockGrid N j)).card) * (cell Q (blockGrid N j) x).card := by
    simpa only [cells, one_mul, mul_assoc] using hpop
  exact (mul_le_mul_iff_left₀ hp).mp (by simpa only [mul_comm] using hh)

/-- The normalized one-scale ball cap becomes the corresponding exact
global logarithmic prefix bound. -/
theorem log_prefix_card_ge_of_ball_cap (N j : ℕ) (Q : Finset Plane) (hQ : Q.Nonempty)
    (hreg : RegAt N j Q) {A : ℝ} (hA : 0 < A)
    (hball : ∀ x ∈ Q,
      ((Q.filter (fun y => dist y x ≤ 2 * mesh N j)).card : ℝ) ≤ A * Q.card) :
    -Real.log A ≤ Real.log ((Q.image (blockGrid N j)).card : ℝ) := by
  have h := Real.log_le_log zero_lt_one (one_le_prefix_card_of_ball_cap N j Q hQ hreg hball)
  rw [Real.log_one, Real.log_mul hA.ne' (Nat.cast_pos.mpr (hQ.image _).card_pos).ne'] at h
  linarith only [h]

end Submission.Obl.br3_ren_wang.WeightedChart
