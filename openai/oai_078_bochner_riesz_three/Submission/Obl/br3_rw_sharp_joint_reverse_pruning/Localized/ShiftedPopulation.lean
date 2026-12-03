/-
Adapted from this LOT tree, obligation o146, branch x0662, commit 3c39980.
Source: Submission/Obl/br3_rw_fibre_prefix_excess_gain/Localized/ShiftedPopulation.lean.
The source and its existing attribution comments are retained, with the local
module and namespace changed for o203.
-/
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Localized.RescaleShift
import Submission.Obl.br3_isotropic_uniform_rate_gap.GridPacking
import Submission.Lib.BR3AffineGain.Furstenberg.Bush.Part18

namespace Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Localized

open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_critical_endpoint.Boot (cell)

/-- A shifted chart bin meets only a bounded number of original grid
cells. Its population is charged to the actual common source-cell population. -/
theorem shifted_bin_population_le {z : Plane} {w a b H h : ℝ}
    (hw : 0 < w) (hw4 : w ≤ 1 / 4) (hz : |z 0| ≤ 2)
    (hH : 0 < H) (hh : 0 < h) (T : Finset Plane) (M : ℕ)
    (hpop : ∀ l ∈ T, (T.filter (fun l' => cell h l' = cell h l)).card = M)
    (c : ℤ × ℤ) :
    ((T.filter (fun l => cell H (lnMapS z w a b l) = c)).card : ℝ) ≤
      (52 * H / h + 2) ^ 2 * M := by
  classical
  let B := T.filter (fun l => cell H (lnMapS z w a b l) = c)
  change (B.card : ℝ) ≤ _
  by_cases hB : B.Nonempty
  · obtain ⟨v, hv⟩ := hB
    have hdist : ∀ l ∈ B, dist l v ≤ 26 * H := by
      intro l hl
      have heq : cell H (lnMapS z w a b l) = cell H (lnMapS z w a b v) :=
        (Finset.mem_filter.mp hl).2.trans (Finset.mem_filter.mp hv).2.symm
      have hd := Submission.Obl.br3_rw_critical_endpoint.Boot.dist_lt_of_cell_eq hH heq
      rw [dist_lnMapS] at hd
      have h0 : dist (lnMap z w v) (lnMap z w v) ≤ 2 * H := by
        simp only [dist_self]; positivity
      have := dist_le_of_lnMap hw hw4 hz hd.le h0
      linarith
    have hcard : (B.card : ℝ) ≤ (M : ℝ) * (B.image (cell h)).card := by
      apply Submission.Obl.br3_isotropic_uniform_rate_gap.card_le_fiber_bound
      intro c' hc'
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hc'
      have hsub : B.filter (fun l' => cell h l' = cell h l) ⊆
          T.filter (fun l' => cell h l' = cell h l) := by
        intro l' hl'
        exact Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hl').1).1,
            (Finset.mem_filter.mp hl').2⟩
      exact_mod_cast (Finset.card_le_card hsub).trans_eq
        (hpop l (Finset.mem_filter.mp hl).1)
    have hball : B.filter (fun l => dist l v ≤ 26 * H) = B :=
      Finset.filter_true_of_mem hdist
    have hgrid : ((B.image (cell h)).card : ℝ) ≤ (52 * H / h + 2) ^ 2 := by
      have := Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale.gridCell_ball_card
        B v hh (show 0 ≤ 26 * H by positivity)
      rw [hball] at this
      change ((B.image (cell h)).card : ℝ) ≤ (2 * (26 * H) / h + 2) ^ 2 at this
      convert this using 1
      ring
    calc
      (B.card : ℝ) ≤ (M : ℝ) * (B.image (cell h)).card := hcard
      _ ≤ (M : ℝ) * (52 * H / h + 2) ^ 2 :=
        mul_le_mul_of_nonneg_left hgrid (Nat.cast_nonneg _)
      _ = _ := mul_comm _ _
  · rw [Finset.not_nonempty_iff_eq_empty.mp hB]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity

/-- Only the ratio between the chart mesh and the original block mesh
enters the bin cap. The coefficient may therefore depend on the block length. -/
theorem shifted_bin_population_le_of_ratio {z : Plane} {w a b H h R : ℝ}
    (hw : 0 < w) (hw4 : w ≤ 1 / 4) (hz : |z 0| ≤ 2)
    (hH : 0 < H) (hh : 0 < h) (hratio : H / h ≤ R)
    (T : Finset Plane) (M : ℕ)
    (hpop : ∀ l ∈ T, (T.filter (fun l' => cell h l' = cell h l)).card = M)
    (c : ℤ × ℤ) :
    ((T.filter (fun l => cell H (lnMapS z w a b l) = c)).card : ℝ) ≤
      (52 * R + 2) ^ 2 * M := by
  refine (shifted_bin_population_le hw hw4 hz hH hh T M hpop c).trans ?_
  have hnonneg : 0 ≤ 52 * H / h + 2 := by positivity
  have hle : 52 * H / h + 2 ≤ 52 * R + 2 := by
    calc
      _ = 52 * (H / h) + 2 := by ring
      _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left hratio (by norm_num : (0 : ℝ) ≤ 52)
        linarith
  exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ hnonneg (hnonneg.trans hle)).mpr hle)
    (Nat.cast_nonneg _)

end Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Localized
