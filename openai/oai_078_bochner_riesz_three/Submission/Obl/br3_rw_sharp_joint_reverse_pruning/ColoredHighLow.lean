/-
Adapted from this LOT tree, obligation o146, branch x0662, commit 3c39980.
Source: Submission/Obl/br3_rw_fibre_prefix_excess_gain/ColoredHighLow.lean.
The source and its existing attribution comments are retained, with the local
module and namespace changed for o203.
-/
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.GridIncidences

/-!
# A joint color class for the weighted high-low inequality

The fine incidence count selects one point/line color pair. The palette is
fixed, and point weights are their original cell populations.
-/

namespace Submission.Obl.br3_rw_sharp_joint_reverse_pruning

open Finset
open scoped BigOperators

set_option maxRecDepth 4096
open Submission.Lib.BR3HighLow (weightedCount HighLow)

abbrev GridColor := ZMod 8 × ZMod 8

noncomputable def coloredReps (S : Finset Plane) (δ : ℝ) (c : GridColor) : Finset Plane := by
  classical
  exact (gridReps S δ).filter (fun x => gridColor δ x = c)

theorem weighted_grid_pair_color (r δ : ℝ) (S U : Finset Plane) :
    ∃ c d : GridColor,
      weightedCount r (gridReps S δ) (gridReps U δ)
          (fun x => (gridMass S δ x : ℝ)) (fun _ => 1) ≤
        4096 * weightedCount r (coloredReps S δ c) (coloredReps U δ d)
          (fun x => (gridMass S δ x : ℝ)) (fun _ => 1) := by
  classical
  let F (cd : GridColor × GridColor) : ℝ :=
    weightedCount r (coloredReps S δ cd.1) (coloredReps U δ cd.2)
      (fun x => (gridMass S δ x : ℝ)) (fun _ => 1)
  obtain ⟨cd, _, hmax⟩ := (univ : Finset (GridColor × GridColor)).exists_max_image F
    univ_nonempty
  refine ⟨cd.1, cd.2, ?_⟩
  have hp := Submission.Lib.BR3HighLow.weightedCount_partition r (gridReps S δ)
    (gridReps U δ) (fun x => (gridMass S δ x : ℝ)) (fun _ => 1)
    (univ : Finset GridColor) (univ : Finset GridColor) (gridColor δ) (gridColor δ)
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
  change _ = ∑ c : GridColor, ∑ d : GridColor, F (c, d) at hp
  rw [hp]
  calc
    _ ≤ ∑ _c : GridColor, ∑ _d : GridColor, F cd := by
      apply sum_le_sum
      intro c _
      apply sum_le_sum
      intro d _
      exact hmax (c, d) (mem_univ _)
    _ = _ := by norm_num [GridColor, Fintype.card_prod, ZMod.card]; dsimp [F]; ring

/-- The accepted integer-weight extension applies to the selected separated
color classes at the widened fine precision. -/
theorem colored_high_low {C δ K : ℝ} (h : HighLow C) (hC : 0 ≤ C)
    (hδ : 0 < δ) (hK : 20 ≤ K) (hKδ : K * δ ≤ 1)
    (S U : Finset Plane) (J : ℕ) (hsize : S.card < 2 ^ J)
    (hSbox : ∀ x ∈ S, |x 0| ≤ 1 ∧ |x 1| ≤ 1)
    (hUbox : ∀ l ∈ U, |l 0| ≤ 1 ∧ |l 1| ≤ 1) (c d : GridColor) :
    weightedCount (5 * δ) (coloredReps S δ c) (coloredReps U δ d)
        (fun x => (gridMass S δ x : ℝ)) (fun _ => 1) ≤
      4 * C * (K / 10) ^ 2 * Real.sqrt
        ((J : ℝ) *
          (∑ x ∈ coloredReps S δ c, (gridMass S δ x : ℝ) ^ 2) *
          (coloredReps U δ d).card / (5 * δ)) +
      (40 * C / K) * weightedCount (K * δ / 2) (coloredReps S δ c)
        (coloredReps U δ d) (fun x => (gridMass S δ x : ℝ)) (fun _ => 1) := by
  classical
  have hsubS : coloredReps S δ c ⊆ S := (filter_subset _ _).trans (gridReps_subset S δ)
  have hsubU : coloredReps U δ d ⊆ U := (filter_subset _ _).trans (gridReps_subset U δ)
  have hweights : ∀ x ∈ coloredReps S δ c, 0 < gridMass S δ x ∧ gridMass S δ x < 2 ^ J := by
    intro x hx
    exact ⟨gridMass_pos (mem_filter.mp hx).1, (gridMass_le_card S δ x).trans_lt hsize⟩
  have hones : ∀ l ∈ coloredReps U δ d, 0 < (1 : ℕ) ∧ 1 < 2 ^ (1 : ℕ) := by
    norm_num
  have hsets : ∀ V ∈ ({coloredReps S δ c, coloredReps U δ d} : Finset (Finset Plane)),
      (∀ x ∈ V, |x 0| ≤ 1 ∧ |x 1| ≤ 1) ∧
      (∀ x ∈ V, ∀ y ∈ V, x ≠ y → 5 * δ ≤ dist x y) := by
    intro V hV
    simp only [mem_insert, mem_singleton] at hV
    rcases hV with rfl | rfl
    · exact ⟨fun x hx => hSbox x (hsubS hx), gridReps_color_separated hδ c⟩
    · exact ⟨fun x hx => hUbox x (hsubU hx), gridReps_color_separated hδ d⟩
  have hb := h.natWeighted hC (by positivity : 0 < 5 * δ)
    (by linarith : 2 ≤ K / 10) (by nlinarith : (K / 10) * (5 * δ) ≤ 1)
    (coloredReps S δ c) (coloredReps U δ d) (gridMass S δ) (fun _ => 1) J 1
    hweights hones hsets
  have hwidth : K / 10 * (5 * δ) = K * δ / 2 := by ring
  have hcoeff : 4 * C / (K / 10) = 40 * C / K := by field_simp; ring
  simpa only [Nat.cast_one, mul_one, one_pow, sum_const, nsmul_eq_mul, mul_one,
    hwidth, hcoeff] using hb

end Submission.Obl.br3_rw_sharp_joint_reverse_pruning
