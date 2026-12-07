/-
Adapted from this LOT tree, obligation o146, branch x0662, commit 3c39980.
Source: Submission/Obl/br3_rw_fibre_prefix_excess_gain/EdgeBalls.lean.
The source and its existing attribution comments are retained, with the local
module and namespace changed for o203.
-/
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.RichPruning
import Submission.Obl.br3_rw_critical_endpoint.Light
import Submission.Obl.br3_rw_multiscale_of_expansion.Windows

namespace Submission.Obl.br3_rw_sharp_joint_reverse_pruning

open Finset
open scoped BigOperators

namespace Pruning

/-- Cell bounds for a retained incidence graph imply a ball bound. The
nine-cell covering is imported from the accepted endpoint module. -/
theorem edge_ball_mass_le {h r M : ℝ} (hh : 0 < h) (hrh : r ≤ h) (hM : 0 ≤ M)
    (P : Finset Plane) (G : Plane → Finset Plane)
    (hcell : ∀ b : ℤ × ℤ,
      (∑ x ∈ P, (((G x).filter (fun l => grid h l = b)).card : ℝ)) ≤ M)
    (z : Plane) :
    (∑ x ∈ P, (((G x).filter (fun l => dist l z ≤ r)).card : ℝ)) ≤ 9 * M := by
  classical
  let L := (P.biUnion G).filter (fun l => dist l z ≤ r)
  let B := L.image (grid h)
  have hB : B.card ≤ 9 :=
    Submission.Obl.br3_rw_critical_endpoint.Boot.cells_of_ball_card hh L z
      (fun l hl => ((mem_filter.mp hl).2).trans hrh)
  have hrow x (hx : x ∈ P) :
      (((G x).filter (fun l => dist l z ≤ r)).card : ℝ) =
        ∑ b ∈ B, ((((G x).filter (fun l => dist l z ≤ r)).filter
          (fun l => grid h l = b)).card : ℝ) := by
    have hh := card_eq_sum_card_fiberwise
      (s := (G x).filter (fun l => dist l z ≤ r)) (f := grid h) (t := B)
      (fun l hl => mem_image_of_mem (grid h) (mem_filter.mpr
        ⟨mem_biUnion.mpr ⟨x, hx, (mem_filter.mp hl).1⟩, (mem_filter.mp hl).2⟩))
    exact_mod_cast hh
  calc
    _ = ∑ x ∈ P, ∑ b ∈ B,
        ((((G x).filter (fun l => dist l z ≤ r)).filter
          (fun l => grid h l = b)).card : ℝ) := sum_congr rfl hrow
    _ = ∑ b ∈ B, ∑ x ∈ P,
        ((((G x).filter (fun l => dist l z ≤ r)).filter
          (fun l => grid h l = b)).card : ℝ) := sum_comm
    _ ≤ ∑ b ∈ B, ∑ x ∈ P,
        (((G x).filter (fun l => grid h l = b)).card : ℝ) := by
      apply sum_le_sum
      intro b _
      apply sum_le_sum
      intro x _
      exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (filter_subset _ _)))
    _ ≤ ∑ _b ∈ B, M := sum_le_sum (fun b _ => hcell b)
    _ = (B.card : ℝ) * M := by simp
    _ ≤ 9 * M := mul_le_mul_of_nonneg_right (by exact_mod_cast hB) hM

end Pruning

end Submission.Obl.br3_rw_sharp_joint_reverse_pruning
