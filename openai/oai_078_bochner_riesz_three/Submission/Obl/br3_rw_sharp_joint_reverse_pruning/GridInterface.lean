/-
Adapted from this LOT tree, obligation o146, branch x0662, commit 3c39980.
Source: Submission/Obl/br3_rw_fibre_prefix_excess_gain/GridInterface.lean.
The source and its existing attribution comments are retained, with the local
module and namespace changed for o203.
-/
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.GridRepresentatives
import Submission.Obl.br3_rw_multiscale_of_expansion.Windows
import Submission.Lib.BR3TwoSided.Repair

namespace Submission.Obl.br3_rw_sharp_joint_reverse_pruning

open Finset
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh)

namespace Pruning

/-- The arbitrary frozen grid has the same cells as the mesh wrapper.
The floor-grid comparison itself is supplied by the accepted library. -/
theorem grid_mesh_eq_iff_q (N : ℕ) (q : ℕ → Plane → Fin 2 → ℤ)
    (hq : ∀ k x i, q k x i = ⌊(2 : ℝ) ^ (N * k) * x i⌋)
    (k : ℕ) (x y : Plane) :
    grid (mesh N k) x = grid (mesh N k) y ↔ q k x = q k y := by
  have hqeq : q k = Submission.Lib.BR3TwoSided.grid N k := by
    funext x i
    exact hq k x i
  rw [hqeq]
  exact Submission.Lib.BR3TwoSided.cells_eq_iff_grid_eq N k x y

theorem grid_mesh_image_card (N : ℕ) (q : ℕ → Plane → Fin 2 → ℤ)
    (hq : ∀ k x i, q k x i = ⌊(2 : ℝ) ^ (N * k) * x i⌋)
    (k : ℕ) (S : Finset Plane) :
    (S.image (grid (mesh N k))).card = (S.image (q k)).card := by
  let e := piFinTwoEquiv (fun _ => ℤ)
  have hqeq : q k = Submission.Lib.BR3TwoSided.grid N k := by
    funext x i
    exact hq k x i
  calc
    _ = ((S.image (q k)).image e).card := by
      rw [image_image]
      congr 1
      apply image_congr
      intro x _
      rw [hqeq]
      exact Submission.Lib.BR3TwoSided.cells_eq_grid N k x
    _ = _ := card_image_of_injective _ e.injective

/-- Compare a cell with an arbitrary supplied label, including empty cells. -/
theorem grid_mesh_eq_q_label (N : ℕ) (q : ℕ → Plane → Fin 2 → ℤ)
    (hq : ∀ k x i, q k x i = ⌊(2 : ℝ) ^ (N * k) * x i⌋)
    (k : ℕ) (x : Plane) (b : Fin 2 → ℤ) :
    grid (mesh N k) x = (piFinTwoEquiv (fun _ => ℤ)) b ↔ q k x = b := by
  let e := piFinTwoEquiv (fun _ => ℤ)
  have hqeq : q k = Submission.Lib.BR3TwoSided.grid N k := by
    funext x i
    exact hq k x i
  have hgrid : grid (mesh N k) x = e (q k x) := by
    rw [hqeq]
    exact Submission.Lib.BR3TwoSided.cells_eq_grid N k x
  rw [hgrid]
  exact e.injective.eq_iff

theorem mesh_rpow_eq (N k : ℕ) (v : ℝ) :
    (mesh N k) ^ v = ((2 : ℝ) ^ (N * k)) ^ (-v) := by
  unfold mesh
  rw [one_div, ← Real.rpow_neg_eq_inv_rpow]

end Pruning
end Submission.Obl.br3_rw_sharp_joint_reverse_pruning
