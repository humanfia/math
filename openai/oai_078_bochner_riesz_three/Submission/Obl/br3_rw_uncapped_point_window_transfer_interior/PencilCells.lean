/-
Adapted from this LOT tree, o164, integrated origin/x0774 commit 6b0cf09c5e847b2040d26728e5280abfa0753319.
Source: Submission/Obl/br3_rw_uncapped_point_window_transfer/PencilCells.lean.
This includes x0608's strict-interior proof and the peer helpers it imports.
Existing attribution comments are retained; only the local module and namespace
prefixes are changed for o207.
-/
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.PencilChart
import Submission.Obl.br3_rw_critical_endpoint.Cells

set_option autoImplicit false

namespace Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.PointWindow

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_regularize (blockGrid)

/-- A coarse chart cell in an actual attached pencil contains at most a
fixed number of original prefix cells. Thus the original cell population
remains available for incidence transfer after the point-cell zoom. -/
theorem pencilChart_cell_population_le (N k p : ℕ) {r ρ : ℝ}
    (hρmesh : ρ ≤ 1 / (2 : ℝ) ^ (N * k))
    (o x : Plane) (L : Finset Plane) (hx : |x 0| ≤ 1)
    (hi : ∀ l ∈ L, |x 1 - l 0 * x 0 - l 1| ≤ ρ)
    (hpop : ∀ l ∈ L,
      (L.filter (fun l' => blockGrid N k l' = blockGrid N k l)).card ≤ p)
    (c : ℤ × ℤ) :
    ((L.filter (fun l => Submission.Obl.br3_rw_critical_endpoint.Boot.cell
      (1 / (2 : ℝ) ^ (N * k)) (pencilChart r o l) = c)).card : ℝ) ≤ 121 * p := by
  classical
  let S := L.filter (fun l => Submission.Obl.br3_rw_critical_endpoint.Boot.cell
    (1 / (2 : ℝ) ^ (N * k)) (pencilChart r o l) = c)
  have hSL : S ⊆ L := filter_subset _ _
  have hcount := grid_image_card_of_coordinate_diameter N k S (A := 3)
    (by norm_num) (by
      intro l hl l' hl' i
      have hcell := (mem_filter.mp hl).2.trans (mem_filter.mp hl').2.symm
      have hclose := Submission.Obl.br3_rw_critical_endpoint.Boot.coord_close_of_cell_eq
        (by positivity : 0 < 1 / (2 : ℝ) ^ (N * k)) hcell
      have h0 : |l 0 - l' 0| ≤ 1 / (2 : ℝ) ^ (N * k) := by
        simpa only [pencilChart_zero] using hclose.1.le
      fin_cases i
      · change |l 0 - l' 0| ≤ 3 / (2 : ℝ) ^ (N * k)
        exact h0.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
      · change |l 1 - l' 1| ≤ 3 / (2 : ℝ) ^ (N * k)
        have hh := pencil_intercept_difference x l l' (hi l (hSL hl)) (hi l' (hSL hl'))
        have hp : |x 0| * |l 0 - l' 0| ≤ 1 / (2 : ℝ) ^ (N * k) := by
          simpa only [one_mul] using mul_le_mul hx h0 (abs_nonneg _) (by norm_num)
        calc
          _ ≤ _ := hh
          _ ≤ 1 / (2 : ℝ) ^ (N * k) + 2 * (1 / (2 : ℝ) ^ (N * k)) :=
            add_le_add hp (mul_le_mul_of_nonneg_left hρmesh (by norm_num))
          _ = _ := by ring)
  have hcount' : ((S.image (blockGrid N k)).card : ℝ) ≤ 121 := by
    simpa only [show ((2 : ℝ) * 3 + 5) ^ 2 = 121 by norm_num] using hcount
  have hfiber (d : Fin 2 → ℤ) : ((S.filter (fun l => blockGrid N k l = d)).card : ℝ) ≤ p := by
    by_cases hd : (S.filter (fun l => blockGrid N k l = d)).Nonempty
    · obtain ⟨l, hl⟩ := hd
      have hsub : S.filter (fun l' => blockGrid N k l' = d) ⊆
          L.filter (fun l' => blockGrid N k l' = blockGrid N k l) := by
        intro l' hl'
        exact mem_filter.mpr ⟨hSL (mem_filter.mp hl').1,
          (mem_filter.mp hl').2.trans (mem_filter.mp hl).2.symm⟩
      exact Nat.cast_le.mpr ((card_le_card hsub).trans (hpop l (hSL (mem_filter.mp hl).1)))
    · rw [not_nonempty_iff_eq_empty.mp hd, card_empty, Nat.cast_zero]
      exact Nat.cast_nonneg _
  calc
    (S.card : ℝ) ≤ (p : ℝ) * (S.image (blockGrid N k)).card :=
      Submission.Obl.br3_isotropic_grid_projections.card_le_of_fibers S (blockGrid N k) hfiber
    _ ≤ (p : ℝ) * 121 := mul_le_mul_of_nonneg_left hcount' (Nat.cast_nonneg _)
    _ = 121 * p := by ring

end Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.PointWindow
