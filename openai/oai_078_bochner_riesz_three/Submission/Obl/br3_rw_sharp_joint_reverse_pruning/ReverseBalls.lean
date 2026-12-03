/-
Adapted from this LOT tree, obligation o146, branch x0662, commit 3c39980.
Source: Submission/Obl/br3_rw_fibre_prefix_excess_gain/ReverseBalls.lean.
The source and its existing attribution comments are retained, with the local
module and namespace changed for o203.
-/
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.BlockPopulation
import Submission.Obl.br3_rw_critical_endpoint.Light

namespace Submission.Obl.br3_rw_sharp_joint_reverse_pruning

open Finset
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos)

namespace Pruning

/-- Normalized point-ball upper bounds also bound each square-cell
population, using the actual cell centre and its side length. -/
theorem point_cell_upper {ρ η d h : ℝ} (hρh : ρ ≤ h) (hh : 0 < h) (hh1 : h ≤ 1)
    (P : Finset Plane)
    (hNC : ∀ (z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
      ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ ρ ^ (-η) * r ^ d * P.card)
    (x : Plane) :
    ((P.filter (fun y => grid h y = grid h x)).card : ℝ) ≤
      ρ ^ (-η) * h ^ d * P.card := by
  have hsub : P.filter (fun y => grid h y = grid h x) ⊆
      P.filter (fun y => dist y (squareCenter h (grid h x)) ≤ h) := by
    intro y hy
    obtain ⟨hyP, hyx⟩ := mem_filter.mp hy
    have hynear := squareCenter_near hh y
    rw [hyx] at hynear
    refine mem_filter.mpr ⟨hyP, ?_⟩
    have := Submission.Lib.BR3Incidence.plane_dist_le y (squareCenter h (grid h x))
    linarith [hynear.1, hynear.2]
  exact (Nat.cast_le.mpr (card_le_card hsub)).trans (hNC _ h hρh hh1)

/-- An upper population cap in every cell controls every ball of at most
one mesh width. The covering count is imported from the endpoint library. -/
theorem ball_card_le_of_cell_cap {h r M : ℝ} (hh : 0 < h) (hrh : r ≤ h) (hM : 0 ≤ M)
    (Q : Finset Plane)
    (hcap : ∀ b : ℤ × ℤ, ((Q.filter (fun x => grid h x = b)).card : ℝ) ≤ M)
    (z : Plane) :
    ((Q.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ 9 * M := by
  classical
  let B := Q.filter (fun x => dist x z ≤ r)
  have hB : (B.image (grid h)).card ≤ 9 :=
    Submission.Obl.br3_rw_critical_endpoint.Boot.cells_of_ball_card hh B z
      (fun x hx => ((mem_filter.mp hx).2).trans hrh)
  have hcard : (B.card : ℝ) ≤ M * (B.image (grid h)).card := by
    apply Submission.Obl.br3_isotropic_uniform_rate_gap.card_le_fiber_bound
    intro b _
    exact (Nat.cast_le.mpr (card_le_card
      (filter_subset_filter _ (filter_subset _ _)))).trans (hcap b)
  calc
    (B.card : ℝ) ≤ M * (B.image (grid h)).card := hcard
    _ ≤ M * 9 := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hB) hM
    _ = _ := mul_comm _ _

/-- Every cell of the retained reverse fibre is controlled by one retained
incidence in that same cell. -/
theorem reverse_cell_cap {h L : ℝ} (hL : 0 ≤ L)
    (P : Finset Plane) (T G : Plane → Finset Plane)
    (hGT : ∀ x ∈ P, G x ⊆ T x)
    (hgood : ∀ x ∈ P, ∀ l ∈ G x,
      (((P.filter (fun y => grid h y = grid h x)).filter
        (fun y => l ∈ T y)).card : ℝ) < L)
    (l : Plane) (b : ℤ × ℤ) :
    (((P.filter (fun x => l ∈ G x)).filter (fun x => grid h x = b)).card : ℝ) ≤ L := by
  classical
  let B := (P.filter (fun x => l ∈ G x)).filter (fun x => grid h x = b)
  change (B.card : ℝ) ≤ L
  by_cases hB : B.Nonempty
  · obtain ⟨x, hx⟩ := hB
    obtain ⟨hxG, hxb⟩ := mem_filter.mp hx
    obtain ⟨hxP, hlG⟩ := mem_filter.mp hxG
    have hsub : B ⊆ (P.filter (fun y => grid h y = grid h x)).filter
        (fun y => l ∈ T y) := by
      intro y hy
      obtain ⟨hyG, hyb⟩ := mem_filter.mp hy
      obtain ⟨hyP, hlG'⟩ := mem_filter.mp hyG
      exact mem_filter.mpr
        ⟨mem_filter.mpr ⟨hyP, hyb.trans hxb.symm⟩, hGT y hyP hlG'⟩
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans (hgood x hxP l hlG).le
  · rw [not_nonempty_iff_eq_empty.mp hB]
    simpa only [card_empty, Nat.cast_zero] using hL

/-- A ball of arbitrary radius meets the expected number of grid cells. -/
theorem ball_card_le_of_cell_cap_general {h r M : ℝ}
    (hh : 0 < h) (hr : 0 ≤ r) (hM : 0 ≤ M) (Q : Finset Plane)
    (hcap : ∀ b : ℤ × ℤ, ((Q.filter (fun x => grid h x = b)).card : ℝ) ≤ M)
    (z : Plane) :
    ((Q.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ (2 * r / h + 2) ^ 2 * M := by
  classical
  let B := Q.filter (fun x => dist x z ≤ r)
  have hcard : (B.card : ℝ) ≤ M * (B.image (grid h)).card := by
    apply Submission.Obl.br3_isotropic_uniform_rate_gap.card_le_fiber_bound
    intro b _
    exact (Nat.cast_le.mpr (card_le_card
      (filter_subset_filter _ (filter_subset _ _)))).trans (hcap b)
  have hgrid : ((B.image (grid h)).card : ℝ) ≤ (2 * r / h + 2) ^ 2 :=
    Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale.gridCell_ball_card
      Q z hh hr
  exact hcard.trans ((mul_le_mul_of_nonneg_left hgrid hM).trans_eq (mul_comm _ _))

/-- A sharp sharing bound at every cell hit by a retained line gives an
upper bound on its actual retained reverse fibre in every small ball. -/
theorem reverse_ball_of_sharp_cells {h r L : ℝ}
    (hh : 0 < h) (hrh : r ≤ h) (hL : 0 ≤ L)
    (P : Finset Plane) (T G : Plane → Finset Plane)
    (hGT : ∀ x ∈ P, G x ⊆ T x)
    (hgood : ∀ x ∈ P, ∀ l ∈ G x,
      (((P.filter (fun y => grid h y = grid h x)).filter
        (fun y => l ∈ T y)).card : ℝ) < L)
    (l z : Plane) :
    (((P.filter (fun x => l ∈ G x)).filter (fun x => dist x z ≤ r)).card : ℝ) ≤ 9 * L :=
  ball_card_le_of_cell_cap hh hrh hL (P.filter (fun x => l ∈ G x))
    (reverse_cell_cap hL P T G hGT hgood l) z

/-- The same reverse population estimate with a general ball-to-cell ratio. -/
theorem reverse_ball_of_sharp_cells_general {h r L : ℝ}
    (hh : 0 < h) (hr : 0 ≤ r) (hL : 0 ≤ L)
    (P : Finset Plane) (T G : Plane → Finset Plane)
    (hGT : ∀ x ∈ P, G x ⊆ T x)
    (hgood : ∀ x ∈ P, ∀ l ∈ G x,
      (((P.filter (fun y => grid h y = grid h x)).filter
        (fun y => l ∈ T y)).card : ℝ) < L)
    (l z : Plane) :
    (((P.filter (fun x => l ∈ G x)).filter (fun x => dist x z ≤ r)).card : ℝ) ≤
      (2 * r / h + 2) ^ 2 * L :=
  ball_card_le_of_cell_cap_general hh hr hL (P.filter (fun x => l ∈ G x))
    (reverse_cell_cap hL P T G hGT hgood l) z

end Pruning

end Submission.Obl.br3_rw_sharp_joint_reverse_pruning
