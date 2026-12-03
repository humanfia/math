/-
Adapted from this LOT tree, o164, integrated origin/x0774 commit 6b0cf09c5e847b2040d26728e5280abfa0753319.
Source: Submission/Obl/br3_rw_uncapped_point_window_transfer/MI/Bridge.lean.
This includes x0608's strict-interior proof and the peer helpers it imports.
Existing attribution comments are retained; only the local module and namespace
prefixes are changed for o207.
-/
import Mathlib
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.Window
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.Incidence

/-!
# From the incidence law to the window configurations

For a window from level `a` to level `b ≥ a`, the window term of the multiscale
chain is the conditional information of the window line label given the
level-`b` cell, conditionally on the level-`a` cell. Under exact point
regularity at level `b`, its pointwise logarithmic ratio at an incidence `(x, l)`
is `wν y L / νbar L`, where `y` is the window point of `x` and `L` the window line
of `l`, both in the window configuration of the level-`a` cell of `x`.

This file proves the cell invariance of the window data and the exact fibre
counts of the four labels.
-/

namespace Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI

open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_regularize (blockGrid blockGrid_div)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh cell windowPoint)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.PointWindow
  (pointChart pencilChart pointOrigin windowCorner windowCorner_apply)
open scoped Classical

section CellInvariance

variable {N a b : ℕ} {P : Finset Plane} {T : Plane → Finset Plane} {m : ℕ} {x x₀ : Plane}

theorem pointOrigin_congr (h : blockGrid N a x = blockGrid N a x₀) :
    pointOrigin N a x = pointOrigin N a x₀ := by
  unfold pointOrigin
  rw [h]

theorem windowCorner_congr (h : blockGrid N a x = blockGrid N a x₀) (z : Plane) :
    windowCorner N a b x z = windowCorner N a b x₀ z := by
  unfold windowCorner windowPoint
  rw [h]

theorem wline_congr (h : blockGrid N a x = blockGrid N a x₀) :
    wline N a b x = wline N a b x₀ := by
  funext l
  unfold wline
  rw [pointOrigin_congr h]

theorem cell_congr (h : blockGrid N a x = blockGrid N a x₀) :
    cell P (blockGrid N a) x = cell P (blockGrid N a) x₀ := by
  unfold Submission.Obl.br3_rw_multiscale_of_expansion.cell
  rw [h]

theorem wY_congr (h : blockGrid N a x = blockGrid N a x₀) :
    wY N a b P x = wY N a b P x₀ := by
  unfold wY
  rw [cell_congr h]
  apply Finset.image_congr
  intro z _
  exact windowCorner_congr h z

theorem wfib_congr (h : blockGrid N a x = blockGrid N a x₀) (y : Plane) :
    wfib N a b P x y = wfib N a b P x₀ y := by
  unfold wfib
  rw [cell_congr h]
  apply Finset.filter_congr
  intro z _
  rw [windowCorner_congr h z]

theorem wSp_congr (h : blockGrid N a x = blockGrid N a x₀) (y : Plane) :
    wSp N a b P T x y = wSp N a b P T x₀ y := by
  unfold wSp
  rw [wfib_congr h, wline_congr h]

theorem wν_congr (h : blockGrid N a x = blockGrid N a x₀) (y L : Plane) :
    wν N a b P T m x y L = wν N a b P T m x₀ y L := by
  unfold wν
  rw [wfib_congr h, wline_congr h]

end CellInvariance

section Nesting

/-- A finer grid cell determines the coarser one. -/
theorem blockGrid_coarse_of_fine {N a b : ℕ} (hab : a ≤ b) {x z : Plane}
    (h : blockGrid N b x = blockGrid N b z) : blockGrid N a x = blockGrid N a z := by
  funext i
  rw [← blockGrid_div N a b hab x i, ← blockGrid_div N a b hab z i, h]

/-- The subcell fibre of the window point of `x₀` is the level-`b` cell of `x₀`. -/
theorem wfib_self {N a b : ℕ} (hab : a ≤ b) (P : Finset Plane) (x₀ : Plane) :
    wfib N a b P x₀ (windowCorner N a b x₀ x₀) = cell P (blockGrid N b) x₀ := by
  ext z
  simp only [wfib, Submission.Obl.br3_rw_multiscale_of_expansion.cell, Finset.mem_filter,
    windowCorner_eq_iff]
  constructor
  · rintro ⟨⟨hz, _⟩, hb⟩
    exact ⟨hz, hb⟩
  · rintro ⟨hz, hb⟩
    exact ⟨⟨hz, blockGrid_coarse_of_fine hab hb⟩, hb⟩

/-- The window point of any point of the parent cell names its subcell. -/
theorem wfib_of_mem {N a b : ℕ} (hab : a ≤ b) {P : Finset Plane} {x₀ x : Plane}
    (hx : blockGrid N a x = blockGrid N a x₀) :
    wfib N a b P x₀ (windowCorner N a b x₀ x) = cell P (blockGrid N b) x := by
  rw [← wfib_congr hx, ← windowCorner_congr hx x]
  exact wfib_self hab P x

end Nesting

section Counts

variable {N a b : ℕ} {P : Finset Plane} {T : Plane → Finset Plane} {m : ℕ}

/-- Incidences in the level-`a` cell of `x₀`. -/
theorem card_inc_cell (hT : ∀ x ∈ P, (T x).card = m) (x₀ : Plane) :
    ((incPairs P T).filter (fun q => blockGrid N a q.1 = blockGrid N a x₀)).card =
      (cell P (blockGrid N a) x₀).card * m := by
  rw [card_filter_incPairs]
  rw [← Finset.sum_filter_add_sum_filter_not P (fun x => blockGrid N a x = blockGrid N a x₀)]
  have h1 : ∑ x ∈ P.filter (fun x => blockGrid N a x = blockGrid N a x₀),
      ((T x).filter (fun l => blockGrid N a (x, l).1 = blockGrid N a x₀)).card =
      ∑ x ∈ P.filter (fun x => blockGrid N a x = blockGrid N a x₀), m := by
    apply Finset.sum_congr rfl
    intro x hx
    obtain ⟨hxP, hxc⟩ := Finset.mem_filter.mp hx
    rw [Finset.filter_true_of_mem (fun l _ => hxc), hT x hxP]
  have h2 : ∑ x ∈ P.filter (fun x => ¬ blockGrid N a x = blockGrid N a x₀),
      ((T x).filter (fun l => blockGrid N a (x, l).1 = blockGrid N a x₀)).card = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    obtain ⟨_, hxc⟩ := Finset.mem_filter.mp hx
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro l _
    exact hxc
  rw [h1, h2, Finset.sum_const, smul_eq_mul, add_zero]
  rfl

/-- Incidences of the cell of `x₀` whose window line is `L`. -/
theorem card_inc_cell_line (x₀ L : Plane) :
    ((incPairs P T).filter (fun q => blockGrid N a q.1 = blockGrid N a x₀ ∧
        wline N a b q.1 q.2 = L)).card =
      ∑ x ∈ cell P (blockGrid N a) x₀, ((T x).filter (fun l => wline N a b x₀ l = L)).card := by
  rw [card_filter_incPairs]
  rw [← Finset.sum_filter_add_sum_filter_not P (fun x => blockGrid N a x = blockGrid N a x₀)]
  have h2 : ∑ x ∈ P.filter (fun x => ¬ blockGrid N a x = blockGrid N a x₀),
      ((T x).filter (fun l => blockGrid N a (x, l).1 = blockGrid N a x₀ ∧
        wline N a b (x, l).1 (x, l).2 = L)).card = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    obtain ⟨_, hxc⟩ := Finset.mem_filter.mp hx
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro l _ h
    exact hxc h.1
  rw [h2, add_zero]
  apply Finset.sum_congr rfl
  intro x hx
  obtain ⟨_, hxc⟩ := Finset.mem_filter.mp hx
  congr 1
  apply Finset.filter_congr
  intro l _
  simp only [hxc, true_and, wline_congr hxc]

/-- Incidences in the level-`b` cell of `x₀`. -/
theorem card_inc_subcell (hT : ∀ x ∈ P, (T x).card = m) (x₀ : Plane) :
    ((incPairs P T).filter (fun q => blockGrid N b q.1 = blockGrid N b x₀)).card =
      (cell P (blockGrid N b) x₀).card * m :=
  card_inc_cell (a := b) hT x₀

/-- Incidences of the subcell of `x₀` whose window line is `L`. -/
theorem card_inc_subcell_line (hab : a ≤ b) (x₀ L : Plane) :
    ((incPairs P T).filter (fun q => blockGrid N b q.1 = blockGrid N b x₀ ∧
        wline N a b q.1 q.2 = L)).card =
      ∑ x ∈ cell P (blockGrid N b) x₀, ((T x).filter (fun l => wline N a b x₀ l = L)).card := by
  rw [card_filter_incPairs]
  rw [← Finset.sum_filter_add_sum_filter_not P (fun x => blockGrid N b x = blockGrid N b x₀)]
  have h2 : ∑ x ∈ P.filter (fun x => ¬ blockGrid N b x = blockGrid N b x₀),
      ((T x).filter (fun l => blockGrid N b (x, l).1 = blockGrid N b x₀ ∧
        wline N a b (x, l).1 (x, l).2 = L)).card = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    obtain ⟨_, hxc⟩ := Finset.mem_filter.mp hx
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro l _ h
    exact hxc h.1
  rw [h2, add_zero]
  apply Finset.sum_congr rfl
  intro x hx
  obtain ⟨_, hxc⟩ := Finset.mem_filter.mp hx
  congr 1
  apply Finset.filter_congr
  intro l _
  simp only [hxc, true_and, wline_congr (blockGrid_coarse_of_fine hab hxc)]

end Counts

end Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI
