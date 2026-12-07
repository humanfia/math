/-
Adapted from this LOT tree, obligation o146, branch x0662, commit 3c39980.
Source: Submission/Obl/br3_rw_fibre_prefix_excess_gain/GridIncidences.lean.
The source and its existing attribution comments are retained, with the local
module and namespace changed for o203.
-/
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.GridRepresentatives
import Submission.Lib.BR3HighLow

/-!
# Assigned incidences survive actual line-cell representatives

Only the points receive population weights. Per-pencil separation controls
the loss on the line side, without any global separation assumption for
the union. The low count returns to actual original points and lines.
-/

namespace Submission.Obl.br3_rw_sharp_joint_reverse_pruning

open Finset
open scoped BigOperators
open Submission.Lib.BR3Incidence (residual)
open Submission.Lib.BR3HighLow (weightedCount incidenceCount)

theorem residual_point_change {δ : ℝ} {x y l : Plane} (hl : |l 0| ≤ 1)
    (h₀ : |x 0 - y 0| ≤ δ) (h₁ : |x 1 - y 1| ≤ δ) :
    |residual x l - residual y l| ≤ 2 * δ := by
  have hm : |l 0 * (x 0 - y 0)| ≤ δ := by
    rw [abs_mul]
    exact (mul_le_mul hl h₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).trans_eq
      (by ring)
  have heq : residual x l - residual y l = (x 1 - y 1) - l 0 * (x 0 - y 0) := by
    unfold Submission.Lib.BR3Incidence.residual
    ring
  rw [heq]
  exact (abs_sub _ _).trans (by linarith)

theorem residual_line_change {δ : ℝ} {x l l' : Plane} (hx : |x 0| ≤ 1)
    (h₀ : |l 0 - l' 0| ≤ δ) (h₁ : |l 1 - l' 1| ≤ δ) :
    |residual x l - residual x l'| ≤ 2 * δ := by
  have hm : |(l 0 - l' 0) * x 0| ≤ δ := by
    rw [abs_mul]
    exact (mul_le_mul h₀ hx (abs_nonneg _) (by linarith [abs_nonneg (l 0 - l' 0)] :
      0 ≤ δ)).trans_eq (by ring)
  have heq : residual x l - residual x l' = -((l 0 - l' 0) * x 0) - (l 1 - l' 1) := by
    unfold Submission.Lib.BR3Incidence.residual
    ring
  rw [heq]
  have h := abs_sub (-((l 0 - l' 0) * x 0)) (l 1 - l' 1)
  rw [abs_neg] at h
  exact h.trans (by linarith)

/-- Rounding both endpoints of an assigned incidence costs four fine meshes. -/
theorem gridRep_incident {δ : ℝ} (hδ : 0 < δ) {S U : Finset Plane}
    (hSbox : ∀ x ∈ S, |x 0| ≤ 1 ∧ |x 1| ≤ 1)
    (hUbox : ∀ l ∈ U, |l 0| ≤ 1 ∧ |l 1| ≤ 1)
    {x l : Plane} (hx : x ∈ S) (hl : l ∈ U) (hinc : |residual x l| ≤ δ) :
    |residual (gridRep S δ x) (gridRep U δ l)| ≤ 5 * δ := by
  have hp := Submission.Obl.br3_rw_critical_endpoint.Boot.coord_close_of_cell_eq hδ
    (gridRep_spec hx).2
  have hq := Submission.Obl.br3_rw_critical_endpoint.Boot.coord_close_of_cell_eq hδ
    (gridRep_spec hl).2
  have hpoint := residual_point_change (hUbox l hl).1 hp.1.le hp.2.le
  have hline := residual_line_change (hSbox (gridRep S δ x) (gridRep_spec (δ := δ) hx).1).1 hq.1.le hq.2.le
  have hsum := abs_sub_le (residual (gridRep S δ x) (gridRep U δ l))
    (residual (gridRep S δ x) l) (residual x l)
  have hfinal := abs_sub_le (residual (gridRep S δ x) (gridRep U δ l)) (residual x l) 0
  simp only [sub_zero] at hfinal
  linarith

/-- Point population weights exactly reconstruct row sums evaluated at the
point representative. Line representatives remain unweighted. -/
theorem weightedCount_gridMass (r δ : ℝ) (S L : Finset Plane) :
    weightedCount r (gridReps S δ) L (fun x => (gridMass S δ x : ℝ)) (fun _ => 1) =
      ∑ x ∈ S, ((L.filter (fun l => |residual (gridRep S δ x) l| ≤ r)).card : ℝ) := by
  classical
  have hrow (x : Plane) :
      (∑ l ∈ L, if |residual x l| ≤ r then (gridMass S δ x : ℝ) else 0) =
        (gridMass S δ x : ℝ) * ((L.filter (fun l => |residual x l| ≤ r)).card : ℝ) := by
    calc
      _ = ∑ l ∈ L, (gridMass S δ x : ℝ) *
          (if |residual x l| ≤ r then (1 : ℝ) else 0) := by
        simp only [mul_ite, mul_one, mul_zero]
      _ = (gridMass S δ x : ℝ) *
          (∑ l ∈ L, if |residual x l| ≤ r then (1 : ℝ) else 0) := (mul_sum _ _ _).symm
      _ = _ := by rw [sum_boole]
  change (∑ x ∈ gridReps S δ, ∑ l ∈ L,
    if |residual x l| ≤ r then (gridMass S δ x : ℝ) * 1 else 0) = _
  simp only [mul_one]
  simp_rw [hrow]
  exact sum_gridReps_mass S δ _

/-- Assigned incidence mass is retained up to the fixed packing loss on
each individual pencil. No weight from the global line union appears. -/
theorem assigned_le_weighted_gridCount {δ : ℝ} (hδ : 0 < δ)
    (S U : Finset Plane) (T : Plane → Finset Plane)
    (hSbox : ∀ x ∈ S, |x 0| ≤ 1 ∧ |x 1| ≤ 1)
    (hUbox : ∀ l ∈ U, |l 0| ≤ 1 ∧ |l 1| ≤ 1)
    (hTU : ∀ x ∈ S, T x ⊆ U)
    (hsep : ∀ x ∈ S, ∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → δ ≤ dist l l')
    (hinc : ∀ x ∈ S, ∀ l ∈ T x, |residual x l| ≤ δ) :
    (∑ x ∈ S, ((T x).card : ℝ)) ≤
      400 * weightedCount (5 * δ) (gridReps S δ) (gridReps U δ)
        (fun x => (gridMass S δ x : ℝ)) (fun _ => 1) := by
  classical
  rw [weightedCount_gridMass, mul_sum]
  apply sum_le_sum
  intro x hx
  have hcard := card_le_gridRep_image hδ (T x) U (hTU x hx) (hsep x hx)
  have hsub : (T x).image (gridRep U δ) ⊆
      (gridReps U δ).filter (fun l => |residual (gridRep S δ x) l| ≤ 5 * δ) := by
    intro r hr
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hr
    exact mem_filter.mpr ⟨mem_image_of_mem (gridRep U δ) (hTU x hx hl),
      gridRep_incident hδ hSbox hUbox hx (hTU x hx hl) (hinc x hx l hl)⟩
  exact hcard.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hsub))
    (by norm_num))

/-- The low incidence count pulls back to actual original points and actual
original lines; only the point representative introduces an error. -/
theorem weighted_gridCount_le_actual {δ r R : ℝ} (hδ : 0 < δ)
    (S U : Finset Plane) (L : Finset Plane) (hLU : L ⊆ U)
    (hUbox : ∀ l ∈ U, |l 0| ≤ 1 ∧ |l 1| ≤ 1) (hr : r + 2 * δ ≤ R) :
    weightedCount r (gridReps S δ) L (fun x => (gridMass S δ x : ℝ)) (fun _ => 1) ≤
      incidenceCount R S U := by
  classical
  rw [weightedCount_gridMass]
  apply sum_le_sum
  intro x hx
  apply Nat.cast_le.mpr
  apply card_le_card
  intro l hl
  obtain ⟨hlL, hinc⟩ := mem_filter.mp hl
  refine mem_filter.mpr ⟨hLU hlL, ?_⟩
  have hp := Submission.Obl.br3_rw_critical_endpoint.Boot.coord_close_of_cell_eq hδ
    (gridRep_spec hx).2
  have hpoint := residual_point_change (hUbox l (hLU hlL)).1 hp.1.le hp.2.le
  have h := abs_sub_le (residual x l) (residual (gridRep S δ x) l) 0
  rw [abs_sub_comm (residual x l) (residual (gridRep S δ x) l)] at h
  simp only [sub_zero] at h
  exact (h.trans (add_le_add hpoint hinc)).trans (by linarith)

end Submission.Obl.br3_rw_sharp_joint_reverse_pruning
