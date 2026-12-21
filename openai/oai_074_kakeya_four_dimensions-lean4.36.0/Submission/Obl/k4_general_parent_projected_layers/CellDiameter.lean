import Submission.Obl.k4_general_parent_projected_layers.Caps
import Submission.Obl.k4_plank_projected_multiplicity.DirectionPacking

namespace Submission.Obl.k4_general_parent_projected_layers

open Set MeasureTheory
open Submission.Lib.K4MovingMeshBoxes
open Submission.Obl.k4_plank_projected_multiplicity (abs_sub_le_mesh_of_floor_eq)

/-- A scalar cell in a fixed coefficient group has small original base diameter.
Its size is independent of the hidden trajectory coefficients. -/
theorem group_cell_base_diameter {b b' : Fin 6 → ℝ}
    {sigma chi g L t t' : ℝ} {tag gamma : Fin 2 → ℤ}
    (hs : 0 < sigma) (hc : 0 < chi) (hg : 0 < g) (hg1 : g ≤ 1)
    (hcs : chi ≤ sigma) (hL : 1 ≤ L)
    (hz : |(tag 0 : ℝ) * chi| ≤ L) (hy : |(gamma 1 : ℝ) * g| ≤ L)
    (hb : group b chi g tag gamma) (hb' : group b' chi g tag gamma)
    (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (hcell : projectedCell sigma g ((gamma 0 : ℝ) * g) ((gamma 1 : ℝ) * g) b t =
      projectedCell sigma g ((gamma 0 : ℝ) * g) ((gamma 1 : ℝ) * g) b' t') :
    ∀ i, |basePoint b t i - basePoint b' t' i| ≤ 5 * L * sigma := by
  have hL0 : 0 ≤ L := by linarith
  have htime : |t - t'| ≤ sigma := abs_sub_le_mesh_of_floor_eq hs (congrFun hcell 0)
  let y := (b 1 + t * b 4 - (gamma 0 : ℝ) * g - t * ((gamma 1 : ℝ) * g)) / g
  let y' := (b' 1 + t' * b' 4 - (gamma 0 : ℝ) * g - t' * ((gamma 1 : ℝ) * g)) / g
  have hycell : |y - y'| ≤ sigma := abs_sub_le_mesh_of_floor_eq hs (congrFun hcell 1)
  have hmajor (v : Fin 6 → ℝ) (s : ℝ) (hs' : s ∈ Icc (0 : ℝ) 1)
      (hv : group v chi g tag gamma) :
      |v 0 + s * v 3 - ((tag 1 : ℝ) * chi + s * ((tag 0 : ℝ) * chi))| ≤ 2 * chi := by
    have H := projectedCell_mem_movingBox hs hg hc.le v
      (projectedCell sigma g ((gamma 0 : ℝ) * g) ((gamma 1 : ℝ) * g) v s)
      hs' (group_major hc hv) rfl
    exact H.2 0
  have hY : |b 1 + t * b 4 - (b' 1 + t' * b' 4)| ≤ (1 + L) * sigma := by
    have heq : b 1 + t * b 4 - (b' 1 + t' * b' 4) =
        g * (y - y') + ((gamma 1 : ℝ) * g) * (t - t') := by dsimp [y, y']; field_simp; ring
    rw [heq]
    calc
      _ ≤ |g * (y - y')| + |((gamma 1 : ℝ) * g) * (t - t')| := abs_add_le _ _
      _ ≤ g * sigma + L * sigma := by
        rw [abs_mul, abs_mul, abs_of_pos hg]
        exact add_le_add (mul_le_mul_of_nonneg_left hycell hg.le)
          (mul_le_mul hy htime (abs_nonneg _) hL0)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hg1 hs.le]
  have hZ : |b 0 + t * b 3 - (b' 0 + t' * b' 3)| ≤ 4 * chi + L * sigma := by
    have heq : b 0 + t * b 3 - (b' 0 + t' * b' 3) =
        (b 0 + t * b 3 - ((tag 1 : ℝ) * chi + t * ((tag 0 : ℝ) * chi))) +
        ((tag 0 : ℝ) * chi) * (t - t') -
        (b' 0 + t' * b' 3 - ((tag 1 : ℝ) * chi + t' * ((tag 0 : ℝ) * chi))) := by ring
    rw [heq]
    calc
      _ ≤ |b 0 + t * b 3 - ((tag 1 : ℝ) * chi + t * ((tag 0 : ℝ) * chi))| +
          |((tag 0 : ℝ) * chi) * (t - t')| +
          |b' 0 + t' * b' 3 - ((tag 1 : ℝ) * chi + t' * ((tag 0 : ℝ) * chi))| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ 2 * chi + L * sigma + 2 * chi := by
        rw [abs_mul]
        exact add_le_add (add_le_add (hmajor b t ht hb)
          (mul_le_mul hz htime (abs_nonneg _) hL0)) (hmajor b' t' ht' hb')
      _ = _ := by ring
  have hLs := mul_le_mul_of_nonneg_right hL hs.le
  intro i
  fin_cases i
  · change |t - t'| ≤ 5 * L * sigma
    nlinarith
  · change |b 0 + t * b 3 - (b' 0 + t' * b' 3)| ≤ 5 * L * sigma
    nlinarith
  · change |b 1 + t * b 4 - (b' 1 + t' * b' 4)| ≤ 5 * L * sigma
    nlinarith

end Submission.Obl.k4_general_parent_projected_layers
