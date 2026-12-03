/-
Adapted from this LOT tree, obligation o146, branch x0662, commit 3c39980.
Source: Submission/Obl/br3_rw_fibre_prefix_excess_gain/BlockCells.lean.
The source and its existing attribution comments are retained, with the local
module and namespace changed for o203.
-/
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.GridInterface
import Submission.Obl.br3_isotropic_uniform_rate_gap.StepOne

namespace Submission.Obl.br3_rw_sharp_joint_reverse_pruning

open Finset
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh)

namespace Pruning

/-- The centre of an actual square grid cell. -/
noncomputable def squareCenter (w : ℝ) (c : ℤ × ℤ) : Plane :=
  WithLp.toLp 2 ![w * ((c.1 : ℝ) + 1 / 2), w * ((c.2 : ℝ) + 1 / 2)]

/-- Point-cell coordinates for the localized incidence chart. -/
theorem squareCenter_near {w : ℝ} (hw : 0 < w) (x : Plane) :
    |x 0 - squareCenter w (grid w x) 0| ≤ w / 2 ∧
      |x 1 - squareCenter w (grid w x) 1| ≤ w / 2 := by
  have h0 := Submission.Obl.br3_isotropic_uniform_rate_gap.StepOne.abs_sub_center_le hw (x 0)
  have h1 := Submission.Obl.br3_isotropic_uniform_rate_gap.StepOne.abs_sub_center_le hw (x 1)
  exact ⟨h0, h1⟩

theorem squareCenter_geometry {w : ℝ} (hw : 0 < w) (hw4 : w ≤ 1 / 4)
    {x : Plane} (hx : |x 0| ≤ 1) :
    |squareCenter w (grid w x) 0| ≤ 2 ∧
      |x 0 - squareCenter w (grid w x) 0| ≤ w / 2 ∧
      |x 1 - squareCenter w (grid w x) 1| ≤ w / 2 := by
  have hnear := squareCenter_near hw x
  refine ⟨?_, hnear⟩
  have htri' := abs_add_le (squareCenter w (grid w x) 0 - x 0) (x 0)
  simp only [sub_add_cancel, abs_sub_comm (squareCenter w (grid w x) 0) (x 0)] at htri'
  linarith

/-- An occupied-count cap gives a lower population in every uniform cell.
The exact product identity comes from the accepted profile library. -/
theorem uniform_cell_lower_of_count {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (P : Finset X) (label : X → Y)
    (hreg : ∀ x ∈ P, ∀ y ∈ P,
      (P.filter (fun z => label z = label x)).card =
        (P.filter (fun z => label z = label y)).card)
    {a : ℝ} (hcap : a * ((P.image label).card : ℝ) ≤ 1)
    {x : X} (hx : x ∈ P) :
    a * (P.card : ℝ) ≤ ((P.filter (fun z => label z = label x)).card : ℝ) := by
  have heq := Submission.Obl.br3_rw_multiscale_of_expansion.card_eq_cells_mul_population
    P label x hx (fun y hy => hreg y hy x hx)
  have heq' : (P.card : ℝ) = ((P.image label).card : ℝ) *
      (P.filter (fun z => label z = label x)).card := by exact_mod_cast heq
  rw [heq']
  have hmul := mul_le_mul_of_nonneg_right hcap
    (Nat.cast_nonneg (P.filter (fun z => label z = label x)).card :
      (0 : ℝ) ≤ (P.filter (fun z => label z = label x)).card)
  simpa only [one_mul, mul_assoc] using hmul

/-- The frozen point-prefix allowance supplies the lower cell mass used
by the localized chart, with the allowance retained explicitly. -/
theorem point_cell_lower_of_prefix {ρ θ d : ℝ} (hρ : 0 < ρ) (N k : ℕ)
    (P : Finset Plane)
    (hreg : ∀ x ∈ P, ∀ y ∈ P,
      (P.filter (fun z => grid (mesh N k) z = grid (mesh N k) x)).card =
        (P.filter (fun z => grid (mesh N k) z = grid (mesh N k) y)).card)
    (hprefix : ((P.image (grid (mesh N k))).card : ℝ) ≤
      ρ ^ (-θ) * (mesh N k) ^ (-d))
    {x : Plane} (hx : x ∈ P) :
    ρ ^ θ * (mesh N k) ^ d * P.card ≤
      ((P.filter (fun z => grid (mesh N k) z = grid (mesh N k) x)).card : ℝ) := by
  have hh : 0 < mesh N k := Submission.Obl.br3_rw_multiscale_of_expansion.mesh_pos N k
  apply uniform_cell_lower_of_count P (grid (mesh N k)) hreg (x := x) ?_ hx
  calc
    _ ≤ (ρ ^ θ * (mesh N k) ^ d) * (ρ ^ (-θ) * (mesh N k) ^ (-d)) :=
      mul_le_mul_of_nonneg_left hprefix (by positivity)
    _ = 1 := by
      calc
        _ = (ρ ^ θ * ρ ^ (-θ)) * ((mesh N k) ^ d * (mesh N k) ^ (-d)) := by ring
        _ = _ := by rw [← Real.rpow_add hρ, ← Real.rpow_add hh]; simp

end Pruning

end Submission.Obl.br3_rw_sharp_joint_reverse_pruning
