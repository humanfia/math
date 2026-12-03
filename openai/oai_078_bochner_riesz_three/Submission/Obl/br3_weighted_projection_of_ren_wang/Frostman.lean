import Mathlib
import Submission.Obl.br3_weighted_projection_of_ren_wang.Cells

namespace Submission.Obl.br3_weighted_projection_of_ren_wang

open Finset

/-- The normalization of a probability population supplies its Frostman
bound at radii larger than one as well. -/
theorem frostman_extend {X E : Type*} [PseudoMetricSpace E]
    (S : Finset X) (loc : X → E) (w : X → ℝ) {ρ η d : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : 0 ≤ η) (hd : 0 ≤ d)
    (hw : ∀ x ∈ S, 0 ≤ w x) (hw1 : ∑ x ∈ S, w x ≤ 1)
    (hF : ∀ z r, ρ ≤ r → r ≤ 1 →
      ∑ x ∈ S.filter (fun x => dist (loc x) z ≤ r), w x ≤ ρ ^ (-η) * r ^ d)
    (z : E) (r : ℝ) (hr : ρ ≤ r) :
    ∑ x ∈ S.filter (fun x => dist (loc x) z ≤ r), w x ≤ ρ ^ (-η) * r ^ d := by
  classical
  by_cases hr1 : r ≤ 1
  · exact hF z r hr hr1
  · have hρpow : 1 ≤ ρ ^ (-η) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1 (by linarith)
    have hrpow : 1 ≤ r ^ d := Real.one_le_rpow (le_of_not_ge hr1) hd
    calc
      _ ≤ ∑ x ∈ S, w x := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun x hx _ => hw x hx)
      _ ≤ 1 := hw1
      _ ≤ ρ ^ (-η) * r ^ d := one_le_mul_of_one_le_of_one_le hρpow hrpow

/-- Aggregating a cell of diameter at most `2ρ` changes the Frostman
constant by at most nine in dimensions at most two. -/
theorem cell_frostman {X I E : Type*} [DecidableEq I] [PseudoMetricSpace E]
    (S P : Finset X) (cell : X → I) (loc : X → E) (w : X → ℝ)
    {ρ η d : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : 0 ≤ η)
    (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (hw : ∀ x ∈ S, 0 ≤ w x) (hw1 : ∑ x ∈ S, w x ≤ 1)
    (hinj : Set.InjOn cell (P : Set X))
    (hclose : ∀ x ∈ S, ∀ y ∈ P, cell x = cell y → dist (loc x) (loc y) ≤ 2 * ρ)
    (hF : ∀ z r, ρ ≤ r → r ≤ 1 →
      ∑ x ∈ S.filter (fun x => dist (loc x) z ≤ r), w x ≤ ρ ^ (-η) * r ^ d)
    (z : E) (r : ℝ) (hr : ρ ≤ r) :
    ∑ x ∈ P.filter (fun x => dist (loc x) z ≤ r), cellWeight S cell w x ≤
      9 * ρ ^ (-η) * r ^ d := by
  classical
  have hr0 : 0 ≤ r := hρ.le.trans hr
  have hpow3 : (3 : ℝ) ^ d ≤ 9 := by
    calc
      (3 : ℝ) ^ d ≤ (3 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hd2
      _ = 9 := by norm_num
  calc
    _ ≤ ∑ x ∈ S.filter (fun x => dist (loc x) z ≤ r + 2 * ρ), w x :=
      sum_cellWeight_ball_le S P cell loc w hinj hw z hclose
    _ ≤ ρ ^ (-η) * (r + 2 * ρ) ^ d :=
      frostman_extend S loc w hρ hρ1 hη hd hw hw1 hF z _ (by linarith)
    _ ≤ ρ ^ (-η) * (3 * r) ^ d :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith) hd)
        (Real.rpow_nonneg hρ.le _)
    _ = ρ ^ (-η) * ((3 : ℝ) ^ d * r ^ d) := by rw [Real.mul_rpow (by norm_num) hr0]
    _ ≤ ρ ^ (-η) * (9 * r ^ d) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow3 (Real.rpow_nonneg hr0 _))
        (Real.rpow_nonneg hρ.le _)
    _ = _ := by ring

end Submission.Obl.br3_weighted_projection_of_ren_wang
