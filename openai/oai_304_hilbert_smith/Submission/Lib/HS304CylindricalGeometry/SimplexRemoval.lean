-- Adapted from: here:o223
-- Shared geometry helpers by sessions x0803, x0870, x0961, x1010 and x1009.
-- Namespace and local module imports changed for the independent library.
import Submission.Lib.HS304SimplicialLocalProducts.SimplexCombinations

set_option autoImplicit false

namespace Submission.Lib.HS304CylindricalGeometry

open Convexity
open Submission.Lib.HS304SimplicialLocalProducts
open Submission.Lib.HS304SimplicialLocalProducts.FibreNerve

noncomputable section

namespace SimplexRemoval

variable {I : Type} [Fintype I] [DecidableEq I]

theorem sum_sub_single (w : StdSimplex ℝ I) (s : I) :
    (∑ a, (w.weights a - if a = s then w.weights s else 0)) = 1 - w.weights s := by
  rw [Finset.sum_sub_distrib, w.total_of_fintype]
  simp

theorem eq_single_of_weight_one (w : StdSimplex ℝ I) (s : I)
    (hs : w.weights s = 1) : w = StdSimplex.single s := by
  have hnonneg (a : I) : 0 ≤ w.weights a - if a = s then w.weights s else 0 := by
    by_cases ha : a = s
    · simp [ha]
    · simp only [ha, ite_false, sub_zero]
      exact w.weights_nonneg a
  have hzero : ∑ a, (w.weights a - if a = s then w.weights s else 0) = 0 := by
    rw [sum_sub_single, hs, sub_self]
  have heach := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hnonneg a)).mp hzero
  apply StdSimplex.ext
  ext a
  by_cases ha : a = s
  · subst a
    simp [hs]
  · have hh := heach a (Finset.mem_univ a)
    simpa [ha, Ne.symm ha] using hh

/-- Delete one vertex and normalize the remaining probability weights. -/
def remove (w : StdSimplex ℝ I) (s : I) (hs : w.weights s < 1) : StdSimplex ℝ I where
  weights := Finsupp.equivFunOnFinite.symm (fun a =>
    (w.weights a - if a = s then w.weights s else 0) / (1 - w.weights s))
  nonneg a := by
    apply div_nonneg _ (sub_pos.mpr hs).le
    by_cases ha : a = s
    · simp [ha]
    · simpa only [ha, ite_false, sub_zero] using w.weights_nonneg a
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    rw [← Finset.sum_div, sum_sub_single]
    exact div_self (sub_pos.mpr hs).ne'

theorem remove_weights (w : StdSimplex ℝ I) (s : I) (hs : w.weights s < 1) (a : I) :
    (remove w s hs).weights a =
      (w.weights a - if a = s then w.weights s else 0) / (1 - w.weights s) := rfl

theorem remove_support (w : StdSimplex ℝ I) (s : I) (hs : w.weights s < 1) :
    (remove w s hs).weights.support = w.weights.support.erase s := by
  ext a
  by_cases ha : a = s
  · subst a
    simp [Finsupp.mem_support_iff, remove_weights]
  · simp [Finsupp.mem_support_iff, remove_weights, ha, (sub_pos.mpr hs).ne']

theorem blend_remove (w : StdSimplex ℝ I) (s : I) (hs : w.weights s < 1) :
    blend (remove w s hs) (StdSimplex.single s) (w.weights s)
      (w.weights_nonneg s) (w.weights_apply_le_one s) = w := by
  apply StdSimplex.ext
  ext a
  by_cases ha : a = s
  · subst a
    simp [blend_weights, remove_weights]
  · simp only [blend_weights, remove_weights, ha, ite_false, sub_zero,
      StdSimplex.weights_single, Finsupp.single_apply, Ne.symm ha,
      mul_zero, add_zero]
    exact mul_div_cancel₀ (w.weights a) (sub_pos.mpr hs).ne'

omit [DecidableEq I] in
/-- Fixed finite convex combinations commute with affine blending. -/
theorem weightedSum_blend {J : Type} [Fintype J] [DecidableEq J]
    (x y : StdSimplex ℝ I) (c : I → StdSimplex ℝ J)
    (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    weightedSum (blend x y t ht₀ ht₁) c =
      blend (weightedSum x c) (weightedSum y c) t ht₀ ht₁ := by
  apply StdSimplex.ext
  ext j
  simp only [weightedSum_weights, blend_weights]
  simp_rw [add_mul, mul_assoc]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

theorem weightedSum_remove {J : Type} [Fintype J] [DecidableEq J]
    (w : StdSimplex ℝ I) (s : I) (hs : w.weights s < 1)
    (c : I → StdSimplex ℝ J) (j : J) :
    (weightedSum (remove w s hs) c).weights j =
      ((weightedSum w c).weights j - w.weights s * (c s).weights j) /
        (1 - w.weights s) := by
  simp only [weightedSum_weights, remove_weights, div_mul_eq_mul_div, sub_mul]
  rw [← Finset.sum_div, Finset.sum_sub_distrib]
  congr 1
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end SimplexRemoval

end

end Submission.Lib.HS304CylindricalGeometry
