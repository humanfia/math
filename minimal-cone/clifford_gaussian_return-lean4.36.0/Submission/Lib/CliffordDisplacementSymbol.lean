import Submission.Lib.CliffordDisplacement

/-! # Spatial symbol of the displacement equation

Eliminate the time row and column in the ambient form, compute the quadratic
form and its ellipticity constant, and relate contraction with the symbol to
the level set projection in a chart.
-/

open CliffordGaussianReturn
open Submission.Lib.CliffordProfile Submission.Lib.CliffordJacobi
open Submission.Lib.CliffordCollarForm (I quad op gradSq)
open Submission.Lib.CliffordDisplacement
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordDisplacementSymbol

theorem none_left (v : X) (j : I) : symbol v none j = 0 := by cases j <;> rfl

theorem none_right (v : X) (j : I) : symbol v j none = 0 := by cases j <;> rfl

theorem spatial (v : X) (j k : Idx) : symbol v (some j) (some k) =
    (if j = k then 1 else 0) - v j * v k / (1 + dot v v) := rfl

theorem symmetry (v : X) (j k : I) : symbol v j k = symbol v k j := by
  cases j <;> cases k <;> try rfl
  rw [spatial, spatial]
  congr 1
  · simp only [eq_comm]
  ring

theorem operator_eq (i : Idx) (U F : Profile) (p : Point) :
    operator i U F p =
      (∑ j : Idx, ∑ k : Idx, symbol (slope i U p) (some j) (some k) * dxx F p j k) +
        2 * ds F p := by
  delta operator op
  simp only [Fintype.sum_option, none_left, none_right, zero_mul, Finset.sum_const_zero, zero_add]
  rfl

theorem contract (v : X) (A : Idx → Idx → ℝ) :
    (∑ j : Idx, ∑ k : Idx, symbol v (some j) (some k) * A j k) =
      (∑ j, A j j) - (∑ j, ∑ k, v j * v k * A j k) / (1 + dot v v) := by
  simp only [spatial, sub_mul, Finset.sum_sub_distrib, div_mul_eq_mul_div,
    ← Finset.sum_div, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem quad_eq (v : X) (u : I → ℝ) :
    quad (symbol v) u =
      let x : X := fun i => u (some i)
      dot x x - dot v x ^ 2 / (1 + dot v v) := by
  delta quad
  simp only [Fintype.sum_option, none_left, none_right, zero_mul, Finset.sum_const_zero, zero_add,
    mul_assoc]
  rw [contract v (fun j k => u (some j) * u (some k))]
  congr 2
  rw [sq, dot_def v]
  simp only [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

theorem quad_lower (v : X) (u : I → ℝ) :
    (let x : X := fun i => u (some i)
     dot x x / (1 + dot v v)) ≤ quad (symbol v) u := by
  let x : X := fun i => u (some i)
  have hpos : 0 < 1 + dot v v := by linarith [dot_nonneg v]
  have h : dot v x ^ 2 ≤ dot v v * dot x x := by
    simpa only [dot_def, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v x
  rw [quad_eq]
  change dot x x / _ ≤ dot x x - dot v x ^ 2 / _
  rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hpos]
  linarith

theorem positive (v : X) : (symbol v).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun u => ?_
  · ext i j
    rw [Matrix.conjTranspose_apply, star_trivial, symmetry]
  let x : X := fun i => u (some i)
  have h : 0 ≤ quad (symbol v) u :=
    (div_nonneg (dot_nonneg x) (add_nonneg zero_le_one (dot_nonneg v))).trans (quad_lower v u)
  rw [star_trivial]
  refine h.trans_eq ?_
  delta quad dotProduct
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

theorem spatial_lower (v : X) (F : Profile) (p : Point) :
    dot (gx F p) (gx F p) / (1 + dot v v) ≤ gradSq (symbol v) F p :=
  quad_lower v (fun i => dir (Submission.Lib.CliffordSamples.basis i) F p)

theorem slope_sq {p : Point} {U : Profile} {i : Idx} (hi : gx U p i = -1) :
    1 + dot (slope i U p) (slope i U p) = dot (gx U p) (gx U p) := by
  delta CliffordDisplacement.slope
  have h : dot (axis i) (gx U p) = -1 := by
    delta axis
    simpa [dot_def, Pi.single_apply] using hi
  have he : dot (axis i) (axis i : X) = 1 := by
    rw [dot_of_axis]
    delta axis
    simp
  have hr : dot (gx U p) (axis i) = -1 := (dot_of_axis (gx U p) i).trans hi
  delta axis at h he hr ⊢
  delta dot at h he hr ⊢
  simp only [Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
  linarith

theorem contraction_eq (v : X) (b : ℝ) (A : Idx → Idx → ℝ) :
    contraction v v b A = dot v v * ((∑ j, A j j) + 2 * b) -
      ∑ j, ∑ k, v j * v k * A j k := by
  delta contraction
  have h : (∑ j, ∑ k, v j * (v k * A k j)) = ∑ j, ∑ k, v j * v k * A j k := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  simp only [mul_sub, Finset.sum_sub_distrib, h]
  simp only [← Finset.mul_sum, dot_def, ← Finset.sum_mul, ← mul_assoc]
  ring

/-- Under the affine direction condition the displacement equation multiplied by
the squared spatial gradient is the ordinary level-set equation. -/
theorem operator_mul_sq {U : Profile} {p : Point} {i : Idx} (h : ContDiffAt ℝ ∞ U p)
    (hi : gx U p i = -1) (hF : ∀ k : Idx, dxx U p k i = 0) :
    operator i U U p * dot (gx U p) (gx U p) = equation 0 U p := by
  have he (j k : Idx) : slope i U p j * slope i U p k * dxx U p j k =
      gx U p j * gx U p k * dxx U p j k := by
    by_cases hj : j = i
    · subst j
      have hh : dxx U p i k = 0 := (commute h _ _).trans (hF k)
      rw [hh, mul_zero, mul_zero]
    by_cases hk : k = i
    · subst k
      rw [hF, mul_zero, mul_zero]
    delta CliffordDisplacement.slope axis
    simp [hj, hk]
  have hp : dot (gx U p) (gx U p) ≠ 0 := by
    rw [← slope_sq hi]
    exact ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (dot_nonneg _))
  rw [operator_eq, contract, equation_eq h, trilinear, contraction_eq, slope_sq hi]
  simp only [he]
  field_simp
  ring

end Submission.Lib.CliffordDisplacementSymbol
