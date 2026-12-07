import Submission.Obl.Mazur__no_stable_cyclic_subgroup.EvenRank
import Submission.Lib.TwoIsogenyHeight
namespace Submission.Obl.Mazur__no_stable_cyclic_subgroup
open Submission.Lib.RationalTwoIsogeny Submission.Lib.TwoDescentArithmetic
open Submission.Lib.TwoIsogenyHeight
open WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem level20_rational_points (x y : ℚ) (he : y^2 = x^3-2*x^2+5*x) :
    x ∈ ({0,1,5} : Finset ℚ) := by
  let E := twoModel (-2 : ℚ) 5
  let : E.IsElliptic := twoModel_isElliptic (by norm_num) (by norm_num)
  let : Finite E.toAffine.Point := level20_finite
  have h : E.toAffine.Nonsingular x y := equation_iff_nonsingular.mp ((twoModel_equation ..).mpr (by linear_combination he))
  have ht : IsOfFinAddOrder (some x y h) := isOfFinAddOrder_of_finite _
  apply x_mem_of_bounded_square_test (-2) 5 142 11 (by decide) _ _ (y := y) (by push_cast; linear_combination he)
  · exact torsion_height_le (-2) 5 (by decide) (by decide) 142 (by decide) (by decide) (by decide)
      (some x y h) ht
  · decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem level24_rational_points (x y : ℚ) (he : y^2 = x*(x+3)*(x-1)) :
    x ∈ ({0,1,-3,-1,3} : Finset ℚ) := by
  let E := twoModel (2 : ℚ) (-3)
  let : E.IsElliptic := twoModel_isElliptic (by norm_num) (by norm_num)
  let : Finite E.toAffine.Point := level24_finite
  have h : E.toAffine.Nonsingular x y := equation_iff_nonsingular.mp ((twoModel_equation ..).mpr (by linear_combination he))
  have ht : IsOfFinAddOrder (some x y h) := isOfFinAddOrder_of_finite _
  apply x_mem_of_bounded_square_test 2 (-3) 85 9 (by decide) _ _ (y := y) (by push_cast; linear_combination he)
  · exact torsion_height_le 2 (-3) (by decide) (by decide) 85 (by decide) (by decide) (by decide)
      (some x y h) ht
  · decide +kernel
end Submission.Obl.Mazur__no_stable_cyclic_subgroup
