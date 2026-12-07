import Submission.Obl.Mazur__level_twentyFive_quintic.Representatives
import Submission.Obl.Mazur__level_twentyFive_quintic.FullDescent
import Submission.Obl.Mazur__level_twentyFive_quintic.HeightDescent
namespace Submission.Obl.Mazur__level_twentyFive_quintic.Cyclo
open WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
noncomputable section
local instance kummerGlueDecidableEq : DecidableEq K := Classical.decEq K
private theorem matched_product {x z c r s : K} (hx : x=c*r^2) (hz : z=c*s^2) :
    IsSquare (x*z) := ⟨c*r*s,by rw [hx,hz]; ring⟩
/-- The first two matching root differences suffice for the descent. -/
theorem represented_mod_double {x y : K} (hp : curve.toAffine.Nonsingular x y) (hy : y≠0)
    {I J : Fin 8} (h : Eight.allowed I J)
    (hA : ∃ r : K, x-a=(classRep I:K)*r^2) (hB : ∃ r : K, x-b=(classRep J:K)*r^2) :
    ∃ j : ℤ, ∃ T Q : curve.toAffine.Point,
      IsOfFinAddOrder T ∧ some _ _ hp=j•generator+T+2•Q := by
  obtain ⟨z,v,hq,hv,⟨j,T,hT,hQ⟩,⟨_,hza⟩,⟨_,hzb⟩,_⟩ := squareclass_representative I J h
  obtain ⟨_,hxa⟩ := hA
  obtain ⟨_,hxb⟩ := hB
  let P := some _ _ hp
  let Q := some _ _ hq
  have hd : ∃ S : curve.toAffine.Point, 2•S=P+Q := by
    by_cases hx : x=z
    · have hrep : P.xRep=Q.xRep := by simp only [P,Q,xRep_some,hx]
      rcases eq_or_eq_neg_of_xRep_eq_xRep hrep with hsame|hneg
      · exact ⟨Q,by rw [hsame,two_nsmul]⟩
      · exact ⟨0,by rw [hneg,neg_add_cancel,nsmul_zero]⟩
    have ha := matched_product hxa hza
    have hb := matched_product hxb hzb
    have H : (x-c)*(z-c)*(((x-a)*(z-a))*((x-b)*(z-b)))=(y*v)^2 := by
      calc
        _ = ((x-a)*(x-b)*(x-c))*((z-a)*(z-b)*(z-c)) := by ring
        _ = _ := by rw [← (equation_iff ..).mp hp.1,← (equation_iff ..).mp hq.1]; ring
    have hn := right_ne_zero_of_mul (H.trans_ne (pow_ne_zero 2 (mul_ne_zero hy hv)))
    have hs := (show IsSquare ((x-c)*(z-c)*(((x-a)*(z-a))*((x-b)*(z-b)))) from
      ⟨y*v,H.trans (sq _)⟩).div (ha.mul hb)
    exact double_of_matching_factors hp hq hx hv hy ha hb (by simpa only [mul_div_cancel_right₀ _ hn] using hs)
  obtain ⟨S,hS⟩ := hd
  refine ⟨-j,-T,S,by simpa using hT,?_⟩
  change P=_
  change Q=_ at hQ
  rw [hS,hQ,neg_zsmul]
  abel
end
end Submission.Obl.Mazur__level_twentyFive_quintic.Cyclo
