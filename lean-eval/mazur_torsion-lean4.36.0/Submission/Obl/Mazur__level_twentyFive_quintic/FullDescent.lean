import Submission.Obl.Mazur__level_twentyFive_quintic.EllipticModel
namespace Submission.Obl.Mazur__level_twentyFive_quintic.Cyclo
noncomputable section
local instance fullDescentDecidableEq : DecidableEq K := Classical.decEq K
open WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
private theorem roots_distinct : (a:K)≠b ∧ (a:K)≠c ∧ (b:K)≠c := by
  have ne {u v : O} (h : u-v ∣ lam) : (u:K) ≠ v := by
    exact_mod_cast sub_ne_zero.mp (ne_zero_of_dvd_ne_zero lam_ne h)
  obtain ⟨hab,hac,hbc,_⟩ := differences
  exact ⟨ne hab,ne hac,ne hbc⟩
/-- Three square roots of the root differences give an explicit half by the
symmetric functions of the square roots. -/
theorem half_of_square_differences {x y : K} (h : curve.toAffine.Nonsingular x y)
    (ha : IsSquare (x-a)) (hb : IsSquare (x-b)) (hc : IsSquare (x-c)) :
    ∃ Q : curve.toAffine.Point, 2 • Q = some _ _ h := by
  obtain ⟨r,hr⟩ := ha
  obtain ⟨s,hs⟩ := hb
  obtain ⟨t,ht⟩ := hc
  have hA : (a:K)=x-r^2 := by linear_combination -hr
  have hB : (b:K)=x-s^2 := by linear_combination -hs
  have hC : (c:K)=x-t^2 := by linear_combination -ht
  have hn (v w : K) (hw : x-v^2≠x-w^2) : v+w≠0 := by
    intro he; apply hw; linear_combination (w-v)*he
  obtain ⟨hab,hac,hbc⟩ := roots_distinct
  rw [hA,hB] at hab
  rw [hA,hC] at hac
  rw [hB,hC] at hbc
  let z := x+r*s+s*t+t*r
  let v := (r+s)*(r+t)*(s+t)
  have hv : v ≠ 0 := mul_ne_zero (mul_ne_zero (hn r s hab) (hn r t hac)) (hn s t hbc)
  have he : curve.toAffine.Equation z v := by
    rw [equation_iff,hA,hB,hC]
    dsimp [z,v]; ring
  have hq := curve.toAffine.equation_iff_nonsingular.mp he
  have hneg (x y : K) : curve.toAffine.negY x y= -y := by simp [negY,curve]
  have hy : v ≠ curve.toAffine.negY z v := by
    rw [hneg]; intro h; apply hv; linear_combination h/2
  let Q := some z v hq
  have hsl : curve.toAffine.slope z z v v=r+s+t := by
    rw [slope_of_Y_ne rfl hy,hneg,div_eq_iff (by rw [sub_neg_eq_add,← two_mul]; exact mul_ne_zero (by norm_num) hv)]
    change 3*z^2+2*(-((a:K)+b+c))*z+((a:K)*b+b*c+c*a)-0*v=_
    rw [hA,hB,hC]
    dsimp [z,v]; ring
  have hX : (2 • Q).xRep=(some _ _ h).xRep := by
    rw [two_nsmul,show Q = some _ _ hq from rfl,add_self_of_Y_ne hy,xRep_some,xRep_some]
    congr 1
    rw [hsl]
    change (r+s+t)^2+0*(r+s+t)-(-((a:K)+b+c))-z-z=x
    rw [hA,hB,hC]
    dsimp [z]; ring
  rcases eq_or_eq_neg_of_xRep_eq_xRep hX with hh|hh
  · exact ⟨Q,hh⟩
  · exact ⟨-Q,by rw [smul_neg,hh,neg_neg]⟩
/-- If the factors of two abscissas have the same squareclasses, adding the
points makes all three factors squares. -/
theorem double_of_matching_factors {x y z v : K} (hp : curve.toAffine.Nonsingular x y)
    (hq : curve.toAffine.Nonsingular z v) (hx : x ≠ z)
    (hz : v≠0) (hy : y≠0)
    (ha : IsSquare ((x-a)*(z-a))) (hb : IsSquare ((x-b)*(z-b)))
    (hc : IsSquare ((x-c)*(z-c))) :
    ∃ S : curve.toAffine.Point, 2 • S = some _ _ hp + some _ _ hq := by
  let l := curve.toAffine.slope x z y v
  let X := curve.toAffine.addX x z l
  have hpoly := addPolynomial_slope hp.1 hq.1 (fun e => hx e.1)
  have identity (u : K) (hu : (u-a)*(u-b)*(u-c)=0) :
      (X-u)*((x-u)*(z-u)) = (l*(u-x)+y)^2 := by
    change curve.toAffine.addPolynomial x y l = -((Polynomial.X-Polynomial.C x)*
      (Polynomial.X-Polynomial.C z)*(Polynomial.X-Polynomial.C X)) at hpoly
    rw [addPolynomial_eq] at hpoly
    have hh := congrArg (Polynomial.eval u) hpoly
    simp only [Cubic.toPoly,Polynomial.eval_neg,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_sub,Polynomial.eval_X] at hh
    change -(_+_+_+_) = -((u-x)*(u-z)*(u-X)) at hh
    dsimp only [curve] at hh
    linear_combination -hh-hu
  have factors (u : K) (hu : (u-a)*(u-b)*(u-c)=0) (hh : IsSquare ((x-u)*(z-u))) :
      IsSquare (X-u) := by
    have nx (X Y : K) (he : curve.toAffine.Equation X Y) (hy : Y≠0) : X-u≠0 := by
      intro hn
      have hxu := sub_eq_zero.mp hn
      exact pow_ne_zero 2 hy (((equation_iff ..).mp he).trans (hxu ▸ hu))
    have hn := mul_ne_zero (nx x y hp.1 hy) (nx z v hq.1 hz)
    have H : IsSquare ((X-u)*((x-u)*(z-u))) := ⟨_,(identity u hu).trans (sq _)⟩
    simpa only [mul_div_cancel_right₀ _ hn] using H.div hh
  rw [add_of_X_ne hx]
  apply half_of_square_differences
  · exact factors a (by simp) ha
  · exact factors b (by simp) hb
  · exact factors c (by simp) hc
end
end Submission.Obl.Mazur__level_twentyFive_quintic.Cyclo
