import Submission.Lib.RationalTwoIsogeny.Basic
namespace Submission.Lib.TwoIsogenyDescent
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open Submission.Lib.RationalTwoIsogeny
variable {F : Type*} [Field F] [CharZero F] [DecidableEq F] {a b : F}
/-- The two lifts through the dual isogeny have x-coordinates U and (a²-4b)/U.
If one is a square, composing the two lifts gives a half of the original point. -/
theorem half_of_dual_squareclasses (hb : b ≠ 0) (hD : a^2-4*b ≠ 0)
    (dual : ∀ u v : F, u ≠ 0 → v^2 = u^3 + (-2*a)*u^2 + (a^2-4*b)*u →
      IsSquare u ∨ IsSquare ((a^2-4*b)/u))
    {x y : F} (h : (twoModel a b).toAffine.Nonsingular x y)
    (hx : x ≠ 0) (hs : IsSquare x) :
    ∃ Q : (twoModel a b).toAffine.Point, 2 • Q = some x y h := by
  obtain ⟨r,hr⟩ := hs
  replace hr : r^2 = x := by simpa only [sq] using hr.symm
  have hr₀ : r ≠ 0 := fun e => hx (by rw [← hr,e]; ring)
  let U := 2*x+a+2*y/r
  let V := 2*x+a-2*y/r
  have hsum : U+V = 4*x+2*a := by dsimp only [U,V]; ring
  have hprod : U*V = a^2-4*b := by
    dsimp only [U,V]
    field_simp
    rw [show ((2*x+a)*r+2*y)*((2*x+a)*r-2*y) = (2*x+a)^2*r^2-4*y^2 by ring,
      hr,(twoModel_equation ..).mp h.1]
    ring
  have hU : U ≠ 0 := left_ne_zero_of_mul (hprod.trans_ne hD)
  have hV : V ≠ 0 := right_ne_zero_of_mul (hprod.trans_ne hD)
  have he : (2*r*U)^2 = U^3 + (-2*a)*U^2 + (a^2-4*b)*U := by
    linear_combination -(U^2)*hsum + U*hprod + 4*U^2*hr
  have hroot : ∃ s : F, s ≠ 0 ∧ s^4-(4*x+2*a)*s^2+(a^2-4*b) = 0 := by
    rcases dual U (2*r*U) hU he with ⟨s,hs⟩ | hs
    · replace hs : U = s^2 := by simpa only [sq] using hs
      exact ⟨s,fun e => hU (by rw [hs,e]; ring),by
        rw [show s^4 = (s^2)^2 by ring, ← hs]
        linear_combination U*hsum - hprod⟩
    · rw [← hprod, mul_div_cancel_left₀ _ hU] at hs
      obtain ⟨s,hs⟩ := hs
      replace hs : V = s^2 := by simpa only [sq] using hs
      exact ⟨s,fun e => hV (by rw [hs,e]; ring),by
        rw [show s^4 = (s^2)^2 by ring, ← hs]
        linear_combination V*hsum - hprod⟩
  obtain ⟨s,hs₀,hs⟩ := hroot
  let z := (s^2-a+2*r*s)/2
  have hz : z^2 - (s^2-a)*z + b = 0 := by
    dsimp only [z]
    linear_combination -hs / 4 + s^2*hr
  have hz₀ : z ≠ 0 := fun e => hb (by simpa [e] using hz)
  have hzy : (s*z)^2 = z^3+a*z^2+b*z := by linear_combination -z*hz
  let : (twoModel a b).IsElliptic := twoModel_isElliptic hb hD
  have hq := equation_iff_nonsingular.mp ((twoModel_equation ..).mpr hzy)
  let Q := some z (s*z) hq
  have hn : s*z ≠ (twoModel a b).toAffine.negY z (s*z) := by
    simp only [negY, twoModel, zero_mul, sub_zero]
    intro e
    apply mul_ne_zero hs₀ hz₀
    linear_combination e / 2
  have hn' : z^2-b = 2*r*s*z := by
    have hlin : 2*z = s^2-a+2*r*s := by dsimp only [z]; ring
    linear_combination -hz + z*hlin
  have hcoord : (2 • Q).xRep = (some x y h).xRep := by
    rw [two_nsmul, show Q = some z (s*z) hq from rfl, xRep_add_self_of_Y_ne hq hn, xRep_some,
      den_duplication_eq hq.1]
    congr 1
    simp only [twoModel,b₄,b₆,b₈,zero_mul,mul_zero,add_zero,zero_pow (by decide : 2 ≠ 0),
      sub_zero]
    apply (div_eq_iff (pow_ne_zero 2 (mul_ne_zero (by norm_num : (2 : F) ≠ 0) (mul_ne_zero hs₀ hz₀)))).mpr
    rw [← hr]
    linear_combination (z^2-b+2*r*s*z)*hn'
  rcases eq_or_eq_neg_of_xRep_eq_xRep hcoord with hh | hh
  · exact ⟨Q,hh⟩
  · exact ⟨-Q, by rw [smul_neg, hh, neg_neg]⟩
omit [CharZero F] in
/-- For two points with distinct x-coordinates, the product of their x-coordinates
and the x-coordinate of the sum is the square of the line's intercept. -/
theorem square_x_product {x y u v : F} (h : (twoModel a b).toAffine.Nonsingular x y)
    (g : (twoModel a b).toAffine.Nonsingular u v) (hx : x ≠ u) :
    IsSquare ((some x y h + some u v g).xRep 0 * (x*u)) := by
  refine ⟨(x*v-u*y)/(x-u),?_⟩
  have he := congrFun (xRep_add_of_X_ne h g hx) 0
  change _ = _ / _ at he
  rw [he]
  simp only [twoModel,zero_mul,add_zero]
  field_simp
  linear_combination (x-u) * (u*((twoModel_equation ..).mp h.1) - x*((twoModel_equation ..).mp g.1))
omit [CharZero F] in
/-- The point with x-coordinate zero is killed by two. -/
theorem torsion_x_zero {y : F} (h : (twoModel a b).toAffine.Nonsingular 0 y) :
    IsOfFinAddOrder (some 0 y h) := by
  have hy : y = 0 := sq_eq_zero_iff.mp (by simpa using (twoModel_equation ..).mp h.1)
  subst y
  apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr
  exact ⟨2,by decide,by rw [two_nsmul, add_self_of_Y_eq (by simp [twoModel])]⟩
/-- If the squareclasses on the dual curve are represented by the origin and the
kernel, the only possible obstruction to halving is the x-squareclass on the source.
A torsion representative of each such class therefore suffices for a two-descent. -/
theorem torsion_mod_doubles_of_squareclasses (hb : b ≠ 0) (hD : a^2-4*b ≠ 0)
    (dual : ∀ u v : F, u ≠ 0 → v^2 = u^3 + (-2*a)*u^2 + (a^2-4*b)*u →
      IsSquare u ∨ IsSquare ((a^2-4*b)/u))
    (source : ∀ x y : F, x ≠ 0 → y^2 = x^3+a*x^2+b*x →
      IsSquare x ∨ IsSquare (b/x) ∨ ∃ u v : F,
        ∃ g : (twoModel a b).toAffine.Nonsingular u v,
          u ≠ 0 ∧ IsOfFinAddOrder (some u v g) ∧ IsSquare (x*u))
    (P : (twoModel a b).toAffine.Point) :
    ∃ T Q, IsOfFinAddOrder T ∧ P = T + 2 • Q := by
  let W := (twoModel a b).toAffine
  let repr (P : W.Point) := ∃ T Q, IsOfFinAddOrder T ∧ P = T + 2 • Q
  have tor {P : W.Point} (h : IsOfFinAddOrder P) : repr P :=
    ⟨P,0,h,by simp⟩
  have addtor {P B : W.Point} (hB : IsOfFinAddOrder B) (hr : repr (P+B)) : repr P := by
    obtain ⟨T,Q,ht,he⟩ := hr
    exact ⟨T-B,Q,(AddCommGroup.torsion W.Point).sub_mem ht hB, by
      rw [show T-B+2 • Q = T+2 • Q-B by abel,← he,add_sub_cancel_right]⟩
  have sqrep (P : W.Point) (hs : IsSquare (P.xRep 0)) : repr P := by
    rcases P with _ | ⟨x,y,h⟩
    · exact tor IsOfFinAddOrder.zero
    by_cases hx : x = 0
    · subst x; exact tor (torsion_x_zero h)
    obtain ⟨Q,hQ⟩ := half_of_dual_squareclasses hb hD dual h hx hs
    exact ⟨0,Q,IsOfFinAddOrder.zero,by rw [zero_add,hQ]⟩
  rcases P with _ | ⟨x,y,h⟩
  · exact tor IsOfFinAddOrder.zero
  by_cases hx : x = 0
  · subst x; exact tor (torsion_x_zero h)
  have he := (twoModel_equation ..).mp h.1
  rcases source x y hx he with hs | hs | ⟨u,v,g,hu,ht,hs⟩
  · exact sqrep _ hs
  · let T := markedTwoPoint a b hb
    apply addtor (B := T) (torsion_x_zero _)
    apply sqrep
    have hT : W.Nonsingular 0 0 := nonsingular_zero.mpr ⟨rfl, Or.inr hb⟩
    have hX := congrFun (xRep_add_of_X_ne h hT hx) 0
    change _ = _ / _ at hX
    suffices hh : (some x y h + T).xRep 0 = b/x by rwa [hh]
    rw [show T = some 0 0 hT from rfl,hX]
    simp only [twoModel,sub_zero,zero_mul,add_zero,sq]
    field_simp
    linear_combination he
  · by_cases hxu : x = u
    · rcases (X_eq_iff (h₁ := h) (h₂ := g)).mp hxu with hh | hh
      · exact tor (hh ▸ ht)
      · exact tor (hh ▸ (AddCommGroup.torsion W.Point).neg_mem ht)
    · apply addtor ht
      apply sqrep
      have hh := (square_x_product h g hxu).div hs
      simpa only [mul_div_cancel_right₀ _ (mul_ne_zero hx hu)] using hh
end Submission.Lib.TwoIsogenyDescent
