import Submission.Lib.LevelEighteenTorsion.Reduction
namespace Submission.Lib.LevelEighteenTorsion
open Submission.Lib.LevelEighteenQuotient
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
noncomputable section
set_option linter.concreteInstances false
local instance : AddCommGroup G := Point.instAddCommGroup
private def flex : G := some 0 0 (point_nonsingular (by norm_num))
private theorem product_abscissas {x y : CubicField} (h : E.Nonsingular x y) (hx : x ≠ 0) :
    let P := some x y h
    x * ((P+flex).xRep 0) * ((P-flex).xRep 0) = -4 := by
  classical
  dsimp only
  have he := point_equation h
  have hp : (some x y h + flex).xRep 0 = 2*y/x^2 := by
    rw [flex,add_of_X_ne hx]
    change E.addX x 0 (E.slope x 0 y 0) = _
    rw [slope_of_X_ne hx]
    change ((y-0)/(x-0))^2+3*((y-0)/(x-0))-0-x-0=_
    field_simp [hx]
    linear_combination x^2*he
  have hm : (some x y h - flex).xRep 0 = 2*(2-3*x-y)/x^2 := by
    rw [sub_eq_add_neg,flex,neg_some,add_of_X_ne hx]
    change E.addX x 0 (E.slope x 0 y (E.negY 0 0))=_
    rw [slope_of_X_ne hx]
    have htwo : E.negY 0 0=2 := by change -0-3*0-(-2)=(2 : CubicField); ring
    rw [htwo]
    change ((y-2)/(x-0))^2+3*((y-2)/(x-0))-0-x-0=_
    field_simp [hx]
    linear_combination x^2*he
  rw [hp,hm]
  field_simp [hx]
  linear_combination -4*he
private theorem le_uniformizer {b : WithZero (Multiplicative ℤ)} (h : b < 1) : b ≤ twoVal 2 := by
  rcases eq_or_ne b 0 with rfl | hb
  · exact zero_le
  rw [twoVal_two,← WithZero.exp_log hb,WithZero.exp_le_exp]
  have := WithZero.exp_lt_one_iff.mp ((WithZero.exp_log hb).trans_lt h)
  omega
private theorem covered [Finite G] (P : G) :
    ∃ s : Smooth, P=s.val ∨ P=s.val+flex ∨ P=s.val-flex := by
  classical
  let o : Smooth := ⟨0,by change twoVal 1=1; exact twoVal.map_one⟩
  cases P with
  | zero => exact ⟨o,Or.inl rfl⟩
  | some x y h =>
    let P := some x y h
    by_cases hzero : x=0
    · rcases (X_eq_iff (h₁ := h) (h₂ := (show E.Nonsingular 0 0 from point_nonsingular (by norm_num)))).1 hzero with e | e
      · exact ⟨o,Or.inr (Or.inl (by change P=0+flex; rw [zero_add]; exact e))⟩
      · exact ⟨o,Or.inr (Or.inr (by change P=0-flex; rw [zero_sub]; exact e))⟩
    by_cases hp : twoVal (P.xRep 0)=1
    · exact ⟨⟨P,hp⟩,Or.inl rfl⟩
    by_cases hplus : twoVal ((P+flex).xRep 0)=1
    · exact ⟨⟨P+flex,hplus⟩,Or.inr (Or.inr (add_sub_cancel_right P flex).symm)⟩
    have hminus : twoVal ((P-flex).xRep 0)=1 := by
      by_contra hminus
      have small (Q : G) (hQ : twoVal (Q.xRep 0)≠1) : twoVal (Q.xRep 0) ≤ twoVal 2 :=
        le_uniformizer ((abscissa_integral Q).lt_of_ne hQ)
      have hm := mul_le_mul' (mul_le_mul' (small P hp) (small _ hplus)) (small _ hminus)
      have hh : x*((P+flex).xRep 0)*((P-flex).xRep 0) = -4 := product_abscissas h hzero
      change twoVal x * _ * _ ≤ _ at hm
      rw [← map_mul,← map_mul,hh,twoVal.map_neg,show (4 : CubicField)=2^2 by norm_num,map_pow] at hm
      have hpos : 0 < twoVal 2 := zero_lt_iff.mpr ((map_ne_zero twoVal).mpr (by norm_num))
      have hh' := pow_lt_pow_right_of_lt_one₀ hpos two_small (show 2 < 3 by decide)
      exact (not_le_of_gt hh') (by simpa [pow_succ] using hm)
    exact ⟨⟨P-flex,hminus⟩,Or.inr (Or.inl (sub_add_cancel P flex).symm)⟩
private theorem card_le [Finite G] : Nat.card G ≤ 21 := by
  let f : Fin 3 × Smooth → G := fun ⟨i,s⟩ => ![s.val,s.val+flex,s.val-flex] i
  have hf : Function.Surjective f := by
    intro P
    obtain ⟨s,he|he|he⟩ := covered P
    · exact ⟨(0,s),he.symm⟩
    · exact ⟨(1,s),he.symm⟩
    · exact ⟨(2,s),he.symm⟩
  have h := Nat.card_le_card_of_surjective _ hf
  rw [Nat.card_prod,Nat.card_fin] at h
  have := smooth_card_le
  omega
private def σ (u : CubicField) : CubicField := u^2-2
private theorem σ_root {u : CubicField} (h : u^3-3*u+1=0) : (σ u)^3-3*σ u+1=0 := by
  dsimp [σ]; grind only
private def B {u : CubicField} (h : u^3-3*u+1=0) : G :=
  some u 1 (point_nonsingular (by linear_combination -h))
private theorem double_B {u : CubicField} (h : u^3-3*u+1=0) : 2 • B h = B (σ_root h) := by
  classical
  have hu : u ≠ 0 := by rintro rfl; norm_num at h
  have hden : (1 : CubicField)-E.negY u 1 = 3*u := by change 1-(-1-3*u-(-2))=_; ring
  have hn : 1 ≠ E.negY u 1 := sub_ne_zero.mp (hden ▸ mul_ne_zero (by norm_num) hu)
  have hs : E.slope u u 1 1=u^2+u-3 := by
    rw [slope_of_Y_ne rfl hn,hden]
    change (3*u^2+2*0*u+0-3*1)/(3*u)=_
    field_simp [hu]
    linear_combination -3*h
  have hx : E.addX u u (u^2+u-3)=σ u := by
    change (u^2+u-3)^2+3*(u^2+u-3)-0-u-u=u^2-2
    grind only
  rw [two_nsmul,B,add_self_of_Y_ne hn,B,some.injEq,hs]
  refine ⟨hx,?_⟩
  rw [addY,negAddY,hx]
  change -((u^2+u-3)*(u^2-2-u)+1)-3*(u^2-2)-(-2)=1
  grind only
private theorem seven_dvd : 7 ∣ Nat.card G := by
  classical
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let h := root_relation
  have e : 8 • B h = B h := by
    rw [show 8=2*(2*2) by decide,mul_nsmul,mul_nsmul,double_B,double_B,double_B]
    simp only [B,some.injEq,and_true]
    dsimp [σ]
    grind only [root_relation]
  have e' : 7 • B h + B h = 0 + B h := by simpa only [zero_add,← succ_nsmul] using e
  have ho := addOrderOf_eq_prime (p := 7) (add_right_cancel e') (some_ne_zero _)
  exact ho ▸ addOrderOf_dvd_natCard (B h)
private theorem three_dvd : 3 ∣ Nat.card G := by
  classical
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hn : (0 : CubicField) ≠ E.negY 0 0 := by change (0 : CubicField) ≠ -0-3*0-(-2); norm_num
  have he : flex+flex = -flex := by
    rw [flex,add_self_of_Y_ne hn,neg_some,some.injEq,slope_of_Y_ne rfl hn]
    norm_num [E,curve,addX,addY,negAddY,negY]
  have ho := addOrderOf_eq_prime (p := 3) (x := flex) (by rw [three_nsmul,he,add_neg_cancel]) (some_ne_zero _)
  exact ho ▸ addOrderOf_dvd_natCard flex
/-- On the cubic-field quotient of the level-18 curve, finiteness forces
the Mordell–Weil group to have exactly 21 elements. -/
theorem card_eq_twenty_one (hf : Finite (curve CubicField).toAffine.Point) :
    Nat.card (curve CubicField).toAffine.Point = 21 :=
  card_le.antisymm (Nat.le_of_dvd Finite.card_pos
    ((by decide : Nat.Coprime 3 7).mul_dvd_of_dvd_of_dvd three_dvd seven_dvd))
/-- Finiteness on one elliptic curve over the real cubic subfield of
the ninth cyclotomic field implies the level-18 rational-point calculation. -/
theorem level18_of_finite (hf : Finite (curve CubicField).toAffine.Point)
    (x y : ℚ) (he : y^2=x^6+2*x^5+5*x^4+10*x^3+10*x^2+4*x+1) : x=0 ∨ x = -1 :=
  level18_of_card_eq root_relation (card_eq_twenty_one hf) x y he
end
end Submission.Lib.LevelEighteenTorsion
