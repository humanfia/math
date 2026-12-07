import Mathlib
namespace Submission.Obl.Mazur__level_twentyFive_quintic.Tangent
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
/-- The Y-chart of the projective cubic, with coordinates T = -x/y and U = -1/y. -/
def Chart {F : Type*} [Field F] {W : Affine F} (P : W.Point) (T U : F) : Prop :=
  match P with
  | .zero => T = 0 ∧ U = 0
  | .some x y _ => U*x = T ∧ U*y = -1
section Field
variable {F : Type*} [Field F] [DecidableEq F] [CharZero F] {W : Affine F}
variable (h1 : W.a₁ = 0) (h3 : W.a₃ = 0)
omit [DecidableEq F] [CharZero F] in
include h1 h3 in
theorem chart_eqn {P : W.Point} {T U : F} (h : Chart P T U) :
    U = T^3+W.a₂*T^2*U+W.a₄*T*U^2+W.a₆*U^3 := by
  cases P with
  | zero => rcases h with ⟨rfl,rfl⟩; ring
  | some x y hp =>
    obtain ⟨rfl,hy⟩ := h
    have he := hp.1
    rw [Affine.equation_iff,h1,h3] at he
    linear_combination -U * (U*y-1)*hy + U^3*he
omit [DecidableEq F] [CharZero F] in
private theorem transformed_sum {x z v m b A B C t s D : F}
    (hb : b ≠ 0) (hD : D = 1+A*m+B*m^2+C*m^3) (hDn : D ≠ 0)
    (hs₁ : b^2*(x+z+v) = m^2-b^2*A)
    (hs₂ : b^2*(x*z+x*v+z*v) = b^2*B+2*m)
    (hs₃ : b^2*(x*z*v) = 1-b^2*C)
    (ht : (1-m*x)*t = b*x) (hs : (1-m*z)*s = b*z) :
    (1-m*v) ≠ 0 ∧
    (1-m*v)*(t+s+b*(A+2*B*m+3*C*m^2)/D) = -(b*v) := by
  have hprod : (1-m*x)*(1-m*z)*(1-m*v) = D := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hb)
    rw [hD]
    linear_combination -m*hs₁+m^2*hs₂-m^3*hs₃
  have hn : (1-m*x)*(1-m*z)*(1-m*v) ≠ 0 := hprod.trans_ne hDn
  have he : D*(t+s) + b*(A+2*B*m+3*C*m^2) = -b*v*(1-m*x)*(1-m*z) := by
    rw [← hprod]
    apply mul_left_cancel₀ hb
    linear_combination b*(1-m*z)*(1-m*v)*ht+b*(1-m*x)*(1-m*v)*hs + hs₁-2*m*hs₂+3*m^2*hs₃
  refine ⟨right_ne_zero_of_mul hn,?_⟩
  field_simp [hDn]
  linear_combination (1-m*v)*he - b*v*hprod
include h1 h3 in
/-- The addition law in the Y-chart.  The slope equation also specializes to
the tangent at a repeated input, so this identity has no exceptional secant. -/
theorem chart_add {P Q : W.Point} {t s u v m b D : F}
    (hp : Chart P t u) (hq : Chart Q s v)
    (hline₁ : u = m*t+b) (hline₂ : v = m*s+b)
    (hm : m*(1-W.a₂*s^2-W.a₄*s*(u+v)-W.a₆*(u^2+u*v+v^2)) =
      s^2+s*t+t^2+W.a₂*(s+t)*u+W.a₄*u^2)
    (hD : D = 1+W.a₂*m+W.a₄*m^2+W.a₆*m^3) (hd : D ≠ 0) :
    let w := t+s+b*(W.a₂+2*W.a₄*m+3*W.a₆*m^2)/D
    Chart (P+Q) w (m*w-b) := by
  dsimp only
  cases P with
  | zero =>
    obtain ⟨rfl,rfl⟩ := hp
    simp only [mul_zero,zero_add] at hline₁
    subst b
    simp only [add_zero] at hline₂
    simpa [← zero_def,← hline₂] using hq
  | some x y p =>
    cases Q with
    | zero =>
      obtain ⟨rfl,rfl⟩ := hq
      simp only [mul_zero,zero_add] at hline₂
      subst b
      simp only [add_zero] at hline₁
      simpa [← zero_def,← hline₁] using hp
    | some z l q =>
      obtain ⟨rfl,hy⟩ := hp
      obtain ⟨rfl,hl⟩ := hq
      have hu : u ≠ 0 := by rintro rfl; simp at hy
      have hv : v ≠ 0 := by rintro rfl; simp at hl
      have hyn : y ≠ 0 := by rintro rfl; simp at hy
      have hb₁ : b*y = m*x-1 := by linear_combination -y*hline₁ + (1-m*x)*hy
      have hb₂ : b*l = m*z-1 := by linear_combination -l*hline₂ + (1-m*z)*hl
      have tangent (hx : x=z) (hyl : y=l) : (3*x^2+2*W.a₂*x+W.a₄)*b = 2*y*m := by
        subst z l
        have huv : u=v := mul_right_cancel₀ hyn (hy.trans hl.symm)
        subst v
        have curve := p.1
        rw [Affine.equation_iff,h1,h3] at curve
        apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hu) hyn)
        linear_combination u^2*(3*x^2+2*W.a₂*x+W.a₄)*hb₁ + hm +
          m*(u*y-1)*hy - 3*m*u^2*curve
      by_cases hb : b=0
      · subst b
        have he₁ : m*x=1 := by linear_combination -hb₁
        have he₂ : m*z=1 := by linear_combination -hb₂
        have hm0 : m ≠ 0 := by rintro rfl; simp at he₁
        have hx : x=z := mul_left_cancel₀ hm0 (he₁.trans he₂.symm)
        have hne : y ≠ l := by
          intro H
          have ht := tangent hx H
          simp [hm0,hyn] at ht
        have hn := (Y_eq_of_X_eq p.1 q.1 hx).resolve_left hne
        rw [add_of_Y_eq hx hn]
        change _ = 0 ∧ _ = 0
        have hyl : y = -l := by simpa [h1,h3] using hn
        have huv : u = -v := by apply mul_right_cancel₀ hyn; rw [hy,hyl]; linear_combination -hl
        simp [huv,hx]
      · have hn : ¬(x=z ∧ y=W.negY z l) := by
          rintro ⟨hx,H⟩
          have hyl : y=l := mul_left_cancel₀ hb (hb₁.trans (hx ▸ hb₂.symm))
          have hz : y = -y := by simpa [negY,h1,h3,← hyl] using H
          exact hyn (by linear_combination hz/2)
        let L := W.slope x z y l
        have hslope : b*L=m := by
          dsimp only [L]
          by_cases hx : x=z
          · have hyl := Y_eq_of_Y_ne p.1 q.1 hx (fun H => hn ⟨hx,H⟩)
            rw [slope_of_Y_ne hx (fun H => hn ⟨hx,H⟩)]
            simp only [h1,h3,negY,zero_mul,sub_zero]
            field_simp
            linear_combination tangent hx hyl
          · rw [slope_of_X_ne hx]
            field_simp
            linear_combination hb₁-hb₂
        let V := W.addX x z L
        let Y := W.addY x z y L
        have hys : b*Y=1-m*V := by
          dsimp only [Y,addY,negY,negAddY]
          rw [h1,h3]
          change b*(-(L*(V-x)+y)-0*V-0) = _
          linear_combination -(V-x)*hslope-hb₁
        have polys := addPolynomial_slope p.1 q.1 hn
        rw [addPolynomial_eq,neg_inj,Cubic.prod_X_sub_C_eq,Cubic.toPoly_injective] at polys
        have e₁ := congrArg Cubic.b polys
        have e₂ := congrArg Cubic.c polys
        have e₃ := congrArg Cubic.d polys
        change -L^2-W.a₁*L+W.a₂= -(x+z+V) at e₁
        change 2*x*L^2+(W.a₁*x-2*y-W.a₃)*L+(-W.a₁*y+W.a₄)=x*z+x*V+z*V at e₂
        change -x^2*L^2+(2*x*y+W.a₃*x)*L-(y^2+W.a₃*y-W.a₆)= -(x*z*V) at e₃
        rw [h1] at e₁
        rw [h1,h3] at e₂
        rw [h3] at e₃
        have hi : b*(x*L-y)=1 := by linear_combination x*hslope-hb₁
        obtain ⟨hV,hw⟩ := transformed_sum (t := u*x) (s := v*z) hb hD hd
          (show b^2*(x+z+V)=m^2-b^2*W.a₂ by
            linear_combination b^2*e₁ + (b*L+m)*hslope)
          (show b^2*(x*z+x*V+z*V)=b^2*W.a₄+2*m by
            linear_combination -b^2*e₂+2*b*L*hi+2*hslope)
          (show b^2*(x*z*V)=1-b^2*W.a₆ by
            linear_combination b^2*e₃+(b*(x*L-y)+1)*hi)
          (by linear_combination x*hline₁) (by linear_combination z*hline₂)
        rw [add_some hn]
        change (m*_-b)*V=_ ∧ (m*_-b)*Y= -1
        constructor
        · linear_combination -hw
        · apply mul_left_cancel₀ hb
          linear_combination m*hw + (m*(u*x+v*z+b*(W.a₂+2*W.a₄*m+3*W.a₆*m^2)/D)-b)*hys
end Field
end Submission.Obl.Mazur__level_twentyFive_quintic.Tangent
