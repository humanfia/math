import Submission.Obl.Mazur__level_twentyFive_quintic.TangentChord
namespace Submission.Obl.Mazur__level_twentyFive_quintic.Tangent
open WeierstrassCurve WeierstrassCurve.Affine
variable {R F : Type*} [CommRing R] [Field F] (i : R →+* F) {W : Affine F}
variable (q : F)
def Scaled (P : W.Point) (t u : R) := Chart P (q*i t) (q^3*i u)
structure Coeff (A B C : R) : Prop where
  quad : q^2*W.a₂ = i (5*A)
  lin : q^4*W.a₄ = i (25*B)
  const : q^6*W.a₆ = i (125*C)
variable {i q} {A B C : R}
private theorem scaled_eq (hin : Function.Injective i) (hq : q ≠ 0)
    (h1 : W.a₁=0) (h3 : W.a₃=0) (hc : Coeff (W := W) i q A B C)
    {P : W.Point} {t u : R} (h : Scaled i q P t u) :
    u = t^3+5*A*t^2*u+25*B*t*u^2+125*C*u^3 := by
  have he := chart_eqn h1 h3 h
  apply hin
  simp only [map_add,map_mul,map_pow,map_ofNat]
  apply mul_left_cancel₀ (pow_ne_zero 3 hq)
  have hA := hc.quad
  have hB := hc.lin
  have hC := hc.const
  simp only [map_mul,map_ofNat] at hA hB hC
  linear_combination he + q^3*(i t)^2*(i u)*hA + q^3*(i t)*(i u)^2*hB + q^3*(i u)^3*hC
variable (hu : ∀ r : R, IsUnit (1+5*r))
include hu
/-- The rescaled parameter has additive logarithm 3t + 5At³ modulo 25. -/
theorem scaled_add [DecidableEq F] [CharZero F]
    (hin : Function.Injective i) (hq : q ≠ 0)
    (h1 : W.a₁=0) (h3 : W.a₃=0) (hc : Coeff (W := W) i q A B C)
    {P Q : W.Point} {t s u v : R} (hp : Scaled i q P t u) (hQ : Scaled i q Q s v) :
    ∃ w o : R, Scaled i q (P+Q) w o ∧
      25 ∣ (3*w+5*A*w^3)-(3*t+5*A*t^3)-(3*s+5*A*s^3) := by
  have E₁ := scaled_eq hin hq h1 h3 hc hp
  have E₂ := scaled_eq hin hq h1 h3 hc hQ
  let e := -(A*s^2+5*B*s*(u+v)+25*C*(u^2+u*v+v^2))
  let N := s^2+s*t+t^2+5*A*(s+t)*u+25*B*u^2
  obtain ⟨m,hm⟩ := (show (1+5*e) ∣ N from (hu e).dvd)
  change N = (1+5*e)*m at hm
  let b := u-m*t
  have hv : v = m*s+b := by
    apply (hu e).mul_left_cancel
    dsimp only [e,N,b] at *
    linear_combination E₂-E₁+(s-t)*hm
  let f := A*m+5*B*m^2+25*C*m^3
  let D := 1+5*f
  obtain ⟨a,ha⟩ := (show D ∣ A+10*B*m+75*C*m^2 from (hu f).dvd)
  change A+10*B*m+75*C*m^2 = D*a at ha
  let w := t+s+5*b*a
  let o := m*w-b
  refine ⟨w,o,?_,?_⟩
  · have hA := hc.quad
    have hB := hc.lin
    have hC := hc.const
    simp only [map_mul,map_ofNat] at hA hB hC
    have hn : i D ≠ 0 := ((hu f).map i).ne_zero
    have hN := congrArg i hm
    dsimp only [N,e] at hN
    simp only [map_add,map_mul,map_neg,map_pow,map_ofNat,map_one] at hN
    let m₀ := q^2*i m
    let b₀ := q^3*i b
    have hm₀ : m₀*(1-W.a₂*(q*i s)^2-W.a₄*(q*i s)*(q^3*i u+q^3*i v)-
        W.a₆*((q^3*i u)^2+q^3*i u*(q^3*i v)+(q^3*i v)^2)) =
        (q*i s)^2+q*i s*(q*i t)+(q*i t)^2+W.a₂*(q*i s+q*i t)*(q^3*i u)+W.a₄*(q^3*i u)^2 := by
      dsimp only [m₀]
      linear_combination -q^2*hN -
        q^2*((i m)*(i s)^2+(i s+i t)*i u)*hA -
        q^2*((i m)*(i s)*(i u+i v)+(i u)^2)*hB -
        q^2*(i m)*((i u)^2+(i u)*(i v)+(i v)^2)*hC
    have hD : i D = 1+W.a₂*m₀+W.a₄*m₀^2+W.a₆*m₀^3 := by
      dsimp only [D,f,m₀]; simp only [map_add,map_mul,map_pow,map_ofNat,map_one]
      linear_combination -(i m)*hA - (i m)^2*hB - (i m)^3*hC
    have hr := congrArg i ha
    simp only [map_add,map_mul,map_pow,map_ofNat] at hr
    have hw : q*i w = q*i t+q*i s+b₀*(W.a₂+2*W.a₄*m₀+3*W.a₆*m₀^2)/(i D) := by
      dsimp only [w,b₀,m₀]; simp only [map_add,map_mul,map_ofNat]
      field_simp [hn]
      linear_combination -5*(i b)*hr-(i b)*hA-
        2*(i b)*(i m)*hB-3*(i b)*(i m)^2*hC
    have hl₁ : q^3*i u = m₀*(q*i t)+b₀ := by
      dsimp only [b₀,m₀,b]; simp only [map_mul,map_sub]; ring
    have hl₂ : q^3*i v = m₀*(q*i s)+b₀ := by
      conv_lhs => rw [hv]
      dsimp only [m₀,b₀]; simp only [map_add,map_mul]; ring
    have hadd := chart_add h1 h3 hp hQ hl₁ hl₂ hm₀ hD hn
    dsimp only at hadd
    rw [← hw] at hadd
    have ho : q^3*i o = m₀*(q*i w)-b₀ := by
      dsimp only [o,m₀,b₀]; simp only [map_sub,map_mul]; ring
    rwa [Scaled,ho]
  · have hba : 5 ∣ b+t*s*(t+s) := by
      refine ⟨A*t^2*u+5*B*t*u^2+25*C*u^3-t*(A*(s+t)*u+5*B*u^2-e*m),?_⟩
      dsimp only [b,N] at *
      linear_combination E₁+t*hm
    have haa : 5 ∣ a-A := ⟨2*B*m+15*C*m^2-f*a,by dsimp only [D] at ha; linear_combination -ha⟩
    obtain ⟨j,hj⟩ := hba
    obtain ⟨k,hk⟩ := haa
    refine ⟨3*(j*A+b*k)+A*b*a*(w^2+w*(t+s)+(t+s)^2),?_⟩
    dsimp only [w]
    linear_combination 15*A*hj+15*b*hk
theorem normalized_ordinate (hin : Function.Injective i) (hq : q ≠ 0)
    (h1 : W.a₁=0) (h3 : W.a₃=0) (hc : Coeff (W := W) i q A B C)
    {P : W.Point} {u v : R} (h : Scaled i q P u v) :
    ∃ j : R, v = u^3*(1+5*j) := by
  let e := -(A*u^2+5*B*u*v+25*C*v^2)
  have H := scaled_eq hin hq h1 h3 hc h
  have hD : (1+5*e)*v=u^3 := by dsimp only [e]; linear_combination H
  obtain ⟨d,hd⟩ := (show (1+5*e) ∣ 1 from (hu e).dvd)
  refine ⟨-e*d,?_⟩
  calc
    v = d*u^3 := by rw [← hD]; linear_combination v*hd
    _ = _ := by linear_combination -u^3*hd
end Submission.Obl.Mazur__level_twentyFive_quintic.Tangent
