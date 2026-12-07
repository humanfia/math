import Mathlib
namespace Submission.Obl.Mazur__x1_18_rational_abscissas
variable {F : Type*} [Field F] [CharZero F]
def quotientX (b x : F) : F := -(x^3+3*x^2+3*b*x+b^2)/(3*x^2)
private theorem cube_translate {b x y t : F} (hb : b ≠ 0) (hx : x ≠ 0)
    (he : y*(y+3*x+b)=x^3) {n : ℕ} (ht : y=b^n*t^3) :
    ∃ u v r : F, u ≠ 0 ∧ v*(v+3*u+b)=u^3 ∧ v=r^3 ∧ quotientX b u=quotientX b x := by
  induction n generalizing x y t with
  | zero => exact ⟨x,y,t,hx,he,by simpa using ht,rfl⟩
  | succ n ih =>
    have hy : y ≠ 0 := by rintro rfl; exact (pow_ne_zero 3 hx) (by simpa using he.symm)
    let u := -b*y/x^2
    let v := -b^2*y/x^3
    have hu : u ≠ 0 := div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hb) hy) (pow_ne_zero 2 hx)
    have huv : v*(v+3*u+b)=u^3 := by
      dsimp only [u,v]
      linear_combination (norm := (field_simp [hx];ring1)) (b^3*y/x^6)*he
    have hv : v = b^n*(-b*t/x)^3 := by simp [v,ht,pow_succ]; ring
    have hmap : quotientX b u = quotientX b x := by
      unfold quotientX u
      linear_combination (norm := (field_simp [hb,hx,hy];ring1)) ((x-(-b*y/x^2))/(3*y^2))*he
    obtain ⟨u',v',r,hu',hv',hr,hm⟩ := ih hu huv hv
    exact ⟨u',v',r,hu',hv',hr,hm.trans hmap⟩
omit [CharZero F] in
private theorem fourier_product (u v w ω : F) (hω : ω^2+ω+1=0) :
    (u+v+w)*(u+ω*v+ω^2*w)*(u+ω^2*v+ω*w) = u^3+v^3+w^3-3*u*v*w := by
  rw [show ω^2 = -ω-1 by linear_combination hω]
  linear_combination -(u+v+w)*(v-w)^2*hω
/-- The factorization of the Hesse cubic produces a predecessor on the other
curve. Its x-coordinate is nonzero, including when the output lies over zero. -/
private theorem hesse_preimage {b x r ω : F} (hd : 1-b ≠ 0) (hx : x ≠ 0)
    (hω : ω^2+ω+1=0) (h : r^3*(r^3+3*x+b)=x^3) :
    ∃ z w : F, z ≠ 0 ∧ w*(w+3*z+(1-b))=z^3 ∧ quotientX (1-b) z=x := by
  have hr : r ≠ 0 := by rintro rfl; exact (pow_ne_zero 3 hx) (by simpa using h.symm)
  let s := x/r
  have hsr : s*r=x := div_mul_cancel₀ x hr
  have hs : s^3-r^3-3*s*r=b := by
    dsimp only [s]
    linear_combination (norm := (field_simp [hr];ring1)) -h/r^3
  let d := s-r-1
  let m := s-ω*r-ω^2
  let n := s-ω^2*r-ω
  have hp : d*m*n=b-1 := by
    calc
      _ = s^3+(-r)^3+(-1:F)^3-3*s*(-r)*(-1) := by
        simpa [d,m,n,sub_eq_add_neg] using fourier_product s (-r) (-1) ω hω
      _ = _ := by linear_combination hs
  have hd0 : d ≠ 0 := by
    intro h0
    rw [h0,zero_mul,zero_mul] at hp
    exact hd (by linear_combination hp)
  let z := (1-b)/d
  let w := (1-b)*ω*m/d
  let w' := (1-b)*ω^2*n/d
  have hω3 : ω^3=1 := by linear_combination (ω-1)*hω
  have hsum : w+w'= -3*z-(1-b) := by
    dsimp only [w,w',z]
    have hh : ω*m+ω^2*n = -3-d := by
      dsimp only [m,n,d]
      linear_combination (s - (ω^2-ω+1)*r - 2*(ω-1))*hω
    linear_combination (norm := (field_simp [hd0];ring1)) (1-b)/d*hh
  have hprod : w*w'= -z^3 := by
    dsimp only [w,w',z]
    rw [show (1-b)*ω*m/d*((1-b)*ω^2*n/d)=(1-b)^2*ω^3*(m*n)/d^2 by
      field_simp [hd0],hω3,mul_one]
    linear_combination (norm := (field_simp [hd0];ring1)) (1-b)^2/d^3*hp
  have hm : (d+1)^3=b-3*x*d := by
    dsimp only [d]
    rw [←hsr]
    linear_combination hs
  refine ⟨z,w,div_ne_zero hd hd0,?_,?_⟩
  · linear_combination w*hsum-hprod
  · dsimp only [z,quotientX]
    linear_combination (norm := (field_simp [hd0,hd];ring1)) -hm/(3*d)
/-- Every value of the quotient abscissa has a predecessor on the dual curve.
Translating by the marked flex accounts for all powers of b in its cubeclass. -/
theorem quotient_predecessor {b x y ω : F} (hb : b ≠ 0) (hd : 1-b ≠ 0)
    (hω : ω^2+ω+1=0) (hx : x ≠ 0) (he : y*(y+3*x+b)=x^3)
    (hc : ∃ n : ℕ, ∃ t : F, y=b^n*t^3) :
    ∃ z w : F, z ≠ 0 ∧ w*(w+3*z+(1-b))=z^3 ∧ quotientX (1-b) z ≠ 0 ∧
      quotientX b (quotientX (1-b) z) = quotientX b x := by
  obtain ⟨n,t,ht⟩ := hc
  obtain ⟨u,_,r,hu,he',rfl,hx'⟩ := cube_translate hb hx he ht
  obtain ⟨z,w,hz,hw,hh⟩ := hesse_preimage hd hu hω he'
  exact ⟨z,w,hz,hw,hh ▸ hu,hh ▸ hx'⟩
end Submission.Obl.Mazur__x1_18_rational_abscissas
