import Submission.Obl.Mazur__x1_18_rational_abscissas.UnitClasses
import Submission.Obl.Mazur__x1_18_rational_abscissas.PrimeSupport
namespace Submission.Obl.Mazur__x1_18_rational_abscissas
open Submission.Lib.NinthCyclotomicDescent NumberField
open scoped Submission.Lib.NinthCyclotomicDescent
private theorem support_at (b p : O) (x y : L) (hp : Prime p)
    (hb : ∀ q : O, Prime q → q ∣ b → Associated q p)
    (he : y*(y+3*x+b)=x^3) (hx : x ≠ 0)
    (hbad : p = b ∨ p = -b ∨ (b = 3 ∧ Associated (3 : O) (p^6))) :
    ∃ (n : ℕ) (u : Oˣ) (t : L), y = (b : L)^n*((u : O) : L)*t^3 := by
  have := pid_ninth
  have hy : y ≠ 0 := by rintro rfl; exact (pow_ne_zero 3 hx) (by simpa using he.symm)
  let f : Fin 3 → L := ![x,y,1]
  obtain ⟨g,c,hc,hg,hpall⟩ := integral_projective f ⟨2,one_ne_zero⟩
  let X := g 0
  let Y := g 1
  let W := g 2
  have hX : (X : L) = c*x := hg 0
  have hY : (Y : L) = c*y := hg 1
  have hW : (W : L) = c := (hg 2).trans (mul_one c)
  have hX0 : X ≠ 0 := fun hz => mul_ne_zero hc hx (hX ▸ hz ▸ rfl)
  have hY0 : Y ≠ 0 := fun hz => mul_ne_zero hc hy (hY ▸ hz ▸ rfl)
  have hW0 : W ≠ 0 := fun hz => hc (hW ▸ hz ▸ rfl)
  have hpr (q : O) (h : Prime q) (h0 : q ∣ X) (h1 : q ∣ Y) (h2 : q ∣ W) : False :=
    h.not_isUnit (hpall q (by intro i; fin_cases i <;> assumption))
  have hproj : X^3 = Y*(Y+3*X+b*W)*W := by
    apply IsFractionRing.injective O L
    simp only [map_pow,map_add,map_mul,map_ofNat]
    change (X : L)^3 = (Y : L)*(Y+3*X+(b:L)*W)*W
    rw [hX,hY,hW]
    linear_combination -(c^3)*he
  obtain ⟨a,d,u,v,hu,hv⟩ := projective_flex_support hp hb hY0 hW0 hpr hproj
  have hd : (d : L) ≠ 0 := by
    have hd' : d ≠ 0 := fun he => hW0 (by simp [hv,he])
    exact_mod_cast hd'
  have hv' : ((v : O) : L) ≠ 0 := by exact_mod_cast v.ne_zero
  have heq : y = (p : L)^(multiplicity p Y)*(((u/v : Oˣ) : O) : L)*((a : L)/d)^3 := by
    have hyw : y * (W : L) = Y := by rw [hW,hY,mul_comm]
    have hU := congrArg (algebraMap O L) hu
    have hV := congrArg (algebraMap O L) hv
    simp only [map_pow,map_mul] at hU hV
    change (Y : L) = (p : L)^_*(a : L)^3*((u : O) : L) at hU
    change (W : L) = (d : L)^3*((v : O) : L) at hV
    rw [hU,hV] at hyw
    have hvdiv : (((u/v : Oˣ) : O) : L) = ((u : O) : L)/((v : O) : L) := by
      change ((Units.map (algebraMap O L).toMonoidHom (u/v)).val : L) = _
      rw [map_div, Units.val_div_eq_div_val]
      rfl
    rw [hvdiv]
    field_simp [hd,hv']
    linear_combination hyw
  rcases hbad with h | h | ⟨rfl,h⟩
  · exact ⟨_,_,_,h ▸ heq⟩
  · refine ⟨multiplicity p Y,u/v,(-1 : L)^multiplicity p Y*((a : L)/d),?_⟩
    conv_lhs => rw [heq]
    rw [show (p : L) = -(b : L) by exact_mod_cast h,neg_eq_neg_one_mul,mul_pow,mul_pow,
      ← pow_mul, Nat.mul_comm _ 3,pow_mul]
    norm_num
    ring
  · obtain ⟨k,hk⟩ := multiple_three_at_ramified_prime hp h hY0 hX0 hpr hproj
    refine ⟨0,u/v,(p : L)^k*((a:L)/d),?_⟩
    rw [heq,hk,mul_comm 3 k,pow_mul,pow_zero,one_mul,mul_pow]
    ring
theorem flex_unit_support (b : ℤ) (hb : b = -2 ∨ b = 3) {x y : L}
    (he : y*(y+3*x+(b:L))=x^3) :
    ∃ (n : ℕ) (u : Oˣ) (t : L), y = (b:L)^n*((u : O) : L)*t^3 := by
  by_cases hx : x=0
  · subst x
    simp only [mul_zero,add_zero,zero_pow (by decide : 3≠0),mul_eq_zero] at he
    rcases he with h | h
    · exact ⟨0,1,0,by simp [h]⟩
    · exact ⟨1,1,-1,by simp; linear_combination h⟩
  rcases hb with rfl | rfl
  · norm_num at he ⊢
    have hcast : ((-2 : O) : L) = -2 := by change algebraMap O L (-2) = _; rw [map_neg,map_ofNat]
    simpa only [hcast] using support_at (-2) 2 x y two_prime_ninth (by
      intro q hq hq2
      exact hq.irreducible.associated_of_dvd two_prime_ninth.irreducible (by simpa using hq2)) (by simpa only [hcast] using he) hx
      (Or.inr (Or.inl (by simp)))
  · norm_num at he ⊢
    have hcast : ((3 : O) : L) = 3 := by exact map_ofNat (algebraMap O L) 3
    simpa only [hcast] using support_at 3 uniformizer x y uniformizer_prime (by
      intro q hq hq3
      exact hq.irreducible.associated_of_dvd uniformizer_prime.irreducible
        (hq.dvd_of_dvd_pow (hq3.trans three_associated.dvd))) (by simpa only [hcast] using he) hx
      (Or.inr (Or.inr ⟨rfl,three_associated⟩))
private def soluble (b A : L) : Prop := ∃ u v w : L,
  (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) ∧ hesse b A u v w = 0
private theorem rotate {b A : L} (hb : b ≠ 0) (hA : A ≠ 0) (h : soluble b (A*b)) :
    soluble b A := by
  obtain ⟨u,v,w,hn,he⟩ := h
  refine ⟨b*w,-A*b*u,-v,?_,?_⟩
  · rcases hn with h | h | h
    · exact Or.inr (Or.inl (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hA) hb) h))
    · exact Or.inr (Or.inr (neg_ne_zero.mpr h))
    · exact Or.inl (mul_ne_zero hb h)
  · unfold hesse at *
    linear_combination A*b*he
private theorem remove_power {b A : L} (hb : b ≠ 0) (hA : A ≠ 0) (n : ℕ) :
    soluble b (A*b^n) → soluble b A := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro h
    exact ih (rotate hb (mul_ne_zero hA (pow_ne_zero n hb)) (by simpa [pow_succ,mul_assoc] using h))
private theorem unit_soluble {b A x y t : L} (n : ℕ) (hb : b ≠ 0) (hy : y ≠ 0)
    (he : y*(y+3*x+b)=x^3) (ht : y = b^n*A*t^3) : soluble b A := by
  have hn : A*b^n ≠ 0 := by contrapose hy; rw [ht,mul_comm (b^n),hy,zero_mul]
  have ht0 : t ≠ 0 := by rintro rfl; simp [ht] at hy
  apply remove_power hb (left_ne_zero_of_mul hn) n
  refine ⟨t, x/t, 1, Or.inr (Or.inr one_ne_zero), ?_⟩
  unfold hesse
  field_simp [ht0]
  rw [ht] at he
  linear_combination -he
private theorem three_unit_class {i j k : Fin 3} (h : soluble 3 (unitRep i j k : L)) :
    ∃ n : ℕ, ∃ t : L, (unitRep i j k : L) = 3^n*t^3 := by
  obtain ⟨u,v,w,hn,he⟩ := h
  obtain ⟨rfl,hjk⟩ := hesse_three_classes hn he
  let r : L := rUnit
  let s : L := sUnit
  have h3 : (3:L)=r*s^2*(1+r)^3 := by
    have H := congrArg (algebraMap O L) three_eq_unit_mul_cube
    change 3 = (algebraMap O L) rUnit*((algebraMap O L) sUnit)^2*(1+(algebraMap O L) rUnit)^3
    simpa only [map_ofNat,map_mul,map_pow,map_add,map_one] using H
  have hδ : 1+r ≠ 0 := by intro h; rw [h] at h3; norm_num at h3
  have hs : s ≠ 0 := by intro h; rw [h] at h3; norm_num at h3
  have rep : (unitRep 0 j k : L) = r^j.val*s^k.val := by
    change algebraMap O L _ = _
    simp only [unitRep, Fin.val_zero,pow_zero,one_mul,map_mul,map_pow]; rfl
  rw [rep]
  fin_cases j <;> fin_cases k <;> norm_num at hjk <;> norm_num
  · exact ⟨0,1,by norm_num⟩
  · refine ⟨1,(1+r)⁻¹,?_⟩
    rw [pow_one,h3]
    field_simp
  · refine ⟨2,((1+r)^2*s)⁻¹,?_⟩
    rw [h3]
    field_simp
/-- Both isogeny descents have image generated by the ordinate class of the
marked flex. The quotient field contains the ninth roots of unity. -/
theorem ninth_ordinate_classes (b : ℤ) (hb : b = -2 ∨ b = 3) {x y : L}
    (he : y*(y+3*x+(b:L))=x^3) :
    ∃ (i : Fin 3) (t : L), y = (b:L)^i.val*t^3 := by
  by_cases hy : y=0
  · exact ⟨0,0,by simp [hy]⟩
  have hb' : (b:L) ≠ 0 := by rcases hb with rfl | rfl <;> norm_num
  obtain ⟨n,u,z,hu⟩ := flex_unit_support b hb he
  obtain ⟨i,j,k,t,ht⟩ := ninth_unit_classes u
  let A : L := unitRep i j k
  have hA : y = (b:L)^n*A*(((t:O):L)*z)^3 := by
    rw [hu]
    have H := congrArg (algebraMap O L) ht
    simp only [map_mul,map_pow] at H
    change ((u:O):L) = A*((t:O):L)^3 at H
    rw [H]; ring
  have hsol := unit_soluble n hb' hy he hA
  obtain ⟨m,w,hw⟩ : ∃ m : ℕ, ∃ w : L, A = (b:L)^m*w^3 := by
    rcases hb with rfl | rfl
    · obtain ⟨u,v,w,hn,hh⟩ := hsol
      obtain ⟨rfl,rfl,rfl⟩ := hesse_minus_two_classes hn (by simpa [A] using hh)
      exact ⟨0,1,by simp [A]⟩
    · simpa only [Int.cast_ofNat] using three_unit_class (by simpa [A] using hsol)
  let e := n+m
  refine ⟨⟨e%3,Nat.mod_lt _ (by decide)⟩,(b:L)^(e/3)*(w*(((t:O):L)*z)),?_⟩
  rw [hA,hw]
  have hpow : (b:L)^n*(b:L)^m = (b:L)^(e%3)*((b:L)^(e/3))^3 := by
    rw [← pow_add,← pow_mul,← pow_add]
    congr 1
    dsimp [e]; omega
  linear_combination (w*(((t:O):L)*z))^3*hpow
end Submission.Obl.Mazur__x1_18_rational_abscissas
