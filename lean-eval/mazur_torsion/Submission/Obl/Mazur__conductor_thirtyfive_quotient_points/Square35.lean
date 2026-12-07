import Submission.Obl.Mazur__conductor_thirtyfive_quotient_points.Local35
import Submission.Obl.Mazur__conductor_thirtyfive_quotient_points.Units35
import Submission.Lib.TwoDescentArithmetic
namespace Submission.Obl.Mazur__conductor_thirtyfive_quotient_points
namespace Conductor35
open NumberField
noncomputable section
private def s : 𝓞 L := primeTwo^2+2
private def linearFactor (a b : ℤ) : 𝓞 L := a+s^2*b^2
private def cofactor (a b : ℤ) : 𝓞 L :=
  a^2+(4-s^2)*a*b^2+(s^4-4*s^2-16)*b^4
private theorem product (a b : ℤ) :
    linearFactor a b * cofactor a b = cubic (a : 𝓞 L) ((b:𝓞 L)^2) := by
  unfold linearFactor cofactor cubic s
  linear_combination (b:𝓞 L)^6*(40+40*primeTwo+40*primeTwo^2+60*primeTwo^3+
    16*primeTwo^4+36*primeTwo^5+2*primeTwo^6+10*primeTwo^7+primeTwo^9)*primeTwo_cubic
private theorem two_eq : (2:𝓞 L) = primeTwo*s := by
  unfold s
  linear_combination -primeTwo_cubic
private theorem normalize {a b m : ℤ} (hc : IsCoprime a b) (he : m^2=cubic a (b^2)) :
    ∃ u v : 𝓞 L, linearFactor a b = u*v^2 ∧ v ∣ 2 ∧ reduce u = 1 := by
  rcases Int.even_or_odd a with ha | ha
  · have hb : Odd b := by
      rcases Int.even_or_odd b with h | h
      · have hh := hc.isUnit_of_dvd' ha.two_dvd h.two_dvd
        norm_num [Int.isUnit_iff] at hh
      · exact h
    obtain ⟨c,hc⟩ := four_dvd_even he ha
    refine ⟨(b:𝓞 L)^2+primeTwo^2*c,s,?_,⟨primeTwo,by rw [mul_comm,two_eq]⟩,?_⟩
    · have h4 : (4:𝓞 L) = primeTwo^2*s^2 := by rw [← mul_pow,← two_eq]; norm_num
      unfold linearFactor
      rw [hc]
      push_cast
      linear_combination (c:𝓞 L)*h4
    · simp only [map_add,map_pow,map_mul,reduce_odd hb,reduce_sq_theta,one_pow,zero_mul,add_zero]
  · refine ⟨linearFactor a b,1,by simp,one_dvd _,?_⟩
    simp only [linearFactor,s,map_add,map_mul,map_pow,map_ofNat,reduce_sq_theta,reduce_two,
      reduce_odd ha,zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero]
private theorem coprime {a b m : ℤ} (hc : IsCoprime a b) (he : m^2=cubic a (b^2))
    {u v : 𝓞 L} (huv : linearFactor a b = u*v^2) (hv : v ∣ 2) (hu : reduce u = 1) :
    IsCoprime u (v^2*cofactor a b) := by
  rw [← Ideal.isCoprime_span_singleton_iff]
  apply Ideal.coprime_of_no_prime_ge
  intro P hP hQ hprime
  let R := 𝓞 L ⧸ P
  let f := Ideal.Quotient.mk P
  have h0 : f u = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ((Ideal.span_singleton_le_iff_mem _).mp hP)
  have h1 : f (v^2*cofactor a b) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr ((Ideal.span_singleton_le_iff_mem _).mp hQ)
  by_cases h2 : (2:R) = 0
  · have ht := congrArg f primeTwo_cubic
    have ht0 : f primeTwo = 0 := by simpa [map_ofNat,h2] using ht
    have hd : primeTwo^2 ∣ u-1 := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp
      (show reduce (u-1) = 0 by simp [hu]))
    have hh := map_dvd f hd
    simp [ht0,h0] at hh
  · have hv0 : f v ≠ 0 := by
      intro hz
      have hh := map_dvd f hv
      simp [map_ofNat,h2,hz] at hh
    have hq : f (cofactor a b) = 0 := by simpa [hv0] using h1
    have hl : f (linearFactor a b) = 0 := by simp [huv,h0]
    have hfg : linearFactor a b * cofactor a b = (m:𝓞 L)^2 := by
      rw [product]; unfold cubic at he ⊢; exact_mod_cast he.symm
    have hm : (m:R) = 0 := by
      have hh := congrArg f hfg
      simpa [hl,eq_comm (a := (0:R))] using hh
    apply no_singular hc he h2 hm
    have H : derivative (a:𝓞 L) ((b:𝓞 L)^2) =
        cofactor a b + linearFactor a b*(2*a+(4-s^2)*b^2) := by
      unfold derivative cofactor linearFactor
      ring
    simpa [derivative,hq,hl,map_ofNat] using congrArg f H
private theorem signed_square {a b m : ℤ} (hc : IsCoprime a b) (he : m^2=cubic a (b^2)) :
    ∃ z : 𝓞 L, linearFactor a b = z^2 ∨ linearFactor a b = -(z^2) := by
  obtain ⟨u,v,huv,hv,hu⟩ := normalize hc he
  have hprod : u*(v^2*cofactor a b) = (m:𝓞 L)^2 := by
    rw [← mul_assoc,← huv,product]
    unfold cubic at he ⊢
    exact_mod_cast he.symm
  obtain ⟨w,e,hee⟩ := exists_associated_pow_of_mul_eq_pow' (coprime hc he huv hv hu) hprod
  have hres := congrArg reduce hee
  rw [map_mul,map_pow,hu] at hres
  have h1 : reduce (e:𝓞 L) = 1 := by
    rcases reduce_square w with h | h
    · simp [h] at hres
    · simpa [h] using hres
  obtain ⟨q,hq⟩ := unit_square e h1
  refine ⟨w*q*v,?_⟩
  rcases hq with hq | hq
  · left; rw [huv,← hee,hq]; push_cast; ring
  · right; rw [huv,← hee,hq]; push_cast; ring
/-- Triviality of the two-descent map for the model y²+y=x³+x²−x. -/
theorem rational_square (x y : ℚ) (he : y^2+y=x^3+x^2-x) :
    IsSquare (algebraMap ℚ L (4*x)+(theta^2+2)^2) := by
  let X := 4*x
  let Y := 8*y+4
  have hXY : Y^2 = cubic X 1 := by dsimp [cubic,Y,X]; linear_combination 64*he
  obtain ⟨n,hn,hX,hY⟩ := Submission.Lib.TwoDescentArithmetic.cubic_denominators 4 (-16) 16
    (x := X) (y := Y) (by norm_num; dsimp only [cubic] at hXY; linear_combination hXY)
  let a := X.num
  let b : ℤ := n
  let m := Y.num
  have hb : (b:ℚ) ≠ 0 := by dsimp only [b]; exact_mod_cast hn.ne'
  have hbL : (b:L) ≠ 0 := by dsimp only [b]; exact_mod_cast hn.ne'
  have hx : X = (a:ℚ)/(b:ℚ)^2 := by rw [← X.num_div_den,hX]; push_cast; rfl
  have hy : Y = (m:ℚ)/(b:ℚ)^3 := by rw [← Y.num_div_den,hY]; push_cast; rfl
  have hc : IsCoprime a b := by
    apply IsCoprime.of_isCoprime_of_dvd_right _ (dvd_pow_self b two_ne_zero)
    dsimp only [a,b]
    rw [← Nat.cast_pow,← hX]
    exact Int.isCoprime_iff_nat_coprime.mpr X.reduced
  have h' : m^2 = cubic a (b^2) := by
    have H := hXY
    rw [hx,hy] at H
    unfold cubic at H ⊢
    field_simp at H
    exact_mod_cast (show (m:ℚ)^2=(a:ℚ)^3+4*(a:ℚ)^2*(b:ℚ)^2-16*(a:ℚ)*((b:ℚ)^2)^2+
      16*((b:ℚ)^2)^3 by linear_combination H)
  obtain ⟨z,hz⟩ := signed_square hc h'
  let H := algebraMap ℚ L X+(theta^2+2)^2
  have hH : H*(b:L)^2 = (linearFactor a b : L) := by
    dsimp only [H,linearFactor]
    rw [hx]
    push_cast
    change ((a:L)/(b:L)^2+(theta^2+2)^2)*(b:L)^2 = (a:L)+(theta^2+2)^2*(b:L)^2
    field_simp
  let t : L := z/b
  have ht : H = t^2 ∨ H = -(t^2) := by
    dsimp only [t]; rcases hz with hz | hz
    · left; rw [hz] at hH; field_simp; exact hH
    · right; rw [hz] at hH; push_cast at hH; field_simp; exact hH
  change IsSquare H
  rcases ht with ht | ht
  · exact ⟨t,by simpa [sq] using ht⟩
  · have hh : Algebra.norm ℚ H = Y^2 := by
      have hh := norm_shift X 1
      simp only [map_one,one_mul] at hh
      dsimp only [H]; rw [hh,hXY]; rfl
    have hm : Algebra.norm ℚ (-1:L) = -1 := by
      have h := Algebra.norm_algebraMap (S := L) (-1:ℚ)
      norm_num [dim] at h
      exact h
    rw [ht,neg_eq_neg_one_mul,map_mul,hm,map_pow] at hh
    have h0 : Algebra.norm ℚ t = 0 := by nlinarith [sq_nonneg Y,sq_nonneg (Algebra.norm ℚ t)]
    exact ⟨0,by simpa [Algebra.norm_eq_zero_iff.mp h0] using ht⟩
end
end Conductor35
end Submission.Obl.Mazur__conductor_thirtyfive_quotient_points
