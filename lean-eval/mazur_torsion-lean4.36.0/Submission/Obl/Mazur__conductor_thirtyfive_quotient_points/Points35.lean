import Submission.Obl.Mazur__conductor_thirtyfive_quotient_points.Halves35
import Submission.Obl.Mazur__conductor_thirtyfive_quotient_points.ThreeQuotient
namespace Submission.Obl.Mazur__conductor_thirtyfive_quotient_points
namespace Conductor35
open Submission.Lib.TwoDescentArithmetic
private def num {R : Type*} [CommRing R] (a b : R) := a^4+2*a^2*b^2-2*a*b^3
private def den {R : Type*} [CommRing R] (a b : R) := 4*a^3*b+4*a^2*b^2-4*a*b^3+b^4
private theorem cannot_cancel {p : ℕ} (hp : p.Prime)
    (test : ∀ a b : ZMod (p^2), (p : ZMod (p^2))*num a b = 0 →
      den a b = 0 → (p : ZMod (p^2))*b = 0)
    {a b : ℤ} (hb : (b:ZMod p) ≠ 0) (hn : (p:ℤ) ∣ num a b)
    (hd : (p:ℤ) ∣ den a b) (hs : IsSquare (den a b)) : False := by
  have hp' : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  obtain ⟨m,hm⟩ := hs
  have hm' : (p:ℤ) ∣ m := (hp'.dvd_mul.mp (hm ▸ hd)).elim id id
  obtain ⟨k,hk⟩ := hm'
  obtain ⟨u,hu⟩ := hn
  have pz : (p:ZMod (p^2))^2 = 0 := by rw [← Nat.cast_pow,ZMod.natCast_self]
  have hD : den (a:ZMod (p^2)) b = 0 := by
    have h := congrArg (Int.castRingHom (ZMod (p^2))) hm
    rw [hk,← sq,mul_pow] at h
    simpa [den,pz] using h
  have hN : num (a:ZMod (p^2)) b = p*(u : ZMod (p^2)) := by
    simpa [num] using congrArg (Int.castRingHom (ZMod (p^2))) hu
  have hh := test a b (by rw [hN,← mul_assoc,← sq,pz,zero_mul]) hD
  have hd' : (p:ℤ)^2 ∣ (p:ℤ)*b := by
    rw [← Nat.cast_pow]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    simpa using hh
  obtain ⟨k,hk⟩ := hd'
  apply hb ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr ⟨k, mul_left_cancel₀ hp'.ne_zero ?_⟩)
  linear_combination hk
private theorem coprime_duplicate {a b : ℤ} (hc : IsCoprime a b) (hs : IsSquare (den a b)) :
    IsCoprime (num a b) (den a b) := by
  rw [Int.isCoprime_iff_nat_coprime]
  by_contra h
  obtain ⟨p,hp,h1,h2⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  let : Fact p.Prime := ⟨hp⟩
  have hn : (p:ℤ) ∣ num a b := Int.natAbs_dvd_natAbs.mp (by simpa using h1)
  have hd : (p:ℤ) ∣ den a b := Int.natAbs_dvd_natAbs.mp (by simpa using h2)
  have hN : num (a:ZMod p) b = 0 := by
    simpa [num] using (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hn
  have hD : den (a:ZMod p) b = 0 := by
    simpa [den] using (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hd
  have hb : (b:ZMod p) ≠ 0 := by
    intro hz
    have ha : (a:ZMod p) = 0 := by simpa [num,hz] using hN
    exact (not_isCoprime_zero_zero (R := ZMod p)) (by simpa [ha,hz] using hc.map (Int.castRingHom (ZMod p)))
  have hh : (5:ZMod p)*7*(b:ZMod p)^7 = 0 := by
    unfold num at hN
    unfold den at hD
    linear_combination (-80*(b:ZMod p)^3+32*a*b^2+48*a^2*b)*hN+
      (35*(b:ZMod p)^3-20*a*b^2+4*a^2*b-12*a^3)*hD
  have h57 : (5:ZMod p) = 0 ∨ (7:ZMod p) = 0 :=
    mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (pow_ne_zero 7 hb))
  rcases h57 with h5 | h7
  · have hp5 : p ∣ 5 := (ZMod.natCast_eq_zero_iff 5 p).mp (by simpa using h5)
    have h := (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hp5
    obtain rfl : p = 5 := h.resolve_left hp.ne_one
    exact cannot_cancel hp (by decide +kernel) hb hn hd hs
  · have hp7 : p ∣ 7 := (ZMod.natCast_eq_zero_iff 7 p).mp (by simpa using h7)
    have h := (Nat.dvd_prime (by decide : Nat.Prime 7)).mp hp7
    obtain rfl : p = 7 := h.resolve_left hp.ne_one
    exact cannot_cancel hp (by decide +kernel) hb hn hd hs
/-- The fourth-degree duplication polynomials increase the naïve height at
every nonzero rational abscissa. The denominator is a sum of positive terms
when the numerator of the abscissa is positive. -/
private theorem grow {a b : ℤ} (ha : a ≠ 0) (hb : 0 < b) :
    max |a| b < max |num a b| (den a b) := by
  have hb' : 1 ≤ b := hb
  rcases lt_or_gt_of_ne ha with ha | ha
  · apply lt_of_lt_of_le _ (le_max_left ..)
    apply lt_of_lt_of_le _ (le_abs_self _)
    rw [abs_of_neg ha]
    have h1 := le_self_pow₀ (show 1 ≤ -a by omega) (by decide : 4 ≠ 0)
    have h2 := le_self_pow₀ hb' (by decide : 3 ≠ 0)
    have h3 : 0 ≤ 2*a^2*b^2 := by positivity
    have h4 : b^3 ≤ -a*b^3 := le_mul_of_one_le_left (by positivity) (by omega)
    unfold num
    apply max_lt <;> nlinarith
  · apply lt_of_lt_of_le _ (le_max_right ..)
    rw [abs_of_pos ha]
    have h1 := le_self_pow₀ (show 1 ≤ a by omega) (by decide : 3 ≠ 0)
    have hab : a^3 ≤ a^3*b := le_mul_of_one_le_right (by positivity) hb'
    have hba : b ≤ a^3*b := le_mul_of_one_le_left (by omega) (by nlinarith)
    have hsq : 0 ≤ b^2*(2*a-b)^2 := by positivity
    unfold den
    apply max_lt <;> nlinarith
private theorem height_half {z w x : ℚ} (hz : z ≠ 0) (hw : w^2+w=z^3+z^2-z)
    (hx : z^4+2*z^2-2*z=x*(4*z^3+4*z^2-4*z+1)) : ratHeight z < ratHeight x := by
  let a := z.num
  let b : ℤ := z.den
  have hb : 0 < b := Int.natCast_pos.mpr z.den_pos
  have hbq : (b:ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have ha : a ≠ 0 := Rat.num_ne_zero.mpr hz
  have hrat : z = (a:ℚ)/b := z.num_div_den.symm
  have hs : IsSquare (den a b) := Rat.isSquare_intCast_iff.mp (by
    refine ⟨(2*w+1)*(b:ℚ)^2,?_⟩
    dsimp only [den]; push_cast
    rw [hrat] at hw
    field_simp at hw
    linear_combination -4*(b:ℚ)*hw)
  have hc := coprime_duplicate (Int.isCoprime_iff_nat_coprime.mpr z.reduced) (a := a) (b := b) hs
  have hND : ((num a b : ℤ) : ℚ) = x*(den a b : ℤ) := by
    dsimp only [den,num]; push_cast
    rw [hrat] at hx
    field_simp at hx
    linear_combination hx
  have hpos : 0 < den a b := by
    obtain ⟨m,hm⟩ := hs
    apply lt_of_le_of_ne (hm ▸ mul_self_nonneg m)
    intro h
    have hN : num a b = 0 := by
      exact_mod_cast (show ((num a b : ℤ) : ℚ) = 0 by simpa [h.symm] using hND)
    obtain ⟨i,j,he⟩ := hc
    simp [h.symm,hN] at he
  have he : x = ((num a b : ℤ) : ℚ)/(den a b : ℤ) := (eq_div_iff (by exact_mod_cast hpos.ne')).mpr hND.symm
  have hred := Int.isCoprime_iff_nat_coprime.mp hc
  change max |a| b < max |x.num| x.den
  rw [he,Rat.num_div_eq_of_coprime hpos hred,Rat.den_div_eq_of_coprime hpos hred]
  exact grow ha hb
theorem minimal_points (x y : ℚ) (he : y^2+y=x^3+x^2-x) : x = 0 := by
  induction h : (ratHeight x).toNat using Nat.strong_induction_on generalizing x y with
  | ind k ih =>
    obtain ⟨z,w,hw,hz⟩ := predecessor x y he
    by_cases hzero : z = 0
    · simpa [hzero] using hz.symm
    · have hl := height_half hzero hw hz
      have hn : 0 ≤ ratHeight z := (abs_nonneg _).trans (le_max_left ..)
      have hl' : (ratHeight z).toNat < k := by omega
      exact False.elim (hzero (ih _ hl' z w hw rfl))
end Conductor35
/-- The rational affine points on the elliptic quotient of the level-35 curve
have abscissa zero. -/
theorem rational_points_35 (x y : ℚ) (he : y^2+(4*x+7)*y=x^3) : x=0 := by
  by_contra hx
  obtain ⟨u,v,hu,he'⟩ := conductor35_image hx he
  exact hu (Conductor35.minimal_points u v he')
end Submission.Obl.Mazur__conductor_thirtyfive_quotient_points
