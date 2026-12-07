import Submission.Obl.Mazur__level_twentyFive_quintic.LocalFive
import Submission.Obl.Mazur__level_twentyFive_quintic.Ramification
namespace Submission.Obl.Mazur__level_twentyFive_quintic
/-- The branch forms are coprime when the parameter reduces to zero or
infinity modulo five. -/
theorem quartics_coprime {a b : ℤ} (hab : IsCoprime a b)
    (h5 : (5:ℤ) ∣ a ∨ (5:ℤ) ∣ b) : IsCoprime (quarticA a b) (quarticB a b) := by
  apply Int.isCoprime_iff_nat_coprime.mpr
  apply Nat.coprime_of_dvd
  intro p hp hA hB
  have : Fact p.Prime := ⟨hp⟩
  have hdA : (p:ℤ) ∣ quarticA a b := Int.ofNat_dvd_left.mpr hA
  have hdB : (p:ℤ) ∣ quarticB a b := Int.ofNat_dvd_left.mpr hB
  have pp := Nat.prime_iff_prime_int.mp hp
  have hm : (quarticA (a:ZMod p) (b:ZMod p)) = 0 := by
    simpa [quarticA] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdA
  have cop (h₁ : (a : ZMod p) = 0) (h₂ : (b : ZMod p) = 0) : False :=
    pp.not_isUnit (hab.isUnit_of_dvd' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h₁)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h₂))
  have hnb : ¬ (p:ℤ) ∣ b := by
    intro hh
    have h₀ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hh
    exact cop (by simpa [quarticA,h₀] using hm) h₀
  have hd : (p:ℤ) ∣ 25*b^7 := quartic_bezout a b ▸
    dvd_add (dvd_mul_of_dvd_right hdA _) (dvd_mul_of_dvd_right hdB _)
  have h25 := (pp.dvd_mul.mp hd).resolve_right (fun ht => hnb (pp.dvd_of_dvd_pow ht))
  have hpf := pp.dvd_of_dvd_pow (show (p:ℤ) ∣ 5^2 from h25)
  have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp (show p ∣ 5 by exact_mod_cast hpf)
  subst p
  obtain a5 | b5 := h5
  · have h₀ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr a5
    exact cop h₀ (by simpa [quarticA,h₀] using hm)
  · exact hnb b5
/-- Both branch quartics at a primitive rational solution are integer fifth
powers. -/
theorem quintic_quartic_fifths {h z : ℚ} (hh : h ≠ 0)
    (hf : let N := z^2-(h^3+h+1)*z+h
          let D := (h^2-h+1)*z-h
          h^3*z*N^2+((1-h^5)*z-h)*N*D = h*z*(z-h)*D^2) :
    ∃ u v : ℤ, quarticA h.num (h.den : ℤ) = u^5 ∧ quarticB h.num (h.den : ℤ) = v^5 := by
  let a := h.num
  let b : ℤ := h.den
  have ha : a ≠ 0 := Rat.num_ne_zero.mpr hh
  have hb : (b : ℚ) ≠ 0 := by dsimp only [b]; positivity
  have hB : 0 < quarticB a b := by
    rw [show quarticB a b = quarticA b (-a) by unfold quarticA quarticB; ring]
    exact quartic_pos (neg_ne_zero.mpr ha)
  have hcop := Int.isCoprime_iff_nat_coprime.mp <| quartics_coprime h.isCoprime_num_den
    (five_dvd_num_or_den hf)
  obtain ⟨r,hr⟩ := quintic_quartic_ratio hh hf
  have hd : r^5 = (quarticA a b : ℤ) / ((quarticB a b : ℤ) : ℚ) := by
    rw [hr,show h = (a:ℚ)/b from h.num_div_den.symm]
    unfold quarticA quarticB
    push_cast
    field_simp
  have h₁ := Rat.num_div_eq_of_coprime hB hcop
  have h₂ := Rat.den_div_eq_of_coprime hB hcop
  rw [← hd,Rat.num_pow] at h₁
  rw [← hd,Rat.den_pow,Nat.cast_pow] at h₂
  exact ⟨r.num,r.den,h₁.symm,h₂.symm⟩
end Submission.Obl.Mazur__level_twentyFive_quintic
