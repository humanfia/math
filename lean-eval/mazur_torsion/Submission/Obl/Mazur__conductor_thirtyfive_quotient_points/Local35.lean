import Mathlib
namespace Submission.Obl.Mazur__conductor_thirtyfive_quotient_points
namespace Conductor35
def cubic {R : Type*} [CommRing R] (a n : R) := a^3+4*a^2*n-16*a*n^2+16*n^3
def derivative {R : Type*} [CommRing R] (a n : R) := 3*a^2+8*a*n-16*n^2
private theorem no_lift {R : Type*} [CommRing R] [IsDomain R] {p : ℕ} (hp : p.Prime)
    (hchar : (p:R) = 0)
    (test : ∀ a b : ZMod (p^2), cubic a (b^2) = 0 →
      (p : ZMod (p^2))*derivative a (b^2) = 0 → (p : ZMod (p^2))*b = 0)
    {a b m : ℤ} (hb : (b : R) ≠ 0) (h : m^2 = cubic a (b^2)) (hm : (m:R) = 0)
    (hd : derivative (a:R) ((b : R)^2) = 0) : False := by
  let : CharP R p := (CharP.charP_iff_prime_eq_zero hp).mpr hchar
  obtain ⟨k,hk⟩ := (CharP.intCast_eq_zero_iff R p m).mp hm
  obtain ⟨l,hl⟩ := (CharP.intCast_eq_zero_iff R p (derivative a (b^2))).mp (by
    simpa [derivative] using hd)
  have pz : (p:ZMod (p^2))^2 = 0 := by rw [← Nat.cast_pow,ZMod.natCast_self]
  have hf : cubic (a:ZMod (p^2)) ((b:ZMod (p^2))^2) = 0 := by
    have h' := congrArg (Int.castRingHom (ZMod (p^2))) h.symm
    rw [hk] at h'
    simpa [cubic,mul_pow,pz] using h'
  have h' := congrArg (Int.castRingHom (ZMod (p^2))) hl
  have hd' : derivative (a : ZMod (p^2)) ((b : ZMod (p^2))^2) = p*(l : ZMod (p^2)) := by
    simpa [derivative] using h'
  have hh := test (a : ZMod (p^2)) b hf (by rw [hd',← mul_assoc,← sq,pz,zero_mul])
  have hb' : (p:ℤ)^2 ∣ (p:ℤ)*b := by
    rw [← Nat.cast_pow]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    simpa using hh
  rw [sq] at hb'
  have hp' : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨q,hq⟩ := hb'
  apply hb ((CharP.intCast_eq_zero_iff R p _).mpr ⟨q, mul_left_cancel₀ hp' ?_⟩)
  linear_combination hq
/-- At the odd primes a primitive affine point cannot specialize to a repeated
root of the two-division cubic. Only 5 and 7 divide its odd discriminant, and
the repeated root at each of these primes does not lift modulo its square. -/
theorem no_singular {R : Type*} [CommRing R] [IsDomain R]
    {a b m : ℤ} (hc : IsCoprime a b) (h : m^2 = cubic a (b^2))
    (h2 : (2:R) ≠ 0) (hm : (m:R) = 0) (hd : derivative (a:R) ((b:R)^2) = 0) : False := by
  have hf : cubic (a:R) ((b:R)^2) = 0 := by
    have h' := congrArg (Int.castRingHom R) h
    simpa [cubic,hm] using h'.symm
  have hb : (b:R) ≠ 0 := by
    intro hz
    have ha : (a:R)=0 := by simpa [cubic,hz] using hf
    exact not_isCoprime_zero_zero (by simpa [ha,hz] using hc.map (Int.castRingHom R))
  have hdisc : (2:R)^4*5*7*(b:R)^8 = 0 := by
    unfold cubic at hf
    unfold derivative at hd
    linear_combination (103*(b:R)^2+24*a)*hf + (68*(b:R)^4-45*a*b^2-8*a^2)*hd
  have hp : (5:R)=0 ∨ (7:R)=0 := by simpa [h2,hb,mul_eq_zero] using hdisc
  rcases hp with hp | hp
  · exact no_lift (p := 5) (by decide) (by exact_mod_cast hp) (by decide +kernel) hb h hm hd
  · exact no_lift (p := 7) (by decide) (by exact_mod_cast hp) (by decide +kernel) hb h hm hd
theorem four_dvd_even {a b m : ℤ} (h : m^2 = cubic a (b^2)) (ha : Even a) : 4 ∣ a := by
  obtain ⟨k,hk⟩ := ha
  rcases Int.even_or_odd k with ⟨l,hl⟩ | ⟨l,hl⟩
  · exact ⟨l,by omega⟩
  · have he : a = 4*l+2 := by omega
    rw [he] at h
    have hh := congrArg (Int.castRingHom (ZMod 16)) h
    simp only [cubic,map_pow,map_add,map_mul,map_ofNat,map_sub] at hh
    exact False.elim ((show ∀ a b m : ZMod 16, m^2 ≠ cubic (4*a+2) (b^2) by decide) _ _ _ hh)
end Conductor35
end Submission.Obl.Mazur__conductor_thirtyfive_quotient_points
