import Mathlib
namespace Submission.Obl.Mazur__x1_18_rational_abscissas
variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
open UniqueFactorizationMonoid
omit [IsDomain R] [IsPrincipalIdealRing R] in
private theorem factors_of_flex_equation {x y w b : R}
    (prim : ∀ q, Prime q → q ∣ x → q ∣ y → q ∣ w → False)
    (h : x^3 = y*(y+3*x+b*w)*w) {q : R} (hq : Prime q) :
    (q ∣ w → ¬q ∣ y ∧ ¬q ∣ y+3*x+b*w) ∧
    (q ∣ y → q ∣ x ∧ ¬q ∣ w) ∧ (q ∣ y → q ∣ y+3*x+b*w → q ∣ b) := by
  have xofw (hw : q ∣ w) : q ∣ x :=
    hq.dvd_of_dvd_pow (h ▸ dvd_mul_of_dvd_right hw _)
  have xofy (hy : q ∣ y) : q ∣ x :=
    hq.dvd_of_dvd_pow (h ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hy _) _)
  have yw (hy : q ∣ y) (hw : q ∣ w) := prim q hq (xofy hy) hy hw
  refine ⟨fun hw => ⟨fun hy => yw hy hw, ?_⟩, fun hy => ⟨xofy hy, yw hy⟩, ?_⟩
  · intro hz
    exact yw ((dvd_add_left (dvd_mul_of_dvd_right (xofw hw) 3)).mp
      ((dvd_add_left (dvd_mul_of_dvd_right hw b)).mp hz)) hw
  · intro hy hz
    exact (hq.dvd_mul.mp ((dvd_add_right (dvd_add hy (dvd_mul_of_dvd_right (xofy hy) 3))).mp hz)).resolve_right (yw hy)
/-- Except at the single prime dividing b, the ordinate of a primitive
projective point has cube numerator and denominator up to units. -/
theorem projective_flex_support {x y w b p : R} (hp : Prime p)
    (hb : ∀ q : R, Prime q → q ∣ b → Associated q p)
    (hyn : y ≠ 0) (hwn : w ≠ 0) (prim : ∀ q, Prime q → q ∣ x → q ∣ y → q ∣ w → False)
    (h : x^3 = y*(y+3*x+b*w)*w) :
    ∃ (a d : R) (u v : Rˣ), y = p^multiplicity p y*a^3*u ∧ w = d^3*v := by
  let z := y+3*x+b*w
  have fac := fun (q : R) (hq : Prime q) => factors_of_flex_equation prim h hq
  have hwrel : IsCoprime w (y*z) := by
    apply IsRelPrime.isCoprime ((isRelPrime_iff_no_prime_factors hwn).mpr ?_)
    intro q hw hyz hq
    exact (hq.dvd_mul.mp hyz).elim ((fac q hq).1 hw).1 ((fac q hq).1 hw).2
  obtain ⟨d,v,hv⟩ := exists_associated_pow_of_mul_eq_pow' hwrel (h.trans (mul_comm ..)).symm
  obtain ⟨c,hc,hpc⟩ := (hp.finiteMultiplicity_iff_ne_zero.mpr hyn).exists_eq_pow_mul_and_not_dvd
  have hcn : c ≠ 0 := fun hc0 => hpc (hc0 ▸ dvd_zero p)
  have hc1 : IsCoprime c (p^(multiplicity p y)*z*w) := by
    apply IsRelPrime.isCoprime ((isRelPrime_iff_no_prime_factors hcn).mpr ?_)
    intro q hqc hqzw hq
    have hqy : q ∣ y := hqc.trans (hc ▸ dvd_mul_left c _)
    rcases hq.dvd_mul.mp hqzw with hqz | hqw
    · rcases hq.dvd_mul.mp hqz with hqp | hqz
      · exact hpc ((hq.irreducible.associated_of_dvd hp.irreducible (hq.dvd_of_dvd_pow hqp)).dvd_iff_dvd_left.mp hqc)
      · exact hpc ((hb q hq ((fac q hq).2.2 hqy hqz)).dvd_iff_dvd_left.mp hqc)
    · exact (fac q hq).2.1 hqy |>.2 hqw
  obtain ⟨a,u,hu⟩ := exists_associated_pow_of_mul_eq_pow' hc1 (c := x) (k := 3) (by
    rw [h]
    change c*(p^multiplicity p y*z*w) = y*z*w
    conv_rhs => rw [hc]
    ring)
  refine ⟨a,d,u,v,?_,hv.symm⟩
  calc y = _ := hc
       _ = _ := by rw [← hu]; ring
theorem multiple_three_at_ramified_prime {x y w p : R} (hp : Prime p)
    (hthree : Associated (3 : R) (p^6)) (hyn : y ≠ 0)
    (hxn : x ≠ 0) (prim : ∀ q, Prime q → q ∣ x → q ∣ y → q ∣ w → False)
    (h : x^3 = y*(y+3*x+3*w)*w) : 3 ∣ multiplicity p y := by
  by_cases hy : p ∣ y
  swap
  · simp [multiplicity_eq_zero_of_not_dvd hy]
  obtain ⟨hx,hw⟩ := (factors_of_flex_equation prim h hp).2.1 hy
  have hxw : ¬ p ∣ x+w := fun hd => hw ((dvd_add_right hx).mp hd)
  have hxwn : x+w ≠ 0 := fun he => hxw (he ▸ dvd_zero p)
  have h3n : (3 : R) ≠ 0 := hthree.ne_zero_iff.mpr (pow_ne_zero _ hp.ne_zero)
  let d := 3*(x+w)
  have hd : multiplicity p d = 6 := by
    rw [show d = 3*(x+w) by rfl, multiplicity_mul hp
      (hp.finiteMultiplicity_iff_ne_zero.mpr (mul_ne_zero h3n hxwn)),
      multiplicity_eq_zero_of_not_dvd hxw, add_zero, multiplicity_eq_of_associated_right hthree,
      multiplicity_pow_self_of_prime hp]
  by_cases he : multiplicity p y = 6
  · simp [he]
  have hsum := multiplicity_add_eq_min (hp.finiteMultiplicity_iff_ne_zero.mpr hyn)
    (hp.finiteMultiplicity_iff_ne_zero.mpr (mul_ne_zero h3n hxwn)) (hd ▸ he)
  have heq : x^3 = y*(y+d)*w := by simpa [d,mul_add,add_assoc] using h
  have hn : y*(y+d)*w ≠ 0 := heq ▸ pow_ne_zero _ hxn
  have hv := congrArg (multiplicity p) heq
  rw [multiplicity_pow hp,multiplicity_mul hp (hp.finiteMultiplicity_iff_ne_zero.mpr hn),
    multiplicity_mul hp (hp.finiteMultiplicity_iff_ne_zero.mpr (left_ne_zero_of_mul hn)),
    multiplicity_eq_zero_of_not_dvd hw,hsum,hd] at hv
  omega
end Submission.Obl.Mazur__x1_18_rational_abscissas
