import Mathlib
namespace Submission.Obl.Mazur__normalized_finite_j_open_smooth.FiveMap
open Polynomial
open scoped Polynomial
variable {R : Type*} [CommRing R]
def cubic (a b x z : R) := x^3 + a*x*z^2 + b*z^3
def tangent (a x z : R) := 3*x^2 + a*z^2
def three (a b x z : R) := 12*x*cubic a b x z - (tangent a x z)^2
def four (a b x z : R) := 2*(tangent a x z * three a b x z - 8*(cubic a b x z)^2)
def five (a b x z : R) := 16*(cubic a b x z)^2*four a b x z - (three a b x z)^3
def num (a b x z : R) :=
  x*(five a b x z)^2 -
    4*cubic a b x z * three a b x z * four a b x z * (five a b x z - (four a b x z)^2)
def den (a b x z : R) := z*(five a b x z)^2
theorem at_infinity (a b x : R) : num a b x 0 = x^25 ∧ den a b x 0 = 0 := by
  simp [num, den, five, four, three, cubic, tangent]
  ring
theorem homogeneous_pair (a b x z t : R) :
    num a b (t*x) (t*z) = t^25 * num a b x z ∧
    den a b (t*x) (t*z) = t^25 * den a b x z := by
  have h₁ : cubic a b (t*x) (t*z) = t^3*cubic a b x z := by unfold cubic; ring
  have h₂ : tangent a (t*x) (t*z) = t^2*tangent a x z := by unfold tangent; ring
  have h₃ : three a b (t*x) (t*z) = t^4*three a b x z := by unfold three; rw [h₁,h₂]; ring
  have h₄ : four a b (t*x) (t*z) = t^6*four a b x z := by unfold four; rw [h₁,h₂,h₃]; ring
  have h₅ : five a b (t*x) (t*z) = t^12*five a b x z := by unfold five; rw [h₁,h₃,h₄]; ring
  constructor
  · unfold num
    rw [h₁,h₃,h₄,h₅]
    ring
  · unfold den
    rw [h₅]
    ring
/-- The numerator and denominator do not simultaneously vanish on the Kummer line. -/
theorem no_base_point {K : Type*} [Field K] [NeZero (2:K)] {a b x z : K}
    (hΔ : 4*a^3 + 27*b^2 ≠ 0) (hxz : x ≠ 0 ∨ z ≠ 0) :
    num a b x z ≠ 0 ∨ den a b x z ≠ 0 := by
  by_cases hz : z = 0
  · subst z
    exact Or.inl (by rw [(at_infinity ..).1]; exact pow_ne_zero _ (hxz.resolve_right (not_not.mpr rfl)))
  let s := x / z
  have hx : x = z*s := by dsimp [s]; field_simp
  have hn : num a b x z = z^25*num a b s 1 := by
    simpa only [mul_one, ← hx] using (homogeneous_pair a b s 1 z).1
  have hd : den a b x z = z^25*den a b s 1 := by
    simpa only [mul_one, ← hx] using (homogeneous_pair a b s 1 z).2
  rw [hn, hd]
  simp only [ne_eq, mul_eq_zero, pow_eq_zero_iff (by decide : 25 ≠ 0), hz, false_or]
  by_contra! H
  obtain ⟨hN,hD⟩ := H
  have hw : five a b s 1 = 0 := by simpa [den] using hD
  have hu : cubic a b s 1 = 0 ∨ three a b s 1 = 0 ∨ four a b s 1 = 0 := by
    by_contra! h
    simp [num, hw, h.1, h.2.1, h.2.2, show (4:K) ≠ 0 by
      simpa [show (4:K)=(2:K)^2 by ring] using pow_ne_zero 2 (NeZero.ne (2:K))] at hN
  have hg : cubic a b s 1 = 0 := by
    by_contra hg
    have h16 : (16:K) ≠ 0 := by rw [show (16:K) = 2^4 by ring]; exact pow_ne_zero _ (NeZero.ne (2:K))
    have hu₀ : three a b s 1 = 0 := by
      rcases hu.resolve_left hg with h | h
      · exact h
      · simpa [five,h] using hw
    have hv₀ : four a b s 1 = 0 := by
      simpa [five,hu₀,h16,hg] using hw
    have h : 16*(cubic a b s 1)^2 = 0 := by
      unfold four at hv₀
      linear_combination 2*tangent a s 1 * hu₀ - hv₀
    simp [h16,hg] at h
  have ht : tangent a s 1 = 0 := by
    simpa [five, three, hg] using hw
  simp only [cubic, tangent, one_pow, mul_one] at hg ht
  have ha : a = -3*s^2 := by linear_combination ht
  have hb : b = 2*s^3 := by linear_combination hg - s*ht
  exact hΔ (by rw [ha,hb]; ring)
/-- Polynomial numerators and denominators of the iterates at the affine coordinate. -/
noncomputable def orbit (a b : R) : ℕ → R[X] × R[X]
  | 0 => (X, 1)
  | n+1 => let P := orbit a b n
           (num (C a) (C b) P.1 P.2, den (C a) (C b) P.1 P.2)
noncomputable def periodicPolynomial (a b : R) (n : ℕ) : R[X] :=
  (orbit a b n).1 - X*(orbit a b n).2
theorem map_num {S : Type*} [CommRing S] (f : R →+* S) (a b x z : R) :
    f (num a b x z) = num (f a) (f b) (f x) (f z) := by
  simp only [num, five, four, three, cubic, tangent, map_add, map_mul, map_sub, map_pow, map_ofNat]
theorem map_den {S : Type*} [CommRing S] (f : R →+* S) (a b x z : R) :
    f (den a b x z) = den (f a) (f b) (f x) (f z) := by
  simp only [den, five, four, three, cubic, tangent, map_add, map_mul, map_sub, map_pow, map_ofNat]
theorem map_orbit {S : Type*} [CommRing S] (f : R →+* S) (a b : R) (n : ℕ) :
    ((orbit a b n).1.map f, (orbit a b n).2.map f) = orbit (f a) (f b) n := by
  induction n with
  | zero => simp [orbit]
  | succ n ih =>
    have hx : (orbit a b n).1.map f = _ := congrArg Prod.fst ih
    have hz : (orbit a b n).2.map f = _ := congrArg Prod.snd ih
    change (mapRingHom f (num _ _ _ _), mapRingHom f (den _ _ _ _)) = _
    simp only [map_num,map_den,coe_mapRingHom,map_C,hx,hz,orbit]
theorem map_periodic {S : Type*} [CommRing S] (f : R →+* S) (a b : R) (n : ℕ) :
    (periodicPolynomial a b n).map f = periodicPolynomial (f a) (f b) n := by
  have h := map_orbit f a b n
  simpa only [periodicPolynomial, Polynomial.map_sub, Polynomial.map_mul, map_X] using
    congrArg (fun t : S[X] × S[X] => t.1-X*t.2) h
theorem orbit_nonzero {K : Type*} [Field K] [NeZero (2:K)] (f : R[X] →+* K)
    {a b : R} (hΔ : 4 * f (C a)^3 + 27 * f (C b)^2 ≠ 0) (n : ℕ) :
    f (orbit a b n).1 ≠ 0 ∨ f (orbit a b n).2 ≠ 0 := by
  induction n with
  | zero => exact Or.inr (by simp [orbit])
  | succ n ih =>
    simp only [orbit, map_num, map_den]
    exact no_base_point hΔ ih
end Submission.Obl.Mazur__normalized_finite_j_open_smooth.FiveMap
