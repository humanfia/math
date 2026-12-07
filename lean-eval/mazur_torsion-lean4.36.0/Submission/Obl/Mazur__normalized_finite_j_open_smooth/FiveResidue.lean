import Submission.Obl.Mazur__normalized_finite_j_open_smooth.FiveMap
namespace Submission.Obl.Mazur__normalized_finite_j_open_smooth.FiveMap
open Polynomial
open scoped Polynomial
variable {R : Type*} [CommRing R] [CharP R 5]
private def residualNum (a b t u : R) :=
  t^5 + 4*a*b*t^4*u + (3*a^2*b^2 + 4*a^5)*t^3*u^2 + 2*a^6*b*t^2*u^3 +
    (3*a^7*b^2 + 4*a^10 + 3*a*b^6)*t*u^4 + (4*a^11*b + 3*a^2*b^7)*u^5
private def residualDen (a b t u : R) :=
  u*(2*a*t^2 + 4*a^2*b*t*u + (a^6 + 3*a^3*b^2 + 4*b^4)*u^2)^2
set_option maxHeartbeats 1200000 in
private theorem num_char_five (a b x z : R) :
    num a b x z = residualNum a b (x^5) (z^5) := by
  unfold num five four three tangent cubic residualNum
  apply sub_eq_zero.mp
  ring_nf
  reduce_mod_char!
set_option maxHeartbeats 1200000 in
private theorem den_char_five (a b x z : R) :
    den a b x z = residualDen a b (x^5) (z^5) := by
  unfold den five four three tangent cubic residualDen
  apply sub_eq_zero.mp
  ring_nf
  reduce_mod_char!
private theorem fifth_derivative (q : R[X]) : derivative (q^5) = 0 := by
  rw [derivative_pow]
  have h : (5 : R) = 0 := CharP.cast_eq_zero R 5
  simp [h]
theorem periodic_derivative (a b : R) (n : ℕ) :
    derivative (periodicPolynomial a b (n+1)) = -(orbit a b (n+1)).2 := by
  dsimp only [periodicPolynomial,orbit]
  rw [num_char_five, den_char_five]
  let P := orbit a b n
  let t := P.1^5
  let u := P.2^5
  have ht : derivative t = 0 := fifth_derivative _
  have hu : derivative u = 0 := fifth_derivative _
  change derivative (residualNum (C a) (C b) t u - X*residualDen (C a) (C b) t u) = _
  simp [residualNum, residualDen, derivative_mul, derivative_pow, ht, hu, t, u, P]
/-- For a nonsingular short Weierstrass family in characteristic five,
the polynomial of finite fixed points of the (n+1)st iterate is separable. -/
theorem periodic_separable (a b : R) (hΔ : IsUnit (4*a^3 + 27*b^2)) (n : ℕ) :
    (periodicPolynomial a b (n+1)).Separable := by
  rw [separable_def, periodic_derivative]
  apply IsCoprime.neg_right
  by_contra h
  obtain ⟨m, hm, hpd⟩ := Ideal.exists_le_maximal (Ideal.span
    {periodicPolynomial a b (n+1), (orbit a b (n+1)).2}) (by
      intro he
      apply h
      rwa [← Ideal.isCoprime_span_singleton_iff, Ideal.isCoprime_iff_sup_eq, ← Ideal.span_union, Set.singleton_union])
  let : Field (R[X] ⧸ m) := Ideal.Quotient.field m
  let f := Ideal.Quotient.mk m
  have h5 : (5 : R[X] ⧸ m) = 0 :=
    by
      have he := congrArg f (CharP.cast_eq_zero R[X] 5)
      rw [map_natCast, map_zero] at he
      exact_mod_cast he
  let : NeZero (2 : R[X] ⧸ m) := ⟨fun h₂ => one_ne_zero (α := R[X] ⧸ m) (by
    linear_combination h5 - 2 * h₂)⟩
  have hD : f (orbit a b (n+1)).2 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (hpd (Ideal.subset_span (by simp)))
  have hp : f (periodicPolynomial a b (n+1)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (hpd (Ideal.subset_span (by simp)))
  have hN : f (orbit a b (n+1)).1 = 0 := by simpa [periodicPolynomial,hD] using hp
  have hΔ' : 4*f (C a)^3 + 27*f (C b)^2 ≠ 0 := by
    simpa only [map_add,map_mul,map_pow,map_ofNat,RingHom.comp_apply] using (hΔ.map (f.comp C)).ne_zero
  exact (orbit_nonzero f hΔ' (n+1)).elim (· hN) (· hD)
end Submission.Obl.Mazur__normalized_finite_j_open_smooth.FiveMap
