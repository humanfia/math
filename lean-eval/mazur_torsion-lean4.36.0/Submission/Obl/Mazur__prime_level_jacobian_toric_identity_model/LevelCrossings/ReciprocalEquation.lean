-- From o098/x0227 at 2d2e165.
-- Adapted from o035/x0177, ReciprocalEquation.lean at 1ce2afd.
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings.ModularReduction
import Submission.Obl.Mazur__x0_section_reducing_to_infinity.Equation
import Mathlib.RingTheory.Polynomial.IntegralNormalization
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
open Polynomial Submission.Lib.PrimeModularPolynomial
open Submission.Obl.Mazur__x0_section_reducing_to_infinity
open scoped Polynomial
noncomputable section
/-- Reverse both exponent intervals in a bivariate polynomial of bounded bidegree. -/
def reciprocalBox {R : Type*} [CommRing R] (n : ℕ) (P : R[X][X]) : R[X][X] :=
  reflect n (AddMonoidAlgebra.ofCoeff (P.coeff.mapRange (reflect n) reflect_zero))
private theorem coeff_box {R : Type*} [CommRing R] (n : ℕ) (P : R[X][X]) (i : ℕ) :
    (reciprocalBox n P).coeff i = reflect n (P.coeff (revAt n i)) := by
  rw [reciprocalBox, coeff_reflect]
  rfl
private theorem box_add {R : Type*} [CommRing R] (n : ℕ) (P Q : R[X][X]) :
    reciprocalBox n (P+Q) = reciprocalBox n P + reciprocalBox n Q := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  simp [coeff_box]
private theorem box_sub {R : Type*} [CommRing R] (n : ℕ) (P Q : R[X][X]) :
    reciprocalBox n (P-Q) = reciprocalBox n P - reciprocalBox n Q := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  simp [coeff_box]
private theorem box_term {R : Type*} [CommRing R] (n i j : ℕ) :
    reciprocalBox n (C (X^i) * X^j : R[X][X]) = C (X^(revAt n i)) * X^(revAt n j) := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro k
  simp only [coeff_box, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases h : revAt n k = j
  · have hk : k = revAt n j := by rw [← h, revAt_invol]
    simp [hk]
  · have hk : k ≠ revAt n j := fun e => h (by rw [e, revAt_invol])
    simp [h, hk]
private theorem box_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) (P : R[X][X]) :
    (reciprocalBox n P).map (mapRingHom f) = reciprocalBox n (P.map (mapRingHom f)) := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  simp [coeff_box, reflect_map]
private theorem box_graph {R : Type*} [CommRing R] (p : ℕ) :
    reciprocalBox (p+1) ((X-C (X^p)) * (X^p-C X) : R[X][X]) = (X-C (X^p)) * (X^p-C X) := by
  have eq : ((X-C (X^p)) * (X^p-C X) : R[X][X]) =
      C (X^0) * X^(p+1) - C (X^1) * X^1 - C (X^p) * X^p + C (X^(p+1)) * X^0 := by
    simp only [pow_zero, map_one, one_mul, mul_one, pow_succ, map_mul]
    ring
  rw [eq, box_add, box_sub, box_sub]
  simp only [box_term, revAt_le (Nat.zero_le _), revAt_le (by omega : 1 ≤ p+1),
    revAt_le (Nat.le_succ p), revAt_le le_rfl, Nat.sub_zero, show p+1-p=1 by omega,
    Nat.add_sub_cancel, Nat.sub_self]
  ring
private theorem box_natDegree_le {R : Type*} [CommRing R] (n : ℕ) (P : R[X][X]) (hd : P.natDegree ≤ n) :
    (reciprocalBox n P).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [coeff_box, revAt_eq_self_of_lt hk, coeff_eq_zero_of_natDegree_lt (hd.trans_lt hk), reflect_zero]
/-- The bihomogenized modular equation on the chart of the two reciprocal j-invariants. -/
def reciprocalModularEquation (p : ℕ) [Fact p.Prime] : ℤ[X][X] := reciprocalBox (p+1) (phi p)
private abbrev modPoly (p : ℕ) := mapRingHom (Int.castRingHom (ZMod p))
theorem reciprocal_constant (p : ℕ) [Fact p.Prime] :
    (reciprocalModularEquation p).coeff 0 = X^(p+1) := by
  obtain ⟨hm, hd⟩ := phi_monic_natDegree p
  rw [reciprocalModularEquation, coeff_box, revAt_zero, ← hd, hm.coeff_natDegree, reflect_one]
theorem reciprocal_modular_congruence (p : ℕ) [Fact p.Prime] :
    (reciprocalModularEquation p).map (modPoly p) = (X-C (X^p)) * (X^p-C X) := by
  rw [reciprocalModularEquation, box_map, prime_modular_polynomial_mod_level, box_graph]
theorem reciprocal_modular_degree (p : ℕ) [hp : Fact p.Prime] :
    (reciprocalModularEquation p).natDegree = p+1 := by
  have h := (phi_monic_natDegree p).2
  apply le_antisymm (box_natDegree_le _ _ h.le)
  have e : ((reciprocalModularEquation p).map (modPoly p)).natDegree ≤ _ := natDegree_map_le
  rw [reciprocal_modular_congruence, natDegree_mul (monic_X_sub_C _).ne_zero
    (monic_X_pow_sub_C _ hp.out.ne_zero).ne_zero, natDegree_X_sub_C, natDegree_X_pow_sub_C,
    Nat.add_comm] at e
  exact e
theorem reciprocal_leading_mod (p : ℕ) [hp : Fact p.Prime] :
    modPoly p (reciprocalModularEquation p).leadingCoeff = 1 := by
  have m := (monic_X_sub_C (X^p : (ZMod p)[X])).mul (monic_X_pow_sub_C X hp.out.ne_zero)
  have d : ((X-C (X^p)) * (X^p-C X) : (ZMod p)[X][X]).natDegree = p+1 := by
    rw [natDegree_mul (monic_X_sub_C _).ne_zero (monic_X_pow_sub_C _ hp.out.ne_zero).ne_zero,
      natDegree_X_sub_C, natDegree_X_pow_sub_C, Nat.add_comm]
  change modPoly p ((reciprocalModularEquation p).coeff (reciprocalModularEquation p).natDegree) = 1
  rw [reciprocal_modular_degree, ← coeff_map, reciprocal_modular_congruence, ← d, m.coeff_natDegree]
/-- A monic equation for the leading coefficient times the reciprocal target j-coordinate. -/
def monicReciprocalEquation (p : ℕ) [Fact p.Prime] : ℤ[X][X] :=
  (reciprocalModularEquation p).integralNormalization
theorem monic_reciprocal_congruence (p : ℕ) [hp : Fact p.Prime] :
    (monicReciprocalEquation p).map (modPoly p) = (X-C (X^p)) * (X^p-C X) := by
  rw [monicReciprocalEquation, ← integralNormalization_map _ _
    (by rw [reciprocal_leading_mod]; exact one_ne_zero), reciprocal_modular_congruence]
  let H := ((X-C (X^p)) * (X^p-C X) : (ZMod p)[X][X])
  have hm : H.Monic := (monic_X_sub_C _).mul (monic_X_pow_sub_C _ hp.out.ne_zero)
  have e := integralNormalization_mul_C_leadingCoeff H
  rwa [hm.leadingCoeff, map_one, mul_one, scaleRoots_one] at e
/-- Evaluation after reversing the coefficient variable and the root variable. -/
theorem map_box_eval {R K : Type*} [CommRing R] [Field K] (f : R →+* K)
    {t : K} (ht : t ≠ 0) (P : R[X][X]) (n : ℕ) (hd : ∀ i, (P.coeff i).natDegree ≤ n) :
    (reciprocalBox n P).map (eval₂RingHom f t) =
      C (t^n) * reflect n (P.map (eval₂RingHom f t⁻¹)) := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  simp only [coeff_map, coeff_box, coeff_C_mul, coeff_reflect, coe_eval₂RingHom]
  let := invertibleOfNonzero (inv_ne_zero ht)
  have h := eval₂_reflect_mul_pow f t⁻¹ n (P.coeff (revAt n i)) (hd _)
  rw [invOf_eq_inv, inv_inv, inv_pow] at h
  field_simp [ht] at h
  simpa only [one_div] using h
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
