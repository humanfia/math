import Submission.Obl.Mazur__x13_reduced_value_unit.Field
namespace Submission.Obl.Mazur__x13_reduced_value_unit
open Polynomial Submission.Lib.LevelThirteenDescent
noncomputable section
/-- Clear the coefficients and remove the integer content. The zero polynomial is
represented by zero times the primitive polynomial one. -/
private theorem primitive_rep (v : ℚ[X]) : ∃ (P : ℤ[X]) (r : ℚ),
    P.IsPrimitive ∧ P.natDegree = v.natDegree ∧ v = C r * P.map (algebraMap ℤ ℚ) := by
  let Q := IsLocalization.integerNormalization (nonZeroDivisors ℤ) v
  obtain ⟨d, hd, hdQ⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) v
  have hd0 : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hd)
  have hQ : Q.map (algebraMap ℤ ℚ) = C (d : ℚ) * v := by
    simpa only [Q, Algebra.smul_def, algebraMap_int_eq, eq_intCast, map_intCast]
      using hdQ
  refine ⟨Q.primPart, (Q.content : ℚ) / d, Q.isPrimitive_primPart, ?_, ?_⟩
  · rw [natDegree_primPart, ← natDegree_map_eq_of_injective (f := algebraMap ℤ ℚ) (FaithfulSMul.algebraMap_injective ℤ ℚ)
      (p := Q), hQ, natDegree_C_mul hd0]
  · have h := congrArg (fun p : ℤ[X] => p.map (algebraMap ℤ ℚ)) Q.eq_C_content_mul_primPart
    change Q.map _ = (C Q.content * Q.primPart).map _ at h
    simp only [Polynomial.map_mul, map_C, eq_intCast (algebraMap ℤ ℚ)] at h
    rw [div_eq_inv_mul, map_mul, mul_assoc, ← h, hQ, ← mul_assoc, ← C_mul,
      inv_mul_cancel₀ hd0, C_1, one_mul]
theorem primitive_mod_ne {U : ℤ[X]} (hU : U.IsPrimitive) (p : ℕ) (hp : p.Prime) :
    U.map (Int.castRingHom (ZMod p)) ≠ 0 := by
  intro h
  apply (Nat.prime_iff_prime_int.mp hp).not_isUnit
  apply hU
  rw [C_dvd_iff_dvd_coeff]
  intro n
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  simpa only [coeff_map, Int.coe_castRingHom, coeff_zero] using congrArg (fun Q : (ZMod p)[X] => Q.coeff n) h
/-- A primitive integral representative for u and an integral norm equation.
At a prime of the denominator, the numerator of the reduced ordinate is a
nonzero polynomial of degree at most one. -/
theorem integral_equation (u v : ℚ[X]) (hu : u.Monic) (hu1 : u ≠ 1)
    (hdeg : u.natDegree ≤ 2) (hdvd : u ∣ curvePolynomial - v^2) :
    ∃ (U : ℤ[X]) (s : ℚ), s ≠ 0 ∧ U.IsPrimitive ∧ U.natDegree ≤ 2 ∧
      U.map (algebraMap ℤ ℚ) = C s * u ∧
      ∃ (D : ℕ) (V W : ℤ[X]), V.natDegree ≤ 1 ∧
        (∀ p : ℕ, p.Prime → p ∣ D → V.map (Int.castRingHom (ZMod p)) ≠ 0) ∧
        C (D : ℤ)^2 * curveZ - V^2 = U * W := by
  obtain ⟨U, a, hU, hUd, hau⟩ := primitive_rep u
  have ha : a ≠ 0 := by rintro rfl; simp [hu.ne_zero] at hau
  have hmap : U.map (algebraMap ℤ ℚ) = C a⁻¹ * u := by
    conv_rhs => rw [hau, ← mul_assoc, ← C_mul, inv_mul_cancel₀ ha, C_1, one_mul]
  refine ⟨U, a⁻¹, inv_ne_zero ha, hU, hUd.trans_le hdeg, hmap, ?_⟩
  let v₀ := v %ₘ u
  have h0d : v₀.natDegree < u.natDegree := natDegree_modByMonic_lt _ hu hu1
  have hd₀ : u ∣ curvePolynomial - v₀^2 := by
    obtain ⟨k, hk⟩ := hdvd
    have heq : v₀ + u*(v /ₘ u) = v := modByMonic_add_div v u
    refine ⟨k + (v /ₘ u)*(v+v₀), ?_⟩
    linear_combination hk - (v+v₀)*heq
  obtain ⟨A, r, hA, hAd, hv₀⟩ := primitive_rep v₀
  let V := C r.num * A
  have hvd : V.natDegree ≤ 1 := (natDegree_C_mul_le ..).trans (by omega)
  have hVr : V.map (algebraMap ℤ ℚ) = C (r.den : ℚ) * v₀ := by
    rw [hv₀, ← mul_assoc, ← C_mul]
    simp only [V, Polynomial.map_mul, map_C, eq_intCast (algebraMap ℤ ℚ)]
    congr 2
    have := r.num_div_den
    field_simp at this
    exact this
  have hnonzero (p : ℕ) (hp : p.Prime) (hd : p ∣ r.den) :
      V.map (Int.castRingHom (ZMod p)) ≠ 0 := by
    have hn : ¬ (p : ℤ) ∣ r.num := by
      intro h
      exact hp.not_dvd_one (r.reduced ▸ Nat.dvd_gcd (Int.natCast_dvd.mp h) hd)
    let : Fact p.Prime := ⟨hp⟩
    have hcast : (r.num : ZMod p) ≠ 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).not.mpr hn
    simpa only [V, Polynomial.map_mul, map_C, Int.coe_castRingHom] using
      mul_ne_zero (C_ne_zero.mpr hcast) (primitive_mod_ne hA p hp)
  refine ⟨r.den, V, ?_⟩
  suffices h : U ∣ C (r.den : ℤ)^2 * curveZ - V^2 by
    obtain ⟨W,hW⟩ := h
    exact ⟨W, hvd, hnonzero, hW⟩
  apply hU.dvd_of_fraction_map_dvd_fraction_map (K := ℚ)
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, map_C,
    eq_intCast (algebraMap ℤ ℚ), Int.cast_natCast, map_curveZ, hVr, mul_pow, ← mul_sub]
  have hu' : U.map (algebraMap ℤ ℚ) ∣ u := ⟨C a, hau.trans (mul_comm ..)⟩
  exact dvd_mul_of_dvd_right (hu'.trans hd₀) _
end
end Submission.Obl.Mazur__x13_reduced_value_unit
