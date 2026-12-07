import Submission.Obl.Mazur__x13_reduced_value_unit.PrimeIdeals
import Submission.Obl.Mazur__x13_reduced_value_unit.Factorization
namespace Submission.Obl.Mazur__x13_reduced_value_unit
open Polynomial Submission.Lib.LevelThirteenDescent
noncomputable section
theorem eval_coprime_two {R : Type*} [CommRing R] (t : R) (hf : aeval (t^2) curveZ = 0)
    (U : ℤ[X]) (hU : U.IsPrimitive) (hd : U.natDegree ≤ 2) :
    IsCoprime (aeval (t^2) U) 2 := by
  rw [← Ideal.isCoprime_span_singleton_iff, Ideal.isCoprime_iff_sup_eq]
  by_contra h
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ h
  let := Ideal.Quotient.field P
  have h2 := (Ideal.span_singleton_le_iff_mem P).mp (le_sup_right.trans hle)
  let : CharP (R ⧸ P) 2 := charP_quot P Nat.prime_two h2
  have hUm := (Ideal.span_singleton_le_iff_mem P).mp (le_sup_left.trans hle)
  apply no_root_at_two ((Ideal.Quotient.mk P t)^2) _ U hU hd
  · exact (mk_eval_sq P t U).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hUm)
  · exact (mk_eval_sq P t curveZ).symm.trans (by rw [hf, map_zero])
/-- The image of U(t²) modulo 2 is U(t)². After removing a square coprime
to 2, the remaining unit still has a square residue. -/
theorem unit_mod_two {R : Type*} [CommRing R] (t w : R) (e : Rˣ) (U : ℤ[X])
    (hcop : IsCoprime (aeval (t^2) U) 2) (he : w^2*(e:R) = aeval (t^2) U) :
    ∃ z : R, (2 : R) ∣ (e : R) - z^2 := by
  have hd : w ∣ aeval (t^2) U := he ▸ (dvd_pow_self w two_ne_zero).trans (dvd_mul_right ..)
  obtain ⟨a,b,hab⟩ := hcop.of_isCoprime_of_dvd_left hd
  refine ⟨a*aeval t U, ?_⟩
  let I : Ideal R := Ideal.span {(2 : R)}
  let φ := Ideal.Quotient.mk I
  apply Ideal.mem_span_singleton.mp
  apply (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp
  change φ ((e : R) - (a*aeval t U)^2) = 0
  rcases subsingleton_or_nontrivial (R ⧸ I) with hs | hn
  · exact Subsingleton.elim _ _
  have h2 : (2 : R ⧸ I) = 0 := by
    have h : φ 2 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    simpa only [map_ofNat] using h
  let : CharP (R ⧸ I) 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr h2
  have hfrob : φ (aeval (t^2) U) = (φ (aeval t U))^2 := by
    rw [mk_eval_sq, mk_eval]
    exact aeval_algHom_apply (frobenius (R ⧸ I) 2).toIntAlgHom _ _
  have haw : φ a * φ w = 1 := by
    simpa only [map_add, map_mul, map_ofNat, h2, mul_zero, add_zero, map_one] using congrArg φ hab
  have h := congrArg φ he
  rw [map_mul, map_pow, hfrob] at h
  rw [map_sub, map_pow, map_mul, mul_pow, ← h]
  linear_combination -(φ e : R ⧸ I)*(φ a * φ w + 1)*haw
/-- Every prime factor of the primitive integral evaluation occurs with even
multiplicity. At the primes shared with the complementary factor, apply the
norm in the unique degree-one residue class. -/
theorem square_value {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [Module.Free ℤ R] [Module.Finite ℤ R] [Infinite R]
    (B : PowerBasis ℤ R) (hf : aeval (B.gen^2) curveZ = 0)
    (ht : 2*B.gen = aeval (B.gen^2) twiceRoot)
    {D : ℕ} {U V W : ℤ[X]} (hU : U.IsPrimitive) (hUd : U.natDegree ≤ 2)
    (hVd : V.natDegree ≤ 1)
    (hV : ∀ p : ℕ, p.Prime → p ∣ D → V.map (Int.castRingHom (ZMod p)) ≠ 0)
    (he : C (D : ℤ)^2*curveZ - V^2 = U*W)
    (hN : IsSquare (Ideal.span {aeval (B.gen^2) U}).absNorm) :
    ∃ w : R, Associated (w^2) (aeval (B.gen^2) U) := by
  let x := aeval (B.gen^2) U
  by_cases hx : x = 0
  · exact ⟨0, by change Associated (0^2 : R) x; simp [hx]⟩
  apply associated_square hx
  intro q hq hqx
  by_cases hqw : q ∣ aeval (B.gen^2) W
  · let P : Ideal R := Ideal.span {q}
    let : P.IsMaximal := ((Ideal.span_singleton_prime hq.ne_zero).mpr hq).isMaximal
      (Ideal.span_singleton_eq_bot.not.mpr hq.ne_zero)
    obtain ⟨p, _, _, hpP, hp, _⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
    let := Ideal.Quotient.field P
    let := charP_quot P hp hpP
    let y := (Ideal.Quotient.mk P B.gen)^2
    have hfy : aeval y curveZ = 0 := by rw [← mk_eval_sq, hf, map_zero]
    have huy : aeval y U = 0 := by
      rw [← mk_eval_sq, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton.mpr hqx
    have hwy : aeval y W = 0 := by
      rw [← mk_eval_sq, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton.mpr hqw
    have hp2 : p ≠ 2 := by rintro rfl; exact no_root_at_two y hfy U hU hUd huy
    have hbad : p = 13 ∨ p ∣ D := by
      rcases common_prime_characteristic y he hfy huy hwy with hD | h104
      · right; exact (CharP.cast_eq_zero_iff (R ⧸ P) p D).mp hD
      · left
        have h : p ∣ 2^3*13 := (CharP.cast_eq_zero_iff (R ⧸ P) p 104).mp h104
        have hn2 : ¬p ∣ 2 := fun h => ((Nat.dvd_prime Nat.prime_two).mp h).elim hp.ne_one hp2
        have h13 := (hp.dvd_mul.mp h).resolve_left (fun h => hn2 (hp.dvd_of_dvd_pow h))
        exact ((Nat.dvd_prime (by decide : Nat.Prime 13)).mp h13).resolve_left hp.ne_one
    obtain ⟨b,hb⟩ := exceptional_residue B.gen hf ht hU hUd hVd hV he hp hp2 hbad
    have hbP := hb P inferInstance hpP (Ideal.mem_span_singleton.mpr hqx)
    apply even_of_unique_prime hq hx hN hp (norm_of_residue B hp P hpP b hbP)
    intro Q hQ hpQ hxQ
    exact eq_of_same_residue B hp Q P hpQ hpP b (hb Q hQ hpQ hxQ) hbP
  · apply even_of_product (y := -aeval (B.gen^2) W) (v := aeval (B.gen^2) V) hq hx (by simpa using hqw)
    have h := congrArg (aeval (B.gen^2)) he
    simp only [map_mul, map_sub, map_pow, hf, mul_zero, zero_sub] at h
    dsimp only [x]
    linear_combination h
end
end Submission.Obl.Mazur__x13_reduced_value_unit
