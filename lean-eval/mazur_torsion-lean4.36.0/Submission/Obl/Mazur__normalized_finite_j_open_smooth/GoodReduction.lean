import Submission.Lib.ModularCuspChart
import Submission.Obl.Mazur__normalized_finite_j_open_smooth.FiveIteration
import Submission.Obl.Mazur__normalized_finite_j_open_smooth.FiveResidue
import Submission.Obl.Mazur__normalized_finite_j_open_smooth.FiveDegree
namespace Submission.Obl.Mazur__normalized_finite_j_open_smooth.FiveMap
open Polynomial Submission.Lib.ModularCuspChart
theorem base_int_unit (z : ℤ) (hz : ¬(5 : ℤ) ∣ z) : IsUnit (z : BaseRing) := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  apply (Valuation.valuationSubring.integers (Rat.padicValuation 5)).isUnit_iff_valuation_eq_one.mpr
  exact (Int.padicValuation_eq_one_iff (p := 5)).mpr hz
private theorem field_char {K : Type*} [Field K] (f : BaseRing →+* K) : CharZero K ∨ CharP K 5 := by
  obtain ⟨q,hq⟩ := CharP.exists K
  rcases CharP.char_is_prime_or_zero K q with hp | rfl
  · right
    have hd : 5 ∣ q := by
      by_contra hn
      have h := ((base_int_unit q (by exact_mod_cast hn)).map f).ne_zero
      exact h (by simpa only [map_intCast,map_natCast,Int.cast_natCast] using CharP.cast_eq_zero K q)
    have he := (hp.eq_one_or_self_of_dvd 5 hd).resolve_left (by decide)
    rwa [he]
  · exact Or.inl (CharP.charP_to_charZero K)
universe u
/-- Separability can be tested on the residue fields of the polynomial algebra. -/
private theorem separable_of_field_tests {R : Type u} [CommRing R] (P : R[X])
    (h : ∀ (K : Type u) [Field K] (f : R →+* K) (x : K),
      (P.map f).IsRoot x → (P.map f).derivative.eval x ≠ 0) : P.Separable := by
  rw [separable_def]
  by_contra hh
  obtain ⟨m,hm,hle⟩ := Ideal.exists_le_maximal (Ideal.span {P,P.derivative}) (by
    intro he
    apply hh
    rwa [← Ideal.isCoprime_span_singleton_iff, Ideal.isCoprime_iff_sup_eq, ← Ideal.span_union,
      Set.singleton_union])
  let K := R[X] ⧸ m
  let : Field K := Ideal.Quotient.field m
  let q := Ideal.Quotient.mk m
  let f := q.comp C
  let x := q X
  have he : (evalRingHom x).comp (mapRingHom f) = q :=
    ringHom_ext' (by ext r; simp [f]) (by simp [x])
  have hmap (G : R[X]) : (G.map f).eval x = q G := RingHom.congr_fun he G
  apply h K f x
  · rw [IsRoot,hmap]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span (by simp)))
  · rw [derivative_map,hmap]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span (by simp)))
theorem periodic_separable_over_base {R : Type*} [CommRing R] (i : BaseRing →+* R)
    (a b : R) (hΔ : IsUnit (4*a^3+27*b^2)) (n : ℕ) :
    (periodicPolynomial a b (n+1)).Separable := by
  apply separable_of_field_tests
  intro K _ f x
  rw [map_periodic]
  intro hx
  have hd : IsUnit (4*f a^3+27*f b^2) := by
    simpa only [map_add,map_mul,map_pow,map_ofNat] using hΔ.map f
  rcases field_char (f.comp i) with h | h
  · exact derivative_ne_zero_at_periodic _ _ _ hd.ne_zero n hx
  · have hs := periodic_separable _ _ hd n
    simpa only [eval₂_id] using hs.eval₂_derivative_ne_zero (RingHom.id K)
      (x := x) (by simpa only [eval₂_id] using hx.eq_zero)
/-- The periodic polynomial has unit leading coefficient over the localization
at five; dividing by it gives a monic separable polynomial with the same roots. -/
theorem exists_monic_periodic {R : Type*} [CommRing R] [Nontrivial R] (i : BaseRing →+* R)
    (a b : R) (hΔ : IsUnit (4*a^3+27*b^2)) (n : ℕ) :
    ∃ F : R[X], F.Monic ∧ F.Separable ∧ Associated (periodicPolynomial a b (n+1)) F := by
  let P := periodicPolynomial a b (n+1)
  have hu : IsUnit ((1:R)-25^(n+1)) := by
    have hdiv : (5:ℤ) ∣ 25^(n+1) := dvd_pow (by decide : (5:ℤ) ∣ 25) (Nat.succ_ne_zero _)
    have h : ¬(5:ℤ) ∣ 1-25^(n+1) := fun hd => (by decide : ¬(5:ℤ) ∣ 1) ((dvd_sub_left hdiv).mp hd)
    simpa only [map_intCast,map_sub,map_one,map_pow,map_ofNat,Int.cast_sub,Int.cast_one,Int.cast_pow,Int.cast_ofNat] using
      (base_int_unit (1-25^(n+1)) h).map i
  have hc := periodic_degree a b (n+1)
  have hdeg : P.natDegree = 25^(n+1) := le_antisymm hc.1 (le_natDegree_of_ne_zero (hc.2 ▸ hu.ne_zero))
  have hlead : P.leadingCoeff = 1-25^(n+1) := by rw [← coeff_natDegree,hdeg]; exact hc.2
  let u := hu.unit
  let c := (↑u⁻¹ : R)
  have hass : Associated P (C c*P) := ⟨Units.map C.toMonoidHom u⁻¹, mul_comm _ _⟩
  refine ⟨C c*P,?_,(periodic_separable_over_base i a b hΔ n).of_dvd hass.dvd',hass⟩
  rw [Monic.def,leadingCoeff_C_mul_of_isUnit u⁻¹.isUnit,hlead,← hu.unit_spec]
  exact u.inv_mul
end Submission.Obl.Mazur__normalized_finite_j_open_smooth.FiveMap
