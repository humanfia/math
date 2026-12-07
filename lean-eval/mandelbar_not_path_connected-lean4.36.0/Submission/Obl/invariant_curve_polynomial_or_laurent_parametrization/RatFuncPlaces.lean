import Submission.Port.RealIrreducible
import Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization.PlaceTransport

namespace Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization

open FunctionField Polynomial IsDedekindDomain
open scoped WithZero

section RationalPlaces

variable (k : Type*) [Field k]

noncomputable local instance : DecidableEq (RatFunc k) := Classical.decEq _

noncomputable def ratInftyPlace : Place k (RatFunc k) :=
  placeOfValuation (RatFunc.inftyValuation k)

theorem ratInftyPlace_valuation : (ratInftyPlace k).valuation = RatFunc.inftyValuation k := by
  apply placeOfValuation_valuation_eq k (RatFunc k)
  intro a
  by_cases ha : a = 0
  · exact ⟨0, by simpa using ha.symm⟩
  · exact ⟨RatFunc.X ^ WithZero.log a, by
      rw [RatFunc.inftyValuation.X_zpow, WithZero.exp_log ha]⟩

/-- The finite prime associated to a scalar value of the parameter. -/
noncomputable def linearPrime (a : k) : HeightOneSpectrum (Polynomial k) where
  asIdeal := Ideal.span {X - C a}
  isPrime := (PrincipalIdealRing.isMaximal_of_irreducible (irreducible_X_sub_C a)).isPrime
  ne_bot := by simpa using X_sub_C_ne_zero a

theorem mem_linearPrime_iff (a : k) (P : Polynomial k) :
    P ∈ (linearPrime k a).asIdeal ↔ P.eval a = 0 := by
  change P ∈ Ideal.span {X - C a} ↔ _
  rw [Ideal.mem_span_singleton, dvd_iff_isRoot, IsRoot.def]

scoped instance linearPrime_valuation_trivial (a : k) :
    ((linearPrime k a).valuation (RatFunc k)).IsTrivialOn k where
  eq_one c hc := by
    change (linearPrime k a).valuation (RatFunc k)
      (algebraMap (Polynomial k) (RatFunc k) (C c)) = 1
    rw [HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_eq_one_iff_mem_primeCompl]
    change C c ∉ (linearPrime k a).asIdeal
    simpa only [mem_linearPrime_iff, eval_C] using hc

noncomputable def ratPointPlace (a : k) : Place k (RatFunc k) :=
  placeOfValuation ((linearPrime k a).valuation (RatFunc k))

theorem ratPointPlace_valuation (a : k) :
    (ratPointPlace k a).valuation = (linearPrime k a).valuation (RatFunc k) :=
  placeOfValuation_valuation_eq k (RatFunc k) _ ((linearPrime k a).valuation_surjective _)

theorem ratPointPlace_polynomial_lt_one (a : k) (P : Polynomial k) :
    (ratPointPlace k a).valuation (algebraMap (Polynomial k) (RatFunc k) P) < 1 ↔
      P.eval a = 0 := by
  rw [ratPointPlace_valuation, HeightOneSpectrum.valuation_lt_one_iff_mem, mem_linearPrime_iff]

theorem ratPointPlace_polynomial_eq_one (a : k) (P : Polynomial k) :
    (ratPointPlace k a).valuation (algebraMap (Polynomial k) (RatFunc k) P) = 1 ↔
      P.eval a ≠ 0 := by
  rw [ratPointPlace_valuation, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_one_iff_mem_primeCompl]
  exact not_congr (mem_linearPrime_iff k a P)

theorem ratPointPlace_X_le_one (a : k) : (ratPointPlace k a).valuation RatFunc.X ≤ 1 := by
  rw [ratPointPlace_valuation, ← RatFunc.algebraMap_X]
  exact (linearPrime k a).valuation_le_one _

theorem ratPointPlace_ne_infty (a : k) : ratPointPlace k a ≠ ratInftyPlace k := by
  intro h
  have := ratPointPlace_X_le_one k a
  rw [h, ratInftyPlace_valuation, RatFunc.inftyValuation.X] at this
  exact (not_le_of_gt (WithZero.one_lt_exp_iff.mpr (by omega))) this

theorem ratPointPlace_injective : Function.Injective (ratPointPlace k) := by
  intro a b hab
  have ha : (ratPointPlace k a).valuation
      (algebraMap (Polynomial k) (RatFunc k) (X - C a)) < 1 := by
    rw [ratPointPlace_polynomial_lt_one]
    simp
  rw [hab, ratPointPlace_polynomial_lt_one] at ha
  have hba : b = a := by simpa only [eval_sub, eval_X, eval_C, sub_eq_zero] using ha
  exact hba.symm

/-- Finite poles are exactly zeros of the reduced denominator. -/
theorem ratPointPlace_pole_iff (a : k) (f : RatFunc k) :
    1 < (ratPointPlace k a).valuation f ↔ f.denom.eval a = 0 := by
  let v := (ratPointPlace k a).valuation
  have hnum : v (algebraMap (Polynomial k) (RatFunc k) f.num) ≤ 1 := by
    change (ratPointPlace k a).valuation _ ≤ 1
    rw [ratPointPlace_valuation]
    exact (linearPrime k a).valuation_le_one _
  have hden0 : v (algebraMap (Polynomial k) (RatFunc k) f.denom) ≠ 0 :=
    v.ne_zero_iff.mpr (RatFunc.algebraMap_ne_zero f.denom_ne_zero)
  by_cases hd : f.denom.eval a = 0
  · have hn : f.num.eval a ≠ 0 := by
      rcases aeval_ne_zero_of_isCoprime f.isCoprime_num_denom a with hn | hn
      · simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using hn
      · exact False.elim (hn (by simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using hd))
    have hnval : v (algebraMap (Polynomial k) (RatFunc k) f.num) = 1 :=
      (ratPointPlace_polynomial_eq_one k a f.num).mpr hn
    have hdval : v (algebraMap (Polynomial k) (RatFunc k) f.denom) < 1 :=
      (ratPointPlace_polynomial_lt_one k a f.denom).mpr hd
    have hpole : 1 < v f := by
      conv_rhs => rw [← f.num_div_denom]
      rw [map_div₀, hnval, one_div]
      exact (one_lt_inv₀ (pos_of_ne_zero hden0)).mpr hdval
    exact iff_of_true hpole hd
  · have hdval : v (algebraMap (Polynomial k) (RatFunc k) f.denom) = 1 :=
      (ratPointPlace_polynomial_eq_one k a f.denom).mpr hd
    have hnopole : ¬1 < v f := by
      apply not_lt.mpr
      conv_lhs => rw [← f.num_div_denom]
      rwa [map_div₀, hdval, div_one]
    exact iff_of_false hnopole hd

variable [IsAlgClosed k]

theorem linearPrime_surjective : Function.Surjective (linearPrime k) := by
  intro q
  obtain ⟨P, hP⟩ := Submodule.IsPrincipal.principal q.asIdeal
  have hP0 : P ≠ 0 := by
    intro hzero
    apply q.ne_bot
    simpa only [hzero, Ideal.span_singleton_zero] using hP
  have hdeg : 0 < P.natDegree := by
    by_contra h
    have hPconst := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos h)
    have hc : P.coeff 0 ≠ 0 := by intro hc; apply hP0; rw [hPconst, hc, C_0]
    have hunit : IsUnit P := hPconst ▸ (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc))
    exact q.isPrime.ne_top (hP.trans (Ideal.span_singleton_eq_top.mpr hunit))
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root P (ne_of_gt (natDegree_pos_iff_degree_pos.mp hdeg))
  refine ⟨a, HeightOneSpectrum.ext ?_⟩
  symm
  apply q.isMaximal.eq_of_le (linearPrime k a).isPrime.ne_top
  rw [hP]
  apply Ideal.span_le.mpr
  intro u hu
  rw [Set.mem_singleton_iff] at hu
  subst u
  exact (mem_linearPrime_iff k a P).mpr ha

/-- Over an algebraically closed field, rational places are the affine points and infinity. -/
theorem ratPlace_cases (p : Place k (RatFunc k)) :
    p = ratInftyPlace k ∨ ∃ a : k, p = ratPointPlace k a := by
  classical
  rcases (RatFunc.valuation_isEquiv_infty_or_adic (v := p.valuation)).or with hp | hp
  · left
    apply Place.ext
    rw [← Place.valuationSubring_valuation, ← Place.valuationSubring_valuation,
      ratInftyPlace_valuation]
    exact (Valuation.isEquiv_iff_valuationSubring _ _).mp hp
  · obtain ⟨q, hq, _⟩ := hp
    obtain ⟨a, rfl⟩ := linearPrime_surjective k q
    refine Or.inr ⟨a, ?_⟩
    apply Place.ext
    rw [← Place.valuationSubring_valuation, ← Place.valuationSubring_valuation,
      ratPointPlace_valuation]
    exact (Valuation.isEquiv_iff_valuationSubring _ _).mp hq

/-- A rational function without finite poles is a polynomial. -/
theorem ratFunc_polynomial_of_no_finite_poles (f : RatFunc k)
    (hf : ∀ a : k, (ratPointPlace k a).valuation f ≤ 1) :
    ∃ P : Polynomial k, algebraMap (Polynomial k) (RatFunc k) P = f := by
  have hdeg : f.denom.natDegree = 0 := by
    by_contra hdeg
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root f.denom
      (ne_of_gt (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hdeg)))
    exact not_lt_of_ge (hf a) ((ratPointPlace_pole_iff k a f).mpr ha)
  have hden : f.denom = 1 := f.monic_denom.natDegree_eq_zero.mp hdeg
  exact ⟨f.num, by simpa only [hden, map_one, div_one] using f.num_div_denom⟩

end RationalPlaces

end Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization
