import Submission.Port.RealIrreducible
import Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization.RatEvaluation
import Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization.RationalDynamics

namespace Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization

open Polynomial FunctionField
open scoped WithZero

section Forms

variable (k : Type*) [Field k] [IsAlgClosed k]

/-- A nonzero polynomial all of whose roots equal b is a scalar power of X-b. -/
theorem polynomial_single_root_form (P : Polynomial k) (hP : P ≠ 0) (b : k)
    (hroot : ∀ a, P.eval a = 0 → a = b) :
    P = C P.leadingCoeff * (X - C b) ^ P.natDegree := by
  have hroots : P.roots = Multiset.replicate P.natDegree b := by
    apply Multiset.eq_replicate.mpr
    exact ⟨IsAlgClosed.card_roots_eq_natDegree,
      fun a ha => hroot a ((mem_roots hP).mp ha)⟩
  have h := (IsAlgClosed.splits P).eq_prod_roots
  rwa [hroots, Multiset.map_replicate, Multiset.prod_replicate] at h

/-- Only a possible finite pole at b gives a shifted Laurent polynomial. -/
theorem ratFunc_shifted_laurent (f : RatFunc k) (b : k)
    (hreg : ∀ a, a ≠ b → (ratPointPlace k a).valuation f ≤ 1) :
    ∃ (A : Polynomial k) (m : ℕ),
      f = algebraMap (Polynomial k) (RatFunc k) A / (RatFunc.X - RatFunc.C b) ^ m := by
  have hd := polynomial_single_root_form k f.denom f.denom_ne_zero b (by
    intro a ha
    by_contra hab
    exact not_lt_of_ge (hreg a hab) ((ratPointPlace_pole_iff k a f).mpr ha))
  rw [f.monic_denom.leadingCoeff, C_1, one_mul] at hd
  refine ⟨f.num, f.denom.natDegree, ?_⟩
  conv_lhs => rw [← f.num_div_denom, hd, map_pow, map_sub,
    RatFunc.algebraMap_X, RatFunc.algebraMap_C]

/-- Having neither zeros nor poles away from b and infinity makes a rational function a monomial. -/
theorem ratFunc_shifted_monomial (f : RatFunc k) (hf : f ≠ 0) (b : k)
    (hunit : ∀ a, a ≠ b → (ratPointPlace k a).valuation f = 1) :
    ∃ (a : k) (j : ℤ), a ≠ 0 ∧ f = RatFunc.C a * (RatFunc.X - RatFunc.C b) ^ j := by
  have hd := polynomial_single_root_form k f.denom f.denom_ne_zero b (by
    intro a ha
    by_contra hab
    exact not_lt_of_ge (hunit a hab).le ((ratPointPlace_pole_iff k a f).mpr ha))
  have hn := polynomial_single_root_form k f.num (RatFunc.num_ne_zero hf) b (by
    intro a ha
    by_contra hab
    have hden : f.denom.eval a ≠ 0 :=
      denom_eval_ne_zero_of_regular k a f (hunit a hab).le
    have hnval := (ratPointPlace_polynomial_lt_one k a f.num).mpr ha
    have hdval := (ratPointPlace_polynomial_eq_one k a f.denom).mpr hden
    have hlt : (ratPointPlace k a).valuation f < 1 := by
      conv_lhs => rw [← f.num_div_denom]
      rwa [map_div₀, hdval, div_one]
    exact (ne_of_lt hlt) (hunit a hab))
  have hw : (RatFunc.X : RatFunc k) - RatFunc.C b ≠ 0 := by
    rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
    exact RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero b)
  refine ⟨f.num.leadingCoeff, (f.num.natDegree : ℤ) - f.denom.natDegree,
    leadingCoeff_ne_zero.mpr (RatFunc.num_ne_zero hf), ?_⟩
  conv_lhs => rw [← f.num_div_denom, hn, hd, f.monic_denom.leadingCoeff, C_1, one_mul,
    map_mul, map_pow, map_pow, map_sub, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
    RatFunc.algebraMap_C]
  rw [zpow_sub₀ hw, zpow_natCast, zpow_natCast]
  ring

omit [IsAlgClosed k] in
/-- At a finite place other than b, X-b has valuation one. -/
theorem ratPointPlace_shift_unit (a b : k) (hab : a ≠ b) :
    (ratPointPlace k a).valuation (RatFunc.X - RatFunc.C b) = 1 := by
  rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub,
    ratPointPlace_polynomial_eq_one]
  simpa only [eval_sub, eval_X, eval_C, sub_ne_zero] using hab

omit [IsAlgClosed k] in
/-- A shifted Laurent expression has its ordinary value away from its possible pole. -/
theorem ratEval_shifted_laurent (A : Polynomial k) (m : ℕ) (a b : k) (hab : a ≠ b) :
    RatFunc.eval (RingHom.id k) a
      (algebraMap (Polynomial k) (RatFunc k) A / (RatFunc.X - RatFunc.C b) ^ m) =
      A.eval a / (a - b) ^ m := by
  have hw := ratPointPlace_shift_unit k a b hab
  have hA : (ratPointPlace k a).valuation (algebraMap (Polynomial k) (RatFunc k) A) ≤ 1 := by
    rw [ratPointPlace_valuation]
    exact (linearPrime k a).valuation_le_one _
  rw [ratEval_div k a _ _ hA (by rw [map_pow, hw, one_pow]), ratEval_pow k a _ hw.le]
  have hew : RatFunc.eval (RingHom.id k) a (RatFunc.X - RatFunc.C b) = a - b := by
    rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub, RatFunc.eval_algebraMap]
    simp
  rw [hew, RatFunc.eval_algebraMap]
  rfl

end Forms

end Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization
