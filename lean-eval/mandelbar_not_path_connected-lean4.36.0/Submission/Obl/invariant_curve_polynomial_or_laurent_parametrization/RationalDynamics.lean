import Submission.Port.RealIrreducible
import Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization.RatFuncPlaces
import Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization.Exceptional

namespace Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization

open FunctionField Polynomial
open scoped WithZero

section Rational

variable (k : Type*) [Field k] [IsAlgClosed k]

/-- Infinity is the unique rational place where the parameter has a pole. -/
theorem ratPlace_eq_infty_iff (p : Place k (RatFunc k)) :
    p = ratInftyPlace k ↔ 1 < p.valuation RatFunc.X := by
  constructor
  · rintro rfl
    rw [ratInftyPlace_valuation, RatFunc.inftyValuation.X]
    exact WithZero.one_lt_exp_iff.mpr (by omega)
  · intro hp
    rcases ratPlace_cases k p with h | ⟨a, rfl⟩
    · exact h
    · exact False.elim (not_lt_of_ge (ratPointPlace_X_le_one k a) hp)

/-- A polynomial self-map sends the place at a to the place at P(a). -/
theorem ratPointPlace_pullback_polynomial (φ : RatFunc k →ₐ[k] RatFunc k)
    [FiniteDimensional φ.fieldRange (RatFunc k)] (P : Polynomial k)
    (hφ : φ RatFunc.X = algebraMap (Polynomial k) (RatFunc k) P) (a : k) :
    placePullback φ (ratPointPlace k a) = ratPointPlace k (P.eval a) := by
  let q := placePullback φ (ratPointPlace k a)
  have hreg : q.valuation RatFunc.X ≤ 1 := by
    apply (placePullback_valuation_isEquiv φ (ratPointPlace k a)).le_one_iff_le_one.mp
    change (ratPointPlace k a).valuation (φ RatFunc.X) ≤ 1
    rw [hφ, ratPointPlace_valuation]
    exact (linearPrime k a).valuation_le_one _
  have hsmall : q.valuation (RatFunc.X - RatFunc.C (P.eval a)) < 1 := by
    apply (placePullback_valuation_isEquiv φ (ratPointPlace k a)).lt_one_iff_lt_one.mp
    change (ratPointPlace k a).valuation (φ (RatFunc.X - RatFunc.C (P.eval a))) < 1
    rw [map_sub, hφ]
    have hc : φ (RatFunc.C (P.eval a)) = RatFunc.C (P.eval a) := φ.commutes _
    rw [hc, ← RatFunc.algebraMap_C, ← map_sub, ratPointPlace_polynomial_lt_one]
    simp
  rcases ratPlace_cases k q with hq | ⟨b, hq⟩
  · exact False.elim (not_lt_of_ge hreg ((ratPlace_eq_infty_iff k q).mp hq))
  · rw [hq, ← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub,
      ratPointPlace_polynomial_lt_one] at hsmall
    have hb : b = P.eval a := by
      simpa only [eval_sub, eval_X, eval_C, sub_eq_zero] using hsmall
    simpa only [hb] using hq

omit [IsAlgClosed k] in
/-- The scalar values of the finite places in S form a finite set. -/
theorem finite_rational_points (S : Set (Place k (RatFunc k))) (hS : S.Finite) :
    {a : k | ratPointPlace k a ∈ S}.Finite :=
  hS.preimage (ratPointPlace_injective k).injOn

end Rational

/-- A finite totally invariant set containing infinity has at most one other point
under a polynomial map of degree at least two. -/
theorem rational_infinity_set_classification (φ : RatFunc ℂ →ₐ[ℂ] RatFunc ℂ)
    [FiniteDimensional φ.fieldRange (RatFunc ℂ)] (P : Polynomial ℂ)
    (hP : 2 ≤ P.natDegree) (hφ : φ RatFunc.X = algebraMap (Polynomial ℂ) (RatFunc ℂ) P)
    (S : Set (Place ℂ (RatFunc ℂ))) (hS : S.Finite) (hinfty : ratInftyPlace ℂ ∈ S)
    (htot : ∀ p, placePullback φ p ∈ S ↔ p ∈ S) :
    S = {ratInftyPlace ℂ} ∨ ∃ b : ℂ, S = {ratInftyPlace ℂ, ratPointPlace ℂ b} := by
  classical
  let hT := finite_rational_points ℂ S hS
  let T := hT.toFinset
  have hmem : ∀ a : ℂ, a ∈ T ↔ ratPointPlace ℂ a ∈ S := fun a => hT.mem_toFinset
  have hback : ∀ a : ℂ, P.eval a ∈ T → a ∈ T := by
    intro a ha
    apply (hmem a).mpr
    apply (htot (ratPointPlace ℂ a)).mp
    rw [ratPointPlace_pullback_polynomial ℂ φ P hφ]
    exact (hmem _).mp ha
  have hcard := card_le_one_of_finite_backward_invariant P hP T hback
  by_cases hne : T.Nonempty
  · obtain ⟨b, hb⟩ := hne
    refine Or.inr ⟨b, Set.ext fun p => ?_⟩
    constructor
    · intro hp
      rcases ratPlace_cases ℂ p with h | ⟨a, rfl⟩
      · exact Or.inl h
      · have ha : a ∈ T := (hmem a).mpr hp
        have hab : a = b := Finset.card_le_one.mp hcard a ha b hb
        exact Or.inr (Set.mem_singleton_iff.mpr (congrArg (ratPointPlace ℂ) hab))
    · rintro (rfl | hp)
      · exact hinfty
      · rw [Set.mem_singleton_iff] at hp
        rw [hp]
        exact (hmem b).mp hb
  · refine Or.inl (Set.ext fun p => ?_)
    constructor
    · intro hp
      rcases ratPlace_cases ℂ p with h | ⟨a, rfl⟩
      · exact h
      · exact False.elim (hne ⟨a, (hmem a).mpr hp⟩)
    · rintro rfl
      exact hinfty

end Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization
