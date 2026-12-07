import Submission.Port.RealIrreducible
import Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization.LaurentForm

namespace Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization

open Polynomial FunctionField
open scoped WithZero

/-- A nonconstant rational function stays nonconstant on the punctured parameter line. -/
theorem shifted_laurent_nonconstant (U : RatFunc ℂ) (hU : Transcendental ℂ U)
    (A : Polynomial ℂ) (m : ℕ) (b : ℂ)
    (hrepr : U = algebraMap (Polynomial ℂ) (RatFunc ℂ) A /
      (RatFunc.X - RatFunc.C b) ^ m) :
    ∃ s t : ℂ, s ≠ 0 ∧ t ≠ 0 ∧
      (A.comp (X + C b)).eval s / s ^ m ≠ (A.comp (X + C b)).eval t / t ^ m := by
  classical
  by_contra h
  push Not at h
  let c := A.eval (1 + b)
  have hc : ∀ t : ℂ, t ≠ 0 → A.eval (t + b) / t ^ m = c := by
    intro t ht
    have he := h t 1 ht one_ne_zero
    simpa only [eval_comp, eval_add, eval_X, eval_C, one_pow, div_one] using he
  have hpoly : A = C c * (X - C b) ^ m := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_univ.sdiff (Set.finite_singleton b)).mono
    intro z hz
    have hzb : z - b ≠ 0 := sub_ne_zero.mpr hz.2
    have he := hc (z - b) hzb
    rw [sub_add_cancel, div_eq_iff (pow_ne_zero m hzb)] at he
    simpa only [Set.mem_ofPred_eq, eval_mul, eval_C, eval_pow, eval_sub, eval_X] using he
  have hw : (RatFunc.X : RatFunc ℂ) - RatFunc.C b ≠ 0 := by
    rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
    exact RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero b)
  apply hU
  rw [hrepr, hpoly, map_mul, map_pow, map_sub, RatFunc.algebraMap_X,
    RatFunc.algebraMap_C, RatFunc.algebraMap_C, mul_div_cancel_right₀ _ (pow_ne_zero m hw)]
  exact isAlgebraic_algebraMap c

/-- A two-point totally invariant pole set gives the Laurent alternative. -/
theorem laurentSemiconjugacy_of_two_places
    (φ : RatFunc ℂ →ₐ[ℂ] RatFunc ℂ) [FiniteDimensional φ.fieldRange (RatFunc ℂ)]
    (U : RatFunc ℂ) (hU : Transcendental ℂ U) (F : Polynomial ℂ) (b : ℂ)
    (hφU : φ U = F.aeval U)
    (hreg : ∀ a : ℂ, a ≠ b → (ratPointPlace ℂ a).valuation U ≤ 1)
    (htot : ∀ p, placePullback φ p ∈ ({ratInftyPlace ℂ, ratPointPlace ℂ b} : Set _) ↔
      p ∈ ({ratInftyPlace ℂ, ratPointPlace ℂ b} : Set _)) : LaurentSemiconjugacy F := by
  let w : RatFunc ℂ := RatFunc.X - RatFunc.C b
  have hw : w ≠ 0 := by
    dsimp only [w]
    rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
    exact RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero b)
  have hunit : ∀ a : ℂ, a ≠ b → (ratPointPlace ℂ a).valuation (φ w) = 1 := by
    intro a hab
    have ha : ratPointPlace ℂ a ∉ ({ratInftyPlace ℂ, ratPointPlace ℂ b} : Set _) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨ratPointPlace_ne_infty ℂ a, fun h => hab (ratPointPlace_injective ℂ h)⟩
    have hq : placePullback φ (ratPointPlace ℂ a) ∉
        ({ratInftyPlace ℂ, ratPointPlace ℂ b} : Set _) := mt (htot _).mp ha
    apply (placePullback_valuation_isEquiv φ (ratPointPlace ℂ a)).eq_one_iff_eq_one.mpr
    rcases ratPlace_cases ℂ (placePullback φ (ratPointPlace ℂ a)) with hinf | ⟨c, hc⟩
    · exact False.elim (hq (Or.inl hinf))
    · rw [hc]
      exact ratPointPlace_shift_unit ℂ c b (fun h => hq (Or.inr (hc.trans (congrArg _ h))))
  obtain ⟨a, j, ha, hφw⟩ := ratFunc_shifted_monomial ℂ (φ w)
    (map_ne_zero_iff φ φ.injective |>.mpr hw) b hunit
  have hj : j ≠ 0 := by
    intro hj
    have he : φ w = φ (RatFunc.C a) := by
      rw [hφw, hj, zpow_zero, mul_one]
      exact (φ.commutes a).symm
    have hwc : w = RatFunc.C a := φ.injective he
    have hX : (RatFunc.X : RatFunc ℂ) = RatFunc.C (a + b) := by
      rw [map_add]
      exact sub_eq_iff_eq_add.mp hwc
    apply RatFunc.transcendental_X (K := ℂ)
    rw [hX]
    exact isAlgebraic_algebraMap (a + b)
  obtain ⟨A, m, hrepr⟩ := ratFunc_shifted_laurent ℂ U b hreg
  refine ⟨A.comp (X + C b), m, a, j, ha, hj,
    shifted_laurent_nonconstant U hU A m b hrepr, ?_⟩
  intro t ht
  let v := (ratPointPlace ℂ (t + b)).valuation
  have htb : t + b ≠ b := by
    intro h
    apply ht
    linear_combination h
  have hvw : v w = 1 := ratPointPlace_shift_unit ℂ (t + b) b htb
  have hvU : v U ≤ 1 := hreg (t + b) htb
  have hvφw : v (φ w) = 1 := hunit (t + b) htb
  have hvb : v (RatFunc.C b) ≤ 1 := by
    change (ratPointPlace ℂ (t + b)).valuation (algebraMap ℂ (RatFunc ℂ) b) ≤ 1
    rw [← Valuation.mem_valuationSubring_iff, Place.valuationSubring_valuation]
    exact (ratPointPlace ℂ (t + b)).triv_on_k b
  have hφX : φ RatFunc.X = φ w + RatFunc.C b := by
    change φ RatFunc.X = φ (RatFunc.X - RatFunc.C b) + RatFunc.C b
    rw [map_sub, show φ (RatFunc.C b) = RatFunc.C b from φ.commutes b, sub_add_cancel]
  have hvφX : v (φ RatFunc.X) ≤ 1 := by
    rw [hφX]
    exact (v.map_add _ _).trans (max_le hvφw.le hvb)
  have hew : RatFunc.eval (RingHom.id ℂ) (t + b) w = t := by
    change RatFunc.eval (RingHom.id ℂ) (t + b) (RatFunc.X - RatFunc.C b) = t
    rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub, RatFunc.eval_algebraMap]
    simp
  have heφw : RatFunc.eval (RingHom.id ℂ) (t + b) (φ w) = a * t ^ j := by
    rw [hφw, ratEval_mul ℂ (t + b) _ _ (by
      exact le_of_eq (Valuation.IsTrivialOn.eq_one a ha)) (by rw [map_zpow₀, hvw, one_zpow]),
      ratEval_zpow ℂ (t + b) w hvw, hew, RatFunc.eval_C, RingHom.id_apply]
  have heφX : RatFunc.eval (RingHom.id ℂ) (t + b) (φ RatFunc.X) = a * t ^ j + b := by
    rw [hφX, RatFunc.eval_add _ _
      (denom_eval_ne_zero_of_regular ℂ (t + b) _ hvφw.le)
      (denom_eval_ne_zero_of_regular ℂ (t + b) _ hvb), heφw, RatFunc.eval_C, RingHom.id_apply]
  have hφA : φ (algebraMap (Polynomial ℂ) (RatFunc ℂ) A) = A.aeval (φ RatFunc.X) := by
    rw [← RatFunc.aeval_X_left_eq_algebraMap]
    exact (aeval_algHom_apply φ RatFunc.X A).symm
  have heq : F.aeval U = A.aeval (φ RatFunc.X) / (φ w) ^ m := by
    rw [← hφU, hrepr, map_div₀, map_pow, hφA]
  have hev := congrArg (RatFunc.eval (RingHom.id ℂ) (t + b)) heq
  rw [ratEval_aeval ℂ (t + b) U hvU,
    ratEval_div ℂ (t + b) _ _ (valuation_aeval_le_one v (φ RatFunc.X) hvφX A)
      (by rw [map_pow, hvφw, one_pow]),
    ratEval_aeval ℂ (t + b) _ hvφX, ratEval_pow ℂ (t + b) _ hvφw.le,
    heφw, heφX] at hev
  have heU : RatFunc.eval (RingHom.id ℂ) (t + b) U = A.eval (t + b) / t ^ m := by
    rw [hrepr, ratEval_shifted_laurent ℂ A m (t + b) b htb, add_sub_cancel_right]
  rw [heU] at hev
  simpa only [eval_comp, eval_add, eval_X, eval_C] using hev

end Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization
