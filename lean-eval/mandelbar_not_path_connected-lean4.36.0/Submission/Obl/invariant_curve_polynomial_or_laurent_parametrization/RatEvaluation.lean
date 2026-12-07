import Submission.Port.RealIrreducible
import Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization.RatFuncPlaces

-- v4.36 port: noncomputable section
noncomputable section


namespace Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization

open Polynomial
open scoped WithZero

section Evaluation

variable (k : Type*) [Field k]

/-- Rational functions regular at a chosen finite parameter value. -/
def regularRatFunc (a : k) : Subalgebra k (RatFunc k) where
  carrier := {f | (ratPointPlace k a).valuation f ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' {f g} hf hg := ((ratPointPlace k a).valuation.map_add f g).trans (max_le hf hg)
  mul_mem' {f g} hf hg := by
    change (ratPointPlace k a).valuation (f * g) ≤ 1
    rw [map_mul]
    exact (mul_le_mul' hf hg).trans_eq (one_mul 1)
  algebraMap_mem' c := by
    change (ratPointPlace k a).valuation (algebraMap k (RatFunc k) c) ≤ 1
    rw [← Valuation.mem_valuationSubring_iff, FunctionField.Place.valuationSubring_valuation]
    exact (ratPointPlace k a).triv_on_k c

theorem denom_eval_ne_zero_of_regular (a : k) (f : RatFunc k)
    (hf : (ratPointPlace k a).valuation f ≤ 1) : f.denom.eval a ≠ 0 :=
  mt (ratPointPlace_pole_iff k a f).mpr (not_lt_of_ge hf)

/-- Evaluation is an algebra homomorphism on the ring of functions regular at a. -/
noncomputable def ratEvaluation (a : k) : regularRatFunc k a →ₐ[k] k where
  toFun f := RatFunc.eval (RingHom.id k) a (f : RatFunc k)
  map_zero' := RatFunc.eval_zero _ _
  map_one' := RatFunc.eval_one _ _
  map_add' f g := RatFunc.eval_add _ _
    (denom_eval_ne_zero_of_regular k a f f.property)
    (denom_eval_ne_zero_of_regular k a g g.property)
  map_mul' f g := RatFunc.eval_mul _ _
    (denom_eval_ne_zero_of_regular k a f f.property)
    (denom_eval_ne_zero_of_regular k a g g.property)
  commutes' _c := RatFunc.eval_C _ _

theorem ratEval_pow (a : k) (f : RatFunc k)
    (hf : (ratPointPlace k a).valuation f ≤ 1) (n : ℕ) :
    RatFunc.eval (RingHom.id k) a (f ^ n) = (RatFunc.eval (RingHom.id k) a f) ^ n := by
  let z : regularRatFunc k a := ⟨f, hf⟩
  exact map_pow (ratEvaluation k a) z n

theorem ratEval_aeval (a : k) (f : RatFunc k)
    (hf : (ratPointPlace k a).valuation f ≤ 1) (P : Polynomial k) :
    RatFunc.eval (RingHom.id k) a (P.aeval f) =
      P.eval (RatFunc.eval (RingHom.id k) a f) := by
  let z : regularRatFunc k a := ⟨f, hf⟩
  have hcoe := aeval_algHom_apply (regularRatFunc k a).val z P
  change P.aeval f = ((P.aeval z : regularRatFunc k a) : RatFunc k) at hcoe
  rw [hcoe]
  change ratEvaluation k a (P.aeval z) = _
  rw [← aeval_algHom_apply]
  rfl

theorem ratEval_mul (a : k) (f g : RatFunc k)
    (hf : (ratPointPlace k a).valuation f ≤ 1)
    (hg : (ratPointPlace k a).valuation g ≤ 1) :
    RatFunc.eval (RingHom.id k) a (f * g) =
      RatFunc.eval (RingHom.id k) a f * RatFunc.eval (RingHom.id k) a g :=
  RatFunc.eval_mul _ _ (denom_eval_ne_zero_of_regular k a f hf)
    (denom_eval_ne_zero_of_regular k a g hg)

theorem ratEval_inv (a : k) (f : RatFunc k)
    (hf : (ratPointPlace k a).valuation f = 1) :
    RatFunc.eval (RingHom.id k) a f⁻¹ = (RatFunc.eval (RingHom.id k) a f)⁻¹ := by
  have hf0 : f ≠ 0 := by intro h; simp [h] at hf
  have hi : (ratPointPlace k a).valuation f⁻¹ ≤ 1 := by rw [map_inv₀, hf, inv_one]
  apply eq_inv_of_mul_eq_one_left
  rw [← ratEval_mul k a f⁻¹ f hi hf.le, inv_mul_cancel₀ hf0, RatFunc.eval_one]

theorem ratEval_zpow (a : k) (f : RatFunc k)
    (hf : (ratPointPlace k a).valuation f = 1) (n : ℤ) :
    RatFunc.eval (RingHom.id k) a (f ^ n) = (RatFunc.eval (RingHom.id k) a f) ^ n := by
  cases n with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using ratEval_pow k a f hf.le n
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc, ratEval_inv k a (f ^ (n + 1)) (by simp [hf]),
      ratEval_pow k a f hf.le]

theorem ratEval_div (a : k) (f g : RatFunc k)
    (hf : (ratPointPlace k a).valuation f ≤ 1)
    (hg : (ratPointPlace k a).valuation g = 1) :
    RatFunc.eval (RingHom.id k) a (f / g) =
      RatFunc.eval (RingHom.id k) a f / RatFunc.eval (RingHom.id k) a g := by
  rw [div_eq_mul_inv, ratEval_mul k a f g⁻¹ hf (by rw [map_inv₀, hg, inv_one]),
    ratEval_inv k a g hg, div_eq_mul_inv]

end Evaluation

end Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization
