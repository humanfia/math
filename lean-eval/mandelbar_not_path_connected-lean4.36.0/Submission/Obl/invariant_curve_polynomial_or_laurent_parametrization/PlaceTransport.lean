import Submission.Port.RealIrreducible
import Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization.InfinityParameter

namespace Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization

open FunctionField
open scoped WithZero

section Transport

variable {k K L : Type*} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]

/-- Transport an intrinsic place along an isomorphism of constant-field algebras. -/
noncomputable def placeComapEquiv (e : K ≃ₐ[k] L) (p : Place k L) : Place k K := by
  let v := p.valuation.comap e.toRingHom
  let : v.IsNontrivial := by
    obtain ⟨a, ha0, ha1⟩ := (inferInstance : p.valuation.IsNontrivial).exists_val_nontrivial
    refine ⟨e.symm a, ?_, ?_⟩
    · change p.valuation (e (e.symm a)) ≠ 0
      rwa [e.apply_symm_apply]
    · change p.valuation (e (e.symm a)) ≠ 1
      rwa [e.apply_symm_apply]
  let : v.IsTrivialOn k := {
    eq_one := fun c hc => by
      change p.valuation (e (algebraMap k K c)) = 1
      rw [e.commutes]
      exact Valuation.IsTrivialOn.eq_one c hc }
  exact placeOfValuation v

/-- Normalization is preserved by a field isomorphism. -/
theorem placeComapEquiv_valuation (e : K ≃ₐ[k] L) (p : Place k L) (x : K) :
    (placeComapEquiv e p).valuation x = p.valuation (e x) := by
  let v := p.valuation.comap e.toRingHom
  have hv : Function.Surjective v := (place_valuation_surjective k L p).comp e.surjective
  have heq : v.IsEquiv (placeComapEquiv e p).valuation := by
    rw [Valuation.isEquiv_iff_valuationSubring, Place.valuationSubring_valuation]
    rfl
  have h := normalized_valuations_eq v (placeComapEquiv e p).valuation hv
    (place_valuation_surjective k K _) heq
  exact congrArg (fun w : Valuation K ℤᵐ⁰ => w x) h.symm

theorem placeComapEquiv_symm (e : K ≃ₐ[k] L) (p : Place k K) :
    placeComapEquiv e (placeComapEquiv e.symm p) = p := by
  apply Place.ext
  rw [← Place.valuationSubring_valuation, ← Place.valuationSubring_valuation]
  congr 1
  ext x
  rw [placeComapEquiv_valuation, placeComapEquiv_valuation, e.symm_apply_apply]

/-- The induced bijection on places. -/
noncomputable def placesEquiv (e : K ≃ₐ[k] L) : Place k L ≃ Place k K where
  toFun := placeComapEquiv e
  invFun := placeComapEquiv e.symm
  left_inv p := placeComapEquiv_symm e.symm p
  right_inv p := placeComapEquiv_symm e p

/-- Rational coordinates associated to a field generator. -/
noncomputable def generatorEquiv (z : K) (hz : Transcendental k z)
    (hgen : IntermediateField.adjoin k {z} = ⊤) : RatFunc k ≃ₐ[k] K :=
  (RatFunc.algEquivOfTranscendental z hz).trans
    ((IntermediateField.equivOfEq hgen).trans IntermediateField.topEquiv)

theorem generatorEquiv_X (z : K) (hz : Transcendental k z)
    (hgen : IntermediateField.adjoin k {z} = ⊤) :
    generatorEquiv z hz hgen RatFunc.X = z := by
  change (((RatFunc.algEquivOfTranscendental z hz) RatFunc.X) : K) = z
  exact RatFunc.algEquivOfTranscendental_X z hz

end Transport

end Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization
