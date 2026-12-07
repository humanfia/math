import Submission.Port.RealIrreducible
import Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization.ValuationExtension

namespace Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization

open scoped WithZero
open FunctionField

/-- Equivalent discrete valuations differ by a positive integral exponent when the first
valuation is normalized. -/
theorem equivalent_valuation_eq_pow {K : Type*} [Field K] (v w : Valuation K ℤᵐ⁰)
    (hv : Function.Surjective v) (heq : v.IsEquiv w) :
    ∃ e : ℕ, 0 < e ∧ ∀ x : K, w x = v x ^ e := by
  obtain ⟨π, hπ⟩ := hv (WithZero.exp (1 : ℤ))
  have hπpos : 1 < v π := by rw [hπ]; exact WithZero.one_lt_exp_iff.mpr (by omega)
  have hwpos : 1 < w π := heq.one_lt_iff_one_lt.mp hπpos
  have hwne : w π ≠ 0 := ne_of_gt (zero_lt_one.trans hwpos)
  let e := WithZero.log (w π)
  have hepos : 0 < e := by
    apply WithZero.one_lt_exp_iff.mp
    rwa [WithZero.exp_log hwne]
  have heN : 0 < e.toNat := by omega
  refine ⟨e.toNat, heN, fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx, heN.ne']
  let m := WithZero.log (v x)
  have hvx : v x = WithZero.exp m := (WithZero.exp_log (v.ne_zero_iff.mpr hx)).symm
  have hpow : v (π ^ m) = v x := by
    rw [map_zpow₀, hπ, hvx, ← WithZero.exp_zsmul]
    congr 1
    simp
  have hwpow := heq.eq_iff.mp hpow
  rw [map_zpow₀] at hwpow
  rw [← hwpow, ← WithZero.exp_log hwne, hvx, ← WithZero.exp_zsmul,
    ← WithZero.exp_nsmul]
  congr 1
  dsimp only [e, m]
  rw [Int.nsmul_eq_mul, Int.toNat_of_nonneg hepos.le]
  change m * e = e * m
  exact mul_comm m e

/-- Equivalent normalized integer-valued valuations are equal. -/
theorem normalized_valuations_eq {K : Type*} [Field K] (v w : Valuation K ℤᵐ⁰)
    (hv : Function.Surjective v) (hw : Function.Surjective w) (heq : v.IsEquiv w) : v = w := by
  obtain ⟨e, he, hwe⟩ := equivalent_valuation_eq_pow v w hv heq
  obtain ⟨f, hf, hvf⟩ := equivalent_valuation_eq_pow w v hw heq.symm
  obtain ⟨π, hπ⟩ := hv (WithZero.exp (1 : ℤ))
  have h := hvf π
  rw [hwe π, hπ, ← pow_mul] at h
  have hlog := congrArg WithZero.log h
  simp only [WithZero.log_pow, WithZero.log_exp, nsmul_eq_mul, mul_one] at hlog
  have hef : e * f = 1 := by exact_mod_cast hlog.symm
  have he1 : e = 1 := by nlinarith
  ext x
  rw [hwe x, he1, pow_one]

section Places

variable (k K : Type*) [Field k] [Field K] [Algebra k K]

theorem place_valuation_surjective (v : Place k K) : Function.Surjective v.valuation := by
  exact v.normalization.surjective.comp
    (MonoidWithZeroHom.ValueGroup₀.restrict₀_surjective
      (MonoidWithZeroHom.ofClass v.toValuationSubring.valuation))

theorem placeOfValuation_valuation_eq (v : Valuation K ℤᵐ⁰)
    [v.IsNontrivial] [v.IsTrivialOn k] (hv : Function.Surjective v) :
    (placeOfValuation (k := k) v).valuation = v :=
  normalized_valuations_eq _ _ (place_valuation_surjective k K _) hv
    (placeOfValuation_isEquiv v).symm

/-- The positive ramification exponent of a place under a finite field embedding. -/
theorem exists_place_ramification_exponent (φ : K →ₐ[k] K)
    [FiniteDimensional φ.fieldRange K] (v : Place k K) :
    ∃ e : ℕ, 0 < e ∧ ∀ x : K,
      v.valuation (φ x) = (placePullback φ v).valuation x ^ e :=
  equivalent_valuation_eq_pow (placePullback φ v).valuation (v.valuation.comap φ.toRingHom)
    (place_valuation_surjective k K _) (placePullback_valuation_isEquiv φ v).symm

end Places

end Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization
