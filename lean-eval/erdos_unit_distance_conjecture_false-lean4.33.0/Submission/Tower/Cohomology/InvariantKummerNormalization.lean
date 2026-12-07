import Submission.Tower.Cohomology.UnramifiedInvariantKummerDivisor
import Mathlib.NumberTheory.NumberField.ClassNumber

/-!
# Multiplicative normalization of invariant Kummer divisors

The divisor descended from an invariant Kummer radicand is multiplicative.
This file bundles it as a monoid homomorphism and proves that a unit coming
from the base field descends to its ordinary principal fractional ideal.
These facts let us normalize radicands by fixed representatives of ideal
classes without making incompatible choices of primes upstairs.
-/

namespace Submission.Tower.Cohomology

open NumberField IsDedekindDomain
open scoped NumberField nonZeroDivisors

variable (K E : Type) [Field K] [NumberField K]
  [Field E] [NumberField E] [Algebra K E]
  [FiniteDimensional K E] [IsGalois K E]

/-- The chosen descended exponent is additive under multiplication of
radicands. -/
theorem unramifiedKummerBaseExponent_mul (a b : Eˣ) :
    unramifiedKummerBaseExponent K E (a * b) =
      unramifiedKummerBaseExponent K E a +
        unramifiedKummerBaseExponent K E b := by
  ext p
  rw [unramifiedKummerBaseExponent_apply]
  change
    FractionalIdeal.count E
        (unramifiedKummerChosenHeightOnePrimeOver K E p)
        (FractionalIdeal.spanSingleton
          (NumberField.RingOfIntegers E)⁰ ((a * b : Eˣ) : E)) =
      FractionalIdeal.count E
          (unramifiedKummerChosenHeightOnePrimeOver K E p)
          (FractionalIdeal.spanSingleton
            (NumberField.RingOfIntegers E)⁰ (a : E)) +
        FractionalIdeal.count E
          (unramifiedKummerChosenHeightOnePrimeOver K E p)
          (FractionalIdeal.spanSingleton
            (NumberField.RingOfIntegers E)⁰ (b : E))
  rw [show ((a * b : Eˣ) : E) = (a : E) * (b : E) by rfl,
    ← FractionalIdeal.spanSingleton_mul_spanSingleton]
  rw [FractionalIdeal.count_mul E _
    (FractionalIdeal.spanSingleton_ne_zero_iff.mpr (Units.ne_zero a))
    (FractionalIdeal.spanSingleton_ne_zero_iff.mpr (Units.ne_zero b))]

/-- The descended base ideal is multiplicative in the radicand. -/
theorem unramifiedKummerBaseIdeal_mul (a b : Eˣ) :
    unramifiedKummerBaseIdeal K E (a * b) =
      unramifiedKummerBaseIdeal K E a *
        unramifiedKummerBaseIdeal K E b := by
  unfold unramifiedKummerBaseIdeal
  rw [unramifiedKummerBaseExponent_mul K E a b,
    Submission.Tower.FractionalIdealExponents.ofExponent_add]

/-- The chosen descended exponent of the unit radicand is zero. -/
theorem unramifiedKummerBaseExponent_one :
    unramifiedKummerBaseExponent K E 1 = 0 := by
  ext p
  rw [unramifiedKummerBaseExponent_apply]
  change FractionalIdeal.count E _
      (FractionalIdeal.spanSingleton
        (NumberField.RingOfIntegers E)⁰ (1 : E)) = 0
  rw [FractionalIdeal.spanSingleton_one, FractionalIdeal.count_one]

/-- The descended base ideal of the unit radicand is the unit ideal. -/
theorem unramifiedKummerBaseIdeal_one :
    unramifiedKummerBaseIdeal K E 1 = 1 := by
  unfold unramifiedKummerBaseIdeal
  rw [unramifiedKummerBaseExponent_one K E,
    Submission.Tower.FractionalIdealExponents.ofExponent_zero]

/-- The nonzero descended base ideal, bundled multiplicatively. -/
noncomputable def unramifiedKummerBaseIdealHom :
    Eˣ →* (FractionalIdeal
      (NumberField.RingOfIntegers K)⁰ K)ˣ where
  toFun a := Units.mk0 (unramifiedKummerBaseIdeal K E a)
    (unramifiedKummerBaseIdeal_ne_zero K E a)
  map_one' := by
    apply Units.ext
    exact unramifiedKummerBaseIdeal_one K E
  map_mul' a b := by
    apply Units.ext
    exact unramifiedKummerBaseIdeal_mul K E a b

@[simp]
theorem unramifiedKummerBaseIdealHom_coe (a : Eˣ) :
    ((unramifiedKummerBaseIdealHom K E a :
        (FractionalIdeal (NumberField.RingOfIntegers K)⁰ K)ˣ) :
      FractionalIdeal (NumberField.RingOfIntegers K)⁰ K) =
      unramifiedKummerBaseIdeal K E a :=
  rfl

/-- In an unramified extension, the chosen exponent of a base-field unit is
the exponent of its principal ideal downstairs. -/
theorem unramifiedKummerBaseExponent_map_baseUnit
    (hunram : Submission.Tower.IsEverywhereUnramified K E)
    (x : Kˣ) :
    unramifiedKummerBaseExponent K E
        (Units.map (algebraMap K E).toMonoidHom x) =
      Submission.Tower.FractionalIdealExponents.exponent
        (toPrincipalIdeal (NumberField.RingOfIntegers K) K x) := by
  ext p
  rw [unramifiedKummerBaseExponent_apply,
    Submission.Tower.FractionalIdealExponents.exponent_apply]
  let P := unramifiedKummerChosenHeightOnePrimeOver K E p
  have hram : P.asIdeal.ramificationIdx
      (NumberField.RingOfIntegers K) = 1 :=
    hunram.unramified_at_finite p.asIdeal P.asIdeal p.isPrime p.ne_bot
      (unramifiedKummerChosenPrimeOver K E p).2
  have hfrac :
      (IsFractionRing.map
        (j := algebraMap (NumberField.RingOfIntegers K)
          (NumberField.RingOfIntegers E))
        (FaithfulSMul.algebraMap_injective
          (NumberField.RingOfIntegers K)
          (NumberField.RingOfIntegers E)) : K →+* E) =
        algebraMap K E := by
    apply IsFractionRing.ringHom_ext
      (A := NumberField.RingOfIntegers K)
    intro z
    unfold IsFractionRing.map
    rw [IsLocalization.map_eq]
    exact
      (IsScalarTower.algebraMap_apply
          (NumberField.RingOfIntegers K)
          (NumberField.RingOfIntegers E) E z).symm.trans
        (IsScalarTower.algebraMap_apply
          (NumberField.RingOfIntegers K) K E z)
  have hspan :
      FractionalIdeal.spanSingleton
          (NumberField.RingOfIntegers E)⁰
          ((Units.map (algebraMap K E).toMonoidHom x : Eˣ) : E) =
        FractionalIdeal.extendedHom E (NumberField.RingOfIntegers E)
          (FractionalIdeal.spanSingleton
            (NumberField.RingOfIntegers K)⁰ (x : K)) := by
    exact
      (congrArg
          (FractionalIdeal.spanSingleton
            (NumberField.RingOfIntegers E)⁰)
          (RingHom.congr_fun hfrac (x : K))).symm.trans
        (FractionalIdeal.extendedHom_spanSingleton
          (A := NumberField.RingOfIntegers K) (K := K)
          E (NumberField.RingOfIntegers E) (x : K)).symm
  rw [hspan, ← coe_toPrincipalIdeal]
  rw [← Submission.Tower.FractionalIdealExponents.ofExponent_exponent
    (toPrincipalIdeal (NumberField.RingOfIntegers K) K x)]
  rw [Submission.Tower.FractionalIdealExponents.count_extendedHom_ofExponent
    _ P hram]
  rw [unramifiedKummerChosenHeightOnePrimeOver_under,
    Submission.Tower.FractionalIdealExponents.count_ofExponent]

/-- In an unramified extension, the descended base ideal of a base-field unit
is its principal fractional ideal downstairs. -/
theorem unramifiedKummerBaseIdeal_map_baseUnit
    (hunram : Submission.Tower.IsEverywhereUnramified K E)
    (x : Kˣ) :
    unramifiedKummerBaseIdeal K E
        (Units.map (algebraMap K E).toMonoidHom x) =
      (toPrincipalIdeal (NumberField.RingOfIntegers K) K x :
        (FractionalIdeal (NumberField.RingOfIntegers K)⁰ K)ˣ) := by
  unfold unramifiedKummerBaseIdeal
  rw [unramifiedKummerBaseExponent_map_baseUnit K E hunram x,
    Submission.Tower.FractionalIdealExponents.ofExponent_exponent]

end Submission.Tower.Cohomology
