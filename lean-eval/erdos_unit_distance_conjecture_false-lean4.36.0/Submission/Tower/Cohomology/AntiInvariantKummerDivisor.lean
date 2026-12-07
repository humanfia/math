import Submission.Tower.Cohomology.InvariantKummerClassNormalization
import Submission.Tower.Cohomology.QuadraticAntiInvariantKummerAdjustment

/-!
# Divisors of anti-invariant Kummer radicands

A field automorphism transports cube fractional ideals to cube fractional
ideals.  Consequently taking the anti-invariant part `a / tau(a)`, once or
twice, preserves the property that the principal divisor of `a` is a cube.
This is the divisor component of the normalized finite-stage obstruction.
-/

namespace Submission.Tower.Cohomology

open NumberField IsDedekindDomain
open scoped NumberField nonZeroDivisors

variable (E : Type) [Field E] [NumberField E]

/-- The fraction-field equivalence induced by an automorphism of the ring of
integers is the original field automorphism. -/
theorem fractionRingEquiv_mapRingEquiv_eq
    (tau : E ≃+* E) :
    IsFractionRing.ringEquivOfRingEquiv (K := E) (L := E)
        (RingOfIntegers.mapRingEquiv tau) = tau := by
  apply RingEquiv.toRingHom_injective
  apply IsFractionRing.ringHom_ext
    (A := NumberField.RingOfIntegers E)
  intro x
  change
    IsFractionRing.ringEquivOfRingEquiv
        (RingOfIntegers.mapRingEquiv tau)
        (algebraMap (NumberField.RingOfIntegers E) E x) =
      tau (algebraMap (NumberField.RingOfIntegers E) E x)
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  rfl

/-- Taking the anti-invariant part of a unit preserves the property that its
principal fractional ideal is a cube. -/
theorem antiInvariantElement_spanSingleton_is_cube
    (tau : E ≃+* E) (a : Eˣ)
    (hcube : ∃ J : FractionalIdeal
        (NumberField.RingOfIntegers E)⁰ E,
      J ≠ 0 ∧ J ^ 3 =
        FractionalIdeal.spanSingleton
          (NumberField.RingOfIntegers E)⁰ (a : E)) :
    ∃ J : FractionalIdeal (NumberField.RingOfIntegers E)⁰ E,
      J ≠ 0 ∧ J ^ 3 =
        FractionalIdeal.spanSingleton
          (NumberField.RingOfIntegers E)⁰
          ((antiInvariantElement
            (Units.mapEquiv tau.toMulEquiv) a : Eˣ) : E) := by
  obtain ⟨J, hJ0, hJ⟩ := hcube
  let tauO : NumberField.RingOfIntegers E ≃+*
      NumberField.RingOfIntegers E :=
    RingOfIntegers.mapRingEquiv tau
  let tauI : FractionalIdeal (NumberField.RingOfIntegers E)⁰ E ≃+*
      FractionalIdeal (NumberField.RingOfIntegers E)⁰ E :=
    FractionalIdeal.ringEquivOfRingEquiv E E tauO
  refine ⟨J / tauI J, div_ne_zero hJ0 ((map_ne_zero tauI).2 hJ0), ?_⟩
  have hfrac :
      IsFractionRing.ringEquivOfRingEquiv (K := E) (L := E) tauO = tau := by
    exact fractionRingEquiv_mapRingEquiv_eq E tau
  have htauJ :
      (tauI J) ^ 3 =
        FractionalIdeal.spanSingleton
          (NumberField.RingOfIntegers E)⁰ (tau (a : E)) := by
    rw [← map_pow, hJ]
    change
      FractionalIdeal.ringEquivOfRingEquiv E E tauO
          (FractionalIdeal.spanSingleton
            (NumberField.RingOfIntegers E)⁰ (a : E)) = _
    rw [FractionalIdeal.ringEquivOfRingEquiv_spanSingleton, hfrac]
  rw [div_pow, hJ, htauJ,
    FractionalIdeal.spanSingleton_div_spanSingleton]
  simp [antiInvariantElement]

/-- Applying the anti-invariant operation twice also preserves cube
principal divisors. -/
theorem twiceAntiInvariantElement_spanSingleton_is_cube
    (tau : E ≃+* E) (a : Eˣ)
    (hcube : ∃ J : FractionalIdeal
        (NumberField.RingOfIntegers E)⁰ E,
      J ≠ 0 ∧ J ^ 3 =
        FractionalIdeal.spanSingleton
          (NumberField.RingOfIntegers E)⁰ (a : E)) :
    ∃ J : FractionalIdeal (NumberField.RingOfIntegers E)⁰ E,
      J ≠ 0 ∧ J ^ 3 =
        FractionalIdeal.spanSingleton
          (NumberField.RingOfIntegers E)⁰
          ((antiInvariantElement (Units.mapEquiv tau.toMulEquiv)
            (antiInvariantElement
              (Units.mapEquiv tau.toMulEquiv) a) : Eˣ) : E) := by
  exact antiInvariantElement_spanSingleton_is_cube E tau
    (antiInvariantElement (Units.mapEquiv tau.toMulEquiv) a)
    (antiInvariantElement_spanSingleton_is_cube E tau a hcube)

/-- A cube principal divisor has every height-one valuation divisible by
three. -/
theorem three_dvd_count_of_spanSingleton_is_cube
    (a : Eˣ)
    (hcube : ∃ J : FractionalIdeal
        (NumberField.RingOfIntegers E)⁰ E,
      J ≠ 0 ∧ J ^ 3 =
        FractionalIdeal.spanSingleton
          (NumberField.RingOfIntegers E)⁰ (a : E))
    (v : HeightOneSpectrum (NumberField.RingOfIntegers E)) :
    (3 : ℤ) ∣ FractionalIdeal.count E v
      (FractionalIdeal.spanSingleton
        (NumberField.RingOfIntegers E)⁰ (a : E)) := by
  obtain ⟨J, _, hJ⟩ := hcube
  have hcount := congrArg (FractionalIdeal.count E v) hJ
  rw [FractionalIdeal.count_pow] at hcount
  rw [← hcount]
  exact ⟨FractionalIdeal.count E v J, rfl⟩

section Unramified

variable (K : Type) [Field K] [NumberField K] [Algebra K E]
  [FiniteDimensional K E] [IsGalois K E]

/-- Trivial descended base ideal plus invariance modulo cubes gives a cube
principal divisor even after the two anti-invariant normalizations. -/
theorem twiceAntiInvariantElement_spanSingleton_is_cube_of_baseIdeal_eq_one
    (hunram : Submission.Tower.IsEverywhereUnramified K E)
    (tau : E ≃+* E) (a : Eˣ)
    (hinv : ∀ sigma : E ≃ₐ[K] E, ∃ b : Eˣ,
      Units.map sigma a / a = b ^ 3)
    (hbase : unramifiedKummerBaseIdealHom K E a = 1) :
    ∃ J : FractionalIdeal (NumberField.RingOfIntegers E)⁰ E,
      J ≠ 0 ∧ J ^ 3 =
        FractionalIdeal.spanSingleton
          (NumberField.RingOfIntegers E)⁰
          ((antiInvariantElement (Units.mapEquiv tau.toMulEquiv)
            (antiInvariantElement
              (Units.mapEquiv tau.toMulEquiv) a) : Eˣ) : E) := by
  exact twiceAntiInvariantElement_spanSingleton_is_cube E tau a
    (spanSingleton_is_cube_of_unramifiedKummerBaseIdealHom_eq_one
      K E hunram a hinv hbase)

end Unramified

end Submission.Tower.Cohomology
