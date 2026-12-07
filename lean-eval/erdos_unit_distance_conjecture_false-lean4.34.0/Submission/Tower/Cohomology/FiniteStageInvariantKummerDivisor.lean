import Submission.Tower.Cohomology.FiniteStageIdealDescent
import Mathlib.Data.Int.ModEq

/-!
# Divisor descent for invariant finite-stage Kummer radicands

If a radicand in a finite unramified Galois stage is fixed modulo cubes, its
valuations are congruent modulo three at all primes over the same base prime.
Choosing one prime over every base prime therefore produces a base fractional
ideal whose extension differs from the radicand's principal ideal by an actual
cube.  This is the divisor-theoretic part of the finite-stage Kummer
localization argument; no reciprocity or approximation theorem is used.
-/

namespace Submission.Tower.TowerUnits

open NumberField
open scoped NumberField nonZeroDivisors

set_option linter.style.haveILetI false

variable (F : Type) [Field F] [NumberField F]

/-- If a finite-stage radicand is Galois invariant modulo cubes, its
principal-ideal exponents are congruent modulo three at all primes over the
same base prime. -/
theorem count_spanSingleton_modEq_three_of_kummer_invariant
    (L : FiniteStageUnitNorms.Stage F)
    (a : L.fieldˣ)
    (hinv : ∀ σ : L.field ≃ₐ[F] L.field, ∃ b : L.fieldˣ,
      Units.map σ a / a = b ^ 3)
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (P Q : p.asIdeal.primesOver (𝓞 L.field)) :
    Int.ModEq 3
      (FractionalIdeal.count L.field
        ⟨P.1, P.2.1,
          Ideal.ne_bot_of_mem_primesOver p.ne_bot P.2⟩
        (FractionalIdeal.spanSingleton (𝓞 L.field)⁰ (a : L.field)))
      (FractionalIdeal.count L.field
        ⟨Q.1, Q.2.1,
          Ideal.ne_bot_of_mem_primesOver p.ne_bot Q.2⟩
        (FractionalIdeal.spanSingleton (𝓞 L.field)⁰ (a : L.field))) := by
  let vP : IsDedekindDomain.HeightOneSpectrum (𝓞 L.field) :=
    ⟨P.1, P.2.1,
      Ideal.ne_bot_of_mem_primesOver p.ne_bot P.2⟩
  let vQ : IsDedekindDomain.HeightOneSpectrum (𝓞 L.field) :=
    ⟨Q.1, Q.2.1,
      Ideal.ne_bot_of_mem_primesOver p.ne_bot Q.2⟩
  obtain ⟨σ, hσ⟩ := Ideal.exists_comap_galRestrict_eq
    (𝓞 F) F L.field (𝓞 L.field) Q.2 P.2
  have hmap : Ideal.map
      (galRestrict (𝓞 F) F L.field (𝓞 L.field) σ).toRingHom P.1 = Q.1 := by
    rw [← hσ]
    exact Ideal.map_comap_eq_self_of_equiv _ _
  have hv : IsDedekindDomain.HeightOneSpectrum.equivOfRingEquiv
      (RingOfIntegers.mapRingEquiv σ.toRingEquiv) vP = vQ := by
    apply IsDedekindDomain.HeightOneSpectrum.ext_iff.mpr
    calc
      (IsDedekindDomain.HeightOneSpectrum.equivOfRingEquiv
          (RingOfIntegers.mapRingEquiv σ.toRingEquiv) vP).asIdeal =
          (σ • P).1 := equiv_heightOne_eq_smul F L σ p P
      _ = Q.1 := hmap
      _ = vQ.asIdeal := rfl
  obtain ⟨b, hb⟩ := hinv σ
  have hσaUnits : Units.map σ a = b ^ 3 * a :=
    eq_mul_of_div_eq hb
  have hσa : σ.toRingEquiv (a : L.field) =
      (b : L.field) ^ 3 * (a : L.field) := by
    exact congrArg Units.val hσaUnits
  let I : (FractionalIdeal (𝓞 L.field)⁰ L.field)ˣ :=
    Units.mk0
      (FractionalIdeal.spanSingleton (𝓞 L.field)⁰ (a : L.field))
      (FractionalIdeal.spanSingleton_ne_zero_iff.mpr (Units.ne_zero a))
  have htransport :=
    Submission.Tower.FractionalIdealExponents.count_ringEquivOfRingEquiv
      (K := L.field) (L := L.field)
      (RingOfIntegers.mapRingEquiv σ.toRingEquiv) I vP
  change FractionalIdeal.count L.field _
      (stageFractionalIdealAction F L σ
        (FractionalIdeal.spanSingleton (𝓞 L.field)⁰ (a : L.field))) =
      FractionalIdeal.count L.field vP
        (FractionalIdeal.spanSingleton (𝓞 L.field)⁰ (a : L.field))
      at htransport
  rw [hv, stageFractionalIdealAction,
    FractionalIdeal.ringEquivOfRingEquiv_spanSingleton,
    fractionRingEquiv_mapRingEquiv_eq F L σ, hσa,
    ← FractionalIdeal.spanSingleton_mul_spanSingleton,
    ← FractionalIdeal.spanSingleton_pow] at htransport
  have hbIdeal :
      FractionalIdeal.spanSingleton (𝓞 L.field)⁰ (b : L.field) ≠ 0 :=
    FractionalIdeal.spanSingleton_ne_zero_iff.mpr (Units.ne_zero b)
  have haIdeal :
      FractionalIdeal.spanSingleton (𝓞 L.field)⁰ (a : L.field) ≠ 0 :=
    FractionalIdeal.spanSingleton_ne_zero_iff.mpr (Units.ne_zero a)
  rw [FractionalIdeal.count_mul L.field vQ (pow_ne_zero 3 hbIdeal) haIdeal,
    FractionalIdeal.count_pow] at htransport
  change Int.ModEq 3
    (FractionalIdeal.count L.field vP
      (FractionalIdeal.spanSingleton (𝓞 L.field)⁰ (a : L.field)))
    (FractionalIdeal.count L.field vQ
      (FractionalIdeal.spanSingleton (𝓞 L.field)⁰ (a : L.field)))
  rw [Int.modEq_iff_dvd]
  refine ⟨-FractionalIdeal.count L.field vQ
    (FractionalIdeal.spanSingleton (𝓞 L.field)⁰ (b : L.field)), ?_⟩
  rw [← htransport]
  ring

/-- The nonzero principal fractional ideal of a finite-stage Kummer
radicand. -/
noncomputable def finiteStageKummerPrincipalIdeal
    (L : FiniteStageUnitNorms.Stage F) (a : L.fieldˣ) :
    (FractionalIdeal (𝓞 L.field)⁰ L.field)ˣ :=
  Units.mk0
    (FractionalIdeal.spanSingleton (𝓞 L.field)⁰ (a : L.field))
    (FractionalIdeal.spanSingleton_ne_zero_iff.mpr (Units.ne_zero a))

@[simp]
theorem finiteStageKummerPrincipalIdeal_coe
    (L : FiniteStageUnitNorms.Stage F) (a : L.fieldˣ) :
    (finiteStageKummerPrincipalIdeal F L a :
        FractionalIdeal (𝓞 L.field)⁰ L.field) =
      FractionalIdeal.spanSingleton (𝓞 L.field)⁰ (a : L.field) :=
  rfl

/-- Choose the valuation of the radicand at one prime above each base prime.
This is finitely supported because the principal divisor is. -/
noncomputable def finiteStageKummerBaseExponent
    (L : FiniteStageUnitNorms.Stage F) (a : L.fieldˣ) :
    IsDedekindDomain.HeightOneSpectrum (𝓞 F) →₀ ℤ :=
  (Submission.Tower.FractionalIdealExponents.exponent
      (finiteStageKummerPrincipalIdeal F L a)).comapDomain
    (chosenHeightOnePrimeOver F L)
    (chosenHeightOnePrimeOver_injective F L).injOn

@[simp]
theorem finiteStageKummerBaseExponent_apply
    (L : FiniteStageUnitNorms.Stage F) (a : L.fieldˣ)
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    finiteStageKummerBaseExponent F L a p =
      FractionalIdeal.count L.field (chosenHeightOnePrimeOver F L p)
        (FractionalIdeal.spanSingleton (𝓞 L.field)⁰ (a : L.field)) :=
  rfl

/-- The base fractional ideal whose extension agrees with the radicand's
principal divisor modulo cubes. -/
noncomputable def finiteStageKummerBaseIdeal
    (L : FiniteStageUnitNorms.Stage F) (a : L.fieldˣ) :
    FractionalIdeal (𝓞 F)⁰ F :=
  Submission.Tower.FractionalIdealExponents.ofExponent
    (finiteStageKummerBaseExponent F L a)

theorem finiteStageKummerBaseIdeal_ne_zero
    (L : FiniteStageUnitNorms.Stage F) (a : L.fieldˣ) :
    finiteStageKummerBaseIdeal F L a ≠ 0 :=
  Submission.Tower.FractionalIdealExponents.ofExponent_ne_zero _

/-- The extension to the finite stage of the chosen base divisor. -/
noncomputable def finiteStageKummerExtendedBaseIdeal
    (L : FiniteStageUnitNorms.Stage F) (a : L.fieldˣ) :
    (FractionalIdeal (𝓞 L.field)⁰ L.field)ˣ :=
  Units.mk0
    (FractionalIdeal.extendedHom L.field (𝓞 L.field)
      (finiteStageKummerBaseIdeal F L a))
    ((FractionalIdeal.extendedHom_eq_zero_iff
      L.field (𝓞 L.field)).not.mpr
        (finiteStageKummerBaseIdeal_ne_zero F L a))

@[simp]
theorem finiteStageKummerExtendedBaseIdeal_coe
    (L : FiniteStageUnitNorms.Stage F) (a : L.fieldˣ) :
    (finiteStageKummerExtendedBaseIdeal F L a :
        FractionalIdeal (𝓞 L.field)⁰ L.field) =
      FractionalIdeal.extendedHom L.field (𝓞 L.field)
        (finiteStageKummerBaseIdeal F L a) :=
  rfl

/-- Divide the exponentwise discrepancy between the principal divisor and
the extended base divisor by three.  Divisibility is proved below from
Kummer invariance. -/
noncomputable def finiteStageKummerResidualExponent
    (L : FiniteStageUnitNorms.Stage F) (a : L.fieldˣ) :
    IsDedekindDomain.HeightOneSpectrum (𝓞 L.field) →₀ ℤ :=
  ((Submission.Tower.FractionalIdealExponents.exponent
      (finiteStageKummerPrincipalIdeal F L a)) -
    (Submission.Tower.FractionalIdealExponents.exponent
      (finiteStageKummerExtendedBaseIdeal F L a))).mapRange
      (fun z : ℤ ↦ z / 3) (by norm_num)

@[simp]
theorem finiteStageKummerResidualExponent_apply
    (L : FiniteStageUnitNorms.Stage F) (a : L.fieldˣ)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 L.field)) :
    finiteStageKummerResidualExponent F L a v =
      (FractionalIdeal.count L.field v
          (FractionalIdeal.spanSingleton (𝓞 L.field)⁰ (a : L.field)) -
        FractionalIdeal.count L.field v
          (FractionalIdeal.extendedHom L.field (𝓞 L.field)
            (finiteStageKummerBaseIdeal F L a))) / 3 := by
  rfl

/-- At every stage prime, the discrepancy between the radicand divisor and
the extended chosen base divisor is divisible by three. -/
theorem three_dvd_count_spanSingleton_sub_extendedBase
    (L : FiniteStageUnitNorms.Stage F)
    (a : L.fieldˣ)
    (hinv : ∀ σ : L.field ≃ₐ[F] L.field, ∃ b : L.fieldˣ,
      Units.map σ a / a = b ^ 3)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 L.field)) :
    (3 : ℤ) ∣
      FractionalIdeal.count L.field v
          (FractionalIdeal.spanSingleton (𝓞 L.field)⁰ (a : L.field)) -
        FractionalIdeal.count L.field v
          (FractionalIdeal.extendedHom L.field (𝓞 L.field)
            (finiteStageKummerBaseIdeal F L a)) := by
  let p : IsDedekindDomain.HeightOneSpectrum (𝓞 F) :=
    v.under (𝓞 F)
  let Q : p.asIdeal.primesOver (𝓞 L.field) := by
    refine ⟨v.asIdeal, v.isPrime, ?_⟩
    change v.asIdeal.LiesOver (v.asIdeal.under (𝓞 F))
    exact inferInstance
  have hunr : v.asIdeal.ramificationIdx (𝓞 F) = 1 := by
    exact finite_galois_subextension_of_maximalUnramified_locally_unramified
      F 3 p.asIdeal p.isPrime p.ne_bot L.field v.asIdeal Q.2
  have hext :
      FractionalIdeal.count L.field v
          (FractionalIdeal.extendedHom L.field (𝓞 L.field)
            (finiteStageKummerBaseIdeal F L a)) =
        FractionalIdeal.count L.field (chosenHeightOnePrimeOver F L p)
          (FractionalIdeal.spanSingleton (𝓞 L.field)⁰ (a : L.field)) := by
    change FractionalIdeal.count L.field v
        (FractionalIdeal.extendedHom L.field (𝓞 L.field)
          (Submission.Tower.FractionalIdealExponents.ofExponent
            (finiteStageKummerBaseExponent F L a))) = _
    rw [Submission.Tower.FractionalIdealExponents.count_extendedHom_ofExponent
      (finiteStageKummerBaseExponent F L a) v hunr]
    change finiteStageKummerBaseExponent F L a p = _
    rw [finiteStageKummerBaseExponent_apply]
  have hmod := count_spanSingleton_modEq_three_of_kummer_invariant
    F L a hinv p (chosenPrimeOver F L p) Q
  change Int.ModEq 3
    (FractionalIdeal.count L.field (chosenHeightOnePrimeOver F L p)
      (FractionalIdeal.spanSingleton (𝓞 L.field)⁰ (a : L.field)))
    (FractionalIdeal.count L.field v
      (FractionalIdeal.spanSingleton (𝓞 L.field)⁰ (a : L.field)))
    at hmod
  rw [Int.modEq_iff_dvd] at hmod
  rw [← hext] at hmod
  exact hmod

/-- The residual fractional ideal reconstructed from the divided
discrepancy exponents. -/
noncomputable def finiteStageKummerResidualIdeal
    (L : FiniteStageUnitNorms.Stage F) (a : L.fieldˣ) :
    FractionalIdeal (𝓞 L.field)⁰ L.field :=
  Submission.Tower.FractionalIdealExponents.ofExponent
    (finiteStageKummerResidualExponent F L a)

theorem finiteStageKummerResidualIdeal_ne_zero
    (L : FiniteStageUnitNorms.Stage F) (a : L.fieldˣ) :
    finiteStageKummerResidualIdeal F L a ≠ 0 :=
  Submission.Tower.FractionalIdealExponents.ofExponent_ne_zero _

/-- Divisor descent for invariant Kummer radicands: the radicand's principal
fractional ideal is the extension of a base ideal times an actual cube. -/
theorem extendedBase_mul_residual_cube_eq_spanSingleton
    (L : FiniteStageUnitNorms.Stage F)
    (a : L.fieldˣ)
    (hinv : ∀ σ : L.field ≃ₐ[F] L.field, ∃ b : L.fieldˣ,
      Units.map σ a / a = b ^ 3) :
    FractionalIdeal.extendedHom L.field (𝓞 L.field)
          (finiteStageKummerBaseIdeal F L a) *
        finiteStageKummerResidualIdeal F L a ^ 3 =
      FractionalIdeal.spanSingleton (𝓞 L.field)⁰ (a : L.field) := by
  apply Submission.Tower.FractionalIdealExponents.eq_of_count_eq
  · exact mul_ne_zero
      ((FractionalIdeal.extendedHom_eq_zero_iff
        L.field (𝓞 L.field)).not.mpr
          (finiteStageKummerBaseIdeal_ne_zero F L a))
      (pow_ne_zero 3
        (Submission.Tower.FractionalIdealExponents.ofExponent_ne_zero _))
  · exact FractionalIdeal.spanSingleton_ne_zero_iff.mpr (Units.ne_zero a)
  · intro v
    have hdvd := three_dvd_count_spanSingleton_sub_extendedBase
      F L a hinv v
    have hext0 : FractionalIdeal.extendedHom L.field (𝓞 L.field)
        (finiteStageKummerBaseIdeal F L a) ≠ 0 :=
      (FractionalIdeal.extendedHom_eq_zero_iff
        L.field (𝓞 L.field)).not.mpr
          (finiteStageKummerBaseIdeal_ne_zero F L a)
    have hres0 : finiteStageKummerResidualIdeal F L a ≠ 0 :=
      finiteStageKummerResidualIdeal_ne_zero F L a
    rw [FractionalIdeal.count_mul L.field v hext0
        (pow_ne_zero 3 hres0)]
    rw [FractionalIdeal.count_pow]
    change
      FractionalIdeal.count L.field v
          (FractionalIdeal.extendedHom L.field (𝓞 L.field)
            (finiteStageKummerBaseIdeal F L a)) +
        (3 : ℤ) * FractionalIdeal.count L.field v
          (Submission.Tower.FractionalIdealExponents.ofExponent
            (finiteStageKummerResidualExponent F L a)) = _
    rw [
      Submission.Tower.FractionalIdealExponents.count_ofExponent,
      finiteStageKummerResidualExponent_apply]
    rw [mul_comm (3 : ℤ), Int.ediv_mul_cancel hdvd]
    ring

end Submission.Tower.TowerUnits
