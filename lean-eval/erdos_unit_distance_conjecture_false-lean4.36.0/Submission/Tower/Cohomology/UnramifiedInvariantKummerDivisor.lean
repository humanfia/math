import Submission.Tower.Cohomology.FiniteStageInvariantKummerDivisor
import Submission.Tower.IsEverywhereUnramifiedExtras

/-!
# Divisor descent for invariant Kummer radicands

This is the field-generic form of the finite-stage divisor calculation.  If
`E/K` is a finite everywhere-unramified Galois extension and `a : Eˣ` is
Galois invariant modulo cubes, then the principal fractional ideal `(a)` is
the extension of a fractional ideal of `K`, multiplied by a cube in `E`.

The proof is deliberately elementary: transitivity of the Galois action on
primes over a fixed base prime makes the valuations of `a` congruent modulo
three, while unramifiedness says that extending a base divisor does not scale
its exponents.
-/

namespace Submission.Tower.Cohomology

open NumberField
open scoped NumberField nonZeroDivisors

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

variable (K E : Type) [Field K] [NumberField K]
  [Field E] [NumberField E] [Algebra K E]
  [FiniteDimensional K E] [IsGalois K E]

/-- A chosen prime of `E` over each height-one prime of `K`. -/
noncomputable def unramifiedKummerChosenPrimeOver
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    p.asIdeal.primesOver (𝓞 E) :=
  Classical.choice (Ideal.nonempty_primesOver p.asIdeal)

/-- The chosen prime over `p`, bundled as a height-one prime. -/
noncomputable def unramifiedKummerChosenHeightOnePrimeOver
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    IsDedekindDomain.HeightOneSpectrum (𝓞 E) :=
  ⟨(unramifiedKummerChosenPrimeOver K E p).1,
    (unramifiedKummerChosenPrimeOver K E p).2.1,
    Ideal.ne_bot_of_mem_primesOver p.ne_bot
      (unramifiedKummerChosenPrimeOver K E p).2⟩

@[simp]
theorem unramifiedKummerChosenHeightOnePrimeOver_under
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    (unramifiedKummerChosenHeightOnePrimeOver K E p).under (𝓞 K) = p := by
  apply IsDedekindDomain.HeightOneSpectrum.ext_iff.mpr
  let P := unramifiedKummerChosenPrimeOver K E p
  letI : P.1.IsPrime := P.2.1
  letI : P.1.LiesOver p.asIdeal := P.2.2
  exact (Ideal.over_def P.1 p.asIdeal).symm

theorem unramifiedKummerChosenHeightOnePrimeOver_injective :
    Function.Injective (unramifiedKummerChosenHeightOnePrimeOver K E) := by
  intro p q hpq
  have h := congrArg
    (IsDedekindDomain.HeightOneSpectrum.under (𝓞 K)) hpq
  simpa only [unramifiedKummerChosenHeightOnePrimeOver_under] using h

/-- Restricting a field automorphism and restricting it directly on rings of
integers give the same ring homomorphism. -/
theorem unramifiedKummer_mapRingEquiv_eq_galRestrict
    (sigma : E ≃ₐ[K] E) :
    (RingOfIntegers.mapRingEquiv sigma.toRingEquiv).toRingHom =
      (galRestrict (𝓞 K) K E (𝓞 E) sigma).toRingHom := by
  apply RingHom.ext
  intro x
  apply Subtype.ext
  change sigma (algebraMap (𝓞 E) E x) =
    algebraMap (𝓞 E) E (galRestrict (𝓞 K) K E (𝓞 E) sigma x)
  exact algebraMap_galRestrict_apply (𝓞 K) sigma x |>.symm

/-- The two descriptions of the Galois action on a prime over `p` agree. -/
theorem unramifiedKummer_equiv_heightOne_eq_smul
    (sigma : E ≃ₐ[K] E)
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (P : p.asIdeal.primesOver (𝓞 E)) :
    (IsDedekindDomain.HeightOneSpectrum.equivOfRingEquiv
        (RingOfIntegers.mapRingEquiv sigma.toRingEquiv)
        ⟨P.1, P.2.1,
          Ideal.ne_bot_of_mem_primesOver p.ne_bot P.2⟩).asIdeal =
      (sigma • P).1 := by
  change Ideal.comap
      (RingOfIntegers.mapRingEquiv sigma.toRingEquiv).symm.toRingHom P.1 =
    Ideal.map (galRestrict (𝓞 K) K E (𝓞 E) sigma).toRingHom P.1
  rw [← unramifiedKummer_mapRingEquiv_eq_galRestrict K E sigma]
  exact Ideal.comap_symm (RingOfIntegers.mapRingEquiv sigma.toRingEquiv)

/-- Extending the restriction of an automorphism to the fraction field
recovers the original automorphism. -/
theorem unramifiedKummer_fractionRingEquiv_mapRingEquiv_eq
    (sigma : E ≃ₐ[K] E) :
    IsFractionRing.ringEquivOfRingEquiv (K := E) (L := E)
        (RingOfIntegers.mapRingEquiv sigma.toRingEquiv) =
      sigma.toRingEquiv := by
  apply RingEquiv.toRingHom_injective
  apply IsFractionRing.ringHom_ext (A := 𝓞 E)
  intro x
  change
    IsFractionRing.ringEquivOfRingEquiv
        (RingOfIntegers.mapRingEquiv sigma.toRingEquiv)
        (algebraMap (𝓞 E) E x) =
      sigma (algebraMap (𝓞 E) E x)
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  rfl

/-- Galois invariance modulo cubes makes the valuations at any two primes
over a fixed base prime congruent modulo three. -/
theorem unramifiedKummer_count_spanSingleton_modEq_three
    (a : Eˣ)
    (hinv : ∀ sigma : E ≃ₐ[K] E, ∃ b : Eˣ,
      Units.map sigma a / a = b ^ 3)
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (P Q : p.asIdeal.primesOver (𝓞 E)) :
    Int.ModEq 3
      (FractionalIdeal.count E
        ⟨P.1, P.2.1,
          Ideal.ne_bot_of_mem_primesOver p.ne_bot P.2⟩
        (FractionalIdeal.spanSingleton (𝓞 E)⁰ (a : E)))
      (FractionalIdeal.count E
        ⟨Q.1, Q.2.1,
          Ideal.ne_bot_of_mem_primesOver p.ne_bot Q.2⟩
        (FractionalIdeal.spanSingleton (𝓞 E)⁰ (a : E))) := by
  let vP : IsDedekindDomain.HeightOneSpectrum (𝓞 E) :=
    ⟨P.1, P.2.1, Ideal.ne_bot_of_mem_primesOver p.ne_bot P.2⟩
  let vQ : IsDedekindDomain.HeightOneSpectrum (𝓞 E) :=
    ⟨Q.1, Q.2.1, Ideal.ne_bot_of_mem_primesOver p.ne_bot Q.2⟩
  obtain ⟨sigma, hsigma⟩ := Ideal.exists_comap_galRestrict_eq
    (𝓞 K) K E (𝓞 E) Q.2 P.2
  have hmap : Ideal.map
      (galRestrict (𝓞 K) K E (𝓞 E) sigma).toRingHom P.1 = Q.1 := by
    rw [← hsigma]
    exact Ideal.map_comap_eq_self_of_equiv _ _
  have hv : IsDedekindDomain.HeightOneSpectrum.equivOfRingEquiv
      (RingOfIntegers.mapRingEquiv sigma.toRingEquiv) vP = vQ := by
    apply IsDedekindDomain.HeightOneSpectrum.ext_iff.mpr
    calc
      (IsDedekindDomain.HeightOneSpectrum.equivOfRingEquiv
          (RingOfIntegers.mapRingEquiv sigma.toRingEquiv) vP).asIdeal =
          (sigma • P).1 :=
            unramifiedKummer_equiv_heightOne_eq_smul K E sigma p P
      _ = Q.1 := hmap
      _ = vQ.asIdeal := rfl
  obtain ⟨b, hb⟩ := hinv sigma
  have hsigmaUnits : Units.map sigma a = b ^ 3 * a :=
    eq_mul_of_div_eq hb
  have hsigmaa : sigma.toRingEquiv (a : E) =
      (b : E) ^ 3 * (a : E) := by
    exact congrArg Units.val hsigmaUnits
  let I : (FractionalIdeal (𝓞 E)⁰ E)ˣ :=
    Units.mk0
      (FractionalIdeal.spanSingleton (𝓞 E)⁰ (a : E))
      (FractionalIdeal.spanSingleton_ne_zero_iff.mpr (Units.ne_zero a))
  have htransport :=
    Submission.Tower.FractionalIdealExponents.count_ringEquivOfRingEquiv
      (K := E) (L := E)
      (RingOfIntegers.mapRingEquiv sigma.toRingEquiv) I vP
  change FractionalIdeal.count E _
      (FractionalIdeal.ringEquivOfRingEquiv E E
        (RingOfIntegers.mapRingEquiv sigma.toRingEquiv)
        (FractionalIdeal.spanSingleton (𝓞 E)⁰ (a : E))) =
      FractionalIdeal.count E vP
        (FractionalIdeal.spanSingleton (𝓞 E)⁰ (a : E))
      at htransport
  rw [hv, FractionalIdeal.ringEquivOfRingEquiv_spanSingleton,
    unramifiedKummer_fractionRingEquiv_mapRingEquiv_eq K E sigma,
    hsigmaa, ← FractionalIdeal.spanSingleton_mul_spanSingleton,
    ← FractionalIdeal.spanSingleton_pow] at htransport
  have hbIdeal : FractionalIdeal.spanSingleton (𝓞 E)⁰ (b : E) ≠ 0 :=
    FractionalIdeal.spanSingleton_ne_zero_iff.mpr (Units.ne_zero b)
  have haIdeal : FractionalIdeal.spanSingleton (𝓞 E)⁰ (a : E) ≠ 0 :=
    FractionalIdeal.spanSingleton_ne_zero_iff.mpr (Units.ne_zero a)
  rw [FractionalIdeal.count_mul E vQ (pow_ne_zero 3 hbIdeal) haIdeal,
    FractionalIdeal.count_pow] at htransport
  change Int.ModEq 3
    (FractionalIdeal.count E vP
      (FractionalIdeal.spanSingleton (𝓞 E)⁰ (a : E)))
    (FractionalIdeal.count E vQ
      (FractionalIdeal.spanSingleton (𝓞 E)⁰ (a : E)))
  rw [Int.modEq_iff_dvd]
  refine ⟨-FractionalIdeal.count E vQ
    (FractionalIdeal.spanSingleton (𝓞 E)⁰ (b : E)), ?_⟩
  rw [← htransport]
  ring

/-- The nonzero principal fractional ideal generated by the radicand. -/
noncomputable def unramifiedKummerPrincipalIdeal (a : Eˣ) :
    (FractionalIdeal (𝓞 E)⁰ E)ˣ :=
  Units.mk0 (FractionalIdeal.spanSingleton (𝓞 E)⁰ (a : E))
    (FractionalIdeal.spanSingleton_ne_zero_iff.mpr (Units.ne_zero a))

/-- The chosen exponent of the radicand above each base prime. -/
noncomputable def unramifiedKummerBaseExponent (a : Eˣ) :
    IsDedekindDomain.HeightOneSpectrum (𝓞 K) →₀ ℤ :=
  (Submission.Tower.FractionalIdealExponents.exponent
      (unramifiedKummerPrincipalIdeal E a)).comapDomain
    (unramifiedKummerChosenHeightOnePrimeOver K E)
    (unramifiedKummerChosenHeightOnePrimeOver_injective K E).injOn

@[simp]
theorem unramifiedKummerBaseExponent_apply (a : Eˣ)
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    unramifiedKummerBaseExponent K E a p =
      FractionalIdeal.count E
        (unramifiedKummerChosenHeightOnePrimeOver K E p)
        (FractionalIdeal.spanSingleton (𝓞 E)⁰ (a : E)) :=
  rfl

/-- The base ideal reconstructed from the chosen exponents. -/
noncomputable def unramifiedKummerBaseIdeal (a : Eˣ) :
    FractionalIdeal (𝓞 K)⁰ K :=
  Submission.Tower.FractionalIdealExponents.ofExponent
    (unramifiedKummerBaseExponent K E a)

theorem unramifiedKummerBaseIdeal_ne_zero (a : Eˣ) :
    unramifiedKummerBaseIdeal K E a ≠ 0 :=
  Submission.Tower.FractionalIdealExponents.ofExponent_ne_zero _

/-- The discrepancy exponent divided by three. -/
noncomputable def unramifiedKummerResidualExponent (a : Eˣ) :
    IsDedekindDomain.HeightOneSpectrum (𝓞 E) →₀ ℤ :=
  ((Submission.Tower.FractionalIdealExponents.exponent
      (unramifiedKummerPrincipalIdeal E a)) -
    (Submission.Tower.FractionalIdealExponents.exponent
      (Units.mk0
        (FractionalIdeal.extendedHom E (𝓞 E)
          (unramifiedKummerBaseIdeal K E a))
        ((FractionalIdeal.extendedHom_eq_zero_iff E (𝓞 E)).not.mpr
          (unramifiedKummerBaseIdeal_ne_zero K E a))))).mapRange
      (fun z : ℤ ↦ z / 3) (by norm_num)

@[simp]
theorem unramifiedKummerResidualExponent_apply (a : Eˣ)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 E)) :
    unramifiedKummerResidualExponent K E a v =
      (FractionalIdeal.count E v
          (FractionalIdeal.spanSingleton (𝓞 E)⁰ (a : E)) -
        FractionalIdeal.count E v
          (FractionalIdeal.extendedHom E (𝓞 E)
            (unramifiedKummerBaseIdeal K E a))) / 3 := by
  rfl

theorem unramifiedKummer_three_dvd_discrepancy
    (hunram : IsEverywhereUnramified K E)
    (a : Eˣ)
    (hinv : ∀ sigma : E ≃ₐ[K] E, ∃ b : Eˣ,
      Units.map sigma a / a = b ^ 3)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 E)) :
    (3 : ℤ) ∣
      FractionalIdeal.count E v
          (FractionalIdeal.spanSingleton (𝓞 E)⁰ (a : E)) -
        FractionalIdeal.count E v
          (FractionalIdeal.extendedHom E (𝓞 E)
            (unramifiedKummerBaseIdeal K E a)) := by
  let p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := v.under (𝓞 K)
  let Q : p.asIdeal.primesOver (𝓞 E) := by
    refine ⟨v.asIdeal, v.isPrime, ?_⟩
    change v.asIdeal.LiesOver (v.asIdeal.under (𝓞 K))
    exact inferInstance
  have hunr_v : v.asIdeal.ramificationIdx (𝓞 K) = 1 :=
    hunram.unramified_at_finite p.asIdeal v.asIdeal p.isPrime p.ne_bot Q.2
  have hext :
      FractionalIdeal.count E v
          (FractionalIdeal.extendedHom E (𝓞 E)
            (unramifiedKummerBaseIdeal K E a)) =
        FractionalIdeal.count E
          (unramifiedKummerChosenHeightOnePrimeOver K E p)
          (FractionalIdeal.spanSingleton (𝓞 E)⁰ (a : E)) := by
    change FractionalIdeal.count E v
        (FractionalIdeal.extendedHom E (𝓞 E)
          (Submission.Tower.FractionalIdealExponents.ofExponent
            (unramifiedKummerBaseExponent K E a))) = _
    rw [Submission.Tower.FractionalIdealExponents.count_extendedHom_ofExponent
      (unramifiedKummerBaseExponent K E a) v hunr_v]
    change unramifiedKummerBaseExponent K E a p = _
    rw [unramifiedKummerBaseExponent_apply]
  have hmod := unramifiedKummer_count_spanSingleton_modEq_three
    K E a hinv p (unramifiedKummerChosenPrimeOver K E p) Q
  change Int.ModEq 3
    (FractionalIdeal.count E
      (unramifiedKummerChosenHeightOnePrimeOver K E p)
      (FractionalIdeal.spanSingleton (𝓞 E)⁰ (a : E)))
    (FractionalIdeal.count E v
      (FractionalIdeal.spanSingleton (𝓞 E)⁰ (a : E))) at hmod
  rw [Int.modEq_iff_dvd] at hmod
  rw [← hext] at hmod
  exact hmod

/-- The residual ideal reconstructed from the divided discrepancy. -/
noncomputable def unramifiedKummerResidualIdeal (a : Eˣ) :
    FractionalIdeal (𝓞 E)⁰ E :=
  Submission.Tower.FractionalIdealExponents.ofExponent
    (unramifiedKummerResidualExponent K E a)

theorem unramifiedKummerResidualIdeal_ne_zero (a : Eˣ) :
    unramifiedKummerResidualIdeal K E a ≠ 0 :=
  Submission.Tower.FractionalIdealExponents.ofExponent_ne_zero _

/-- Divisor descent for a Galois-invariant-modulo-cubes radicand in an
everywhere-unramified finite Galois extension. -/
theorem unramifiedKummer_extendedBase_mul_residual_cube
    (hunram : IsEverywhereUnramified K E)
    (a : Eˣ)
    (hinv : ∀ sigma : E ≃ₐ[K] E, ∃ b : Eˣ,
      Units.map sigma a / a = b ^ 3) :
    FractionalIdeal.extendedHom E (𝓞 E)
          (unramifiedKummerBaseIdeal K E a) *
        unramifiedKummerResidualIdeal K E a ^ 3 =
      FractionalIdeal.spanSingleton (𝓞 E)⁰ (a : E) := by
  apply Submission.Tower.FractionalIdealExponents.eq_of_count_eq
  · exact mul_ne_zero
      ((FractionalIdeal.extendedHom_eq_zero_iff E (𝓞 E)).not.mpr
        (unramifiedKummerBaseIdeal_ne_zero K E a))
      (pow_ne_zero 3 (unramifiedKummerResidualIdeal_ne_zero K E a))
  · exact FractionalIdeal.spanSingleton_ne_zero_iff.mpr (Units.ne_zero a)
  · intro v
    have hdvd := unramifiedKummer_three_dvd_discrepancy
      K E hunram a hinv v
    have hext0 : FractionalIdeal.extendedHom E (𝓞 E)
        (unramifiedKummerBaseIdeal K E a) ≠ 0 :=
      (FractionalIdeal.extendedHom_eq_zero_iff E (𝓞 E)).not.mpr
        (unramifiedKummerBaseIdeal_ne_zero K E a)
    have hres0 : unramifiedKummerResidualIdeal K E a ≠ 0 :=
      unramifiedKummerResidualIdeal_ne_zero K E a
    rw [FractionalIdeal.count_mul E v hext0 (pow_ne_zero 3 hres0)]
    rw [FractionalIdeal.count_pow]
    change
      FractionalIdeal.count E v
          (FractionalIdeal.extendedHom E (𝓞 E)
            (unramifiedKummerBaseIdeal K E a)) +
        (3 : ℤ) * FractionalIdeal.count E v
          (Submission.Tower.FractionalIdealExponents.ofExponent
            (unramifiedKummerResidualExponent K E a)) = _
    rw [Submission.Tower.FractionalIdealExponents.count_ofExponent,
      unramifiedKummerResidualExponent_apply]
    rw [mul_comm (3 : ℤ), Int.ediv_mul_cancel hdvd]
    ring

end Submission.Tower.Cohomology
