import Submission.ComplexWittEmbedding
import Submission.RepresentationField
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Localization.LocalizationLocalization

namespace Submission

noncomputable section

set_option synthInstance.maxHeartbeats 200000

abbrev BrauerIntegralClosure
    (E : IntermediateField BrauerWittFractionField
      BrauerWittAlgebraicClosure) :=
  integralClosure BrauerWittRing E

noncomputable instance (priority := 50) brauerIntegralClosure_ring
    (E : IntermediateField BrauerWittFractionField
      BrauerWittAlgebraicClosure) :
    Ring (BrauerIntegralClosure E) :=
  @CommRing.toRing _ (inferInstance : CommRing (BrauerIntegralClosure E))

theorem brauerIntegralClosure_algebraMap_injective
    (E : IntermediateField BrauerWittFractionField
      BrauerWittAlgebraicClosure) :
    Function.Injective
      (algebraMap BrauerWittRing (BrauerIntegralClosure E)) := by
  intro x y hxy
  apply ((algebraMap BrauerWittFractionField E).injective.comp
    (IsFractionRing.injective BrauerWittRing
      BrauerWittFractionField))
  have hxyE := congrArg
    (algebraMap (BrauerIntegralClosure E) E) hxy
  calc
    algebraMap BrauerWittFractionField E
        (algebraMap BrauerWittRing BrauerWittFractionField x) =
        algebraMap (BrauerIntegralClosure E) E
          (algebraMap BrauerWittRing (BrauerIntegralClosure E) x) := by
      rw [← IsScalarTower.algebraMap_apply,
        ← IsScalarTower.algebraMap_apply]
    _ = algebraMap (BrauerIntegralClosure E) E
          (algebraMap BrauerWittRing (BrauerIntegralClosure E) y) := hxyE
    _ = algebraMap BrauerWittFractionField E
        (algebraMap BrauerWittRing BrauerWittFractionField y) := by
      rw [← IsScalarTower.algebraMap_apply,
        ← IsScalarTower.algebraMap_apply]

noncomputable instance brauerIntegralClosure_faithfulSMul
    (E : IntermediateField BrauerWittFractionField
      BrauerWittAlgebraicClosure) :
    FaithfulSMul BrauerWittRing (BrauerIntegralClosure E) :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (brauerIntegralClosure_algebraMap_injective E)

private theorem exists_brauerRamifiedPrime
    (E : IntermediateField BrauerWittFractionField
      BrauerWittAlgebraicClosure) :
    ∃ Q : Ideal (BrauerIntegralClosure E),
      Q.IsMaximal ∧
        Q.LiesOver (IsLocalRing.maximalIdeal BrauerWittRing) :=
  Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (IsLocalRing.maximalIdeal BrauerWittRing)

noncomputable def brauerRamifiedPrime
    (E : IntermediateField BrauerWittFractionField
      BrauerWittAlgebraicClosure) :
    Ideal (BrauerIntegralClosure E) :=
  Classical.choose (exists_brauerRamifiedPrime E)

theorem brauerRamifiedPrime_isMaximal
    (E : IntermediateField BrauerWittFractionField
      BrauerWittAlgebraicClosure) :
    (brauerRamifiedPrime E).IsMaximal :=
  (Classical.choose_spec (exists_brauerRamifiedPrime E)).1

theorem brauerRamifiedPrime_liesOver
    (E : IntermediateField BrauerWittFractionField
      BrauerWittAlgebraicClosure) :
    (brauerRamifiedPrime E).LiesOver
      (IsLocalRing.maximalIdeal BrauerWittRing) :=
  (Classical.choose_spec (exists_brauerRamifiedPrime E)).2

noncomputable instance brauerRamifiedPrime_isPrime
    (E : IntermediateField BrauerWittFractionField
      BrauerWittAlgebraicClosure) :
    (brauerRamifiedPrime E).IsPrime :=
  (brauerRamifiedPrime_isMaximal E).isPrime

theorem brauerRamifiedPrime_ne_bot
    (E : IntermediateField BrauerWittFractionField
      BrauerWittAlgebraicClosure) :
    brauerRamifiedPrime E ≠ ⊥ := by
  intro hbot
  have heq := (brauerRamifiedPrime_liesOver E).over
  rw [hbot, Ideal.under,
    Ideal.comap_bot_of_injective _
      (FaithfulSMul.algebraMap_injective BrauerWittRing
        (BrauerIntegralClosure E))] at heq
  exact IsDiscreteValuationRing.not_a_field BrauerWittRing heq

abbrev BrauerRamifiedRing
    (E : IntermediateField BrauerWittFractionField
      BrauerWittAlgebraicClosure) :=
  Localization.AtPrime (brauerRamifiedPrime E)

noncomputable instance (priority := 1100) brauerRamifiedRing_commRing
    (E : IntermediateField BrauerWittFractionField
      BrauerWittAlgebraicClosure) :
    CommRing (BrauerRamifiedRing E) :=
  inferInstance

noncomputable instance (priority := 1100) brauerRamifiedRing_commSemiring
    (E : IntermediateField BrauerWittFractionField
      BrauerWittAlgebraicClosure) :
    CommSemiring (BrauerRamifiedRing E) :=
  @CommRing.toCommSemiring _ (brauerRamifiedRing_commRing E)

noncomputable instance (priority := 1100) brauerRamifiedRing_ring
    (E : IntermediateField BrauerWittFractionField
      BrauerWittAlgebraicClosure) :
    Ring (BrauerRamifiedRing E) :=
  @CommRing.toRing _ (brauerRamifiedRing_commRing E)

noncomputable instance (priority := 1100) brauerRamifiedRing_semiring
    (E : IntermediateField BrauerWittFractionField
      BrauerWittAlgebraicClosure) :
    Semiring (BrauerRamifiedRing E) :=
  @CommSemiring.toSemiring _ (brauerRamifiedRing_commSemiring E)

noncomputable instance brauerIntegralClosure_ramifiedRing_algebra
    (E : IntermediateField BrauerWittFractionField
      BrauerWittAlgebraicClosure) :
    Algebra (BrauerIntegralClosure E) (BrauerRamifiedRing E) :=
  inferInstance

@[reducible]
noncomputable def brauerIntegralClosure_field_algebra
    (E : IntermediateField BrauerWittFractionField
      BrauerWittAlgebraicClosure) :
    Algebra (BrauerIntegralClosure E) E :=
  inferInstance

noncomputable instance brauerIntegralClosure_isFractionRing
    (E : IntermediateField BrauerWittFractionField
      BrauerWittAlgebraicClosure)
    [FiniteDimensional BrauerWittFractionField E] :
    IsFractionRing (BrauerIntegralClosure E) E :=
  integralClosure.isFractionRing_of_finite_extension
    BrauerWittFractionField E

noncomputable instance brauerIntegralClosure_isDedekindDomain
    (E : IntermediateField BrauerWittFractionField
      BrauerWittAlgebraicClosure)
    [FiniteDimensional BrauerWittFractionField E] :
    IsDedekindDomain (BrauerIntegralClosure E) :=
  integralClosure.isDedekindDomain_fractionRing BrauerWittRing E

noncomputable instance brauerRamifiedRing_isDedekindDomain
    (E : IntermediateField BrauerWittFractionField
      BrauerWittAlgebraicClosure)
    [FiniteDimensional BrauerWittFractionField E] :
    IsDedekindDomain (BrauerRamifiedRing E) :=
  IsLocalization.AtPrime.isDedekindDomain
    (BrauerIntegralClosure E) (brauerRamifiedPrime E)
      (BrauerRamifiedRing E)

noncomputable instance brauerRamifiedRing_isPrincipalIdealRing
    (E : IntermediateField BrauerWittFractionField
      BrauerWittAlgebraicClosure)
    [FiniteDimensional BrauerWittFractionField E] :
    IsPrincipalIdealRing (BrauerRamifiedRing E) :=
  IsDedekindDomain.isPrincipalIdealRing (BrauerRamifiedRing E)

private theorem brauerRamifiedPrimeCompl_le_nonZeroDivisors
    (E : IntermediateField BrauerWittFractionField
      BrauerWittAlgebraicClosure) :
    (brauerRamifiedPrime E).primeCompl ≤
      nonZeroDivisors (BrauerIntegralClosure E) := by
  intro denominator hdenominator
  rw [mem_nonZeroDivisors_iff_ne_zero]
  intro hzero
  exact hdenominator (hzero ▸ (brauerRamifiedPrime E).zero_mem)

noncomputable instance brauerRamifiedRing_algebra
    (E : IntermediateField BrauerWittFractionField
      BrauerWittAlgebraicClosure)
    [FiniteDimensional BrauerWittFractionField E] :
    Algebra (BrauerRamifiedRing E) E :=
  IsLocalization.localizationAlgebraOfSubmonoidLe
    (BrauerRamifiedRing E) E
    (brauerRamifiedPrime E).primeCompl
    (nonZeroDivisors (BrauerIntegralClosure E))
    (brauerRamifiedPrimeCompl_le_nonZeroDivisors E)

noncomputable instance brauerIntegralClosure_ramifiedRing_field_scalarTower
    (E : IntermediateField BrauerWittFractionField
      BrauerWittAlgebraicClosure)
    [FiniteDimensional BrauerWittFractionField E] :
    @IsScalarTower (BrauerIntegralClosure E) (BrauerRamifiedRing E) E
      (brauerIntegralClosure_ramifiedRing_algebra E).toSMul
      (brauerRamifiedRing_algebra E).toSMul
      (brauerIntegralClosure_field_algebra E).toSMul :=
  letI : Algebra (BrauerIntegralClosure E) (BrauerRamifiedRing E) :=
    brauerIntegralClosure_ramifiedRing_algebra E
  letI : Algebra (BrauerIntegralClosure E) E :=
    brauerIntegralClosure_field_algebra E
  letI : Algebra (BrauerRamifiedRing E) E :=
    brauerRamifiedRing_algebra E
  IsLocalization.localization_isScalarTower_of_submonoid_le
      (BrauerRamifiedRing E) E
      (brauerRamifiedPrime E).primeCompl
      (nonZeroDivisors (BrauerIntegralClosure E))
      (brauerRamifiedPrimeCompl_le_nonZeroDivisors E)

noncomputable instance brauerRamifiedRing_isFractionRing
    (E : IntermediateField BrauerWittFractionField
      BrauerWittAlgebraicClosure)
    [FiniteDimensional BrauerWittFractionField E] :
    @IsFractionRing (BrauerRamifiedRing E) _ E _
      (brauerRamifiedRing_algebra E) :=
  letI : Algebra (BrauerIntegralClosure E) (BrauerRamifiedRing E) :=
    brauerIntegralClosure_ramifiedRing_algebra E
  letI : Algebra (BrauerIntegralClosure E) E :=
    brauerIntegralClosure_field_algebra E
  letI : Algebra (BrauerRamifiedRing E) E :=
    brauerRamifiedRing_algebra E
  letI : @IsScalarTower (BrauerIntegralClosure E)
      (BrauerRamifiedRing E) E
      (brauerIntegralClosure_ramifiedRing_algebra E).toSMul
      (brauerRamifiedRing_algebra E).toSMul
      (brauerIntegralClosure_field_algebra E).toSMul :=
    brauerIntegralClosure_ramifiedRing_field_scalarTower E
  IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
      (brauerRamifiedPrime E).primeCompl
      (BrauerRamifiedRing E) E

end

end Submission
