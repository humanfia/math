import Submission.RamifiedCoefficientRing
import Mathlib.RingTheory.LocalRing.ResidueField.Instances
import Mathlib.FieldTheory.IsAlgClosed.Basic

namespace Submission

noncomputable section

set_option synthInstance.maxHeartbeats 200000

theorem brauerWitt_maximalIdeal :
    IsLocalRing.maximalIdeal BrauerWittRing =
      Ideal.span {(2 : BrauerWittRing)} := by
  rw [← brauerWittReduction_ker]
  exact (IsLocalRing.eq_maximalIdeal
    (RingHom.ker_isMaximal_of_surjective brauerWittReduction
      brauerWittReduction_surjective)).symm

noncomputable def brauerWittResidueEquiv :
    IsLocalRing.ResidueField BrauerWittRing ≃+* BrauerField :=
  (Ideal.quotEquivOfEq brauerWitt_maximalIdeal).trans
    WittVector.quotientPEquiv

@[simp]
theorem brauerWittResidueEquiv_residue (x : BrauerWittRing) :
    brauerWittResidueEquiv (IsLocalRing.residue BrauerWittRing x) =
      brauerWittReduction x := by
  change WittVector.quotientPEquiv
      (Ideal.quotEquivOfEq brauerWitt_maximalIdeal
        (Ideal.Quotient.mk (IsLocalRing.maximalIdeal BrauerWittRing) x)) = _
  rw [Ideal.quotEquivOfEq_mk]
  change WittVector.quotientPEquiv (Quot.mk _ x) =
    WittVector.constantCoeff x
  exact WittVector.quotientPEquiv_mk x

private theorem brauerWittMaximalIdeal_le_reductionKer :
    IsLocalRing.maximalIdeal BrauerWittRing ≤
      RingHom.ker brauerWittReduction := by
  rw [brauerWittReduction_ker, brauerWitt_maximalIdeal]

private theorem brauerWittPrimeCompl_mapsToUnits :
    (IsLocalRing.maximalIdeal BrauerWittRing).primeCompl ≤
      (IsUnit.submonoid BrauerField).comap brauerWittReduction := by
  intro x hx
  rw [Submonoid.mem_comap, IsUnit.mem_submonoid_iff, isUnit_iff_ne_zero]
  intro hzero
  apply hx
  rw [brauerWitt_maximalIdeal, ← brauerWittReduction_ker]
  exact hzero

noncomputable def brauerWittIdealResidueHom :
    (IsLocalRing.maximalIdeal BrauerWittRing).ResidueField →+* BrauerField :=
  Ideal.ResidueField.lift (IsLocalRing.maximalIdeal BrauerWittRing)
    brauerWittReduction brauerWittMaximalIdeal_le_reductionKer
      brauerWittPrimeCompl_mapsToUnits

theorem brauerWittIdealResidueHom_surjective :
    Function.Surjective brauerWittIdealResidueHom := by
  intro x
  obtain ⟨y, rfl⟩ := brauerWittReduction_surjective x
  refine ⟨algebraMap BrauerWittRing
    (IsLocalRing.maximalIdeal BrauerWittRing).ResidueField y, ?_⟩
  exact Ideal.ResidueField.lift_algebraMap _ _ _ _ _

noncomputable def brauerWittIdealResidueEquiv :
    (IsLocalRing.maximalIdeal BrauerWittRing).ResidueField ≃+* BrauerField :=
  RingEquiv.ofBijective brauerWittIdealResidueHom
    ⟨RingHom.injective _, brauerWittIdealResidueHom_surjective⟩

@[simp]
theorem brauerWittIdealResidueEquiv_algebraMap (x : BrauerWittRing) :
    brauerWittIdealResidueEquiv
        (algebraMap BrauerWittRing
          (IsLocalRing.maximalIdeal BrauerWittRing).ResidueField x) =
      brauerWittReduction x := by
  change Ideal.ResidueField.lift
      (IsLocalRing.maximalIdeal BrauerWittRing) brauerWittReduction
        brauerWittMaximalIdeal_le_reductionKer
        brauerWittPrimeCompl_mapsToUnits
      (algebraMap BrauerWittRing
        (IsLocalRing.maximalIdeal BrauerWittRing).ResidueField x) = _
  exact Ideal.ResidueField.lift_algebraMap _ _ _ _ _

noncomputable local instance brauerRamifiedPrime_liesOverInstance
    (E : IntermediateField BrauerWittFractionField
      BrauerWittAlgebraicClosure) :
    (brauerRamifiedPrime E).LiesOver
      (IsLocalRing.maximalIdeal BrauerWittRing) :=
  brauerRamifiedPrime_liesOver E

abbrev BrauerRamifiedResidueField
    (E : IntermediateField BrauerWittFractionField
      BrauerWittAlgebraicClosure) :=
  IsLocalRing.ResidueField (BrauerRamifiedRing E)

noncomputable instance brauerRamifiedResidueField_algebra
    (E : IntermediateField BrauerWittFractionField
      BrauerWittAlgebraicClosure) :
    Algebra BrauerField (BrauerRamifiedResidueField E) :=
  ((Ideal.ResidueField.map
    (IsLocalRing.maximalIdeal BrauerWittRing)
    (brauerRamifiedPrime E)
    (algebraMap BrauerWittRing (BrauerIntegralClosure E))
    (brauerRamifiedPrime_liesOver E).over).comp
      brauerWittIdealResidueEquiv.symm.toRingHom).toAlgebra

theorem brauerRamifiedResidueField_algebraMap
    (E : IntermediateField BrauerWittFractionField
      BrauerWittAlgebraicClosure) :
    algebraMap BrauerField (BrauerRamifiedResidueField E) =
      (Ideal.ResidueField.map
        (IsLocalRing.maximalIdeal BrauerWittRing)
        (brauerRamifiedPrime E)
        (algebraMap BrauerWittRing (BrauerIntegralClosure E))
        (brauerRamifiedPrime_liesOver E).over).comp
          brauerWittIdealResidueEquiv.symm.toRingHom :=
  rfl

set_option synthInstance.maxHeartbeats 400000 in
noncomputable instance brauerRamifiedResidueField_isAlgebraic
    (E : IntermediateField BrauerWittFractionField
      BrauerWittAlgebraicClosure) :
    Algebra.IsAlgebraic BrauerField (BrauerRamifiedResidueField E) where
  isAlgebraic x := by
    letI : Algebra
        (Localization.AtPrime (IsLocalRing.maximalIdeal BrauerWittRing))
        (Localization.AtPrime (brauerRamifiedPrime E)) :=
      Localization.AtPrime.algebraOfLiesOver
        (IsLocalRing.maximalIdeal BrauerWittRing)
        (brauerRamifiedPrime E)
    haveI : IsScalarTower BrauerWittRing
        (Localization.AtPrime (IsLocalRing.maximalIdeal BrauerWittRing))
        (Localization.AtPrime (brauerRamifiedPrime E)) := inferInstance
    haveI : IsLocalHom (algebraMap
        (Localization.AtPrime (IsLocalRing.maximalIdeal BrauerWittRing))
        (Localization.AtPrime (brauerRamifiedPrime E))) := inferInstance
    exact ((RingEquiv.isIntegral_iff brauerWittIdealResidueEquiv.symm
      (brauerRamifiedResidueField_algebraMap E) x).mpr
        (Algebra.IsAlgebraic.isAlgebraic x).isIntegral).isAlgebraic

noncomputable def brauerRamifiedResidueEquiv
    (E : IntermediateField BrauerWittFractionField
      BrauerWittAlgebraicClosure) :
    BrauerField ≃+* BrauerRamifiedResidueField E :=
  RingEquiv.ofBijective (algebraMap BrauerField
    (BrauerRamifiedResidueField E))
      IsAlgClosed.algebraMap_bijective_of_isIntegral

@[simp]
theorem brauerRamifiedResidueEquiv_apply
    (E : IntermediateField BrauerWittFractionField
      BrauerWittAlgebraicClosure) (x : BrauerField) :
    brauerRamifiedResidueEquiv E x =
      algebraMap BrauerField (BrauerRamifiedResidueField E) x :=
  rfl

end

end Submission
