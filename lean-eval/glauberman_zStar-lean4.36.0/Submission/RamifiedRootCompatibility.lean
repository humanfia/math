import Submission.DescendedCharpoly
import Submission.BrauerLift

namespace Submission

noncomputable section

set_option synthInstance.maxHeartbeats 200000

attribute [local instance] Fintype.ofFinite

noncomputable local instance brauerRamifiedPrime_liesOverInstance'
    (E : IntermediateField BrauerWittFractionField
      BrauerWittAlgebraicClosure) :
    (brauerRamifiedPrime E).LiesOver
      (IsLocalRing.maximalIdeal BrauerWittRing) :=
  brauerRamifiedPrime_liesOver E

theorem brauerRamifiedReduction_algebraMap_witt
    (E : IntermediateField BrauerWittFractionField
      BrauerWittAlgebraicClosure)
    [FiniteDimensional BrauerWittFractionField E]
    (x : BrauerWittRing) :
    algebraMap (BrauerRamifiedRing E) BrauerField
        (algebraMap BrauerWittRing (BrauerRamifiedRing E) x) =
      brauerWittReduction x := by
  change (brauerRamifiedResidueEquiv E).symm
      (IsLocalRing.residue (BrauerRamifiedRing E)
        (algebraMap BrauerWittRing (BrauerRamifiedRing E) x)) = _
  apply (brauerRamifiedResidueEquiv E).injective
  rw [(brauerRamifiedResidueEquiv E).apply_symm_apply]
  change IsLocalRing.residue (BrauerRamifiedRing E)
      (algebraMap BrauerWittRing (BrauerRamifiedRing E) x) =
    algebraMap BrauerField (BrauerRamifiedResidueField E)
      (brauerWittReduction x)
  rw [brauerRamifiedResidueField_algebraMap]
  change IsLocalRing.residue (BrauerRamifiedRing E)
      (algebraMap BrauerWittRing (BrauerRamifiedRing E) x) =
    Ideal.ResidueField.map
      (IsLocalRing.maximalIdeal BrauerWittRing) (brauerRamifiedPrime E)
      (algebraMap BrauerWittRing (BrauerIntegralClosure E))
      (brauerRamifiedPrime_liesOver E).over
      (brauerWittIdealResidueEquiv.symm (brauerWittReduction x))
  rw [← brauerWittIdealResidueEquiv_algebraMap]
  rw [brauerWittIdealResidueEquiv.symm_apply_apply]
  rw [Ideal.ResidueField.map_algebraMap]
  rfl

theorem brauerRamifiedRing_algebraMap_witt
    (E : IntermediateField BrauerWittFractionField
      BrauerWittAlgebraicClosure)
    [FiniteDimensional BrauerWittFractionField E]
    (x : BrauerWittRing) :
    algebraMap BrauerWittRing E x =
      algebraMap (BrauerRamifiedRing E) E
        (algebraMap BrauerWittRing (BrauerRamifiedRing E) x) := by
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
  calc
    algebraMap BrauerWittRing E x =
        algebraMap BrauerWittFractionField E
          (algebraMap BrauerWittRing BrauerWittFractionField x) := by
      rw [← IsScalarTower.algebraMap_apply]
    _ = algebraMap (BrauerIntegralClosure E) E
          (algebraMap BrauerWittRing (BrauerIntegralClosure E) x) := by
      rw [← IsScalarTower.algebraMap_apply,
        ← IsScalarTower.algebraMap_apply]
    _ = algebraMap (BrauerRamifiedRing E) E
          (algebraMap (BrauerIntegralClosure E) (BrauerRamifiedRing E)
            (algebraMap BrauerWittRing (BrauerIntegralClosure E) x)) := by
      rw [← IsScalarTower.algebraMap_apply
        (BrauerIntegralClosure E) (BrauerRamifiedRing E) E]
    _ = algebraMap (BrauerRamifiedRing E) E
          (algebraMap BrauerWittRing (BrauerRamifiedRing E) x) := by
      rfl

noncomputable def brauerRamifiedComplexEmbedding
    (E : IntermediateField BrauerWittFractionField
      BrauerWittAlgebraicClosure)
    [FiniteDimensional BrauerWittFractionField E] :
    BrauerRamifiedRing E →+* ℂ :=
  brauerWittAlgebraicClosureEquivComplex.toRingHom.comp
    ((algebraMap E BrauerWittAlgebraicClosure).comp
      (algebraMap (BrauerRamifiedRing E) E))

theorem brauerRamifiedComplexEmbedding_algebraMap_witt
    (E : IntermediateField BrauerWittFractionField
      BrauerWittAlgebraicClosure)
    [FiniteDimensional BrauerWittFractionField E]
    (x : BrauerWittRing) :
    brauerRamifiedComplexEmbedding E
        (algebraMap BrauerWittRing (BrauerRamifiedRing E) x) =
      brauerWittComplexEmbedding x := by
  change brauerWittAlgebraicClosureEquivComplex
      (algebraMap E BrauerWittAlgebraicClosure
        (algebraMap (BrauerRamifiedRing E) E
          (algebraMap BrauerWittRing (BrauerRamifiedRing E) x))) =
    brauerWittAlgebraicClosureEquivComplex
      (algebraMap BrauerWittFractionField BrauerWittAlgebraicClosure
        (algebraMap BrauerWittRing BrauerWittFractionField x))
  congr 1
  rw [← brauerRamifiedRing_algebraMap_witt E]
  rw [IsScalarTower.algebraMap_apply BrauerWittRing
    BrauerWittFractionField E]
  rw [← IsScalarTower.algebraMap_apply BrauerWittFractionField E
    BrauerWittAlgebraicClosure]

noncomputable def brauerRamifiedTeichmullerLift
    (E : IntermediateField BrauerWittFractionField
      BrauerWittAlgebraicClosure)
    (x : BrauerField) : BrauerRamifiedRing E :=
  algebraMap BrauerWittRing (BrauerRamifiedRing E)
    (WittVector.teichmuller 2 x)

@[simp]
theorem brauerRamifiedTeichmullerLift_reduction
    (E : IntermediateField BrauerWittFractionField
      BrauerWittAlgebraicClosure)
    [FiniteDimensional BrauerWittFractionField E]
    (x : BrauerField) :
    algebraMap (BrauerRamifiedRing E) BrauerField
        (brauerRamifiedTeichmullerLift E x) = x := by
  rw [brauerRamifiedTeichmullerLift,
    brauerRamifiedReduction_algebraMap_witt]
  rfl

theorem brauerRamifiedTeichmullerLift_complex
    (E : IntermediateField BrauerWittFractionField
      BrauerWittAlgebraicClosure)
    [FiniteDimensional BrauerWittFractionField E]
    (x : BrauerField) :
    brauerRamifiedComplexEmbedding E
        (brauerRamifiedTeichmullerLift E x) =
      brauerWittComplexEmbedding (WittVector.teichmuller 2 x) := by
  exact brauerRamifiedComplexEmbedding_algebraMap_witt E _

theorem brauerRamifiedTeichmullerLift_complex_root
    (E : IntermediateField BrauerWittFractionField
      BrauerWittAlgebraicClosure)
    [FiniteDimensional BrauerWittFractionField E]
    (n : ℕ) (hn : Odd n) (root : rootsOfUnity n BrauerField) :
    brauerRamifiedComplexEmbedding E
        (brauerRamifiedTeichmullerLift E
          ((root : BrauerFieldˣ) : BrauerField)) =
      ((brauerLift n hn root : ℂˣ) : ℂ) := by
  rw [brauerRamifiedTeichmullerLift_complex]
  exact congrArg Units.val (brauerLift_eq_wittRootLift n hn root).symm

end

end Submission
