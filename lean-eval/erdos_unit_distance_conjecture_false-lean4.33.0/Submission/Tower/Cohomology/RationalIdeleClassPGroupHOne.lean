import Submission.External.CFT.GlobalClassFieldTheory.ClassFieldAxiom.IdeleClassFormation
import Submission.Tower.Cohomology.ClassFormationPGroupHOne

/-!
# Degree-one vanishing for rational relative idèle classes

This file transports finite-`p`-group vanishing from the rational abstract
class formation to the concrete relative idèle class group of its fixed
fields.
-/

namespace Submission.Tower.Cohomology

open CategoryTheory Limits
open ClassFormation KummerTheory CyclicCohomology
open LocalClassFieldTheory
open GlobalClassFieldTheory Reciprocity

set_option linter.style.haveILetI false

abbrev RationalAbsoluteGaloisGroup :=
  SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ

/-- For a finite `p`-group stage of the rational absolute Galois group, the
ordinary relative idèle class representation of the two fixed fields has
vanishing `H¹`. -/
theorem rationalRelativeIdeleClass_hOne_isZero_pGroup
    (p : ℕ) [Fact p.Prime]
    (K : FiniteAbstractField RationalAbsoluteGaloisGroup)
    (L : FiniteGaloisSubextension K.field)
    (hP : IsPGroup p L.extensionQuotient) :
    let F := abstractFixedField ℚ (SeparableClosure ℚ) K.field
    let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) L.below
    letI : FiniteDimensional ℚ F :=
      abstractFixedField_finiteDimensional
        ℚ (SeparableClosure ℚ) K.field K.finite
    letI : FiniteDimensional F E :=
      abstractRelativeFixedField_finiteDimensional
        ℚ (SeparableClosure ℚ) K.field L.field L.below K.finite L.finite
    letI : IsScalarTower ℚ F E :=
      IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
    letI : FiniteDimensional ℚ E := FiniteDimensional.trans ℚ F E
    letI : NumberField F := NumberField.of_module_finite ℚ F
    letI : NumberField E := NumberField.of_module_finite ℚ E
    letI : IsGalois F E :=
      abstractRelativeFixedField_isGalois
        ℚ (SeparableClosure ℚ) K.field L.field L.below L.normal
    letI : MulDistribMulAction (E ≃ₐ[F] E)
        (RelativeIdeleGroup.ClassGroup F E) :=
      RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction F E
    IsZero (groupCohomology
      (Rep.ofMulDistribMulAction (E ≃ₐ[F] E)
      (RelativeIdeleGroup.ClassGroup F E)) 1) := by
  letI hKfinite : Finite
      ((baseField RationalAbsoluteGaloisGroup).toSubgroup ⧸
        extensionSubgroup (baseField RationalAbsoluteGaloisGroup)
          K.field (le_baseField K.field)) := K.finite
  letI hfinite : Finite
      (K.field.toSubgroup ⧸
        extensionSubgroup K.field L.field L.below) := L.finite
  let F := abstractFixedField ℚ (SeparableClosure ℚ) K.field
  let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) L.below
  letI : FiniteDimensional ℚ F :=
    abstractFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) K.field K.finite
  letI : FiniteDimensional F E :=
    abstractRelativeFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) K.field L.field L.below K.finite L.finite
  letI : IsScalarTower ℚ F E :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  letI : FiniteDimensional ℚ E := FiniteDimensional.trans ℚ F E
  letI : NumberField F := NumberField.of_module_finite ℚ F
  letI : NumberField E := NumberField.of_module_finite ℚ E
  letI : IsGalois F E :=
    abstractRelativeFixedField_isGalois
      ℚ (SeparableClosure ℚ) K.field L.field L.below L.normal
  letI : MulDistribMulAction (E ≃ₐ[F] E)
      (RelativeIdeleGroup.ClassGroup F E) :=
    RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction F E
  change IsZero (groupCohomology
    (Rep.ofMulDistribMulAction (E ≃ₐ[F] E)
      (RelativeIdeleGroup.ClassGroup F E)) 1)
  let M := CyclicCohomology.extensionFixedRepresentation
    rationalIdeleClassRepresentation K.field L.field L.below L.normal
  let U := Rep.ofMulDistribMulAction (E ≃ₐ[F] E)
    (RelativeIdeleGroup.ClassGroup F E)
  let eQ := abstractExtensionQuotientEquivGaloisGroup
    ℚ (SeparableClosure ℚ) K.field L.field L.below L.normal
  let eV := (rationalAbstractExtensionIdeleClassEquiv
    K.field L.field L.below L.normal).toIntLinearEquiv
      (modM := M.hV2) (modM₂ := U.hV2)
  let eH : groupCohomology M 1 ≅ groupCohomology U 1 := by
    apply groupCohomology.mapIso eQ eV
    intro q
    apply DFunLike.ext _ _
    intro x
    change rationalAbstractExtensionIdeleClassEquiv
        K.field L.field L.below L.normal (M.ρ q x) =
      U.ρ (eQ q)
        (rationalAbstractExtensionIdeleClassEquiv
          K.field L.field L.below L.normal x)
    exact rationalAbstractExtensionIdeleClassEquiv_action
      K.field L.field L.below L.normal q x
  have hM : IsZero (groupCohomology M 1) :=
    ClassFormationPGroupHOne.hOne_isZero_of_classFieldAxiom_pGroup
      p rationalIdeleClassRepresentation
      rationalIdeleClassRepresentation_satisfiesClassFieldAxiom K L hP
  exact hM.of_iso eH.symm

end Submission.Tower.Cohomology
