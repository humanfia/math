import Submission.LargerTraceTermPrimitiveFactorOrbitSupportAction
import Submission.ModularCompositionTrace

namespace Submission

noncomputable section

open scoped BigOperators

attribute [local instance] Fintype.ofFinite

noncomputable def fixedCosetTraceSupportRepresentation
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G))) :
    FDRep BrauerField
      (Subgroup.centralizer
        (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G)) :=
  FDRep.of ((FDRep.ρ φ.rep).comp
    (traceSupportCentralizerToCentralizerMonoidHom Q q))

theorem fixedCosetTraceSupportGroupAlgebraAction_eq_representationAction
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G)))
    (a : MonoidAlgebra BrauerField
      (Subgroup.centralizer
        (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G))) :
    fixedCosetTraceSupportGroupAlgebraAction Q q φ a =
      modularRepresentationAction
        (fixedCosetTraceSupportRepresentation Q q φ) a := by
  rfl

theorem trace_fixedCosetTraceSupportAction_primitiveFactor
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (y : LargerTraceTermPrimitiveFactor Q hQ B x q hS)
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G))) :
    LinearMap.trace BrauerField φ.rep
        (fixedCosetTraceSupportGroupAlgebraAction Q q φ y.1.1) =
      modularCentralCompositionTrace
        (fixedCosetTraceSupportRepresentation Q q φ)
        (brauerImagePrimitiveFactorCenter y.1) := by
  change LinearMap.trace BrauerField
      (fixedCosetTraceSupportRepresentation Q q φ)
      (modularRepresentationAction
        (fixedCosetTraceSupportRepresentation Q q φ)
        (brauerImagePrimitiveFactorCenter y.1).1) = _
  exact trace_modularRepresentationAction_center_eq_compositionTrace
    (fixedCosetTraceSupportRepresentation Q q φ)
    (brauerImagePrimitiveFactorCenter y.1)

theorem trace_fixedCosetTraceSupportAction_orbitSum_eq_compositionDoubleSum
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (o : LargerTraceTermPrimitiveFactorOrbitQuotient Q hQ B x q hS)
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G))) :
    LinearMap.trace BrauerField φ.rep
        (fixedCosetTraceSupportGroupAlgebraAction Q q φ
          (largerTraceTermPrimitiveFactorOrbitSum Q hQ B x q hS o)) =
      ∑ y : {y : LargerTraceTermPrimitiveFactor Q hQ B x q hS //
          Quotient.mk'' y = o},
        ∑ ψ : BrauerIrrep
            (Subgroup.centralizer
              (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G)),
          (brauerCompositionMultiplicity
              (fixedCosetTraceSupportRepresentation Q q φ) ψ : BrauerField) *
            (modularCentralCharacter ψ
                (brauerImagePrimitiveFactorCenter y.1.1) *
              (Module.finrank BrauerField ψ.rep : BrauerField)) := by
  calc
    LinearMap.trace BrauerField φ.rep
        (fixedCosetTraceSupportGroupAlgebraAction Q q φ
          (largerTraceTermPrimitiveFactorOrbitSum Q hQ B x q hS o)) =
      ∑ y : {y : LargerTraceTermPrimitiveFactor Q hQ B x q hS //
          Quotient.mk'' y = o},
        LinearMap.trace BrauerField φ.rep
          (fixedCosetTraceSupportGroupAlgebraAction Q q φ y.1.1.1) :=
      trace_fixedCosetTraceSupportAction_orbitSum Q hQ B x q hS o φ
    _ = ∑ y : {y : LargerTraceTermPrimitiveFactor Q hQ B x q hS //
          Quotient.mk'' y = o},
        modularCentralCompositionTrace
          (fixedCosetTraceSupportRepresentation Q q φ)
          (brauerImagePrimitiveFactorCenter y.1.1) := by
      apply Fintype.sum_congr
      intro y
      exact trace_fixedCosetTraceSupportAction_primitiveFactor
        Q hQ B x q hS y.1 φ
    _ = _ := by
      rfl

end

end Submission
