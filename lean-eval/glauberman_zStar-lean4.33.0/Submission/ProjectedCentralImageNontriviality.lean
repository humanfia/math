import Submission.LargerTraceTermCentralImageProjection

namespace Submission

noncomputable section

theorem nontrivial_centralImageSubrepresentation_iff_action_ne_zero
    {G : Type*} [Group G]
    (V : FDRep BrauerField G) (e : ModularGroupAlgebraCenter G) :
    Nontrivial
        (brauerSubrepresentation V (modularCentralActionRange V e)) ↔
      modularRepresentationAction V e.1 ≠ 0 := by
  change Nontrivial (modularCentralActionRange V e).toSubmodule ↔
    modularRepresentationAction V e.1 ≠ 0
  rw [Submodule.nontrivial_iff_ne_bot]
  change (modularRepresentationAction V e.1).range ≠ ⊥ ↔
    modularRepresentationAction V e.1 ≠ 0
  exact not_congr LinearMap.range_eq_bot

theorem nontrivial_fixedCosetTraceSupportImageRepresentation_iff
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (B : BrauerBlock G)
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G))) :
    Nontrivial (fixedCosetTraceSupportImageRepresentation Q q hS B φ) ↔
      modularRepresentationAction
        (fixedCosetTraceSupportRepresentation Q q φ)
        (brauerHomomorphism
          (fixedNormalizerCosetTraceSupportTwoSubgroup Q q) hS
          (blockIdempotentFixed
            (fixedNormalizerCosetTraceSupportTwoSubgroup Q q) B)) ≠ 0 := by
  exact nontrivial_centralImageSubrepresentation_iff_action_ne_zero
    (fixedCosetTraceSupportRepresentation Q q φ)
    (fixedCosetTraceSupportBrauerImageCenter Q q hS B)

theorem nontrivial_fixedCosetTraceSupportImageRepresentation_of_brauerImageAction_ne_zero
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (B : BrauerBlock G)
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G)))
    (haction : modularRepresentationAction
      (fixedCosetTraceSupportRepresentation Q q φ)
      (brauerHomomorphism
        (fixedNormalizerCosetTraceSupportTwoSubgroup Q q) hS
        (blockIdempotentFixed
          (fixedNormalizerCosetTraceSupportTwoSubgroup Q q) B)) ≠ 0) :
    Nontrivial (fixedCosetTraceSupportImageRepresentation Q q hS B φ) :=
  (nontrivial_fixedCosetTraceSupportImageRepresentation_iff
    Q q hS B φ).2 haction

end

end Submission
