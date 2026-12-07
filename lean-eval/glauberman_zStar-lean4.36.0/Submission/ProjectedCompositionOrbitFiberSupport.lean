import Submission.ProjectedCompositionOrbitActionSupport

namespace Submission

noncomputable section

open scoped BigOperators

attribute [local instance] Fintype.ofFinite

theorem largerTraceTermPrimitiveFactor_mul_orbitSum
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (o : LargerTraceTermPrimitiveFactorOrbitQuotient Q hQ B x q hS)
    (y : {y : LargerTraceTermPrimitiveFactor Q hQ B x q hS //
      Quotient.mk'' y = o}) :
    y.1.1.1 * largerTraceTermPrimitiveFactorOrbitSum Q hQ B x q hS o =
      y.1.1.1 := by
  classical
  letI : DecidableEq
      (LargerTraceTermPrimitiveFactorOrbitQuotient Q hQ B x q hS) :=
    largerTraceTermPrimitiveFactorOrbitsDecidableEq
  letI : DecidableEq
      {z : LargerTraceTermPrimitiveFactor Q hQ B x q hS //
        Quotient.mk'' z = o} :=
    largerTraceTermPrimitiveFactorOrbitsDecidableEq
  rw [largerTraceTermPrimitiveFactorOrbitSum, Finset.mul_sum]
  calc
    (∑ z : {z : LargerTraceTermPrimitiveFactor Q hQ B x q hS //
        Quotient.mk'' z = o}, y.1.1.1 * z.1.1.1) =
        y.1.1.1 * y.1.1.1 := by
      apply Fintype.sum_eq_single y
      intro z hzy
      apply brauerImagePrimitiveFactor_mul_eq_zero_of_ne
      intro hyz
      apply hzy
      apply Subtype.ext
      apply Subtype.ext
      exact hyz.symm
    _ = y.1.1.1 := y.1.1.2.1.1.eq

theorem exists_primitiveFactor_action_ne_zero_of_orbitSum_action_ne_zero
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (o : LargerTraceTermPrimitiveFactorOrbitQuotient Q hQ B x q hS)
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G)))
    (haction : modularRepresentationAction
      (fixedCosetTraceSupportImageRepresentation Q q hS B φ)
      (largerTraceTermPrimitiveFactorOrbitSum Q hQ B x q hS o) ≠ 0) :
    ∃ y : {y : LargerTraceTermPrimitiveFactor Q hQ B x q hS //
        Quotient.mk'' y = o},
      modularRepresentationAction
        (fixedCosetTraceSupportImageRepresentation Q q hS B φ) y.1.1.1 ≠ 0 := by
  by_contra hall
  push Not at hall
  apply haction
  rw [largerTraceTermPrimitiveFactorOrbitSum, map_sum]
  exact Finset.sum_eq_zero fun y _ ↦ hall y

theorem orbitSum_action_ne_zero_of_primitiveFactor_action_ne_zero
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (o : LargerTraceTermPrimitiveFactorOrbitQuotient Q hQ B x q hS)
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G)))
    (y : {y : LargerTraceTermPrimitiveFactor Q hQ B x q hS //
      Quotient.mk'' y = o})
    (hy : modularRepresentationAction
      (fixedCosetTraceSupportImageRepresentation Q q hS B φ) y.1.1.1 ≠ 0) :
    modularRepresentationAction
      (fixedCosetTraceSupportImageRepresentation Q q hS B φ)
      (largerTraceTermPrimitiveFactorOrbitSum Q hQ B x q hS o) ≠ 0 := by
  intro hsum
  apply hy
  have hmapped := congrArg
    (modularRepresentationAction
      (fixedCosetTraceSupportImageRepresentation Q q hS B φ))
    (largerTraceTermPrimitiveFactor_mul_orbitSum Q hQ B x q hS o y)
  rw [map_mul, hsum, mul_zero] at hmapped
  exact hmapped.symm

theorem projectedOrbitSum_action_ne_zero_iff_all_fiber_actions_ne_zero
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (o : LargerTraceTermPrimitiveFactorOrbitQuotient Q hQ B x q hS)
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G))) :
    modularRepresentationAction
        (fixedCosetTraceSupportImageRepresentation Q q hS B φ)
        (largerTraceTermPrimitiveFactorOrbitSum Q hQ B x q hS o) ≠ 0 ↔
      ∀ y : {y : LargerTraceTermPrimitiveFactor Q hQ B x q hS //
          Quotient.mk'' y = o},
        modularRepresentationAction
          (fixedCosetTraceSupportImageRepresentation Q q hS B φ)
          y.1.1.1 ≠ 0 := by
  constructor
  · intro hsum
    obtain ⟨y, hy⟩ :=
      exists_primitiveFactor_action_ne_zero_of_orbitSum_action_ne_zero
        Q hQ B x q hS o φ hsum
    intro z
    obtain ⟨h, hhyz⟩ :=
      exists_stabilizer_smul_eq_of_primitiveFactorOrbit_eq
        Q hQ B x q hS o y.1 z.1 y.2 z.2
    have htransport := (projectedPrimitiveFactorAction_smul_ne_zero_iff
      Q hQ B x q hS φ h y.1).2 hy
    rwa [hhyz] at htransport
  · intro hall
    let y : {y : LargerTraceTermPrimitiveFactor Q hQ B x q hS //
        Quotient.mk'' y = o} := ⟨o.out, Quotient.out_eq o⟩
    exact orbitSum_action_ne_zero_of_primitiveFactor_action_ne_zero
      Q hQ B x q hS o φ y (hall y)

theorem projectedOrbitSum_action_ne_zero_has_support_in_every_fiber_block
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (o : LargerTraceTermPrimitiveFactorOrbitQuotient Q hQ B x q hS)
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G)))
    (haction : modularRepresentationAction
      (fixedCosetTraceSupportImageRepresentation Q q hS B φ)
      (largerTraceTermPrimitiveFactorOrbitSum Q hQ B x q hS o) ≠ 0) :
    ∀ z : {z : LargerTraceTermPrimitiveFactor Q hQ B x q hS //
        Quotient.mk'' z = o},
      ∃ ψ : BrauerIrrep
          (Subgroup.centralizer
            (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G)),
        brauerCompositionMultiplicity
            (fixedCosetTraceSupportImageRepresentation Q q hS B φ) ψ ≠ 0 ∧
          Quotient.mk' (Sum.inr ψ : BlockVertex
            (Subgroup.centralizer
              (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G))) =
            brauerImagePrimitiveFactorBlock z.1.1 := by
  intro z
  have hz :=
    (projectedOrbitSum_action_ne_zero_iff_all_fiber_actions_ne_zero
      Q hQ B x q hS o φ).1 haction z
  obtain ⟨ψ, hψMultiplicity, hψCharacter⟩ :=
    exists_brauerIrrep_of_nonzero_central_idempotent_action
      (fixedCosetTraceSupportImageRepresentation Q q hS B φ)
      (brauerImagePrimitiveFactorCenter z.1.1)
      z.1.1.2.1.1 hz
  refine ⟨ψ, hψMultiplicity, ?_⟩
  rw [modularCentralCharacter_primitiveFactor] at hψCharacter
  split at hψCharacter
  · assumption
  · exact (zero_ne_one hψCharacter).elim

end

end Submission
