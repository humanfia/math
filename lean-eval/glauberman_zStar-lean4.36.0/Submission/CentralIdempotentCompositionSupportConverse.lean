import Submission.ModularCompositionTrace
import Submission.ProjectedCompositionOrbitSupportLabel

namespace Submission

noncomputable section

theorem modularCentralCharacter_eq_zero_of_compositionMultiplicity_ne_zero_of_action_eq_zero
    {G : Type} [Group G] [Finite G]
    (V : FDRep BrauerField G) (z : ModularGroupAlgebraCenter G)
    (ψ : BrauerIrrep G)
    (hψ : brauerCompositionMultiplicity V ψ ≠ 0)
    (haction : modularRepresentationAction V z.1 = 0) :
    modularCentralCharacter ψ z = 0 := by
  generalize hdimension : Module.finrank BrauerField V = dimension
  revert V
  induction dimension using Nat.strong_induction_on with
  | ind dimension inductionHypothesis =>
      intro V hψ haction hdimension
      by_cases hzero : dimension = 0
      · have hfinrank : Module.finrank BrauerField V = 0 :=
          hdimension.trans hzero
        exact (hψ
          (brauerCompositionMultiplicity_eq_zero_of_finrank_eq_zero
            V hfinrank ψ)).elim
      · haveI : Nontrivial V := by
          rw [← not_subsingleton_iff_nontrivial]
          intro hsub
          letI : Subsingleton V := hsub
          exact hzero (hdimension ▸
            Module.finrank_eq_zero_of_subsingleton BrauerField V)
        obtain ⟨W, hWne, hWsimple⟩ :=
          exists_nonzero_simpleSubrepresentation_public V
        let Vsub : FDRep BrauerField G := brauerSubrepresentation V W
        let Vquot : FDRep BrauerField G := brauerQuotientRepresentation V W
        letI : CategoryTheory.Simple Vsub := hWsimple
        have hWpos : 0 < Module.finrank BrauerField W.toSubmodule := by
          rw [Module.finrank_pos_iff_of_free]
          exact Submodule.nontrivial_iff_ne_bot.mpr hWne
        have hquotientLt : Module.finrank BrauerField Vquot < dimension := by
          change Module.finrank BrauerField (V ⧸ W.toSubmodule) < dimension
          have hsum := W.toSubmodule.finrank_quotient_add_finrank
          change Module.finrank BrauerField (V ⧸ W.toSubmodule) +
            Module.finrank BrauerField W.toSubmodule =
              Module.finrank BrauerField V at hsum
          rw [hdimension] at hsum
          omega
        by_cases hψSimple : ψ = simpleBrauerIrrep Vsub
        · subst ψ
          exact modularCentralCharacter_eq_of_scalar_action_on_simpleSubrepresentation
            V W hWne z 0 (by simpa using haction)
        · have hsubMultiplicity :
              brauerCompositionMultiplicity Vsub ψ = 0 := by
            rw [brauerCompositionMultiplicity_simple, if_neg hψSimple]
          have hcomposition :=
            brauerCompositionMultiplicity_add_subrepresentation_quotient
              V W ψ
          rw [hsubMultiplicity, zero_add] at hcomposition
          have hquotientMultiplicity :
              brauerCompositionMultiplicity Vquot ψ ≠ 0 := by
            rw [← hcomposition]
            exact hψ
          have hquotientAction :
              modularRepresentationAction Vquot z.1 = 0 := by
            apply LinearMap.ext
            intro quotient
            refine Submodule.Quotient.induction_on W.toSubmodule quotient ?_
            intro v
            rw [modularRepresentationAction_quotient_mk]
            change (Submodule.Quotient.mk
              (modularRepresentationAction V z.1 v) :
                V ⧸ W.toSubmodule) = 0
            have hvalue := LinearMap.congr_fun haction v
            simpa only [LinearMap.zero_apply, Submodule.Quotient.mk_zero] using
              congrArg (fun value : V ↦
                (Submodule.Quotient.mk value : V ⧸ W.toSubmodule)) hvalue
          exact inductionHypothesis _ hquotientLt Vquot
            hquotientMultiplicity hquotientAction rfl

theorem modularRepresentationAction_ne_zero_of_compositionMultiplicity_ne_zero_of_character_ne_zero
    {G : Type} [Group G] [Finite G]
    (V : FDRep BrauerField G) (z : ModularGroupAlgebraCenter G)
    (ψ : BrauerIrrep G)
    (hψ : brauerCompositionMultiplicity V ψ ≠ 0)
    (hcharacter : modularCentralCharacter ψ z ≠ 0) :
    modularRepresentationAction V z.1 ≠ 0 := by
  intro haction
  exact hcharacter
    (modularCentralCharacter_eq_zero_of_compositionMultiplicity_ne_zero_of_action_eq_zero
      V z ψ hψ haction)

theorem projectedOrbitSum_action_ne_zero_of_compositionFactor_mem_orbit
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (o : LargerTraceTermPrimitiveFactorOrbitQuotient Q hQ B x q hS)
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G)))
    (ψ : BrauerIrrep
      (Subgroup.centralizer
        (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G)))
    (hψ : brauerCompositionMultiplicity
      (fixedCosetTraceSupportImageRepresentation Q q hS B φ) ψ ≠ 0)
    (y : {y : LargerTraceTermPrimitiveFactor Q hQ B x q hS //
      Quotient.mk'' y = o})
    (hy : Quotient.mk' (Sum.inr ψ : BlockVertex
        (Subgroup.centralizer
          (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G))) =
      brauerImagePrimitiveFactorBlock y.1.1) :
    modularRepresentationAction
      (fixedCosetTraceSupportImageRepresentation Q q hS B φ)
      (largerTraceTermPrimitiveFactorOrbitSum Q hQ B x q hS o) ≠ 0 := by
  apply modularRepresentationAction_ne_zero_of_compositionMultiplicity_ne_zero_of_character_ne_zero
    (fixedCosetTraceSupportImageRepresentation Q q hS B φ)
    (largerTraceTermPrimitiveFactorOrbitSupportCenter Q hQ B x q hS o)
    ψ hψ
  have hcharacter : modularCentralCharacter ψ
      (largerTraceTermPrimitiveFactorOrbitSupportCenter
        Q hQ B x q hS o) = 1 :=
    (modularCentralCharacter_primitiveFactorOrbitSupportCenter_eq_one_iff
      Q hQ B x q hS o ψ).2 ⟨y, hy⟩
  rw [hcharacter]
  exact one_ne_zero

end

end Submission
