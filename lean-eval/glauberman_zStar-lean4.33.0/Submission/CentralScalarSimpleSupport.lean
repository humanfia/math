import Submission.ModularCompositionTraceSimple

namespace Submission

noncomputable section

theorem modularCentralCharacter_eq_of_scalar_action_on_simpleSubrepresentation
    {G : Type} [Group G] [Finite G]
    (V : FDRep BrauerField G)
    (W : Subrepresentation (FDRep.ρ V))
    (hW : W.toSubmodule ≠ ⊥)
    [CategoryTheory.Simple (brauerSubrepresentation V W)]
    (z : ModularGroupAlgebraCenter G) (a : BrauerField)
    (haction : modularRepresentationAction V z.1 =
      a • (1 : Module.End BrauerField V)) :
    modularCentralCharacter
        (simpleBrauerIrrep (brauerSubrepresentation V W)) z = a := by
  let Vsub := brauerSubrepresentation V W
  let ψ := simpleBrauerIrrep Vsub
  let i : ψ.rep ≅ Vsub := simpleBrauerIrrepRepIso Vsub
  letI : Nontrivial Vsub := by
    change Nontrivial W.toSubmodule
    exact Submodule.nontrivial_iff_ne_bot.mpr hW
  have hsubAction : modularRepresentationAction Vsub z.1 =
      a • (1 : Module.End BrauerField Vsub) := by
    rw [← modularRepresentationAction_restrict_subrepresentation V W z.1]
    ext v
    change modularRepresentationAction V z.1 v.1 = a • v.1
    exact LinearMap.congr_fun haction v.1
  have hcharacterAction : modularRepresentationAction Vsub z.1 =
      modularCentralCharacter ψ z •
        (1 : Module.End BrauerField Vsub) := by
    have hψAction : modularRepresentationAction ψ.rep z.1 =
        modularCentralCharacter ψ z •
          (1 : Module.End BrauerField ψ.rep) :=
      modularGroupAlgebraAction_center_eq_smul_one ψ z
    rw [modularRepresentationAction_iso_conj i z.1, hψAction]
    ext v
    simp [LinearEquiv.conj_apply]
  apply (smul_left_injective BrauerField
    (M := Module.End BrauerField Vsub)
      (one_ne_zero : (1 : Module.End BrauerField Vsub) ≠ 0))
  exact hcharacterAction.symm.trans hsubAction

theorem exists_brauerIrrep_of_scalar_central_action
    {G : Type} [Group G] [Finite G]
    (V : FDRep BrauerField G) [Nontrivial V]
    (z : ModularGroupAlgebraCenter G) (a : BrauerField)
    (haction : modularRepresentationAction V z.1 =
      a • (1 : Module.End BrauerField V)) :
    ∃ ψ : BrauerIrrep G,
      brauerCompositionMultiplicity V ψ ≠ 0 ∧
        modularCentralCharacter ψ z = a := by
  obtain ⟨W, hW, hWsimple⟩ :=
    exists_nonzero_simpleSubrepresentation_public V
  letI : CategoryTheory.Simple (brauerSubrepresentation V W) := hWsimple
  let ψ := simpleBrauerIrrep (brauerSubrepresentation V W)
  refine ⟨ψ, ?_,
    modularCentralCharacter_eq_of_scalar_action_on_simpleSubrepresentation
      V W hW z a haction⟩
  have hcomposition :=
    brauerCompositionMultiplicity_add_subrepresentation_quotient V W ψ
  have hsimple : brauerCompositionMultiplicity
      (brauerSubrepresentation V W) ψ = 1 := by
    rw [brauerCompositionMultiplicity_simple, if_pos rfl]
  rw [hsimple] at hcomposition
  omega

end

end Submission
