import Submission.CentralScalarSimpleSupport
import Submission.ModularCentralImageSubrepresentation

namespace Submission

noncomputable section

theorem exists_brauerIrrep_of_nonzero_central_idempotent_action
    {G : Type} [Group G] [Finite G]
    (V : FDRep BrauerField G) (z : ModularGroupAlgebraCenter G)
    (hz : IsIdempotentElem z.1)
    (haction : modularRepresentationAction V z.1 ≠ 0) :
    ∃ ψ : BrauerIrrep G,
      brauerCompositionMultiplicity V ψ ≠ 0 ∧
        modularCentralCharacter ψ z = 1 := by
  let W := modularCentralActionRange V z
  have hW : W.toSubmodule ≠ ⊥ := by
    intro hbot
    apply haction
    apply LinearMap.range_eq_bot.mp
    exact hbot
  let Vrange := brauerSubrepresentation V W
  letI : Nontrivial Vrange := by
    change Nontrivial W.toSubmodule
    exact Submodule.nontrivial_iff_ne_bot.mpr hW
  have hRangeAction : modularRepresentationAction Vrange z.1 = 1 :=
    modularRepresentationAction_centralRange_eq_one V z hz
  obtain ⟨ψ, hψRange, hψCharacter⟩ :=
    exists_brauerIrrep_of_scalar_central_action Vrange z 1 (by
      simpa using hRangeAction)
  refine ⟨ψ, ?_, hψCharacter⟩
  have hcomposition :=
    brauerCompositionMultiplicity_add_subrepresentation_quotient V W ψ
  change brauerCompositionMultiplicity V ψ =
    brauerCompositionMultiplicity Vrange ψ +
      brauerCompositionMultiplicity (brauerQuotientRepresentation V W) ψ
    at hcomposition
  omega

end

end Submission
