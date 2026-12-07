import Submission.SubgroupConjugationTraceCharacter

namespace Submission

noncomputable section

noncomputable def modularSubgroupGroupAlgebraAction
    {G : Type} [Group G] [Finite G]
    (H : Subgroup G) (φ : BrauerIrrep G) :
    MonoidAlgebra BrauerField H →ₐ[BrauerField]
      Module.End BrauerField φ.rep :=
  representationGroupAlgebraActionOf
    ((FDRep.ρ φ.rep).comp H.subtype)

theorem modularGroupAlgebraAction_subgroupGroupAlgebraEmbedding
    {G : Type} [Group G] [Finite G]
    (H : Subgroup G) (φ : BrauerIrrep G)
    (a : MonoidAlgebra BrauerField H) :
    modularGroupAlgebraAction φ (subgroupGroupAlgebraEmbedding H a) =
      modularSubgroupGroupAlgebraAction H φ a := by
  induction a using MonoidAlgebra.induction_on with
  | of h =>
      simp [subgroupGroupAlgebraEmbedding, modularGroupAlgebraAction,
        modularSubgroupGroupAlgebraAction, representationGroupAlgebraActionOf]
  | add a b ha hb =>
      rw [map_add, map_add, ha, hb]
      exact ((modularSubgroupGroupAlgebraAction H φ).map_add a b).symm
  | smul r a ha =>
      rw [map_smul, map_smul, ha]
      exact (map_smul (modularSubgroupGroupAlgebraAction H φ) r a).symm

end

end Submission
