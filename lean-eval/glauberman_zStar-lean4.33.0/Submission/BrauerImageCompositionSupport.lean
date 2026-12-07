import Submission.BrauerCompositionSupport
import Submission.BrauerImageFactorCentralCharacter

namespace Submission

noncomputable section

private theorem brauerIrrep_rep_nontrivial_for_imageCompositionSupport
    {G : Type*} [Group G] (φ : BrauerIrrep G) : Nontrivial φ.rep := by
  letI : Representation.IsIrreducible (FDRep.ρ φ.rep) :=
    IrrepIndex.rep_isIrreducible φ
  apply not_subsingleton_iff_nontrivial.mp
  intro hsub
  letI : Subsingleton φ.rep := hsub
  apply bot_ne_top (α := Subrepresentation (FDRep.ρ φ.rep))
  apply le_antisymm bot_le
  intro v _
  exact Subsingleton.elim v 0

theorem exists_brauerImagePrimitiveFactor_of_compositionMultiplicity_ne_zero
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (V : FDRep BrauerField (Subgroup.centralizer (Q : Set G)))
    (haction : modularRepresentationAction V
      (brauerHomomorphism Q hQ (blockIdempotentFixed Q B)) = 1)
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G)))
    (hmultiplicity : brauerCompositionMultiplicity V φ ≠ 0) :
    ∃ x : BrauerImagePrimitiveFactor Q hQ B,
      brauerImagePrimitiveFactorBlock x =
        Quotient.mk' (Sum.inr φ :
          BlockVertex (Subgroup.centralizer (Q : Set G))) := by
  let b : BrauerBlock (Subgroup.centralizer (Q : Set G)) :=
    Quotient.mk' (Sum.inr φ :
      BlockVertex (Subgroup.centralizer (Q : Set G)))
  have himageAction : modularGroupAlgebraAction φ
      (brauerHomomorphism Q hQ (blockIdempotentFixed Q B)) = 1 :=
    modularGroupAlgebraAction_eq_one_of_compositionMultiplicity_ne_zero
      V (brauerHomomorphism Q hQ (blockIdempotentFixed Q B))
        haction φ hmultiplicity
  have hblockAction : modularGroupAlgebraAction φ (blockIdempotent b) = 1 :=
    (blockIdempotent_represents b φ).mp rfl
  letI : Nontrivial φ.rep :=
    brauerIrrep_rep_nontrivial_for_imageCompositionSupport φ
  have hproduct : brauerHomomorphism Q hQ (blockIdempotentFixed Q B) *
      blockIdempotent b ≠ 0 := by
    intro hzero
    have hmapped := congrArg (modularGroupAlgebraAction φ) hzero
    rw [map_mul, himageAction, hblockAction, one_mul, map_zero] at hmapped
    exact one_ne_zero hmapped
  let x : BrauerImagePrimitiveFactor Q hQ B :=
    ⟨blockIdempotent b, blockIdempotent_primitive b, hproduct⟩
  refine ⟨x, ?_⟩
  apply blockIdempotent_injective
  rw [← brauerImagePrimitiveFactor_eq_blockIdempotent x]

end

end Submission
