import Submission.BrauerHomomorphism
import Submission.IntegralBlockIdempotent

namespace Submission

noncomputable section

attribute [local instance] Fintype.ofFinite

theorem integralBlockIdempotent_reduction
    {G : Type} [Group G] [Finite G] (B : BrauerBlock G) :
    brauerWittGroupAlgebraReduction G (integralBlockIdempotent B) =
      blockIdempotent B := by
  rw [integralBlockIdempotent,
    brauerIrrepWittBlockIdempotent_reduction]
  exact primitiveCentralIdempotent_eq_of_actions_one (blockBrauerIrrep B)
    (brauerIrrepBlockIdempotent_primitive (blockBrauerIrrep B))
    (blockIdempotent_primitive B)
    (brauerIrrepBlockIdempotent_action (blockBrauerIrrep B))
    ((blockIdempotent_represents B (blockBrauerIrrep B)).mp
      (blockBrauerIrrep_mem B))

noncomputable def integralBlockCentralizerRestriction
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (B : BrauerBlock G) :
    MonoidAlgebra BrauerWittRing
      (Subgroup.centralizer (Q : Set G)) :=
  MonoidAlgebra.comapDomain
    (fun c : Subgroup.centralizer (Q : Set G) => (c : G))
    Subtype.val_injective (integralBlockIdempotent B)

@[simp]
theorem integralBlockCentralizerRestriction_coeff
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (B : BrauerBlock G)
    (c : Subgroup.centralizer (Q : Set G)) :
    (integralBlockCentralizerRestriction Q B).coeff c =
      (integralBlockIdempotent B).coeff (c : G) := by
  simp [integralBlockCentralizerRestriction]

theorem integralBlockCentralizerRestriction_reduction
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G) :
    brauerWittGroupAlgebraReduction
        (Subgroup.centralizer (Q : Set G))
        (integralBlockCentralizerRestriction Q B) =
      brauerHomomorphism Q hQ (blockIdempotentFixed Q B) := by
  apply MonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro c
  have hreduction := congrArg
    (fun x : MonoidAlgebra BrauerField G => x.coeff (c : G))
    (integralBlockIdempotent_reduction B)
  simpa [brauerWittGroupAlgebraReduction,
    MonoidAlgebra.coeff_mapRingHom, brauerHomomorphism,
    integralBlockCentralizerRestriction, blockIdempotentFixed] using hreduction

end

end Submission
