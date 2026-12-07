import Submission.BrauerProductAction
import Submission.IntegralBrauerCentrality

namespace Submission

noncomputable section

noncomputable def localBrauerWittBlockFilter
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G) :
    MonoidAlgebra BrauerWittRing
      (Subgroup.centralizer (Q : Set G)) :=
  Classical.choose (exists_central_idempotent_brauerWittGroupAlgebraLift
    (brauerHomomorphism Q hQ (blockIdempotentFixed Q B))
    (brauerHomomorphism_blockIdempotent_isIdempotent Q hQ B)
    (brauerHomomorphism_blockIdempotent_central Q hQ B))

theorem localBrauerWittBlockFilter_isIdempotent
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G) :
    IsIdempotentElem (localBrauerWittBlockFilter Q hQ B) :=
  (Classical.choose_spec
    (exists_central_idempotent_brauerWittGroupAlgebraLift
      (brauerHomomorphism Q hQ (blockIdempotentFixed Q B))
      (brauerHomomorphism_blockIdempotent_isIdempotent Q hQ B)
      (brauerHomomorphism_blockIdempotent_central Q hQ B))).1

theorem localBrauerWittBlockFilter_central
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G) :
    ∀ z : MonoidAlgebra BrauerWittRing
        (Subgroup.centralizer (Q : Set G)),
      localBrauerWittBlockFilter Q hQ B * z =
        z * localBrauerWittBlockFilter Q hQ B :=
  (Classical.choose_spec
    (exists_central_idempotent_brauerWittGroupAlgebraLift
      (brauerHomomorphism Q hQ (blockIdempotentFixed Q B))
      (brauerHomomorphism_blockIdempotent_isIdempotent Q hQ B)
      (brauerHomomorphism_blockIdempotent_central Q hQ B))).2.1

theorem localBrauerWittBlockFilter_reduction
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G) :
    brauerWittGroupAlgebraReduction
        (Subgroup.centralizer (Q : Set G))
        (localBrauerWittBlockFilter Q hQ B) =
      brauerHomomorphism Q hQ (blockIdempotentFixed Q B) :=
  (Classical.choose_spec
    (exists_central_idempotent_brauerWittGroupAlgebraLift
      (brauerHomomorphism Q hQ (blockIdempotentFixed Q B))
      (brauerHomomorphism_blockIdempotent_isIdempotent Q hQ B)
      (brauerHomomorphism_blockIdempotent_central Q hQ B))).2.2

end

end Submission
