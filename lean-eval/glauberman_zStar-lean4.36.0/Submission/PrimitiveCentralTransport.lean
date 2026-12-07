import Submission.NormalizerBrauerImage

namespace Submission

noncomputable section

theorem isPrimitiveCentralIdempotent_map_algEquiv
    {G : Type} [Group G]
    (equiv : MonoidAlgebra BrauerField G ≃ₐ[BrauerField]
      MonoidAlgebra BrauerField G)
    {e : MonoidAlgebra BrauerField G}
    (he : IsPrimitiveCentralIdempotent e) :
    IsPrimitiveCentralIdempotent (equiv e) := by
  refine ⟨he.1.map equiv, ?_, ?_, ?_⟩
  · intro z
    have hcomm := congrArg equiv (he.2.1 (equiv.symm z))
    simpa using hcomm
  · intro hzero
    apply he.2.2.1
    exact equiv.injective (hzero.trans (map_zero equiv).symm)
  · intro f hfIdempotent hfCentral hfe
    have hfIdempotent' : IsIdempotentElem (equiv.symm f) :=
      hfIdempotent.map equiv.symm
    have hfCentral' : ∀ z, equiv.symm f * z = z * equiv.symm f := by
      intro z
      have hcomm := congrArg equiv.symm (hfCentral (equiv z))
      simpa using hcomm
    have hfe' : equiv.symm f * e = equiv.symm f := by
      have hsub := congrArg equiv.symm hfe
      simpa using hsub
    rcases he.2.2.2 (equiv.symm f) hfIdempotent' hfCentral' hfe' with
      hzero | heq
    · left
      have hmapped := congrArg equiv hzero
      simpa using hmapped
    · right
      have hmapped := congrArg equiv heq
      simpa using hmapped

theorem normalizerCentralizerGroupAlgebraConjugation_blockIdempotent_primitive
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (n : Subgroup.normalizer (Q : Set G))
    (b : BrauerBlock (Subgroup.centralizer (Q : Set G))) :
    IsPrimitiveCentralIdempotent
      (normalizerCentralizerGroupAlgebraConjugation Q n
        (blockIdempotent b)) :=
  isPrimitiveCentralIdempotent_map_algEquiv
    (normalizerCentralizerGroupAlgebraConjugation Q n)
    (blockIdempotent_primitive b)

end

end Submission
