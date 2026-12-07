import Submission.NormalizerBlockConjugation

namespace Submission

noncomputable section

theorem normalizerCentralizerGroupAlgebraConjugation_brauerImage
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q)
    (n : Subgroup.normalizer (Q : Set G)) (B : BrauerBlock G) :
    normalizerCentralizerGroupAlgebraConjugation Q n
        (brauerHomomorphism Q hQ (blockIdempotentFixed Q B)) =
      brauerHomomorphism Q hQ (blockIdempotentFixed Q B) := by
  ext c
  have hglobal := congrArg
    (fun x : MonoidAlgebra BrauerField G => x.coeff (c : G))
    (groupAlgebraConjugation_blockIdempotent (n : G) B)
  simpa [normalizerCentralizerGroupAlgebraConjugation,
    normalizerCentralizerConjugation, brauerHomomorphism,
    blockIdempotentFixed, groupAlgebraConjugation,
    MulAut.conj_apply] using hglobal

theorem normalizerCentralizerGroupAlgebraConjugation_mul_ne_zero
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q)
    (n : Subgroup.normalizer (Q : Set G)) (B : BrauerBlock G)
    (x : MonoidAlgebra BrauerField
      (Subgroup.centralizer (Q : Set G)))
    (hx : brauerHomomorphism Q hQ (blockIdempotentFixed Q B) * x ≠ 0) :
    brauerHomomorphism Q hQ (blockIdempotentFixed Q B) *
        normalizerCentralizerGroupAlgebraConjugation Q n x ≠ 0 := by
  let transport := normalizerCentralizerGroupAlgebraConjugation Q n
  have hmap : transport
      (brauerHomomorphism Q hQ (blockIdempotentFixed Q B) * x) ≠ 0 := by
    intro hzero
    apply hx
    exact transport.injective (hzero.trans (map_zero transport).symm)
  dsimp only [transport] at hmap
  rw [map_mul,
    normalizerCentralizerGroupAlgebraConjugation_brauerImage] at hmap
  exact hmap

end

end Submission
