import Submission.PrimitiveCentralTransport

namespace Submission

noncomputable section

def BrauerImagePrimitiveFactor
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G) :=
  {x : MonoidAlgebra BrauerField (Subgroup.centralizer (Q : Set G)) //
    IsPrimitiveCentralIdempotent x ∧
      brauerHomomorphism Q hQ (blockIdempotentFixed Q B) * x ≠ 0}

noncomputable instance brauerImagePrimitiveFactorMulAction
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G) :
    MulAction (Subgroup.normalizer (Q : Set G))
      (BrauerImagePrimitiveFactor Q hQ B) where
  smul n x := ⟨normalizerCentralizerGroupAlgebraConjugation Q n x.1,
    isPrimitiveCentralIdempotent_map_algEquiv
      (normalizerCentralizerGroupAlgebraConjugation Q n) x.2.1,
    normalizerCentralizerGroupAlgebraConjugation_mul_ne_zero
      Q hQ n B x.1 x.2.2⟩
  one_smul x := by
    apply Subtype.ext
    change normalizerCentralizerGroupAlgebraConjugation Q 1 x.1 = x.1
    ext c
    simp [normalizerCentralizerGroupAlgebraConjugation,
      normalizerCentralizerConjugation]
  mul_smul n m x := by
    apply Subtype.ext
    change normalizerCentralizerGroupAlgebraConjugation Q (n * m) x.1 =
      normalizerCentralizerGroupAlgebraConjugation Q n
        (normalizerCentralizerGroupAlgebraConjugation Q m x.1)
    ext c
    simp [normalizerCentralizerGroupAlgebraConjugation,
      normalizerCentralizerConjugation]
    congr 1
    apply Subtype.ext
    group

noncomputable def brauerPairPrimitiveFactor
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (b : BrauerBlock (Subgroup.centralizer (Q : Set G)))
    (hpair : IsBrauerPair Q b B) :
    BrauerImagePrimitiveFactor Q hQ B :=
  ⟨blockIdempotent b, blockIdempotent_primitive b, by
    obtain ⟨hQ', hproduct⟩ := hpair
    simpa only [Subsingleton.elim hQ' hQ] using hproduct⟩

end

end Submission
