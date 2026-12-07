import Submission.BrauerImageFactorOrbit

namespace Submission

noncomputable section

theorem thirdMain_principalBlock_centralizer_of_factor_pretransitive
    {G : Type} [Group G] [Finite G]
    (u : G) (hu1 : u ≠ 1) (hu2 : u * u = 1)
    (hQ : IsPGroup 2 (Subgroup.zpowers u))
    (htransitive : MulAction.IsPretransitive
      (Subgroup.normalizer (Subgroup.zpowers u : Set G))
      (BrauerImagePrimitiveFactor (Subgroup.zpowers u) hQ
        (principalBlock G)))
    (b : BrauerBlock
      (Subgroup.centralizer (Subgroup.zpowers u : Set G)))
    (hpair : IsBrauerPair (Subgroup.zpowers u) b (principalBlock G)) :
    b = principalBlock
      (Subgroup.centralizer (Subgroup.zpowers u : Set G)) := by
  let givenFactor := brauerPairPrimitiveFactor
    (Subgroup.zpowers u) hQ (principalBlock G) b hpair
  have hprincipalPair := principalBlock_local_brauerPair u hQ
  let principalFactor := brauerPairPrimitiveFactor
    (Subgroup.zpowers u) hQ (principalBlock G)
      (principalBlock
        (Subgroup.centralizer (Subgroup.zpowers u : Set G)))
      hprincipalPair
  obtain ⟨n, hn⟩ := htransitive.exists_smul_eq givenFactor principalFactor
  have hnIdempotent := congrArg Subtype.val hn
  change normalizerCentralizerGroupAlgebraConjugation
      (Subgroup.zpowers u) n (blockIdempotent b) =
    blockIdempotent
      (principalBlock
        (Subgroup.centralizer (Subgroup.zpowers u : Set G))) at hnIdempotent
  have hfixed :=
    normalizerCentralizerGroupAlgebraConjugation_blockIdempotent_of_involution
      u hu1 hu2 n b
  apply blockIdempotent_injective
  exact hfixed.symm.trans hnIdempotent

end

end Submission
