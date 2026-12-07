import Submission.NormalizerFactorOrbitBlock

namespace Submission

noncomputable section

noncomputable def factorOrbitNormalizerBlock
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B) :
    BrauerBlock (Subgroup.normalizer (Q : Set G)) :=
  primitiveCentralBlock (factorOrbitNormalizerCenter Q hQ B x).1
    (factorOrbitNormalizerCenter_primitive Q hQ B x)

theorem factorOrbitNormalizerCenter_eq_blockIdempotent
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B) :
    (factorOrbitNormalizerCenter Q hQ B x).1 =
      blockIdempotent (factorOrbitNormalizerBlock Q hQ B x) :=
  primitiveCentralBlock_spec (factorOrbitNormalizerCenter Q hQ B x).1
    (factorOrbitNormalizerCenter_primitive Q hQ B x)

theorem brauerImageFactorOrbitFinset_eq_of_mem
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x y : BrauerImagePrimitiveFactor Q hQ B)
    (hxy : y ∈ brauerImageFactorOrbitFinset Q hQ B x) :
    brauerImageFactorOrbitFinset Q hQ B x =
      brauerImageFactorOrbitFinset Q hQ B y := by
  obtain ⟨n, hn⟩ :=
    (mem_brauerImageFactorOrbitFinset Q hQ B x y).mp hxy
  apply Finset.ext
  intro z
  rw [mem_brauerImageFactorOrbitFinset,
    mem_brauerImageFactorOrbitFinset]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m * n⁻¹, ?_⟩
    rw [← hn, ← mul_smul]
    simpa using hm
  · rintro ⟨m, hm⟩
    refine ⟨m * n, ?_⟩
    rw [mul_smul, hn]
    exact hm

theorem factorOrbitNormalizerBlock_eq_of_mem
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x y : BrauerImagePrimitiveFactor Q hQ B)
    (hxy : y ∈ brauerImageFactorOrbitFinset Q hQ B x) :
    factorOrbitNormalizerBlock Q hQ B x =
      factorOrbitNormalizerBlock Q hQ B y := by
  have hfinset := brauerImageFactorOrbitFinset_eq_of_mem Q hQ B x y hxy
  have hsum : brauerImageFactorOrbitSum Q hQ B x =
      brauerImageFactorOrbitSum Q hQ B y := by
    simp only [brauerImageFactorOrbitSum, hfinset]
  apply blockIdempotent_injective
  rw [← factorOrbitNormalizerCenter_eq_blockIdempotent Q hQ B x,
    ← factorOrbitNormalizerCenter_eq_blockIdempotent Q hQ B y]
  change centralizerToNormalizerGroupAlgebra Q
      (brauerImageFactorOrbitSum Q hQ B x) =
    centralizerToNormalizerGroupAlgebra Q
      (brauerImageFactorOrbitSum Q hQ B y)
  rw [hsum]

theorem mem_brauerImageFactorOrbitFinset_of_factorOrbitNormalizerBlock_eq
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x y : BrauerImagePrimitiveFactor Q hQ B)
    (hblock : factorOrbitNormalizerBlock Q hQ B x =
      factorOrbitNormalizerBlock Q hQ B y) :
    y ∈ brauerImageFactorOrbitFinset Q hQ B x := by
  have hlift : factorOrbitNormalizerCenter Q hQ B x =
      factorOrbitNormalizerCenter Q hQ B y := by
    apply Subtype.ext
    rw [factorOrbitNormalizerCenter_eq_blockIdempotent,
      factorOrbitNormalizerCenter_eq_blockIdempotent, hblock]
  have hsum : brauerImageFactorOrbitSumCenter Q hQ B x =
      brauerImageFactorOrbitSumCenter Q hQ B y := by
    apply Subtype.ext
    calc
      (brauerImageFactorOrbitSumCenter Q hQ B x).1 =
          normalizerSubgroupCentralizerAlgEquiv Q
            (brauerHomomorphismCenter (normalizerSubgroup Q)
              (normalizerSubgroup_isPGroup Q hQ)
              (factorOrbitNormalizerCenter Q hQ B x)).1 :=
        (normalizerSubgroupCentralizerAlgEquiv_brauerHomomorphismCenter_factorOrbitNormalizerCenter
          Q hQ B x).symm
      _ = normalizerSubgroupCentralizerAlgEquiv Q
            (brauerHomomorphismCenter (normalizerSubgroup Q)
              (normalizerSubgroup_isPGroup Q hQ)
              (factorOrbitNormalizerCenter Q hQ B y)).1 := by rw [hlift]
      _ = (brauerImageFactorOrbitSumCenter Q hQ B y).1 :=
        normalizerSubgroupCentralizerAlgEquiv_brauerHomomorphismCenter_factorOrbitNormalizerCenter
          Q hQ B y
  have hyValue : modularCentralCharacter (brauerImagePrimitiveFactorIrrep y)
      (brauerImageFactorOrbitSumCenter Q hQ B x) = 1 := by
    rw [hsum]
    apply (modularCentralCharacter_factorOrbitSum_eq_one_iff
      Q hQ B y (brauerImagePrimitiveFactorIrrep y)).2
    exact ⟨y, self_mem_brauerImageFactorOrbitFinset Q hQ B y,
      brauerImagePrimitiveFactorIrrep_block y⟩
  obtain ⟨z, hzOrbit, hzBlock⟩ :=
    (modularCentralCharacter_factorOrbitSum_eq_one_iff
      Q hQ B x (brauerImagePrimitiveFactorIrrep y)).1 hyValue
  have hzy : z = y := by
    apply brauerImagePrimitiveFactorBlock_injective
    exact hzBlock.symm.trans (brauerImagePrimitiveFactorIrrep_block y)
  rwa [hzy] at hzOrbit

theorem factorOrbitNormalizerBlock_eq_iff_mem
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x y : BrauerImagePrimitiveFactor Q hQ B) :
    factorOrbitNormalizerBlock Q hQ B x =
        factorOrbitNormalizerBlock Q hQ B y ↔
      y ∈ brauerImageFactorOrbitFinset Q hQ B x := by
  exact ⟨mem_brauerImageFactorOrbitFinset_of_factorOrbitNormalizerBlock_eq
    Q hQ B x y, factorOrbitNormalizerBlock_eq_of_mem Q hQ B x y⟩

end

end Submission
