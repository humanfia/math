import Submission.FixedCosetExternalBrauerImage
import Submission.BrauerImageFactorAlgebra

namespace Submission

noncomputable section

noncomputable def fixedNormalizerCosetConjugatedBrauerImage
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G))) :
    MonoidAlgebra BrauerField
      (Subgroup.centralizer
        (fixedNormalizerCosetConjugateSubgroup Q q : Set G)) :=
  fixedNormalizerCosetCentralizerGroupAlgebraConjugation Q q
    (brauerHomomorphism Q hQ (blockIdempotentFixed Q B))

theorem fixedNormalizerCosetConjugatedBrauerImage_action
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G))) (p : Q) :
    letI := fixedNormalizerCosetConjugateCentralizerAction Q q
    actionGroupAlgebraAutomorphism Q
        (Subgroup.centralizer
          (fixedNormalizerCosetConjugateSubgroup Q q : Set G)) p
        (fixedNormalizerCosetConjugatedBrauerImage Q hQ B q) =
      fixedNormalizerCosetConjugatedBrauerImage Q hQ B q := by
  letI := fixedNormalizerCosetConjugateCentralizerAction Q q
  let n := fixedNormalizerCosetInverseConjugateNormalizer Q q p
  have hinvariant :=
    normalizerCentralizerGroupAlgebraConjugation_brauerImage Q hQ n B
  have htransport :
      (fixedNormalizerCosetCentralizerGroupAlgebraConjugation Q q).symm
          (actionGroupAlgebraAutomorphism Q
            (Subgroup.centralizer
              (fixedNormalizerCosetConjugateSubgroup Q q : Set G)) p
            (fixedNormalizerCosetConjugatedBrauerImage Q hQ B q)) =
        normalizerCentralizerGroupAlgebraConjugation Q n
          (brauerHomomorphism Q hQ (blockIdempotentFixed Q B)) := by
    change (fixedNormalizerCosetCentralizerGroupAlgebraConjugation Q q).symm
        (actionGroupAlgebraAutomorphism Q
          (Subgroup.centralizer
            (fixedNormalizerCosetConjugateSubgroup Q q : Set G)) p
          (fixedNormalizerCosetCentralizerGroupAlgebraConjugation Q q
            (brauerHomomorphism Q hQ (blockIdempotentFixed Q B)))) =
      normalizerCentralizerGroupAlgebraConjugation Q n
        (brauerHomomorphism Q hQ (blockIdempotentFixed Q B))
    induction brauerHomomorphism Q hQ (blockIdempotentFixed Q B) using
        MonoidAlgebra.induction_on with
    | of c =>
        simp [fixedNormalizerCosetCentralizerGroupAlgebraConjugation,
          actionGroupAlgebraAutomorphism,
          normalizerCentralizerGroupAlgebraConjugation,
          MonoidAlgebra.domCongr_single]
        congr 1
        apply Subtype.ext
        change (fixedNormalizerCosetRepresentative Q q)⁻¹ *
            ((p : G) *
              (fixedNormalizerCosetRepresentative Q q * (c : G) *
                (fixedNormalizerCosetRepresentative Q q)⁻¹) * (p : G)⁻¹) *
            fixedNormalizerCosetRepresentative Q q =
          ((fixedNormalizerCosetRepresentative Q q)⁻¹ * (p : G) *
              fixedNormalizerCosetRepresentative Q q) * (c : G) *
            ((fixedNormalizerCosetRepresentative Q q)⁻¹ * (p : G) *
              fixedNormalizerCosetRepresentative Q q)⁻¹
        group
    | add a b ha hb => simp only [map_add, ha, hb]
    | smul r a ha => simp only [map_smul, ha]
  apply (fixedNormalizerCosetCentralizerGroupAlgebraConjugation Q q).symm.injective
  rw [htransport, hinvariant]
  exact (fixedNormalizerCosetCentralizerGroupAlgebraConjugation Q q).symm_apply_apply _ |>.symm

noncomputable def fixedNormalizerCosetConjugatedBrauerImageFixed
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G))) :
    fixedNormalizerCosetActionFixedGroupAlgebra Q q :=
  ⟨fixedNormalizerCosetConjugatedBrauerImage Q hQ B q, by
    change fixedNormalizerCosetConjugatedBrauerImage Q hQ B q ∈
      @actionFixedGroupAlgebra Q
        (Subgroup.centralizer
          (fixedNormalizerCosetConjugateSubgroup Q q : Set G))
        inferInstance inferInstance
        (fixedNormalizerCosetConjugateCentralizerAction Q q)
    rw [mem_actionFixedGroupAlgebra]
    intro p
    exact fixedNormalizerCosetConjugatedBrauerImage_action Q hQ B q p⟩

theorem fixedNormalizerCosetExternalBrauerHomomorphism_conjugatedBrauerImageFixed
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q)) :
    fixedNormalizerCosetExternalBrauerHomomorphism Q hQ q
        (fixedNormalizerCosetConjugatedBrauerImageFixed Q hQ B q) =
      brauerHomomorphism (fixedNormalizerCosetTraceSupportTwoSubgroup Q q) hS
        (blockIdempotentFixed
          (fixedNormalizerCosetTraceSupportTwoSubgroup Q q) B) := by
  letI := fixedNormalizerCosetConjugateCentralizerAction Q q
  ext c
  change ((MonoidAlgebra.domCongr BrauerField BrauerField
      (fixedNormalizerCosetActionFixedEquivTraceSupportCentralizer Q q))
      ((@actionBrauerHomomorphism Q
        (Subgroup.centralizer
          (fixedNormalizerCosetConjugateSubgroup Q q : Set G))
        inferInstance inferInstance inferInstance
        (fixedNormalizerCosetConjugateCentralizerAction Q q) hQ)
        (fixedNormalizerCosetConjugatedBrauerImageFixed Q hQ B q))).coeff c = _
  rw [MonoidAlgebra.coeff_domCongr]
  change (actionBrauerProjection Q
      (Subgroup.centralizer
        (fixedNormalizerCosetConjugateSubgroup Q q : Set G))
      (fixedNormalizerCosetConjugatedBrauerImageFixed Q hQ B q)).coeff
        ((fixedNormalizerCosetActionFixedEquivTraceSupportCentralizer Q q).symm c) = _
  rw [actionBrauerProjection_coeff]
  dsimp only [fixedNormalizerCosetConjugatedBrauerImageFixed,
    fixedNormalizerCosetConjugatedBrauerImage,
    fixedNormalizerCosetCentralizerGroupAlgebraConjugation]
  rw [MonoidAlgebra.coeff_domCongr]
  change (brauerProjection Q (blockIdempotentFixed Q B)).coeff
      ((fixedNormalizerCosetCentralizerConjugationEquiv Q q).symm
        ((fixedNormalizerCosetActionFixedEquivTraceSupportCentralizer Q q).symm c).1) =
    (brauerProjection (fixedNormalizerCosetTraceSupportTwoSubgroup Q q)
      (blockIdempotentFixed
        (fixedNormalizerCosetTraceSupportTwoSubgroup Q q) B)).coeff c
  rw [brauerProjection_coeff, brauerProjection_coeff]
  have hglobal := congrArg
    (fun z : MonoidAlgebra BrauerField G ↦ z.coeff (c : G))
    (groupAlgebraConjugation_blockIdempotent
      (fixedNormalizerCosetRepresentative Q q) B)
  change (blockIdempotent B).coeff
      ((fixedNormalizerCosetRepresentative Q q)⁻¹ * (c : G) *
        fixedNormalizerCosetRepresentative Q q) =
    (blockIdempotent B).coeff (c : G)
  simpa [groupAlgebraConjugation, MulAut.conj_apply,
    blockIdempotentFixed] using hglobal

theorem brauerImage_mul_factorOrbitLargerCentralizerTraceTerm
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q)) :
    brauerHomomorphism (fixedNormalizerCosetTraceSupportTwoSubgroup Q q) hS
          (blockIdempotentFixed
            (fixedNormalizerCosetTraceSupportTwoSubgroup Q q) B) *
        factorOrbitLargerCentralizerTraceTerm Q hQ B x q =
      factorOrbitLargerCentralizerTraceTerm Q hQ B x q := by
  let blockSource := fixedNormalizerCosetConjugatedBrauerImageFixed Q hQ B q
  let factorSource :=
    fixedNormalizerCosetConjugatedFactorOrbitFixed Q hQ B x q
  have hsource : blockSource * factorSource = factorSource := by
    apply Subtype.ext
    change fixedNormalizerCosetConjugatedBrauerImage Q hQ B q *
        fixedNormalizerCosetConjugatedFactorOrbitSum Q hQ B x q =
      fixedNormalizerCosetConjugatedFactorOrbitSum Q hQ B x q
    rw [fixedNormalizerCosetConjugatedBrauerImage,
      fixedNormalizerCosetConjugatedFactorOrbitSum, ← map_mul,
      brauerImage_mul_factorOrbitSum]
  have hmapped := congrArg
    (fixedNormalizerCosetExternalBrauerHomomorphism Q hQ q) hsource
  rw [map_mul,
    fixedNormalizerCosetExternalBrauerHomomorphism_conjugatedBrauerImageFixed
      Q hQ B q hS,
    fixedNormalizerCosetExternalBrauerHomomorphism_conjugatedFactorOrbitFixed]
    at hmapped
  exact hmapped

end

end Submission
