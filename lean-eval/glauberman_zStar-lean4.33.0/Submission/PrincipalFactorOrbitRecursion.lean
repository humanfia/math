import Submission.FixedCosetExternalBrauerPrimitiveFactors
import Submission.PretransitiveBrauerImageFactorSum
import Submission.PrincipalBrauerFactorSupport
import Submission.ConditionalFactorOrbitRemainderFixedPoints
import Submission.SubgroupReverseInduction

namespace Submission

open scoped BigOperators

noncomputable section

attribute [local instance] Fintype.ofFinite

local instance principalFactorOrbitRecursionDecidableEq
    {α : Type*} : DecidableEq α := Classical.decEq α

local instance principalFactorOrbitRecursionDecidable
    (P : Prop) : Decidable P := Classical.propDecidable P

theorem modularGroupAlgebraAugmentation_domCongr
    {G H : Type*} [Group G] [Group H]
    (equiv : G ≃* H) (x : MonoidAlgebra BrauerField G) :
    modularGroupAlgebraAugmentation
        ((MonoidAlgebra.domCongr BrauerField BrauerField equiv) x) =
      modularGroupAlgebraAugmentation x := by
  induction x using MonoidAlgebra.induction_on with
  | of g => simp [modularGroupAlgebraAugmentation,
      MonoidAlgebra.domCongr]
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul r x hx => simp only [map_smul, hx]

theorem modularGroupAlgebraAugmentation_normalizerConjugation
    {G : Type} [Group G]
    (Q : Subgroup G) (n : Subgroup.normalizer (Q : Set G))
    (x : MonoidAlgebra BrauerField (Subgroup.centralizer (Q : Set G))) :
    modularGroupAlgebraAugmentation
        (normalizerCentralizerGroupAlgebraConjugation Q n x) =
      modularGroupAlgebraAugmentation x := by
  exact modularGroupAlgebraAugmentation_domCongr
    (normalizerCentralizerConjugation Q n) x

theorem modularGroupAlgebraAugmentation_fixedCosetConjugation
    {G : Type} [Group G]
    (Q : Subgroup G)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (x : MonoidAlgebra BrauerField (Subgroup.centralizer (Q : Set G))) :
    modularGroupAlgebraAugmentation
        (fixedNormalizerCosetCentralizerGroupAlgebraConjugation Q q x) =
      modularGroupAlgebraAugmentation x := by
  exact modularGroupAlgebraAugmentation_domCongr
    (fixedNormalizerCosetCentralizerConjugationEquiv Q q) x

theorem modularGroupAlgebraAugmentation_fixedCosetExternalBrauerHomomorphism
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (x : fixedNormalizerCosetActionFixedGroupAlgebra Q q) :
    modularGroupAlgebraAugmentation
        (fixedNormalizerCosetExternalBrauerHomomorphism Q hQ q x) =
      modularGroupAlgebraAugmentation x.1 := by
  letI := fixedNormalizerCosetConjugateCentralizerAction Q q
  change modularGroupAlgebraAugmentation
      ((MonoidAlgebra.domCongr BrauerField BrauerField
        (fixedNormalizerCosetActionFixedEquivTraceSupportCentralizer Q q))
      ((@actionBrauerHomomorphism Q
        (Subgroup.centralizer
          (fixedNormalizerCosetConjugateSubgroup Q q : Set G))
        inferInstance inferInstance inferInstance
        (fixedNormalizerCosetConjugateCentralizerAction Q q) hQ) x)) =
      modularGroupAlgebraAugmentation x.1
  rw [modularGroupAlgebraAugmentation_domCongr,
    modularGroupAlgebraAugmentation_eq_coeff_sum,
    modularGroupAlgebraAugmentation_eq_coeff_sum]
  exact actionBrauerProjection_coeff_sum Q
    (Subgroup.centralizer
      (fixedNormalizerCosetConjugateSubgroup Q q : Set G)) hQ x

theorem blockIdempotent_augmentation_eq_zero_of_ne_principal
    {G : Type} [Group G] [Finite G]
    (B : BrauerBlock G) (hB : B ≠ principalBlock G) :
    modularGroupAlgebraAugmentation (blockIdempotent B) = 0 := by
  have hproduct := blockIdempotent_mul_eq_zero_of_ne hB
  have hmapped := congrArg modularGroupAlgebraAugmentation hproduct
  rw [map_mul, principalBlock_augmentation_eq_one, mul_one, map_zero] at hmapped
  exact hmapped

theorem block_eq_principal_of_idempotent_augmentation_eq_one
    {G : Type} [Group G] [Finite G]
    (B : BrauerBlock G)
    (hB : modularGroupAlgebraAugmentation (blockIdempotent B) = 1) :
    B = principalBlock G := by
  by_contra hne
  rw [blockIdempotent_augmentation_eq_zero_of_ne_principal B hne] at hB
  exact zero_ne_one hB

theorem principalBlock_local_brauerPair_of_isPGroup
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) :
    IsBrauerPair Q
      (principalBlock (Subgroup.centralizer (Q : Set G)))
      (principalBlock G) := by
  refine ⟨hQ, ?_⟩
  intro hzero
  have hmapped := congrArg modularGroupAlgebraAugmentation hzero
  rw [map_mul, principalBlock_brauerImage_augmentation_eq_one,
    principalBlock_augmentation_eq_one, one_mul, map_zero] at hmapped
  exact one_ne_zero hmapped

def PrincipalBrauerFactorOrbitPretransitiveAt
    {G : Type} [Group G] [Finite G] (Q : Subgroup G) : Prop :=
  ∀ hQ : IsPGroup 2 Q,
    MulAction.IsPretransitive
      (Subgroup.normalizer (Q : Set G))
      (BrauerImagePrimitiveFactor Q hQ (principalBlock G))

noncomputable def principalBrauerImagePrimitiveFactor
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) :
    BrauerImagePrimitiveFactor Q hQ (principalBlock G) :=
  brauerPairPrimitiveFactor Q hQ (principalBlock G)
    (principalBlock (Subgroup.centralizer (Q : Set G)))
    (principalBlock_local_brauerPair_of_isPGroup Q hQ)

theorem principalBrauerImagePrimitiveFactor_block
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) :
    brauerImagePrimitiveFactorBlock
        (principalBrauerImagePrimitiveFactor Q hQ) =
      principalBlock (Subgroup.centralizer (Q : Set G)) := by
  apply blockIdempotent_injective
  rw [← brauerImagePrimitiveFactor_eq_blockIdempotent]
  rfl

theorem brauerImagePrimitiveFactorBlock_eq_principal_of_pretransitive
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q)
    (hpretransitive : MulAction.IsPretransitive
      (Subgroup.normalizer (Q : Set G))
      (BrauerImagePrimitiveFactor Q hQ (principalBlock G)))
    (x : BrauerImagePrimitiveFactor Q hQ (principalBlock G)) :
    brauerImagePrimitiveFactorBlock x =
      principalBlock (Subgroup.centralizer (Q : Set G)) := by
  let principalFactor := principalBrauerImagePrimitiveFactor Q hQ
  obtain ⟨n, hn⟩ := hpretransitive.exists_smul_eq x principalFactor
  have hnValue := congrArg Subtype.val hn
  have hnValue' : normalizerCentralizerGroupAlgebraConjugation Q n x.1 =
      principalFactor.1 := hnValue
  have haugmentation : modularGroupAlgebraAugmentation x.1 = 1 := by
    calc
      modularGroupAlgebraAugmentation x.1 =
          modularGroupAlgebraAugmentation
            (normalizerCentralizerGroupAlgebraConjugation Q n x.1) :=
        (modularGroupAlgebraAugmentation_normalizerConjugation Q n x.1).symm
      _ = modularGroupAlgebraAugmentation principalFactor.1 := by rw [hnValue']
      _ = 1 := principalBlock_augmentation_eq_one _
  apply block_eq_principal_of_idempotent_augmentation_eq_one
  rw [← brauerImagePrimitiveFactor_eq_blockIdempotent x]
  exact haugmentation

theorem brauerImageFactorOrbitSum_augmentation_eq_zero_of_nonprincipal
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q)
    (x : BrauerImagePrimitiveFactor Q hQ (principalBlock G))
    (hx : brauerImagePrimitiveFactorBlock x ≠
      principalBlock (Subgroup.centralizer (Q : Set G))) :
    modularGroupAlgebraAugmentation
        (brauerImageFactorOrbitSum Q hQ (principalBlock G) x) = 0 := by
  rw [brauerImageFactorOrbitSum, map_sum]
  apply Finset.sum_eq_zero
  intro y hy
  rw [mem_brauerImageFactorOrbitFinset] at hy
  obtain ⟨n, hn⟩ := hy
  have hnValue : y.1 =
      normalizerCentralizerGroupAlgebraConjugation Q n x.1 := by
    exact congrArg Subtype.val hn.symm
  exact
    (congrArg modularGroupAlgebraAugmentation hnValue).trans (by
      rw [modularGroupAlgebraAugmentation_normalizerConjugation]
      rw [brauerImagePrimitiveFactor_eq_blockIdempotent x]
      exact blockIdempotent_augmentation_eq_zero_of_ne_principal _ hx)

theorem factorOrbitLargerCentralizerTraceTerm_ne_zero_imp_source_principal
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q)
    (x : BrauerImagePrimitiveFactor Q hQ (principalBlock G))
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (hpretransitive : PrincipalBrauerFactorOrbitPretransitiveAt
      (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (hne : factorOrbitLargerCentralizerTraceTerm
      Q hQ (principalBlock G) x q ≠ 0) :
    brauerImagePrimitiveFactorBlock x =
      principalBlock (Subgroup.centralizer (Q : Set G)) := by
  let S := fixedNormalizerCosetTraceSupportTwoSubgroup Q q
  let term := factorOrbitLargerCentralizerTraceTerm
    Q hQ (principalBlock G) x q
  obtain ⟨y, hyTerm⟩ := exists_largerTraceTerm_brauerImagePrimitiveFactor
    Q hQ (principalBlock G) x q hS hne
  have hyPrincipal : brauerImagePrimitiveFactorBlock y =
      principalBlock (Subgroup.centralizer (S : Set G)) :=
    brauerImagePrimitiveFactorBlock_eq_principal_of_pretransitive
      S hS (hpretransitive hS) y
  have hyAugmentation : modularGroupAlgebraAugmentation y.1 = 1 := by
    rw [brauerImagePrimitiveFactor_eq_blockIdempotent y, hyPrincipal]
    exact principalBlock_augmentation_eq_one _
  have htermAugmentation : modularGroupAlgebraAugmentation term = 1 := by
    have hmapped := congrArg modularGroupAlgebraAugmentation hyTerm
    rw [map_mul, hyAugmentation, one_mul] at hmapped
    simpa only [term] using hmapped
  have hconjugatedAugmentation : modularGroupAlgebraAugmentation
      (fixedNormalizerCosetConjugatedFactorOrbitSum
        Q hQ (principalBlock G) x q) = 1 := by
    have hext := modularGroupAlgebraAugmentation_fixedCosetExternalBrauerHomomorphism
      Q hQ q (fixedNormalizerCosetConjugatedFactorOrbitFixed
        Q hQ (principalBlock G) x q)
    rw [fixedNormalizerCosetExternalBrauerHomomorphism_conjugatedFactorOrbitFixed]
      at hext
    exact hext.symm.trans htermAugmentation
  have horbitAugmentation : modularGroupAlgebraAugmentation
      (brauerImageFactorOrbitSum Q hQ (principalBlock G) x) = 1 := by
    exact (modularGroupAlgebraAugmentation_fixedCosetConjugation Q q _).symm.trans
      hconjugatedAugmentation
  by_contra hx
  rw [brauerImageFactorOrbitSum_augmentation_eq_zero_of_nonprincipal
    Q hQ x hx] at horbitAugmentation
  exact zero_ne_one horbitAugmentation

theorem factorOrbitNormalizerTraceFusionRemainder_eq_zero_of_nonprincipal
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q)
    (x : BrauerImagePrimitiveFactor Q hQ (principalBlock G))
    (hsuper : ∀ S : Subgroup G, Q < S →
      PrincipalBrauerFactorOrbitPretransitiveAt S)
    (hx : brauerImagePrimitiveFactorBlock x ≠
      principalBlock (Subgroup.centralizer (Q : Set G))) :
    factorOrbitNormalizerTraceFusionRemainder
      Q hQ (principalBlock G) x = 0 := by
  apply Subtype.ext
  rw [factorOrbitNormalizerTraceFusionRemainder_val_eq_nonidentity_fixed_sum]
  apply Finset.sum_eq_zero
  intro q hq
  change factorOrbitRestrictedTraceTerm Q hQ (principalBlock G) x q = 0
  have hstrict := nonidentityFixedNormalizerCoset_strict_traceSupportTwoSubgroup
    Q hQ q hq
  have hterm : factorOrbitLargerCentralizerTraceTerm
      Q hQ (principalBlock G) x q = 0 := by
    by_contra hne
    exact hx (factorOrbitLargerCentralizerTraceTerm_ne_zero_imp_source_principal
      Q hQ x q hstrict.2 (hsuper _ hstrict.1) hne)
  have hmapped := traceSupportCentralizerToCentralizerGroupAlgebra_largerTraceTerm
    Q hQ (principalBlock G) x q
  rw [hterm, map_zero] at hmapped
  exact hmapped.symm

theorem principalBrauerFactorOrbitPretransitiveAt_of_strictSupergroups
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G)
    (hsuper : ∀ S : Subgroup G, Q < S →
      PrincipalBrauerFactorOrbitPretransitiveAt S) :
    PrincipalBrauerFactorOrbitPretransitiveAt Q := by
  intro hQ
  let principalFactor := principalBrauerImagePrimitiveFactor Q hQ
  have allPrincipal (x : BrauerImagePrimitiveFactor
      Q hQ (principalBlock G)) : brauerImagePrimitiveFactorBlock x =
      principalBlock (Subgroup.centralizer (Q : Set G)) := by
    by_contra hx
    have hremainder := factorOrbitNormalizerTraceFusionRemainder_eq_zero_of_nonprincipal
      Q hQ x hsuper hx
    let ambient := factorOrbitNormalizerTraceAmbientCenter
      Q hQ (principalBlock G) x
    let localCenter := brauerImageFactorOrbitSumCenter
      Q hQ (principalBlock G) x
    have hdecomposition : brauerHomomorphismCenter Q hQ ambient =
        localCenter + factorOrbitNormalizerTraceFusionRemainder
          Q hQ (principalBlock G) x :=
      brauerHomomorphismCenter_factorOrbitNormalizerTrace_eq_add_remainder
        Q hQ (principalBlock G) x
    have htotal :
        modularCentralCharacter (brauerImagePrimitiveFactorIrrep x)
            (brauerHomomorphismCenter Q hQ ambient) =
          modularCentralCharacter
            (brauerImagePrimitiveFactorIrrep principalFactor)
            (brauerHomomorphismCenter Q hQ ambient) := by
      change inducedModularCentralCharacter Q hQ
          (brauerImagePrimitiveFactorIrrep x) ambient =
        inducedModularCentralCharacter Q hQ
          (brauerImagePrimitiveFactorIrrep principalFactor) ambient
      exact DFunLike.congr_fun
        (inducedModularCentralCharacter_factor_eq
          Q hQ (principalBlock G) x principalFactor) ambient
    rw [hdecomposition, map_add, map_add, hremainder] at htotal
    simp only [map_zero, add_zero] at htotal
    have hxValue : modularCentralCharacter
        (brauerImagePrimitiveFactorIrrep x) localCenter = 1 := by
      apply (modularCentralCharacter_factorOrbitSum_eq_one_iff
        Q hQ (principalBlock G) x
        (brauerImagePrimitiveFactorIrrep x)).2
      exact ⟨x, self_mem_brauerImageFactorOrbitFinset
        Q hQ (principalBlock G) x,
        brauerImagePrimitiveFactorIrrep_block x⟩
    have hpValue : modularCentralCharacter
        (brauerImagePrimitiveFactorIrrep principalFactor) localCenter = 0 := by
      by_contra hp
      have hpOne : modularCentralCharacter
          (brauerImagePrimitiveFactorIrrep principalFactor) localCenter = 1 := by
        have hlocalIdempotent : IsIdempotentElem localCenter := by
          apply Subtype.ext
          exact (brauerImageFactorOrbitSum_isIdempotent
            Q hQ (principalBlock G) x).eq
        have hvalueIdempotent : IsIdempotentElem
            (modularCentralCharacter
              (brauerImagePrimitiveFactorIrrep principalFactor) localCenter) := by
          exact hlocalIdempotent.map
            (modularCentralCharacter
              (brauerImagePrimitiveFactorIrrep principalFactor))
        rcases IsIdempotentElem.iff_eq_zero_or_one.mp
          hvalueIdempotent with hzero | hone
        · exact (hp hzero).elim
        · exact hone
      obtain ⟨z, hzOrbit, hzBlock⟩ :=
        (modularCentralCharacter_factorOrbitSum_eq_one_iff
          Q hQ (principalBlock G) x
          (brauerImagePrimitiveFactorIrrep principalFactor)).1 hpOne
      have hzPrincipal : brauerImagePrimitiveFactorBlock z =
          principalBlock (Subgroup.centralizer (Q : Set G)) :=
        hzBlock.symm.trans (brauerImagePrimitiveFactorIrrep_block principalFactor)
          |>.trans (principalBrauerImagePrimitiveFactor_block Q hQ)
      rw [mem_brauerImageFactorOrbitFinset] at hzOrbit
      obtain ⟨n, hn⟩ := hzOrbit
      have hzAug : modularGroupAlgebraAugmentation z.1 = 0 := by
        have hnValue : z.1 =
            normalizerCentralizerGroupAlgebraConjugation Q n x.1 :=
          congrArg Subtype.val hn.symm
        rw [hnValue, modularGroupAlgebraAugmentation_normalizerConjugation,
          brauerImagePrimitiveFactor_eq_blockIdempotent x]
        exact blockIdempotent_augmentation_eq_zero_of_ne_principal _ hx
      rw [brauerImagePrimitiveFactor_eq_blockIdempotent z, hzPrincipal,
        principalBlock_augmentation_eq_one] at hzAug
      exact one_ne_zero hzAug
    rw [hxValue, hpValue] at htotal
    exact one_ne_zero htotal
  refine ⟨?_⟩
  intro x y
  have hxPrincipal := allPrincipal x
  have hyPrincipal := allPrincipal y
  have hxy : x = y :=
    brauerImagePrimitiveFactorBlock_injective
      (hxPrincipal.trans hyPrincipal.symm)
  exact ⟨1, (one_smul _ x).trans hxy⟩

theorem principalBrauerFactorOrbitPretransitive
    {G : Type} [Group G] [Finite G] :
    ∀ Q : Subgroup G, PrincipalBrauerFactorOrbitPretransitiveAt Q := by
  intro Q
  apply subgroup_strictSupergroup_induction
    PrincipalBrauerFactorOrbitPretransitiveAt
  intro R hsuper
  exact principalBrauerFactorOrbitPretransitiveAt_of_strictSupergroups R hsuper

end

end Submission
