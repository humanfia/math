import Submission.BrauerImageFactorOrbitInvariant
import Submission.BrauerImageFactorCentralCharacter
import Submission.ModularCentralCharacterUniqueness
import Submission.NormalizerInvariantCenterLift
import Submission.SubgroupConjugationTrace

namespace Submission

noncomputable section

noncomputable def factorOrbitNormalizerCenter
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B) :
    ModularGroupAlgebraCenter (Subgroup.normalizer (Q : Set G)) :=
  normalizerInvariantCenterLift Q
    (brauerImageFactorOrbitSumCenter Q hQ B x)
    (fun n ↦
      normalizerCentralizerGroupAlgebraConjugation_factorOrbitSum
        Q hQ B n x)

noncomputable def factorOrbitNormalizerTraceAmbientCenter
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B) :
    ModularGroupAlgebraCenter G :=
  subgroupConjugationTraceCenter (Subgroup.normalizer (Q : Set G))
    (factorOrbitNormalizerCenter Q hQ B x)

noncomputable def factorOrbitNormalizerTraceFusionRemainder
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B) :
    ModularGroupAlgebraCenter (Subgroup.centralizer (Q : Set G)) :=
  brauerHomomorphismCenter Q hQ
      (factorOrbitNormalizerTraceAmbientCenter Q hQ B x) -
    brauerImageFactorOrbitSumCenter Q hQ B x

theorem brauerHomomorphismCenter_factorOrbitNormalizerTrace_eq_add_remainder
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B) :
    brauerHomomorphismCenter Q hQ
        (factorOrbitNormalizerTraceAmbientCenter Q hQ B x) =
      brauerImageFactorOrbitSumCenter Q hQ B x +
        factorOrbitNormalizerTraceFusionRemainder Q hQ B x := by
  rw [factorOrbitNormalizerTraceFusionRemainder]
  abel

theorem brauerImagePrimitiveFactor_isPretransitive_of_remainder_character_eq
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (hremainder : ∀ x y : BrauerImagePrimitiveFactor Q hQ B,
      modularCentralCharacter (brauerImagePrimitiveFactorIrrep x)
          (factorOrbitNormalizerTraceFusionRemainder Q hQ B x) =
        modularCentralCharacter (brauerImagePrimitiveFactorIrrep y)
          (factorOrbitNormalizerTraceFusionRemainder Q hQ B x)) :
    MulAction.IsPretransitive
      (Subgroup.normalizer (Q : Set G))
      (BrauerImagePrimitiveFactor Q hQ B) := by
  refine ⟨?_⟩
  intro x y
  let ambient := factorOrbitNormalizerTraceAmbientCenter Q hQ B x
  let localCenter := brauerImageFactorOrbitSumCenter Q hQ B x
  let remainder := factorOrbitNormalizerTraceFusionRemainder Q hQ B x
  have hdecomposition : brauerHomomorphismCenter Q hQ ambient =
      localCenter + remainder :=
    brauerHomomorphismCenter_factorOrbitNormalizerTrace_eq_add_remainder
      Q hQ B x
  have htotal :
      modularCentralCharacter (brauerImagePrimitiveFactorIrrep x)
          (brauerHomomorphismCenter Q hQ ambient) =
        modularCentralCharacter (brauerImagePrimitiveFactorIrrep y)
          (brauerHomomorphismCenter Q hQ ambient) := by
    change inducedModularCentralCharacter Q hQ
        (brauerImagePrimitiveFactorIrrep x) ambient =
      inducedModularCentralCharacter Q hQ
        (brauerImagePrimitiveFactorIrrep y) ambient
    exact DFunLike.congr_fun
      (inducedModularCentralCharacter_factor_eq Q hQ B x y) ambient
  rw [hdecomposition, map_add, map_add] at htotal
  have hxLocal :
      modularCentralCharacter (brauerImagePrimitiveFactorIrrep x) localCenter = 1 := by
    apply (modularCentralCharacter_factorOrbitSum_eq_one_iff
      Q hQ B x (brauerImagePrimitiveFactorIrrep x)).2
    exact ⟨x, self_mem_brauerImageFactorOrbitFinset Q hQ B x,
      brauerImagePrimitiveFactorIrrep_block x⟩
  have hyLocal :
      modularCentralCharacter (brauerImagePrimitiveFactorIrrep y) localCenter = 1 := by
    have htotal' := htotal
    rw [hxLocal, hremainder x y] at htotal'
    exact (add_right_cancel htotal').symm
  obtain ⟨z, hzOrbit, hzBlock⟩ :=
    (modularCentralCharacter_factorOrbitSum_eq_one_iff
      Q hQ B x (brauerImagePrimitiveFactorIrrep y)).1 hyLocal
  have hzy : z = y := by
    apply brauerImagePrimitiveFactorBlock_injective
    exact hzBlock.symm.trans (brauerImagePrimitiveFactorIrrep_block y)
  rw [mem_brauerImageFactorOrbitFinset] at hzOrbit
  obtain ⟨n, hn⟩ := hzOrbit
  exact ⟨n, hn.trans hzy⟩

end

end Submission
