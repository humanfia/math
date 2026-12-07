import Submission.NormalizerBrauerRetraction
import Submission.ConditionalFactorOrbitRecovery

namespace Submission

noncomputable section

theorem idempotent_eq_normalizerInvariantCenterLift_of_brauer_eq
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q)
    (z : ModularGroupAlgebraCenter (Subgroup.centralizer (Q : Set G)))
    (hz : IsNormalizerInvariantCenter Q z)
    (hzIdempotent : IsIdempotentElem z.1)
    (a : ModularGroupAlgebraCenter (Subgroup.normalizer (Q : Set G)))
    (haIdempotent : IsIdempotentElem a.1)
    (hbrauer : normalizerSubgroupCentralizerAlgEquiv Q
        (brauerHomomorphismCenter (normalizerSubgroup Q)
          (normalizerSubgroup_isPGroup Q hQ) a).1 = z.1) :
    a = normalizerInvariantCenterLift Q z hz := by
  have hzCenter : IsIdempotentElem z := by
    apply Subtype.ext
    exact hzIdempotent.eq
  have haCenter : IsIdempotentElem a := by
    apply Subtype.ext
    exact haIdempotent.eq
  have hliftCenter : IsIdempotentElem
      (normalizerInvariantCenterLift Q z hz) := by
    apply Subtype.ext
    change centralizerToNormalizerGroupAlgebra Q z.1 *
        centralizerToNormalizerGroupAlgebra Q z.1 =
      centralizerToNormalizerGroupAlgebra Q z.1
    rw [← map_mul, hzIdempotent.eq]
  apply idempotent_eq_of_brauerHomomorphismCenter_eq_of_normal_isPGroup_two
    (normalizerSubgroup Q) (normalizerSubgroup_isPGroup Q hQ)
    a (normalizerInvariantCenterLift Q z hz) haCenter hliftCenter
  apply Subtype.ext
  apply (normalizerSubgroupCentralizerAlgEquiv Q).injective
  exact hbrauer.trans
    (normalizerSubgroupCentralizerAlgEquiv_brauerHomomorphismCenter_lift
      Q hQ z hz).symm

theorem factorOrbitNormalizerCenter_isIdempotent
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B) :
    IsIdempotentElem (factorOrbitNormalizerCenter Q hQ B x).1 :=
  (brauerImageFactorOrbitSum_isIdempotent Q hQ B x).map
    (centralizerToNormalizerGroupAlgebra Q)

theorem normalizerSubgroupCentralizerAlgEquiv_brauerHomomorphismCenter_factorOrbitNormalizerCenter
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B) :
    normalizerSubgroupCentralizerAlgEquiv Q
        (brauerHomomorphismCenter (normalizerSubgroup Q)
          (normalizerSubgroup_isPGroup Q hQ)
          (factorOrbitNormalizerCenter Q hQ B x)).1 =
      (brauerImageFactorOrbitSumCenter Q hQ B x).1 :=
  normalizerSubgroupCentralizerAlgEquiv_brauerHomomorphismCenter_lift
    Q hQ (brauerImageFactorOrbitSumCenter Q hQ B x)
      (fun n ↦
        normalizerCentralizerGroupAlgebraConjugation_factorOrbitSum
          Q hQ B n x)

theorem idempotent_eq_factorOrbitNormalizerCenter_of_brauer_eq
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (a : ModularGroupAlgebraCenter (Subgroup.normalizer (Q : Set G)))
    (haIdempotent : IsIdempotentElem a.1)
    (hbrauer : normalizerSubgroupCentralizerAlgEquiv Q
        (brauerHomomorphismCenter (normalizerSubgroup Q)
          (normalizerSubgroup_isPGroup Q hQ) a).1 =
      (brauerImageFactorOrbitSumCenter Q hQ B x).1) :
    a = factorOrbitNormalizerCenter Q hQ B x := by
  exact idempotent_eq_normalizerInvariantCenterLift_of_brauer_eq
    Q hQ (brauerImageFactorOrbitSumCenter Q hQ B x)
    (fun n ↦
      normalizerCentralizerGroupAlgebraConjugation_factorOrbitSum
        Q hQ B n x)
    (brauerImageFactorOrbitSum_isIdempotent Q hQ B x)
    a haIdempotent hbrauer

end

end Submission
