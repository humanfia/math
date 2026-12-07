import Submission.NormalizerBrauerCentralRestriction

namespace Submission

noncomputable section

theorem factorOrbitNormalizerCenter_primitive
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B) :
    IsPrimitiveCentralIdempotent (factorOrbitNormalizerCenter Q hQ B x).1 := by
  let orbitCenter := brauerImageFactorOrbitSumCenter Q hQ B x
  let lift := factorOrbitNormalizerCenter Q hQ B x
  have hQnormalizer := normalizerSubgroup_isPGroup Q hQ
  refine ⟨factorOrbitNormalizerCenter_isIdempotent Q hQ B x, ?_, ?_, ?_⟩
  · intro z
    exact (Subalgebra.mem_center_iff.mp lift.2 z).symm
  · intro hliftZero
    have hrestricted := congrArg
      (normalizerCentralizerCoefficientRestriction Q) hliftZero
    have hliftRestriction :
        normalizerCentralizerCoefficientRestriction Q lift.1 = orbitCenter.1 :=
      normalizerCentralizerCoefficientRestriction_lift Q orbitCenter
        (fun n ↦
          normalizerCentralizerGroupAlgebraConjugation_factorOrbitSum
            Q hQ B n x)
    rw [hliftRestriction] at hrestricted
    simp only [normalizerCentralizerCoefficientRestriction,
      MonoidAlgebra.comapDomain_zero] at hrestricted
    exact brauerImageFactorOrbitSum_ne_zero Q hQ B x hrestricted
  · intro f hfIdempotent hfCentral hflift
    let fCenter : ModularGroupAlgebraCenter
        (Subgroup.normalizer (Q : Set G)) :=
      ⟨f, by
        rw [Subalgebra.mem_center_iff]
        intro z
        exact (hfCentral z).symm⟩
    let localBrauer := brauerHomomorphismCenter (normalizerSubgroup Q)
      hQnormalizer fCenter
    let d := normalizerCentralizerCoefficientRestriction Q f
    have hfCenterIdempotent : IsIdempotentElem fCenter := by
      apply Subtype.ext
      exact hfIdempotent.eq
    have htransport : normalizerSubgroupCentralizerAlgEquiv Q localBrauer.1 = d :=
      normalizerSubgroupCentralizerAlgEquiv_brauerHomomorphismCenter_eq_restriction
        Q hQ fCenter
    have hlocalBrauerIdempotent : IsIdempotentElem localBrauer :=
      hfCenterIdempotent.map
        (brauerHomomorphismCenter (normalizerSubgroup Q) hQnormalizer)
    have hlocalBrauerValIdempotent : IsIdempotentElem localBrauer.1 := by
      change localBrauer.1 * localBrauer.1 = localBrauer.1
      exact congrArg Subtype.val hlocalBrauerIdempotent.eq
    have hdIdempotent : IsIdempotentElem d := by
      rw [← htransport]
      exact hlocalBrauerValIdempotent.map
        (normalizerSubgroupCentralizerAlgEquiv Q)
    have hdCentral : ∀ z, d * z = z * d := by
      intro z
      have hcomm := Subalgebra.mem_center_iff.mp localBrauer.2
        ((normalizerSubgroupCentralizerAlgEquiv Q).symm z)
      have hmapped := congrArg
        (normalizerSubgroupCentralizerAlgEquiv Q) hcomm
      simpa only [map_mul,
        (normalizerSubgroupCentralizerAlgEquiv Q).apply_symm_apply,
        htransport] using hmapped.symm
    have hdInvariant : ∀ n : Subgroup.normalizer (Q : Set G),
        normalizerCentralizerGroupAlgebraConjugation Q n d = d := by
      intro n
      exact normalizerCentralizerCoefficientRestriction_invariant_of_central
        Q f hfCentral n
    have hfliftCenter : fCenter * lift = fCenter := by
      apply Subtype.ext
      exact hflift
    have hmapped := congrArg
      (fun a : ModularGroupAlgebraCenter (Subgroup.normalizer (Q : Set G)) ↦
        normalizerSubgroupCentralizerAlgEquiv Q
          (brauerHomomorphismCenter (normalizerSubgroup Q)
            hQnormalizer a).1) hfliftCenter
    have hliftBrauer :=
      normalizerSubgroupCentralizerAlgEquiv_brauerHomomorphismCenter_factorOrbitNormalizerCenter
        Q hQ B x
    have hdSuborbit : d * brauerImageFactorOrbitSum Q hQ B x = d := by
      rw [map_mul] at hmapped
      change normalizerSubgroupCentralizerAlgEquiv Q
          (localBrauer.1 *
            (brauerHomomorphismCenter (normalizerSubgroup Q)
              hQnormalizer lift).1) =
        normalizerSubgroupCentralizerAlgEquiv Q localBrauer.1 at hmapped
      rw [map_mul, htransport, hliftBrauer] at hmapped
      exact hmapped
    rcases normalizerInvariantCentralIdempotent_eq_zero_or_factorOrbitSum
      Q hQ B x d hdIdempotent hdCentral hdInvariant hdSuborbit with
      hdZero | hdOrbit
    · left
      have hbrauerZero : brauerHomomorphismCenter (normalizerSubgroup Q)
          hQnormalizer fCenter = 0 := by
        apply Subtype.ext
        apply (normalizerSubgroupCentralizerAlgEquiv Q).injective
        change normalizerSubgroupCentralizerAlgEquiv Q localBrauer.1 =
          normalizerSubgroupCentralizerAlgEquiv Q 0
        rw [htransport, hdZero, map_zero]
      have hfCenterZero :=
        idempotent_eq_zero_of_brauerHomomorphismCenter_eq_zero_of_normal_isPGroup_two
          (normalizerSubgroup Q) hQnormalizer fCenter
          hfCenterIdempotent hbrauerZero
      exact congrArg Subtype.val hfCenterZero
    · right
      have hbrauerOrbit : normalizerSubgroupCentralizerAlgEquiv Q
          (brauerHomomorphismCenter (normalizerSubgroup Q)
            hQnormalizer fCenter).1 =
          (brauerImageFactorOrbitSumCenter Q hQ B x).1 :=
        htransport.trans hdOrbit
      have hfCenterLift :=
        idempotent_eq_factorOrbitNormalizerCenter_of_brauer_eq
          Q hQ B x fCenter hfIdempotent hbrauerOrbit
      exact congrArg Subtype.val hfCenterLift

end

end Submission
