import Submission.ConditionalFactorOrbitRecovery
import Submission.TwoSubgroupConjugationTraceFixedPoints

namespace Submission

open scoped BigOperators

noncomputable section

attribute [local instance] Fintype.ofFinite

local instance conditionalFactorOrbitRemainderFixedPointsDecidableEq
    {α : Type*} : DecidableEq α := Classical.decEq α

local instance conditionalFactorOrbitRemainderFixedPointsDecidable
    (P : Prop) : Decidable P := Classical.propDecidable P

local instance conditionalFactorOrbitRemainderFixedPointsQuotientFintype
    {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    Fintype (G ⧸ H) := by
  letI : Fintype G := Fintype.ofFinite G
  exact QuotientGroup.fintype H

theorem brauerHomomorphismCenter_val_eq_subgroupGroupAlgebraRestriction
    {G : Type} [Group G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q)
    (z : ModularGroupAlgebraCenter G) :
    (brauerHomomorphismCenter Q hQ z).1 =
      subgroupGroupAlgebraRestriction
        (Subgroup.centralizer (Q : Set G)) z.1 := by
  ext c
  rw [subgroupGroupAlgebraRestriction_coeff]
  change (brauerProjection Q (modularCenterToBrauerFixed Q z)).coeff c =
    z.1.coeff (c : G)
  rw [brauerProjection_coeff]
  rfl

noncomputable def normalizerIdentityFixedCoset
    {G : Type} [Group G] (Q : Subgroup G) :
    MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)) :=
  ⟨((1 : G) : G ⧸ Subgroup.normalizer (Q : Set G)), by
    rw [MulAction.mem_fixedPoints]
    intro q
    change (((q : G) * 1 : G) : G ⧸ Subgroup.normalizer (Q : Set G)) =
      ((1 : G) : G ⧸ Subgroup.normalizer (Q : Set G))
    rw [mul_one]
    apply QuotientGroup.eq.mpr
    simpa using Subgroup.le_normalizer (Q.inv_mem q.property)⟩

noncomputable def nonidentityFixedNormalizerCosets
    {G : Type} [Group G] [Finite G] (Q : Subgroup G) :
    Finset (MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G))) :=
  Finset.univ.erase (normalizerIdentityFixedCoset Q)

@[simp]
theorem mem_nonidentityFixedNormalizerCosets
    {G : Type} [Group G] [Finite G] (Q : Subgroup G)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G))) :
    q ∈ nonidentityFixedNormalizerCosets Q ↔
      q ≠ normalizerIdentityFixedCoset Q := by
  simp [nonidentityFixedNormalizerCosets]

theorem centralizerRestriction_factorOrbitNormalizerTraceTerm_identity
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B) :
    subgroupGroupAlgebraRestriction (Subgroup.centralizer (Q : Set G))
        (subgroupConjugationTraceTerm (Subgroup.normalizer (Q : Set G))
          (factorOrbitNormalizerCenter Q hQ B x)
          (normalizerIdentityFixedCoset Q).1) =
      (brauerImageFactorOrbitSumCenter Q hQ B x).1 := by
  change subgroupGroupAlgebraRestriction (Subgroup.centralizer (Q : Set G))
      (subgroupConjugationTraceTerm (Subgroup.normalizer (Q : Set G))
        (factorOrbitNormalizerCenter Q hQ B x)
        ((1 : G) : G ⧸ Subgroup.normalizer (Q : Set G))) = _
  rw [subgroupConjugationTraceTerm_mk]
  rw [inv_one, ← MonoidAlgebra.one_def]
  simp only [one_mul, mul_one]
  calc
    subgroupGroupAlgebraRestriction (Subgroup.centralizer (Q : Set G))
        (subgroupGroupAlgebraEmbedding (Subgroup.normalizer (Q : Set G))
          (factorOrbitNormalizerCenter Q hQ B x).1) =
      normalizerCentralizerCoefficientRestriction Q
        (factorOrbitNormalizerCenter Q hQ B x).1 := by
          ext c
          rw [subgroupGroupAlgebraRestriction_coeff]
          change (Finsupp.mapDomain
              (Subgroup.normalizer (Q : Set G)).subtype
              (factorOrbitNormalizerCenter Q hQ B x).1.coeff) (c : G) =
            (factorOrbitNormalizerCenter Q hQ B x).1.coeff
              (centralizerToNormalizerMonoidHom Q c)
          rw [show (c : G) =
            ((centralizerToNormalizerMonoidHom Q c :
              Subgroup.normalizer (Q : Set G)) : G) from rfl]
          exact Finsupp.mapDomain_apply_of_injective
            (Subgroup.normalizer (Q : Set G)).subtype_injective
            (factorOrbitNormalizerCenter Q hQ B x).1.coeff
            (centralizerToNormalizerMonoidHom Q c)
    _ = (brauerImageFactorOrbitSumCenter Q hQ B x).1 := by
      exact normalizerCentralizerCoefficientRestriction_lift Q
        (brauerImageFactorOrbitSumCenter Q hQ B x)
        (fun n ↦
          normalizerCentralizerGroupAlgebraConjugation_factorOrbitSum
            Q hQ B n x)

theorem factorOrbitNormalizerTraceFusionRemainder_val_eq_nonidentity_fixed_sum
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B) :
    (factorOrbitNormalizerTraceFusionRemainder Q hQ B x).1 =
      ∑ q ∈ nonidentityFixedNormalizerCosets Q,
        subgroupGroupAlgebraRestriction (Subgroup.centralizer (Q : Set G))
          (subgroupConjugationTraceTerm (Subgroup.normalizer (Q : Set G))
            (factorOrbitNormalizerCenter Q hQ B x) q.1) := by
  let term := fun q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)) ↦
    subgroupGroupAlgebraRestriction (Subgroup.centralizer (Q : Set G))
      (subgroupConjugationTraceTerm (Subgroup.normalizer (Q : Set G))
        (factorOrbitNormalizerCenter Q hQ B x) q.1)
  have htrace :
      subgroupGroupAlgebraRestriction (Subgroup.centralizer (Q : Set G))
          (factorOrbitNormalizerTraceAmbientCenter Q hQ B x).1 =
        ∑ q, term q := by
    change subgroupGroupAlgebraRestriction (Subgroup.centralizer (Q : Set G))
        (subgroupConjugationTrace (Subgroup.normalizer (Q : Set G))
          (factorOrbitNormalizerCenter Q hQ B x)) = _
    rw [centralizerRestriction_subgroupConjugationTrace_eq_fixed_sum
      Q hQ (factorOrbitNormalizerCenter Q hQ B x)]
  have hsplit :
      term (normalizerIdentityFixedCoset Q) +
          ∑ q ∈ nonidentityFixedNormalizerCosets Q, term q =
        ∑ q, term q := by
    exact Finset.add_sum_erase Finset.univ term
      (Finset.mem_univ (normalizerIdentityFixedCoset Q))
  have hidentity :
      term (normalizerIdentityFixedCoset Q) =
        (brauerImageFactorOrbitSumCenter Q hQ B x).1 :=
    centralizerRestriction_factorOrbitNormalizerTraceTerm_identity Q hQ B x
  change
    (brauerHomomorphismCenter Q hQ
      (factorOrbitNormalizerTraceAmbientCenter Q hQ B x)).1 -
        (brauerImageFactorOrbitSumCenter Q hQ B x).1 = _
  rw [brauerHomomorphismCenter_val_eq_subgroupGroupAlgebraRestriction,
    htrace, ← hsplit, hidentity]
  abel

end

end Submission
