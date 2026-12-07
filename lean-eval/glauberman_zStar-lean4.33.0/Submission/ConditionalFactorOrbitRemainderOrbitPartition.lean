import Submission.ConditionalFactorOrbitRemainderOrbitCenter

namespace Submission

open scoped BigOperators

noncomputable section

attribute [local instance] Fintype.ofFinite

local instance conditionalFactorOrbitRemainderOrbitPartitionDecidableEq
    {α : Type*} : DecidableEq α := Classical.decEq α

local instance conditionalFactorOrbitRemainderOrbitPartitionDecidable
    (P : Prop) : Decidable P := Classical.propDecidable P

abbrev fixedNormalizerCosetOrbitQuotient
    {G : Type} [Group G] (Q : Subgroup G) :=
  MulAction.orbitRel.Quotient (Subgroup.centralizer (Q : Set G))
    (MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))

noncomputable def nonidentityFixedNormalizerCosetOrbits
    {G : Type} [Group G] [Finite G] (Q : Subgroup G) :
    Finset (fixedNormalizerCosetOrbitQuotient Q) :=
  Finset.univ.erase (Quotient.mk'' (normalizerIdentityFixedCoset Q))

theorem fixedNormalizerCoset_orbitRel_identity_iff
    {G : Type} [Group G] [Finite G] (Q : Subgroup G)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G))) :
    (Quotient.mk'' q : fixedNormalizerCosetOrbitQuotient Q) =
        Quotient.mk'' (normalizerIdentityFixedCoset Q) ↔
      q = normalizerIdentityFixedCoset Q := by
  constructor
  · intro hq
    have horbit : q ∈ MulAction.orbit
        (Subgroup.centralizer (Q : Set G))
        (normalizerIdentityFixedCoset Q) :=
      MulAction.orbitRel_apply.mp (Quotient.exact' hq)
    obtain ⟨c, hc⟩ := MulAction.mem_orbit_iff.mp horbit
    rw [centralizer_smul_normalizerIdentityFixedCoset] at hc
    exact hc.symm
  · rintro rfl
    rfl

@[simp]
theorem quotient_mk_mem_nonidentityFixedNormalizerCosetOrbits
    {G : Type} [Group G] [Finite G] (Q : Subgroup G)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G))) :
    (Quotient.mk'' q : fixedNormalizerCosetOrbitQuotient Q) ∈
        nonidentityFixedNormalizerCosetOrbits Q ↔
      q ∈ nonidentityFixedNormalizerCosets Q := by
  simp only [nonidentityFixedNormalizerCosetOrbits, Finset.mem_erase,
    Finset.mem_univ, and_true, mem_nonidentityFixedNormalizerCosets]
  exact not_congr (fixedNormalizerCoset_orbitRel_identity_iff Q q)

noncomputable def fixedNormalizerCosetOrbitEquivQuotientFiber
    {G : Type} [Group G] [Finite G] (Q : Subgroup G)
    (o : fixedNormalizerCosetOrbitQuotient Q) :
    MulAction.orbit (Subgroup.centralizer (Q : Set G))
        (Quotient.out o) ≃
      {q : MulAction.fixedPoints Q
        (G ⧸ Subgroup.normalizer (Q : Set G)) //
          Quotient.mk'' q = o} :=
  Equiv.setCongr <| by
    calc
      MulAction.orbit (Subgroup.centralizer (Q : Set G))
          (Quotient.out o) = o.orbit :=
        (MulAction.orbitRel.Quotient.orbit_eq_orbit_out o
          Quotient.out_eq').symm
      _ = {q | Quotient.mk'' q = o} :=
        Set.ext fun q ↦ MulAction.orbitRel.Quotient.mem_orbit

theorem factorOrbitRestrictedTraceTerm_quotientFiber_sum
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (o : fixedNormalizerCosetOrbitQuotient Q)
    (ho : o ∈ nonidentityFixedNormalizerCosetOrbits Q) :
    ∑ q ∈ nonidentityFixedNormalizerCosets Q with
        (Quotient.mk'' q : fixedNormalizerCosetOrbitQuotient Q) = o,
        factorOrbitRestrictedTraceTerm Q hQ B x q =
      factorOrbitCentralizerOrbitTrace Q hQ B x (Quotient.out o) := by
  letI : Fintype (MulAction.orbit (Subgroup.centralizer (Q : Set G))
      (Quotient.out o)) := Fintype.ofFinite _
  let term := fun q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)) ↦
    factorOrbitRestrictedTraceTerm Q hQ B x q
  have hoIdentity : o ≠
      (Quotient.mk'' (normalizerIdentityFixedCoset Q) :
        fixedNormalizerCosetOrbitQuotient Q) := by
    simpa [nonidentityFixedNormalizerCosetOrbits] using ho
  have hfiber :
      (∑ q ∈ nonidentityFixedNormalizerCosets Q with
          (Quotient.mk'' q : fixedNormalizerCosetOrbitQuotient Q) = o,
          term q) =
        ∑ q : {q : MulAction.fixedPoints Q
          (G ⧸ Subgroup.normalizer (Q : Set G)) //
            Quotient.mk'' q = o}, term q.1 := by
    apply Finset.sum_subtype
    intro q
    rw [Finset.mem_filter]
    constructor
    · exact fun hq ↦ hq.2
    · intro hq
      refine ⟨?_, hq⟩
      rw [mem_nonidentityFixedNormalizerCosets]
      intro hqIdentity
      subst q
      exact hoIdentity hq.symm
  rw [hfiber, factorOrbitCentralizerOrbitTrace]
  exact (Fintype.sum_equiv
    (fixedNormalizerCosetOrbitEquivQuotientFiber Q o)
    (fun r ↦ term r.1) (fun q ↦ term q.1) (fun _ ↦ rfl)).symm

theorem factorOrbitRestrictedTraceTerm_nonidentity_sum_eq_orbit_sum
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B) :
    ∑ q ∈ nonidentityFixedNormalizerCosets Q,
        factorOrbitRestrictedTraceTerm Q hQ B x q =
      ∑ o ∈ nonidentityFixedNormalizerCosetOrbits Q,
        factorOrbitCentralizerOrbitTrace Q hQ B x (Quotient.out o) := by
  let orbitClass := fun q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)) ↦
    (Quotient.mk'' q : fixedNormalizerCosetOrbitQuotient Q)
  let term := fun q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)) ↦
    factorOrbitRestrictedTraceTerm Q hQ B x q
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := nonidentityFixedNormalizerCosets Q)
    (t := nonidentityFixedNormalizerCosetOrbits Q)
    (g := orbitClass)
    (fun q hq ↦
      (quotient_mk_mem_nonidentityFixedNormalizerCosetOrbits Q q).2 hq)
    term]
  apply Finset.sum_congr rfl
  intro o ho
  exact factorOrbitRestrictedTraceTerm_quotientFiber_sum
    Q hQ B x o ho

theorem factorOrbitNormalizerTraceFusionRemainder_val_eq_orbit_sum
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B) :
    (factorOrbitNormalizerTraceFusionRemainder Q hQ B x).1 =
      ∑ o ∈ nonidentityFixedNormalizerCosetOrbits Q,
        factorOrbitCentralizerOrbitTrace Q hQ B x (Quotient.out o) := by
  rw [factorOrbitNormalizerTraceFusionRemainder_val_eq_nonidentity_fixed_sum]
  simpa only [factorOrbitRestrictedTraceTerm] using
    factorOrbitRestrictedTraceTerm_nonidentity_sum_eq_orbit_sum Q hQ B x

end

end Submission
