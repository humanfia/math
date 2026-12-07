import Submission.IsolatedPrincipalBlockRestriction
import Submission.Fusion

namespace Submission

noncomputable section

attribute [local instance] Fintype.ofFinite

theorem isPrimitiveCentralIdempotent_map_ringEquiv
    {G H : Type} [Group G] [Group H]
    (equiv : MonoidAlgebra BrauerField G ≃+*
      MonoidAlgebra BrauerField H)
    {e : MonoidAlgebra BrauerField G}
    (he : IsPrimitiveCentralIdempotent e) :
    IsPrimitiveCentralIdempotent (equiv e) := by
  refine ⟨he.1.map equiv, ?_, ?_, ?_⟩
  · intro z
    have hcomm := congrArg equiv (he.2.1 (equiv.symm z))
    simpa only [map_mul, RingEquiv.apply_symm_apply] using hcomm
  · intro hzero
    apply he.2.2.1
    exact equiv.injective (hzero.trans (map_zero equiv).symm)
  · intro f hfIdempotent hfCentral hfe
    have hfIdempotent' : IsIdempotentElem (equiv.symm f) :=
      hfIdempotent.map equiv.symm
    have hfCentral' : ∀ z, equiv.symm f * z = z * equiv.symm f := by
      intro z
      have hcomm := congrArg equiv.symm (hfCentral (equiv z))
      simpa only [map_mul, RingEquiv.symm_apply_apply] using hcomm
    have hfe' : equiv.symm f * e = equiv.symm f := by
      have hsub := congrArg equiv.symm hfe
      simpa only [map_mul, RingEquiv.symm_apply_apply] using hsub
    rcases he.2.2.2 (equiv.symm f) hfIdempotent' hfCentral' hfe' with
      hzero | heq
    · left
      simpa only [RingEquiv.apply_symm_apply, map_zero] using
        congrArg equiv hzero
    · right
      simpa only [RingEquiv.apply_symm_apply] using congrArg equiv heq

theorem isolated_involution_centralizer_index_odd
    {G : Type} [Group G] [Finite G]
    (t : G)
    (hisolated : ∀ g : G,
      (g * t * g⁻¹) * t = t * (g * t * g⁻¹) →
        g * t * g⁻¹ = t)
    (hQ : IsPGroup 2 (Subgroup.zpowers t)) :
    Odd (Subgroup.centralizer ({t} : Set G)).index := by
  obtain ⟨P, hQP⟩ := hQ.exists_le_sylow
  have htP : t ∈ P := hQP (Subgroup.mem_zpowers t)
  have hPC : (P : Subgroup G) ≤
      Subgroup.centralizer ({t} : Set G) := by
    intro x hx
    rw [(Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _))]
    exact isolated_involution_central_in_sylow
      t hisolated P htP ⟨x, hx⟩
  have hindexDvd :
      (Subgroup.centralizer ({t} : Set G)).index ∣
        (P : Subgroup G).index :=
    Subgroup.index_dvd_of_le hPC
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnot : ¬2 ∣ (Subgroup.centralizer ({t} : Set G)).index := by
    intro htwo
    exact P.not_dvd_index (htwo.trans hindexDvd)
  exact Nat.Coprime.odd_of_left
    ((Nat.prime_two.coprime_iff_not_dvd).2 hnot)

theorem principalBlock_brauerImage_primitive_of_isolated_involution
    {G : Type} [Group G] [Finite G]
    (u : G) (hu1 : u ≠ 1) (hu2 : u * u = 1)
    (hisolated : ∀ g : G,
      (g * u * g⁻¹) * u = u * (g * u * g⁻¹) →
        g * u * g⁻¹ = u)
    (hQ : IsPGroup 2 (Subgroup.zpowers u)) :
    IsPrimitiveCentralIdempotent
      (brauerHomomorphism (Subgroup.zpowers u) hQ
        (blockIdempotentFixed
          (Subgroup.zpowers u) (principalBlock G))) := by
  have huOrder : orderOf u = 2 :=
    orderOf_eq_two_of_involution u hu1 hu2
  have hodd : Odd (Subgroup.centralizer ({u} : Set G)).index :=
    isolated_involution_centralizer_index_odd u hisolated hQ
  have hrestriction := involutionCentralizerRestriction_principalBlock
    u huOrder hisolated hQ hodd
  have hmap := involutionCentralizerAlgEquiv_brauerHomomorphismCenter
    u hQ (blockIdempotentCenter (principalBlock G))
  change involutionCentralizerAlgEquiv u
      (brauerHomomorphism (Subgroup.zpowers u) hQ
        (blockIdempotentFixed
          (Subgroup.zpowers u) (principalBlock G))) =
    involutionCentralizerRestriction u
      (blockIdempotent (principalBlock G)) at hmap
  rw [hrestriction] at hmap
  have hmappedPrimitive : IsPrimitiveCentralIdempotent
      (involutionCentralizerAlgEquiv u
        (brauerHomomorphism (Subgroup.zpowers u) hQ
          (blockIdempotentFixed
            (Subgroup.zpowers u) (principalBlock G)))) := by
    rw [hmap]
    exact blockIdempotent_primitive
      (principalBlock (Subgroup.centralizer ({u} : Set G)))
  have hsource := isPrimitiveCentralIdempotent_map_ringEquiv
    (involutionCentralizerAlgEquiv u).symm.toRingEquiv hmappedPrimitive
  have hinverse :
      (involutionCentralizerAlgEquiv u).symm.toRingEquiv
          (involutionCentralizerAlgEquiv u
            (brauerHomomorphism (Subgroup.zpowers u) hQ
              (blockIdempotentFixed
                (Subgroup.zpowers u) (principalBlock G)))) =
        brauerHomomorphism (Subgroup.zpowers u) hQ
          (blockIdempotentFixed
            (Subgroup.zpowers u) (principalBlock G)) :=
    (involutionCentralizerAlgEquiv u).symm_apply_apply _
  rw [hinverse] at hsource
  exact hsource

theorem thirdMain_principalBlock_centralizer_of_isolated_involution_via_transfer
    {G : Type} [Group G] [Finite G]
    (u : G) (hu1 : u ≠ 1) (hu2 : u * u = 1)
    (hisolated : ∀ g : G,
      (g * u * g⁻¹) * u = u * (g * u * g⁻¹) →
        g * u * g⁻¹ = u)
    (hQ : IsPGroup 2 (Subgroup.zpowers u))
    (b : BrauerBlock
      (Subgroup.centralizer (Subgroup.zpowers u : Set G)))
    (hpair : IsBrauerPair
      (Subgroup.zpowers u) b (principalBlock G)) :
    b = principalBlock
      (Subgroup.centralizer (Subgroup.zpowers u : Set G)) := by
  apply brauerPair_eq_of_brauerImage_primitive
    (Subgroup.zpowers u) hQ (principalBlock G)
    (principalBlock_brauerImage_primitive_of_isolated_involution
      u hu1 hu2 hisolated hQ)
    hpair
  exact principalBlock_local_brauerPair u hQ

end

end Submission
