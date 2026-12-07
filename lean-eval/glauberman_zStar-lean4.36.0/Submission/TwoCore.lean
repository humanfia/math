import Submission.MinimalCounterexample

set_option linter.style.haveILetI false

namespace Submission

def twoCore (G : Type*) [Group G] : Subgroup G :=
  ⨆ H : {H : Subgroup G // H.Normal ∧ IsPGroup 2 H}, H.1

instance twoCore_normal (G : Type*) [Group G] : (twoCore G).Normal := by
  letI (H : {H : Subgroup G // H.Normal ∧ IsPGroup 2 H}) : H.1.Normal := H.2.1
  exact Subgroup.iSup_normal _

theorem isPGroup_twoCore (G : Type*) [Group G] : IsPGroup 2 (twoCore G) := by
  letI (H : {H : Subgroup G // H.Normal ∧ IsPGroup 2 H}) : H.1.Normal := H.2.1
  exact Sylow.iSup_of_normal _ fun H ↦ H.2.2

theorem twoCore_le_sylow
    {G : Type*} [Group G] (P : Sylow 2 G) : twoCore G ≤ P := by
  exact (isPGroup_twoCore G).le_sylow_of_normal P

theorem twoCore_le_centralizer_of_weaklyClosedIn
    {G : Type*} [Group G] (t : G) (P : Sylow 2 G)
    (hweak : WeaklyClosedIn t P) :
    twoCore G ≤ Subgroup.centralizer {t} := by
  intro a ha
  rw [(Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _))]
  have haP : a ∈ P := twoCore_le_sylow P ha
  have hconjP : a * t * a⁻¹ ∈ P := P.mul_mem (P.mul_mem haP hweak.1) (P.inv_mem haP)
  exact mul_inv_eq_iff_eq_mul.mp (hweak.2 a hconjP)

instance centralizer_twoCore_normal
    {G : Type*} [Group G] :
    (Subgroup.centralizer (twoCore G : Set G)).Normal := by
  exact Subgroup.normal_centralizer

theorem involution_mem_centralizer_twoCore
    {G : Type*} [Group G] (t : G) (P : Sylow 2 G)
    (hweak : WeaklyClosedIn t P) :
    t ∈ Subgroup.centralizer (twoCore G : Set G) := by
  intro a ha
  exact (Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _)).mp
    (twoCore_le_centralizer_of_weaklyClosedIn t P hweak ha)

theorem centralizer_twoCore_eq_top_of_weakZStar_counterexample
    {G : Type} [Group G] [Fintype G]
    (hsmaller : WeakZStarForSmaller (Nat.card G))
    (t : G) (P : Sylow 2 G) (hcounter : IsWeakZStarCounterexample G t P)
    (hcore : oddCore G = ⊥) :
    Subgroup.centralizer (twoCore G : Set G) = ⊤ := by
  by_contra hproper
  exact involution_not_mem_proper_normal_of_weakZStar_counterexample
    hsmaller t P hcounter hcore _ centralizer_twoCore_normal hproper
    (involution_mem_centralizer_twoCore t P hcounter.2.2.1)

theorem twoCore_le_center_of_weakZStar_counterexample
    {G : Type} [Group G] [Fintype G]
    (hsmaller : WeakZStarForSmaller (Nat.card G))
    (t : G) (P : Sylow 2 G) (hcounter : IsWeakZStarCounterexample G t P)
    (hcore : oddCore G = ⊥) :
    twoCore G ≤ Subgroup.center G := by
  exact Subgroup.centralizer_eq_top_iff_subset.mp
    (centralizer_twoCore_eq_top_of_weakZStar_counterexample
      hsmaller t P hcounter hcore)

theorem isPGroup_center_of_oddCore_eq_bot
    {G : Type*} [Group G] [Finite G] (hcore : oddCore G = ⊥) :
    IsPGroup 2 (Subgroup.center G) := by
  apply IsPGroup.iff_card.mpr
  refine ⟨(Nat.card (Subgroup.center G)).primeFactorsList.length, ?_⟩
  apply Nat.eq_prime_pow_of_unique_prime_dvd (Nat.card_pos.ne')
  intro q hqprime hqdiv
  by_contra hqne
  haveI : Fact q.Prime := ⟨hqprime⟩
  obtain ⟨z, hzorder⟩ := exists_prime_orderOf_dvd_card' q hqdiv
  let H : Subgroup G := Subgroup.zpowers (z : G)
  have hHcenter : H ≤ Subgroup.center G := by
    exact Subgroup.zpowers_le.mpr z.property
  have hHnormal : H.Normal := by
    constructor
    intro a ha g
    have hacenter : a ∈ Subgroup.center G := hHcenter ha
    have hcomm : g * a = a * g := Subgroup.mem_center_iff.mp hacenter g
    have hconj : g * a * g⁻¹ = a := by
      rw [hcomm, mul_assoc, mul_inv_cancel, mul_one]
    rwa [hconj]
  have hHodd : Odd (Nat.card H) := by
    rw [Nat.card_zpowers, Subgroup.orderOf_coe z, hzorder]
    exact hqprime.odd_of_ne_two hqne
  have hHle : H ≤ oddCore G := le_oddCore H hHnormal hHodd
  have hzbot : (z : G) ∈ (⊥ : Subgroup G) := by
    rw [← hcore]
    exact hHle (Subgroup.mem_zpowers (z : G))
  have hzone : (z : G) = 1 := by simpa using hzbot
  have hzone' : z = 1 := Subtype.ext hzone
  have hqone : q = 1 := by
    rw [← hzorder, hzone', orderOf_one]
  exact hqprime.ne_one hqone

theorem center_le_sylow_of_oddCore_eq_bot
    {G : Type*} [Group G] [Finite G] (P : Sylow 2 G)
    (hcore : oddCore G = ⊥) : Subgroup.center G ≤ P := by
  exact (isPGroup_center_of_oddCore_eq_bot hcore).le_sylow_of_normal P

theorem quotient_center_involution_ne_one
    {G : Type*} [Group G] (t : G) (htZ : t ∉ Subgroup.center G) :
    QuotientGroup.mk' (Subgroup.center G) t ≠ 1 := by
  intro ht
  exact htZ ((QuotientGroup.eq_one_iff t).mp ht)

theorem quotient_center_involution_sq
    {G : Type*} [Group G] (t : G) (ht2 : t * t = 1) :
    QuotientGroup.mk' (Subgroup.center G) t *
      QuotientGroup.mk' (Subgroup.center G) t = 1 := by
  rw [← map_mul, ht2, map_one]

theorem weaklyClosedIn_quotient_center
    {G : Type*} [Group G] [Finite G] (t : G) (P : Sylow 2 G)
    (hweak : WeaklyClosedIn t P) (hcore : oddCore G = ⊥) :
    WeaklyClosedIn (QuotientGroup.mk' (Subgroup.center G) t)
      (quotientSylow (Subgroup.center G) P) := by
  let q := QuotientGroup.mk' (Subgroup.center G)
  have hcenterP : Subgroup.center G ≤ P :=
    center_le_sylow_of_oddCore_eq_bot P hcore
  constructor
  · change q t ∈ (P : Subgroup G).map q
    exact Subgroup.mem_map_of_mem q hweak.1
  · intro qg hqg
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) qg
    change q (g * t * g⁻¹) = q t
    change q (g * t * g⁻¹) ∈ (P : Subgroup G).map q at hqg
    obtain ⟨x, hxP, hxq⟩ := Subgroup.mem_map.mp hqg
    let y := g * t * g⁻¹
    have hyxZ : y / x ∈ Subgroup.center G := by
      apply QuotientGroup.eq_iff_div_mem.mp
      exact hxq.symm
    have hyP : y ∈ P := by
      rw [← div_mul_cancel y x]
      exact P.mul_mem (hcenterP hyxZ) hxP
    exact congrArg q (hweak.2 g hyP)

def centerOddCorePreimage (G : Type*) [Group G] : Subgroup G :=
  (oddCore (G ⧸ Subgroup.center G)).comap
    (QuotientGroup.mk' (Subgroup.center G))

theorem center_le_centerOddCorePreimage
    {G : Type*} [Group G] :
    Subgroup.center G ≤ centerOddCorePreimage G := by
  intro z hz
  change QuotientGroup.mk' (Subgroup.center G) z ∈
    oddCore (G ⧸ Subgroup.center G)
  have hzq : QuotientGroup.mk' (Subgroup.center G) z = 1 :=
    (QuotientGroup.eq_one_iff z).2 hz
  rw [hzq]
  exact Subgroup.one_mem _

instance centerOddCorePreimage_normal
    {G : Type*} [Group G] : (centerOddCorePreimage G).Normal := by
  exact Subgroup.Normal.comap (oddCore_normal (G ⧸ Subgroup.center G)) _

def centerInOddCorePreimage (G : Type*) [Group G] :
    Subgroup (centerOddCorePreimage G) :=
  (Subgroup.center G).subgroupOf (centerOddCorePreimage G)

instance centerInOddCorePreimage_normal
    (G : Type*) [Group G] : (centerInOddCorePreimage G).Normal := by
  exact Subgroup.normal_subgroupOf

noncomputable def centerOddCorePreimage_quotient_equiv_oddCore
    {G : Type*} [Group G] :
    (centerOddCorePreimage G ⧸ centerInOddCorePreimage G) ≃*
      oddCore (G ⧸ Subgroup.center G) := by
  let q := QuotientGroup.mk' (Subgroup.center G)
  let f : centerOddCorePreimage G →* oddCore (G ⧸ Subgroup.center G) :=
    (q.domRestrict (centerOddCorePreimage G)).codRestrict _ fun x ↦ x.property
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) y
    have hmem : g ∈ centerOddCorePreimage G := by
      change q g ∈ oddCore (G ⧸ Subgroup.center G)
      rw [hg]
      exact y.property
    exact ⟨⟨g, hmem⟩, Subtype.ext hg⟩
  have hker : centerInOddCorePreimage G = f.ker := by
    ext x
    change x.1 ∈ Subgroup.center G ↔ f x = 1
    constructor
    · intro hx
      apply Subtype.ext
      change q x.1 = 1
      exact (QuotientGroup.eq_one_iff x.1).2 hx
    · intro hx
      have hx' := congrArg Subtype.val hx
      change q x.1 = 1 at hx'
      exact (QuotientGroup.eq_one_iff x.1).1 hx'
  letI : f.ker.Normal := inferInstance
  exact (QuotientGroup.quotientMulEquivOfEq
      (G := centerOddCorePreimage G) hker).trans
    (QuotientGroup.quotientKerEquivOfSurjective f hf)

theorem center_subgroupOf_oddCore_comap_coprime
    {G : Type*} [Group G] [Finite G] (hcore : oddCore G = ⊥) :
    Nat.Coprime (Nat.card (Subgroup.center G))
      (Nat.card (oddCore (G ⧸ Subgroup.center G))) := by
  obtain ⟨n, hn⟩ :=
    IsPGroup.iff_card.mp (isPGroup_center_of_oddCore_eq_bot hcore)
  rw [hn]
  exact (Odd.coprime_two_left
    (odd_card_oddCore (G ⧸ Subgroup.center G))).pow_left n

theorem exists_center_complement
    {G : Type*} [Group G] [Finite G] (hcore : oddCore G = ⊥) :
    ∃ L : Subgroup (centerOddCorePreimage G),
      (centerInOddCorePreimage G).IsComplement' L := by
  have hcardCenter :
      Nat.card (centerInOddCorePreimage G) =
        Nat.card (Subgroup.center G) := by
    calc
      Nat.card (centerInOddCorePreimage G) =
          Nat.card ((centerInOddCorePreimage G).map
            (centerOddCorePreimage G).subtype) :=
        (Subgroup.card_subtype _ _).symm
      _ = Nat.card (Subgroup.center G) := by
        rw [centerInOddCorePreimage,
          Subgroup.map_subgroupOf_eq_of_le
          center_le_centerOddCorePreimage]
  have hindexCenter :
      (centerInOddCorePreimage G).index =
        Nat.card (oddCore (G ⧸ Subgroup.center G)) := by
    rw [Subgroup.index_eq_card]
    exact Nat.card_congr
      centerOddCorePreimage_quotient_equiv_oddCore.toEquiv
  apply Subgroup.exists_right_complement'_of_coprime
  rw [hcardCenter, hindexCenter]
  exact center_subgroupOf_oddCore_comap_coprime hcore

theorem odd_card_center_complement
    {G : Type*} [Group G] [Finite G]
    (L : Subgroup (centerOddCorePreimage G))
    (hL : (centerInOddCorePreimage G).IsComplement' L) :
    Odd (Nat.card L) := by
  have hcard : Nat.card L =
      Nat.card (oddCore (G ⧸ Subgroup.center G)) := by
    calc
      Nat.card L = (centerInOddCorePreimage G).index :=
        hL.symm.index_eq_card.symm
      _ = Nat.card (centerOddCorePreimage G ⧸
          centerInOddCorePreimage G) :=
        Subgroup.index_eq_card _
      _ = Nat.card (oddCore (G ⧸ Subgroup.center G)) :=
        Nat.card_congr centerOddCorePreimage_quotient_equiv_oddCore.toEquiv
  rw [hcard]
  exact odd_card_oddCore _

theorem center_complement_normal_in_preimage
    {G : Type*} [Group G]
    (L : Subgroup (centerOddCorePreimage G))
    (hL : (centerInOddCorePreimage G).IsComplement' L) : L.Normal := by
  apply Subgroup.normalizer_eq_top_iff.mp
  apply eq_top_iff.mpr
  rw [← hL.sup_eq_top]
  apply sup_le
  · intro z hz
    apply Subgroup.center_le_normalizer (L : Set (centerOddCorePreimage G))
    rw [Subgroup.mem_center_iff]
    intro y
    apply Subtype.ext
    change ((z : centerOddCorePreimage G) : G) ∈ Subgroup.center G at hz
    exact Subgroup.mem_center_iff.mp hz y.1
  · exact Subgroup.le_normalizer

theorem centralHall_complement_unique
    {G : Type*} [Group G] [Finite G]
    (hcore : oddCore G = ⊥)
    (L M : Subgroup (centerOddCorePreimage G))
    (hL : (centerInOddCorePreimage G).IsComplement' L)
    (hM : (centerInOddCorePreimage G).IsComplement' M) : L = M := by
  have hcardCenter :
      Nat.card (centerInOddCorePreimage G) =
        Nat.card (Subgroup.center G) := by
    calc
      Nat.card (centerInOddCorePreimage G) =
          Nat.card ((centerInOddCorePreimage G).map
            (centerOddCorePreimage G).subtype) :=
        (Subgroup.card_subtype _ _).symm
      _ = Nat.card (Subgroup.center G) := by
        rw [centerInOddCorePreimage,
          Subgroup.map_subgroupOf_eq_of_le
            center_le_centerOddCorePreimage]
  obtain ⟨n, hn⟩ :=
    IsPGroup.iff_card.mp (isPGroup_center_of_oddCore_eq_bot
      (G := G) hcore)
  have hcenterTwo : IsPGroup 2 (centerInOddCorePreimage G) :=
    IsPGroup.of_card (hcardCenter.trans hn)
  have complement_eq_oddCore
      (K : Subgroup (centerOddCorePreimage G))
      (hK : (centerInOddCorePreimage G).IsComplement' K) :
      K = oddCore (centerOddCorePreimage G) := by
    letI : K.Normal := center_complement_normal_in_preimage K hK
    apply le_antisymm
    · exact le_oddCore K (center_complement_normal_in_preimage K hK)
        (odd_card_center_complement K hK)
    · intro x hx
      let q := QuotientGroup.mk' K
      have hquotientTwo : IsPGroup 2 (centerOddCorePreimage G ⧸ K) :=
        hcenterTwo.of_equiv hK.QuotientMulEquiv.symm
      have horderOdd : Odd (orderOf (q x)) := by
        apply Odd.of_dvd_nat (odd_card_oddCore (centerOddCorePreimage G))
        apply (orderOf_map_dvd q x).trans
        let y : oddCore (centerOddCorePreimage G) := ⟨x, hx⟩
        change orderOf (y : centerOddCorePreimage G) ∣
          Nat.card (oddCore (centerOddCorePreimage G))
        rw [Subgroup.orderOf_coe y]
        exact orderOf_dvd_natCard y
      have hqx : q x = 1 := by
        by_contra hne
        exact horderOdd.not_two_dvd_nat (hquotientTwo.dvd_orderOf hne)
      exact (QuotientGroup.eq_one_iff (N := K) x).mp hqx
  exact (complement_eq_oddCore L hL).trans
    (complement_eq_oddCore M hM).symm

theorem center_complement_characteristic
    {G : Type*} [Group G] [Finite G] (hcore : oddCore G = ⊥)
    (L : Subgroup (centerOddCorePreimage G))
    (hL : (centerInOddCorePreimage G).IsComplement' L) :
    L.Characteristic := by
  have hcardCenter :
      Nat.card (centerInOddCorePreimage G) =
        Nat.card (Subgroup.center G) := by
    calc
      Nat.card (centerInOddCorePreimage G) =
          Nat.card ((centerInOddCorePreimage G).map
            (centerOddCorePreimage G).subtype) :=
        (Subgroup.card_subtype _ _).symm
      _ = Nat.card (Subgroup.center G) := by
        rw [centerInOddCorePreimage,
          Subgroup.map_subgroupOf_eq_of_le
            center_le_centerOddCorePreimage]
  obtain ⟨n, hn⟩ :=
    IsPGroup.iff_card.mp (isPGroup_center_of_oddCore_eq_bot hcore)
  have hcenterTwo : IsPGroup 2 (centerInOddCorePreimage G) :=
    IsPGroup.of_card (hcardCenter.trans hn)
  have hLnormal : L.Normal := center_complement_normal_in_preimage L hL
  letI : L.Normal := hLnormal
  have hLcore : L = oddCore (centerOddCorePreimage G) := by
    apply le_antisymm
    · exact le_oddCore L hLnormal (odd_card_center_complement L hL)
    · intro x hx
      let q := QuotientGroup.mk' L
      have hquotientTwo : IsPGroup 2 (centerOddCorePreimage G ⧸ L) :=
        hcenterTwo.of_equiv hL.QuotientMulEquiv.symm
      have horderOdd : Odd (orderOf (q x)) := by
        apply Odd.of_dvd_nat (odd_card_oddCore (centerOddCorePreimage G))
        apply (orderOf_map_dvd q x).trans
        let y : oddCore (centerOddCorePreimage G) := ⟨x, hx⟩
        change orderOf (y : centerOddCorePreimage G) ∣
          Nat.card (oddCore (centerOddCorePreimage G))
        rw [Subgroup.orderOf_coe y]
        exact orderOf_dvd_natCard y
      have hqx : q x = 1 := by
        by_contra hne
        exact horderOdd.not_two_dvd_nat (hquotientTwo.dvd_orderOf hne)
      exact (QuotientGroup.eq_one_iff (N := L) x).mp hqx
  rw [hLcore]
  infer_instance

theorem center_complement_normal
    {G : Type*} [Group G] [Finite G] (hcore : oddCore G = ⊥)
    (L : Subgroup (centerOddCorePreimage G))
    (hL : (centerInOddCorePreimage G).IsComplement' L) :
    (L.map (centerOddCorePreimage G).subtype).Normal := by
  letI : L.Characteristic := center_complement_characteristic hcore L hL
  infer_instance

theorem center_complement_le_oddCore
    {G : Type*} [Group G] [Finite G] (hcore : oddCore G = ⊥)
    (L : Subgroup (centerOddCorePreimage G))
    (hL : (centerInOddCorePreimage G).IsComplement' L) :
    L.map (centerOddCorePreimage G).subtype ≤ oddCore G := by
  apply le_oddCore _ (center_complement_normal hcore L hL)
  rw [Subgroup.card_subtype]
  exact odd_card_center_complement L hL

theorem center_complement_eq_bot_of_oddCore_eq_bot
    {G : Type*} [Group G] [Finite G] (hcore : oddCore G = ⊥)
    (L : Subgroup (centerOddCorePreimage G))
    (hL : (centerInOddCorePreimage G).IsComplement' L) : L = ⊥ := by
  have hmapBot : L.map (centerOddCorePreimage G).subtype = ⊥ := by
    apply bot_unique
    rw [← hcore]
    exact center_complement_le_oddCore hcore L hL
  apply Subgroup.map_injective
    (f := (centerOddCorePreimage G).subtype) Subtype.coe_injective
  simpa using hmapBot

theorem centerOddCorePreimage_eq_center
    {G : Type*} [Group G] [Finite G] (hcore : oddCore G = ⊥)
    (L : Subgroup (centerOddCorePreimage G))
    (hL : (centerInOddCorePreimage G).IsComplement' L) :
    centerOddCorePreimage G = Subgroup.center G := by
  have hcenterTop : centerInOddCorePreimage G = ⊤ := by
    simpa [center_complement_eq_bot_of_oddCore_eq_bot hcore L hL] using
      hL.sup_eq_top
  apply le_antisymm
  · intro x hx
    let y : centerOddCorePreimage G := ⟨x, hx⟩
    have hy : y ∈ centerInOddCorePreimage G := by
      rw [hcenterTop]
      exact Subgroup.mem_top y
    exact hy
  · exact center_le_centerOddCorePreimage

theorem oddCore_quotient_center_eq_bot
    {G : Type*} [Group G] [Finite G] (hcore : oddCore G = ⊥) :
    oddCore (G ⧸ Subgroup.center G) = ⊥ := by
  obtain ⟨L, hL⟩ := exists_center_complement hcore
  apply Subgroup.comap_injective
    (QuotientGroup.mk'_surjective (Subgroup.center G))
  change centerOddCorePreimage G =
    (⊥ : Subgroup (G ⧸ Subgroup.center G)).comap
      (QuotientGroup.mk' (Subgroup.center G))
  rw [centerOddCorePreimage_eq_center hcore L hL]
  exact (QuotientGroup.ker_mk' (Subgroup.center G)).symm

theorem involution_not_mem_center_of_weakZStar_counterexample
    {G : Type*} [Group G] [Fintype G]
    (t : G) (P : Sylow 2 G) (hcounter : IsWeakZStarCounterexample G t P) :
    t ∉ Subgroup.center G := by
  intro htcenter
  obtain ⟨g, hg⟩ := hcounter.2.2.2
  apply hg
  have hcomm : g * t = t * g := Subgroup.mem_center_iff.mp htcenter g
  have heq : g * t * g⁻¹ * t⁻¹ = 1 := by
    rw [hcomm]
    simp
  rw [heq]
  exact Subgroup.one_mem _

theorem card_quotient_center_lt
    {G : Type*} [Group G] [Finite G] (hZ : Subgroup.center G ≠ ⊥) :
    Nat.card (G ⧸ Subgroup.center G) < Nat.card G := by
  exact card_quotient_lt (Subgroup.center G) hZ

theorem quotient_center_involution_mem_center
    {G : Type} [Group G] [Fintype G]
    (hsmaller : WeakZStarForSmaller (Nat.card G))
    (t : G) (P : Sylow 2 G) (hcounter : IsWeakZStarCounterexample G t P)
    (hcore : oddCore G = ⊥) (hZ : Subgroup.center G ≠ ⊥) :
    QuotientGroup.mk' (Subgroup.center G) t ∈
      Subgroup.center (G ⧸ Subgroup.center G) := by
  letI : Fintype (G ⧸ Subgroup.center G) := Fintype.ofFinite _
  let q := QuotientGroup.mk' (Subgroup.center G)
  let Q := quotientSylow (Subgroup.center G) P
  have hconclusion : WeakZStarConclusion (G ⧸ Subgroup.center G) :=
    hsmaller (G ⧸ Subgroup.center G) (card_quotient_center_lt hZ)
  have hqne : q t ≠ 1 := quotient_center_involution_ne_one t
    (involution_not_mem_center_of_weakZStar_counterexample t P hcounter)
  have hq2 : q t * q t = 1 :=
    quotient_center_involution_sq t hcounter.2.1
  have hqweak : WeaklyClosedIn (q t) Q :=
    weaklyClosedIn_quotient_center t P hcounter.2.2.1 hcore
  rw [Subgroup.mem_center_iff]
  intro qg
  have hmem := hconclusion (q t) Q hqne hq2 hqweak qg
  rw [oddCore_quotient_center_eq_bot hcore] at hmem
  apply commutatorElement_eq_one_iff_mul_comm.mp
  change qg * q t * qg⁻¹ * (q t)⁻¹ = 1
  simpa using hmem

theorem center_eq_bot_of_weakZStar_counterexample
    {G : Type} [Group G] [Fintype G]
    (hsmaller : WeakZStarForSmaller (Nat.card G))
    (t : G) (P : Sylow 2 G) (hcounter : IsWeakZStarCounterexample G t P)
    (hcore : oddCore G = ⊥) : Subgroup.center G = ⊥ := by
  by_contra hZ
  let q := QuotientGroup.mk' (Subgroup.center G)
  have hqtcenter : q t ∈ Subgroup.center (G ⧸ Subgroup.center G) :=
    quotient_center_involution_mem_center hsmaller t P hcounter hcore hZ
  obtain ⟨g, hg⟩ := hcounter.2.2.2
  have hqcomm : q (g * t * g⁻¹ * t⁻¹) = 1 := by
    change q g * q t * (q g)⁻¹ * (q t)⁻¹ = 1
    apply commutatorElement_eq_one_iff_mul_comm.mpr
    exact Subgroup.mem_center_iff.mp hqtcenter (q g)
  have hcommCenter : g * t * g⁻¹ * t⁻¹ ∈ Subgroup.center G :=
    (QuotientGroup.eq_one_iff
      (N := Subgroup.center G) (g * t * g⁻¹ * t⁻¹)).mp hqcomm
  have hcommP : g * t * g⁻¹ * t⁻¹ ∈ P :=
    center_le_sylow_of_oddCore_eq_bot P hcore hcommCenter
  have hconjP : g * t * g⁻¹ ∈ P := by
    change g * t * g⁻¹ ∈ (P : Subgroup G)
    simpa [mul_assoc] using P.mul_mem hcommP hcounter.2.2.1.1
  have hconj : g * t * g⁻¹ = t := hcounter.2.2.1.2 g hconjP
  apply hg
  rw [hconj]
  simp

theorem twoCore_eq_bot_of_weakZStar_counterexample
    {G : Type} [Group G] [Fintype G]
    (hsmaller : WeakZStarForSmaller (Nat.card G))
    (t : G) (P : Sylow 2 G) (hcounter : IsWeakZStarCounterexample G t P)
    (hcore : oddCore G = ⊥) : twoCore G = ⊥ := by
  apply bot_unique
  rw [← center_eq_bot_of_weakZStar_counterexample
    hsmaller t P hcounter hcore]
  exact twoCore_le_center_of_weakZStar_counterexample
    hsmaller t P hcounter hcore

end Submission
