import Submission.Fusion
import Submission.OddCore

namespace Submission

open scoped Pointwise

def IsWeakZStarCounterexample
    (G : Type*) [Group G] [Fintype G] (t : G) (P : Sylow 2 G) : Prop :=
  t ≠ 1 ∧ t * t = 1 ∧ WeaklyClosedIn t P ∧
    ∃ g : G, g * t * g⁻¹ * t⁻¹ ∉ oddCore G

def WeakZStarConclusion (G : Type) [Group G] [Fintype G] : Prop :=
  ∀ (t : G) (P : Sylow 2 G), t ≠ 1 → t * t = 1 → WeaklyClosedIn t P →
    ∀ g : G, g * t * g⁻¹ * t⁻¹ ∈ oddCore G

def WeakZStarForSmaller (n : ℕ) : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], Nat.card G < n → WeakZStarConclusion G

theorem weakZStar_card_induction
    (hstep : ∀ (G : Type) [Group G] [Fintype G],
      WeakZStarForSmaller (Nat.card G) → WeakZStarConclusion G) :
    ∀ (G : Type) [Group G] [Fintype G], WeakZStarConclusion G := by
  suffices h : ∀ n : ℕ, ∀ (G : Type) [Group G] [Fintype G],
      Nat.card G = n → WeakZStarConclusion G by
    intro G _ _
    exact h (Nat.card G) G rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro G _ _ hcard
      apply hstep G
      intro H _ _ hlt
      apply ih (Nat.card H)
      · rw [← hcard]
        exact hlt
      · rfl

theorem weakZStarForSmaller_subgroup
    {G : Type} [Group G] [Fintype G]
    (hsmaller : WeakZStarForSmaller (Nat.card G))
    (t : G) (P : Sylow 2 G) (ht1 : t ≠ 1) (ht2 : t * t = 1)
    (hweak : WeaklyClosedIn t P) (H : Subgroup G) (hH : H ≠ ⊤) (htH : t ∈ H) :
    ∃ R : Sylow 2 H, WeaklyClosedIn (⟨t, htH⟩ : H) R ∧
      ∀ g : H, g * (⟨t, htH⟩ : H) * g⁻¹ * (⟨t, htH⟩ : H)⁻¹ ∈ oddCore H := by
  letI : Fintype H := Fintype.ofFinite H
  let tH : H := ⟨t, htH⟩
  obtain ⟨R, hRweak⟩ :=
    exists_sylow_weaklyClosedIn_subgroup t P ht1 ht2 hweak H htH
  obtain ⟨x, -, hxH⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hH)
  have hcard : Nat.card H < Nat.card G := Finite.card_subtype_lt hxH
  have hconclusion : WeakZStarConclusion H := hsmaller H hcard
  have htH1 : tH ≠ 1 := by
    intro h
    exact ht1 (congrArg Subtype.val h)
  have htH2 : tH * tH = 1 := Subtype.ext ht2
  exact ⟨R, hRweak, hconclusion tH R htH1 htH2 hRweak⟩

theorem oddCore_map_subtype_le_oddCore
    {G : Type*} [Group G] [Finite G] (M : Subgroup G) (hMnormal : M.Normal) :
    (oddCore M).map M.subtype ≤ oddCore G := by
  letI : M.Normal := hMnormal
  apply le_oddCore
  · infer_instance
  · rw [Subgroup.card_map_of_injective M.subtype_injective]
    exact odd_card_oddCore M

theorem oddCore_eq_bot_normal_subgroup
    {G : Type*} [Group G] [Finite G] (M : Subgroup G) (hMnormal : M.Normal)
    (hcore : oddCore G = ⊥) :
    oddCore M = ⊥ := by
  apply Subgroup.map_injective M.subtype_injective
  rw [Subgroup.map_bot]
  apply le_antisymm
  · rw [← hcore]
    exact oddCore_map_subtype_le_oddCore M hMnormal
  · exact bot_le

theorem weakZStar_mem_center_subgroup_of_oddCore_eq_bot
    {G : Type} [Group G] [Fintype G]
    (hsmaller : WeakZStarForSmaller (Nat.card G))
    (t : G) (P : Sylow 2 G) (ht1 : t ≠ 1) (ht2 : t * t = 1)
    (hweak : WeaklyClosedIn t P) (H : Subgroup G) (hH : H ≠ ⊤) (htH : t ∈ H)
    (hHcore : oddCore H = ⊥) :
    ∃ R : Sylow 2 H, WeaklyClosedIn (⟨t, htH⟩ : H) R ∧
      (⟨t, htH⟩ : H) ∈ Subgroup.center H := by
  obtain ⟨R, hRweak, hRcomm⟩ :=
    weakZStarForSmaller_subgroup hsmaller t P ht1 ht2 hweak H hH htH
  refine ⟨R, hRweak, Subgroup.mem_center_iff.mpr ?_⟩
  intro x
  have hxcomm := hRcomm x
  rw [hHcore] at hxcomm
  have hcommEq :
      x * (⟨t, htH⟩ : H) * x⁻¹ * (⟨t, htH⟩ : H)⁻¹ = 1 := by
    simpa only [Subgroup.mem_bot] using hxcomm
  have hconj : x * (⟨t, htH⟩ : H) * x⁻¹ = (⟨t, htH⟩ : H) :=
    mul_inv_eq_one.mp hcommEq
  exact mul_inv_eq_iff_eq_mul.mp hconj

theorem mem_center_conjNormal
    {G : Type*} [Group G] (M : Subgroup G) (hMnormal : M.Normal)
    (t : M) (ht : t ∈ Subgroup.center M) (g : G) :
    MulAut.conjNormal g t ∈ Subgroup.center M := by
  letI : M.Normal := hMnormal
  rw [Subgroup.mem_center_iff] at ht ⊢
  intro x
  have hcomm := ht ((MulAut.conjNormal g).symm x)
  simpa only [map_mul, MulEquiv.apply_symm_apply] using
    congrArg (MulAut.conjNormal g) hcomm

theorem central_involution_mem_sylow
    {G : Type*} [Group G] [Fintype G]
    (s : G) (hs1 : s ≠ 1) (hs2 : s * s = 1)
    (hscenter : s ∈ Subgroup.center G) (R : Sylow 2 G) :
    s ∈ R := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨S, hsS⟩ := exists_sylow_two_mem s hs1 hs2
  obtain ⟨a, ha⟩ := MulAction.exists_smul_eq G S R
  have hasR : a * s * a⁻¹ ∈ R := by
    rw [← ha]
    change (MulAut.conj a) s ∈ MulAut.conj a • (S : Set G)
    exact Set.smul_mem_smul_set hsS
  have hfix : a * s * a⁻¹ = s := by
    have hcomm := Subgroup.mem_center_iff.mp hscenter a
    calc
      a * s * a⁻¹ = s * a * a⁻¹ := by rw [hcomm, mul_assoc]
      _ = s := by simp
  rwa [hfix] at hasR

theorem conjugate_eq_of_mem_center_normal
    {G : Type} [Group G] [Fintype G]
    (t : G) (P : Sylow 2 G) (ht1 : t ≠ 1) (ht2 : t * t = 1)
    (hweak : WeaklyClosedIn t P) (M : Subgroup G) (hMnormal : M.Normal)
    (htM : t ∈ M) (R : Sylow 2 M)
    (hRweak : WeaklyClosedIn (⟨t, htM⟩ : M) R)
    (htcenter : (⟨t, htM⟩ : M) ∈ Subgroup.center M) :
    ∀ g : G, g * t * g⁻¹ = t := by
  letI : M.Normal := hMnormal
  letI : Fintype M := Fintype.ofFinite M
  obtain ⟨Q, hQR, hQweak⟩ :=
    exists_ambient_sylow_weaklyClosedIn t P hweak M htM R hRweak.1
  intro g
  let tM : M := ⟨t, htM⟩
  let sM : M := MulAut.conjNormal g tM
  have htM1 : tM ≠ 1 := by
    intro h
    exact ht1 (congrArg Subtype.val h)
  have htM2 : tM * tM = 1 := Subtype.ext ht2
  have hsM1 : sM ≠ 1 := by
    intro h
    apply htM1
    apply (MulAut.conjNormal g).injective
    simpa only [sM, map_one] using h
  have hsM2 : sM * sM = 1 := by
    simpa only [sM, map_mul, map_one] using congrArg (MulAut.conjNormal g) htM2
  have hsMcenter : sM ∈ Subgroup.center M :=
    mem_center_conjNormal M hMnormal tM htcenter g
  have hsMR : sM ∈ R := central_involution_mem_sylow sM hsM1 hsM2 hsMcenter R
  apply hQweak.2 g
  have hsMQ : sM ∈ (Q : Subgroup G).comap M.subtype := by
    rw [hQR]
    exact hsMR
  change (sM : G) ∈ Q at hsMQ
  change g * t * g⁻¹ ∈ Q
  simpa only [sM, tM, MulAut.conjNormal_apply] using hsMQ

theorem involution_not_mem_of_odd_card
    {G : Type*} [Group G] [Finite G] (K : Subgroup G)
    (hKodd : Odd (Nat.card K)) (t : G) (htorder : orderOf t = 2) :
    t ∉ K := by
  intro htK
  apply hKodd.not_two_dvd_nat
  let tK : K := ⟨t, htK⟩
  have htKorder : orderOf tK = 2 := by
    calc
      orderOf tK = orderOf (K.subtype tK) :=
        (orderOf_injective K.subtype K.subtype_injective tK).symm
      _ = 2 := htorder
  rw [← htKorder]
  exact orderOf_dvd_natCard tK

theorem quotient_involution_ne_one
    {G : Type*} [Group G] [Finite G] (K : Subgroup G) [K.Normal]
    (hKodd : Odd (Nat.card K)) (t : G) (htorder : orderOf t = 2) :
    QuotientGroup.mk' K t ≠ 1 := by
  intro ht
  exact involution_not_mem_of_odd_card K hKodd t htorder
    ((QuotientGroup.eq_one_iff t).mp ht)

theorem quotient_involution_sq
    {G : Type*} [Group G] (K : Subgroup G) [K.Normal]
    (t : G) (ht2 : t * t = 1) :
    QuotientGroup.mk' K t * QuotientGroup.mk' K t = 1 := by
  rw [← map_mul, ht2, map_one]

def quotientSylow
    {G : Type*} [Group G] [Finite G] (K : Subgroup G) [K.Normal]
    (P : Sylow 2 G) : Sylow 2 (G ⧸ K) :=
  P.mapSurjective (QuotientGroup.mk'_surjective K)

@[simp]
theorem coe_quotientSylow
    {G : Type*} [Group G] [Finite G] (K : Subgroup G) [K.Normal]
    (P : Sylow 2 G) :
    (quotientSylow K P : Subgroup (G ⧸ K)) =
      (P : Subgroup G).map (QuotientGroup.mk' K) :=
  rfl

theorem sylow_disjoint_of_odd_card
    {G : Type*} [Group G] [Finite G] (P : Sylow 2 G) (K : Subgroup G)
    (hKodd : Odd (Nat.card K)) : Disjoint (P : Subgroup G) K := by
  obtain ⟨n, hPcard⟩ := P.isPGroup'.exists_card_eq
  apply Subgroup.disjoint_of_coprime_natCard
  rw [hPcard]
  exact hKodd.coprime_two_left.pow_left n

theorem involutions_conjugate_of_div_mem_odd_subgroup
    {G : Type*} [Group G] [Finite G] (K : Subgroup G)
    (hKodd : Odd (Nat.card K)) {x y : G}
    (hx2 : x * x = 1) (hy2 : y * y = 1) (hyxK : y / x ∈ K) :
    ∃ k : G, k * y * k⁻¹ = x := by
  have hxinv : x⁻¹ = x := (eq_inv_of_mul_eq_one_left hx2).symm
  have hyinv : y⁻¹ = y := (eq_inv_of_mul_eq_one_left hy2).symm
  let a := y * x
  have haK : a ∈ K := by
    simpa only [a, div_eq_mul_inv, hxinv] using hyxK
  have haOrderOdd : Odd (orderOf a) := by
    let aK : K := ⟨a, haK⟩
    have : Odd (orderOf aK) :=
      Odd.of_dvd_nat hKodd (orderOf_dvd_natCard aK)
    simpa only [aK, Subgroup.orderOf_mk] using this
  obtain ⟨n, hn⟩ := haOrderOdd
  have hsemiconj : SemiconjBy x a⁻¹ a := by
    show x * a⁻¹ = a * x
    calc
      x * a⁻¹ = x * x⁻¹ * y⁻¹ := by simp only [a, mul_inv_rev, mul_assoc]
      _ = y := by rw [mul_inv_cancel, one_mul, hyinv]
      _ = a * x := by simp only [a, mul_assoc, hx2, mul_one]
  have hpow : a ^ (2 * (n + 1)) = a := by
    calc
      a ^ (2 * (n + 1)) = a ^ (orderOf a + 1) := by congr 1; omega
      _ = a ^ orderOf a * a := by rw [pow_succ]
      _ = a := by rw [pow_orderOf_eq_one, one_mul]
  have hconj : a ^ (n + 1) * x * (a ^ (n + 1))⁻¹ = y := by
    calc
      a ^ (n + 1) * x * (a ^ (n + 1))⁻¹ =
          a ^ (n + 1) * (x * (a⁻¹) ^ (n + 1)) := by
            rw [mul_assoc, inv_pow]
      _ = a ^ (n + 1) * (a ^ (n + 1) * x) := by
            rw [(hsemiconj.pow_right (n + 1)).eq]
      _ = a ^ (2 * (n + 1)) * x := by
            rw [← mul_assoc, ← pow_add, two_mul]
      _ = a * x := by rw [hpow]
      _ = y := by simp only [a, mul_assoc, hx2, mul_one]
  refine ⟨(a ^ (n + 1))⁻¹, ?_⟩
  rw [← hconj]
  group

theorem weaklyClosedIn_quotient_odd
    {G : Type*} [Group G] [Finite G] (K : Subgroup G) [K.Normal]
    (hKodd : Odd (Nat.card K)) (t : G) (ht2 : t * t = 1)
    (P : Sylow 2 G) (hweak : WeaklyClosedIn t P) :
    WeaklyClosedIn (QuotientGroup.mk' K t) (quotientSylow K P) := by
  let q := QuotientGroup.mk' K
  constructor
  · change q t ∈ (P : Subgroup G).map q
    exact Subgroup.mem_map.mpr ⟨t, hweak.1, rfl⟩
  · intro qg hqg
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K qg
    change q (g * t * g⁻¹) = q t
    change q (g * t * g⁻¹) ∈ (P : Subgroup G).map q at hqg
    obtain ⟨x, hxP, hxq⟩ := Subgroup.mem_map.mp hqg
    let y := g * t * g⁻¹
    have hy2 : y * y = 1 := by
      dsimp only [y]
      calc
        (g * t * g⁻¹) * (g * t * g⁻¹) = g * (t * t) * g⁻¹ := by group
        _ = 1 := by rw [ht2]; simp
    have hxxK : x * x ∈ K := by
      apply (QuotientGroup.eq_one_iff (x * x)).mp
      calc
        q (x * x) = q (y * y) := by rw [map_mul, map_mul, hxq]
        _ = 1 := by rw [hy2, map_one]
    have hx2 : x * x = 1 :=
      Subgroup.disjoint_def.mp (sylow_disjoint_of_odd_card P K hKodd)
        (P.mul_mem hxP hxP) hxxK
    have hyxK : y / x ∈ K := by
      apply QuotientGroup.eq_iff_div_mem.mp
      exact hxq.symm
    obtain ⟨k, hk⟩ :=
      involutions_conjugate_of_div_mem_odd_subgroup K hKodd hx2 hy2 hyxK
    have hxconj : (k * g) * t * (k * g)⁻¹ = x := by
      calc
        (k * g) * t * (k * g)⁻¹ = k * y * k⁻¹ := by
          dsimp only [y]
          group
        _ = x := hk
    have hxt : x = t := by
      have := hweak.2 (k * g) (hxconj ▸ hxP)
      rwa [hxconj] at this
    calc
      q y = q x := hxq.symm
      _ = q t := congrArg q hxt

theorem card_quotient_lt
    {G : Type*} [Group G] [Finite G] (K : Subgroup G) [K.Normal]
    (hK : K ≠ ⊥) :
    Nat.card (G ⧸ K) < Nat.card G := by
  rw [K.card_eq_card_quotient_mul_card_subgroup]
  apply lt_mul_of_one_lt_right
  · exact Nat.card_pos
  · exact K.one_lt_card_iff_ne_bot.mpr hK

theorem card_comap_eq_card_mul_card_ker
    {G H : Type*} [Group G] [Group H] [Finite G]
    (f : G →* H) (hf : Function.Surjective f) (K : Subgroup H) :
    Nat.card (K.comap f) = Nat.card K * Nat.card f.ker := by
  have hkerle : f.ker ≤ K.comap f := K.ker_le_comap f
  have hcard :
      Nat.card f.ker * f.ker.relIndex (K.comap f) = Nat.card (K.comap f) := by
    calc
      Nat.card f.ker * f.ker.relIndex (K.comap f) =
          Nat.card (f.ker.subgroupOf (K.comap f)) *
            (f.ker.subgroupOf (K.comap f)).index := by
              rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hkerle).toEquiv]
              rfl
      _ = Nat.card (K.comap f) :=
        (f.ker.subgroupOf (K.comap f)).card_mul_index
  have hrel : f.ker.relIndex (K.comap f) = Nat.card K := by
    rw [Subgroup.relIndex_ker, Subgroup.map_comap_eq_self_of_surjective hf]
  rw [← hcard, hrel, Nat.mul_comm]

theorem oddCore_comap_normal
    {G : Type*} [Group G] (K : Subgroup G) [K.Normal] :
    ((oddCore (G ⧸ K)).comap (QuotientGroup.mk' K)).Normal := by
  infer_instance

theorem odd_card_oddCore_comap
    {G : Type*} [Group G] [Finite G] (K : Subgroup G) [K.Normal]
    (hKodd : Odd (Nat.card K)) :
    Odd (Nat.card ((oddCore (G ⧸ K)).comap (QuotientGroup.mk' K))) := by
  rw [card_comap_eq_card_mul_card_ker
    (QuotientGroup.mk' K) (QuotientGroup.mk'_surjective K)]
  rw [QuotientGroup.ker_mk']
  exact (odd_card_oddCore (G ⧸ K)).mul hKodd

theorem oddCore_comap_le_oddCore
    {G : Type*} [Group G] [Finite G] (K : Subgroup G) [K.Normal]
    (hKodd : Odd (Nat.card K)) :
    (oddCore (G ⧸ K)).comap (QuotientGroup.mk' K) ≤ oddCore G := by
  exact le_oddCore _ (oddCore_comap_normal K) (odd_card_oddCore_comap K hKodd)

theorem commutator_mem_oddCore_of_quotient
    {G : Type*} [Group G] [Finite G] (K : Subgroup G) [K.Normal]
    (hKodd : Odd (Nat.card K)) (t : G)
    (hquot : ∀ g : G,
      QuotientGroup.mk' K (g * t * g⁻¹ * t⁻¹) ∈ oddCore (G ⧸ K)) :
    ∀ g : G, g * t * g⁻¹ * t⁻¹ ∈ oddCore G := by
  intro g
  apply oddCore_comap_le_oddCore K hKodd
  exact hquot g

theorem oddCore_eq_bot_of_weakZStar_counterexample
    {G : Type} [Group G] [Fintype G]
    (hsmaller : WeakZStarForSmaller (Nat.card G))
    (t : G) (P : Sylow 2 G) (hcounter : IsWeakZStarCounterexample G t P) :
    oddCore G = ⊥ := by
  rcases hcounter with ⟨ht1, ht2, hweak, g, hg⟩
  by_contra hcore
  let q := QuotientGroup.mk' (oddCore G)
  let Q := quotientSylow (oddCore G) P
  letI : Fintype (G ⧸ oddCore G) := Fintype.ofFinite _
  have htorder : orderOf t = 2 := orderOf_eq_two_of_involution t ht1 ht2
  have hqne : q t ≠ 1 :=
    quotient_involution_ne_one (oddCore G) (odd_card_oddCore G) t htorder
  have hq2 : q t * q t = 1 := quotient_involution_sq (oddCore G) t ht2
  have hqweak : WeaklyClosedIn (q t) Q :=
    weaklyClosedIn_quotient_odd (oddCore G) (odd_card_oddCore G) t ht2 P hweak
  have hquotientConclusion : WeakZStarConclusion (G ⧸ oddCore G) :=
    hsmaller (G ⧸ oddCore G) (card_quotient_lt (oddCore G) hcore)
  have hquotientCommutators :=
    hquotientConclusion (q t) Q hqne hq2 hqweak
  have hlifted : ∀ x : G, x * t * x⁻¹ * t⁻¹ ∈ oddCore G := by
    apply commutator_mem_oddCore_of_quotient (oddCore G) (odd_card_oddCore G) t
    intro x
    simpa only [map_mul, map_inv] using hquotientCommutators (q x)
  exact hg (hlifted g)

theorem involution_not_mem_proper_normal_of_weakZStar_counterexample
    {G : Type} [Group G] [Fintype G]
    (hsmaller : WeakZStarForSmaller (Nat.card G))
    (t : G) (P : Sylow 2 G) (hcounter : IsWeakZStarCounterexample G t P)
    (hcore : oddCore G = ⊥) (M : Subgroup G)
    (hMnormal : M.Normal) (hMproper : M ≠ ⊤) :
    t ∉ M := by
  intro htM
  rcases hcounter with ⟨ht1, ht2, hweak, g, hg⟩
  have hMcore : oddCore M = ⊥ :=
    oddCore_eq_bot_normal_subgroup M hMnormal hcore
  obtain ⟨R, hRweak, htcenter⟩ :=
    weakZStar_mem_center_subgroup_of_oddCore_eq_bot
      hsmaller t P ht1 ht2 hweak M hMproper htM hMcore
  have hconj : ∀ x : G, x * t * x⁻¹ = t :=
    conjugate_eq_of_mem_center_normal
      t P ht1 ht2 hweak M hMnormal htM R hRweak htcenter
  apply hg
  rw [hconj g]
  simp

end Submission
