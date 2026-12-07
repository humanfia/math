import Submission.ClassSum

set_option backward.isDefEq.respectTransparency false

namespace Submission.Endpoint

open LeanEval.GroupTheory.Defs
open scoped Pointwise

/-- An involutive automorphism of a finite group fixes a Sylow `2`-subgroup.
The proof is the elementary parity pairing on the (odd-sized) set of Sylow
`2`-subgroups. -/
theorem exists_fixed_sylow_two_of_involutive
    {G : Type*} [Group G] [Finite G]
    (α : MulAut G) (hα : α * α = 1) :
    ∃ P : Sylow 2 G, α • P = P := by
  classical
  letI : Fintype (Sylow 2 G) := Fintype.ofFinite _
  let σ : Sylow 2 G → Sylow 2 G := fun P ↦ α • P
  have hσ : Function.Involutive σ := by
    intro P
    change α • (α • P) = P
    rw [← mul_smul, hα, one_smul]
  by_contra hfixed
  push Not at hfixed
  have hsum : (∑ _P : Sylow 2 G, (1 : ZMod 2)) = 0 := by
    apply Finset.sum_ninvolution σ
    · intro P
      exact CharTwo.add_self_eq_zero 1
    · intro P _
      exact hfixed P
    · simp
    · exact hσ
  rw [Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card,
    ← Nat.cast_smul_eq_nsmul (ZMod 2)] at hsum
  have hodd : Odd (Nat.card (Sylow 2 G)) := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    exact not_dvd_card_sylow 2 G
  rw [hodd.natCast_zmod_two, one_smul] at hsum
  exact one_ne_zero hsum

/-- The unique-involution condition on one Sylow subgroup propagates to
every `2`-subgroup. -/
theorem eq_of_order_two_of_mem_two_subgroup
    {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) (t : G) (htP : t ∈ (P : Subgroup G))
    (hunique : ∀ x : P, orderOf x = 2 → x = (⟨t, htP⟩ : P))
    (H : Subgroup G) (hH : IsPGroup 2 H)
    {x y : G} (hxH : x ∈ H) (hyH : y ∈ H)
    (hx : orderOf x = 2) (hy : orderOf y = 2) :
    x = y := by
  obtain ⟨S, hS⟩ := hH.exists_le_sylow
  exact Helpers.eq_of_mem_sylow_of_order_two_of_unique_involution
    P t htP hunique S (hS hxH) (hS hyH) hx hy

/-- In a group whose Sylow `2`-subgroups have a unique involution, two
commuting involutions coincide. -/
theorem eq_of_commute_of_order_two
    {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) (t : G) (htP : t ∈ (P : Subgroup G))
    (hunique : ∀ x : P, orderOf x = 2 → x = (⟨t, htP⟩ : P))
    {x y : G} (hx : orderOf x = 2) (hy : orderOf y = 2)
    (hxy : Commute x y) :
    x = y := by
  have hzx : IsPGroup 2 (Subgroup.zpowers x) := by
    apply IsPGroup.of_card
    exact (Nat.card_zpowers x).trans (hx.trans (pow_one 2).symm)
  have hzy : IsPGroup 2 (Subgroup.zpowers y) := by
    apply IsPGroup.of_card
    exact (Nat.card_zpowers y).trans (hy.trans (pow_one 2).symm)
  have hcentral : Subgroup.zpowers y ≤
      Subgroup.centralizer (Subgroup.zpowers x : Set G) := by
    intro z hz w hw
    obtain ⟨a, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
    obtain ⟨b, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
    exact (hxy.zpow_right a |>.zpow_left b).eq
  have hnormalizes : Subgroup.zpowers y ≤
      Subgroup.normalizer (Subgroup.zpowers x : Set G) :=
    hcentral.trans (Subgroup.centralizer_le_normalizer _)
  have hpair : IsPGroup 2
      (Subgroup.zpowers y ⊔ Subgroup.zpowers x : Subgroup G) :=
    hzy.to_sup_of_normal_right' hzx hnormalizes
  exact eq_of_order_two_of_mem_two_subgroup
    P t htP hunique _ hpair
      ((le_sup_right : Subgroup.zpowers x ≤
        Subgroup.zpowers y ⊔ Subgroup.zpowers x) (Subgroup.mem_zpowers x))
      ((le_sup_left : Subgroup.zpowers y ≤
        Subgroup.zpowers y ⊔ Subgroup.zpowers x) (Subgroup.mem_zpowers y))
      hx hy

/-- A finite simple group containing an involution has trivial odd core. -/
theorem oddCore_eq_bot_of_isSimple_of_orderOf_eq_two
    {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    (t : G) (ht : orderOf t = 2) :
    oddCore G = ⊥ := by
  rcases (inferInstance : (oddCore G).Normal).eq_bot_or_eq_top with
    hbot | htop
  · exact hbot
  · have hodd : Odd (Nat.card G) := by
      have hoddCore : Odd (Nat.card (oddCore G)) :=
        Helpers.odd_card_oddCore
      rw [htop] at hoddCore
      simpa using hoddCore
    have heven : Even (Nat.card G) := by
      rw [even_iff_two_dvd]
      simpa only [ht] using orderOf_dvd_natCard t
    exact (Nat.not_even_iff_odd.mpr hodd heven).elim

/-- When the odd core is trivial, centrality in the odd-core quotient lifts
back to the original group. -/
theorem mem_center_of_quotient_oddCore_of_oddCore_eq_bot
    {G : Type*} [Group G] [Finite G] (t : G)
    (hoddCore : oddCore G = ⊥)
    (ht :
      (QuotientGroup.mk t : G ⧸ oddCore G) ∈
        Subgroup.center (G ⧸ oddCore G)) :
    t ∈ Subgroup.center G := by
  change
    QuotientGroup.mk' (oddCore G) t ∈
      Subgroup.center (G ⧸ oddCore G) at ht
  have hmkInjective :
      Function.Injective (QuotientGroup.mk' (oddCore G)) := by
    rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_mk', hoddCore]
  rw [Subgroup.mem_center_iff] at ht ⊢
  intro g
  apply hmkInjective
  simpa only [map_mul] using ht (QuotientGroup.mk' (oddCore G) g)

/-- The centralizer of the product of two distinct conjugate involutions has
odd order. Conjugation by the second involution inverts the product. If that
centralizer had even order, an invariant Sylow `2`-subgroup would provide a
commuting involution, contradicting uniqueness. -/
theorem odd_natCard_centralizer_mul_conjugateClass
    {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) (t : G) (htP : t ∈ (P : Subgroup G))
    (ht : orderOf t = 2)
    (hunique : ∀ x : P, orderOf x = 2 → x = (⟨t, htP⟩ : P))
    (a b : ClassSum.conjugateClass G t) (hab : a ≠ b) :
    Odd (Nat.card (Subgroup.centralizer {a.1 * b.1})) := by
  classical
  have htSq : t * t = 1 := by
    simpa only [pow_two] using
      (show t ^ 2 = 1 by rw [← ht]; exact pow_orderOf_eq_one t)
  have haSq : a.1 * a.1 = 1 :=
    ClassSum.mul_self_eq_one_of_mem_conjugateClass htSq a
  have hbSq : b.1 * b.1 = 1 :=
    ClassSum.mul_self_eq_one_of_mem_conjugateClass htSq b
  have haInv : a.1⁻¹ = a.1 := by
    rw [inv_eq_iff_mul_eq_one]
    exact haSq
  have hbInv : b.1⁻¹ = b.1 := by
    rw [inv_eq_iff_mul_eq_one]
    exact hbSq
  have haOrder : orderOf a.1 = 2 := by
    obtain ⟨c, hc⟩ := a.2
    exact (SemiconjBy.orderOf_eq (c : G) hc).symm.trans ht
  have hbOrder : orderOf b.1 = 2 := by
    obtain ⟨c, hc⟩ := b.2
    exact (SemiconjBy.orderOf_eq (c : G) hc).symm.trans ht
  let x : G := a.1 * b.1
  let N : Subgroup G := Subgroup.centralizer {x}
  have hbConjX : b.1 * x * b.1⁻¹ = x⁻¹ := by
    dsimp only [x]
    rw [hbInv]
    calc
      b.1 * (a.1 * b.1) * b.1 =
          b.1 * a.1 * (b.1 * b.1) := by group
      _ = b.1 * a.1 := by rw [hbSq, mul_one]
      _ = (a.1 * b.1)⁻¹ := by rw [mul_inv_rev, haInv, hbInv]
  have hbMapsN :
      ∀ y : G, y ∈ N → b.1 * y * b.1⁻¹ ∈ N := by
    intro y hy
    have hyComm : Commute y x :=
      (Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _)).mp hy
    have hconjComm := hyComm.conj b.1
    rw [hbConjX] at hconjComm
    exact (Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _)).mpr
      (Commute.inv_right_iff.mp hconjComm).eq
  have hbConjTwice (y : G) :
      b.1 * (b.1 * y * b.1⁻¹) * b.1⁻¹ = y := by
    rw [hbInv]
    calc
      b.1 * (b.1 * y * b.1) * b.1 =
          (b.1 * b.1) * y * (b.1 * b.1) := by group
      _ = y := by rw [hbSq, one_mul, mul_one]
  have hbNormalizes : b.1 ∈ Subgroup.normalizer (N : Set G) := by
    intro y
    constructor
    · exact hbMapsN y
    · intro hy
      have htwice := hbMapsN (b.1 * y * b.1⁻¹) hy
      rwa [hbConjTwice] at htwice
  let bN : Subgroup.normalizer (N : Set G) := ⟨b.1, hbNormalizes⟩
  let α : MulAut N := N.normalizerMonoidHom bN
  have hα : α * α = 1 := by
    ext y
    change b.1 * (b.1 * (y : G) * b.1⁻¹) * b.1⁻¹ = (y : G)
    exact hbConjTwice y
  rw [← Nat.not_even_iff_odd]
  intro hNEven
  obtain ⟨S, hαS⟩ := exists_fixed_sylow_two_of_involutive α hα
  have htwoN : 2 ∣ Nat.card N := even_iff_two_dvd.mp hNEven
  have htwoS : 2 ∣ Nat.card S := by
    have htwoProd : 2 ∣ Nat.card S * S.index := by
      rwa [S.card_mul_index]
    rcases (show Nat.Prime 2 by norm_num).dvd_mul.mp htwoProd with h | h
    · exact h
    · exact (S.not_dvd_index h).elim
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' 2 htwoS
  have huN : orderOf (u : N) = 2 :=
    (Subgroup.orderOf_coe u).trans hu
  have huG : orderOf ((u : N) : G) = 2 :=
    (Subgroup.orderOf_coe (u : N)).trans huN
  have hαuS : α (u : N) ∈ (S : Subgroup N) := by
    have hmem : α (u : N) ∈ α • (S : Subgroup N) :=
      Subgroup.smul_mem_pointwise_smul (u : N) α S u.property
    have hcoe : α • (S : Subgroup N) = (S : Subgroup N) :=
      congrArg (fun T : Sylow 2 N ↦ (T : Subgroup N)) hαS
    rwa [hcoe] at hmem
  let H : Subgroup G := (S : Subgroup N).map N.subtype
  have hH : IsPGroup 2 H := S.isPGroup.map N.subtype
  have huH : ((u : N) : G) ∈ H :=
    Subgroup.mem_map_of_mem N.subtype u.property
  have hαuH : ((α (u : N) : N) : G) ∈ H :=
    Subgroup.mem_map_of_mem N.subtype hαuS
  have hαuN : orderOf (α (u : N)) = 2 :=
    (α.orderOf_eq (u : N)).trans huN
  have hαuG : orderOf ((α (u : N) : N) : G) = 2 :=
    (Subgroup.orderOf_coe (α (u : N))).trans hαuN
  have hαuEq : α (u : N) = (u : N) := by
    apply Subtype.ext
    exact eq_of_order_two_of_mem_two_subgroup
      P t htP hunique H hH hαuH huH hαuG huG
  have hbuConj :
      b.1 * ((u : N) : G) * b.1⁻¹ = ((u : N) : G) := by
    exact congrArg Subtype.val hαuEq
  have hbu : Commute b.1 ((u : N) : G) := by
    exact mul_inv_eq_iff_eq_mul.mp hbuConj
  have hub : ((u : N) : G) = b.1 :=
    eq_of_commute_of_order_two P t htP hunique huG hbOrder hbu.symm
  have hbMemN : b.1 ∈ N := by
    rw [← hub]
    exact (u : N).property
  have hbxComm : Commute b.1 x :=
    (Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _)).mp hbMemN
  have habComm : Commute a.1 b.1 := by
    have hba : b.1 * a.1 = a.1 * b.1 := by
      apply mul_right_cancel (b := b.1)
      simpa only [x, mul_assoc] using hbxComm.eq
    exact hba.symm
  have : a.1 = b.1 :=
    eq_of_commute_of_order_two P t htP hunique haOrder hbOrder habComm
  exact hab (Subtype.ext this)

/-- A product of two distinct conjugate involutions has an even-sized
conjugacy class. Its centralizer has odd order, whereas the ambient group
has even order. -/
theorem even_natCard_conjugateClass_mul
    {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) (t : G) (htP : t ∈ (P : Subgroup G))
    (ht : orderOf t = 2)
    (hunique : ∀ x : P, orderOf x = 2 → x = (⟨t, htP⟩ : P))
    (a b : ClassSum.conjugateClass G t) (hab : a ≠ b) :
    Even (Nat.card (ClassSum.conjugateClass G (a.1 * b.1))) := by
  let C := Subgroup.centralizer ({a.1 * b.1} : Set G)
  have hCodd : Odd (Nat.card C) :=
    odd_natCard_centralizer_mul_conjugateClass
      P t htP ht hunique a b hab
  have hGeven : Even (Nat.card G) := by
    rw [even_iff_two_dvd]
    simpa only [ht] using orderOf_dvd_natCard t
  have hindexEven : Even C.index := by
    rw [← Nat.not_odd_iff_even]
    intro hindexOdd
    have hGodd : Odd (Nat.card G) := by
      rw [← C.card_mul_index]
      exact hCodd.mul hindexOdd
    rcases hGodd with ⟨u, hu⟩
    rcases hGeven with ⟨v, hv⟩
    omega
  rw [← Nat.card_congr
    (ClassSum.centralizerCosetsEquivConjugateClass (a.1 * b.1)),
    ← C.index_eq_card]
  exact hindexEven

/-- An element with a singleton conjugacy class is central. -/
theorem mem_center_of_natCard_conjugateClass_eq_one
    {G : Type*} [Group G] [Finite G] (x : G)
    (hcard : Nat.card (ClassSum.conjugateClass G x) = 1) :
    x ∈ Subgroup.center G := by
  classical
  let C := Subgroup.centralizer ({x} : Set G)
  have hcosets : Nat.card (G ⧸ C) = 1 :=
    (Nat.card_congr
      (ClassSum.centralizerCosetsEquivConjugateClass x)).trans hcard
  have hindex : C.index = 1 := by
    rw [C.index_eq_card]
    exact hcosets
  have htop : C = ⊤ := Subgroup.index_eq_one.mp hindex
  rw [Subgroup.mem_center_iff]
  intro y
  have hy : y ∈ C := by
    rw [htop]
    exact Subgroup.mem_top y
  exact (Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _)).mp hy

end Submission.Endpoint
