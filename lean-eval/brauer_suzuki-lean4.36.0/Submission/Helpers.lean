import ChallengeDeps

set_option backward.isDefEq.respectTransparency false

namespace Submission.Helpers

open LeanEval.GroupTheory.Defs
open scoped Pointwise
open scoped commutatorElement

theorem quaternion_eq_central_involution {m : ℕ} [NeZero m]
    {x : QuaternionGroup m} (hx : orderOf x = 2) :
    x = QuaternionGroup.a m := by
  rcases x with i | i
  · have hi_ne : i ≠ 0 := by
      intro hi
      subst i
      simp at hx
    have hvalpos : 0 < i.val :=
      Nat.pos_of_ne_zero fun hi => hi_ne ((ZMod.val_eq_zero i).mp hi)
    rw [QuaternionGroup.orderOf_a] at hx
    have hgcd_pos : 0 < Nat.gcd (2 * m) i.val :=
      Nat.gcd_pos_of_pos_left _ (by
        have := NeZero.pos m
        omega)
    have hmul : 2 * m = 2 * Nat.gcd (2 * m) i.val :=
      (Nat.div_eq_iff_eq_mul_left hgcd_pos (Nat.gcd_dvd_left _ _)).mp hx
    have hgcd : Nat.gcd (2 * m) i.val = m := by omega
    have hm_dvd_val : m ∣ i.val := by
      simpa only [hgcd] using Nat.gcd_dvd_right (2 * m) i.val
    have hquot_pos : 0 < i.val / m :=
      Nat.div_pos (Nat.le_of_dvd hvalpos hm_dvd_val) (NeZero.pos m)
    have hquot_lt : i.val / m < 2 :=
      (Nat.div_lt_iff_lt_mul (NeZero.pos m)).mpr (by simpa [mul_comm] using i.val_lt)
    have hquot : i.val / m = 1 := by omega
    have hi : i = (m : ZMod (2 * m)) := by
      apply ZMod.val_injective (2 * m)
      rw [show i.val = m by
        calc
          i.val = i.val / m * m := (Nat.div_mul_cancel hm_dvd_val).symm
          _ = m := by simp [hquot]]
      exact (ZMod.val_natCast_of_lt (by omega)).symm
    exact congrArg QuaternionGroup.a hi
  · rw [QuaternionGroup.orderOf_xa] at hx
    omega

theorem quaternion_central_involution {m : ℕ} [NeZero m] :
    QuaternionGroup.a m ∈ Subgroup.center (QuaternionGroup m) := by
  rw [Subgroup.mem_center_iff]
  rintro (i | i)
  · simp [add_comm]
  · simp only [QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a]
    congr 1
    rw [sub_eq_add_neg]
    congr 1
    apply eq_neg_iff_add_eq_zero.mpr
    rw [← Nat.cast_add]
    simpa [two_mul] using (ZMod.natCast_self (2 * m))

theorem eq_of_mem_quaternion_subgroup_of_order_two
    {G : Type*} [Group G] {P : Subgroup G} {m : ℕ} [NeZero m]
    (e : P ≃* QuaternionGroup m) {x y : G}
    (hxP : x ∈ P) (hyP : y ∈ P)
    (hx : orderOf x = 2) (hy : orderOf y = 2) : x = y := by
  let xP : P := ⟨x, hxP⟩
  let yP : P := ⟨y, hyP⟩
  have hxq : orderOf (e xP) = 2 := by
    rw [e.orderOf_eq, ← Subgroup.orderOf_coe]
    exact hx
  have hyq : orderOf (e yP) = 2 := by
    rw [e.orderOf_eq, ← Subgroup.orderOf_coe]
    exact hy
  have heq : e xP = e yP :=
    (quaternion_eq_central_involution hxq).trans
      (quaternion_eq_central_involution hyq).symm
  exact congrArg Subtype.val (e.injective heq)

theorem quaternion_sylow_involution_mem_center
    {G : Type*} [Group G] {P : Subgroup G} {m : ℕ} [NeZero m]
    (e : P ≃* QuaternionGroup m) (t : G) (htP : t ∈ P)
    (ht : orderOf t = 2) :
    (⟨t, htP⟩ : P) ∈ Subgroup.center P := by
  have htq_order : orderOf (e (⟨t, htP⟩ : P)) = 2 := by
    rw [e.orderOf_eq, ← Subgroup.orderOf_coe]
    exact ht
  have htq : e (⟨t, htP⟩ : P) = QuaternionGroup.a m :=
    quaternion_eq_central_involution htq_order
  rw [Subgroup.mem_center_iff]
  intro x
  apply e.injective
  rw [map_mul, map_mul, htq]
  exact Subgroup.mem_center_iff.mp quaternion_central_involution (e x)

theorem quaternion_sylow_le_centralizer
    {G : Type*} [Group G] {P : Subgroup G} {m : ℕ} [NeZero m]
    (e : P ≃* QuaternionGroup m) (t : G) (htP : t ∈ P)
    (ht : orderOf t = 2) :
    P ≤ Subgroup.centralizer {t} := by
  intro x hxP
  rw [(Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _))]
  exact congrArg Subtype.val
    (Subgroup.mem_center_iff.mp
      (quaternion_sylow_involution_mem_center e t htP ht) ⟨x, hxP⟩)

theorem quaternion_sylow_involution_centralizer_index_odd
    {G : Type*} [Group G] [Finite G] (P : Sylow 2 G)
    {m : ℕ} [NeZero m] (e : P ≃* QuaternionGroup m)
    (t : G) (htP : t ∈ (P : Subgroup G)) (ht : orderOf t = 2) :
    Odd (Subgroup.centralizer {t}).index := by
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  intro htwo
  apply P.not_dvd_index
  exact htwo.trans (Subgroup.index_dvd_of_le (quaternion_sylow_le_centralizer e t htP ht))

theorem smul_centralizer_singleton
    {G : Type*} [Group G] (g t : G) :
    (MulAut.conj g) • Subgroup.centralizer {t} =
      Subgroup.centralizer {g * t * g⁻¹} := by
  ext x
  rw [Subgroup.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [(Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _))] at hy ⊢
    change (g * y * g⁻¹) * (g * t * g⁻¹) = (g * t * g⁻¹) * (g * y * g⁻¹)
    calc
      (g * y * g⁻¹) * (g * t * g⁻¹) = g * (y * t) * g⁻¹ := by group
      _ = g * (t * y) * g⁻¹ := by rw [hy]
      _ = (g * t * g⁻¹) * (g * y * g⁻¹) := by group
  · intro hx
    refine ⟨g⁻¹ * x * g, ?_, ?_⟩
    · rw [(Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _))] at hx ⊢
      calc
        (g⁻¹ * x * g) * t = g⁻¹ * (x * (g * t * g⁻¹)) * g := by group
        _ = g⁻¹ * ((g * t * g⁻¹) * x) * g := by rw [hx]
        _ = t * (g⁻¹ * x * g) := by group
    · change g * (g⁻¹ * x * g) * g⁻¹ = x
      group

theorem quaternion_sylow_involution_isolated
    {G : Type*} [Group G] [Finite G] (P : Sylow 2 G)
    {m : ℕ} [NeZero m] (e : P ≃* QuaternionGroup m)
    (t : G) (ht : orderOf t = 2) :
    ∀ g : G, (g * t * g⁻¹) * t = t * (g * t * g⁻¹) →
      g * t * g⁻¹ = t := by
  classical
  intro g hcomm
  let u := g * t * g⁻¹
  have hu : orderOf u = 2 := by
    calc
      orderOf u = orderOf ((MulAut.conj g) t) := by rfl
      _ = orderOf t := (MulAut.conj g).orderOf_eq t
      _ = 2 := ht
  have hzt : IsPGroup 2 (Subgroup.zpowers t) := by
    apply IsPGroup.of_card
    exact (Nat.card_zpowers t).trans (ht.trans (pow_one 2).symm)
  have hzu : IsPGroup 2 (Subgroup.zpowers u) := by
    apply IsPGroup.of_card
    exact (Nat.card_zpowers u).trans (hu.trans (pow_one 2).symm)
  have hut : Commute u t := hcomm
  have hcentral : Subgroup.zpowers t ≤ Subgroup.centralizer (Subgroup.zpowers u : Set G) := by
    intro z hz w hw
    obtain ⟨a, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
    obtain ⟨b, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
    exact (hut.zpow_left b |>.zpow_right a).eq
  have hnormalizes : Subgroup.zpowers t ≤ Subgroup.normalizer (Subgroup.zpowers u : Set G) :=
    hcentral.trans (Subgroup.centralizer_le_normalizer _)
  have hpair : IsPGroup 2 (Subgroup.zpowers t ⊔ Subgroup.zpowers u : Subgroup G) :=
    hzt.to_sup_of_normal_right' hzu hnormalizes
  obtain ⟨S, hS⟩ := hpair.exists_le_sylow
  have htS : t ∈ (S : Subgroup G) :=
    hS ((le_sup_left : Subgroup.zpowers t ≤ Subgroup.zpowers t ⊔ Subgroup.zpowers u)
      (Subgroup.mem_zpowers t))
  have huS : u ∈ (S : Subgroup G) :=
    hS ((le_sup_right : Subgroup.zpowers u ≤ Subgroup.zpowers t ⊔ Subgroup.zpowers u)
      (Subgroup.mem_zpowers u))
  let eS : S ≃* QuaternionGroup m := (Sylow.equiv P S).symm.trans e
  exact eq_of_mem_quaternion_subgroup_of_order_two eS huS htS hu ht

theorem involution_conjugate_of_quaternion_sylow
    {G : Type*} [Group G] [Finite G] (P : Sylow 2 G)
    {m : ℕ} [NeZero m] (e : P ≃* QuaternionGroup m)
    (t : G) (htP : t ∈ (P : Subgroup G)) (ht : orderOf t = 2)
    (u : G) (hu : orderOf u = 2) :
    ∃ g : G, g * u * g⁻¹ = t := by
  classical
  have hzu : IsPGroup 2 (Subgroup.zpowers u) := by
    apply IsPGroup.of_card
    exact (Nat.card_zpowers u).trans (hu.trans (pow_one 2).symm)
  obtain ⟨S, hS⟩ := hzu.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G S P
  refine ⟨g, ?_⟩
  have hguP : g * u * g⁻¹ ∈ (P : Subgroup G) := by
    rw [← hg]
    change (MulAut.conj g) u ∈ (MulAut.conj g) • (S : Subgroup G)
    exact Subgroup.smul_mem_pointwise_smul u (MulAut.conj g) S
      (hS (Subgroup.mem_zpowers u))
  have hgu : orderOf (g * u * g⁻¹) = 2 := by
    calc
      orderOf (g * u * g⁻¹) = orderOf ((MulAut.conj g) u) := by rfl
      _ = orderOf u := (MulAut.conj g).orderOf_eq u
      _ = 2 := hu
  exact eq_of_mem_quaternion_subgroup_of_order_two e hguP htP hgu ht

theorem eq_of_order_two_of_commute_quaternion_sylow_involution
    {G : Type*} [Group G] [Finite G] (P : Sylow 2 G)
    {m : ℕ} [NeZero m] (e : P ≃* QuaternionGroup m)
    (t : G) (htP : t ∈ (P : Subgroup G)) (ht : orderOf t = 2)
    (x : G) (hx : orderOf x = 2) (hcomm : x * t = t * x) :
    x = t := by
  obtain ⟨g, hg⟩ := involution_conjugate_of_quaternion_sylow P e t htP ht x hx
  have hx_as_conj : g⁻¹ * t * (g⁻¹)⁻¹ = x := by
    rw [← hg]
    group
  have hisolated := quaternion_sylow_involution_isolated P e t ht
  simpa only [hx_as_conj] using hisolated g⁻¹ (by simpa only [hx_as_conj] using hcomm)

theorem normalizer_centralizer_quaternion_sylow_involution
    {G : Type*} [Group G] [Finite G] (P : Sylow 2 G)
    {m : ℕ} [NeZero m] (e : P ≃* QuaternionGroup m)
    (t : G) (htP : t ∈ (P : Subgroup G)) (ht : orderOf t = 2) :
    Subgroup.normalizer (Subgroup.centralizer {t} : Set G) =
      Subgroup.centralizer {t} := by
  apply le_antisymm
  · intro g hg
    have htC : t ∈ Subgroup.centralizer {t} := by
      rw [(Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _))]
    have hconjC : g * t * g⁻¹ ∈ Subgroup.centralizer {t} :=
      (Subgroup.mem_normalizer_iff.mp hg t).mp htC
    have hconj_order : orderOf (g * t * g⁻¹) = 2 := by
      calc
        orderOf (g * t * g⁻¹) = orderOf ((MulAut.conj g) t) := by rfl
        _ = orderOf t := (MulAut.conj g).orderOf_eq t
        _ = 2 := ht
    have hconj : g * t * g⁻¹ = t :=
      eq_of_order_two_of_commute_quaternion_sylow_involution P e t htP ht
        (g * t * g⁻¹) hconj_order
        ((Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _)).mp hconjC)
    rw [(Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _))]
    exact mul_inv_eq_iff_eq_mul.mp hconj
  · exact Subgroup.le_normalizer

theorem conjugacy_commutator_order_odd
    {G : Type*} [Group G] [Finite G] (P : Sylow 2 G)
    {m : ℕ} [NeZero m] (e : P ≃* QuaternionGroup m)
    (t : G) (htP : t ∈ (P : Subgroup G)) (ht : orderOf t = 2)
    (g : G) : Odd (orderOf (g * t * g⁻¹ * t⁻¹)) := by
  let u := g * t * g⁻¹
  have hu : orderOf u = 2 := by
    calc
      orderOf u = orderOf ((MulAut.conj g) t) := by rfl
      _ = orderOf t := (MulAut.conj g).orderOf_eq t
      _ = 2 := ht
  have ht_inv : t⁻¹ = t := inv_eq_self_of_orderOf_eq_two ht
  have ht_sq : t * t = 1 := by
    simpa only [pow_two] using (show t ^ 2 = 1 by rw [← ht]; exact pow_orderOf_eq_one t)
  let r := u * t
  rw [ht_inv]
  change Odd (orderOf r)
  by_contra hodd
  have htwo : 2 ∣ orderOf r := by
    rwa [Nat.not_odd_iff_even, even_iff_two_dvd] at hodd
  have hr_ne : orderOf r ≠ 0 := (orderOf_pos r).ne'
  let z := r ^ (orderOf r / 2)
  have hz : orderOf z = 2 := orderOf_pow_orderOf_div hr_ne htwo
  have htr_inv : t * r * t⁻¹ = r⁻¹ := by
    dsimp only [r]
    rw [mul_inv_rev, ht_inv, inv_eq_self_of_orderOf_eq_two hu]
    simp [mul_assoc, ht_sq]
  have htz_inv : t * z * t⁻¹ = z⁻¹ := by
    change (MulAut.conj t) (r ^ (orderOf r / 2)) = (r ^ (orderOf r / 2))⁻¹
    rw [map_pow, show (MulAut.conj t) r = r⁻¹ from htr_inv, inv_pow]
  have htz : Commute t z := by
    apply (mul_inv_eq_iff_eq_mul.mp _)
    simpa only [inv_eq_self_of_orderOf_eq_two hz] using htz_inv
  have hisolated := quaternion_sylow_involution_isolated P e t ht
  obtain ⟨a, ha⟩ := involution_conjugate_of_quaternion_sylow P e t htP ht z hz
  have hz_as_conj : a⁻¹ * t * (a⁻¹)⁻¹ = z := by
    rw [← ha]
    group
  have hz_eq : z = t := by
    have hcomm : (a⁻¹ * t * (a⁻¹)⁻¹) * t = t * (a⁻¹ * t * (a⁻¹)⁻¹) := by
      simpa only [hz_as_conj] using htz.symm.eq
    simpa only [hz_as_conj] using hisolated a⁻¹ hcomm
  have hzr : Commute z r := (Commute.refl r).pow_left (orderOf r / 2)
  have htr : Commute t r := hz_eq ▸ hzr
  have hut : u * t = t * u := by
    have h := htr.eq
    dsimp [r] at h
    calc
      u * t = t * (t * (u * t)) := by rw [← mul_assoc, ht_sq, one_mul]
      _ = t * ((u * t) * t) := by rw [h]
      _ = t * u := by rw [mul_assoc, ht_sq, mul_one]
  have hu_eq : u = t := by
    apply hisolated g
    simpa only [u] using hut
  have hr_one : r = 1 := by
    dsimp [r]
    rw [hu_eq]
    exact ht_sq
  rw [hr_one, orderOf_one] at htwo
  omega

theorem conjugacy_commutator_inverted_by_involution
    {G : Type*} [Group G] (t : G) (ht : orderOf t = 2) (g : G) :
    t * (g * t * g⁻¹ * t⁻¹) * t⁻¹ = (g * t * g⁻¹ * t⁻¹)⁻¹ := by
  have ht_inv : t⁻¹ = t := inv_eq_self_of_orderOf_eq_two ht
  have ht_sq : t * t = 1 := by
    simpa only [pow_two] using (show t ^ 2 = 1 by rw [← ht]; exact pow_orderOf_eq_one t)
  simp only [ht_inv, mul_inv_rev, inv_inv, mul_assoc, ht_sq, mul_one]

theorem mem_conjugacy_commutator_set_iff_inverted
    {G : Type*} [Group G] [Finite G] (P : Sylow 2 G)
    {m : ℕ} [NeZero m] (e : P ≃* QuaternionGroup m)
    (t : G) (htP : t ∈ (P : Subgroup G)) (ht : orderOf t = 2)
    (x : G) :
    (∃ g : G, x = g * t * g⁻¹ * t⁻¹) ↔
      t * x * t⁻¹ = x⁻¹ ∧ x ≠ t := by
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨conjugacy_commutator_inverted_by_involution t ht g, ?_⟩
    intro hcomm_eq
    have hodd := conjugacy_commutator_order_odd P e t htP ht g
    rw [hcomm_eq, ht] at hodd
    norm_num at hodd
  · rintro ⟨hinv, hxt⟩
    have ht_inv : t⁻¹ = t := inv_eq_self_of_orderOf_eq_two ht
    have ht_sq : t * t = 1 := by
      simpa only [pow_two] using (show t ^ 2 = 1 by rw [← ht]; exact pow_orderOf_eq_one t)
    have hinv' : t * x * t = x⁻¹ := by simpa only [ht_inv] using hinv
    let u := x * t
    have hu_sq : u ^ 2 = 1 := by
      calc
        u ^ 2 = x * (t * x * t) := by simp only [u, pow_two, mul_assoc]
        _ = x * x⁻¹ := by rw [hinv']
        _ = 1 := mul_inv_cancel x
    have hu_ne : u ≠ 1 := by
      intro hu
      apply hxt
      have hx : x = t⁻¹ := by
        apply (mul_eq_one_iff_eq_inv).mp
        simpa only [u] using hu
      simpa only [ht_inv] using hx
    have hu : orderOf u = 2 := orderOf_eq_prime hu_sq hu_ne
    obtain ⟨g, hg⟩ := involution_conjugate_of_quaternion_sylow P e t htP ht u hu
    refine ⟨g⁻¹, ?_⟩
    have hu_eq : g⁻¹ * t * (g⁻¹)⁻¹ = u := by
      rw [← hg]
      group
    calc
      x = u * t⁻¹ := by simp only [u, ht_inv, mul_assoc, ht_sq, mul_one]
      _ = g⁻¹ * t * (g⁻¹)⁻¹ * t⁻¹ := by rw [hu_eq]

theorem odd_card_iff_forall_orderOf_ne_two
    {H : Type*} [Group H] [Finite H] :
    Odd (Nat.card H) ↔ ∀ x : H, orderOf x ≠ 2 := by
  constructor
  · intro hodd x hx
    exact hodd.not_two_dvd_nat (hx ▸ orderOf_dvd_natCard x)
  · intro h
    letI := Fintype.ofFinite H
    by_contra hodd
    rw [Nat.not_odd_iff_even, even_iff_two_dvd, Nat.card_eq_fintype_card] at hodd
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card 2 hodd
    exact h x hx

theorem card_sup_eq_card_mul_card_map
    {G : Type*} [Group G] (H K : Subgroup G) [K.Normal] :
    Nat.card ((H ⊔ K) : Subgroup G) =
      Nat.card K * Nat.card (H.map (QuotientGroup.mk' K)) := by
  change Nat.card (↑(H ⊔ K) : Set G) =
    Nat.card K * Nat.card (↑(H.map (QuotientGroup.mk' K)) : Set (G ⧸ K))
  rw [Subgroup.mul_normal, Subgroup.card_mul_eq_card_subgroup_mul_card_quotient]
  rfl

theorem odd_card_sup_of_normal
    {G : Type*} [Group G] [Finite G] (H K : Subgroup G)
    [H.Normal] [K.Normal] (hH : Odd (Nat.card H)) (hK : Odd (Nat.card K)) :
    Odd (Nat.card ((H ⊔ K) : Subgroup G)) := by
  rw [card_sup_eq_card_mul_card_map]
  exact hK.mul (Odd.of_dvd_nat hH (Subgroup.card_map_dvd H (QuotientGroup.mk' K)))

theorem odd_card_oddCore
    {G : Type*} [Group G] [Finite G] :
    Odd (Nat.card (oddCore G)) := by
  classical
  let S : Set (Subgroup G) := {N | N.Normal ∧ Odd (Nat.card N)}
  letI : Fintype S := Fintype.ofFinite S
  have hfin : ∀ s : Finset S,
      (s.sup fun N => (N : Subgroup G)).Normal ∧
        Odd (Nat.card ((s.sup fun N => (N : Subgroup G)) : Subgroup G)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert N s hNs ih =>
        letI : (N : Subgroup G).Normal := N.property.1
        letI : (s.sup fun M => (M : Subgroup G)).Normal := ih.1
        rw [Finset.sup_insert]
        exact ⟨inferInstance, odd_card_sup_of_normal _ _ N.property.2 ih.2⟩
  change Odd (Nat.card (sSup S : Subgroup G))
  rw [sSup_eq_iSup' S, ← Finset.sup_univ_eq_iSup]
  exact (hfin Finset.univ).2

theorem odd_card_comap_quotient
    {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (hNodd : Odd (Nat.card N))
    (M : Subgroup (G ⧸ N)) [M.Normal] (hModd : Odd (Nat.card M)) :
    Odd (Nat.card (M.comap (QuotientGroup.mk' N))) := by
  apply odd_card_iff_forall_orderOf_ne_two.mpr
  intro x hx
  have hxG : orderOf (x : G) = 2 := by
    rwa [Subgroup.orderOf_coe]
  have hqx_ne : orderOf (QuotientGroup.mk' N (x : G)) ≠ 2 := by
    have h := odd_card_iff_forall_orderOf_ne_two.mp hModd
      (⟨QuotientGroup.mk' N (x : G), x.property⟩ : M)
    simpa only [← Subgroup.orderOf_coe] using h
  have hdiv : orderOf (QuotientGroup.mk' N (x : G)) ∣ 2 := by
    simpa only [hxG] using orderOf_map_dvd (QuotientGroup.mk' N) (x : G)
  have hle : orderOf (QuotientGroup.mk' N (x : G)) ≤ 2 :=
    Nat.le_of_dvd (by norm_num) hdiv
  have hord : orderOf (QuotientGroup.mk' N (x : G)) = 1 := by
    have hpos := orderOf_pos (QuotientGroup.mk' N (x : G))
    omega
  have hqx : QuotientGroup.mk' N (x : G) = 1 := orderOf_eq_one_iff.mp hord
  have hxN : (x : G) ∈ N := by
    have hxker : (x : G) ∈ (QuotientGroup.mk' N).ker := by
      rw [MonoidHom.mem_ker]
      exact hqx
    simpa only [QuotientGroup.ker_mk'] using hxker
  have hne := odd_card_iff_forall_orderOf_ne_two.mp hNodd (⟨x, hxN⟩ : N)
  apply hne
  rw [← Subgroup.orderOf_coe]
  exact hxG

theorem oddCore_quotient_oddCore_eq_bot
    {G : Type*} [Group G] [Finite G] :
    oddCore (G ⧸ oddCore G) = ⊥ := by
  change sSup {M : Subgroup (G ⧸ oddCore G) | M.Normal ∧ Odd (Nat.card M)} = ⊥
  rw [sSup_eq_bot]
  intro M hM
  rcases hM with ⟨hMnormal, hModd⟩
  letI : M.Normal := hMnormal
  let N := M.comap (QuotientGroup.mk' (oddCore G))
  letI : N.Normal := inferInstance
  have hNodd : Odd (Nat.card N) :=
    odd_card_comap_quotient (oddCore G) odd_card_oddCore M hModd
  have hNle : N ≤ oddCore G := by
    rw [oddCore]
    exact le_sSup ⟨inferInstance, hNodd⟩
  apply le_antisymm
  · intro y hy
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (oddCore G) y
    have hxN : x ∈ N := hy
    have hxO := hNle hxN
    rw [Subgroup.mem_bot]
    exact (QuotientGroup.eq_one_iff x).mpr hxO
  · exact bot_le

theorem disjoint_sylow_two_of_odd_card
    {G : Type*} [Group G] [Finite G] (P : Sylow 2 G)
    (N : Subgroup G) (hNodd : Odd (Nat.card N)) :
    Disjoint (P : Subgroup G) N := by
  rw [disjoint_iff]
  apply Subgroup.card_eq_one.mp
  exact (P.isPGroup.to_le inf_le_left).card_eq_or_dvd.resolve_right fun htwo =>
    hNodd.not_two_dvd_nat (htwo.trans (Subgroup.card_dvd_of_le inf_le_right))

theorem quotient_oddCore_quaternion_data
    {G : Type*} [Group G] [Finite G] (P : Sylow 2 G)
    {m : ℕ} [NeZero m] (e : P ≃* QuaternionGroup m)
    (t : G) (htP : t ∈ (P : Subgroup G)) (ht : orderOf t = 2) :
    ∃ (Q : Sylow 2 (G ⧸ oddCore G))
      (_ : Q ≃* QuaternionGroup m),
      QuotientGroup.mk' (oddCore G) t ∈ (Q : Subgroup (G ⧸ oddCore G)) ∧
      orderOf (QuotientGroup.mk' (oddCore G) t) = 2 ∧
      oddCore (G ⧸ oddCore G) = ⊥ := by
  let q := QuotientGroup.mk' (oddCore G)
  let Q : Sylow 2 (G ⧸ oddCore G) :=
    P.mapSurjective (QuotientGroup.mk'_surjective (oddCore G))
  let f : P →* Q := q.subgroupMap P
  have hf_injective : Function.Injective f := by
    change Function.Injective (q.subgroupMap (P : Subgroup G))
    have hdis : Disjoint (P : Subgroup G) (oddCore G) :=
      disjoint_sylow_two_of_odd_card P (oddCore G) odd_card_oddCore
    rw [← MonoidHom.ker_eq_bot_iff, P.ker_subgroupMap q, QuotientGroup.ker_mk',
      Subgroup.subgroupOf_eq_bot]
    exact hdis.symm
  have hf_surjective : Function.Surjective f := q.subgroupMap_surjective P
  let ePQ : P ≃* Q := MulEquiv.ofBijective f ⟨hf_injective, hf_surjective⟩
  let eQ : Q ≃* QuaternionGroup m := ePQ.symm.trans e
  refine ⟨Q, eQ, ?_, ?_, oddCore_quotient_oddCore_eq_bot⟩
  · exact Subgroup.mem_map_of_mem q htP
  · have ht_not : t ∉ oddCore G := by
      intro htO
      have hne := odd_card_iff_forall_orderOf_ne_two.mp odd_card_oddCore
        (⟨t, htO⟩ : oddCore G)
      apply hne
      rw [← Subgroup.orderOf_coe]
      exact ht
    have ht_ne : q t ≠ 1 := by
      intro hqt
      apply ht_not
      exact (QuotientGroup.eq_one_iff t).mp hqt
    have ht_sq : t ^ 2 = 1 := by
      rw [← ht]
      exact pow_orderOf_eq_one t
    have hqt_sq : (q t) ^ 2 = 1 := by
      rw [← map_pow, ht_sq, map_one]
    exact orderOf_eq_prime hqt_sq ht_ne

theorem exists_nontrivial_commutative_characteristic_subgroup_of_solvable
    {G : Type*} [Group G] [Finite G] [Nontrivial G] [Group.IsSolvable G] :
    ∃ A : Subgroup G, A.Characteristic ∧ A ≠ ⊥ ∧ IsMulCommutative A := by
  classical
  let hsolv : ∃ n : ℕ, Subgroup.derivedSeries G n = ⊥ :=
    (inferInstance : Group.IsSolvable G).solvable
  let n := Nat.find hsolv
  have hn : Subgroup.derivedSeries G n = ⊥ := Nat.find_spec hsolv
  have hnpos : 0 < n := by
    by_contra hnpos
    have hnzero : n = 0 := Nat.eq_zero_of_not_pos hnpos
    rw [hnzero, Subgroup.derivedSeries_zero] at hn
    exact top_ne_bot hn
  let A := Subgroup.derivedSeries G (n - 1)
  have hAne : A ≠ ⊥ := by
    intro hA
    have hmin := Nat.find_min hsolv (show n - 1 < Nat.find hsolv by
      change n - 1 < n
      omega)
    apply hmin
    simpa only [A] using hA
  have hpred : n - 1 + 1 = n := Nat.sub_add_cancel hnpos
  have hcomm : ⁅A, A⁆ = ⊥ := by
    change ⁅Subgroup.derivedSeries G (n - 1), Subgroup.derivedSeries G (n - 1)⁆ = ⊥
    rw [← Subgroup.derivedSeries_succ, hpred]
    exact hn
  have hAcomm : IsMulCommutative A := by
    apply (commutator_eq_bot_iff A).mp
    rw [← Subgroup.map_subtype_inj, Subgroup.map_subtype_commutator, Subgroup.map_bot]
    exact hcomm
  exact ⟨A, inferInstance, hAne, hAcomm⟩

theorem exists_nontrivial_commutative_normal_subgroup_of_solvable
    {G : Type*} [Group G] [Finite G] [Nontrivial G] [Group.IsSolvable G] :
    ∃ A : Subgroup G, A.Normal ∧ A ≠ ⊥ ∧ IsMulCommutative A := by
  classical
  let hsolv : ∃ n : ℕ, Subgroup.derivedSeries G n = ⊥ :=
    (inferInstance : Group.IsSolvable G).solvable
  let n := Nat.find hsolv
  have hn : Subgroup.derivedSeries G n = ⊥ := Nat.find_spec hsolv
  have hnpos : 0 < n := by
    by_contra hnpos
    have hnzero : n = 0 := Nat.eq_zero_of_not_pos hnpos
    rw [hnzero, Subgroup.derivedSeries_zero] at hn
    exact top_ne_bot hn
  let A := Subgroup.derivedSeries G (n - 1)
  have hAne : A ≠ ⊥ := by
    intro hA
    have hmin := Nat.find_min hsolv (show n - 1 < Nat.find hsolv by
      change n - 1 < n
      omega)
    apply hmin
    simpa only [A] using hA
  have hpred : n - 1 + 1 = n := Nat.sub_add_cancel hnpos
  have hcomm : ⁅A, A⁆ = ⊥ := by
    change ⁅Subgroup.derivedSeries G (n - 1), Subgroup.derivedSeries G (n - 1)⁆ = ⊥
    rw [← Subgroup.derivedSeries_succ, hpred]
    exact hn
  have hAcomm : IsMulCommutative A := by
    apply (commutator_eq_bot_iff A).mp
    rw [← Subgroup.map_subtype_inj, Subgroup.map_subtype_commutator, Subgroup.map_bot]
    exact hcomm
  exact ⟨A, Subgroup.derivedSeries_normal G (n - 1), hAne, hAcomm⟩

theorem mem_center_of_solvable_of_oddCore_eq_bot
    {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]
    (P : Sylow 2 G) {m : ℕ} [NeZero m] (e : P ≃* QuaternionGroup m)
    (t : G) (htP : t ∈ (P : Subgroup G)) (ht : orderOf t = 2)
    (hO : oddCore G = ⊥) :
    t ∈ Subgroup.center G := by
  classical
  have ht_ne : t ≠ 1 := by
    intro ht_one
    rw [ht_one, orderOf_one] at ht
    norm_num at ht
  letI : Nontrivial G := ⟨⟨t, 1, ht_ne⟩⟩
  obtain ⟨A, hAnormal, hAne, hAcomm⟩ :=
    exists_nontrivial_commutative_normal_subgroup_of_solvable (G := G)
  letI : A.Normal := hAnormal
  have hA_not_odd : ¬Odd (Nat.card A) := by
    intro hAodd
    have hAle : A ≤ oddCore G := by
      rw [oddCore]
      exact le_sSup ⟨hAnormal, hAodd⟩
    apply hAne
    exact le_bot_iff.mp (hO ▸ hAle)
  have hex : ∃ x : A, orderOf x = 2 := by
    by_contra hex
    apply hA_not_odd
    apply odd_card_iff_forall_orderOf_ne_two.mpr
    intro x hx
    exact hex ⟨x, hx⟩
  obtain ⟨x, hx⟩ := hex
  have hxG : orderOf (x : G) = 2 := by
    rwa [Subgroup.orderOf_coe]
  obtain ⟨g, hg⟩ := involution_conjugate_of_quaternion_sylow P e t htP ht x hxG
  have htA : t ∈ A := by
    rw [← hg]
    exact hAnormal.conj_mem x x.property g
  rw [Subgroup.mem_center_iff]
  intro y
  apply mul_inv_eq_iff_eq_mul.mp
  apply quaternion_sylow_involution_isolated P e t ht y
  have hytyA : y * t * y⁻¹ ∈ A := hAnormal.conj_mem t htA y
  let uA : A := ⟨y * t * y⁻¹, hytyA⟩
  let tA : A := ⟨t, htA⟩
  exact congrArg Subtype.val (hAcomm.is_comm.comm uA tA)

theorem mem_center_of_solvable_normal_of_oddCore_eq_bot
    {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) {m : ℕ} [NeZero m] (e : P ≃* QuaternionGroup m)
    (t : G) (htP : t ∈ (P : Subgroup G)) (ht : orderOf t = 2)
    (hO : oddCore G = ⊥)
    (N : Subgroup G) [N.Normal] [Group.IsSolvable N] (hNne : N ≠ ⊥) :
    t ∈ Subgroup.center G := by
  classical
  have hN_nontrivial : Nontrivial N := N.nontrivial_iff_ne_bot.mpr hNne
  letI : Nontrivial N := hN_nontrivial
  obtain ⟨A, hAchar, hAne, hAcomm⟩ :=
    exists_nontrivial_commutative_characteristic_subgroup_of_solvable (G := N)
  letI : A.Characteristic := hAchar
  letI : IsMulCommutative A := hAcomm
  let B : Subgroup G := A.map N.subtype
  letI : B.Normal := inferInstance
  have hBcomm : IsMulCommutative B := inferInstance
  have hBne : B ≠ ⊥ := by
    intro hB
    apply hAne
    apply (A.map_eq_bot_iff_of_injective N.subtype_injective).mp
    simpa only [B] using hB
  have hB_not_odd : ¬Odd (Nat.card B) := by
    intro hBodd
    have hBle : B ≤ oddCore G := by
      rw [oddCore]
      exact le_sSup ⟨inferInstance, hBodd⟩
    apply hBne
    exact le_bot_iff.mp (hO ▸ hBle)
  have hex : ∃ x : B, orderOf x = 2 := by
    by_contra hex
    apply hB_not_odd
    apply odd_card_iff_forall_orderOf_ne_two.mpr
    intro x hx
    exact hex ⟨x, hx⟩
  obtain ⟨x, hx⟩ := hex
  have hxG : orderOf (x : G) = 2 := by
    rwa [Subgroup.orderOf_coe]
  obtain ⟨g, hg⟩ := involution_conjugate_of_quaternion_sylow P e t htP ht x hxG
  have htB : t ∈ B := by
    rw [← hg]
    exact (inferInstance : B.Normal).conj_mem x x.property g
  rw [Subgroup.mem_center_iff]
  intro y
  apply mul_inv_eq_iff_eq_mul.mp
  apply quaternion_sylow_involution_isolated P e t ht y
  have hytyB : y * t * y⁻¹ ∈ B :=
    (inferInstance : B.Normal).conj_mem t htB y
  let uB : B := ⟨y * t * y⁻¹, hytyB⟩
  let tB : B := ⟨t, htB⟩
  exact congrArg Subtype.val (hBcomm.is_comm.comm uB tB)

theorem normalCore_centralizer_eq_bot_of_oddCore_eq_bot_of_not_mem_center
    {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) {m : ℕ} [NeZero m] (e : P ≃* QuaternionGroup m)
    (t : G) (htP : t ∈ (P : Subgroup G)) (ht : orderOf t = 2)
    (hO : oddCore G = ⊥) (hnot : t ∉ Subgroup.center G) :
    (Subgroup.centralizer {t}).normalCore = ⊥ := by
  let C := Subgroup.centralizer {t}
  let K := C.normalCore
  have hKodd : Odd (Nat.card K) := by
    apply odd_card_iff_forall_orderOf_ne_two.mpr
    intro x hx
    have hxG : orderOf (x : G) = 2 := by
      rwa [Subgroup.orderOf_coe]
    have hxC : (x : G) ∈ C := C.normalCore_le x.property
    have hxt : (x : G) = t :=
      eq_of_order_two_of_commute_quaternion_sylow_involution P e t htP ht x hxG
        ((Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _)).mp hxC)
    have htK : t ∈ K := hxt ▸ x.property
    apply hnot
    rw [Subgroup.mem_center_iff]
    intro g
    apply mul_inv_eq_iff_eq_mul.mp
    apply quaternion_sylow_involution_isolated P e t ht g
    have hconjK : g * t * g⁻¹ ∈ K :=
      (inferInstance : K.Normal).conj_mem t htK g
    exact (Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _)).mp (C.normalCore_le hconjK)
  have hKle : K ≤ oddCore G := by
    rw [oddCore]
    exact le_sSup ⟨inferInstance, hKodd⟩
  exact le_bot_iff.mp (hO ▸ hKle)

theorem quaternion_sylow_involution_fixed_coset_iff
    {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) {m : ℕ} [NeZero m] (e : P ≃* QuaternionGroup m)
    (t : G) (ht : orderOf t = 2)
    (q : G ⧸ Subgroup.centralizer {t}) :
    t • q = q ↔ q = ((1 : G) : G ⧸ Subgroup.centralizer {t}) := by
  let C := Subgroup.centralizer {t}
  constructor
  · intro hq
    revert hq
    refine QuotientGroup.induction_on q ?_
    intro g hfix
    change ((t * g : G) : G ⧸ C) = (g : G ⧸ C) at hfix
    have ht_inv : t⁻¹ = t := inv_eq_self_of_orderOf_eq_two ht
    have hconjC : g⁻¹ * t * g ∈ C := by
      have hmem := QuotientGroup.eq.mp hfix
      simpa only [mul_inv_rev, inv_inv, mul_assoc, ht_inv] using hmem
    have hconj : g⁻¹ * t * g = t := by
      have h := quaternion_sylow_involution_isolated P e t ht g⁻¹ (by
        simpa only [inv_inv] using (Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _)).mp hconjC)
      simpa only [inv_inv] using h
    have hgC : g ∈ C := by
      rw [(Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _))]
      have htg : t * g = g * t := by
        calc
          t * g = g * (g⁻¹ * t * g) := by group
          _ = g * t := by rw [hconj]
      exact htg.symm
    rw [QuotientGroup.eq]
    simpa using C.inv_mem hgC
  · intro hq
    subst q
    rw [MulAction.Quotient.smul_mk]
    simp only [smul_eq_mul, mul_one]
    rw [QuotientGroup.eq]
    simp [(Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _))]

theorem pow_half_orderOf_eq_quaternion_sylow_involution
    {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) {m : ℕ} [NeZero m] (e : P ≃* QuaternionGroup m)
    (t : G) (htP : t ∈ (P : Subgroup G)) (ht : orderOf t = 2)
    (x : G) (hxP : x ∈ (P : Subgroup G)) (hxne : x ≠ 1) :
    x ^ (orderOf x / 2) = t := by
  have hxPne : (⟨x, hxP⟩ : P) ≠ 1 := by
    intro h
    apply hxne
    exact Subtype.ext_iff.mp h
  have htwoP : 2 ∣ orderOf (⟨x, hxP⟩ : P) := P.2.dvd_orderOf hxPne
  have htwo : 2 ∣ orderOf x := by
    rw [Subgroup.orderOf_mk x hxP] at htwoP
    exact htwoP
  have hxpow : orderOf (x ^ (orderOf x / 2)) = 2 :=
    orderOf_pow_orderOf_div (orderOf_pos x).ne' htwo
  exact eq_of_mem_quaternion_subgroup_of_order_two e
    (P.pow_mem hxP (orderOf x / 2)) htP hxpow ht

theorem quaternion_sylow_nontrivial_fixed_coset_iff
    {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) {m : ℕ} [NeZero m] (e : P ≃* QuaternionGroup m)
    (t : G) (htP : t ∈ (P : Subgroup G)) (ht : orderOf t = 2)
    (x : G) (hxP : x ∈ (P : Subgroup G)) (hxne : x ≠ 1)
    (q : G ⧸ Subgroup.centralizer {t}) :
    x • q = q ↔ q = ((1 : G) : G ⧸ Subgroup.centralizer {t}) := by
  let C := Subgroup.centralizer {t}
  have hxpow : x ^ (orderOf x / 2) = t :=
    pow_half_orderOf_eq_quaternion_sylow_involution P e t htP ht x hxP hxne
  constructor
  · intro hxq
    apply (quaternion_sylow_involution_fixed_coset_iff P e t ht q).mp
    have hpowfix : ∀ k : ℕ, x ^ k • q = q := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, mul_smul, hxq, ih]
    exact (congrArg (fun g : G => g • q) hxpow).symm.trans (hpowfix _)
  · intro hq
    subst q
    rw [MulAction.Quotient.smul_mk]
    simp only [smul_eq_mul, mul_one]
    rw [QuotientGroup.eq]
    have hxC : x ∈ C := quaternion_sylow_le_centralizer e t htP ht hxP
    simpa only [mul_one, C] using C.inv_mem hxC

theorem stabilizer_quaternion_sylow_coset_eq_bot_of_ne
    {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) {m : ℕ} [NeZero m] (e : P ≃* QuaternionGroup m)
    (t : G) (htP : t ∈ (P : Subgroup G)) (ht : orderOf t = 2)
    (q : G ⧸ Subgroup.centralizer {t})
    (hq : q ≠ ((1 : G) : G ⧸ Subgroup.centralizer {t})) :
    MulAction.stabilizer P q = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [MulAction.mem_stabilizer_iff] at hx
  rw [Subgroup.mem_bot]
  apply Subtype.ext
  by_contra hxne
  apply hq
  apply (quaternion_sylow_nontrivial_fixed_coset_iff P e t htP ht
    (x : G) x.property hxne q).mp
  exact hx

theorem fixedPoints_quaternion_sylow_cosets_eq_singleton
    {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) {m : ℕ} [NeZero m] (e : P ≃* QuaternionGroup m)
    (t : G) (htP : t ∈ (P : Subgroup G)) (ht : orderOf t = 2) :
    MulAction.fixedPoints P (G ⧸ Subgroup.centralizer {t}) =
      {((1 : G) : G ⧸ Subgroup.centralizer {t})} := by
  ext q
  rw [Set.mem_singleton_iff]
  constructor
  · intro hq
    have htq := hq (⟨t, htP⟩ : P)
    exact (quaternion_sylow_involution_fixed_coset_iff P e t ht q).mp htq
  · intro hq
    subst q
    rw [MulAction.mem_fixedPoints]
    intro x
    change (x : G) • ((1 : G) : G ⧸ Subgroup.centralizer {t}) =
      ((1 : G) : G ⧸ Subgroup.centralizer {t})
    by_cases hx : (x : G) = 1
    · simp only [hx, one_smul]
    · exact (quaternion_sylow_nontrivial_fixed_coset_iff P e t htP ht
        (x : G) x.property hx _).mpr rfl

theorem ncard_orbit_quaternion_sylow_coset_of_ne
    {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) {m : ℕ} [NeZero m] (e : P ≃* QuaternionGroup m)
    (t : G) (htP : t ∈ (P : Subgroup G)) (ht : orderOf t = 2)
    (q : G ⧸ Subgroup.centralizer {t})
    (hq : q ≠ ((1 : G) : G ⧸ Subgroup.centralizer {t})) :
    (MulAction.orbit P q).ncard = Nat.card P := by
  rw [← MulAction.index_stabilizer P q,
    stabilizer_quaternion_sylow_coset_eq_bot_of_ne P e t htP ht q hq,
    Subgroup.index_bot]

theorem involution_conjugate_in_normal_subgroup_of_quaternion_sylow
    {G : Type*} [Group G] [Finite G] (P : Sylow 2 G)
    {m : ℕ} [NeZero m] (e : P ≃* QuaternionGroup m)
    (t : G) (ht : orderOf t = 2)
    (K : Subgroup G) [K.Normal] (htK : t ∈ K)
    (u : G) (huK : u ∈ K) (hu : orderOf u = 2) :
    ∃ k : K, (k : G) * u * (k : G)⁻¹ = t := by
  let uK : K := ⟨u, huK⟩
  let tK : K := ⟨t, htK⟩
  have huK_order : orderOf uK = 2 := by
    rw [← Subgroup.orderOf_coe]
    exact hu
  have htK_order : orderOf tK = 2 := by
    rw [← Subgroup.orderOf_coe]
    exact ht
  have hzu : IsPGroup 2 (Subgroup.zpowers uK) := by
    apply IsPGroup.of_card
    exact (Nat.card_zpowers uK).trans (huK_order.trans (pow_one 2).symm)
  have hzt : IsPGroup 2 (Subgroup.zpowers tK) := by
    apply IsPGroup.of_card
    exact (Nat.card_zpowers tK).trans (htK_order.trans (pow_one 2).symm)
  obtain ⟨S, hS⟩ := hzu.exists_le_sylow
  obtain ⟨T, hT⟩ := hzt.exists_le_sylow
  obtain ⟨k, hk⟩ := MulAction.exists_smul_eq K S T
  have hkuT : k * uK * k⁻¹ ∈ (T : Subgroup K) := by
    rw [← hk]
    change (MulAut.conj k) uK ∈ (MulAut.conj k) • (S : Subgroup K)
    exact Subgroup.smul_mem_pointwise_smul uK (MulAut.conj k) S
      (hS (Subgroup.mem_zpowers uK))
  have htT : tK ∈ (T : Subgroup K) :=
    hT (Subgroup.mem_zpowers tK)
  obtain ⟨U, hU⟩ := Sylow.exists_comap_subtype_eq T
  let eU : U ≃* QuaternionGroup m := (Sylow.equiv P U).symm.trans e
  have hkuU : (k : G) * u * (k : G)⁻¹ ∈ (U : Subgroup G) := by
    have hkuComap : k * uK * k⁻¹ ∈ U.comap K.subtype := by
      rw [hU]
      exact hkuT
    exact hkuComap
  have htU : t ∈ (U : Subgroup G) := by
    have htComap : tK ∈ U.comap K.subtype := by
      rw [hU]
      exact htT
    exact htComap
  have hku_order : orderOf ((k : G) * u * (k : G)⁻¹) = 2 := by
    calc
      orderOf ((k : G) * u * (k : G)⁻¹) =
          orderOf ((MulAut.conj (k : G)) u) := by rfl
      _ = orderOf u := (MulAut.conj (k : G)).orderOf_eq u
      _ = 2 := hu
  exact ⟨k, eq_of_mem_quaternion_subgroup_of_order_two
    eU hkuU htU hku_order ht⟩

theorem normal_subgroup_sup_centralizer_quaternion_involution_eq_top
    {G : Type*} [Group G] [Finite G] (P : Sylow 2 G)
    {m : ℕ} [NeZero m] (e : P ≃* QuaternionGroup m)
    (t : G) (ht : orderOf t = 2)
    (K : Subgroup G) [K.Normal] (htK : t ∈ K) :
    K ⊔ Subgroup.centralizer {t} = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have hconjK : g * t * g⁻¹ ∈ K :=
    (inferInstance : K.Normal).conj_mem t htK g
  have hconj_order : orderOf (g * t * g⁻¹) = 2 := by
    calc
      orderOf (g * t * g⁻¹) = orderOf ((MulAut.conj g) t) := by rfl
      _ = orderOf t := (MulAut.conj g).orderOf_eq t
      _ = 2 := ht
  obtain ⟨k, hk⟩ :=
    involution_conjugate_in_normal_subgroup_of_quaternion_sylow
      P e t ht K htK (g * t * g⁻¹) hconjK hconj_order
  have hkgC : (k : G) * g ∈ Subgroup.centralizer {t} := by
    rw [(Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _))]
    apply mul_inv_eq_iff_eq_mul.mp
    calc
      ((k : G) * g) * t * ((k : G) * g)⁻¹ =
          (k : G) * (g * t * g⁻¹) * (k : G)⁻¹ := by group
      _ = t := hk
  have hkinv : (k : G)⁻¹ ∈ K := K.inv_mem k.property
  rw [show g = (k : G)⁻¹ * ((k : G) * g) by group]
  exact (K ⊔ Subgroup.centralizer {t}).mul_mem
    ((le_sup_left : K ≤ K ⊔ Subgroup.centralizer {t}) hkinv)
    ((le_sup_right : Subgroup.centralizer {t} ≤
      K ⊔ Subgroup.centralizer {t}) hkgC)

theorem normal_subgroup_centralizer_coset_action_isPretransitive
    {G : Type*} [Group G] [Finite G] (P : Sylow 2 G)
    {m : ℕ} [NeZero m] (e : P ≃* QuaternionGroup m)
    (t : G) (ht : orderOf t = 2)
    (K : Subgroup G) [K.Normal] (htK : t ∈ K) :
    MulAction.IsPretransitive K (G ⧸ Subgroup.centralizer {t}) := by
  let C := Subgroup.centralizer {t}
  rw [MulAction.isPretransitive_iff_base (((1 : G) : G ⧸ C))]
  intro q
  refine QuotientGroup.induction_on q ?_
  intro g
  have hg : g ∈ K ⊔ C := by
    rw [normal_subgroup_sup_centralizer_quaternion_involution_eq_top
      P e t ht K htK]
    exact Subgroup.mem_top g
  change g ∈ (↑(K ⊔ C) : Set G) at hg
  rw [Subgroup.normal_mul] at hg
  rcases Set.mem_mul.mp hg with ⟨k, hk, c, hc, hkc⟩
  refine ⟨⟨k, hk⟩, ?_⟩
  change (k : G) • ((1 : G) : G ⧸ C) = (g : G ⧸ C)
  rw [MulAction.Quotient.smul_mk]
  simp only [smul_eq_mul, mul_one]
  rw [← hkc, QuotientGroup.eq]
  simpa [mul_assoc] using hc

theorem subgroup_toPermHom_injective
    {G X : Type*} [Group G] [MulAction G X]
    (K : Subgroup G)
    (h : Function.Injective (MulAction.toPermHom G X)) :
    Function.Injective (MulAction.toPermHom K X) := by
  intro x y hxy
  apply Subtype.ext
  apply h
  exact hxy

open scoped IsMulCommutative in
theorem not_isCyclic_sylow_of_perfect_of_mem_involution
    {G : Type*} [Group G] [Finite G] [Group.IsPerfect G]
    (P : Sylow 2 G) (t : G) (htP : t ∈ (P : Subgroup G))
    (ht : orderOf t = 2) :
    ¬IsCyclic P := by
  intro hPcyclic
  letI : IsCyclic P := hPcyclic
  have hminFac : (Nat.card G).minFac = 2 := by
    rw [Nat.minFac_eq_two_iff]
    rw [← ht]
    exact orderOf_dvd_natCard t
  let hnormalizer : Subgroup.normalizer (P : Subgroup G) ≤
      Subgroup.centralizer (P : Set G) :=
    hPcyclic.normalizer_le_centralizer hminFac
  let f : G →* P := MonoidHom.transferSylow P hnormalizer
  have hker : f.ker = ⊤ := by
    apply top_unique
    rw [← Group.IsPerfect.commutator_eq_top]
    exact Group.Abelianization.commutator_le_ker f
  have hcomplement : f.ker.IsComplement' P :=
    hPcyclic.isComplement' hminFac
  have hPbot : (P : Subgroup G) = ⊥ := by
    rw [hker] at hcomplement
    exact Subgroup.isComplement'_top_left.mp hcomplement
  have ht_one : t = 1 := Subgroup.mem_bot.mp (hPbot ▸ htP)
  rw [ht_one, orderOf_one] at ht
  norm_num at ht

theorem exists_not_isCyclic_sylow_containing_involution_of_perfect
    {G : Type*} [Group G] [Finite G] [Group.IsPerfect G]
    (t : G) (ht : orderOf t = 2) :
    ∃ P : Sylow 2 G, t ∈ (P : Subgroup G) ∧ ¬IsCyclic P := by
  let T : Subgroup G := Subgroup.zpowers t
  have hTcard : Nat.card T = 2 ^ 1 := by
    change Nat.card (Subgroup.zpowers t) = 2 ^ 1
    rw [Nat.card_zpowers t]
    simp [ht]
  have hTp : IsPGroup 2 T := IsPGroup.of_card hTcard
  obtain ⟨P, hTP⟩ := hTp.exists_le_sylow
  have htP : t ∈ (P : Subgroup G) := hTP (Subgroup.mem_zpowers t)
  exact ⟨P, htP,
    not_isCyclic_sylow_of_perfect_of_mem_involution P t htP ht⟩

theorem eq_involution_of_mem_sylow_subgroup_containing_quaternion_involution
    {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) {m : ℕ} [NeZero m]
    (e : P ≃* QuaternionGroup m)
    (t : G) (ht : orderOf t = 2)
    (K : Subgroup G) (htK : t ∈ K)
    (R : Sylow 2 K) (htR : (⟨t, htK⟩ : K) ∈ (R : Subgroup K))
    (x : R) (hx : orderOf x = 2) :
    x = (⟨⟨t, htK⟩, htR⟩ : R) := by
  let Rmap : Subgroup G := (R : Subgroup K).map K.subtype
  have hRmapP : IsPGroup 2 Rmap := R.isPGroup.map K.subtype
  obtain ⟨S, hRS⟩ := hRmapP.exists_le_sylow
  let eS : S ≃* QuaternionGroup m := (Sylow.equiv P S).symm.trans e
  have htS : t ∈ (S : Subgroup G) := by
    apply hRS
    exact ⟨⟨t, htK⟩, htR, rfl⟩
  have hxS : (x : G) ∈ (S : Subgroup G) := by
    apply hRS
    exact ⟨(x : K), x.property, rfl⟩
  have hxG : orderOf (x : G) = 2 := by
    calc
      orderOf (x : G) = orderOf (x : K) := Subgroup.orderOf_coe (x : K)
      _ = orderOf x := Subgroup.orderOf_coe x
      _ = 2 := hx
  have hxt : (x : G) = t :=
    eq_of_mem_quaternion_subgroup_of_order_two eS hxS htS hxG ht
  apply Subtype.ext
  apply Subtype.ext
  exact hxt

theorem exists_noncyclic_sylow_unique_involution_of_perfect_subgroup
    {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) {m : ℕ} [NeZero m]
    (e : P ≃* QuaternionGroup m)
    (t : G) (ht : orderOf t = 2)
    (K : Subgroup G) [Group.IsPerfect K] (htK : t ∈ K) :
    ∃ R : Sylow 2 K,
      ∃ htR : (⟨t, htK⟩ : K) ∈ (R : Subgroup K),
        ¬IsCyclic R ∧
          ∀ x : R, orderOf x = 2 → x = (⟨⟨t, htK⟩, htR⟩ : R) := by
  have htKorder : orderOf (⟨t, htK⟩ : K) = 2 := by
    rw [← Subgroup.orderOf_coe]
    exact ht
  obtain ⟨R, htR, hRnoncyclic⟩ :=
    exists_not_isCyclic_sylow_containing_involution_of_perfect
      (⟨t, htK⟩ : K) htKorder
  exact ⟨R, htR, hRnoncyclic, fun x hx =>
    eq_involution_of_mem_sylow_subgroup_containing_quaternion_involution
      P e t ht K htK R htR x hx⟩

theorem eq_of_mem_sylow_of_order_two_of_unique_involution
    {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) (t : G) (htP : t ∈ (P : Subgroup G))
    (hunique : ∀ x : P, orderOf x = 2 → x = (⟨t, htP⟩ : P))
    (S : Sylow 2 G) {x y : G} (hxS : x ∈ (S : Subgroup G))
    (hyS : y ∈ (S : Subgroup G)) (hx : orderOf x = 2)
    (hy : orderOf y = 2) :
    x = y := by
  let f : S ≃* P := (Sylow.equiv P S).symm
  have hfx : orderOf (f (⟨x, hxS⟩ : S)) = 2 := by
    rw [f.orderOf_eq, ← Subgroup.orderOf_coe]
    exact hx
  have hfy : orderOf (f (⟨y, hyS⟩ : S)) = 2 := by
    rw [f.orderOf_eq, ← Subgroup.orderOf_coe]
    exact hy
  have heq : f (⟨x, hxS⟩ : S) = f (⟨y, hyS⟩ : S) :=
    (hunique _ hfx).trans (hunique _ hfy).symm
  exact congrArg Subtype.val (f.injective heq)

theorem unique_involution_sylow_le_centralizer
    {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) (t : G) (htP : t ∈ (P : Subgroup G))
    (ht : orderOf t = 2)
    (hunique : ∀ x : P, orderOf x = 2 → x = (⟨t, htP⟩ : P)) :
    (P : Subgroup G) ≤ Subgroup.centralizer {t} := by
  intro x hxP
  have hconjP : x * t * x⁻¹ ∈ (P : Subgroup G) := by
    exact P.mul_mem (P.mul_mem hxP htP) (P.inv_mem hxP)
  have hconj : orderOf (x * t * x⁻¹) = 2 := by
    calc
      orderOf (x * t * x⁻¹) = orderOf ((MulAut.conj x) t) := by rfl
      _ = orderOf t := (MulAut.conj x).orderOf_eq t
      _ = 2 := ht
  have heq : x * t * x⁻¹ = t := by
    exact congrArg Subtype.val (hunique (⟨x * t * x⁻¹, hconjP⟩ : P) (by
      rw [← Subgroup.orderOf_coe]
      exact hconj))
  rw [(Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _))]
  exact mul_inv_eq_iff_eq_mul.mp heq

theorem unique_involution_sylow_isolated
    {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) (t : G) (htP : t ∈ (P : Subgroup G))
    (ht : orderOf t = 2)
    (hunique : ∀ x : P, orderOf x = 2 → x = (⟨t, htP⟩ : P)) :
    ∀ g : G, (g * t * g⁻¹) * t = t * (g * t * g⁻¹) →
      g * t * g⁻¹ = t := by
  classical
  intro g hcomm
  let u := g * t * g⁻¹
  have hu : orderOf u = 2 := by
    calc
      orderOf u = orderOf ((MulAut.conj g) t) := by rfl
      _ = orderOf t := (MulAut.conj g).orderOf_eq t
      _ = 2 := ht
  have hzt : IsPGroup 2 (Subgroup.zpowers t) := by
    apply IsPGroup.of_card
    exact (Nat.card_zpowers t).trans (ht.trans (pow_one 2).symm)
  have hzu : IsPGroup 2 (Subgroup.zpowers u) := by
    apply IsPGroup.of_card
    exact (Nat.card_zpowers u).trans (hu.trans (pow_one 2).symm)
  have hut : Commute u t := hcomm
  have hcentral : Subgroup.zpowers t ≤
      Subgroup.centralizer (Subgroup.zpowers u : Set G) := by
    intro z hz w hw
    obtain ⟨a, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
    obtain ⟨b, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
    exact (hut.zpow_left b |>.zpow_right a).eq
  have hnormalizes : Subgroup.zpowers t ≤
      Subgroup.normalizer (Subgroup.zpowers u : Set G) :=
    hcentral.trans (Subgroup.centralizer_le_normalizer _)
  have hpair : IsPGroup 2
      (Subgroup.zpowers t ⊔ Subgroup.zpowers u : Subgroup G) :=
    hzt.to_sup_of_normal_right' hzu hnormalizes
  obtain ⟨S, hS⟩ := hpair.exists_le_sylow
  have htS : t ∈ (S : Subgroup G) :=
    hS ((le_sup_left : Subgroup.zpowers t ≤
      Subgroup.zpowers t ⊔ Subgroup.zpowers u) (Subgroup.mem_zpowers t))
  have huS : u ∈ (S : Subgroup G) :=
    hS ((le_sup_right : Subgroup.zpowers u ≤
      Subgroup.zpowers t ⊔ Subgroup.zpowers u) (Subgroup.mem_zpowers u))
  exact eq_of_mem_sylow_of_order_two_of_unique_involution
    P t htP hunique S huS htS hu ht

theorem unique_involution_sylow_fixed_coset_iff
    {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) (t : G) (htP : t ∈ (P : Subgroup G))
    (ht : orderOf t = 2)
    (hunique : ∀ x : P, orderOf x = 2 → x = (⟨t, htP⟩ : P))
    (q : G ⧸ Subgroup.centralizer {t}) :
    t • q = q ↔ q = ((1 : G) : G ⧸ Subgroup.centralizer {t}) := by
  let C := Subgroup.centralizer {t}
  constructor
  · intro hq
    revert hq
    refine QuotientGroup.induction_on q ?_
    intro g hfix
    change ((t * g : G) : G ⧸ C) = (g : G ⧸ C) at hfix
    have ht_inv : t⁻¹ = t := inv_eq_self_of_orderOf_eq_two ht
    have hconjC : g⁻¹ * t * g ∈ C := by
      have hmem := QuotientGroup.eq.mp hfix
      simpa only [mul_inv_rev, inv_inv, mul_assoc, ht_inv] using hmem
    have hconj : g⁻¹ * t * g = t := by
      have h := unique_involution_sylow_isolated P t htP ht hunique g⁻¹ (by
        simpa only [inv_inv] using
          (Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _)).mp hconjC)
      simpa only [inv_inv] using h
    have hgC : g ∈ C := by
      rw [(Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _))]
      have htg : t * g = g * t := by
        calc
          t * g = g * (g⁻¹ * t * g) := by group
          _ = g * t := by rw [hconj]
      exact htg.symm
    rw [QuotientGroup.eq]
    simpa using C.inv_mem hgC
  · intro hq
    subst q
    rw [MulAction.Quotient.smul_mk]
    simp only [smul_eq_mul, mul_one]
    rw [QuotientGroup.eq]
    simp [(Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _))]

theorem pow_half_orderOf_eq_unique_sylow_involution
    {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) (t : G) (htP : t ∈ (P : Subgroup G))
    (hunique : ∀ x : P, orderOf x = 2 → x = (⟨t, htP⟩ : P))
    (x : G) (hxP : x ∈ (P : Subgroup G)) (hxne : x ≠ 1) :
    x ^ (orderOf x / 2) = t := by
  have hxPne : (⟨x, hxP⟩ : P) ≠ 1 := by
    intro h
    apply hxne
    exact Subtype.ext_iff.mp h
  have htwoP : 2 ∣ orderOf (⟨x, hxP⟩ : P) := P.2.dvd_orderOf hxPne
  have htwo : 2 ∣ orderOf x := by
    rw [Subgroup.orderOf_mk x hxP] at htwoP
    exact htwoP
  have hxpow : orderOf (x ^ (orderOf x / 2)) = 2 :=
    orderOf_pow_orderOf_div (orderOf_pos x).ne' htwo
  exact congrArg Subtype.val
    (hunique (⟨x ^ (orderOf x / 2), P.pow_mem hxP _⟩ : P) (by
      rw [← Subgroup.orderOf_coe]
      exact hxpow))

theorem unique_involution_sylow_nontrivial_fixed_coset_iff
    {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) (t : G) (htP : t ∈ (P : Subgroup G))
    (ht : orderOf t = 2)
    (hunique : ∀ x : P, orderOf x = 2 → x = (⟨t, htP⟩ : P))
    (x : G) (hxP : x ∈ (P : Subgroup G)) (hxne : x ≠ 1)
    (q : G ⧸ Subgroup.centralizer {t}) :
    x • q = q ↔ q = ((1 : G) : G ⧸ Subgroup.centralizer {t}) := by
  let C := Subgroup.centralizer {t}
  have hxpow : x ^ (orderOf x / 2) = t :=
    pow_half_orderOf_eq_unique_sylow_involution P t htP hunique x hxP hxne
  constructor
  · intro hxq
    apply (unique_involution_sylow_fixed_coset_iff
      P t htP ht hunique q).mp
    have hpowfix : ∀ k : ℕ, x ^ k • q = q := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, mul_smul, hxq, ih]
    exact (congrArg (fun g : G => g • q) hxpow).symm.trans (hpowfix _)
  · intro hq
    subst q
    rw [MulAction.Quotient.smul_mk]
    simp only [smul_eq_mul, mul_one]
    rw [QuotientGroup.eq]
    have hxC : x ∈ C :=
      unique_involution_sylow_le_centralizer P t htP ht hunique hxP
    simpa only [mul_one, C] using C.inv_mem hxC

theorem stabilizer_unique_involution_sylow_coset_eq_bot_of_ne
    {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) (t : G) (htP : t ∈ (P : Subgroup G))
    (ht : orderOf t = 2)
    (hunique : ∀ x : P, orderOf x = 2 → x = (⟨t, htP⟩ : P))
    (q : G ⧸ Subgroup.centralizer {t})
    (hq : q ≠ ((1 : G) : G ⧸ Subgroup.centralizer {t})) :
    MulAction.stabilizer P q = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [MulAction.mem_stabilizer_iff] at hx
  rw [Subgroup.mem_bot]
  apply Subtype.ext
  by_contra hxne
  apply hq
  apply (unique_involution_sylow_nontrivial_fixed_coset_iff
    P t htP ht hunique (x : G) x.property hxne q).mp
  exact hx

theorem fixedPoints_unique_involution_sylow_cosets_eq_singleton
    {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) (t : G) (htP : t ∈ (P : Subgroup G))
    (ht : orderOf t = 2)
    (hunique : ∀ x : P, orderOf x = 2 → x = (⟨t, htP⟩ : P)) :
    MulAction.fixedPoints P (G ⧸ Subgroup.centralizer {t}) =
      {((1 : G) : G ⧸ Subgroup.centralizer {t})} := by
  ext q
  rw [Set.mem_singleton_iff]
  constructor
  · intro hq
    have htq := hq (⟨t, htP⟩ : P)
    exact (unique_involution_sylow_fixed_coset_iff
      P t htP ht hunique q).mp htq
  · intro hq
    subst q
    rw [MulAction.mem_fixedPoints]
    intro x
    change (x : G) • ((1 : G) : G ⧸ Subgroup.centralizer {t}) =
      ((1 : G) : G ⧸ Subgroup.centralizer {t})
    by_cases hx : (x : G) = 1
    · simp only [hx, one_smul]
    · exact (unique_involution_sylow_nontrivial_fixed_coset_iff
        P t htP ht hunique (x : G) x.property hx _).mpr rfl

theorem ncard_orbit_unique_involution_sylow_coset_of_ne
    {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) (t : G) (htP : t ∈ (P : Subgroup G))
    (ht : orderOf t = 2)
    (hunique : ∀ x : P, orderOf x = 2 → x = (⟨t, htP⟩ : P))
    (q : G ⧸ Subgroup.centralizer {t})
    (hq : q ≠ ((1 : G) : G ⧸ Subgroup.centralizer {t})) :
    (MulAction.orbit P q).ncard = Nat.card P := by
  rw [← MulAction.index_stabilizer P q,
    stabilizer_unique_involution_sylow_coset_eq_bot_of_ne
      P t htP ht hunique q hq,
    Subgroup.index_bot]

theorem not_mem_center_of_isSimple_of_isPerfect_of_orderOf_eq_two
    {G : Type*} [Group G] [IsSimpleGroup G] [Group.IsPerfect G]
    (t : G) (ht : orderOf t = 2) :
    t ∉ Subgroup.center G := by
  intro htcenter
  rcases (inferInstance : (Subgroup.center G).Normal).eq_bot_or_eq_top with
    hcenter | hcenter
  · have ht_one : t = 1 := Subgroup.mem_bot.mp (hcenter ▸ htcenter)
    rw [ht_one, orderOf_one] at ht
    norm_num at ht
  · have hcomm_bot : _root_.commutator G = ⊥ :=
      (commutator_eq_bot_iff_center_eq_top G).mpr hcenter
    have htop_bot : (⊤ : Subgroup G) = ⊥ :=
      (inferInstance : Group.IsPerfect G).commutator_eq_top.symm.trans hcomm_bot
    have ht_one : t = 1 :=
      Subgroup.mem_bot.mp (htop_bot ▸ Subgroup.mem_top t)
    rw [ht_one, orderOf_one] at ht
    norm_num at ht

theorem faithful_centralizer_coset_action_of_isSimple_of_not_mem_center
    {G : Type*} [Group G] [IsSimpleGroup G]
    (t : G) (hnot : t ∉ Subgroup.center G) :
    Function.Injective
      (MulAction.toPermHom G (G ⧸ Subgroup.centralizer {t})) := by
  let C := Subgroup.centralizer {t}
  rw [← MonoidHom.ker_eq_bot_iff, ← C.normalCore_eq_ker]
  rcases (inferInstance : C.normalCore.Normal).eq_bot_or_eq_top with hcore | hcore
  · exact hcore
  · exfalso
    apply hnot
    rw [Subgroup.mem_center_iff]
    intro g
    have hgcore : g ∈ C.normalCore := by
      rw [hcore]
      exact Subgroup.mem_top g
    have hgC : g ∈ C := C.normalCore_le hgcore
    exact (Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _)).mp hgC

theorem simple_perfect_unique_involution_centralizer_action
    {G : Type*} [Group G] [Finite G] [IsSimpleGroup G] [Group.IsPerfect G]
    (P : Sylow 2 G) (t : G) (htP : t ∈ (P : Subgroup G))
    (ht : orderOf t = 2)
    (hunique : ∀ x : P, orderOf x = 2 → x = (⟨t, htP⟩ : P)) :
    Function.Injective
        (MulAction.toPermHom G (G ⧸ Subgroup.centralizer {t})) ∧
      MulAction.fixedPoints P (G ⧸ Subgroup.centralizer {t}) =
        {((1 : G) : G ⧸ Subgroup.centralizer {t})} ∧
      ∀ q : G ⧸ Subgroup.centralizer {t},
        q ≠ ((1 : G) : G ⧸ Subgroup.centralizer {t}) →
        (MulAction.orbit P q).ncard = Nat.card P := by
  refine ⟨faithful_centralizer_coset_action_of_isSimple_of_not_mem_center
      t (not_mem_center_of_isSimple_of_isPerfect_of_orderOf_eq_two t ht),
    fixedPoints_unique_involution_sylow_cosets_eq_singleton
      P t htP ht hunique, ?_⟩
  exact ncard_orbit_unique_involution_sylow_coset_of_ne
    P t htP ht hunique

@[ext]
structure FreeOrbitCoordinates (G X : Type*) [Group G] [MulAction G X] where
  orbit : Quotient (MulAction.orbitRel G X)
  coordinate : G

namespace FreeOrbitCoordinates

variable {G X : Type*} [Group G] [MulAction G X]

instance : MulAction G (FreeOrbitCoordinates G X) where
  smul g x := ⟨x.orbit, g * x.coordinate⟩
  one_smul x := by
    cases x with
    | mk orbit coordinate =>
        change FreeOrbitCoordinates.mk orbit (1 * coordinate) = _
        rw [one_mul]
  mul_smul g h x := by
    cases x with
    | mk orbit coordinate =>
        change FreeOrbitCoordinates.mk orbit ((g * h) * coordinate) =
          FreeOrbitCoordinates.mk orbit (g * (h * coordinate))
        rw [mul_assoc]

@[simp]
theorem smul_orbit (g : G) (x : FreeOrbitCoordinates G X) :
    (g • x).orbit = x.orbit := rfl

@[simp]
theorem smul_coordinate (g : G) (x : FreeOrbitCoordinates G X) :
    (g • x).coordinate = g * x.coordinate := rfl

end FreeOrbitCoordinates

theorem exists_freeOrbitCoordinate
    {G X : Type*} [Group G] [MulAction G X] (x : X) :
    ∃ g : G, g • (Quotient.mk'' x : Quotient (MulAction.orbitRel G X)).out = x := by
  rw [← MulAction.mem_orbit_iff]
  apply MulAction.orbitRel_apply.mp
  apply Quotient.eq''.mp
  exact (Quotient.out_eq' (Quotient.mk'' x : Quotient (MulAction.orbitRel G X))).symm

noncomputable def freeOrbitCoordinate
    {G X : Type*} [Group G] [MulAction G X] (x : X) : G :=
  (exists_freeOrbitCoordinate (G := G) x).choose

theorem freeOrbitCoordinate_spec
    {G X : Type*} [Group G] [MulAction G X] (x : X) :
    freeOrbitCoordinate (G := G) x •
      (Quotient.mk'' x : Quotient (MulAction.orbitRel G X)).out = x :=
  (exists_freeOrbitCoordinate (G := G) x).choose_spec

noncomputable def freeActionEquiv
    {G X : Type*} [Group G] [MulAction G X]
    (h : ∀ x : X, MulAction.stabilizer G x = ⊥) :
    X ≃ FreeOrbitCoordinates G X where
  toFun x := ⟨Quotient.mk'' x, freeOrbitCoordinate (G := G) x⟩
  invFun x := x.coordinate • x.orbit.out
  left_inv := freeOrbitCoordinate_spec
  right_inv x := by
    letI : IsCancelSMul G X := isCancelSMul_iff_stabilizer_eq_bot.mpr h
    let y : X := x.coordinate • x.orbit.out
    have horbit : Quotient.mk'' y = x.orbit := by
      calc
        Quotient.mk'' y = Quotient.mk'' x.orbit.out := by
          apply Quotient.sound'
          apply MulAction.orbitRel_apply.mpr
          exact ⟨x.coordinate, rfl⟩
        _ = x.orbit := Quotient.out_eq' x.orbit
    have hout :
        (Quotient.mk'' y : Quotient (MulAction.orbitRel G X)).out = x.orbit.out :=
      congrArg Quotient.out horbit
    apply FreeOrbitCoordinates.ext
    · exact horbit
    · apply IsCancelSMul.right_cancel _ _ x.orbit.out
      change freeOrbitCoordinate (G := G) y • x.orbit.out =
        x.coordinate • x.orbit.out
      calc
        freeOrbitCoordinate (G := G) y • x.orbit.out =
            freeOrbitCoordinate (G := G) y •
              (Quotient.mk'' y : Quotient (MulAction.orbitRel G X)).out := by
          rw [hout]
        _ = y := freeOrbitCoordinate_spec (G := G) y
        _ = x.coordinate • x.orbit.out := rfl

theorem freeActionEquiv_map_smul
    {G X : Type*} [Group G] [MulAction G X]
    (h : ∀ x : X, MulAction.stabilizer G x = ⊥)
    (g : G) (x : X) :
    freeActionEquiv h (g • x) = g • freeActionEquiv h x := by
  letI : IsCancelSMul G X := isCancelSMul_iff_stabilizer_eq_bot.mpr h
  have horbit : (Quotient.mk'' (g • x) : Quotient (MulAction.orbitRel G X)) =
      Quotient.mk'' x := by
    apply Quotient.sound'
    apply MulAction.orbitRel_apply.mpr
    exact ⟨g, rfl⟩
  apply FreeOrbitCoordinates.ext
  · exact horbit
  · apply IsCancelSMul.right_cancel _ _
      (Quotient.mk'' (g • x) : Quotient (MulAction.orbitRel G X)).out
    change freeOrbitCoordinate (G := G) (g • x) •
        (Quotient.mk'' (g • x) : Quotient (MulAction.orbitRel G X)).out =
      (g * freeOrbitCoordinate (G := G) x) •
        (Quotient.mk'' (g • x) : Quotient (MulAction.orbitRel G X)).out
    rw [freeOrbitCoordinate_spec, horbit, mul_smul, freeOrbitCoordinate_spec]

noncomputable def permutationRepresentationEquiv
    {k G X Y : Type*} [CommSemiring k] [Group G]
    [MulAction G X] [MulAction G Y]
    (e : X ≃ Y) (he : ∀ g : G, ∀ x : X, e (g • x) = g • e x) :
    (Representation.ofMulAction k G X).Equiv
      (Representation.ofMulAction k G Y) :=
  Representation.Equiv.mk (Finsupp.domLCongr e) fun g => by
    apply Finsupp.lhom_ext'
    intro x
    apply LinearMap.ext
    intro r
    simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply]
    rw [Representation.ofMulAction_single]
    change (Finsupp.domLCongr e : (X →₀ k) ≃ₗ[k] (Y →₀ k))
        (Finsupp.single (g • x) r) =
      Representation.ofMulAction k G Y g
        ((Finsupp.domLCongr e : (X →₀ k) ≃ₗ[k] (Y →₀ k)) (Finsupp.single x r))
    rw [Finsupp.domLCongr_single, Finsupp.domLCongr_single,
      Representation.ofMulAction_single]
    rw [he]

namespace FreeOrbitCoordinates

variable {G X : Type*} [Group G] [MulAction G X]

def equivProd : FreeOrbitCoordinates G X ≃
    Quotient (MulAction.orbitRel G X) × G where
  toFun x := (x.orbit, x.coordinate)
  invFun x := ⟨x.1, x.2⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

end FreeOrbitCoordinates

noncomputable def freeOrbitCoordinatesLinearEquiv
    (k G X : Type*) [CommSemiring k] [Group G] [MulAction G X] :
    (FreeOrbitCoordinates G X →₀ k) ≃ₗ[k]
      Quotient (MulAction.orbitRel G X) →₀ G →₀ k :=
  (Finsupp.domLCongr FreeOrbitCoordinates.equivProd).trans
    (Finsupp.curryLinearEquiv k)

@[simp]
theorem freeOrbitCoordinatesLinearEquiv_single
    {k G X : Type*} [CommSemiring k] [Group G] [MulAction G X]
    (x : FreeOrbitCoordinates G X) (r : k) :
    freeOrbitCoordinatesLinearEquiv k G X (Finsupp.single x r) =
      Finsupp.single x.orbit (Finsupp.single x.coordinate r) := by
  ext orbit coordinate
  simp [freeOrbitCoordinatesLinearEquiv, FreeOrbitCoordinates.equivProd]

noncomputable def freeOrbitCoordinatesRepresentationEquiv
    (k G X : Type*) [CommSemiring k] [Group G] [MulAction G X] :
    (Representation.ofMulAction k G (FreeOrbitCoordinates G X)).Equiv
      (Representation.free k G (Quotient (MulAction.orbitRel G X))) :=
  Representation.Equiv.mk (freeOrbitCoordinatesLinearEquiv k G X) fun g => by
    apply Finsupp.lhom_ext'
    intro x
    apply LinearMap.ext
    intro r
    simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply]
    rw [Representation.ofMulAction_single]
    change freeOrbitCoordinatesLinearEquiv k G X (Finsupp.single (g • x) r) =
      Representation.free k G (Quotient (MulAction.orbitRel G X)) g
        (freeOrbitCoordinatesLinearEquiv k G X (Finsupp.single x r))
    rw [freeOrbitCoordinatesLinearEquiv_single,
      freeOrbitCoordinatesLinearEquiv_single,
      Representation.free_single_single]
    simp

noncomputable def representationProdEquiv
    {k G V₁ V₂ W₁ W₂ : Type*} [CommSemiring k] [Group G]
    [AddCommMonoid V₁] [Module k V₁] [AddCommMonoid V₂] [Module k V₂]
    [AddCommMonoid W₁] [Module k W₁] [AddCommMonoid W₂] [Module k W₂]
    {ρV : Representation k G V₁} {σV : Representation k G V₂}
    {ρW : Representation k G W₁} {σW : Representation k G W₂}
    (eV : ρV.Equiv σV) (eW : ρW.Equiv σW) :
    (Representation.prod ρV ρW).Equiv (Representation.prod σV σW) :=
  Representation.Equiv.mk (eV.toLinearEquiv.prodCongr eW.toLinearEquiv) fun g => by
    apply LinearMap.ext
    intro x
    apply Prod.ext
    · exact DFunLike.congr_fun (eV.toIntertwiningMap.2 g) x.1
    · exact DFunLike.congr_fun (eW.toIntertwiningMap.2 g) x.2

noncomputable def finsuppOptionLinearEquiv
    (k X : Type*) [CommSemiring k] :
    (Option X →₀ k) ≃ₗ[k] k × (X →₀ k) :=
  { Finsupp.optionEquiv with
    map_add' := by
      intro f g
      ext <;> simp [Finsupp.optionEquiv]
    map_smul' := by
      intro r f
      ext <;> simp [Finsupp.optionEquiv] }

@[simp]
theorem finsuppOptionLinearEquiv_single_none
    {k X : Type*} [CommSemiring k] (r : k) :
    finsuppOptionLinearEquiv k X (Finsupp.single none r) = (r, 0) := by
  ext <;> simp [finsuppOptionLinearEquiv, Finsupp.optionEquiv]

@[simp]
theorem finsuppOptionLinearEquiv_single_some
    {k X : Type*} [CommSemiring k] (x : X) (r : k) :
    finsuppOptionLinearEquiv k X (Finsupp.single (some x) r) =
      (0, Finsupp.single x r) := by
  ext <;> simp [finsuppOptionLinearEquiv, Finsupp.optionEquiv]

noncomputable def optionPermutationRepresentationEquiv
    (k G X : Type*) [CommSemiring k] [Group G] [MulAction G X] :
    (Representation.ofMulAction k G (Option X)).Equiv
      (Representation.prod (Representation.trivial k G k)
        (Representation.ofMulAction k G X)) :=
  Representation.Equiv.mk (finsuppOptionLinearEquiv k X) fun g => by
    apply Finsupp.lhom_ext'
    intro x
    apply LinearMap.ext
    intro r
    simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply]
    rw [Representation.ofMulAction_single]
    cases x with
    | none =>
        change finsuppOptionLinearEquiv k X (Finsupp.single none r) =
          Representation.prod (Representation.trivial k G k)
            (Representation.ofMulAction k G X) g
            (finsuppOptionLinearEquiv k X (Finsupp.single none r))
        rw [finsuppOptionLinearEquiv_single_none]
        simp [Representation.prod, Representation.trivial]
    | some x =>
        change finsuppOptionLinearEquiv k X (Finsupp.single (some (g • x)) r) =
          Representation.prod (Representation.trivial k G k)
            (Representation.ofMulAction k G X) g
            (finsuppOptionLinearEquiv k X (Finsupp.single (some x) r))
        rw [finsuppOptionLinearEquiv_single_some]
        simp [Representation.prod]

theorem unique_involution_sylow_smul_base
    {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) (t : G) (htP : t ∈ (P : Subgroup G))
    (ht : orderOf t = 2)
    (hunique : ∀ x : P, orderOf x = 2 → x = (⟨t, htP⟩ : P))
    (x : P) :
    x • ((1 : G) : G ⧸ Subgroup.centralizer {t}) =
      ((1 : G) : G ⧸ Subgroup.centralizer {t}) := by
  change (x : G) • ((1 : G) : G ⧸ Subgroup.centralizer {t}) =
    ((1 : G) : G ⧸ Subgroup.centralizer {t})
  by_cases hx : (x : G) = 1
  · simp only [hx, one_smul]
  · exact (unique_involution_sylow_nontrivial_fixed_coset_iff
      P t htP ht hunique (x : G) x.property hx _).mpr rfl

def offBaseCentralizerCosets
    {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) (t : G) (htP : t ∈ (P : Subgroup G))
    (ht : orderOf t = 2)
    (hunique : ∀ x : P, orderOf x = 2 → x = (⟨t, htP⟩ : P)) :
    SubMulAction P (G ⧸ Subgroup.centralizer {t}) where
  carrier := {q | q ≠ ((1 : G) : G ⧸ Subgroup.centralizer {t})}
  smul_mem' x q hq := by
    intro hxq
    apply hq
    calc
      q = x⁻¹ • (x • q) := (inv_smul_smul x q).symm
      _ = x⁻¹ • ((1 : G) : G ⧸ Subgroup.centralizer {t}) := by rw [hxq]
      _ = ((1 : G) : G ⧸ Subgroup.centralizer {t}) :=
        unique_involution_sylow_smul_base P t htP ht hunique x⁻¹

theorem stabilizer_offBaseCentralizerCosets_eq_bot
    {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) (t : G) (htP : t ∈ (P : Subgroup G))
    (ht : orderOf t = 2)
    (hunique : ∀ x : P, orderOf x = 2 → x = (⟨t, htP⟩ : P))
    (q : offBaseCentralizerCosets P t htP ht hunique) :
    MulAction.stabilizer P q = ⊥ := by
  rw [SubMulAction.stabilizer_of_subMul]
  exact stabilizer_unique_involution_sylow_coset_eq_bot_of_ne
    P t htP ht hunique q q.property

noncomputable def offBaseCentralizerCosetsFreeActionEquiv
    {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) (t : G) (htP : t ∈ (P : Subgroup G))
    (ht : orderOf t = 2)
    (hunique : ∀ x : P, orderOf x = 2 → x = (⟨t, htP⟩ : P)) :
    offBaseCentralizerCosets P t htP ht hunique ≃
      FreeOrbitCoordinates P (offBaseCentralizerCosets P t htP ht hunique) :=
  freeActionEquiv fun q =>
    stabilizer_offBaseCentralizerCosets_eq_bot P t htP ht hunique q

theorem offBaseCentralizerCosetsFreeActionEquiv_map_smul
    {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) (t : G) (htP : t ∈ (P : Subgroup G))
    (ht : orderOf t = 2)
    (hunique : ∀ x : P, orderOf x = 2 → x = (⟨t, htP⟩ : P))
    (x : P) (q : offBaseCentralizerCosets P t htP ht hunique) :
    offBaseCentralizerCosetsFreeActionEquiv P t htP ht hunique (x • q) =
      x • offBaseCentralizerCosetsFreeActionEquiv P t htP ht hunique q :=
  freeActionEquiv_map_smul
    (fun r => stabilizer_offBaseCentralizerCosets_eq_bot P t htP ht hunique r) x q

noncomputable def centralizerCosetsEquivOptionOffBase
    {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) (t : G) (htP : t ∈ (P : Subgroup G))
    (ht : orderOf t = 2)
    (hunique : ∀ x : P, orderOf x = 2 → x = (⟨t, htP⟩ : P)) :
    (G ⧸ Subgroup.centralizer {t}) ≃
      Option (offBaseCentralizerCosets P t htP ht hunique) := by
  classical
  exact (Equiv.optionSubtypeNe
    ((1 : G) : G ⧸ Subgroup.centralizer {t})).symm

theorem optionOffBaseEquivCentralizerCosets_map_smul
    {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) (t : G) (htP : t ∈ (P : Subgroup G))
    (ht : orderOf t = 2)
    (hunique : ∀ x : P, orderOf x = 2 → x = (⟨t, htP⟩ : P))
    (x : P) (q : Option (offBaseCentralizerCosets P t htP ht hunique)) :
    (centralizerCosetsEquivOptionOffBase P t htP ht hunique).symm (x • q) =
      x • (centralizerCosetsEquivOptionOffBase P t htP ht hunique).symm q := by
  classical
  cases q with
  | none =>
      exact unique_involution_sylow_smul_base P t htP ht hunique x |>.symm
  | some q => rfl

theorem centralizerCosetsEquivOptionOffBase_map_smul
    {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) (t : G) (htP : t ∈ (P : Subgroup G))
    (ht : orderOf t = 2)
    (hunique : ∀ x : P, orderOf x = 2 → x = (⟨t, htP⟩ : P))
    (x : P) (q : G ⧸ Subgroup.centralizer {t}) :
    centralizerCosetsEquivOptionOffBase P t htP ht hunique (x • q) =
      x • centralizerCosetsEquivOptionOffBase P t htP ht hunique q := by
  let e := centralizerCosetsEquivOptionOffBase P t htP ht hunique
  apply e.symm.injective
  rw [e.symm_apply_apply, optionOffBaseEquivCentralizerCosets_map_smul,
    e.symm_apply_apply]

noncomputable def centralizerCosetsOptionPermutationRepresentationEquiv
    (k : Type*) [CommSemiring k]
    {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) (t : G) (htP : t ∈ (P : Subgroup G))
    (ht : orderOf t = 2)
    (hunique : ∀ x : P, orderOf x = 2 → x = (⟨t, htP⟩ : P)) :
    (Representation.ofMulAction k P (G ⧸ Subgroup.centralizer {t})).Equiv
      (Representation.ofMulAction k P
        (Option (offBaseCentralizerCosets P t htP ht hunique))) :=
  permutationRepresentationEquiv
    (centralizerCosetsEquivOptionOffBase P t htP ht hunique)
    (centralizerCosetsEquivOptionOffBase_map_smul P t htP ht hunique)

noncomputable def offBaseCentralizerCosetsPermutationRepresentationEquiv
    (k : Type*) [CommSemiring k]
    {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) (t : G) (htP : t ∈ (P : Subgroup G))
    (ht : orderOf t = 2)
    (hunique : ∀ x : P, orderOf x = 2 → x = (⟨t, htP⟩ : P)) :
    (Representation.ofMulAction k P
      (offBaseCentralizerCosets P t htP ht hunique)).Equiv
      (Representation.free k P
        (Quotient (MulAction.orbitRel P
          (offBaseCentralizerCosets P t htP ht hunique)))) :=
  (permutationRepresentationEquiv
    (offBaseCentralizerCosetsFreeActionEquiv P t htP ht hunique)
    (offBaseCentralizerCosetsFreeActionEquiv_map_smul P t htP ht hunique)).trans
  (freeOrbitCoordinatesRepresentationEquiv k P
    (offBaseCentralizerCosets P t htP ht hunique))

noncomputable def centralizerCosetsPermutationRepresentationEquiv
    (k : Type*) [CommSemiring k]
    {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) (t : G) (htP : t ∈ (P : Subgroup G))
    (ht : orderOf t = 2)
    (hunique : ∀ x : P, orderOf x = 2 → x = (⟨t, htP⟩ : P)) :
    (Representation.ofMulAction k P (G ⧸ Subgroup.centralizer {t})).Equiv
      (Representation.prod (Representation.trivial k P k)
        (Representation.free k P
          (Quotient (MulAction.orbitRel P
            (offBaseCentralizerCosets P t htP ht hunique))))) :=
  (centralizerCosetsOptionPermutationRepresentationEquiv
    k P t htP ht hunique).trans <|
  (optionPermutationRepresentationEquiv k P
    (offBaseCentralizerCosets P t htP ht hunique)).trans <|
  representationProdEquiv
    (Representation.Equiv.refl (Representation.trivial k P k))
    (offBaseCentralizerCosetsPermutationRepresentationEquiv
      k P t htP ht hunique)

noncomputable def offBaseCentralizerCosetsEquivOrbitQuotientProd
    {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) (t : G) (htP : t ∈ (P : Subgroup G))
    (ht : orderOf t = 2)
    (hunique : ∀ x : P, orderOf x = 2 → x = (⟨t, htP⟩ : P)) :
    offBaseCentralizerCosets P t htP ht hunique ≃
      Quotient (MulAction.orbitRel P
        (offBaseCentralizerCosets P t htP ht hunique)) × P :=
  MulAction.selfEquivOrbitsQuotientProd fun q =>
    stabilizer_offBaseCentralizerCosets_eq_bot P t htP ht hunique q

theorem natCard_offBaseCentralizerCosets
    {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) (t : G) (htP : t ∈ (P : Subgroup G))
    (ht : orderOf t = 2)
    (hunique : ∀ x : P, orderOf x = 2 → x = (⟨t, htP⟩ : P)) :
    Nat.card (offBaseCentralizerCosets P t htP ht hunique) =
      Nat.card (Quotient (MulAction.orbitRel P
        (offBaseCentralizerCosets P t htP ht hunique))) * Nat.card P := by
  rw [← Nat.card_prod]
  exact Nat.card_congr
    (offBaseCentralizerCosetsEquivOrbitQuotientProd P t htP ht hunique)

theorem natCard_centralizerCosets_eq_one_add
    {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) (t : G) (htP : t ∈ (P : Subgroup G))
    (ht : orderOf t = 2)
    (hunique : ∀ x : P, orderOf x = 2 → x = (⟨t, htP⟩ : P)) :
    Nat.card (G ⧸ Subgroup.centralizer {t}) =
      1 + Nat.card (Quotient (MulAction.orbitRel P
        (offBaseCentralizerCosets P t htP ht hunique))) * Nat.card P := by
  let b : G ⧸ Subgroup.centralizer {t} := (1 : G)
  let S : Set (G ⧸ Subgroup.centralizer {t}) := {b}
  have hpartition := Set.ncard_add_ncard_compl S
  have hoff : Sᶜ.ncard =
      Nat.card (offBaseCentralizerCosets P t htP ht hunique) := by
    change Sᶜ.ncard = Nat.card
      {q : G ⧸ Subgroup.centralizer {t} //
        q ≠ ((1 : G) : G ⧸ Subgroup.centralizer {t})}
    calc
      Sᶜ.ncard = ({q : G ⧸ Subgroup.centralizer {t} |
          q ≠ ((1 : G) : G ⧸ Subgroup.centralizer {t})} : Set _).ncard := by
        apply congrArg Set.ncard
        ext q
        simp only [S, b, Set.mem_compl_iff, Set.mem_singleton_iff,
          Set.mem_setOf_eq]
      _ = Nat.card {q : G ⧸ Subgroup.centralizer {t} //
          q ≠ ((1 : G) : G ⧸ Subgroup.centralizer {t})} :=
        (Nat.card_coe_set_eq _).symm
  calc
    Nat.card (G ⧸ Subgroup.centralizer {t}) = S.ncard + Sᶜ.ncard := hpartition.symm
    _ = 1 + Nat.card (offBaseCentralizerCosets P t htP ht hunique) := by
      rw [Set.ncard_singleton, hoff]
    _ = 1 + Nat.card (Quotient (MulAction.orbitRel P
        (offBaseCentralizerCosets P t htP ht hunique))) * Nat.card P := by
      rw [natCard_offBaseCentralizerCosets]

theorem odd_card_iSup_conjNormal
    {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) [K.Normal]
    (N : Subgroup K) [N.Normal] (hNodd : Odd (Nat.card N)) :
    Odd (Nat.card ((⨆ g : G,
      ((MulAut.conjNormal (H := K) g) • N : Subgroup K)) : Subgroup K)) := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  have hconj_eq_map (g : G) :
      ((MulAut.conjNormal (H := K) g) • N : Subgroup K) =
        N.map (MulAut.conjNormal (H := K) g).toMonoidHom := by
    rw [Subgroup.pointwise_smul_def]
    congr 1
  letI : ∀ g : G,
      ((MulAut.conjNormal (H := K) g) • N : Subgroup K).Normal := fun g => by
    rw [hconj_eq_map g]
    exact (inferInstance : N.Normal).map _
      (MulAut.conjNormal (H := K) g).surjective
  have hconjodd : ∀ g : G,
      Odd (Nat.card
        ((MulAut.conjNormal (H := K) g) • N : Subgroup K)) := by
    intro g
    have hcard : Nat.card
        ((MulAut.conjNormal (H := K) g) • N : Subgroup K) = Nat.card N := by
      rw [hconj_eq_map g]
      exact (Nat.card_congr
        ((MulAut.conjNormal (H := K) g).subgroupMap N).toEquiv).symm
    rwa [hcard]
  have hfin : ∀ s : Finset G,
      (s.sup fun g =>
        ((MulAut.conjNormal (H := K) g) • N : Subgroup K)).Normal ∧
      Odd (Nat.card ((s.sup fun g =>
        ((MulAut.conjNormal (H := K) g) • N : Subgroup K)) : Subgroup K)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert g s hgs ih =>
        letI : (s.sup fun x =>
          ((MulAut.conjNormal (H := K) x) • N : Subgroup K)).Normal := ih.1
        rw [Finset.sup_insert]
        exact ⟨inferInstance, odd_card_sup_of_normal _ _ (hconjodd g) ih.2⟩
  rw [← Finset.sup_univ_eq_iSup]
  exact (hfin Finset.univ).2

theorem not_odd_card_nontrivial_normal_subgroup_of_minimal_normal_containing_involution
    {G : Type*} [Group G] [Finite G]
    (t : G) (ht : orderOf t = 2)
    (K : Subgroup G) [K.Normal] (htK : t ∈ K)
    (hKminimal : ∀ M : Subgroup G, M.Normal → M ≠ ⊥ → K ≤ M)
    (N : Subgroup K) [N.Normal] (hNne : N ≠ ⊥) :
    ¬Odd (Nat.card N) := by
  classical
  intro hNodd
  let L : Subgroup K := ⨆ g : G,
    ((MulAut.conjNormal (H := K) g) • N : Subgroup K)
  let B : Subgroup G := N.map K.subtype
  let D : Subgroup G := Subgroup.normalClosure (B : Set G)
  have hLodd : Odd (Nat.card L) :=
    odd_card_iSup_conjNormal K N hNodd
  have hLmapodd : Odd (Nat.card (L.map K.subtype)) := by
    rw [Subgroup.card_map_of_injective K.subtype_injective]
    exact hLodd
  have hconj_le : Group.conjugatesOfSet (B : Set G) ⊆ L.map K.subtype := by
    intro x hx
    rw [Group.mem_conjugatesOfSet_iff] at hx
    rcases hx with ⟨a, haB, hax⟩
    obtain ⟨g, rfl⟩ := isConj_iff.mp hax
    rcases haB with ⟨n, hn, rfl⟩
    let ng : K := (MulAut.conjNormal (H := K) g) n
    have hng_conj : ng ∈
        ((MulAut.conjNormal (H := K) g) • N : Subgroup K) :=
      Subgroup.smul_mem_pointwise_smul n (MulAut.conjNormal (H := K) g) N hn
    have hngL : ng ∈ L := by
      apply (le_iSup (fun h : G =>
        ((MulAut.conjNormal (H := K) h) • N : Subgroup K)) g)
      exact hng_conj
    refine ⟨ng, hngL, ?_⟩
    rfl
  have hDL : D ≤ L.map K.subtype := by
    change Subgroup.closure (Group.conjugatesOfSet (B : Set G)) ≤ L.map K.subtype
    rw [Subgroup.closure_le]
    exact hconj_le
  have hDodd : Odd (Nat.card D) :=
    Odd.of_dvd_nat hLmapodd (Subgroup.card_dvd_of_le hDL)
  have hDne : D ≠ ⊥ := by
    intro hDbot
    have hBbot : B = ⊥ := by
      apply le_bot_iff.mp
      rw [← hDbot]
      exact Subgroup.le_normalClosure
    apply hNne
    apply (N.map_eq_bot_iff_of_injective K.subtype_injective).mp
    exact hBbot
  have hKD : K ≤ D := hKminimal D inferInstance hDne
  have htD : t ∈ D := hKD htK
  have ht_ne := odd_card_iff_forall_orderOf_ne_two.mp hDodd (⟨t, htD⟩ : D)
  apply ht_ne
  rw [← Subgroup.orderOf_coe]
  exact ht

theorem normalClosure_in_normalClosure_subgroup_eq_top
    {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) {m : ℕ} [NeZero m] (e : P ≃* QuaternionGroup m)
    (t : G) (ht : orderOf t = 2)
    (K : Subgroup G) [K.Normal] (htK : t ∈ K)
    (hKdef : K = Subgroup.normalClosure {t}) :
    Subgroup.normalClosure ({(⟨t, htK⟩ : K)} : Set K) = ⊤ := by
  let tK : K := ⟨t, htK⟩
  let M : Subgroup K := Subgroup.normalClosure ({tK} : Set K)
  have htM : tK ∈ M :=
    Subgroup.subset_normalClosure (Set.mem_singleton tK)
  have hconj_le : Group.conjugatesOfSet ({t} : Set G) ⊆ M.map K.subtype := by
    intro z hz
    rw [Group.mem_conjugatesOfSet_iff] at hz
    rcases hz with ⟨a, ha, haz⟩
    rw [Set.mem_singleton_iff] at ha
    subst a
    obtain ⟨g, rfl⟩ := isConj_iff.mp haz
    have hconjK : g * t * g⁻¹ ∈ K :=
      (inferInstance : K.Normal).conj_mem t htK g
    have hconj_order : orderOf (g * t * g⁻¹) = 2 := by
      calc
        orderOf (g * t * g⁻¹) = orderOf ((MulAut.conj g) t) := by rfl
        _ = orderOf t := (MulAut.conj g).orderOf_eq t
        _ = 2 := ht
    obtain ⟨k, hk⟩ :=
      involution_conjugate_in_normal_subgroup_of_quaternion_sylow
        P e t ht K htK (g * t * g⁻¹) hconjK hconj_order
    have hconjM : (⟨g * t * g⁻¹, hconjK⟩ : K) ∈ M := by
      have hktM : k⁻¹ * tK * (k⁻¹)⁻¹ ∈ M :=
        (inferInstance : M.Normal).conj_mem tK htM k⁻¹
      have heq : (⟨g * t * g⁻¹, hconjK⟩ : K) =
          k⁻¹ * tK * (k⁻¹)⁻¹ := by
        apply Subtype.ext
        change g * t * g⁻¹ = (k : G)⁻¹ * t * ((k : G)⁻¹)⁻¹
        calc
          g * t * g⁻¹ = (k : G)⁻¹ *
              ((k : G) * (g * t * g⁻¹) * (k : G)⁻¹) * (k : G) := by group
          _ = (k : G)⁻¹ * t * (k : G) := by rw [hk]
          _ = (k : G)⁻¹ * t * ((k : G)⁻¹)⁻¹ := by simp
      rwa [heq]
    exact ⟨⟨g * t * g⁻¹, hconjK⟩, hconjM, rfl⟩
  have hKleM : K ≤ M.map K.subtype := by
    have hnormal_le : Subgroup.normalClosure ({t} : Set G) ≤ M.map K.subtype := by
      change Subgroup.closure (Group.conjugatesOfSet ({t} : Set G)) ≤ M.map K.subtype
      rw [Subgroup.closure_le]
      exact hconj_le
    intro x hxK
    apply hnormal_le
    rw [← hKdef]
    exact hxK
  rw [eq_top_iff]
  intro x _
  obtain ⟨y, hyM, hyx⟩ := hKleM x.property
  have hyxK : y = x := by
    apply Subtype.ext
    exact hyx
  rwa [hyxK] at hyM

theorem isSimpleGroup_normalClosure_quaternion_involution
    {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) {m : ℕ} [NeZero m] (e : P ≃* QuaternionGroup m)
    (t : G) (ht : orderOf t = 2)
    (K : Subgroup G) [K.Normal] (htK : t ∈ K)
    (hKdef : K = Subgroup.normalClosure {t})
    (hKminimal : ∀ M : Subgroup G, M.Normal → M ≠ ⊥ → K ≤ M) :
    IsSimpleGroup K := by
  have hKne : K ≠ ⊥ := by
    intro hKbot
    have ht_one : t = 1 := Subgroup.mem_bot.mp (hKbot ▸ htK)
    rw [ht_one, orderOf_one] at ht
    norm_num at ht
  letI : Nontrivial K := K.nontrivial_iff_ne_bot.mpr hKne
  refine { toNontrivial := inferInstance, eq_bot_or_eq_top_of_normal := ?_ }
  intro N hNnormal
  letI : N.Normal := hNnormal
  by_cases hNbot : N = ⊥
  · exact Or.inl hNbot
  right
  have hNnotodd : ¬Odd (Nat.card N) :=
    not_odd_card_nontrivial_normal_subgroup_of_minimal_normal_containing_involution
      t ht K htK hKminimal N hNbot
  have hex : ∃ x : N, orderOf x = 2 := by
    by_contra hex
    apply hNnotodd
    apply odd_card_iff_forall_orderOf_ne_two.mpr
    intro x hx
    exact hex ⟨x, hx⟩
  obtain ⟨x, hx⟩ := hex
  have hxG : orderOf (x : G) = 2 := by
    calc
      orderOf (x : G) = orderOf (x : K) := Subgroup.orderOf_coe (x : K)
      _ = orderOf x := Subgroup.orderOf_coe x
      _ = 2 := hx
  obtain ⟨k, hk⟩ :=
    involution_conjugate_in_normal_subgroup_of_quaternion_sylow
      P e t ht K htK (x : G) (x : K).property hxG
  have htN : (⟨t, htK⟩ : K) ∈ N := by
    have hkxN : k * (x : K) * k⁻¹ ∈ N :=
      hNnormal.conj_mem (x : K) x.property k
    have heq : k * (x : K) * k⁻¹ = (⟨t, htK⟩ : K) := by
      apply Subtype.ext
      exact hk
    rwa [heq] at hkxN
  have hnormal_top :=
    normalClosure_in_normalClosure_subgroup_eq_top P e t ht K htK hKdef
  apply top_unique
  rw [← hnormal_top]
  apply Subgroup.normalClosure_le_normal
  simpa only [Set.singleton_subset_iff]

theorem faithful_centralizer_coset_action_of_oddCore_eq_bot_of_not_mem_center
    {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) {m : ℕ} [NeZero m] (e : P ≃* QuaternionGroup m)
    (t : G) (htP : t ∈ (P : Subgroup G)) (ht : orderOf t = 2)
    (hO : oddCore G = ⊥) (hnot : t ∉ Subgroup.center G) :
    Function.Injective
      (MulAction.toPermHom G (G ⧸ Subgroup.centralizer {t})) := by
  let C := Subgroup.centralizer {t}
  rw [← MonoidHom.ker_eq_bot_iff, ← C.normalCore_eq_ker]
  exact normalCore_centralizer_eq_bot_of_oddCore_eq_bot_of_not_mem_center
    P e t htP ht hO hnot

theorem faithful_normal_subgroup_centralizer_coset_action
    {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) {m : ℕ} [NeZero m] (e : P ≃* QuaternionGroup m)
    (t : G) (htP : t ∈ (P : Subgroup G)) (ht : orderOf t = 2)
    (hO : oddCore G = ⊥) (hnot : t ∉ Subgroup.center G)
    (K : Subgroup G) :
    Function.Injective
      (MulAction.toPermHom K (G ⧸ Subgroup.centralizer {t})) :=
  subgroup_toPermHom_injective K
    (faithful_centralizer_coset_action_of_oddCore_eq_bot_of_not_mem_center
      P e t htP ht hO hnot)

theorem mem_center_mod_oddCore_of_solvable
    {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]
    (P : Sylow 2 G) {m : ℕ} [NeZero m] (e : P ≃* QuaternionGroup m)
    (t : G) (htP : t ∈ (P : Subgroup G)) (ht : orderOf t = 2) :
    (QuotientGroup.mk t : G ⧸ oddCore G) ∈
      Subgroup.center (G ⧸ oddCore G) := by
  obtain ⟨Q, eQ, htQ, htq, hO⟩ := quotient_oddCore_quaternion_data P e t htP ht
  exact mem_center_of_solvable_of_oddCore_eq_bot Q eQ
    (QuotientGroup.mk' (oddCore G) t) htQ htq hO

theorem odd_card_inf_centralizers_of_distinct_conjugate
    {G : Type*} [Group G] [Finite G] (P : Sylow 2 G)
    {m : ℕ} [NeZero m] (e : P ≃* QuaternionGroup m)
    (t : G) (htP : t ∈ (P : Subgroup G)) (ht : orderOf t = 2)
    (g : G) (hne : g * t * g⁻¹ ≠ t) :
    Odd (Nat.card
      ((Subgroup.centralizer {t} ⊓ Subgroup.centralizer {g * t * g⁻¹}) : Subgroup G)) := by
  apply odd_card_iff_forall_orderOf_ne_two.mpr
  intro x hx
  have hxG : orderOf (x : G) = 2 := by
    rwa [Subgroup.orderOf_coe]
  have hxt : (x : G) = t :=
    eq_of_order_two_of_commute_quaternion_sylow_involution P e t htP ht x hxG
      ((Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _)).mp x.property.1)
  have hcomm := (Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _)).mp x.property.2
  apply hne
  apply quaternion_sylow_involution_isolated P e t ht g
  simpa only [hxt] using hcomm.symm

theorem odd_card_inf_centralizer_conjugate
    {G : Type*} [Group G] [Finite G] (P : Sylow 2 G)
    {m : ℕ} [NeZero m] (e : P ≃* QuaternionGroup m)
    (t : G) (htP : t ∈ (P : Subgroup G)) (ht : orderOf t = 2)
    (g : G) (hg : g ∉ Subgroup.centralizer {t}) :
    Odd (Nat.card
      ((Subgroup.centralizer {t} ⊓
        (MulAut.conj g) • Subgroup.centralizer {t}) : Subgroup G)) := by
  rw [smul_centralizer_singleton]
  apply odd_card_inf_centralizers_of_distinct_conjugate P e t htP ht g
  intro hconj
  apply hg
  rw [(Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _))]
  exact mul_inv_eq_iff_eq_mul.mp hconj

theorem odd_card_normal_iff_not_mem_quaternion_involution
    {G : Type*} [Group G] [Finite G] (P : Sylow 2 G)
    {m : ℕ} [NeZero m] (e : P ≃* QuaternionGroup m)
    (t : G) (htP : t ∈ (P : Subgroup G)) (ht : orderOf t = 2)
    (N : Subgroup G) [N.Normal] :
    Odd (Nat.card N) ↔ t ∉ N := by
  constructor
  · intro hodd htN
    have hne := odd_card_iff_forall_orderOf_ne_two.mp hodd (⟨t, htN⟩ : N)
    apply hne
    rw [← Subgroup.orderOf_coe]
    exact ht
  · intro htN
    apply odd_card_iff_forall_orderOf_ne_two.mpr
    intro x hx
    have hxG : orderOf (x : G) = 2 := by
      rwa [Subgroup.orderOf_coe]
    obtain ⟨g, hg⟩ := involution_conjugate_of_quaternion_sylow P e t htP ht x hxG
    apply htN
    rw [← hg]
    exact (inferInstance : N.Normal).conj_mem x x.property g

def conjugacyCommutatorSubgroup {G : Type*} [Group G] (t : G) : Subgroup G :=
  Subgroup.normalClosure {x : G | ∃ g : G, x = g * t * g⁻¹ * t⁻¹}

instance conjugacyCommutatorSubgroup_normal
    {G : Type*} [Group G] (t : G) : (conjugacyCommutatorSubgroup t).Normal :=
  Subgroup.normalClosure_normal

theorem conjugacy_commutator_mem_subgroup
    {G : Type*} [Group G] (t g : G) :
    g * t * g⁻¹ * t⁻¹ ∈ conjugacyCommutatorSubgroup t := by
  apply Subgroup.subset_normalClosure
  exact ⟨g, rfl⟩

theorem conjugacyCommutatorSubgroup_odd_iff
    {G : Type*} [Group G] [Finite G] (P : Sylow 2 G)
    {m : ℕ} [NeZero m] (e : P ≃* QuaternionGroup m)
    (t : G) (htP : t ∈ (P : Subgroup G)) (ht : orderOf t = 2) :
    Odd (Nat.card (conjugacyCommutatorSubgroup t)) ↔
      t ∉ conjugacyCommutatorSubgroup t :=
  odd_card_normal_iff_not_mem_quaternion_involution P e t htP ht
    (conjugacyCommutatorSubgroup t)

theorem mem_center_mod_oddCore_of_odd_normal_commutators
    {G : Type*} [Group G] (t : G)
    (h : ∃ N : Subgroup G, N.Normal ∧ Odd (Nat.card N) ∧
      ∀ g : G, g * t * g⁻¹ * t⁻¹ ∈ N) :
    (QuotientGroup.mk t : G ⧸ oddCore G) ∈
      Subgroup.center (G ⧸ oddCore G) := by
  rcases h with ⟨N, hNnormal, hNodd, hcomm⟩
  have hNle : N ≤ oddCore G := by
    rw [oddCore]
    exact le_sSup ⟨hNnormal, hNodd⟩
  rw [Subgroup.mem_center_iff]
  intro q
  refine QuotientGroup.induction_on q ?_
  intro g
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq_iff_div_mem]
  apply hNle
  simpa only [div_eq_mul_inv, mul_inv_rev, mul_assoc] using hcomm g

theorem mem_center_mod_oddCore_of_not_mem_conjugacyCommutatorSubgroup
    {G : Type*} [Group G] [Finite G] (P : Sylow 2 G)
    {m : ℕ} [NeZero m] (e : P ≃* QuaternionGroup m)
    (t : G) (htP : t ∈ (P : Subgroup G)) (ht : orderOf t = 2)
    (hnot : t ∉ conjugacyCommutatorSubgroup t) :
    (QuotientGroup.mk t : G ⧸ oddCore G) ∈
      Subgroup.center (G ⧸ oddCore G) := by
  apply mem_center_mod_oddCore_of_odd_normal_commutators t
  refine ⟨conjugacyCommutatorSubgroup t, inferInstance, ?_, ?_⟩
  · exact (conjugacyCommutatorSubgroup_odd_iff P e t htP ht).mpr hnot
  · exact conjugacy_commutator_mem_subgroup t

theorem mem_centralizer_of_conj_mem_quaternion_sylow
    {G : Type*} [Group G] [Finite G] (P : Sylow 2 G)
    {m : ℕ} [NeZero m] (e : P ≃* QuaternionGroup m)
    (t : G) (htP : t ∈ (P : Subgroup G)) (ht : orderOf t = 2)
    (x g : G) (hxP : x ∈ (P : Subgroup G)) (hxne : x ≠ 1)
    (hconjP : g * x * g⁻¹ ∈ (P : Subgroup G)) :
    g ∈ Subgroup.centralizer {t} := by
  have hxPne : (⟨x, hxP⟩ : P) ≠ 1 := by
    intro h
    apply hxne
    exact Subtype.ext_iff.mp h
  have htwoP : 2 ∣ orderOf (⟨x, hxP⟩ : P) := P.2.dvd_orderOf hxPne
  have htwo : 2 ∣ orderOf x := by
    rw [Subgroup.orderOf_mk x hxP] at htwoP
    exact htwoP
  let z := x ^ (orderOf x / 2)
  have hz : orderOf z = 2 :=
    orderOf_pow_orderOf_div (orderOf_pos x).ne' htwo
  have hzP : z ∈ (P : Subgroup G) := P.pow_mem hxP _
  have hconjzP : g * z * g⁻¹ ∈ (P : Subgroup G) := by
    change (MulAut.conj g) z ∈ (P : Subgroup G)
    rw [show (MulAut.conj g) z = (g * x * g⁻¹) ^ (orderOf x / 2) by
      simp only [z, map_pow]
      rfl]
    exact P.pow_mem hconjP _
  have hconjz : orderOf (g * z * g⁻¹) = 2 := by
    calc
      orderOf (g * z * g⁻¹) = orderOf ((MulAut.conj g) z) := by rfl
      _ = orderOf z := (MulAut.conj g).orderOf_eq z
      _ = 2 := hz
  have hzt : z = t :=
    eq_of_mem_quaternion_subgroup_of_order_two e hzP htP hz ht
  have hconjzt : g * z * g⁻¹ = t :=
    eq_of_mem_quaternion_subgroup_of_order_two e hconjzP htP hconjz ht
  rw [(Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _))]
  apply mul_inv_eq_iff_eq_mul.mp
  simpa only [hzt] using hconjzt

theorem focalSubgroup_le_centralizer_commutator
    {G : Type*} [Group G] [Finite G] (P : Sylow 2 G)
    {m : ℕ} [NeZero m] (e : P ≃* QuaternionGroup m)
    (t : G) (htP : t ∈ (P : Subgroup G)) (ht : orderOf t = 2) :
    P.focalSubgroup ≤
      (_root_.commutator (Subgroup.centralizer {t})).map
        (Subgroup.centralizer {t}).subtype := by
  let C := Subgroup.centralizer {t}
  rw [Subgroup.focalSubgroup_def, Subgroup.closure_le]
  rintro z ⟨hzP, x, hxP, g, rfl⟩
  by_cases hx : x = 1
  · subst x
    simp
  have hconjInvP : g * x⁻¹ * g⁻¹ ∈ (P : Subgroup G) := by
    have hprod : x⁻¹ * ⁅x, g⁆ ∈ (P : Subgroup G) := P.mul_mem (P.inv_mem hxP) hzP
    convert hprod using 1
    group
  have hconjP : g * x * g⁻¹ ∈ (P : Subgroup G) := by
    have := P.inv_mem hconjInvP
    convert this using 1
    group
  have hgC : g ∈ C :=
    mem_centralizer_of_conj_mem_quaternion_sylow P e t htP ht x g hxP hx hconjP
  have hxC : x ∈ C := quaternion_sylow_le_centralizer e t htP ht hxP
  let xC : C := ⟨x, hxC⟩
  let gC : C := ⟨g, hgC⟩
  refine ⟨⁅xC, gC⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top xC)
    (Subgroup.mem_top gC), ?_⟩
  change (↑(⁅xC, gC⁆) : G) = ⁅x, g⁆
  rfl

theorem commutator_inf_quaternion_sylow_le_centralizer_commutator
    {G : Type*} [Group G] [Finite G] (P : Sylow 2 G)
    {m : ℕ} [NeZero m] (e : P ≃* QuaternionGroup m)
    (t : G) (htP : t ∈ (P : Subgroup G)) (ht : orderOf t = 2) :
    _root_.commutator G ⊓ (P : Subgroup G) ≤
      (_root_.commutator (Subgroup.centralizer {t})).map
        (Subgroup.centralizer {t}).subtype := by
  rw [Subgroup.commutator_inf_eq_focalSubgroup P]
  exact focalSubgroup_le_centralizer_commutator P e t htP ht

theorem quaternion_sylow_le_centralizer_commutator_of_perfect
    {G : Type*} [Group G] [Finite G] (P : Sylow 2 G)
    {m : ℕ} [NeZero m] (e : P ≃* QuaternionGroup m)
    (t : G) (htP : t ∈ (P : Subgroup G)) (ht : orderOf t = 2)
    (hperfect : _root_.commutator G = ⊤) :
    (P : Subgroup G) ≤
      (_root_.commutator (Subgroup.centralizer {t})).map
        (Subgroup.centralizer {t}).subtype := by
  intro x hxP
  apply commutator_inf_quaternion_sylow_le_centralizer_commutator P e t htP ht
  exact ⟨hperfect.symm ▸ Subgroup.mem_top x, hxP⟩

theorem mem_centralizer_of_conj_mem_unique_involution_sylow
    {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) (t : G) (htP : t ∈ (P : Subgroup G))
    (hunique : ∀ x : P, orderOf x = 2 → x = (⟨t, htP⟩ : P))
    (x g : G) (hxP : x ∈ (P : Subgroup G)) (hxne : x ≠ 1)
    (hconjP : g * x * g⁻¹ ∈ (P : Subgroup G)) :
    g ∈ Subgroup.centralizer {t} := by
  let y := g * x * g⁻¹
  have hyne : y ≠ 1 := by
    intro hy
    apply hxne
    calc
      x = g⁻¹ * y * g := by simp only [y]; group
      _ = 1 := by rw [hy]; simp
  have hxpow := pow_half_orderOf_eq_unique_sylow_involution
    P t htP hunique x hxP hxne
  have hypow := pow_half_orderOf_eq_unique_sylow_involution
    P t htP hunique y hconjP hyne
  have hyord : orderOf y = orderOf x := by
    change orderOf ((MulAut.conj g) x) = orderOf x
    exact (MulAut.conj g).orderOf_eq x
  rw [(Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _))]
  apply mul_inv_eq_iff_eq_mul.mp
  calc
    g * t * g⁻¹ = g * (x ^ (orderOf x / 2)) * g⁻¹ := by rw [hxpow]
    _ = y ^ (orderOf x / 2) := by
      change (MulAut.conj g) (x ^ (orderOf x / 2)) = _
      rw [map_pow]
      rfl
    _ = y ^ (orderOf y / 2) := by rw [hyord]
    _ = t := hypow

theorem focalSubgroup_le_centralizer_commutator_of_unique_involution
    {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) (t : G) (htP : t ∈ (P : Subgroup G))
    (ht : orderOf t = 2)
    (hunique : ∀ x : P, orderOf x = 2 → x = (⟨t, htP⟩ : P)) :
    P.focalSubgroup ≤
      (_root_.commutator (Subgroup.centralizer {t})).map
        (Subgroup.centralizer {t}).subtype := by
  let C := Subgroup.centralizer {t}
  rw [Subgroup.focalSubgroup_def, Subgroup.closure_le]
  rintro z ⟨hzP, x, hxP, g, rfl⟩
  by_cases hx : x = 1
  · subst x
    simp
  have hconjInvP : g * x⁻¹ * g⁻¹ ∈ (P : Subgroup G) := by
    have hprod : x⁻¹ * ⁅x, g⁆ ∈ (P : Subgroup G) :=
      P.mul_mem (P.inv_mem hxP) hzP
    convert hprod using 1
    group
  have hconjP : g * x * g⁻¹ ∈ (P : Subgroup G) := by
    have := P.inv_mem hconjInvP
    convert this using 1
    group
  have hgC : g ∈ C :=
    mem_centralizer_of_conj_mem_unique_involution_sylow
      P t htP hunique x g hxP hx hconjP
  have hxC : x ∈ C := unique_involution_sylow_le_centralizer
    P t htP ht hunique hxP
  let xC : C := ⟨x, hxC⟩
  let gC : C := ⟨g, hgC⟩
  refine ⟨⁅xC, gC⁆, Subgroup.commutator_mem_commutator
    (Subgroup.mem_top xC) (Subgroup.mem_top gC), ?_⟩
  rfl

theorem unique_involution_sylow_le_centralizer_commutator_of_perfect
    {G : Type*} [Group G] [Finite G] [Group.IsPerfect G]
    (P : Sylow 2 G) (t : G) (htP : t ∈ (P : Subgroup G))
    (ht : orderOf t = 2)
    (hunique : ∀ x : P, orderOf x = 2 → x = (⟨t, htP⟩ : P)) :
    (P : Subgroup G) ≤
      (_root_.commutator (Subgroup.centralizer {t})).map
        (Subgroup.centralizer {t}).subtype := by
  intro x hxP
  apply focalSubgroup_le_centralizer_commutator_of_unique_involution
    P t htP ht hunique
  rw [← Subgroup.commutator_inf_eq_focalSubgroup P]
  exact ⟨(inferInstance : Group.IsPerfect G).commutator_eq_top.symm ▸
    Subgroup.mem_top x, hxP⟩

open scoped IsMulCommutative in
theorem involution_mem_commutator_of_transfer
    {G : Type*} [Group G] [Finite G] [Group.IsPerfect G]
    (P : Sylow 2 G) (t : G) (htP : t ∈ (P : Subgroup G))
    (ht : orderOf t = 2)
    (hunique : ∀ x : P, orderOf x = 2 → x = (⟨t, htP⟩ : P))
    (D : Subgroup G) (hPD : (P : Subgroup G) ≤ D)
    (hDC : D ≤ Subgroup.centralizer {t}) :
    (⟨t, hPD htP⟩ : D) ∈ _root_.commutator D := by
  letI : IsMulCommutative (D ⧸ _root_.commutator D) :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr le_rfl
  let q : D →* D ⧸ _root_.commutator D :=
    QuotientGroup.mk' (_root_.commutator D)
  let V : G →* D ⧸ _root_.commutator D :=
    MonoidHom.transfer (G := G) q
  have ht_sq : t ^ 2 = 1 := by
    rw [← ht]
    exact pow_orderOf_eq_one t
  have hkey : ∀ (k : ℕ) (g : G), g⁻¹ * t ^ k * g ∈ D →
      g⁻¹ * t ^ k * g = t ^ k := by
    intro k g hg
    obtain ⟨j, hj | hj⟩ := Nat.even_or_odd' k
    · subst k
      simp [pow_mul, ht_sq]
    · subst k
      simp only [pow_add, pow_mul, ht_sq, one_pow, one_mul, pow_one] at hg ⊢
      have hcomm := (Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _)).mp (hDC hg)
      have hiso := unique_involution_sylow_isolated P t htP ht hunique g⁻¹ (by
        simpa only [inv_inv] using hcomm)
      simpa only [inv_inv] using hiso
  have htransfer := MonoidHom.transfer_eq_pow q t hkey
  have htker : t ∈ V.ker := by
    apply Group.Abelianization.commutator_le_ker V
    rw [(inferInstance : Group.IsPerfect G).commutator_eq_top]
    exact Subgroup.mem_top t
  have hVt : V t = 1 := MonoidHom.mem_ker.mp htker
  have hDodd : Odd D.index := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    intro htwo
    exact P.not_dvd_index (htwo.trans (Subgroup.index_dvd_of_le hPD))
  have htpow : t ^ D.index = t := by
    rw [← pow_mod_orderOf t D.index, ht, Nat.odd_iff.mp hDodd, pow_one]
  have hqt : q (⟨t, hPD htP⟩ : D) = 1 := by
    calc
      q (⟨t, hPD htP⟩ : D) =
          q ⟨t ^ D.index, MonoidHom.transfer_eq_pow_aux t hkey⟩ := by
            apply congrArg q
            apply Subtype.ext
            exact htpow.symm
      _ = V t := htransfer.symm
      _ = 1 := hVt
  exact (QuotientGroup.eq_one_iff (⟨t, hPD htP⟩ : D)).mp hqt

theorem involution_mem_second_centralizer_commutator_of_perfect
    {G : Type*} [Group G] [Finite G] [Group.IsPerfect G]
    (P : Sylow 2 G) (t : G) (htP : t ∈ (P : Subgroup G))
    (ht : orderOf t = 2)
    (hunique : ∀ x : P, orderOf x = 2 → x = (⟨t, htP⟩ : P)) :
    let C := Subgroup.centralizer {t}
    let D := (_root_.commutator C).map C.subtype
    ∃ htD : t ∈ D, (⟨t, htD⟩ : D) ∈ _root_.commutator D := by
  let C := Subgroup.centralizer {t}
  let D := (_root_.commutator C).map C.subtype
  have hPD : (P : Subgroup G) ≤ D :=
    unique_involution_sylow_le_centralizer_commutator_of_perfect
      P t htP ht hunique
  have hDC : D ≤ C := by
    rintro x ⟨y, hy, rfl⟩
    exact y.property
  have htD : t ∈ D := hPD htP
  exact ⟨htD, involution_mem_commutator_of_transfer
    P t htP ht hunique D hPD hDC⟩

theorem mem_centralizer_commutator_of_mem_commutator
    {G : Type*} [Group G] [Finite G] (P : Sylow 2 G)
    {m : ℕ} [NeZero m] (e : P ≃* QuaternionGroup m)
    (t : G) (htP : t ∈ (P : Subgroup G)) (ht : orderOf t = 2)
    (htcomm : t ∈ _root_.commutator G) :
    (⟨t, quaternion_sylow_le_centralizer e t htP ht htP⟩ :
      Subgroup.centralizer {t}) ∈
      _root_.commutator (Subgroup.centralizer {t}) := by
  have htFocal : t ∈ P.focalSubgroup := by
    rw [← Subgroup.commutator_inf_eq_focalSubgroup P]
    exact ⟨htcomm, htP⟩
  have htMap := focalSubgroup_le_centralizer_commutator P e t htP ht htFocal
  obtain ⟨y, hy, hyt⟩ := htMap
  have hy_eq : y =
      (⟨t, quaternion_sylow_le_centralizer e t htP ht htP⟩ :
        Subgroup.centralizer {t}) := by
    apply Subtype.ext
    exact hyt
  rwa [← hy_eq]

theorem mem_center_mod_oddCore_of_not_mem_centralizer_commutator
    {G : Type*} [Group G] [Finite G] (P : Sylow 2 G)
    {m : ℕ} [NeZero m] (e : P ≃* QuaternionGroup m)
    (t : G) (htP : t ∈ (P : Subgroup G)) (ht : orderOf t = 2)
    (hnot :
      (⟨t, quaternion_sylow_le_centralizer e t htP ht htP⟩ :
        Subgroup.centralizer {t}) ∉
        _root_.commutator (Subgroup.centralizer {t})) :
    (QuotientGroup.mk t : G ⧸ oddCore G) ∈
      Subgroup.center (G ⧸ oddCore G) := by
  have ht_not_comm : t ∉ _root_.commutator G := by
    intro htcomm
    exact hnot (mem_centralizer_commutator_of_mem_commutator P e t htP ht htcomm)
  apply mem_center_mod_oddCore_of_odd_normal_commutators t
  refine ⟨_root_.commutator G, inferInstance,
    (odd_card_normal_iff_not_mem_quaternion_involution P e t htP ht
      (_root_.commutator G)).mpr ht_not_comm, ?_⟩
  intro g
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top t)

theorem map_mem_commutator
    {G H : Type*} [Group G] [Group H] (f : G →* H) {x : G}
    (hx : x ∈ _root_.commutator G) :
    f x ∈ _root_.commutator H := by
  have hxmap : f x ∈ (_root_.commutator G).map f :=
    Subgroup.mem_map_of_mem f hx
  apply (show (_root_.commutator G).map f ≤ _root_.commutator H by
    rw [_root_.commutator_def, Subgroup.map_commutator]
    exact Subgroup.commutator_mono le_top le_top)
  exact hxmap

theorem map_mem_centralizer_commutator
    {G H : Type*} [Group G] [Group H] (f : G →* H) (t : G)
    (h :
      (⟨t, by simp [(Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _))]⟩ :
        Subgroup.centralizer {t}) ∈
        _root_.commutator (Subgroup.centralizer {t})) :
    (⟨f t, by simp [(Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _))]⟩ :
      Subgroup.centralizer {f t}) ∈
      _root_.commutator (Subgroup.centralizer {f t}) := by
  let C := Subgroup.centralizer {t}
  let D := Subgroup.centralizer {f t}
  let fC : C →* D :=
    (f.comp C.subtype).codRestrict D fun x => by
      have hxcomm := x.property
      rw [(Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _))] at hxcomm ⊢
      change f (x : G) * f t = f t * f (x : G)
      simpa only [map_mul] using congrArg f hxcomm
  have hmapped := map_mem_commutator fC h
  convert hmapped using 1
  apply Subtype.ext
  rfl

theorem normalClosure_quaternion_involution_le_nontrivial_normal
    {G : Type*} [Group G] [Finite G] (P : Sylow 2 G)
    {m : ℕ} [NeZero m] (e : P ≃* QuaternionGroup m)
    (t : G) (htP : t ∈ (P : Subgroup G)) (ht : orderOf t = 2)
    (hO : oddCore G = ⊥) (N : Subgroup G) (hNnormal : N.Normal)
    (hNne : N ≠ ⊥) :
    Subgroup.normalClosure {t} ≤ N := by
  letI : N.Normal := hNnormal
  have htN : t ∈ N := by
    by_contra htN
    have hNodd : Odd (Nat.card N) :=
      (odd_card_normal_iff_not_mem_quaternion_involution P e t htP ht N).mpr htN
    have hNle : N ≤ oddCore G := by
      rw [oddCore]
      exact le_sSup ⟨hNnormal, hNodd⟩
    exact hNne (le_bot_iff.mp (hO ▸ hNle))
  apply Subgroup.normalClosure_le_normal
  simpa only [Set.singleton_subset_iff]

theorem exists_perfect_normal_subgroup_containing_quaternion_involution
    {G : Type*} [Group G] [Finite G] (P : Sylow 2 G)
    {m : ℕ} [NeZero m] (e : P ≃* QuaternionGroup m)
    (t : G) (htP : t ∈ (P : Subgroup G)) (ht : orderOf t = 2)
    (hO : oddCore G = ⊥)
    (hnosolv : ¬∃ N : Subgroup G,
      N.Normal ∧ N ≠ ⊥ ∧ Group.IsSolvable N) :
    ∃ K : Subgroup G, K = Subgroup.normalClosure {t} ∧ K.Normal ∧
      t ∈ K ∧ Group.IsPerfect K := by
  let K : Subgroup G := Subgroup.normalClosure {t}
  have htK : t ∈ K := Subgroup.subset_normalClosure (Set.mem_singleton t)
  have hKne : K ≠ ⊥ := by
    intro hK
    have ht_one : t = 1 := Subgroup.mem_bot.mp (hK ▸ htK)
    rw [ht_one, orderOf_one] at ht
    norm_num at ht
  let D : Subgroup G := ⁅K, K⁆
  letI : D.Normal := inferInstance
  have htD : t ∈ D := by
    by_contra htD
    have hDodd : Odd (Nat.card D) :=
      (odd_card_normal_iff_not_mem_quaternion_involution P e t htP ht D).mpr htD
    have hDle : D ≤ oddCore G := by
      rw [oddCore]
      exact le_sSup ⟨inferInstance, hDodd⟩
    have hDbot : D = ⊥ := le_bot_iff.mp (hO ▸ hDle)
    have hKcomm : IsMulCommutative K := by
      apply (commutator_eq_bot_iff K).mp
      rw [← Subgroup.map_subtype_inj, Subgroup.map_subtype_commutator,
        Subgroup.map_bot]
      exact hDbot
    have hKsolv : Group.IsSolvable K :=
      Group.isSolvable_of_comm hKcomm.is_comm.comm
    exact hnosolv ⟨K, inferInstance, hKne, hKsolv⟩
  have hD_eq_K : D = K := by
    apply le_antisymm
    · exact Subgroup.commutator_le_self K
    · apply Subgroup.normalClosure_le_normal
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst x
      exact htD
  exact ⟨K, rfl, inferInstance, htK, Subgroup.isPerfect_iff.mpr hD_eq_K⟩

theorem centralizer_normalClosure_quaternion_involution_eq_bot
    {G : Type*} [Group G] [Finite G] (P : Sylow 2 G)
    {m : ℕ} [NeZero m] (e : P ≃* QuaternionGroup m)
    (t : G) (htP : t ∈ (P : Subgroup G)) (ht : orderOf t = 2)
    (hO : oddCore G = ⊥)
    (hnosolv : ¬∃ N : Subgroup G,
      N.Normal ∧ N ≠ ⊥ ∧ Group.IsSolvable N) :
    Subgroup.centralizer (Subgroup.normalClosure {t} : Set G) = ⊥ := by
  let K : Subgroup G := Subgroup.normalClosure {t}
  have htK : t ∈ K := Subgroup.subset_normalClosure (Set.mem_singleton t)
  have hKne : K ≠ ⊥ := by
    intro hK
    have ht_one : t = 1 := Subgroup.mem_bot.mp (hK ▸ htK)
    rw [ht_one, orderOf_one] at ht
    norm_num at ht
  let C : Subgroup G := Subgroup.centralizer (K : Set G)
  letI : C.Normal := inferInstance
  by_contra hCne
  have hKleC : K ≤ C :=
    normalClosure_quaternion_involution_le_nontrivial_normal
      P e t htP ht hO C inferInstance hCne
  have hKcomm : IsMulCommutative K :=
    Subgroup.le_centralizer_iff_isMulCommutative.mp hKleC
  have hKsolv : Group.IsSolvable K := Group.isSolvable_of_comm hKcomm.is_comm.comm
  exact hnosolv ⟨K, inferInstance, hKne, hKsolv⟩

theorem quaternion_involution_mem_commutator {m : ℕ} [NeZero m]
    (hm_even : Even m) :
    QuaternionGroup.a m ∈ _root_.commutator (QuaternionGroup m) := by
  obtain ⟨k, rfl⟩ := hm_even
  have hcomm :
      ⁅QuaternionGroup.xa (0 : ZMod (2 * (k + k))),
        QuaternionGroup.a (k : ZMod (2 * (k + k)))⁆ =
        QuaternionGroup.a (k + k : ℕ) := by
    have hxinv :
        (QuaternionGroup.xa (0 : ZMod (2 * (k + k))))⁻¹ =
          QuaternionGroup.xa (k + k : ℕ) := by
      apply inv_eq_of_mul_eq_one_right
      rw [QuaternionGroup.xa_mul_xa, QuaternionGroup.one_def]
      congr 1
      simpa [two_mul, ← Nat.cast_add] using
        (ZMod.natCast_self (2 * (k + k)))
    have hainv :
        (QuaternionGroup.a (k : ZMod (2 * (k + k))))⁻¹ =
          QuaternionGroup.a (-k : ZMod (2 * (k + k))) := by
      apply inv_eq_of_mul_eq_one_right
      simp
    rw [commutatorElement_def, hxinv, hainv]
    simp only [QuaternionGroup.xa_mul_a, QuaternionGroup.xa_mul_xa,
      QuaternionGroup.a_mul_a]
    congr 1
    push_cast
    ring
  rw [← hcomm]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _)
    (Subgroup.mem_top _)

theorem quaternion_sylow_involution_mem_commutator
    {G : Type*} [Group G] {P : Subgroup G} {m : ℕ} [NeZero m]
    (e : P ≃* QuaternionGroup m) (t : G) (htP : t ∈ P)
    (ht : orderOf t = 2) (hm_even : Even m) :
    (⟨t, htP⟩ : P) ∈ _root_.commutator P := by
  have htq_order : orderOf (e (⟨t, htP⟩ : P)) = 2 := by
    rw [e.orderOf_eq, ← Subgroup.orderOf_coe]
    exact ht
  have htq : e (⟨t, htP⟩ : P) = QuaternionGroup.a m :=
    quaternion_eq_central_involution htq_order
  have ha := quaternion_involution_mem_commutator hm_even
  have hmapped := map_mem_commutator e.symm.toMonoidHom ha
  have heq : e.symm (QuaternionGroup.a m) = (⟨t, htP⟩ : P) := by
    apply e.injective
    simpa only [e.apply_symm_apply] using htq.symm
  change e.symm (QuaternionGroup.a m) ∈ _root_.commutator P at hmapped
  rwa [heq] at hmapped

theorem quaternion_sylow_involution_mem_centralizer_commutator
    {G : Type*} [Group G] {P : Subgroup G} {m : ℕ} [NeZero m]
    (e : P ≃* QuaternionGroup m) (t : G) (htP : t ∈ P)
    (ht : orderOf t = 2) (hm_even : Even m) :
    (⟨t, quaternion_sylow_le_centralizer e t htP ht htP⟩ :
      Subgroup.centralizer {t}) ∈
      _root_.commutator (Subgroup.centralizer {t}) := by
  let C := Subgroup.centralizer {t}
  let f : P →* C :=
    P.subtype.codRestrict C fun x =>
      quaternion_sylow_le_centralizer e t htP ht x.property
  have htcomm := quaternion_sylow_involution_mem_commutator
    e t htP ht hm_even
  have hmapped := map_mem_commutator f htcomm
  convert hmapped using 1
  apply Subtype.ext
  rfl

open Representation

noncomputable def permutationAugmentation
    (k G X : Type*) [CommSemiring k] [Group G] [MulAction G X] :
    (Representation.ofMulAction k G X).IntertwiningMap
      (Representation.trivial k G k) :=
  (Finsupp.linearCombination k (fun _ : X => (1 : k))).intertwiningMap_of_isIntertwiningMap
    (Representation.ofMulAction k G X) (Representation.trivial k G k) fun g => by
      intro f
      induction f using Finsupp.induction with
      | zero => simp [Representation.trivial]
      | single_add x r f hr hx ih =>
          simp [Representation.ofMulAction_single, Representation.trivial, ih]

@[simp]
theorem permutationAugmentation_apply
    {k G X : Type*} [CommSemiring k] [Group G] [MulAction G X]
    (f : X →₀ k) :
    permutationAugmentation k G X f =
      Finsupp.linearCombination k (fun _ : X => (1 : k)) f := rfl

noncomputable def permutationAugmentationSubrepresentation
    (k G X : Type*) [CommSemiring k] [Group G] [MulAction G X] :
    Subrepresentation (Representation.ofMulAction k G X) :=
  (permutationAugmentation k G X).ker

theorem augmentation_domLCongr
    {k X Y : Type*} [CommSemiring k] (e : X ≃ Y) (f : X →₀ k) :
    Finsupp.linearCombination k (fun _ : Y => (1 : k))
        ((Finsupp.domLCongr e : (X →₀ k) ≃ₗ[k] (Y →₀ k)) f) =
      Finsupp.linearCombination k (fun _ : X => (1 : k)) f := by
  induction f using Finsupp.induction with
  | zero => simp
  | single_add x r f hr hx ih =>
      change Finsupp.linearCombination k (fun _ : Y => (1 : k))
          ((Finsupp.domLCongr e : (X →₀ k) ≃ₗ[k] (Y →₀ k))
            (Finsupp.single x r + f)) = _
      simp only [map_add, Finsupp.domLCongr_single,
        Finsupp.linearCombination_single]
      simpa only [smul_eq_mul, mul_one, Function.comp_apply] using
        congrArg (r + ·) ih

noncomputable def permutationAugmentationKernelEquiv
    {k G X Y : Type*} [CommSemiring k] [Group G]
    [MulAction G X] [MulAction G Y]
    (e : X ≃ Y) (he : ∀ g : G, ∀ x : X, e (g • x) = g • e x) :
    (permutationAugmentationSubrepresentation k G X).toRepresentation.Equiv
      (permutationAugmentationSubrepresentation k G Y).toRepresentation :=
  Representation.Equiv.mk
    { toFun := fun f => ⟨
        (Finsupp.domLCongr e : (X →₀ k) ≃ₗ[k] (Y →₀ k)) f.1, by
          change permutationAugmentation k G Y
            ((Finsupp.domLCongr e : (X →₀ k) ≃ₗ[k] (Y →₀ k)) f.1) = 0
          rw [permutationAugmentation_apply, augmentation_domLCongr]
          exact f.2⟩
      invFun := fun f => ⟨
        (Finsupp.domLCongr e.symm : (Y →₀ k) ≃ₗ[k] (X →₀ k)) f.1, by
          change permutationAugmentation k G X
            ((Finsupp.domLCongr e.symm : (Y →₀ k) ≃ₗ[k] (X →₀ k)) f.1) = 0
          rw [permutationAugmentation_apply, augmentation_domLCongr]
          exact f.2⟩
      left_inv := fun f => by
        apply Subtype.ext
        exact (Finsupp.domLCongr e).symm_apply_apply f.1
      right_inv := fun f => by
        apply Subtype.ext
        exact (Finsupp.domLCongr e).apply_symm_apply f.1
      map_add' := fun f g => by
        apply Subtype.ext
        change (Finsupp.domLCongr e : (X →₀ k) ≃ₗ[k] (Y →₀ k)) (f.1 + g.1) =
          (Finsupp.domLCongr e : (X →₀ k) ≃ₗ[k] (Y →₀ k)) f.1 +
            (Finsupp.domLCongr e : (X →₀ k) ≃ₗ[k] (Y →₀ k)) g.1
        exact map_add _ _ _
      map_smul' := fun r f => by
        apply Subtype.ext
        change (Finsupp.domLCongr e : (X →₀ k) ≃ₗ[k] (Y →₀ k)) (r • f.1) =
          r • (Finsupp.domLCongr e : (X →₀ k) ≃ₗ[k] (Y →₀ k)) f.1
        exact map_smul _ _ _ } fun g => by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    exact DFunLike.congr_fun
      ((permutationRepresentationEquiv e he).toIntertwiningMap.2 g) f.1

theorem augmentation_option_eq
    {k X : Type*} [CommSemiring k] (f : Option X →₀ k) :
    Finsupp.linearCombination k (fun _ : Option X => (1 : k)) f =
      (finsuppOptionLinearEquiv k X f).1 +
        Finsupp.linearCombination k (fun _ : X => (1 : k))
          (finsuppOptionLinearEquiv k X f).2 := by
  induction f using Finsupp.induction with
  | zero => simp
  | single_add x r f hr hx ih =>
      cases x with
      | none => simp [ih, add_assoc]
      | some x => simp [ih, add_left_comm, add_comm]

theorem neg_eq_self_zmod_two (x : ZMod 2) : -x = x := by
  have htwo : (2 : ZMod 2) = 0 := by decide
  calc
    -x = -x + (2 : ZMod 2) * x := by rw [htwo, zero_mul, add_zero]
    _ = x := by ring

theorem add_self_zmod_two (x : ZMod 2) : x + x = 0 := by
  calc
    x + x = x + -x := congrArg (x + ·) (neg_eq_self_zmod_two x).symm
    _ = 0 := add_neg_cancel x

noncomputable def optionAugmentationKernelLinearEquiv
    (G X : Type*) [Group G] [MulAction G X] :
    (permutationAugmentationSubrepresentation (ZMod 2) G
      (Option X)).toSubmodule ≃ₗ[ZMod 2] (X →₀ ZMod 2) where
  toFun f := (finsuppOptionLinearEquiv (ZMod 2) X f.1).2
  invFun f := ⟨(finsuppOptionLinearEquiv (ZMod 2) X).symm
      (Finsupp.linearCombination (ZMod 2) (fun _ : X => (1 : ZMod 2)) f, f), by
    change permutationAugmentation (ZMod 2) G (Option X)
      ((finsuppOptionLinearEquiv (ZMod 2) X).symm
        (Finsupp.linearCombination (ZMod 2) (fun _ : X => (1 : ZMod 2)) f, f)) = 0
    rw [permutationAugmentation_apply, augmentation_option_eq]
    simp only [LinearEquiv.apply_symm_apply, add_self_zmod_two]⟩
  left_inv f := by
    apply Subtype.ext
    apply (finsuppOptionLinearEquiv (ZMod 2) X).injective
    apply Prod.ext
    · have hf := f.2
      change permutationAugmentation (ZMod 2) G (Option X) f.1 = 0 at hf
      rw [permutationAugmentation_apply, augmentation_option_eq] at hf
      rw [LinearEquiv.apply_symm_apply]
      exact ((eq_neg_of_add_eq_zero_left hf).trans (neg_eq_self_zmod_two _)).symm
    · rw [LinearEquiv.apply_symm_apply]
  right_inv f := by
    change ((finsuppOptionLinearEquiv (ZMod 2) X)
      ((finsuppOptionLinearEquiv (ZMod 2) X).symm
        (Finsupp.linearCombination (ZMod 2) (fun _ : X => (1 : ZMod 2)) f, f))).2 = f
    rw [LinearEquiv.apply_symm_apply]
  map_add' f g := by
    exact congrArg Prod.snd
      (map_add (finsuppOptionLinearEquiv (ZMod 2) X) f.1 g.1)
  map_smul' r f := by
    exact congrArg Prod.snd
      (map_smul (finsuppOptionLinearEquiv (ZMod 2) X) r f.1)

noncomputable def optionAugmentationKernelRepresentationEquiv
    (G X : Type*) [Group G] [MulAction G X] :
    (permutationAugmentationSubrepresentation (ZMod 2) G
      (Option X)).toRepresentation.Equiv
      (Representation.ofMulAction (ZMod 2) G X) :=
  Representation.Equiv.mk
    { optionAugmentationKernelLinearEquiv G X with
      toFun := fun f => (finsuppOptionLinearEquiv (ZMod 2) X f.1).2
      invFun := fun f => ⟨
        (finsuppOptionLinearEquiv (ZMod 2) X).symm
          (Finsupp.linearCombination (ZMod 2) (fun _ : X => (1 : ZMod 2)) f, f), by
          change permutationAugmentation (ZMod 2) G (Option X)
            ((finsuppOptionLinearEquiv (ZMod 2) X).symm
              (Finsupp.linearCombination (ZMod 2)
                (fun _ : X => (1 : ZMod 2)) f, f)) = 0
          rw [permutationAugmentation_apply, augmentation_option_eq]
          simp only [LinearEquiv.apply_symm_apply, add_self_zmod_two]⟩ } fun g => by
    apply LinearMap.ext
    intro f
    exact congrArg Prod.snd <|
      DFunLike.congr_fun
        ((optionPermutationRepresentationEquiv
          (ZMod 2) G X).toIntertwiningMap.2 g) f.1

noncomputable def centralizerCosetsAugmentationKernelRepresentationEquiv
    {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) (t : G) (htP : t ∈ (P : Subgroup G))
    (ht : orderOf t = 2)
    (hunique : ∀ x : P, orderOf x = 2 → x = (⟨t, htP⟩ : P)) :
    (permutationAugmentationSubrepresentation (ZMod 2) P
      (G ⧸ Subgroup.centralizer {t})).toRepresentation.Equiv
      (Representation.free (ZMod 2) P
        (Quotient (MulAction.orbitRel P
          (offBaseCentralizerCosets P t htP ht hunique)))) :=
  (permutationAugmentationKernelEquiv
    (centralizerCosetsEquivOptionOffBase P t htP ht hunique)
    (centralizerCosetsEquivOptionOffBase_map_smul
      P t htP ht hunique)).trans <|
  (optionAugmentationKernelRepresentationEquiv P
    (offBaseCentralizerCosets P t htP ht hunique)).trans <|
  offBaseCentralizerCosetsPermutationRepresentationEquiv
    (ZMod 2) P t htP ht hunique

end Submission.Helpers
