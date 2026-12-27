/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Mathlib
import Formal.Cl3DhN2Lattice.D_disc
import Formal.Cl3DhN2Lattice.D_quad_field
import Formal.Cl3DhN2Lattice.D_quad_order
import Formal.Cl3DhN2Lattice.L_quad_field_basis
import Formal.Cl3DhN2Lattice.L_quad_order_basis
import Formal.Cl3DhN2Lattice.L_quot_prime_ring
import Formal.Cl3DhN2Lattice.D_Dp

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma card_ker_mul_card_range {A B : Type*} [Group A] [Group B] (f : A →* B) :
    Nat.card f.ker * Nat.card f.range = Nat.card A := by
  rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv,
    ← Subgroup.index_eq_card, Subgroup.card_mul_index]

private lemma card_cube_eq_one_quot_le {G : Type*} [CommGroup G] [Finite G] (H : Subgroup G) :
    Nat.card {x : G ⧸ H // x ^ 3 = 1} ≤ Nat.card {g : G // g ^ 3 = 1} := by
  let pow3 : G →* G :=
    { toFun := fun g => g ^ 3
      map_one' := one_pow 3
      map_mul' := fun a b => mul_pow a b 3 }
  let S : Subgroup G := H.comap pow3
  let proj : S →* G ⧸ H := (QuotientGroup.mk' H).comp S.subtype
  have hproj_range : Nat.card proj.range = Nat.card {x : G ⧸ H // x ^ 3 = 1} := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
    constructor
    · rintro ⟨⟨g, hg⟩, rfl⟩
      change (QuotientGroup.mk' H g) ^ 3 = 1
      rw [← map_pow]
      change (QuotientGroup.mk (g ^ 3) : G ⧸ H) = 1
      rw [QuotientGroup.eq_one_iff]
      exact hg
    · intro hx
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective H x
      refine ⟨⟨g, ?_⟩, rfl⟩
      change g ^ 3 ∈ H
      rw [← QuotientGroup.eq_one_iff]
      change QuotientGroup.mk' H (g ^ 3) = 1
      rw [map_pow]
      exact hx
  have hproj_ker : Nat.card H = Nat.card proj.ker := by
    refine Nat.card_congr
      { toFun := fun h => ⟨⟨h.1, H.pow_mem h.2 3⟩, by
          change (QuotientGroup.mk h.1 : G ⧸ H) = 1
          rw [QuotientGroup.eq_one_iff]
          exact h.2⟩
        invFun := fun s => ⟨s.1.1, by
          have hs : (QuotientGroup.mk s.1.1 : G ⧸ H) = 1 := s.2
          rw [QuotientGroup.eq_one_iff] at hs
          exact hs⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have h1 : Nat.card H * Nat.card {x : G ⧸ H // x ^ 3 = 1} = Nat.card S := by
    rw [hproj_ker, ← hproj_range, card_ker_mul_card_range proj]
  let ψ : S →* H :=
    { toFun := fun s => ⟨s.1 ^ 3, s.2⟩
      map_one' := Subtype.ext (one_pow 3)
      map_mul' := fun a b => Subtype.ext (mul_pow a.1 b.1 3) }
  have hψ_ker : Nat.card {g : G // g ^ 3 = 1} = Nat.card ψ.ker := by
    refine Nat.card_congr
      { toFun := fun g =>
          ⟨⟨g.1, by change g.1 ^ 3 ∈ H; rw [g.2]; exact H.one_mem⟩, Subtype.ext g.2⟩
        invFun := fun s => ⟨s.1.1, congrArg Subtype.val s.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hψ_range : Nat.card ψ.range ≤ Nat.card H :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have h2 : Nat.card {g : G // g ^ 3 = 1} * Nat.card ψ.range = Nat.card S := by
    rw [hψ_ker, card_ker_mul_card_range ψ]
  have hmul_le :
      Nat.card H * Nat.card {x : G ⧸ H // x ^ 3 = 1} ≤
        Nat.card H * Nat.card {g : G // g ^ 3 = 1} := by
    rw [h1, ← h2, mul_comm (Nat.card H)]
    exact Nat.mul_le_mul_left _ hψ_range
  exact Nat.le_of_mul_le_mul_left hmul_le Nat.card_pos

private lemma card_cube_eq_one_le_of_isCyclic {C : Type*} [Group C] [Finite C] [IsCyclic C] :
    Nat.card {x : C // x ^ 3 = 1} ≤ 3 := by
  obtain ⟨g, hg⟩ := ‹IsCyclic C›
  have hn : 0 < orderOf g := (isOfFinOrder_of_finite g).orderOf_pos
  have hpow_mod : ∀ a : ℕ, g ^ a = g ^ (a % orderOf g) := by
    intro a
    conv_lhs => rw [← Nat.div_add_mod a (orderOf g)]
    rw [pow_add, pow_mul, pow_orderOf_eq_one, one_pow, one_mul]
  have hex : ∀ x : C, ∃ k : ℕ, k < orderOf g ∧ g ^ k = x := by
    intro x
    obtain ⟨m, rfl⟩ := hg x
    cases m with
    | ofNat n =>
      refine ⟨n % orderOf g, Nat.mod_lt n hn, ?_⟩
      change g ^ (n % orderOf g) = g ^ (n : ℤ)
      rw [zpow_natCast]
      exact (hpow_mod n).symm
    | negSucc n =>
      dsimp only
      rw [zpow_negSucc, hpow_mod (n + 1)]
      set r := (n + 1) % orderOf g
      have hr : r < orderOf g := Nat.mod_lt (n + 1) hn
      by_cases hr0 : r = 0
      · exact ⟨0, hn, by simp [hr0]⟩
      · refine ⟨orderOf g - r, by omega, ?_⟩
        calc
          g ^ (orderOf g - r) = g ^ (orderOf g - r) * (g ^ r * (g ^ r)⁻¹) := by
            rw [mul_inv_cancel, mul_one]
          _ = g ^ (orderOf g - r) * g ^ r * (g ^ r)⁻¹ := by rw [mul_assoc]
          _ = (g ^ r)⁻¹ := by
            rw [← pow_add, Nat.sub_add_cancel hr.le, pow_orderOf_eq_one, one_mul]
  let k : {x : C // x ^ 3 = 1} → ℕ := fun x => (hex x.1).choose
  have hk_lt : ∀ x, k x < orderOf g := fun x => (hex x.1).choose_spec.1
  have hk_eq : ∀ x, g ^ k x = x.1 := fun x => (hex x.1).choose_spec.2
  have hk_dvd : ∀ x, orderOf g ∣ 3 * k x := fun x => by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm, pow_mul, hk_eq x, x.2]
  let f : {x : C // x ^ 3 = 1} → Fin 3 := fun x =>
    ⟨3 * k x / orderOf g, by
      have hmul := Nat.mul_div_cancel' (hk_dvd x)
      have hlt := hk_lt x
      nlinarith⟩
  have hfinj : Function.Injective f := by
    intro x y hxy
    have hq : 3 * k x / orderOf g = 3 * k y / orderOf g := congrArg Fin.val hxy
    have hmul : 3 * k x = 3 * k y := by
      rw [← Nat.mul_div_cancel' (hk_dvd x), ← Nat.mul_div_cancel' (hk_dvd y), hq]
    have hk : k x = k y := by omega
    exact Subtype.ext (by rw [← hk_eq x, ← hk_eq y, hk])
  calc
    Nat.card {x : C // x ^ 3 = 1} ≤ Nat.card (Fin 3) := Nat.card_le_card_of_injective f hfinj
    _ = 3 := Nat.card_fin 3

private lemma eq_one_of_pow_eq_one_of_coprime {G : Type*} [Monoid G] {x : G} {m n : ℕ}
    (hm : x ^ m = 1) (hn : x ^ n = 1) (hcop : Nat.Coprime m n) : x = 1 := by
  have hd : orderOf x ∣ Nat.gcd m n :=
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hm) (orderOf_dvd_of_pow_eq_one hn)
  rw [hcop.gcd_eq_one, Nat.dvd_one] at hd
  exact orderOf_eq_one_iff.mp hd

private lemma mul_inv_pow_eq_one_of_commute {G : Type*} [Group G] {a b : G} {n : ℕ}
    (hcomm : Commute a b⁻¹) (ha : a ^ n = 1) (hb : b ^ n = 1) : (a * b⁻¹) ^ n = 1 := by
  rw [hcomm.mul_pow n, inv_pow, ha, hb, inv_one, mul_one]

private lemma one_add_pow_step {R : Type*} [CommRing R] (q k : ℕ) (hk : 1 ≤ k) (β : R) :
    ∃ γ : R, (1 + (q : R) ^ k * β) ^ q = 1 + (q : R) ^ (k + 1) * γ := by
  suffices h : (q : R) ^ (k + 1) ∣ (1 + (q : R) ^ k * β) ^ q - 1 by
    obtain ⟨γ, hγ⟩ := h
    exact ⟨γ, by rw [← hγ]; ring⟩
  rw [add_comm (1 : R), add_pow, Finset.sum_range_succ']
  simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one,
    add_sub_cancel_right]
  apply Finset.dvd_sum
  intro j _
  cases j with
  | zero =>
    simp only [Nat.zero_add, Nat.choose_one_right, pow_succ]
    exact ⟨β, by ring⟩
  | succ m =>
    rw [mul_pow, ← pow_mul]
    have hle : k + 1 ≤ k * (m + 1 + 1) := by nlinarith
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow (q : R) hle) _) _

private lemma one_add_pow_prime_pow {R : Type*} [CommRing R] (q : ℕ) (β : R) :
    ∀ n : ℕ, ∃ γ : R, (1 + (q : R) * β) ^ (q ^ n) = 1 + (q : R) ^ (n + 1) * γ
  | 0 => ⟨β, by simp⟩
  | n + 1 => by
    obtain ⟨γ, hγ⟩ := one_add_pow_prime_pow q β n
    rw [pow_succ, pow_mul, hγ]
    exact one_add_pow_step q (n + 1) (Nat.succ_pos n) γ

private lemma card_cube_eq_one_conductorQuotGroup_pow_le (D₀ q e : ℕ)
    (hq : q.Prime) (hq5 : 5 ≤ q) (he : 1 ≤ e)
    [Finite (quadInt D₀ ⧸ Ideal.span {(q : quadInt D₀)})] :
    Nat.card {x : conductorQuotGroup D₀ (q ^ e) // x ^ 3 = 1} ≤
      Nat.card {y : conductorQuotGroup D₀ q // y ^ 3 = 1} := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have : NeZero (q ^ e) := ⟨pow_ne_zero e hq.ne_zero⟩
  have : Fact q.Prime := ⟨hq⟩
  let Iqe : Ideal (quadInt D₀) := Ideal.span {((q ^ e : ℕ) : quadInt D₀)}
  let Iq : Ideal (quadInt D₀) := Ideal.span {(q : quadInt D₀)}
  have hIle : Iqe ≤ Iq := by
    rw [Ideal.span_singleton_le_span_singleton, Nat.cast_pow]
    exact dvd_pow_self (q : quadInt D₀) (by omega)
  let redRing : (quadInt D₀ ⧸ Iqe) →+* (quadInt D₀ ⧸ Iq) := Ideal.Quotient.factor hIle
  let redUnits : (quadInt D₀ ⧸ Iqe)ˣ →* (quadInt D₀ ⧸ Iq)ˣ := Units.map redRing.toMonoidHom
  have hdvd : q ∣ q ^ e := dvd_pow_self q (by omega)
  let zmodRed : ZMod (q ^ e) →+* ZMod q := ZMod.castHom hdvd (ZMod q)
  have hcomm_ring : ∀ a : ZMod (q ^ e),
      redRing (conductorZModRingHom D₀ (q ^ e) a) = conductorZModRingHom D₀ q (zmodRed a) := by
    intro a
    rw [← ZMod.natCast_zmod_val a, map_natCast, map_natCast, map_natCast, map_natCast]
  have hcomm_units : ∀ w : (ZMod (q ^ e))ˣ,
      redUnits (conductorZModMap D₀ (q ^ e) w) =
        conductorZModMap D₀ q (Units.map zmodRed.toMonoidHom w) := by
    intro w
    ext
    exact hcomm_ring w.1
  have hle_range : (conductorZModMap D₀ (q ^ e)).range ≤
      (conductorZModMap D₀ q).range.comap redUnits := by
    rintro _ ⟨w, rfl⟩
    exact ⟨Units.map zmodRed.toMonoidHom w, (hcomm_units w).symm⟩
  let redQuot : conductorQuotGroup D₀ (q ^ e) →* conductorQuotGroup D₀ q :=
    QuotientGroup.map (conductorZModMap D₀ (q ^ e)).range (conductorZModMap D₀ q).range
      redUnits hle_range
  have hker_pow : ∀ x ∈ redQuot.ker, x ^ (q ^ (e - 1)) = 1 := by
    intro x hx
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
    change redQuot (QuotientGroup.mk u) = 1 at hx
    rw [QuotientGroup.map_mk, QuotientGroup.eq_one_iff] at hx
    obtain ⟨v, hv⟩ := hx
    let n : ℕ := (v : ZMod q).val
    have hndvd : ¬ q ∣ n := by
      intro hd
      have h0 : (n : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff n q).mpr hd
      rw [ZMod.natCast_zmod_val] at h0
      exact Units.ne_zero v h0
    have hcop_q : Nat.Coprime n q := (hq.coprime_iff_not_dvd.mpr hndvd).symm
    have hcop_qe : Nat.Coprime n (q ^ e) := hcop_q.pow_right e
    let w : (ZMod (q ^ e))ˣ := ZMod.unitOfCoprime n hcop_qe
    have hw : Units.map zmodRed.toMonoidHom w = v := by
      ext
      change zmodRed (w : ZMod (q ^ e)) = (v : ZMod q)
      rw [ZMod.coe_unitOfCoprime, map_natCast, ZMod.natCast_zmod_val]
    let u' : (quadInt D₀ ⧸ Iqe)ˣ := u * (conductorZModMap D₀ (q ^ e) w)⁻¹
    have hmk_eq : (QuotientGroup.mk u : conductorQuotGroup D₀ (q ^ e)) = QuotientGroup.mk u' := by
      rw [QuotientGroup.eq]
      change u⁻¹ * (u * (conductorZModMap D₀ (q ^ e) w)⁻¹) ∈ (conductorZModMap D₀ (q ^ e)).range
      rw [inv_mul_cancel_left]
      exact inv_mem ⟨w, rfl⟩
    have hred_u' : redUnits u' = 1 := by
      dsimp only [u']
      rw [map_mul, map_inv, hcomm_units, hw, hv, mul_inv_cancel]
    have hu'_pow : u' ^ (q ^ (e - 1)) = 1 := by
      obtain ⟨α, hα⟩ := Ideal.Quotient.mk_surjective (I := Iqe) (u' : quadInt D₀ ⧸ Iqe)
      have hsub_zero : Ideal.Quotient.mk Iq (α - 1) = 0 := by
        rw [map_sub, map_one]
        have hαq : Ideal.Quotient.mk Iq α = redRing (Ideal.Quotient.mk Iqe α) := rfl
        rw [hαq, hα]
        change (redUnits u' : quadInt D₀ ⧸ Iq) - 1 = 0
        rw [hred_u', Units.val_one, sub_self]
      have hmem : α - 1 ∈ Iq := Ideal.Quotient.eq_zero_iff_mem.mp hsub_zero
      obtain ⟨β, hβ⟩ := Ideal.mem_span_singleton.mp hmem
      have hα_eq : α = 1 + (q : quadInt D₀) * β := by rw [← hβ]; ring
      obtain ⟨γ, hγ⟩ := one_add_pow_prime_pow q β (e - 1)
      have hexp : e - 1 + 1 = e := by omega
      rw [hexp, ← hα_eq] at hγ
      ext
      rw [Units.val_pow_eq_pow_val, Units.val_one, ← hα, ← map_pow, hγ, map_add, map_one, map_mul]
      have hqe_zero : Ideal.Quotient.mk Iqe ((q : quadInt D₀) ^ e) = 0 := by
        rw [Ideal.Quotient.eq_zero_iff_mem, ← Nat.cast_pow]
        exact Ideal.subset_span (Set.mem_singleton _)
      rw [hqe_zero, zero_mul, add_zero]
    rw [hmk_eq, ← QuotientGroup.mk_pow, hu'_pow, QuotientGroup.mk_one]
  have hcop3 : Nat.Coprime (q ^ (e - 1)) 3 := by
    have hq3 : Nat.Coprime q 3 := by
      rw [hq.coprime_iff_not_dvd]
      intro hd
      have := Nat.le_of_dvd (by omega) hd
      omega
    exact hq3.pow_left (e - 1)
  let restrict : {x : conductorQuotGroup D₀ (q ^ e) // x ^ 3 = 1} →
      {y : conductorQuotGroup D₀ q // y ^ 3 = 1} := fun x =>
    ⟨redQuot x.1, by rw [← map_pow, x.2, map_one]⟩
  have hinj : Function.Injective restrict := by
    intro x₁ x₂ h
    have heq : redQuot x₁.1 = redQuot x₂.1 := congrArg Subtype.val h
    have hker : x₁.1 * x₂.1⁻¹ ∈ redQuot.ker := by
      change redQuot (x₁.1 * x₂.1⁻¹) = 1
      rw [map_mul, map_inv, heq, mul_inv_cancel]
    obtain ⟨u₁, hu₁⟩ := QuotientGroup.mk_surjective x₁.1
    obtain ⟨u₂, hu₂⟩ := QuotientGroup.mk_surjective x₂.1
    have hcomm : Commute x₁.1 x₂.1⁻¹ := by
      change x₁.1 * x₂.1⁻¹ = x₂.1⁻¹ * x₁.1
      rw [← hu₁, ← hu₂, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
      exact congrArg QuotientGroup.mk (mul_comm u₁ u₂⁻¹)
    have h3 : (x₁.1 * x₂.1⁻¹) ^ 3 = 1 :=
      mul_inv_pow_eq_one_of_commute hcomm x₁.2 x₂.2
    have h1 : x₁.1 * x₂.1⁻¹ = 1 :=
      eq_one_of_pow_eq_one_of_coprime (hker_pow _ hker) h3 hcop3
    exact Subtype.ext (mul_inv_eq_one.mp h1)
  exact Nat.card_le_card_of_injective restrict hinj

private lemma card_cube_eq_one_conductorQuotGroup_prime_le (D₀ q : ℕ)
    (hD₀ : IsNegFundDisc D₀) (hq : q.Prime) (hq5 : 5 ≤ q) :
    Nat.card {y : conductorQuotGroup D₀ q // y ^ 3 = 1} ≤ 3 := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨_, hfin, hcard_ring, _, htri⟩ := quadInt_quot_prime_trichotomy D₀ q hD₀ hq
  have : Finite (quadInt D₀ ⧸ Ideal.span {(q : quadInt D₀)}) := hfin
  rcases htri with ⟨_, _, _, _, hcard_units⟩ | ⟨_, _, _, _, hcyc, _⟩ | ⟨_, _, ⟨φ⟩, _, _⟩
  · -- Ramified case: |G_q(D₀)| = q, coprime to 3
    have hnt : Nontrivial (quadInt D₀ ⧸ Ideal.span {(q : quadInt D₀)}) := by
      apply Finite.one_lt_card_iff_nontrivial.mp
      rw [hcard_ring]
      nlinarith
    have hring_inj : Function.Injective (conductorZModRingHom D₀ q) :=
      RingHom.injective (conductorZModRingHom D₀ q)
    have hmap_inj : Function.Injective (conductorZModMap D₀ q) := by
      intro u v h
      ext
      exact hring_inj (congrArg Units.val h)
    have hcard_range : Nat.card (conductorZModMap D₀ q).range = q - 1 := by
      have heq : Nat.card (ZMod q)ˣ = Nat.card (conductorZModMap D₀ q).range :=
        Nat.card_congr (Equiv.ofBijective (conductorZModMap D₀ q).rangeRestrict
          ⟨fun a b h => hmap_inj (congrArg Subtype.val h),
            fun ⟨y, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩)
      rw [← heq, Nat.card_eq_fintype_card, ZMod.card_units]
    have hmul : (q - 1) * Nat.card (conductorQuotGroup D₀ q) = (q - 1) * q := by
      calc
        (q - 1) * Nat.card (conductorQuotGroup D₀ q)
            = Nat.card (conductorZModMap D₀ q).range * (conductorZModMap D₀ q).range.index := by
              rw [hcard_range, Subgroup.index_eq_card]
        _ = Nat.card (quadInt D₀ ⧸ Ideal.span {(q : quadInt D₀)})ˣ :=
            Subgroup.card_mul_index _
        _ = (q - 1) * q := by rw [hcard_units, mul_comm]
    have hcard_quot : Nat.card (conductorQuotGroup D₀ q) = q :=
      Nat.eq_of_mul_eq_mul_left (by omega) hmul
    have hcop : Nat.Coprime q 3 := by
      rw [hq.coprime_iff_not_dvd]
      intro hd
      have := Nat.le_of_dvd (by omega) hd
      omega
    have : Fintype (conductorQuotGroup D₀ q) := Fintype.ofFinite (conductorQuotGroup D₀ q)
    have hfc : Fintype.card (conductorQuotGroup D₀ q) = q := by
      rw [← Nat.card_eq_fintype_card, hcard_quot]
    have hall_one : ∀ y : conductorQuotGroup D₀ q, y ^ 3 = 1 → y = 1 := by
      intro y hy3
      have hyq : y ^ q = 1 := by
        calc
          y ^ q = y ^ Fintype.card (conductorQuotGroup D₀ q) := congrArg (y ^ ·) hfc.symm
          _ = 1 := pow_card_eq_one
      exact eq_one_of_pow_eq_one_of_coprime hyq hy3 hcop
    have hle1 : Nat.card {y : conductorQuotGroup D₀ q // y ^ 3 = 1} ≤ 1 := by
      have h : Nat.card {y : conductorQuotGroup D₀ q // y ^ 3 = 1} ≤ Nat.card (Fin 1) :=
        Nat.card_le_card_of_injective (fun _ => (0 : Fin 1))
          (fun a b _ => Subtype.ext (by rw [hall_one a.1 a.2, hall_one b.1 b.2]))
      simpa using h
    omega
  · -- Inert case: G_q(D₀) is a quotient of a finite cyclic group
    have : IsCyclic (quadInt D₀ ⧸ Ideal.span {(q : quadInt D₀)})ˣ := hcyc
    have : IsCyclic (conductorQuotGroup D₀ q) :=
      isCyclic_of_surjective (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)
    exact card_cube_eq_one_le_of_isCyclic
  · -- Split case: G_q(D₀) embeds into (ZMod q)ˣ
    let p₁ : (quadInt D₀ ⧸ Ideal.span {(q : quadInt D₀)})ˣ →* (ZMod q)ˣ :=
      Units.map ((RingHom.fst (ZMod q) (ZMod q)).comp φ.toRingHom).toMonoidHom
    let p₂ : (quadInt D₀ ⧸ Ideal.span {(q : quadInt D₀)})ˣ →* (ZMod q)ˣ :=
      Units.map ((RingHom.snd (ZMod q) (ZMod q)).comp φ.toRingHom).toMonoidHom
    let θ : (quadInt D₀ ⧸ Ideal.span {(q : quadInt D₀)})ˣ →* (ZMod q)ˣ :=
      { toFun := fun u => p₁ u * (p₂ u)⁻¹
        map_one' := by simp
        map_mul' := fun a b => by
          rw [map_mul, map_mul, mul_inv, mul_mul_mul_comm] }
    have hφ_zmod : ∀ a : ZMod q, φ (conductorZModRingHom D₀ q a) = (a, a) := by
      intro a
      rw [← ZMod.natCast_zmod_val a, map_natCast, map_natCast]
      exact Prod.ext (by simp) (by simp)
    have hle : (conductorZModMap D₀ q).range ≤ θ.ker := by
      rintro _ ⟨v, rfl⟩
      change p₁ (conductorZModMap D₀ q v) * (p₂ (conductorZModMap D₀ q v))⁻¹ = 1
      have h1 : p₁ (conductorZModMap D₀ q v) = v := by
        ext
        change (φ (conductorZModRingHom D₀ q v.1)).1 = v.1
        rw [hφ_zmod]
      have h2 : p₂ (conductorZModMap D₀ q v) = v := by
        ext
        change (φ (conductorZModRingHom D₀ q v.1)).2 = v.1
        rw [hφ_zmod]
      rw [h1, h2, mul_inv_cancel]
    let θbar : conductorQuotGroup D₀ q →* (ZMod q)ˣ :=
      QuotientGroup.lift (conductorZModMap D₀ q).range θ hle
    have hθbar_inj : Function.Injective θbar := by
      rw [injective_iff_map_eq_one]
      intro y hy
      obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective y
      rw [QuotientGroup.lift_mk] at hy
      have h12 : p₁ u = p₂ u := mul_inv_eq_one.mp hy
      rw [QuotientGroup.eq_one_iff]
      refine ⟨p₁ u, ?_⟩
      ext
      apply φ.injective
      change φ (conductorZModRingHom D₀ q (p₁ u : ZMod q)) = φ (u : _)
      rw [hφ_zmod]
      have hfst : (p₁ u : ZMod q) = (φ (u : _)).1 := rfl
      have hsnd : (p₁ u : ZMod q) = (φ (u : _)).2 := by
        rw [h12]
        rfl
      exact Prod.ext hfst hsnd
    let restrict : {y : conductorQuotGroup D₀ q // y ^ 3 = 1} → {v : (ZMod q)ˣ // v ^ 3 = 1} :=
      fun y => ⟨θbar y.1, by rw [← map_pow, y.2, map_one]⟩
    have hres_inj : Function.Injective restrict := fun a b h =>
      Subtype.ext (hθbar_inj (congrArg Subtype.val h))
    exact (Nat.card_le_card_of_injective restrict hres_inj).trans
      card_cube_eq_one_le_of_isCyclic

theorem local_conductor_group_3torsion_le_three :
    (∀ (G : Type _) [CommGroup G] [Finite G] (H : Subgroup G),
      Nat.card H ∈ ({1, 2, 3} : Set ℕ) →
      Nat.card {x : G ⧸ H // x ^ 3 = 1} ≤ 3 * Nat.card {g : G // g ^ 3 = 1}) ∧
    (∀ (D₀ q e : ℕ), IsNegFundDisc D₀ → q.Prime → 5 ≤ q → 1 ≤ e →
      Nat.card {x : conductorQuotGroup D₀ (q ^ e) // x ^ 3 = 1} ≤ 3) := by
  refine ⟨?_, ?_⟩
  · intro G _ _ H _
    have h := card_cube_eq_one_quot_le H
    omega
  · intro D₀ q e hD₀ hq hq5 he
    obtain ⟨_, hfin, _, _, _⟩ := quadInt_quot_prime_trichotomy D₀ q hD₀ hq
    have : Finite (quadInt D₀ ⧸ Ideal.span {(q : quadInt D₀)}) := hfin
    exact (card_cube_eq_one_conductorQuotGroup_pow_le D₀ q e hq hq5 he).trans
      (card_cube_eq_one_conductorQuotGroup_prime_le D₀ q hD₀ hq hq5)

end Cl3DhN2Lattice
end
