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

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma split_prime_pow (n p : ℕ) (hp : p.Prime) (hn : 1 ≤ n) (hpn : p ∣ n) :
    ∃ k b : ℕ, 1 ≤ k ∧ 1 ≤ b ∧ n = p ^ k * b ∧ ¬ p ∣ b := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases hpn with ⟨m, rfl⟩
    have hm1 : 1 ≤ m := by
      rcases eq_or_ne m 0 with rfl | hne
      · simp at hn
      · omega
    have hm_lt : m < p * m := by
      have := hp.two_le
      nlinarith
    by_cases hpm : p ∣ m
    · rcases ih m hm_lt hm1 hpm with ⟨k, b, hk, hb, hmb, hnd⟩
      exact ⟨k + 1, b, by omega, hb, by rw [hmb, pow_succ]; ring, hnd⟩
    · exact ⟨1, m, le_rfl, hm1, by rw [pow_one], hpm⟩

private lemma card_zmod_sq_eq_one_two_pow (k : ℕ) (hk : 1 ≤ k) :
    Nat.card {x : ZMod (2 ^ k) // x ^ 2 = 1} ≤ 4 := by
  have : NeZero (2 ^ k) := ⟨by positivity⟩
  rw [Nat.card_eq_fintype_card]
  rcases eq_or_lt_of_le hk with rfl | hk2
  · calc Fintype.card {x : ZMod (2 ^ 1) // x ^ 2 = 1}
        ≤ Fintype.card (ZMod (2 ^ 1)) := Fintype.card_subtype_le _
      _ = 2 ^ 1 := ZMod.card _
      _ ≤ 4 := by norm_num
  · have h2k4 : 4 ≤ 2 ^ k :=
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk2
    let c : ZMod (2 ^ k) := ((2 ^ (k - 1) : ℕ) : ZMod (2 ^ k))
    let S : Finset (ZMod (2 ^ k)) := {1, -1, 1 + c, -1 + c}
    have hsub : ∀ x : ZMod (2 ^ k), x ^ 2 = 1 → x ∈ S := by
      intro x hx
      set a : ℕ := x.val
      have hax : (a : ZMod (2 ^ k)) = x := ZMod.natCast_zmod_val x
      have ha_pos : 1 ≤ a := by
        by_contra h0
        have ha0 : a = 0 := by omega
        have hx0 : x = 0 := by rw [← hax, ha0, Nat.cast_zero]
        have h10 : ((1 : ℕ) : ZMod (2 ^ k)) = 0 := by
          simpa [hx0] using hx.symm
        have hdvd1 : 2 ^ k ∣ 1 := (ZMod.natCast_eq_zero_iff 1 (2 ^ k)).mp h10
        have := Nat.le_of_dvd (by norm_num) hdvd1
        omega
      have hcast : (((a - 1) * (a + 1) : ℕ) : ZMod (2 ^ k)) = 0 := by
        rw [Nat.cast_mul, Nat.cast_sub ha_pos, Nat.cast_add, Nat.cast_one, hax]
        calc (x - 1) * (x + 1) = x ^ 2 - 1 := by ring
          _ = 0 := by rw [hx, sub_self]
      have hdvd : 2 ^ k ∣ (a - 1) * (a + 1) := (ZMod.natCast_eq_zero_iff _ _).mp hcast
      have h2dvd : 2 ∣ (a - 1) * (a + 1) :=
        dvd_trans (dvd_pow_self 2 (by omega : k ≠ 0)) hdvd
      have ha_odd : a % 2 = 1 := by
        rcases Nat.prime_two.dvd_mul.mp h2dvd with h | h <;> omega
      set b : ℕ := (a - 1) / 2
      have hprod : (a - 1) * (a + 1) = 4 * (b * (b + 1)) := by
        have h1 : a - 1 = 2 * b := by omega
        have h2 : a + 1 = 2 * (b + 1) := by omega
        rw [h1, h2]
        ring
      have hpow_split : 2 ^ k = 4 * 2 ^ (k - 2) := by
        have hk_eq : k = 2 + (k - 2) := by omega
        conv_lhs => rw [hk_eq, pow_add]
        norm_num
      have hdvd_b : 2 ^ (k - 2) ∣ b * (b + 1) := by
        rw [hpow_split, hprod] at hdvd
        exact Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 4) hdvd
      have hpow1 : 2 ^ k = 2 * 2 ^ (k - 1) := by
        have hk_eq : k = 1 + (k - 1) := by omega
        conv_lhs => rw [hk_eq, pow_add]
        norm_num
      have hpow2 : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
        have hk_eq : k - 1 = 1 + (k - 2) := by omega
        conv_lhs => rw [hk_eq, pow_add]
        norm_num
      have hzero : ((2 ^ k : ℕ) : ZMod (2 ^ k)) = 0 := ZMod.natCast_self (2 ^ k)
      by_cases hb : b % 2 = 0
      · have hcop : Nat.Coprime (2 ^ (k - 2)) (b + 1) :=
          (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left (k - 2)
        rcases hcop.dvd_of_dvd_mul_right hdvd_b with ⟨t, ht⟩
        have ha_eq : a = 1 + 2 ^ (k - 1) * (t % 2) + 2 ^ k * (t / 2) := by
          have ha1 : a = 1 + 2 * b := by omega
          have hts : t % 2 + 2 * (t / 2) = t := Nat.mod_add_div t 2
          calc a = 1 + 2 * (2 ^ (k - 2) * t) := by rw [ha1, ht]
            _ = 1 + 2 * (2 ^ (k - 2) * (t % 2 + 2 * (t / 2))) := by rw [hts]
            _ = 1 + 2 ^ (k - 1) * (t % 2) + 2 ^ k * (t / 2) := by rw [hpow1, hpow2]; ring
        have hx_eq : x = 1 + c * ((t % 2 : ℕ) : ZMod (2 ^ k)) := by
          rw [← hax, ha_eq, Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
              Nat.cast_mul, hzero, zero_mul, add_zero]
        rcases Nat.mod_two_eq_zero_or_one t with h0 | h1
        · rw [h0, Nat.cast_zero, mul_zero, add_zero] at hx_eq
          simp [S, hx_eq]
        · rw [h1, Nat.cast_one, mul_one] at hx_eq
          simp [S, hx_eq]
      · have hcop : Nat.Coprime (2 ^ (k - 2)) b :=
          (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left (k - 2)
        rcases hcop.dvd_of_dvd_mul_left hdvd_b with ⟨t, ht⟩
        have ha_eq : a + 1 = 2 ^ (k - 1) * (t % 2) + 2 ^ k * (t / 2) := by
          have ha1 : a + 1 = 2 * (b + 1) := by omega
          have hts : t % 2 + 2 * (t / 2) = t := Nat.mod_add_div t 2
          calc a + 1 = 2 * (2 ^ (k - 2) * t) := by rw [ha1, ht]
            _ = 2 * (2 ^ (k - 2) * (t % 2 + 2 * (t / 2))) := by rw [hts]
            _ = 2 ^ (k - 1) * (t % 2) + 2 ^ k * (t / 2) := by rw [hpow1, hpow2]; ring
        have hx_add : x + 1 = c * ((t % 2 : ℕ) : ZMod (2 ^ k)) := by
          have h := congrArg (fun m : ℕ => (m : ZMod (2 ^ k))) ha_eq
          rw [Nat.cast_add, Nat.cast_one, hax, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
              hzero, zero_mul, add_zero] at h
          exact h
        have hx_eq : x = -1 + c * ((t % 2 : ℕ) : ZMod (2 ^ k)) := by
          calc x = (x + 1) - 1 := by ring
            _ = c * ((t % 2 : ℕ) : ZMod (2 ^ k)) - 1 := by rw [hx_add]
            _ = -1 + c * ((t % 2 : ℕ) : ZMod (2 ^ k)) := by ring
        rcases Nat.mod_two_eq_zero_or_one t with h0 | h1
        · rw [h0, Nat.cast_zero, mul_zero, add_zero] at hx_eq
          simp [S, hx_eq]
        · rw [h1, Nat.cast_one, mul_one] at hx_eq
          simp [S, hx_eq]
    have hcard_S : S.card ≤ 4 :=
      calc S.card
          ≤ ({-1, 1 + c, -1 + c} : Finset (ZMod (2 ^ k))).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ ({1 + c, -1 + c} : Finset (ZMod (2 ^ k))).card + 1 + 1 :=
            Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ ≤ ({-1 + c} : Finset (ZMod (2 ^ k))).card + 1 + 1 + 1 :=
            Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
        _ = 4 := by simp
    calc Fintype.card {x : ZMod (2 ^ k) // x ^ 2 = 1}
        = (Finset.univ.filter (fun x : ZMod (2 ^ k) => x ^ 2 = 1)).card :=
          Fintype.card_subtype _
      _ ≤ S.card := Finset.card_le_card fun x hx => hsub x (Finset.mem_filter.mp hx).2
      _ ≤ 4 := hcard_S

private lemma card_zmod_sq_eq_one_odd_prime_pow {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 1 ≤ k) :
    Nat.card {x : ZMod (p ^ k) // x ^ 2 = 1} ≤ 2 := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hpk3 : 3 ≤ p ^ k :=
    calc 3 ≤ p := hp3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ k := Nat.pow_le_pow_right (by omega) hk
  have : NeZero (p ^ k) := ⟨by omega⟩
  rw [Nat.card_eq_fintype_card]
  let S : Finset (ZMod (p ^ k)) := {1, -1}
  have hsub : ∀ x : ZMod (p ^ k), x ^ 2 = 1 → x ∈ S := by
    intro x hx
    set a : ℕ := x.val
    have hax : (a : ZMod (p ^ k)) = x := ZMod.natCast_zmod_val x
    have ha_pos : 1 ≤ a := by
      by_contra h0
      have ha0 : a = 0 := by omega
      have hx0 : x = 0 := by rw [← hax, ha0, Nat.cast_zero]
      have h10 : ((1 : ℕ) : ZMod (p ^ k)) = 0 := by
        simpa [hx0] using hx.symm
      have hdvd1 : p ^ k ∣ 1 := (ZMod.natCast_eq_zero_iff 1 (p ^ k)).mp h10
      have := Nat.le_of_dvd (by norm_num) hdvd1
      omega
    have hcast : (((a - 1) * (a + 1) : ℕ) : ZMod (p ^ k)) = 0 := by
      rw [Nat.cast_mul, Nat.cast_sub ha_pos, Nat.cast_add, Nat.cast_one, hax]
      calc (x - 1) * (x + 1) = x ^ 2 - 1 := by ring
        _ = 0 := by rw [hx, sub_self]
    have hdvd : p ^ k ∣ (a - 1) * (a + 1) := (ZMod.natCast_eq_zero_iff _ _).mp hcast
    by_cases h1 : p ∣ a - 1
    · have hndvd : ¬ p ∣ a + 1 := by
        intro h2
        rcases h1 with ⟨c1, hc1⟩
        rcases h2 with ⟨c2, hc2⟩
        have hdiff : p * c2 = p * c1 + 2 := by omega
        have hlt : c1 < c2 := by
          by_contra h
          have : p * c2 ≤ p * c1 := Nat.mul_le_mul_left p (by omega)
          omega
        have hmul : p * (c1 + 1) ≤ p * c2 := Nat.mul_le_mul_left p hlt
        rw [mul_add, mul_one] at hmul
        omega
      have hcop : Nat.Coprime (p ^ k) (a + 1) :=
        (hp.coprime_iff_not_dvd.mpr hndvd).pow_left k
      have hdvd1 : p ^ k ∣ a - 1 := hcop.dvd_of_dvd_mul_right hdvd
      have hz : ((a - 1 : ℕ) : ZMod (p ^ k)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd1
      rw [Nat.cast_sub ha_pos, Nat.cast_one, hax] at hz
      have hx1 : x = 1 := sub_eq_zero.mp hz
      simp [S, hx1]
    · have hcop : Nat.Coprime (p ^ k) (a - 1) :=
        (hp.coprime_iff_not_dvd.mpr h1).pow_left k
      have hdvd2 : p ^ k ∣ a + 1 := hcop.dvd_of_dvd_mul_left hdvd
      have hz : ((a + 1 : ℕ) : ZMod (p ^ k)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd2
      rw [Nat.cast_add, Nat.cast_one, hax] at hz
      have hxm1 : x = -1 := eq_neg_of_add_eq_zero_left hz
      simp [S, hxm1]
  have hcard_S : S.card ≤ 2 :=
    calc S.card
        ≤ ({-1} : Finset (ZMod (p ^ k))).card + 1 := Finset.card_insert_le _ _
      _ = 2 := by simp
  calc Fintype.card {x : ZMod (p ^ k) // x ^ 2 = 1}
      = (Finset.univ.filter (fun x : ZMod (p ^ k) => x ^ 2 = 1)).card :=
        Fintype.card_subtype _
    _ ≤ S.card := Finset.card_le_card fun x hx => hsub x (Finset.mem_filter.mp hx).2
    _ ≤ 2 := hcard_S

private lemma card_zmod_sq_eq_one_mul {a b : ℕ} (hcop : Nat.Coprime a b) :
    Nat.card {x : ZMod (a * b) // x ^ 2 = 1} =
      Nat.card {x : ZMod a // x ^ 2 = 1} * Nat.card {y : ZMod b // y ^ 2 = 1} := by
  let e := ZMod.chineseRemainder hcop
  let eqv : {x : ZMod (a * b) // x ^ 2 = 1} ≃
      {x : ZMod a // x ^ 2 = 1} × {y : ZMod b // y ^ 2 = 1} :=
    { toFun := fun x =>
        (⟨(e x.1).1, by
           have h := congrArg (fun z => (e z).1) x.2
           simpa [map_pow, map_one] using h⟩,
         ⟨(e x.1).2, by
           have h := congrArg (fun z => (e z).2) x.2
           simpa [map_pow, map_one] using h⟩)
      invFun := fun p =>
        ⟨e.symm (p.1.1, p.2.1), by
          rw [← map_pow]
          have hsq : ((p.1.1, p.2.1) : ZMod a × ZMod b) ^ 2 = 1 :=
            Prod.ext (by simp [p.1.2]) (by simp [p.2.2])
          rw [hsq, map_one]⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun p => Prod.ext
        (Subtype.ext (congrArg Prod.fst (e.apply_symm_apply (p.1.1, p.2.1))))
        (Subtype.ext (congrArg Prod.snd (e.apply_symm_apply (p.1.1, p.2.1)))) }
  rw [Nat.card_congr eqv, Nat.card_prod]

private lemma card_zmod_sq_eq_one_le :
    ∀ n : ℕ, 1 ≤ n →
      Nat.card {x : ZMod n // x ^ 2 = 1} ≤
        (if 2 ∣ n then 2 else 1) * 2 ^ n.primeFactors.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    rcases eq_or_lt_of_le hn with rfl | hn1
    · rw [Nat.card_eq_fintype_card]
      calc Fintype.card {x : ZMod 1 // x ^ 2 = 1}
          ≤ Fintype.card (ZMod 1) := Fintype.card_subtype_le _
        _ = 1 := ZMod.card 1
        _ ≤ (if 2 ∣ 1 then 2 else 1) * 2 ^ (1 : ℕ).primeFactors.card := by simp
    · set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpn : p ∣ n := Nat.minFac_dvd n
      rcases split_prime_pow n p hp hn hpn with ⟨k, b, hk, hb, hnb, hnd⟩
      have hcop : Nat.Coprime (p ^ k) b := (hp.coprime_iff_not_dvd.mpr hnd).pow_left k
      have hpk_ge : 2 ≤ p ^ k :=
        calc 2 ≤ p := hp.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
      have hb_lt : b < n := by
        rw [hnb]
        nlinarith
      have hpf_pk : (p ^ k).primeFactors = {p} := by
        rw [Nat.primeFactors_pow p (by omega), hp.primeFactors]
      have hpk_bound :
          Nat.card {x : ZMod (p ^ k) // x ^ 2 = 1} ≤
            (if 2 ∣ p ^ k then 2 else 1) * 2 ^ (p ^ k).primeFactors.card := by
        rw [hpf_pk, Finset.card_singleton, pow_one]
        by_cases hp2 : p = 2
        · rw [if_pos (by rw [hp2]; exact dvd_pow_self 2 (by omega : k ≠ 0)), hp2]
          exact le_trans (card_zmod_sq_eq_one_two_pow k hk) (by norm_num)
        · have hnd2 : ¬ 2 ∣ p ^ k := by
            intro h
            have h2p : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow h
            rcases hp.eq_one_or_self_of_dvd 2 h2p with h1 | h2
            · omega
            · exact hp2 h2.symm
          rw [if_neg hnd2, one_mul]
          exact card_zmod_sq_eq_one_odd_prime_pow hp hp2 hk
      have hb_bound := ih b hb_lt hb
      have hdisj : Disjoint (p ^ k).primeFactors b.primeFactors := by
        rw [Finset.disjoint_left]
        intro q hq1 hq2
        have hq_prime := Nat.prime_of_mem_primeFactors hq1
        have hqd1 := Nat.dvd_of_mem_primeFactors hq1
        have hqd2 := Nat.dvd_of_mem_primeFactors hq2
        have hgcd := Nat.dvd_gcd hqd1 hqd2
        rw [hcop.gcd_eq_one] at hgcd
        exact hq_prime.not_dvd_one hgcd
      have hpf_card : (p ^ k * b).primeFactors.card =
          (p ^ k).primeFactors.card + b.primeFactors.card := by
        rw [Nat.primeFactors_mul (by omega) (by omega), Finset.card_union_of_disjoint hdisj]
      have h2_mul : (if 2 ∣ p ^ k then 2 else 1) * (if 2 ∣ b then 2 else 1) =
          if 2 ∣ p ^ k * b then 2 else 1 := by
        by_cases h1 : 2 ∣ p ^ k <;> by_cases h2 : 2 ∣ b
        · exfalso
          have hgcd := Nat.dvd_gcd h1 h2
          rw [hcop.gcd_eq_one] at hgcd
          exact Nat.prime_two.not_dvd_one hgcd
        · simp [h1, h2, Nat.prime_two.dvd_mul]
        · simp [h1, h2, Nat.prime_two.dvd_mul]
        · simp [h1, h2, Nat.prime_two.dvd_mul]
      rw [hnb, card_zmod_sq_eq_one_mul hcop]
      calc Nat.card {x : ZMod (p ^ k) // x ^ 2 = 1} * Nat.card {y : ZMod b // y ^ 2 = 1}
          ≤ ((if 2 ∣ p ^ k then 2 else 1) * 2 ^ (p ^ k).primeFactors.card) *
            ((if 2 ∣ b then 2 else 1) * 2 ^ b.primeFactors.card) :=
            Nat.mul_le_mul hpk_bound hb_bound
        _ = ((if 2 ∣ p ^ k then 2 else 1) * (if 2 ∣ b then 2 else 1)) *
            (2 ^ (p ^ k).primeFactors.card * 2 ^ b.primeFactors.card) := by ring
        _ = (if 2 ∣ p ^ k * b then 2 else 1) * 2 ^ (p ^ k * b).primeFactors.card := by
            rw [h2_mul, ← pow_add, hpf_card]

private lemma card_ico_modEq_le (q : ℕ) (hq : 1 ≤ q) (r : ℤ) (u v : ℝ) (huv : u < v) :
    (Nat.card {n : ℤ // (n : ℝ) ∈ Set.Ico u v ∧ Int.ModEq (q : ℤ) n r} : ℝ) ≤
      (v - u) / (q : ℝ) + 1 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  set a : ℤ := ⌈(u - (r : ℝ)) / (q : ℝ)⌉
  set b : ℤ := ⌈(v - (r : ℝ)) / (q : ℝ)⌉
  let f : {n : ℤ // (n : ℝ) ∈ Set.Ico u v ∧ Int.ModEq (q : ℤ) n r} →
      ↥(Finset.Ico a b) := fun x =>
    ⟨(x.1 - r) / (q : ℤ), by
      have hdvd : (q : ℤ) ∣ x.1 - r := Int.modEq_iff_dvd.mp x.2.2.symm
      have hx_eq : x.1 = r + ((x.1 - r) / (q : ℤ)) * (q : ℤ) := by
        linarith [Int.ediv_mul_cancel hdvd]
      have hx_real : (x.1 : ℝ) = (r : ℝ) + (((x.1 - r) / (q : ℤ) : ℤ) : ℝ) * (q : ℝ) := by
        have h := congrArg (fun z : ℤ => (z : ℝ)) hx_eq
        push_cast at h
        exact h
      rw [Finset.mem_Ico]
      refine ⟨?_, ?_⟩
      · apply Int.ceil_le.mpr
        rw [div_le_iff₀ hq_pos]
        linarith [x.2.1.1]
      · exact not_le.mp fun h => by
          have hle := Int.ceil_le.mp h
          rw [div_le_iff₀ hq_pos] at hle
          linarith [x.2.1.2]⟩
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have hk : (x.1 - r) / (q : ℤ) = (y.1 - r) / (q : ℤ) := congrArg Subtype.val hxy
    have hx_d : (q : ℤ) ∣ x.1 - r := Int.modEq_iff_dvd.mp x.2.2.symm
    have hy_d : (q : ℤ) ∣ y.1 - r := Int.modEq_iff_dvd.mp y.2.2.symm
    have hmul : (x.1 - r) / (q : ℤ) * (q : ℤ) = (y.1 - r) / (q : ℤ) * (q : ℤ) :=
      congrArg (· * (q : ℤ)) hk
    rw [Int.ediv_mul_cancel hx_d, Int.ediv_mul_cancel hy_d] at hmul
    exact Subtype.ext (by linarith)
  have hcard_le : Nat.card {n : ℤ // (n : ℝ) ∈ Set.Ico u v ∧ Int.ModEq (q : ℤ) n r} ≤
      (Finset.Ico a b).card :=
    calc Nat.card {n : ℤ // (n : ℝ) ∈ Set.Ico u v ∧ Int.ModEq (q : ℤ) n r}
        ≤ Nat.card ↥(Finset.Ico a b) := Nat.card_le_card_of_injective f hf_inj
      _ = Fintype.card ↥(Finset.Ico a b) := Nat.card_eq_fintype_card
      _ = (Finset.Ico a b).card := Fintype.card_coe _
  have hab : a ≤ b := Int.ceil_mono (div_le_div_of_nonneg_right (by linarith) hq_pos.le)
  have hcard_eq : ((Finset.Ico a b).card : ℝ) = (b : ℝ) - (a : ℝ) := by
    rw [Int.card_Ico, ← Int.cast_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr hab), Int.cast_sub]
  have ha_le : (u - (r : ℝ)) / (q : ℝ) ≤ (a : ℝ) := Int.le_ceil _
  have hb_lt : (b : ℝ) < (v - (r : ℝ)) / (q : ℝ) + 1 := Int.ceil_lt_add_one _
  have hsub : (v - (r : ℝ)) / (q : ℝ) - (u - (r : ℝ)) / (q : ℝ) = (v - u) / (q : ℝ) := by ring
  have hcard_real :
      (Nat.card {n : ℤ // (n : ℝ) ∈ Set.Ico u v ∧ Int.ModEq (q : ℤ) n r} : ℝ) ≤
        ((Finset.Ico a b).card : ℝ) := by
    exact_mod_cast hcard_le
  linarith

theorem card_sq_mod_sq_coprime_le :
    (∀ (m : ℕ), 1 ≤ m → ∀ (A : ℤ),
      Nat.card {x : (ZMod (m ^ 2))ˣ // (x : ZMod (m ^ 2)) ^ 2 = (A : ZMod (m ^ 2))} ≤
        2 * 2 ^ m.primeFactors.card) ∧
    (∀ (q : ℕ), 1 ≤ q → ∀ (r : ℤ) (u v : ℝ), u < v →
      (Nat.card {n : ℤ // (n : ℝ) ∈ Set.Ico u v ∧ Int.ModEq (q : ℤ) n r} : ℝ) ≤
        (v - u) / (q : ℝ) + 1 ∧
      (Nat.card {n : ℤ // (n : ℝ) ∈ Set.Ioc u v ∧ Int.ModEq (q : ℤ) n r} : ℝ) ≤
        (v - u) / (q : ℝ) + 1) := by
  constructor
  · intro m hm A
    set S := {x : (ZMod (m ^ 2))ˣ // (x : ZMod (m ^ 2)) ^ 2 = (A : ZMod (m ^ 2))}
    have : NeZero (m ^ 2) := ⟨by positivity⟩
    by_cases hS : Nonempty S
    · rcases hS with ⟨x₀⟩
      let f : S → {y : ZMod (m ^ 2) // y ^ 2 = 1} := fun x =>
        ⟨((x₀.1⁻¹ * x.1 : (ZMod (m ^ 2))ˣ) : ZMod (m ^ 2)), by
          have hx_eq : x.1 ^ 2 = x₀.1 ^ 2 := Units.ext (by
            rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, x.2, x₀.2])
          have hsq : (x₀.1⁻¹ * x.1) ^ 2 = 1 := by
            rw [mul_pow, inv_pow, hx_eq, inv_mul_cancel]
          rw [← Units.val_pow_eq_pow_val, hsq, Units.val_one]⟩
      have hf_inj : Function.Injective f := by
        intro x y hxy
        have h1 : x₀.1⁻¹ * x.1 = x₀.1⁻¹ * y.1 := Units.ext (congrArg Subtype.val hxy)
        exact Subtype.ext (mul_left_cancel h1)
      have htwo : (if 2 ∣ m ^ 2 then 2 else 1) ≤ 2 := by split_ifs <;> omega
      calc Nat.card S
          ≤ Nat.card {y : ZMod (m ^ 2) // y ^ 2 = 1} := Nat.card_le_card_of_injective f hf_inj
        _ ≤ (if 2 ∣ m ^ 2 then 2 else 1) * 2 ^ (m ^ 2).primeFactors.card :=
            card_zmod_sq_eq_one_le (m ^ 2) (by nlinarith)
        _ = (if 2 ∣ m ^ 2 then 2 else 1) * 2 ^ m.primeFactors.card := by
            rw [Nat.primeFactors_pow m (by norm_num : 2 ≠ 0)]
        _ ≤ 2 * 2 ^ m.primeFactors.card := Nat.mul_le_mul_right _ htwo
    · have : IsEmpty S := not_nonempty_iff.mp hS
      rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
      exact Nat.zero_le _
  · intro q hq r u v huv
    refine ⟨card_ico_modEq_le q hq r u v huv, ?_⟩
    let eqv : {n : ℤ // (n : ℝ) ∈ Set.Ioc u v ∧ Int.ModEq (q : ℤ) n r} ≃
        {m : ℤ // (m : ℝ) ∈ Set.Ico (-v) (-u) ∧ Int.ModEq (q : ℤ) m (-r)} :=
      { toFun := fun x =>
          ⟨-x.1, ⟨by
            simp only [Set.mem_Ico, Int.cast_neg]
            exact ⟨by linarith [x.2.1.2], by linarith [x.2.1.1]⟩,
            x.2.2.neg⟩⟩
        invFun := fun y =>
          ⟨-y.1, ⟨by
            simp only [Set.mem_Ioc, Int.cast_neg]
            exact ⟨by linarith [y.2.1.2], by linarith [y.2.1.1]⟩,
            by simpa using y.2.2.neg⟩⟩
        left_inv := fun x => Subtype.ext (neg_neg x.1)
        right_inv := fun y => Subtype.ext (neg_neg y.1) }
    rw [Nat.card_congr eqv]
    have hbound := card_ico_modEq_le q hq (-r) (-v) (-u) (by linarith)
    have hdiff : (-u - -v) / (q : ℝ) + 1 = (v - u) / (q : ℝ) + 1 := by ring
    linarith

end Cl3DhN2Lattice
end
