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
namespace Cl3SecondMoment

private lemma card_pow_eq_le {G : Type*} [CommGroup G] [Fintype G] (n : ℕ) (U : G) :
    Nat.card {x : G // x ^ n = U} ≤ Nat.card {x : G // x ^ n = 1} := by
  classical
  by_cases h : Nonempty {x : G // x ^ n = U}
  · rcases h with ⟨⟨x₀, hx₀⟩⟩
    let e : {x : G // x ^ n = U} ≃ {x : G // x ^ n = 1} :=
      { toFun := fun x => ⟨x.1 * x₀⁻¹, by rw [mul_pow, inv_pow, x.2, hx₀, mul_inv_cancel]⟩
        invFun := fun y => ⟨y.1 * x₀, by rw [mul_pow, y.2, one_mul, hx₀]⟩
        left_inv := fun x => Subtype.ext (by simp)
        right_inv := fun y => Subtype.ext (by simp) }
    exact le_of_eq (Nat.card_congr e)
  · have : IsEmpty {x : G // x ^ n = U} := not_nonempty_iff.mp h
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
    exact Nat.zero_le _

private lemma card_pow_eq_one_of_coprime {G : Type*} [CommGroup G] [Fintype G]
    {n : ℕ} (hcop : Nat.Coprime n (Fintype.card G)) (U : G) :
    Nat.card {x : G // x ^ n = U} = 1 := by
  classical
  have hinj : Function.Injective (fun x : G => x ^ n) := by
    intro x y hxy
    dsimp only at hxy
    have h1 : (x * y⁻¹) ^ n = 1 := by
      rw [mul_pow, inv_pow, hxy, mul_inv_cancel]
    have hd1 : orderOf (x * y⁻¹) ∣ n := orderOf_dvd_of_pow_eq_one h1
    have hd2 : orderOf (x * y⁻¹) ∣ Fintype.card G := orderOf_dvd_card
    have hd3 : orderOf (x * y⁻¹) ∣ 1 := by
      rw [← hcop.gcd_eq_one]
      exact Nat.dvd_gcd hd1 hd2
    have hord : orderOf (x * y⁻¹) = 1 := Nat.dvd_one.mp hd3
    have hmul : x * y⁻¹ = 1 := orderOf_eq_one_iff.mp hord
    exact mul_inv_eq_one.mp hmul
  have hbij : Function.Bijective (fun x : G => x ^ n) :=
    Finite.injective_iff_bijective.mp hinj
  rcases hbij.2 U with ⟨x₀, hx₀⟩
  dsimp only at hx₀
  let e : {x : G // x ^ n = U} ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨x₀, hx₀⟩
      left_inv := fun ⟨x, hx⟩ => Subtype.ext (hinj (hx₀.trans hx.symm))
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  simp

private lemma card_unit_pow_one_le_of_finset {m n k : ℕ} [NeZero m]
    (S : Finset (ZMod m)) (hS : S.card ≤ k)
    (hmem : ∀ x : (ZMod m)ˣ, x ^ n = 1 → (x : ZMod m) ∈ S) :
    Nat.card {x : (ZMod m)ˣ // x ^ n = 1} ≤ k := by
  classical
  rw [Nat.card_eq_fintype_card]
  have hinj : Function.Injective (fun x : {x : (ZMod m)ˣ // x ^ n = 1} =>
      (⟨(x.1 : ZMod m), hmem x.1 x.2⟩ : S)) := by
    intro x y h
    apply Subtype.ext
    apply Units.ext
    exact congrArg Subtype.val h
  calc Fintype.card {x : (ZMod m)ˣ // x ^ n = 1}
      ≤ Fintype.card S := Fintype.card_le_of_injective _ hinj
    _ = S.card := Fintype.card_coe S
    _ ≤ k := hS

private lemma int_pow_dvd_of_prime_not_dvd {p e : ℕ} (hp : Nat.Prime p) {u v : ℤ}
    (hdvd : ((p ^ e : ℕ) : ℤ) ∣ u * v) (hndvd : ¬ ((p : ℤ) ∣ u)) :
    ((p ^ e : ℕ) : ℤ) ∣ v := by
  induction e generalizing v with
  | zero => simp
  | succ e ih =>
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hp_dvd : (p : ℤ) ∣ u * v := by
      have : (p : ℤ) ∣ ((p ^ (e + 1) : ℕ) : ℤ) := by
        exact_mod_cast dvd_pow_self p (Nat.succ_ne_zero e)
      exact this.trans hdvd
    have hp_v : (p : ℤ) ∣ v := (hpz.dvd_or_dvd hp_dvd).resolve_left hndvd
    rcases hp_v with ⟨v', rfl⟩
    have hstep : ((p ^ (e + 1) : ℕ) : ℤ) = (p : ℤ) * ((p ^ e : ℕ) : ℤ) := by
      rw [pow_succ', Nat.cast_mul]
    rw [hstep] at hdvd ⊢
    have hdvd' : ((p ^ e : ℕ) : ℤ) ∣ u * v' := by
      have hcomm : u * ((p : ℤ) * v') = (p : ℤ) * (u * v') := by ring
      rw [hcomm] at hdvd
      exact (mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr hp.ne_zero)).mp hdvd
    exact mul_dvd_mul_left (p : ℤ) (ih hdvd')

private lemma card_unit_sq_one_le_two_of_gt_two {p e : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p) :
    Nat.card {x : (ZMod (p ^ e))ˣ // x ^ 2 = 1} ≤ 2 := by
  classical
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  refine card_unit_pow_one_le_of_finset ({1, -1} : Finset (ZMod (p ^ e))) ?_ ?_
  · exact (Finset.card_insert_le _ _).trans (by simp)
  · intro x hx
    set a : ℤ := ((x : ZMod (p ^ e)).val : ℤ)
    have hcast : (a : ZMod (p ^ e)) = (x : ZMod (p ^ e)) := by
      simp [a]
    have hzero : (((a - 1) * (a + 1) : ℤ) : ZMod (p ^ e)) = 0 := by
      push_cast
      rw [hcast]
      have hx' : (x : ZMod (p ^ e)) ^ 2 = 1 := by
        simpa using congrArg Units.val hx
      linear_combination hx'
    have hdvd : ((p ^ e : ℕ) : ℤ) ∣ (a - 1) * (a + 1) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzero
    by_cases hpa : (p : ℤ) ∣ a - 1
    · have hndvd : ¬ ((p : ℤ) ∣ a + 1) := by
        intro hpa'
        have h2 : (p : ℤ) ∣ 2 := by
          have : (2 : ℤ) = (a + 1) - (a - 1) := by ring
          rw [this]
          exact dvd_sub hpa' hpa
        have h2' : p ∣ 2 := by exact_mod_cast h2
        have hle : p ≤ 2 := Nat.le_of_dvd (by decide) h2'
        omega
      have hdvd1 : ((p ^ e : ℕ) : ℤ) ∣ a - 1 :=
        int_pow_dvd_of_prime_not_dvd hp (by rw [mul_comm]; exact hdvd) hndvd
      have h0 : ((a - 1 : ℤ) : ZMod (p ^ e)) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd1
      push_cast at h0
      rw [hcast] at h0
      have hx1 : (x : ZMod (p ^ e)) = 1 := sub_eq_zero.mp h0
      simp [hx1]
    · have hdvd1 : ((p ^ e : ℕ) : ℤ) ∣ a + 1 :=
        int_pow_dvd_of_prime_not_dvd hp hdvd hpa
      have h0 : ((a + 1 : ℤ) : ZMod (p ^ e)) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd1
      push_cast at h0
      rw [hcast] at h0
      have hx1 : (x : ZMod (p ^ e)) = -1 := by linear_combination h0
      simp [hx1]

private lemma card_unit_sq_one_le_four_of_eq_two {e : ℕ} (he : 1 ≤ e) :
    Nat.card {x : (ZMod (2 ^ e))ˣ // x ^ 2 = 1} ≤ 4 := by
  classical
  have : NeZero (2 ^ e) := ⟨pow_ne_zero e (by decide)⟩
  by_cases he2 : e ≤ 2
  · rw [Nat.card_eq_fintype_card]
    calc Fintype.card {x : (ZMod (2 ^ e))ˣ // x ^ 2 = 1}
        ≤ Fintype.card (ZMod (2 ^ e))ˣ := Fintype.card_subtype_le _
      _ = (2 ^ e).totient := ZMod.card_units_eq_totient _
      _ ≤ 4 := by
        rw [Nat.totient_prime_pow (by decide) (by omega)]
        have h12 : e = 1 ∨ e = 2 := by omega
        rcases h12 with rfl | rfl <;> norm_num
  · have he3 : 3 ≤ e := by omega
    let hpow : ZMod (2 ^ e) := ((2 ^ (e - 1) : ℕ) : ZMod (2 ^ e))
    refine card_unit_pow_one_le_of_finset
      ({1, -1, 1 + hpow, -1 + hpow} : Finset (ZMod (2 ^ e))) ?_ ?_
    · exact (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
        (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
          (Finset.card_insert_le _ _).trans (by simp)
    · intro x hx
      set a : ℤ := ((x : ZMod (2 ^ e)).val : ℤ)
      have hcast : (a : ZMod (2 ^ e)) = (x : ZMod (2 ^ e)) := by
        simp [a]
      have hzero : (((a - 1) * (a + 1) : ℤ) : ZMod (2 ^ e)) = 0 := by
        push_cast
        rw [hcast]
        have hx' : (x : ZMod (2 ^ e)) ^ 2 = 1 := by
          simpa using congrArg Units.val hx
        linear_combination hx'
      have hdvd : ((2 ^ e : ℕ) : ℤ) ∣ (a - 1) * (a + 1) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzero
      have h2dvd_e : (2 : ℤ) ∣ ((2 ^ e : ℕ) : ℤ) := by
        exact_mod_cast dvd_pow_self 2 (by omega : e ≠ 0)
      have h2_a1 : (2 : ℤ) ∣ a - 1 := by
        have hp2 : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp (by decide)
        rcases hp2.dvd_or_dvd (h2dvd_e.trans hdvd) with h | ⟨c, hc⟩
        · exact h
        · exact ⟨c - 1, by linarith⟩
      rcases h2_a1 with ⟨k, hk⟩
      have ha : a = 1 + 2 * k := by linarith
      have hfact : (a - 1) * (a + 1) = 4 * (k * (k + 1)) := by rw [ha]; ring
      have h2e : (2 ^ e : ℕ) = 4 * 2 ^ (e - 2) := by
        have : 2 ^ e = 2 ^ 2 * 2 ^ (e - 2) := by rw [← pow_add]; congr 1; omega
        simpa using this
      have hdvd_k : ((2 ^ (e - 2) : ℕ) : ℤ) ∣ k * (k + 1) := by
        rw [hfact, h2e, Nat.cast_mul, Nat.cast_ofNat] at hdvd
        exact (mul_dvd_mul_iff_left (by norm_num : (4 : ℤ) ≠ 0)).mp hdvd
      have h2e1 : (2 : ℤ) * ((2 ^ (e - 2) : ℕ) : ℤ) = ((2 ^ (e - 1) : ℕ) : ℤ) := by
        have : 2 * 2 ^ (e - 2) = 2 ^ (e - 1) := by rw [← pow_succ']; congr 1; omega
        exact_mod_cast this
      have h2e0 : (2 : ℤ) * ((2 ^ (e - 1) : ℕ) : ℤ) = ((2 ^ e : ℕ) : ℤ) := by
        have : 2 * 2 ^ (e - 1) = 2 ^ e := by rw [← pow_succ']; congr 1; omega
        exact_mod_cast this
      by_cases hk2 : (2 : ℤ) ∣ k
      · have hndvd : ¬ ((2 : ℤ) ∣ k + 1) := by
          rcases hk2 with ⟨c, hc⟩
          rintro ⟨d, hd⟩
          omega
        have hk_dvd : ((2 ^ (e - 2) : ℕ) : ℤ) ∣ k :=
          int_pow_dvd_of_prime_not_dvd (by decide) (by rw [mul_comm]; exact hdvd_k) hndvd
        rcases hk_dvd with ⟨q, hq⟩
        set t : ℤ := q / 2
        set r : ℤ := q % 2
        have hqr : q = 2 * t + r := by omega
        have hr_cases : r = 0 ∨ r = 1 := by omega
        have ha_eq : a = 1 + ((2 ^ (e - 1) : ℕ) : ℤ) * r + ((2 ^ e : ℕ) : ℤ) * t := by
          calc a = 1 + 2 * k := ha
            _ = 1 + (2 * ((2 ^ (e - 2) : ℕ) : ℤ)) * q := by rw [hq]; ring
            _ = 1 + ((2 ^ (e - 1) : ℕ) : ℤ) * (2 * t + r) := by rw [h2e1, hqr]
            _ = 1 + ((2 ^ (e - 1) : ℕ) : ℤ) * r + (2 * ((2 ^ (e - 1) : ℕ) : ℤ)) * t := by ring
            _ = 1 + ((2 ^ (e - 1) : ℕ) : ℤ) * r + ((2 ^ e : ℕ) : ℤ) * t := by rw [h2e0]
        have hy_eq : (x : ZMod (2 ^ e)) = 1 + hpow * (r : ZMod (2 ^ e)) := by
          have hc := congrArg (Int.cast : ℤ → ZMod (2 ^ e)) ha_eq
          simp only [hcast, Int.cast_add, Int.cast_one, Int.cast_mul, Int.cast_natCast,
            ZMod.natCast_self, zero_mul, add_zero] at hc
          exact hc
        rcases hr_cases with hr | hr <;> simp [hy_eq, hr]
      · have hk_dvd : ((2 ^ (e - 2) : ℕ) : ℤ) ∣ k + 1 :=
          int_pow_dvd_of_prime_not_dvd (by decide) hdvd_k hk2
        rcases hk_dvd with ⟨q, hq⟩
        set t : ℤ := q / 2
        set r : ℤ := q % 2
        have hqr : q = 2 * t + r := by omega
        have hr_cases : r = 0 ∨ r = 1 := by omega
        have ha_eq : a = -1 + ((2 ^ (e - 1) : ℕ) : ℤ) * r + ((2 ^ e : ℕ) : ℤ) * t := by
          calc a = -1 + 2 * (k + 1) := by linarith
            _ = -1 + (2 * ((2 ^ (e - 2) : ℕ) : ℤ)) * q := by rw [hq]; ring
            _ = -1 + ((2 ^ (e - 1) : ℕ) : ℤ) * (2 * t + r) := by rw [h2e1, hqr]
            _ = -1 + ((2 ^ (e - 1) : ℕ) : ℤ) * r + (2 * ((2 ^ (e - 1) : ℕ) : ℤ)) * t := by ring
            _ = -1 + ((2 ^ (e - 1) : ℕ) : ℤ) * r + ((2 ^ e : ℕ) : ℤ) * t := by rw [h2e0]
        have hy_eq : (x : ZMod (2 ^ e)) = -1 + hpow * (r : ZMod (2 ^ e)) := by
          have hc := congrArg (Int.cast : ℤ → ZMod (2 ^ e)) ha_eq
          simp only [hcast, Int.cast_add, Int.cast_neg, Int.cast_one, Int.cast_mul, Int.cast_natCast,
            ZMod.natCast_self, zero_mul, add_zero] at hc
          exact hc
        rcases hr_cases with hr | hr <;> simp [hy_eq, hr]

private lemma card_unit_cube_one_le_three_of_eq_three {e : ℕ} (he : 2 ≤ e) :
    Nat.card {x : (ZMod (3 ^ e))ˣ // x ^ 3 = 1} ≤ 3 := by
  classical
  have : NeZero (3 ^ e) := ⟨pow_ne_zero e (by decide)⟩
  let hpow : ZMod (3 ^ e) := ((3 ^ (e - 1) : ℕ) : ZMod (3 ^ e))
  refine card_unit_pow_one_le_of_finset
    ({1, 1 + hpow, 1 + hpow * 2} : Finset (ZMod (3 ^ e))) ?_ ?_
  · exact (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
      (Finset.card_insert_le _ _).trans (by simp)
  · intro x hx
    set a : ℤ := ((x : ZMod (3 ^ e)).val : ℤ)
    have hcast : (a : ZMod (3 ^ e)) = (x : ZMod (3 ^ e)) := by
      simp [a]
    have hzero : ((a ^ 3 - 1 : ℤ) : ZMod (3 ^ e)) = 0 := by
      push_cast
      rw [hcast]
      have hx' : (x : ZMod (3 ^ e)) ^ 3 = 1 := by
        simpa using congrArg Units.val hx
      linear_combination hx'
    have hdvd : ((3 ^ e : ℕ) : ℤ) ∣ a ^ 3 - 1 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzero
    have h3dvd_e : (3 : ℤ) ∣ ((3 ^ e : ℕ) : ℤ) := by
      exact_mod_cast dvd_pow_self 3 (by omega : e ≠ 0)
    have h3_cube : (3 : ℤ) ∣ (a - 1) ^ 3 := by
      have : (a - 1) ^ 3 = (a ^ 3 - 1) - 3 * (a * (a - 1)) := by ring
      rw [this]
      exact dvd_sub (h3dvd_e.trans hdvd) (dvd_mul_right 3 _)
    have h3_a1 : (3 : ℤ) ∣ a - 1 :=
      (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 3)).dvd_of_dvd_pow h3_cube
    rcases h3_a1 with ⟨k, hk⟩
    have ha : a = 1 + 3 * k := by linarith
    have hfact : a ^ 3 - 1 = (1 + 3 * k + 3 * k ^ 2) * (9 * k) := by rw [ha]; ring
    have hdvd' : ((3 ^ e : ℕ) : ℤ) ∣ (1 + 3 * k + 3 * k ^ 2) * (9 * k) := by
      rwa [← hfact]
    have hndvd : ¬ ((3 : ℤ) ∣ 1 + 3 * k + 3 * k ^ 2) := by
      rintro ⟨m, hm⟩
      have h1 : (3 : ℤ) ∣ 1 := ⟨m - k - k ^ 2, by linarith⟩
      rcases h1 with ⟨c, hc⟩
      omega
    have hdvd9k : ((3 ^ e : ℕ) : ℤ) ∣ 9 * k :=
      int_pow_dvd_of_prime_not_dvd (by decide) hdvd' hndvd
    have h3e : (3 ^ e : ℕ) = 9 * 3 ^ (e - 2) := by
      have : 3 ^ e = 3 ^ 2 * 3 ^ (e - 2) := by rw [← pow_add]; congr 1; omega
      simpa using this
    have hdvd_k : ((3 ^ (e - 2) : ℕ) : ℤ) ∣ k := by
      rw [h3e, Nat.cast_mul, Nat.cast_ofNat] at hdvd9k
      exact (mul_dvd_mul_iff_left (by norm_num : (9 : ℤ) ≠ 0)).mp hdvd9k
    rcases hdvd_k with ⟨q, hq⟩
    set t : ℤ := q / 3
    set r : ℤ := q % 3
    have hqr : q = 3 * t + r := by omega
    have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    have h3e1 : (3 : ℤ) * ((3 ^ (e - 2) : ℕ) : ℤ) = ((3 ^ (e - 1) : ℕ) : ℤ) := by
      have : 3 * 3 ^ (e - 2) = 3 ^ (e - 1) := by rw [← pow_succ']; congr 1; omega
      exact_mod_cast this
    have h3e0 : (3 : ℤ) * ((3 ^ (e - 1) : ℕ) : ℤ) = ((3 ^ e : ℕ) : ℤ) := by
      have : 3 * 3 ^ (e - 1) = 3 ^ e := by rw [← pow_succ']; congr 1; omega
      exact_mod_cast this
    have ha_eq : a = 1 + ((3 ^ (e - 1) : ℕ) : ℤ) * r + ((3 ^ e : ℕ) : ℤ) * t := by
      calc a = 1 + 3 * k := ha
        _ = 1 + (3 * ((3 ^ (e - 2) : ℕ) : ℤ)) * q := by rw [hq]; ring
        _ = 1 + ((3 ^ (e - 1) : ℕ) : ℤ) * (3 * t + r) := by rw [h3e1, hqr]
        _ = 1 + ((3 ^ (e - 1) : ℕ) : ℤ) * r + (3 * ((3 ^ (e - 1) : ℕ) : ℤ)) * t := by ring
        _ = 1 + ((3 ^ (e - 1) : ℕ) : ℤ) * r + ((3 ^ e : ℕ) : ℤ) * t := by rw [h3e0]
    have hy_eq : (x : ZMod (3 ^ e)) = 1 + hpow * (r : ZMod (3 ^ e)) := by
      have hc := congrArg (Int.cast : ℤ → ZMod (3 ^ e)) ha_eq
      simp only [hcast, Int.cast_add, Int.cast_one, Int.cast_mul, Int.cast_natCast,
        ZMod.natCast_self, zero_mul, add_zero] at hc
      exact hc
    rcases hr_cases with hr | hr | hr <;> simp [hy_eq, hr]

private lemma card_unit_cube_one_le_three_of_gt_three
    {p e : ℕ} (hp : Nat.Prime p) (hp3 : 3 < p) (he : 1 ≤ e) :
    Nat.card {x : (ZMod (p ^ e))ˣ // x ^ 3 = 1} ≤ 3 := by
  classical
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  have hquad : ∀ x : (ZMod (p ^ e))ˣ, x ^ 3 = 1 →
      (x : ZMod (p ^ e)) = 1 ∨
        ((p ^ e : ℕ) : ℤ) ∣ ((x : ZMod (p ^ e)).val : ℤ) ^ 2 +
          ((x : ZMod (p ^ e)).val : ℤ) + 1 := by
    intro x hx
    set a : ℤ := ((x : ZMod (p ^ e)).val : ℤ)
    have hcast : (a : ZMod (p ^ e)) = (x : ZMod (p ^ e)) := by
      simp [a]
    have hzero : (((a - 1) * (a ^ 2 + a + 1) : ℤ) : ZMod (p ^ e)) = 0 := by
      push_cast
      rw [hcast]
      have hx' : (x : ZMod (p ^ e)) ^ 3 = 1 := by
        simpa using congrArg Units.val hx
      linear_combination hx'
    have hdvd : ((p ^ e : ℕ) : ℤ) ∣ (a - 1) * (a ^ 2 + a + 1) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzero
    by_cases hpa : (p : ℤ) ∣ a - 1
    · left
      have hndvd : ¬ ((p : ℤ) ∣ a ^ 2 + a + 1) := by
        intro hq
        have h3 : (p : ℤ) ∣ 3 := by
          have : (3 : ℤ) = (a ^ 2 + a + 1) - (a - 1) * (a + 2) := by ring
          rw [this]
          exact dvd_sub hq (dvd_mul_of_dvd_left hpa _)
        have h3' : p ∣ 3 := by exact_mod_cast h3
        have hle : p ≤ 3 := Nat.le_of_dvd (by decide) h3'
        omega
      have hdvd1 : ((p ^ e : ℕ) : ℤ) ∣ a - 1 :=
        int_pow_dvd_of_prime_not_dvd hp (by rw [mul_comm]; exact hdvd) hndvd
      have h0 : ((a - 1 : ℤ) : ZMod (p ^ e)) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd1
      push_cast at h0
      rw [hcast] at h0
      exact sub_eq_zero.mp h0
    · right
      exact int_pow_dvd_of_prime_not_dvd hp hdvd hpa
  by_cases hex : ∃ x₀ : (ZMod (p ^ e))ˣ, x₀ ^ 3 = 1 ∧ (x₀ : ZMod (p ^ e)) ≠ 1
  · rcases hex with ⟨x₀, hx₀, hx₀_ne⟩
    set z₀ : ZMod (p ^ e) := (x₀ : ZMod (p ^ e))
    set b : ℤ := (z₀.val : ℤ)
    have hb_cast : (b : ZMod (p ^ e)) = z₀ := by simp [b]
    have hb_dvd : ((p ^ e : ℕ) : ℤ) ∣ b ^ 2 + b + 1 :=
      (hquad x₀ hx₀).resolve_left hx₀_ne
    refine card_unit_pow_one_le_of_finset ({1, z₀, -1 - z₀} : Finset (ZMod (p ^ e))) ?_ ?_
    · exact (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
        (Finset.card_insert_le _ _).trans (by simp)
    · intro x hx
      rcases hquad x hx with hx1 | ha_dvd
      · simp [hx1]
      · set a : ℤ := ((x : ZMod (p ^ e)).val : ℤ)
        have ha_cast : (a : ZMod (p ^ e)) = (x : ZMod (p ^ e)) := by
          simp [a]
        have hdiff : ((p ^ e : ℕ) : ℤ) ∣ (a - b) * (a + b + 1) := by
          have : (a - b) * (a + b + 1) = (a ^ 2 + a + 1) - (b ^ 2 + b + 1) := by ring
          rw [this]
          exact dvd_sub ha_dvd hb_dvd
        by_cases hpd : (p : ℤ) ∣ a - b
        · have hndvd : ¬ ((p : ℤ) ∣ a + b + 1) := by
            intro hps
            have h2a1 : (p : ℤ) ∣ 2 * a + 1 := by
              have : 2 * a + 1 = (a + b + 1) + (a - b) := by ring
              rw [this]
              exact dvd_add hps hpd
            have hp_pe : (p : ℤ) ∣ ((p ^ e : ℕ) : ℤ) := by
              exact_mod_cast dvd_pow_self p (by omega : e ≠ 0)
            have hpa2 : (p : ℤ) ∣ a ^ 2 + a + 1 := hp_pe.trans ha_dvd
            have h3 : (p : ℤ) ∣ 3 := by
              have : (3 : ℤ) = 4 * (a ^ 2 + a + 1) - (2 * a + 1) * (2 * a + 1) := by ring
              rw [this]
              exact dvd_sub (dvd_mul_of_dvd_right hpa2 4) (dvd_mul_of_dvd_left h2a1 _)
            have h3' : p ∣ 3 := by exact_mod_cast h3
            have hle : p ≤ 3 := Nat.le_of_dvd (by decide) h3'
            omega
          have hdvd_ab : ((p ^ e : ℕ) : ℤ) ∣ a - b :=
            int_pow_dvd_of_prime_not_dvd hp (by rw [mul_comm]; exact hdiff) hndvd
          have h0 : ((a - b : ℤ) : ZMod (p ^ e)) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd_ab
          push_cast at h0
          rw [ha_cast, hb_cast] at h0
          have hxz : (x : ZMod (p ^ e)) = z₀ := sub_eq_zero.mp h0
          simp [hxz]
        · have hdvd_ab : ((p ^ e : ℕ) : ℤ) ∣ a + b + 1 :=
            int_pow_dvd_of_prime_not_dvd hp hdiff hpd
          have h0 : ((a + b + 1 : ℤ) : ZMod (p ^ e)) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd_ab
          push_cast at h0
          rw [ha_cast, hb_cast] at h0
          have hxz : (x : ZMod (p ^ e)) = -1 - z₀ := by
            linear_combination h0
          simp [hxz]
  · refine card_unit_pow_one_le_of_finset ({1} : Finset (ZMod (p ^ e))) (by simp) ?_
    intro x hx
    have hx1 : (x : ZMod (p ^ e)) = 1 := by
      by_contra hne
      exact hex ⟨x, hx, hne⟩
    simp [hx1]

theorem card_unit_cube_roots_prime_pow
    {p e : ℕ} (hp : Nat.Prime p) (he : 1 ≤ e) (U : (ZMod (p ^ e))ˣ) :
    Nat.card {x : (ZMod (p ^ e))ˣ // x ^ 3 = U} ≤ 3 ∧
      (p = 2 → Nat.card {x : (ZMod (p ^ e))ˣ // x ^ 3 = U} = 1) ∧
      (e = 1 ∧ (p = 3 ∨ p % 3 = 2) → Nat.card {x : (ZMod (p ^ e))ˣ // x ^ 3 = U} = 1) ∧
      (p = 2 → Nat.card {x : (ZMod (p ^ e))ˣ // x ^ 2 = U} ≤ 4) ∧
      (2 < p → Nat.card {x : (ZMod (p ^ e))ˣ // x ^ 2 = U} ≤ 2) := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  have h2 : p = 2 → Nat.card {x : (ZMod (p ^ e))ˣ // x ^ 3 = U} = 1 := by
    rintro rfl
    have hcop : Nat.Coprime 3 (Fintype.card (ZMod (2 ^ e))ˣ) := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow (by decide) (by omega)]
      have h21 : 2 - 1 = 1 := rfl
      rw [h21]
      simp only [mul_one]
      exact (by decide : Nat.Coprime 3 2).pow_right (e - 1)
    exact card_pow_eq_one_of_coprime hcop U
  have h3 : e = 1 ∧ (p = 3 ∨ p % 3 = 2) → Nat.card {x : (ZMod (p ^ e))ˣ // x ^ 3 = U} = 1 := by
    rintro ⟨rfl, hp3⟩
    have hcop : Nat.Coprime 3 (Fintype.card (ZMod (p ^ 1))ˣ) := by
      rw [ZMod.card_units_eq_totient, pow_one, Nat.totient_prime hp]
      rw [(by decide : Nat.Prime 3).coprime_iff_not_dvd]
      rintro ⟨m, hm⟩
      have hp2 := hp.two_le
      omega
    exact card_pow_eq_one_of_coprime hcop U
  have h1 : Nat.card {x : (ZMod (p ^ e))ˣ // x ^ 3 = U} ≤ 3 := by
    have hcases : p = 2 ∨ p = 3 ∨ 3 < p := by
      have := hp.two_le
      omega
    rcases hcases with rfl | rfl | hp3
    · rw [h2 rfl]; omega
    · by_cases he1 : e = 1
      · rw [h3 ⟨he1, Or.inl rfl⟩]; omega
      · exact (card_pow_eq_le 3 U).trans (card_unit_cube_one_le_three_of_eq_three (by omega))
    · exact (card_pow_eq_le 3 U).trans (card_unit_cube_one_le_three_of_gt_three hp hp3 he)
  have h4 : p = 2 → Nat.card {x : (ZMod (p ^ e))ˣ // x ^ 2 = U} ≤ 4 := by
    rintro rfl
    exact (card_pow_eq_le 2 U).trans (card_unit_sq_one_le_four_of_eq_two he)
  have h5 : 2 < p → Nat.card {x : (ZMod (p ^ e))ˣ // x ^ 2 = U} ≤ 2 := by
    intro hp2
    exact (card_pow_eq_le 2 U).trans (card_unit_sq_one_le_two_of_gt_two hp hp2)
  exact ⟨h1, h2, h3, h4, h5⟩

end Cl3SecondMoment
end
