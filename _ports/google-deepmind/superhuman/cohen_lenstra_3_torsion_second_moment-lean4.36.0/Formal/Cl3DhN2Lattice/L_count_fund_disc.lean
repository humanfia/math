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
import Formal.Cl3DhN2Lattice.L_zeta_moebius

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma exists_sq_mul_squarefree :
    ∀ n : ℕ, 0 < n → ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ Squarefree m ∧ n = k ^ 2 * m := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hsf : Squarefree n
    · exact ⟨1, n, by omega, hn, hsf, by ring⟩
    · rw [Squarefree] at hsf
      push Not at hsf
      rcases hsf with ⟨x, hx_dvd, hx_nu⟩
      rcases hx_dvd with ⟨q, hq⟩
      have hx_pos : 0 < x := by
        by_contra h
        have hx0 : x = 0 := by omega
        rw [hx0, zero_mul, zero_mul] at hq
        omega
      have hx_ne1 : x ≠ 1 := fun h => hx_nu (h ▸ isUnit_one)
      have hx_ge2 : 2 ≤ x := by omega
      have hx2_gt1 : 1 < x * x := by nlinarith
      have hq_pos : 0 < q := by
        by_contra h
        have hq0 : q = 0 := by omega
        rw [hq0, mul_zero] at hq
        omega
      have hq_lt : q < n := by nlinarith
      rcases ih q hq_lt hq_pos with ⟨k, m, hk, hm, hmsf, hqm⟩
      refine ⟨x * k, m, Nat.mul_pos hx_pos hk, hm, hmsf, ?_⟩
      rw [hq, hqm]
      ring

private lemma sq_dvd_sq_mul_iff {d k m : ℕ} (hk : 0 < k) (hm : Squarefree m) :
    d ^ 2 ∣ k ^ 2 * m ↔ d ∣ k := by
  constructor
  · intro h
    set g := Nat.gcd d k
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right d hk
    have hd : d = g * (d / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d k)).symm
    have hkeq : k = g * (k / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right d k)).symm
    have hcop : Nat.Coprime (d / g) (k / g) := Nat.coprime_div_gcd_div_gcd hg_pos
    have h1 : d ^ 2 = g ^ 2 * (d / g) ^ 2 := by
      conv_lhs => rw [hd]
      ring
    have h2 : k ^ 2 * m = g ^ 2 * ((k / g) ^ 2 * m) := by
      conv_lhs => rw [hkeq]
      ring
    have h' : g ^ 2 * (d / g) ^ 2 ∣ g ^ 2 * ((k / g) ^ 2 * m) := by
      rwa [← h1, ← h2]
    have h'' : (d / g) ^ 2 ∣ (k / g) ^ 2 * m :=
      (mul_dvd_mul_iff_left (by positivity : g ^ 2 ≠ 0)).mp h'
    have hcop2 : Nat.Coprime ((d / g) ^ 2) ((k / g) ^ 2) := hcop.pow 2 2
    have hdvd_m : (d / g) * (d / g) ∣ m := by
      rw [← sq]
      exact hcop2.dvd_of_dvd_mul_left h''
    have hdg1 : d / g = 1 := Nat.isUnit_iff.mp (hm (d / g) hdvd_m)
    rw [hd, hdg1, mul_one]
    exact Nat.gcd_dvd_right d k
  · intro h
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h 2) m

private lemma sum_moebius_divisors (k : ℕ) (hk : 0 < k) :
    Finset.sum k.divisors (fun d => (ArithmeticFunction.moebius d : ℝ)) =
      if k = 1 then 1 else 0 := by
  have h : Finset.sum k.divisors (fun d => ArithmeticFunction.moebius d) =
      if k = 1 then 1 else 0 := by
    have hmz := congr_arg (fun f : ArithmeticFunction ℤ => f k)
      ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at hmz
    rw [← hmz, Nat.sum_divisorsAntidiagonal (f := fun x y =>
      ArithmeticFunction.moebius x * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) y)]
    apply Finset.sum_congr rfl
    intro d hd
    have hkd_ne : k / d ≠ 0 := by
      have hd_dvd : d ∣ k := Nat.dvd_of_mem_divisors hd
      have hmul : d * (k / d) = k := Nat.mul_div_cancel' hd_dvd
      intro h0
      rw [h0, mul_zero] at hmul
      omega
    simp [ArithmeticFunction.zeta_apply_ne hkd_ne]
  have h' := congr_arg (fun z : ℤ => (z : ℝ)) h
  push_cast at h'
  split_ifs at h' ⊢ <;> simpa using h'

private lemma sum_moebius_sq_dvd {n D : ℕ} {Z : ℝ}
    (hn : 1 ≤ n) (hnZ : (n : ℝ) ≤ Z) (hD : D = ⌊Real.sqrt Z⌋₊) :
    Finset.sum (Finset.Icc 1 D)
      (fun d => if d ^ 2 ∣ n then (ArithmeticFunction.moebius d : ℝ) else 0) =
      if Squarefree n then 1 else 0 := by
  classical
  rcases exists_sq_mul_squarefree n (by omega) with ⟨k, m, hk, hm, hmsf, hnm⟩
  have hkD : k ≤ D := by
    rw [hD]
    apply Nat.le_floor
    apply Real.le_sqrt_of_sq_le
    have hle : k ^ 2 ≤ n := by
      rw [hnm]
      exact Nat.le_mul_of_pos_right (k ^ 2) hm
    calc (k : ℝ) ^ 2 = ((k ^ 2 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (n : ℝ) := by exact_mod_cast hle
      _ ≤ Z := hnZ
  have hfilt : (Finset.Icc 1 D).filter (fun d => d ^ 2 ∣ n) = k.divisors := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    rw [hnm, sq_dvd_sq_mul_iff hk hmsf]
    constructor
    · rintro ⟨_, hdk⟩
      exact ⟨hdk, by omega⟩
    · rintro ⟨hdk, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hdk hk, le_trans (Nat.le_of_dvd hk hdk) hkD⟩, hdk⟩
  rw [← Finset.sum_filter, hfilt, sum_moebius_divisors k hk]
  have hsf_iff : Squarefree n ↔ k = 1 := by
    constructor
    · intro hsf
      have hkk : k * k ∣ n := by
        rw [hnm, sq]
        exact dvd_mul_right _ _
      exact Nat.isUnit_iff.mp (hsf k hkk)
    · intro hk1
      rw [hnm, hk1, one_pow, one_mul]
      exact hmsf
  by_cases hk1 : k = 1
  · rw [if_pos hk1, if_pos (hsf_iff.mpr hk1)]
  · rw [if_neg hk1, if_neg (fun h => hk1 (hsf_iff.mp h))]

private lemma abs_moebius_le_one (d : ℕ) :
    |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
  by_cases h : Squarefree d
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]
    push_cast
    rw [abs_pow, abs_neg, abs_one, one_pow]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
    norm_num

private lemma card_mod_four_eq (a : ℕ) (ha : a = 1 ∨ a = 2 ∨ a = 3) (N : ℕ) :
    ((Finset.Icc 1 N).filter (fun m => m % 4 = a)).card = (N + 4 - a) / 4 := by
  induction N with
  | zero =>
    have h1 : Finset.Icc 1 0 = ∅ := by decide
    rw [h1, Finset.filter_empty, Finset.card_empty]
    omega
  | succ N ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : N + 1 ∉ Finset.Icc 1 N := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (fun hm => hnotmem (Finset.mem_of_mem_filter _ hm)), ih]
      omega
    · rw [ih]
      omega

private lemma abs_card_mod_four_sub_le (a : ℕ) (ha : a = 1 ∨ a = 2 ∨ a = 3)
    {U : ℝ} (hU : 0 ≤ U) :
    |(((Finset.Icc 1 ⌊U⌋₊).filter (fun m => m % 4 = a)).card : ℝ) - U / 4| ≤ 1 := by
  rw [card_mod_four_eq a ha ⌊U⌋₊]
  set N := ⌊U⌋₊
  set c := (N + 4 - a) / 4
  have hN_le : (N : ℝ) ≤ U := Nat.floor_le hU
  have hU_lt : U < (N : ℝ) + 1 := Nat.lt_floor_add_one U
  have hc_hi : 4 * c ≤ N + 3 := by omega
  have hc_lo : N ≤ 4 * c + 2 := by omega
  have hc_hi_r : (4 : ℝ) * (c : ℝ) ≤ (N : ℝ) + 3 := by exact_mod_cast hc_hi
  have hc_lo_r : (N : ℝ) ≤ (4 : ℝ) * (c : ℝ) + 2 := by exact_mod_cast hc_lo
  rw [abs_le]
  constructor <;> linarith

private lemma card_sq_dvd_filter (a : ℕ) (ha : a = 1 ∨ a = 2 ∨ a = 3)
    {Z : ℝ} (hZ : 0 ≤ Z) {d : ℕ} (hd : 1 ≤ d) :
    ((Finset.Icc 1 ⌊Z⌋₊).filter (fun n => n % 4 = a ∧ d ^ 2 ∣ n)).card =
      if ¬ 2 ∣ d then
        ((Finset.Icc 1 ⌊Z / (d : ℝ) ^ 2⌋₊).filter (fun m => m % 4 = a)).card
      else 0 := by
  have hd2_pos : 0 < d ^ 2 := by positivity
  have hd2_r_pos : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
  by_cases h2 : 2 ∣ d
  · rw [if_neg (not_not.mpr h2)]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro n _ h
    rcases h with ⟨hna, hd2n⟩
    rcases h2 with ⟨k, rfl⟩
    have h4n : 4 ∣ n := dvd_trans ⟨k ^ 2, by ring⟩ hd2n
    omega
  · rw [if_pos h2]
    have hd2_mod : d ^ 2 % 4 = 1 := by
      have : d % 4 = 1 ∨ d % 4 = 3 := by omega
      rcases this with h | h <;> simp [sq, Nat.mul_mod, h]
    have himg : (Finset.Icc 1 ⌊Z⌋₊).filter (fun n => n % 4 = a ∧ d ^ 2 ∣ n) =
        ((Finset.Icc 1 ⌊Z / (d : ℝ) ^ 2⌋₊).filter (fun m => m % 4 = a)).image (d ^ 2 * ·) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hn1, hnZ⟩, hna, ⟨m, rfl⟩⟩
        refine ⟨m, ⟨⟨?_, ?_⟩, ?_⟩, rfl⟩
        · by_contra h0
          have hm0 : m = 0 := by omega
          rw [hm0, mul_zero] at hn1
          omega
        · apply Nat.le_floor
          rw [le_div_iff₀ hd2_r_pos]
          have hnr : ((d ^ 2 * m : ℕ) : ℝ) ≤ Z := (Nat.le_floor_iff hZ).mp hnZ
          push_cast at hnr
          linarith
        · rw [Nat.mul_mod, hd2_mod, one_mul, Nat.mod_mod] at hna
          exact hna
      · rintro ⟨m, ⟨⟨hm1, hmZ⟩, hma⟩, rfl⟩
        refine ⟨⟨by nlinarith, ?_⟩, ?_, dvd_mul_right _ _⟩
        · apply Nat.le_floor
          have hmr : (m : ℝ) ≤ Z / (d : ℝ) ^ 2 :=
            (Nat.le_floor_iff (div_nonneg hZ hd2_r_pos.le)).mp hmZ
          rw [le_div_iff₀ hd2_r_pos] at hmr
          push_cast
          linarith
        · rw [Nat.mul_mod, hd2_mod, one_mul, Nat.mod_mod]
          exact hma
    rw [himg, Finset.card_image_of_injective _ (mul_right_injective₀ (by omega : d ^ 2 ≠ 0))]

private lemma abs_odd_moebius_tail_le {u : ℝ} (hu : 1 ≤ u) :
    |8 / Real.pi ^ 2 -
      Finset.sum ((Finset.Icc 1 ⌊u⌋₊).filter (fun d => ¬ 2 ∣ d))
        (fun d => (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2)| ≤ 2 / u := by
  have hu0 : 0 ≤ u := by linarith
  set D := ⌊u⌋₊
  set S_odd := (Finset.Icc 1 D).filter (fun d => ¬ 2 ∣ d)
  set f : ℕ → ℝ := fun d => (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2
  set g : ℕ → ℝ := fun d => if ¬ 2 ∣ d then f d else 0
  set f_head : ℕ → ℝ := fun d => if d ∈ S_odd then f d else 0
  set f_tail : ℕ → ℝ := fun d => if u < (d : ℝ) then g d else 0
  set b_tail : ℕ → ℝ := fun d => if u < (d : ℝ) then 1 / (d : ℝ) ^ 2 else 0
  have hg_sum : HasSum g (8 / Real.pi ^ 2) := by
    have h2 := hasSum_moebius_div_sq.2.1
    have hsupp : Function.support g ⊆ {d : ℕ | ¬ 2 ∣ d} := by
      intro d hd
      simp only [Function.mem_support, ne_eq, g] at hd
      by_contra h
      exact hd (if_neg h)
    let e : ({d : ℕ | ¬ 2 ∣ d} : Set ℕ) ≃ {d : ℕ // ¬ 2 ∣ d} :=
      { toFun := fun d => ⟨d.val, by have h := d.prop; rwa [Set.mem_ofPred_eq] at h⟩
        invFun := fun d => ⟨d.val, by rw [Set.mem_ofPred_eq]; exact d.prop⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    refine (hasSum_subtype_iff_of_support_subset hsupp).mp ?_
    have heq : (fun d : ({d : ℕ | ¬ 2 ∣ d} : Set ℕ) => g d.val) =
        (fun d : {d : ℕ // ¬ 2 ∣ d} =>
          (ArithmeticFunction.moebius d.val : ℝ) / (d.val : ℝ) ^ 2) ∘ e := by
      funext d
      have hd : ¬ 2 ∣ d.val := by have h := d.prop; rwa [Set.mem_ofPred_eq] at h
      show (if ¬ 2 ∣ d.val then f d.val else 0) = f d.val
      exact if_pos hd
    change HasSum (fun d : ({d : ℕ | ¬ 2 ∣ d} : Set ℕ) => g d.val) (8 / Real.pi ^ 2)
    rw [heq]
    exact e.hasSum_iff.mpr h2
  have hhead_sum : HasSum f_head (Finset.sum S_odd f) := by
    have h1 : HasSum f_head (Finset.sum S_odd f_head) :=
      hasSum_sum_of_ne_finset_zero (fun d hd => if_neg hd)
    have h2 : Finset.sum S_odd f_head = Finset.sum S_odd f :=
      Finset.sum_congr rfl (fun d hd => if_pos hd)
    rwa [h2] at h1
  have htail_eq : f_tail = g - f_head := by
    ext d
    simp only [Pi.sub_apply, f_tail, g, f_head, S_odd, Finset.mem_filter, Finset.mem_Icc]
    by_cases h2 : ¬ 2 ∣ d
    · have hd1 : 1 ≤ d := by
        by_contra h
        have : d = 0 := by omega
        exact h2 ⟨0, by omega⟩
      by_cases hdu : u < (d : ℝ)
      · have hnotle : ¬ d ≤ D := fun h =>
          not_lt_of_ge ((Nat.le_floor_iff hu0).mp h) hdu
        simp [h2, hdu, hnotle]
      · have hle : d ≤ D := (Nat.le_floor_iff hu0).mpr (not_lt.mp hdu)
        simp [h2, hdu, hd1, hle]
    · simp [h2]
  have htail_sum : HasSum f_tail (8 / Real.pi ^ 2 - Finset.sum S_odd f) := by
    rw [htail_eq]
    exact hg_sum.sub hhead_sum
  have h4 := (hasSum_moebius_div_sq.2.2.2.1 u hu).1
  have hb_hasSum : HasSum b_tail
      (tsum (fun d : {d : ℕ // u < (d : ℝ)} => 1 / (d.val : ℝ) ^ 2)) := by
    have hsupp : Function.support b_tail ⊆ {d : ℕ | u < (d : ℝ)} := by
      intro d hd
      simp only [Function.mem_support, ne_eq, b_tail] at hd
      by_contra h
      exact hd (if_neg h)
    let e : ({d : ℕ | u < (d : ℝ)} : Set ℕ) ≃ {d : ℕ // u < (d : ℝ)} :=
      { toFun := fun d => ⟨d.val, by have h := d.prop; rwa [Set.mem_ofPred_eq] at h⟩
        invFun := fun d => ⟨d.val, by rw [Set.mem_ofPred_eq]; exact d.prop⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    refine (hasSum_subtype_iff_of_support_subset hsupp).mp ?_
    have heq : (fun d : ({d : ℕ | u < (d : ℝ)} : Set ℕ) => b_tail d.val) =
        (fun d : {d : ℕ // u < (d : ℝ)} => 1 / (d.val : ℝ) ^ 2) ∘ e := by
      funext d
      have hd : u < (d.val : ℝ) := by have h := d.prop; rwa [Set.mem_ofPred_eq] at h
      show (if u < (d.val : ℝ) then 1 / (d.val : ℝ) ^ 2 else 0) = 1 / (d.val : ℝ) ^ 2
      exact if_pos hd
    change HasSum (fun d : ({d : ℕ | u < (d : ℝ)} : Set ℕ) => b_tail d.val) _
    rw [heq]
    exact e.hasSum_iff.mpr h4.1.hasSum
  have hle_pt : ∀ d : ℕ, |f_tail d| ≤ b_tail d := by
    intro d
    simp only [f_tail, g, f, b_tail]
    by_cases h1 : u < (d : ℝ)
    · rw [if_pos h1, if_pos h1]
      by_cases h2 : 2 ∣ d
      · rw [if_neg (not_not.mpr h2), abs_zero]
        positivity
      · rw [if_pos h2, abs_div, abs_of_nonneg (sq_nonneg (d : ℝ))]
        exact div_le_div_of_nonneg_right (abs_moebius_le_one d) (sq_nonneg _)
    · rw [if_neg h1, if_neg h1, abs_zero]
  have hf_abs_summable : Summable (fun d => |f_tail d|) :=
    Summable.of_nonneg_of_le (fun d => abs_nonneg _) hle_pt hb_hasSum.summable
  have hf_norm_summable : Summable (fun d => ‖f_tail d‖) := by
    simpa only [Real.norm_eq_abs] using hf_abs_summable
  rw [htail_sum.tsum_eq.symm]
  calc |tsum f_tail|
      ≤ tsum (fun d => |f_tail d|) := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hf_norm_summable
    _ ≤ tsum b_tail := hf_abs_summable.tsum_le_tsum hle_pt hb_hasSum.summable
    _ = tsum (fun d : {d : ℕ // u < (d : ℝ)} => 1 / (d.val : ℝ) ^ 2) := hb_hasSum.tsum_eq
    _ ≤ 2 / u := h4.2

private lemma count_sqfree_mod_four_asymp (a : ℕ) (ha : a = 1 ∨ a = 2 ∨ a = 3)
    (Z : ℝ) (hZ : 1 ≤ Z) :
    |(Set.ncard {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ Z ∧ n % 4 = a ∧ Squarefree n} : ℝ) -
      (2 / Real.pi ^ 2) * Z| ≤ (3 / 2 : ℝ) * Real.sqrt Z := by
  classical
  have hZ0 : 0 ≤ Z := by linarith
  set D := ⌊Real.sqrt Z⌋₊
  set S_odd := (Finset.Icc 1 D).filter (fun d => ¬ 2 ∣ d)
  set Na_set := (Finset.Icc 1 ⌊Z⌋₊).filter (fun n => n % 4 = a ∧ Squarefree n)
  have hncard_eq :
      Set.ncard {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ Z ∧ n % 4 = a ∧ Squarefree n} = Na_set.card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext n
    simp only [Na_set, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc,
      Set.mem_ofPred_eq, Nat.le_floor_iff hZ0, and_assoc]
  rw [hncard_eq]
  have hNa_sum :
      (Na_set.card : ℝ) =
        Finset.sum S_odd (fun d =>
          (ArithmeticFunction.moebius d : ℝ) *
            (((Finset.Icc 1 ⌊Z / (d : ℝ) ^ 2⌋₊).filter (fun m => m % 4 = a)).card : ℝ)) := by
    have h1 : (Na_set.card : ℝ) =
        Finset.sum ((Finset.Icc 1 ⌊Z⌋₊).filter (fun n => n % 4 = a))
          (fun n => if Squarefree n then (1 : ℝ) else 0) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.filter_filter]
    rw [h1]
    have h2 :
        Finset.sum ((Finset.Icc 1 ⌊Z⌋₊).filter (fun n => n % 4 = a))
          (fun n => if Squarefree n then (1 : ℝ) else 0) =
        Finset.sum ((Finset.Icc 1 ⌊Z⌋₊).filter (fun n => n % 4 = a))
          (fun n => Finset.sum (Finset.Icc 1 D)
            (fun d => if d ^ 2 ∣ n then (ArithmeticFunction.moebius d : ℝ) else 0)) := by
      apply Finset.sum_congr rfl
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      exact (sum_moebius_sq_dvd hn.1.1 ((Nat.le_floor_iff hZ0).mp hn.1.2) rfl).symm
    rw [h2, Finset.sum_comm]
    have h3 :
        Finset.sum (Finset.Icc 1 D) (fun d =>
          Finset.sum ((Finset.Icc 1 ⌊Z⌋₊).filter (fun n => n % 4 = a))
            (fun n => if d ^ 2 ∣ n then (ArithmeticFunction.moebius d : ℝ) else 0)) =
        Finset.sum (Finset.Icc 1 D) (fun d =>
          if ¬ 2 ∣ d then
            (ArithmeticFunction.moebius d : ℝ) *
              (((Finset.Icc 1 ⌊Z / (d : ℝ) ^ 2⌋₊).filter (fun m => m % 4 = a)).card : ℝ)
          else 0) := by
      apply Finset.sum_congr rfl
      intro d hd
      simp only [Finset.mem_Icc] at hd
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, Finset.filter_filter]
      have hcard := card_sq_dvd_filter a ha hZ0 hd.1
      rw [show ((Finset.Icc 1 ⌊Z⌋₊).filter (fun n => n % 4 = a ∧ d ^ 2 ∣ n)).card =
          if ¬ 2 ∣ d then
            ((Finset.Icc 1 ⌊Z / (d : ℝ) ^ 2⌋₊).filter (fun m => m % 4 = a)).card
          else 0 from hcard]
      split_ifs <;> simp
    rw [h3, ← Finset.sum_filter]
  set S_val := Finset.sum S_odd (fun d => (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2)
  have herr1 : |(Na_set.card : ℝ) - (Z / 4) * S_val| ≤ Real.sqrt Z := by
    rw [hNa_sum]
    have hdiff :
        Finset.sum S_odd (fun d =>
          (ArithmeticFunction.moebius d : ℝ) *
            (((Finset.Icc 1 ⌊Z / (d : ℝ) ^ 2⌋₊).filter (fun m => m % 4 = a)).card : ℝ)) -
          (Z / 4) * S_val =
        Finset.sum S_odd (fun d =>
          (ArithmeticFunction.moebius d : ℝ) *
            ((((Finset.Icc 1 ⌊Z / (d : ℝ) ^ 2⌋₊).filter (fun m => m % 4 = a)).card : ℝ) -
              (Z / (d : ℝ) ^ 2) / 4)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro d _
      ring
    rw [hdiff]
    calc |Finset.sum S_odd (fun d =>
            (ArithmeticFunction.moebius d : ℝ) *
              ((((Finset.Icc 1 ⌊Z / (d : ℝ) ^ 2⌋₊).filter (fun m => m % 4 = a)).card : ℝ) -
                (Z / (d : ℝ) ^ 2) / 4))|
        ≤ Finset.sum S_odd (fun d =>
            |(ArithmeticFunction.moebius d : ℝ) *
              ((((Finset.Icc 1 ⌊Z / (d : ℝ) ^ 2⌋₊).filter (fun m => m % 4 = a)).card : ℝ) -
                (Z / (d : ℝ) ^ 2) / 4)|) := Finset.abs_sum_le_sum_abs _ _
      _ ≤ Finset.sum S_odd (fun _ => (1 : ℝ)) := by
          apply Finset.sum_le_sum
          intro d _
          rw [abs_mul]
          have h1 : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := abs_moebius_le_one d
          have h2 : |(((Finset.Icc 1 ⌊Z / (d : ℝ) ^ 2⌋₊).filter
              (fun m => m % 4 = a)).card : ℝ) - (Z / (d : ℝ) ^ 2) / 4| ≤ 1 :=
            abs_card_mod_four_sub_le a ha (div_nonneg hZ0 (sq_nonneg _))
          calc |(ArithmeticFunction.moebius d : ℝ)| *
                |(((Finset.Icc 1 ⌊Z / (d : ℝ) ^ 2⌋₊).filter
                  (fun m => m % 4 = a)).card : ℝ) - (Z / (d : ℝ) ^ 2) / 4|
              ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
      _ = (S_odd.card : ℝ) := by simp
      _ ≤ (D : ℝ) := by
          have hc : S_odd.card ≤ (Finset.Icc 1 D).card := Finset.card_filter_le _ _
          have hI : (Finset.Icc 1 D).card = D := by simp
          exact_mod_cast (hI ▸ hc)
      _ ≤ Real.sqrt Z := Nat.floor_le (Real.sqrt_nonneg Z)
  have hsqrt_ge1 : 1 ≤ Real.sqrt Z := Real.one_le_sqrt.mpr hZ
  have hsqrt_pos : 0 < Real.sqrt Z := by linarith
  have htail : |8 / Real.pi ^ 2 - S_val| ≤ 2 / Real.sqrt Z :=
    abs_odd_moebius_tail_le hsqrt_ge1
  have hZ_eq : (Z / 4) * (2 / Real.sqrt Z) = (1 / 2 : ℝ) * Real.sqrt Z := by
    field_simp
    nlinarith [Real.sq_sqrt hZ0]
  have hsplit :
      (Na_set.card : ℝ) - (2 / Real.pi ^ 2) * Z =
        ((Na_set.card : ℝ) - (Z / 4) * S_val) - (Z / 4) * (8 / Real.pi ^ 2 - S_val) := by
    ring
  calc |(Na_set.card : ℝ) - (2 / Real.pi ^ 2) * Z|
      = |((Na_set.card : ℝ) - (Z / 4) * S_val) - (Z / 4) * (8 / Real.pi ^ 2 - S_val)| := by
          rw [hsplit]
    _ ≤ |(Na_set.card : ℝ) - (Z / 4) * S_val| + |(Z / 4) * (8 / Real.pi ^ 2 - S_val)| :=
          abs_sub _ _
    _ = |(Na_set.card : ℝ) - (Z / 4) * S_val| + (Z / 4) * |8 / Real.pi ^ 2 - S_val| := by
          rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ Z / 4)]
    _ ≤ Real.sqrt Z + (Z / 4) * (2 / Real.sqrt Z) := by
          have hmul : (Z / 4) * |8 / Real.pi ^ 2 - S_val| ≤ (Z / 4) * (2 / Real.sqrt Z) :=
            mul_le_mul_of_nonneg_left htail (by linarith)
          linarith
    _ = (3 / 2 : ℝ) * Real.sqrt Z := by
          rw [hZ_eq]
          ring

theorem card_FMinus_asymp :
    (∀ a : ℕ, (a = 1 ∨ a = 2 ∨ a = 3) → ∀ Z : ℝ, 1 ≤ Z →
      |(Set.ncard {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ Z ∧ n % 4 = a ∧ Squarefree n} : ℝ) -
        (2 / Real.pi ^ 2) * Z| ≤ (3 / 2 : ℝ) * Real.sqrt Z) ∧
    (∀ X : ℝ, 1 ≤ X →
      |((FMinus X).card : ℝ) - (3 / Real.pi ^ 2) * X| ≤ 3 * Real.sqrt X) ∧
    (∀ X : ℝ, 3 ≤ X → 1 ≤ (FMinus X).card) := by
  classical
  have hF_eq : ∀ X : ℝ,
      FMinus X =
        ((Finset.Icc 1 ⌊X⌋₊).filter IsNegFundDisc).image (fun D : ℕ => -(D : ℤ)) := by
    intro X
    ext z
    simp only [FMinus, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨w, hw, rfl⟩
      simp [Bind.bind, Pure.pure] at hw
      rcases hw with ⟨D, hD, hDw⟩
      exact ⟨D, hD, by simp [hDw]⟩
    · rintro ⟨D, ⟨⟨hD1, hD2⟩, hDf⟩, rfl⟩
      refine ⟨(D : ℤ), ?_, rfl⟩
      simp [Bind.bind, Pure.pure, hD1, hD2, hDf]
  refine ⟨count_sqfree_mod_four_asymp, ?_, ?_⟩
  · intro X hX
    have hFcard : (FMinus X).card = ((Finset.Icc 1 ⌊X⌋₊).filter IsNegFundDisc).card := by
      rw [hF_eq X, Finset.card_image_of_injective _ (fun a b h => by omega)]
    by_cases hX4 : 4 ≤ X
    · have hX0 : 0 ≤ X := by linarith
      have hX4_0 : 0 ≤ X / 4 := by linarith
      set S3 := (Finset.Icc 1 ⌊X⌋₊).filter (fun D => D % 4 = 3 ∧ Squarefree D)
      set S1 := (Finset.Icc 1 ⌊X / 4⌋₊).filter (fun m => m % 4 = 1 ∧ Squarefree m)
      set S2 := (Finset.Icc 1 ⌊X / 4⌋₊).filter (fun m => m % 4 = 2 ∧ Squarefree m)
      set A1 := S1.image (4 * ·)
      set A2 := S2.image (4 * ·)
      have hunion : (Finset.Icc 1 ⌊X⌋₊).filter IsNegFundDisc = S3 ∪ A1 ∪ A2 := by
        ext D
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_image,
          IsNegFundDisc, S3, S1, S2, A1, A2]
        constructor
        · rintro ⟨⟨hD1, hDX⟩, h3 | ⟨m, rfl, hm_mod, hmsf⟩⟩
          · exact Or.inl (Or.inl ⟨⟨hD1, hDX⟩, h3⟩)
          · have hm1 : 1 ≤ m := by omega
            have hmX : m ≤ ⌊X / 4⌋₊ := by
              apply Nat.le_floor
              have hDr : ((4 * m : ℕ) : ℝ) ≤ X := (Nat.le_floor_iff hX0).mp hDX
              push_cast at hDr
              linarith
            rcases hm_mod with hm1' | hm2'
            · exact Or.inl (Or.inr ⟨m, ⟨⟨hm1, hmX⟩, hm1', hmsf⟩, rfl⟩)
            · exact Or.inr ⟨m, ⟨⟨hm1, hmX⟩, hm2', hmsf⟩, rfl⟩
        · rintro ((⟨⟨hD1, hDX⟩, h3⟩ | ⟨m, ⟨⟨hm1, hmX⟩, hm_mod, hmsf⟩, rfl⟩) |
            ⟨m, ⟨⟨hm1, hmX⟩, hm_mod, hmsf⟩, rfl⟩)
          · exact ⟨⟨hD1, hDX⟩, Or.inl h3⟩
          · have hDX : 4 * m ≤ ⌊X⌋₊ := by
              apply Nat.le_floor
              have hmr : (m : ℝ) ≤ X / 4 := (Nat.le_floor_iff hX4_0).mp hmX
              push_cast
              linarith
            exact ⟨⟨by omega, hDX⟩, Or.inr ⟨m, rfl, Or.inl hm_mod, hmsf⟩⟩
          · have hDX : 4 * m ≤ ⌊X⌋₊ := by
              apply Nat.le_floor
              have hmr : (m : ℝ) ≤ X / 4 := (Nat.le_floor_iff hX4_0).mp hmX
              push_cast
              linarith
            exact ⟨⟨by omega, hDX⟩, Or.inr ⟨m, rfl, Or.inr hm_mod, hmsf⟩⟩
      have hdisj31 : Disjoint S3 A1 := by
        rw [Finset.disjoint_left]
        intro D hD3 hD1
        simp only [S3, A1, Finset.mem_filter, Finset.mem_image] at hD3 hD1
        rcases hD1 with ⟨m, _, rfl⟩
        omega
      have hdisj31_2 : Disjoint (S3 ∪ A1) A2 := by
        rw [Finset.disjoint_left]
        intro D hD31 hD2
        simp only [S3, S1, S2, A1, A2, Finset.mem_union, Finset.mem_filter,
          Finset.mem_image] at hD31 hD2
        rcases hD2 with ⟨m2, ⟨_, hm2, _⟩, rfl⟩
        rcases hD31 with ⟨_, h3, _⟩ | ⟨m1, ⟨_, hm1, _⟩, heq⟩
        · omega
        · omega
      have hcard_eq : (FMinus X).card = S3.card + S1.card + S2.card := by
        rw [hFcard, hunion, Finset.card_union_of_disjoint hdisj31_2,
          Finset.card_union_of_disjoint hdisj31]
        have hA1 : A1.card = S1.card :=
          Finset.card_image_of_injective _ (mul_right_injective₀ (by decide : (4 : ℕ) ≠ 0))
        have hA2 : A2.card = S2.card :=
          Finset.card_image_of_injective _ (mul_right_injective₀ (by decide : (4 : ℕ) ≠ 0))
        rw [hA1, hA2]
      have hncard : ∀ (a : ℕ) (Z : ℝ), 0 ≤ Z →
          ((Finset.Icc 1 ⌊Z⌋₊).filter (fun n => n % 4 = a ∧ Squarefree n)).card =
            Set.ncard {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ Z ∧ n % 4 = a ∧ Squarefree n} := by
        intro a Z hZ
        rw [← Set.ncard_coe_finset]
        congr 1
        ext n
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc,
          Set.mem_ofPred_eq, Nat.le_floor_iff hZ, and_assoc]
      have hb3 := count_sqfree_mod_four_asymp 3 (Or.inr (Or.inr rfl)) X hX
      have hb1 := count_sqfree_mod_four_asymp 1 (Or.inl rfl) (X / 4) (by linarith)
      have hb2 := count_sqfree_mod_four_asymp 2 (Or.inr (Or.inl rfl)) (X / 4) (by linarith)
      rw [show Set.ncard {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ X ∧ n % 4 = 3 ∧ Squarefree n} = S3.card
        from (hncard 3 X hX0).symm] at hb3
      rw [show Set.ncard {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ X / 4 ∧ n % 4 = 1 ∧ Squarefree n} = S1.card
        from (hncard 1 (X / 4) hX4_0).symm] at hb1
      rw [show Set.ncard {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ X / 4 ∧ n % 4 = 2 ∧ Squarefree n} = S2.card
        from (hncard 2 (X / 4) hX4_0).symm] at hb2
      have hsqrt4 : Real.sqrt (X / 4) = Real.sqrt X / 2 := by
        rw [Real.sqrt_div hX0]
        have : Real.sqrt 4 = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [this]
      rw [hsqrt4] at hb1 hb2
      have hmain : (2 / Real.pi ^ 2) * X + (2 / Real.pi ^ 2) * (X / 4) +
          (2 / Real.pi ^ 2) * (X / 4) = (3 / Real.pi ^ 2) * X := by ring
      rw [hcard_eq]
      push_cast
      rw [abs_le] at hb3 hb1 hb2 ⊢
      constructor <;> linarith
    · push Not at hX4
      have hfloor : ⌊X⌋₊ ≤ 3 := by
        have : ⌊X⌋₊ < 4 := (Nat.floor_lt (by linarith)).mpr (by norm_cast)
        omega
      have hcard_le : ((FMinus X).card : ℝ) ≤ 3 := by
        have h1 : (FMinus X).card ≤ (Finset.Icc 1 ⌊X⌋₊).card := by
          rw [hFcard]
          exact Finset.card_filter_le _ _
        have h2 : (Finset.Icc 1 ⌊X⌋₊).card = ⌊X⌋₊ := by simp
        have h3 : (FMinus X).card ≤ 3 := by omega
        exact_mod_cast h3
      have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hpi2_pos : (0 : ℝ) < Real.pi ^ 2 := by positivity
      have hmain_nonneg : (0 : ℝ) ≤ (3 / Real.pi ^ 2) * X := by positivity
      have hmain_le : (3 / Real.pi ^ 2) * X ≤ 3 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hpi2_pos]
        nlinarith
      have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt X := Real.one_le_sqrt.mpr hX
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (FMinus X).card]
  · intro X hX
    apply Finset.one_le_card.mpr
    refine ⟨-3, ?_⟩
    rw [hF_eq X, Finset.mem_image]
    refine ⟨3, ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, Nat.le_floor (by norm_cast)⟩, Or.inl ⟨by decide, Nat.prime_three.squarefree⟩⟩

end Cl3DhN2Lattice
end
