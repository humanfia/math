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
import Formal.Cl3SecondMoment.D_arith_funcs
import Formal.Cl3SecondMoment.L1_mult_ineq
import Formal.Cl3SecondMoment.L1_harmonic_and_power_sums

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma tauK_one_eq_one {m : ℕ} (hm : 1 ≤ m) : tauK 1 m = 1 := by
  simp only [tauK]
  have h : ∀ d ∈ m.divisors, (if m / d = 1 then 1 else 0) = (if d = m then 1 else 0) := by
    intro d hd
    have hdvd : d ∣ m := Nat.dvd_of_mem_divisors hd
    have hiff : m / d = 1 ↔ d = m := by
      constructor
      · intro h1
        have hmul := Nat.mul_div_cancel' hdvd
        rw [h1, mul_one] at hmul
        exact hmul
      · rintro rfl
        exact Nat.div_self (by omega)
    simp [hiff]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq']
  exact if_pos (Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩)

private lemma tau_eq_tauK_two {m : ℕ} (hm : 1 ≤ m) : tau m = tauK 2 m := by
  have h2 : tauK 2 m = ∑ d ∈ m.divisors, tauK 1 (m / d) := rfl
  rw [h2, tau]
  have h1 : ∀ d ∈ m.divisors, tauK 1 (m / d) = 1 := by
    intro d hd
    have hdvd : d ∣ m := Nat.dvd_of_mem_divisors hd
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
    have hqpos : 1 ≤ m / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hdpos
    exact tauK_one_eq_one hqpos
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]

private lemma add_one_mul_choose_eq (n k : ℕ) :
    (n + 1) * Nat.choose n k = Nat.choose (n + 1) (k + 1) * (k + 1) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
      simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      calc (n + 1 + 1) * Nat.choose (n + 1) (k + 1)
          = (n + 1) * (Nat.choose n k + Nat.choose n (k + 1)) + Nat.choose (n + 1) (k + 1) := by
              rw [← Nat.choose_succ_succ n k]; ring
        _ = (n + 1) * Nat.choose n k + (n + 1) * Nat.choose n (k + 1) +
              Nat.choose (n + 1) (k + 1) := by ring
        _ = Nat.choose (n + 1) (k + 1) * (k + 1) + Nat.choose (n + 1) (k + 2) * (k + 2) +
              Nat.choose (n + 1) (k + 1) := by rw [ih k, ih (k + 1)]
        _ = (Nat.choose (n + 1) (k + 1) + Nat.choose (n + 1) (k + 2)) * (k + 1 + 1) := by ring
        _ = Nat.choose (n + 1 + 1) (k + 1 + 1) * (k + 1 + 1) := by
              rw [← Nat.choose_succ_succ (n + 1) (k + 1)]

private lemma mul_choose_le_choose_two_mul (r' e : ℕ) :
    (e + 1) * Nat.choose (e + r') e ≤ Nat.choose (e + 2 * r' + 1) e := by
  induction e with
  | zero => simp
  | succ e ih =>
    have h1 : (e + r' + 1) * Nat.choose (e + r') e =
        Nat.choose (e + r' + 1) (e + 1) * (e + 1) :=
      add_one_mul_choose_eq (e + r') e
    have h2 : (e + 2 * r' + 2) * Nat.choose (e + 2 * r' + 1) e =
        Nat.choose (e + 2 * r' + 2) (e + 1) * (e + 1) :=
      add_one_mul_choose_eq (e + 2 * r' + 1) e
    have h1' : Nat.choose (e + 1 + r') (e + 1) * (e + 1) =
        (e + r' + 1) * Nat.choose (e + r') e := by
      have heq : e + 1 + r' = e + r' + 1 := by omega
      rw [heq, ← h1]
    have h2' : Nat.choose (e + 1 + 2 * r' + 1) (e + 1) * (e + 1) =
        (e + 2 * r' + 2) * Nat.choose (e + 2 * r' + 1) e := by
      have heq : e + 1 + 2 * r' + 1 = e + 2 * r' + 2 := by omega
      rw [heq, ← h2]
    have hineq : (e + 2) * (e + r' + 1) ≤ (e + 2 * r' + 2) * (e + 1) := by
      nlinarith
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos e)
    calc (e + 1 + 1) * Nat.choose (e + 1 + r') (e + 1) * (e + 1)
        = (e + 2) * (Nat.choose (e + 1 + r') (e + 1) * (e + 1)) := by ring
      _ = (e + 2) * ((e + r' + 1) * Nat.choose (e + r') e) := by rw [h1']
      _ = ((e + 2) * (e + r' + 1)) * Nat.choose (e + r') e := by ring
      _ ≤ ((e + 2 * r' + 2) * (e + 1)) * Nat.choose (e + r') e :=
          Nat.mul_le_mul_right _ hineq
      _ = (e + 2 * r' + 2) * ((e + 1) * Nat.choose (e + r') e) := by ring
      _ ≤ (e + 2 * r' + 2) * Nat.choose (e + 2 * r' + 1) e :=
          Nat.mul_le_mul_left _ ih
      _ = Nat.choose (e + 1 + 2 * r' + 1) (e + 1) * (e + 1) := h2'.symm

private lemma pow_succ_le_choose_two_pow (k e : ℕ) (hk : 1 ≤ k) :
    (e + 1) ^ k ≤ Nat.choose (e + 2 ^ k - 1) (2 ^ k - 1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have h1 : e + 2 ^ 1 - 1 = e + 1 := by omega
      rw [h1]
      simp
    | succ k' =>
      have hk' : 1 ≤ k' + 1 := by omega
      have hih := ih hk'
      set r' : ℕ := 2 ^ (k' + 1) - 1
      have hr'_pos : 1 ≤ 2 ^ (k' + 1) := Nat.one_le_pow _ _ (by decide)
      have h1 : e + 2 ^ (k' + 1) - 1 = e + r' := by omega
      have h2 : 2 ^ (k' + 1 + 1) = 2 * 2 ^ (k' + 1) := by ring
      have h3 : 2 ^ (k' + 1 + 1) - 1 = 2 * r' + 1 := by omega
      have h4 : e + 2 ^ (k' + 1 + 1) - 1 = e + 2 * r' + 1 := by omega
      rw [h1] at hih
      rw [h4, h3]
      have hsymm1 : Nat.choose (e + r') r' = Nat.choose (e + r') e := by
        rw [← Nat.choose_symm (Nat.le_add_left r' e), Nat.add_sub_cancel]
      have hsymm2 : Nat.choose (e + 2 * r' + 1) (2 * r' + 1) =
          Nat.choose (e + 2 * r' + 1) e := by
        have hle : 2 * r' + 1 ≤ e + 2 * r' + 1 := by omega
        have hsub : e + 2 * r' + 1 - (2 * r' + 1) = e := by omega
        rw [← Nat.choose_symm hle, hsub]
      rw [hsymm1] at hih
      rw [hsymm2]
      calc (e + 1) ^ (k' + 1 + 1)
          = (e + 1) * (e + 1) ^ (k' + 1) := by ring
        _ ≤ (e + 1) * Nat.choose (e + r') e := Nat.mul_le_mul_left _ hih
        _ ≤ Nat.choose (e + 2 * r' + 1) e := mul_choose_le_choose_two_mul r' e

private lemma exists_prime_pow_mul_not_dvd {p : ℕ} (hp : Nat.Prime p) :
    ∀ n : ℕ, 1 ≤ n → ∃ e b : ℕ, 1 ≤ b ∧ ¬ p ∣ b ∧ p ^ e * b = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hdvd : p ∣ n
    · have hp2 : 2 ≤ p := hp.two_le
      have hqpos : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (by omega)
      have hqlt : n / p < n := Nat.div_lt_self (by omega) (by omega)
      obtain ⟨e, b, hb, hndvd, hmul⟩ := ih (n / p) hqlt hqpos
      refine ⟨e + 1, b, hb, hndvd, ?_⟩
      calc p ^ (e + 1) * b = p * (p ^ e * b) := by ring
        _ = p * (n / p) := by rw [hmul]
        _ = n := Nat.mul_div_cancel' hdvd
    · exact ⟨0, n, hn, hdvd, by simp⟩

private lemma tau_pow_le_tauK_two_pow (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    tau n ^ k ≤ tauK (2 ^ k) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
    by_cases hn1 : n = 1
    · subst hn1
      rw [tau_eq_tauK_two (by omega)]
      have h2 : tauK 2 1 = 1 := (pow_omega_le_tau_pow.2.2.1 2 (by omega)).1
      have hk2 : tauK (2 ^ k) 1 = 1 := (pow_omega_le_tau_pow.2.2.1 (2 ^ k) h2k).1
      rw [h2, hk2]
      simp
    · set p := n.minFac
      have hp : Nat.Prime p := Nat.minFac_prime hn1
      have hpdvd : p ∣ n := Nat.minFac_dvd n
      obtain ⟨e, b, hb, hndvd, hmul⟩ := exists_prime_pow_mul_not_dvd hp n hn
      have he : 1 ≤ e := by
        by_contra h0
        have he0 : e = 0 := by omega
        rw [he0, pow_zero, one_mul] at hmul
        rw [← hmul] at hpdvd
        exact hndvd hpdvd
      have hcop : Nat.Coprime (p ^ e) b := (hp.coprime_iff_not_dvd.mpr hndvd).pow_left e
      have hpe_ge2 : 2 ≤ p ^ e := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
      have hb_lt : b < n := by nlinarith
      have hpe_pos : 1 ≤ p ^ e := by omega
      have htau_pe : tau (p ^ e) = e + 1 := by
        rw [tau_eq_tauK_two hpe_pos]
        have hch := pow_omega_le_tau_pow.2.2.2.1 2 p e (by omega) hp
        have hsub : e + 2 - 1 = e + 1 := by omega
        rw [hch, hsub]
        simp
      have htauK_pe : tauK (2 ^ k) (p ^ e) = Nat.choose (e + 2 ^ k - 1) (2 ^ k - 1) :=
        pow_omega_le_tau_pow.2.2.2.1 (2 ^ k) p e h2k hp
      have hpe_bound : tau (p ^ e) ^ k ≤ tauK (2 ^ k) (p ^ e) := by
        rw [htau_pe, htauK_pe]
        exact pow_succ_le_choose_two_pow k e hk
      have htau_mul : tau n = tau (p ^ e) * tau b := by
        rw [← hmul, tau_eq_tauK_two (by nlinarith), tau_eq_tauK_two hpe_pos, tau_eq_tauK_two hb]
        exact (pow_omega_le_tau_pow.2.2.1 2 (by omega)).2 (p ^ e) b hcop
      have htauK_mul : tauK (2 ^ k) n = tauK (2 ^ k) (p ^ e) * tauK (2 ^ k) b := by
        rw [← hmul]
        exact (pow_omega_le_tau_pow.2.2.1 (2 ^ k) h2k).2 (p ^ e) b hcop
      rw [htau_mul, mul_pow, htauK_mul]
      exact Nat.mul_le_mul hpe_bound (ih b hb_lt hb)

private lemma sum_tauK_div_le_harmonic_pow (m N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (tauK m n : ℝ) / (n : ℝ) ≤
      (∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ)) ^ m := by
  induction m with
  | zero =>
    have h0 : ∀ n ∈ Finset.Icc 1 N, (tauK 0 n : ℝ) / (n : ℝ) = if n = 1 then 1 else 0 := by
      intro n _
      simp only [tauK]
      split_ifs with h <;> simp [h]
    rw [Finset.sum_congr rfl h0, Finset.sum_ite_eq', pow_zero]
    split_ifs <;> norm_num
  | succ m ih =>
    let S := (Finset.Icc 1 N).sigma (fun n => n.divisors)
    let T := Finset.Icc 1 N ×ˢ Finset.Icc 1 N
    let f : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun x => (x.2, x.1 / x.2)
    let g : ℕ × ℕ → ℝ := fun y => ((1 : ℝ) / (y.1 : ℝ)) * ((tauK m y.2 : ℝ) / (y.2 : ℝ))
    have hstep1 :
        ∑ n ∈ Finset.Icc 1 N, (tauK (m + 1) n : ℝ) / (n : ℝ) = ∑ x ∈ S, g (f x) := by
      calc ∑ n ∈ Finset.Icc 1 N, (tauK (m + 1) n : ℝ) / (n : ℝ)
          = ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, (tauK m (n / d) : ℝ) / (n : ℝ) := by
              refine Finset.sum_congr rfl fun n _ => ?_
              simp only [tauK, Nat.cast_sum, Finset.sum_div]
        _ = ∑ x ∈ S, (tauK m (x.1 / x.2) : ℝ) / (x.1 : ℝ) :=
              (Finset.sum_sigma (Finset.Icc 1 N) (fun n => n.divisors)
                (fun x : Σ _ : ℕ, ℕ => (tauK m (x.1 / x.2) : ℝ) / (x.1 : ℝ))).symm
        _ = ∑ x ∈ S, g (f x) := by
              refine Finset.sum_congr rfl fun x hx => ?_
              rcases x with ⟨n, d⟩
              simp only [S, Finset.mem_sigma, Finset.mem_Icc] at hx
              have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hx.2
              have hmul : (n : ℝ) = (d : ℝ) * ((n / d : ℕ) : ℝ) := by
                exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
              simp only [f, g]
              rw [hmul, div_mul_div_comm, one_mul]
    have hinj : Set.InjOn f S := by
      rintro ⟨n₁, d₁⟩ h1 ⟨n₂, d₂⟩ h2 hEq
      simp only [Finset.mem_coe, S, Finset.mem_sigma] at h1 h2
      have hdvd1 : d₁ ∣ n₁ := Nat.dvd_of_mem_divisors h1.2
      have hdvd2 : d₂ ∣ n₂ := Nat.dvd_of_mem_divisors h2.2
      simp only [f, Prod.mk.injEq] at hEq
      have hn : n₁ = n₂ := by
        rw [← Nat.mul_div_cancel' hdvd1, ← Nat.mul_div_cancel' hdvd2, hEq.2, hEq.1]
      subst hn
      cases hEq.1
      rfl
    have hsub : S.image f ⊆ T := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨⟨n, d⟩, hx, rfl⟩
      simp only [S, Finset.mem_sigma, Finset.mem_Icc] at hx
      have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hx.2
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hdle : d ≤ n := Nat.le_of_dvd (by omega) hdvd
      simp only [T, f, Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, ⟨Nat.div_pos hdle hdpos, le_trans (Nat.div_le_self n d) hx.1.2⟩⟩
    have hle : ∑ x ∈ S, g (f x) ≤ ∑ y ∈ T, g y := by
      rw [← Finset.sum_image hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => by
        dsimp only [g]
        positivity
    have hprod : ∑ y ∈ T, g y =
        (∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ)) *
          (∑ q ∈ Finset.Icc 1 N, (tauK m q : ℝ) / (q : ℝ)) := by
      simp only [T, g, Finset.sum_product, ← Finset.sum_mul_sum]
    have hHnn : 0 ≤ ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    calc ∑ n ∈ Finset.Icc 1 N, (tauK (m + 1) n : ℝ) / (n : ℝ)
        = ∑ x ∈ S, g (f x) := hstep1
      _ ≤ ∑ y ∈ T, g y := hle
      _ = (∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ)) *
            (∑ q ∈ Finset.Icc 1 N, (tauK m q : ℝ) / (q : ℝ)) := hprod
      _ ≤ (∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ)) *
            (∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ)) ^ m :=
          mul_le_mul_of_nonneg_left ih hHnn
      _ = (∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ)) ^ (m + 1) := (pow_succ' _ _).symm

theorem tau_pow_le_tau_two_pow :
    (∀ (k n : ℕ), 1 ≤ k → 1 ≤ n → tau n ^ k ≤ tauK (2 ^ k) n) ∧
    (∀ (Y : ℝ) (k : ℕ), 1 ≤ Y → 1 ≤ k →
      ∑ n ∈ Finset.Icc 1 (Nat.floor Y), (tau n : ℝ) ^ k / (n : ℝ) ≤
        (1 + Real.log Y) ^ (2 ^ k : ℕ)) := by
  refine ⟨fun k n hk hn => tau_pow_le_tauK_two_pow k n hk hn, ?_⟩
  intro Y k hY hk
  have h1 :
      ∑ n ∈ Finset.Icc 1 (Nat.floor Y), (tau n : ℝ) ^ k / (n : ℝ) ≤
        ∑ n ∈ Finset.Icc 1 (Nat.floor Y), (tauK (2 ^ k) n : ℝ) / (n : ℝ) := by
    refine Finset.sum_le_sum fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hpt : tau n ^ k ≤ tauK (2 ^ k) n := tau_pow_le_tauK_two_pow k n hk hn1
    have hptR : (tau n : ℝ) ^ k ≤ (tauK (2 ^ k) n : ℝ) := by
      exact_mod_cast hpt
    exact div_le_div_of_nonneg_right hptR (Nat.cast_nonneg n)
  have h2 := sum_tauK_div_le_harmonic_pow (2 ^ k) (Nat.floor Y)
  have hH : ∑ n ∈ Finset.Icc 1 (Nat.floor Y), (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log Y :=
    (harmonic_and_power_sum_bounds.1 Y hY).2
  have hHnn : 0 ≤ ∑ n ∈ Finset.Icc 1 (Nat.floor Y), (1 : ℝ) / (n : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have h3 :
      (∑ d ∈ Finset.Icc 1 (Nat.floor Y), (1 : ℝ) / (d : ℝ)) ^ (2 ^ k : ℕ) ≤
        (1 + Real.log Y) ^ (2 ^ k : ℕ) :=
    pow_le_pow_left₀ hHnn hH (2 ^ k)
  exact le_trans h1 (le_trans h2 h3)

end Cl3SecondMoment
end
