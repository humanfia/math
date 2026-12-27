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
import Formal.Cl3SecondMoment.L1_chebyshev_upper

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma sum_Ico_sub (f : ℕ → ℝ) {a N : ℕ} (h : a ≤ N) :
    ∑ k ∈ Finset.Ico a N, (f (k + 1) - f k) = f N - f a := by
  induction N, h using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [Finset.sum_Ico_succ_top hN, ih]
    ring

private lemma sum_Ico_sub_rev (f : ℕ → ℝ) {a N : ℕ} (h : a ≤ N) :
    ∑ k ∈ Finset.Ico a N, (f k - f (k + 1)) = f a - f N := by
  induction N, h using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [Finset.sum_Ico_succ_top hN, ih]
    ring

private lemma sum_inv_prime_abel {a N : ℕ} (ha : 2 ≤ a) (hN : a ≤ N) :
    (∑ p ∈ (Finset.Icc a N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) =
      (∑ p ∈ (Finset.Icc a N).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) / Real.log (N : ℝ) +
      ∑ k ∈ Finset.Ico a N,
        (∑ p ∈ (Finset.Icc a k).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) *
          (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
  induction N, hN using Nat.le_induction with
  | base =>
    rw [Finset.Ico_self, Finset.sum_empty, add_zero, Finset.Icc_self]
    by_cases hp : Nat.Prime a
    · simp only [Finset.filter_singleton, hp, ↓reduceIte, Finset.sum_singleton]
      have hlog : Real.log (a : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast (by omega : 1 < a))).ne'
      field_simp
    · simp only [Finset.filter_singleton, hp, ↓reduceIte, Finset.sum_empty, zero_div]
  | succ N hN ih =>
    have hIcc : Finset.Icc a (N + 1) = insert (N + 1) (Finset.Icc a N) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : N + 1 ∉ (Finset.Icc a N).filter Nat.Prime := by
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    by_cases hp : Nat.Prime (N + 1)
    · have hfilt : (Finset.Icc a (N + 1)).filter Nat.Prime =
          insert (N + 1) ((Finset.Icc a N).filter Nat.Prime) := by
        rw [hIcc, Finset.filter_insert, if_pos hp]
      rw [hfilt, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem,
        Finset.sum_Ico_succ_top hN, ih]
      have hlogN : Real.log (N : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast (by omega : 1 < N))).ne'
      have hlogN1 : Real.log ((N + 1 : ℕ) : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast (by omega : 1 < N + 1))).ne'
      field_simp
      ring
    · have hfilt : (Finset.Icc a (N + 1)).filter Nat.Prime =
          (Finset.Icc a N).filter Nat.Prime := by
        rw [hIcc, Finset.filter_insert, if_neg hp]
      rw [hfilt, Finset.sum_Ico_succ_top hN, ih]
      ring

private lemma sum_inv_prime_le_of_bound {a N : ℕ} {c : ℝ} (ha : 2 ≤ a) (hN : a ≤ N)
    (hS : ∀ k : ℕ, a ≤ k → k ≤ N →
      (∑ p ∈ (Finset.Icc a k).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) ≤
        Real.log (k : ℝ) + c) :
    (∑ p ∈ (Finset.Icc a N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
      Real.log (Real.log (N : ℝ)) + 1 - Real.log (Real.log (a : ℝ)) + c / Real.log (a : ℝ) := by
  rw [sum_inv_prime_abel ha hN]
  have hlogN : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hterm1 :
      (∑ p ∈ (Finset.Icc a N).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) / Real.log (N : ℝ) ≤
        1 + c / Real.log (N : ℝ) := by
    calc (∑ p ∈ (Finset.Icc a N).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) / Real.log (N : ℝ)
        ≤ (Real.log (N : ℝ) + c) / Real.log (N : ℝ) :=
          div_le_div_of_nonneg_right (hS N hN le_rfl) hlogN.le
      _ = 1 + c / Real.log (N : ℝ) := by
          rw [add_div, div_self hlogN.ne']
  have hterm2 :
      (∑ k ∈ Finset.Ico a N,
        (∑ p ∈ (Finset.Icc a k).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) *
          (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))) ≤
      (Real.log (Real.log (N : ℝ)) - Real.log (Real.log (a : ℝ))) +
        c * (1 / Real.log (a : ℝ) - 1 / Real.log (N : ℝ)) := by
    calc (∑ k ∈ Finset.Ico a N,
            (∑ p ∈ (Finset.Icc a k).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) *
              (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)))
        ≤ ∑ k ∈ Finset.Ico a N,
            ((Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) +
              c * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))) := by
          apply Finset.sum_le_sum
          intro k hk
          rw [Finset.mem_Ico] at hk
          have hlogk : 0 < Real.log (k : ℝ) :=
            Real.log_pos (by exact_mod_cast (by omega : 1 < k))
          have hlogk1 : 0 < Real.log ((k + 1 : ℕ) : ℝ) :=
            Real.log_pos (by exact_mod_cast (by omega : 1 < k + 1))
          have hlog_le : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < k))
              (by exact_mod_cast (by omega : k ≤ k + 1))
          have hdiff_nonneg : 0 ≤ 1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ) :=
            sub_nonneg.mpr (one_div_le_one_div_of_le hlogk hlog_le)
          have hmul : (Real.log (k : ℝ) + c) *
                (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
              (1 - Real.log (k : ℝ) / Real.log ((k + 1 : ℕ) : ℝ)) +
                c * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
            have hx : Real.log (k : ℝ) ≠ 0 := hlogk.ne'
            field_simp
          have hlog_step :
              1 - Real.log (k : ℝ) / Real.log ((k + 1 : ℕ) : ℝ) ≤
                Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)) := by
            have h1 := Real.log_le_sub_one_of_pos (div_pos hlogk hlogk1)
            rw [Real.log_div hlogk.ne' hlogk1.ne'] at h1
            linarith
          calc (∑ p ∈ (Finset.Icc a k).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) *
                  (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))
              ≤ (Real.log (k : ℝ) + c) *
                  (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_right (hS k hk.1 hk.2.le) hdiff_nonneg
            _ = (1 - Real.log (k : ℝ) / Real.log ((k + 1 : ℕ) : ℝ)) +
                  c * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := hmul
            _ ≤ (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) +
                  c * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
                linarith
      _ = (∑ k ∈ Finset.Ico a N,
            (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)))) +
          c * ∑ k ∈ Finset.Ico a N,
            (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (Real.log (Real.log (N : ℝ)) - Real.log (Real.log (a : ℝ))) +
            c * (1 / Real.log (a : ℝ) - 1 / Real.log (N : ℝ)) := by
          rw [sum_Ico_sub (fun k => Real.log (Real.log (k : ℝ))) hN,
              sum_Ico_sub_rev (fun k => 1 / Real.log (k : ℝ)) hN]
  have hcancel : c * (1 / Real.log (a : ℝ) - 1 / Real.log (N : ℝ)) =
      c / Real.log (a : ℝ) - c / Real.log (N : ℝ) := by ring
  linarith

private lemma filter_prime_Iic_six :
    (Finset.Iic 6).filter Nat.Prime = {2, 3, 5} := by
  decide

private lemma filter_prime_Iic_eq_Icc_two (N : ℕ) :
    (Finset.Iic N).filter Nat.Prime = (Finset.Icc 2 N).filter Nat.Prime := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_Icc]
  constructor
  · rintro ⟨hpN, hp⟩
    exact ⟨⟨hp.two_le, hpN⟩, hp⟩
  · rintro ⟨⟨_, hpN⟩, hp⟩
    exact ⟨hpN, hp⟩

private lemma one_le_sum_log_prime_div_prime_six :
    (1 : ℝ) ≤ ∑ p ∈ (Finset.Iic 6).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
  rw [filter_prime_Iic_six]
  have hsum : ∑ p ∈ ({2, 3, 5} : Finset ℕ), Real.log (p : ℝ) / (p : ℝ) =
      Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    push_cast
    ring
  rw [hsum]
  have hlog : 15 * Real.log 2 + 10 * Real.log 3 + 6 * Real.log 5 =
      Real.log ((2 : ℝ) ^ 15 * 3 ^ 10 * 5 ^ 6) := by
    rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    ring
  have h30 : (30 : ℝ) ≤ Real.log ((2 : ℝ) ^ 15 * 3 ^ 10 * 5 ^ 6) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have hexp30 : Real.exp 30 = Real.exp 1 ^ 30 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have he_lt : Real.exp 1 < 11 / 4 := by
      linarith [Real.exp_one_lt_d9]
    have hpow : Real.exp 1 ^ 30 ≤ (11 / 4 : ℝ) ^ 30 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le he_lt.le 30
    rw [hexp30]
    linarith [show (11 / 4 : ℝ) ^ 30 ≤ (2 : ℝ) ^ 15 * 3 ^ 10 * 5 ^ 6 by norm_num]
  linarith

private lemma const_seven_le_zero :
    -Real.log (Real.log 7) + (Real.log 4 - 1) / Real.log 7 ≤ 0 := by
  have hlog4 : Real.log 4 < 3 / 2 := by
    have h16 : Real.log 16 < 3 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have hexp3 : Real.exp 3 = Real.exp 1 ^ 3 := by
        rw [← Real.exp_nat_mul]
        norm_num
      have he_gt : (8 / 3 : ℝ) < Real.exp 1 := by
        linarith [Real.exp_one_gt_d9]
      have hpow : (8 / 3 : ℝ) ^ 3 < Real.exp 1 ^ 3 :=
        pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num)
      rw [hexp3]
      linarith [show (16 : ℝ) < (8 / 3 : ℝ) ^ 3 by norm_num]
    have h4sq : (16 : ℝ) = 4 ^ 2 := by norm_num
    rw [h4sq, Real.log_pow] at h16
    push_cast at h16
    linarith
  have hlog7 : 3 / 2 < Real.log 7 := by
    have h49 : (3 : ℝ) < Real.log 49 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have hexp3 : Real.exp 3 = Real.exp 1 ^ 3 := by
        rw [← Real.exp_nat_mul]
        norm_num
      have he_lt : Real.exp 1 < 3 := by
        linarith [Real.exp_one_lt_d9]
      have hpow : Real.exp 1 ^ 3 < 3 ^ 3 :=
        pow_lt_pow_left₀ he_lt (Real.exp_pos 1).le (by norm_num)
      rw [hexp3]
      linarith [show (3 : ℝ) ^ 3 < 49 by norm_num]
    have h7sq : (49 : ℝ) = 7 ^ 2 := by norm_num
    rw [h7sq, Real.log_pow] at h49
    push_cast at h49
    linarith
  have hloglog7 : 1 / 3 < Real.log (Real.log 7) := by
    have h1 : Real.log (3 / 2 : ℝ) < Real.log (Real.log 7) :=
      Real.log_lt_log (by norm_num) hlog7
    have h2 : (1 : ℝ) < Real.log ((3 / 2 : ℝ) ^ 3) := by
      rw [Real.lt_log_iff_exp_lt (by positivity)]
      linarith [Real.exp_one_lt_d9]
    rw [Real.log_pow] at h2
    push_cast at h2
    linarith
  have hfrac : (Real.log 4 - 1) / Real.log 7 < 1 / 3 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  linarith

private lemma const_two_le_four :
    1 - Real.log (Real.log 2) + Real.log 4 / Real.log 2 ≤ 4 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hratio : Real.log 4 / Real.log 2 = 2 := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.log_pow]
    push_cast
    have hne : Real.log 2 ≠ 0 := hlog2_pos.ne'
    field_simp
  have hloglog2 : -1 < Real.log (Real.log 2) := by
    rw [Real.lt_log_iff_exp_lt hlog2_pos]
    have hexp_neg : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg]
      have he_gt : (2 : ℝ) < Real.exp 1 := by
        linarith [Real.exp_one_gt_d9]
      rw [one_div]
      exact inv_strictAnti₀ (by norm_num) he_gt
    have hhalf_lt : (1 / 2 : ℝ) < Real.log 2 := by
      have h1 : (1 : ℝ) < Real.log (2 ^ 2) := by
        rw [Real.lt_log_iff_exp_lt (by norm_num)]
        linarith [Real.exp_one_lt_d9]
      rw [Real.log_pow] at h1
      push_cast at h1
      linarith
    linarith
  linarith

theorem sum_inv_prime_explicit :
    (∀ w : ℝ, 7 ≤ w →
      (∑ p ∈ (Finset.Icc 7 (Nat.floor w)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
        Real.log (Real.log (w + 10)) + 1) ∧
    (∀ U : ℝ, 2 ≤ U →
      (∑ p ∈ (Finset.Iic (Nat.floor U)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
        Real.log (Real.log U) + 4) := by
  constructor
  · intro w hw
    set N := Nat.floor w
    have h7N : 7 ≤ N := Nat.le_floor (by norm_num; linarith)
    have hNw : (N : ℝ) ≤ w := Nat.floor_le (by linarith)
    have hS7 : ∀ k : ℕ, 7 ≤ k → k ≤ N →
        (∑ p ∈ (Finset.Icc 7 k).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) ≤
          Real.log (k : ℝ) + (Real.log 4 - 1) := by
      intro k hk _
      have hdisj : Disjoint ((Finset.Iic 6).filter Nat.Prime)
          ((Finset.Icc 7 k).filter Nat.Prime) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_Icc] at hp1 hp2
        omega
      have hunion : (Finset.Iic k).filter Nat.Prime =
          (Finset.Iic 6).filter Nat.Prime ∪ (Finset.Icc 7 k).filter Nat.Prime := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_union, Finset.mem_Icc]
        constructor
        · rintro ⟨hpk, hp⟩
          by_cases h6 : p ≤ 6
          · exact Or.inl ⟨h6, hp⟩
          · exact Or.inr ⟨⟨by omega, hpk⟩, hp⟩
        · rintro (⟨h6, hp⟩ | ⟨⟨_, hpk⟩, hp⟩)
          · exact ⟨by omega, hp⟩
          · exact ⟨hpk, hp⟩
      have hcheb := (sum_log_prime_div_prime_le (k : ℝ) (by exact_mod_cast (by omega : 2 ≤ k))).1
      rw [Nat.floor_natCast, hunion, Finset.sum_union hdisj] at hcheb
      linarith [one_le_sum_log_prime_div_prime_six]
    have hmain := sum_inv_prime_le_of_bound (by norm_num : 2 ≤ 7) h7N hS7
    have hlogN : 0 < Real.log (N : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hlog_mono : Real.log (Real.log (N : ℝ)) ≤ Real.log (Real.log (w + 10)) :=
      Real.log_le_log hlogN (Real.log_le_log (by exact_mod_cast (by omega : 0 < N)) (by linarith))
    have h7cast : ((7 : ℕ) : ℝ) = 7 := by norm_num
    rw [h7cast] at hmain
    linarith [const_seven_le_zero]
  · intro U hU
    set N := Nat.floor U
    have h2N : 2 ≤ N := Nat.le_floor (by norm_num; linarith)
    have hNU : (N : ℝ) ≤ U := Nat.floor_le (by linarith)
    rw [filter_prime_Iic_eq_Icc_two]
    have hS2 : ∀ k : ℕ, 2 ≤ k → k ≤ N →
        (∑ p ∈ (Finset.Icc 2 k).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) ≤
          Real.log (k : ℝ) + Real.log 4 := by
      intro k hk _
      have hcheb := (sum_log_prime_div_prime_le (k : ℝ) (by exact_mod_cast hk)).1
      rw [Nat.floor_natCast, filter_prime_Iic_eq_Icc_two] at hcheb
      exact hcheb
    have hmain := sum_inv_prime_le_of_bound le_rfl h2N hS2
    have hlogN : 0 < Real.log (N : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hlog_mono : Real.log (Real.log (N : ℝ)) ≤ Real.log (Real.log U) :=
      Real.log_le_log hlogN (Real.log_le_log (by exact_mod_cast (by omega : 0 < N)) hNU)
    have h2cast : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [h2cast] at hmain
    linarith [const_two_le_four]

end Cl3SecondMoment
end
