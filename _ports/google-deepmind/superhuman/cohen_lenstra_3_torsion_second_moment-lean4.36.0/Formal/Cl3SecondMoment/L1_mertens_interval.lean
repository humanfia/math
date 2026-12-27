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
import Formal.Cl3SecondMoment.L1_mertens_first_lower
import Formal.Cl3SecondMoment.D_arith_funcs

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private def primeLogSum (n : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Iic n).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)

private lemma primeLogSum_succ_sub (n : ℕ) :
    primeLogSum (n + 1) - primeLogSum n =
      if Nat.Prime (n + 1) then Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) else 0 := by
  unfold primeLogSum
  by_cases hp : Nat.Prime (n + 1)
  · have hset : (Finset.Iic (n + 1)).filter Nat.Prime =
        insert (n + 1) ((Finset.Iic n).filter Nat.Prime) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_insert]
      constructor
      · intro ⟨hle, hpp⟩
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨Nat.lt_succ_iff.mp hlt, hpp⟩
      · rintro (rfl | ⟨hle, hpp⟩)
        · exact ⟨le_rfl, hp⟩
        · exact ⟨Nat.le_succ_of_le hle, hpp⟩
    have hnotmem : n + 1 ∉ (Finset.Iic n).filter Nat.Prime := by simp
    rw [hset, Finset.sum_insert hnotmem, if_pos hp]
    ring
  · have hset : (Finset.Iic (n + 1)).filter Nat.Prime = (Finset.Iic n).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_Iic]
      constructor
      · intro ⟨hle, hpp⟩
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact absurd hpp hp
        · exact ⟨Nat.lt_succ_iff.mp hlt, hpp⟩
      · intro ⟨hle, hpp⟩
        exact ⟨Nat.le_succ_of_le hle, hpp⟩
    rw [hset, if_neg hp, sub_self]

private lemma sum_Ico_sub_succ (f : ℕ → ℝ) {m n : ℕ} (h : m ≤ n) :
    ∑ k ∈ Finset.Ico m n, (f (k + 1) - f k) = f n - f m := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    have hIco : Finset.Ico m (n + 1) = insert n (Finset.Ico m n) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnm : n ∉ Finset.Ico m n := by simp
    rw [hIco, Finset.sum_insert hnm, ih]
    ring

private lemma sum_Ico_sub_self_succ (f : ℕ → ℝ) {m n : ℕ} (h : m ≤ n) :
    ∑ k ∈ Finset.Ico m n, (f k - f (k + 1)) = f m - f n := by
  have h1 := sum_Ico_sub_succ f h
  have h2 : ∑ k ∈ Finset.Ico m n, (f k - f (k + 1)) =
      -(∑ k ∈ Finset.Ico m n, (f (k + 1) - f k)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  linarith

private lemma sum_inv_prime_Ioc_abel {M N : ℕ} (hM : 2 ≤ M) (hMN : M ≤ N) :
    ∑ p ∈ (Finset.Ioc M N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
      primeLogSum N / Real.log (N : ℝ) - primeLogSum M / Real.log (M : ℝ) +
        ∑ k ∈ Finset.Ico M N,
          primeLogSum k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
  induction N, hMN using Nat.le_induction with
  | base => simp
  | succ n hMn ih =>
    have hn1_gt : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 < n + 1)
    have hlog_n1_pos : 0 < Real.log ((n + 1 : ℕ) : ℝ) := Real.log_pos hn1_gt
    have hstep :
        ∑ p ∈ (Finset.Ioc M (n + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
          (∑ p ∈ (Finset.Ioc M n).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) +
            (primeLogSum (n + 1) - primeLogSum n) / Real.log ((n + 1 : ℕ) : ℝ) := by
      rw [primeLogSum_succ_sub n]
      by_cases hp : Nat.Prime (n + 1)
      · have hset : (Finset.Ioc M (n + 1)).filter Nat.Prime =
            insert (n + 1) ((Finset.Ioc M n).filter Nat.Prime) := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_insert]
          constructor
          · intro ⟨⟨hMp, hpn1⟩, hpp⟩
            rcases eq_or_lt_of_le hpn1 with rfl | hlt
            · exact Or.inl rfl
            · exact Or.inr ⟨⟨hMp, Nat.lt_succ_iff.mp hlt⟩, hpp⟩
          · rintro (rfl | ⟨⟨hMp, hpn⟩, hpp⟩)
            · exact ⟨⟨by omega, le_rfl⟩, hp⟩
            · exact ⟨⟨hMp, Nat.le_succ_of_le hpn⟩, hpp⟩
        have hnotmem : n + 1 ∉ (Finset.Ioc M n).filter Nat.Prime := by simp
        rw [hset, Finset.sum_insert hnotmem, if_pos hp]
        have hdiv : Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) /
            Real.log ((n + 1 : ℕ) : ℝ) = (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
          have hne : Real.log ((n + 1 : ℕ) : ℝ) ≠ 0 := hlog_n1_pos.ne'
          field_simp [hne]
        rw [hdiv]
        ring
      · have hset : (Finset.Ioc M (n + 1)).filter Nat.Prime =
            (Finset.Ioc M n).filter Nat.Prime := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_Ioc]
          constructor
          · intro ⟨⟨hMp, hpn1⟩, hpp⟩
            rcases eq_or_lt_of_le hpn1 with rfl | hlt
            · exact absurd hpp hp
            · exact ⟨⟨hMp, Nat.lt_succ_iff.mp hlt⟩, hpp⟩
          · intro ⟨⟨hMp, hpn⟩, hpp⟩
            exact ⟨⟨hMp, Nat.le_succ_of_le hpn⟩, hpp⟩
        rw [hset, if_neg hp, zero_div, add_zero]
    have hIco : Finset.Ico M (n + 1) = insert n (Finset.Ico M n) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnm : n ∉ Finset.Ico M n := by simp
    rw [hstep, ih, hIco, Finset.sum_insert hnm]
    ring

theorem sum_inv_prime_interval_le :
    ∃ C : ℝ, 0 < C ∧ ∀ y z : ℝ, 2 ≤ y → y ≤ z →
      ∑ p ∈ (Finset.Icc (Nat.ceil y) (Nat.floor z)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
        Real.log (Real.log z / Real.log y) + C := by
  obtain ⟨C1, hC1_pos, hC1⟩ := sum_log_prime_div_prime_ge
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog4_pos : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
  refine ⟨1 / 2 + (C1 + Real.log 4) / Real.log 2 + Real.log 2, by positivity, ?_⟩
  intro y z hy hyz
  set M : ℕ := Nat.floor y
  set N : ℕ := Nat.floor z
  have hM2 : 2 ≤ M := Nat.le_floor (by push_cast; exact hy)
  have hMN : M ≤ N := Nat.floor_mono hyz
  have hN2 : 2 ≤ N := le_trans hM2 hMN
  have hM_le_y : (M : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hy_lt : y < (M : ℝ) + 1 := Nat.lt_floor_add_one y
  have hN_le_z : (N : ℝ) ≤ z := Nat.floor_le (by linarith)
  have hT_le : ∀ k : ℕ, 2 ≤ k → primeLogSum k ≤ Real.log (k : ℝ) + Real.log 4 := by
    intro k hk
    have h := (sum_log_prime_div_prime_le (k : ℝ) (by exact_mod_cast hk)).1
    rwa [Nat.floor_natCast] at h
  have hT_ge : ∀ k : ℕ, 2 ≤ k → Real.log (k : ℝ) - C1 ≤ primeLogSum k := by
    intro k hk
    have h := hC1 (k : ℝ) (by exact_mod_cast hk)
    rwa [Nat.floor_natCast] at h
  have hsep :
      ∑ p ∈ (Finset.Icc (Nat.ceil y) N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
        1 / 2 + ∑ p ∈ (Finset.Ioc M N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    have hsub : (Finset.Icc (Nat.ceil y) N).filter Nat.Prime ⊆
        insert M ((Finset.Ioc M N).filter Nat.Prime) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp
      rcases hp with ⟨⟨hceil_le, hp_le⟩, hprime⟩
      have hMp_real : (M : ℝ) ≤ (p : ℝ) := by
        have h1 : y ≤ (Nat.ceil y : ℝ) := Nat.le_ceil y
        have h2 : (Nat.ceil y : ℝ) ≤ (p : ℝ) := by exact_mod_cast hceil_le
        linarith
      have hMp : M ≤ p := by exact_mod_cast hMp_real
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Ioc]
      rcases eq_or_lt_of_le hMp with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨hlt, hp_le⟩, hprime⟩
    have hsum_le :
        ∑ p ∈ (Finset.Icc (Nat.ceil y) N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
          ∑ p ∈ insert M ((Finset.Ioc M N).filter Nat.Prime), (1 : ℝ) / (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have hM_notmem : M ∉ (Finset.Ioc M N).filter Nat.Prime := by simp
    rw [Finset.sum_insert hM_notmem] at hsum_le
    have hM_inv : (1 : ℝ) / (M : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hM2)
    linarith
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have habel := sum_inv_prime_Ioc_abel hM2 hMN
  have hterm_le :
      ∑ k ∈ Finset.Ico M N,
          primeLogSum k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
        ∑ k ∈ Finset.Ico M N,
          ((Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) +
            Real.log 4 * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))) := by
    refine Finset.sum_le_sum fun k hk => ?_
    simp only [Finset.mem_Ico] at hk
    have hk2 : 2 ≤ k := le_trans hM2 hk.1
    have hlogk_pos : 0 < Real.log (k : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    have hlogk1_pos : 0 < Real.log ((k + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < k + 1))
    have hlogk_le : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < k)) (by exact_mod_cast Nat.le_succ k)
    have hdiff_nonneg : 0 ≤ 1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ) :=
      sub_nonneg.mpr (one_div_le_one_div_of_le hlogk_pos hlogk_le)
    have h1 : primeLogSum k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
        (Real.log (k : ℝ) + Real.log 4) *
          (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right (hT_le k hk2) hdiff_nonneg
    have h2 : Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
        1 - Real.log (k : ℝ) / Real.log ((k + 1 : ℕ) : ℝ) := by
      have hne : Real.log (k : ℝ) ≠ 0 := hlogk_pos.ne'
      field_simp [hne]
    have h3 : 1 - Real.log (k : ℝ) / Real.log ((k + 1 : ℕ) : ℝ) ≤
        Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)) := by
      have hlog_ineq := Real.log_le_sub_one_of_pos (div_pos hlogk_pos hlogk1_pos)
      rw [Real.log_div hlogk_pos.ne' hlogk1_pos.ne'] at hlog_ineq
      linarith
    have hsplit : (Real.log (k : ℝ) + Real.log 4) *
        (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
        Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) +
          Real.log 4 * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by ring
    linarith
  have htelesc :
      ∑ k ∈ Finset.Ico M N,
          ((Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) +
            Real.log 4 * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))) =
        (Real.log (Real.log (N : ℝ)) - Real.log (Real.log (M : ℝ))) +
          Real.log 4 * (1 / Real.log (M : ℝ) - 1 / Real.log (N : ℝ)) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_Ico_sub_succ (fun k : ℕ => Real.log (Real.log (k : ℝ))) hMN,
      sum_Ico_sub_self_succ (fun k : ℕ => 1 / Real.log (k : ℝ)) hMN]
  have hTN_div : primeLogSum N / Real.log (N : ℝ) ≤ 1 + Real.log 4 / Real.log (N : ℝ) := by
    have h1 := div_le_div_of_nonneg_right (hT_le N hN2) hlogN_pos.le
    have h2 : (Real.log (N : ℝ) + Real.log 4) / Real.log (N : ℝ) =
        1 + Real.log 4 / Real.log (N : ℝ) := by
      have hne : Real.log (N : ℝ) ≠ 0 := hlogN_pos.ne'
      field_simp [hne]
    linarith
  have hTM_div : 1 - C1 / Real.log (M : ℝ) ≤ primeLogSum M / Real.log (M : ℝ) := by
    have h1 := div_le_div_of_nonneg_right (hT_ge M hM2) hlogM_pos.le
    have h2 : (Real.log (M : ℝ) - C1) / Real.log (M : ℝ) =
        1 - C1 / Real.log (M : ℝ) := by
      have hne : Real.log (M : ℝ) ≠ 0 := hlogM_pos.ne'
      field_simp [hne]
    linarith
  have hIoc_bound :
      ∑ p ∈ (Finset.Ioc M N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
        Real.log (Real.log (N : ℝ)) - Real.log (Real.log (M : ℝ)) +
          (C1 + Real.log 4) / Real.log (M : ℝ) := by
    have halg :
        (1 + Real.log 4 / Real.log (N : ℝ)) - (1 - C1 / Real.log (M : ℝ)) +
          ((Real.log (Real.log (N : ℝ)) - Real.log (Real.log (M : ℝ))) +
            Real.log 4 * (1 / Real.log (M : ℝ) - 1 / Real.log (N : ℝ))) =
        Real.log (Real.log (N : ℝ)) - Real.log (Real.log (M : ℝ)) +
          (C1 + Real.log 4) / Real.log (M : ℝ) := by ring
    linarith
  have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith)
  have hlogz_pos : 0 < Real.log z := Real.log_pos (by linarith)
  have hlog_logN_le : Real.log (Real.log (N : ℝ)) ≤ Real.log (Real.log z) :=
    Real.log_le_log hlogN_pos (Real.log_le_log (by exact_mod_cast (by omega : 0 < N)) hN_le_z)
  have hlog_logy_le : Real.log (Real.log y) ≤ Real.log (Real.log (M : ℝ)) + Real.log 2 := by
    have hM2_real : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
    have hy_le_sq : y ≤ (M : ℝ) ^ 2 := by nlinarith
    have hlogy_le : Real.log y ≤ 2 * Real.log (M : ℝ) := by
      have h1 : Real.log y ≤ Real.log ((M : ℝ) ^ 2) :=
        Real.log_le_log (by linarith) hy_le_sq
      rw [Real.log_pow] at h1
      push_cast at h1
      exact h1
    have h2 : Real.log (Real.log y) ≤ Real.log (2 * Real.log (M : ℝ)) :=
      Real.log_le_log hlogy_pos hlogy_le
    rw [Real.log_mul (by norm_num) hlogM_pos.ne'] at h2
    linarith
  have hconst_le : (C1 + Real.log 4) / Real.log (M : ℝ) ≤ (C1 + Real.log 4) / Real.log 2 := by
    have hlog2_le : Real.log (2 : ℝ) ≤ Real.log (M : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hM2)
    exact div_le_div_of_nonneg_left (by positivity) hlog2_pos hlog2_le
  have hlog_div : Real.log (Real.log z / Real.log y) =
      Real.log (Real.log z) - Real.log (Real.log y) :=
    Real.log_div hlogz_pos.ne' hlogy_pos.ne'
  linarith

end Cl3SecondMoment
end
