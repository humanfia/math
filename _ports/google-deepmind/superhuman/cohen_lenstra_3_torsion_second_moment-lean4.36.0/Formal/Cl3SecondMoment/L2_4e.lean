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
import Formal.Cl3SecondMoment.D_cubic_char
import Formal.Cl3SecondMoment.L1_mertens_explicit
import Formal.Cl3SecondMoment.L1_stirling_even
import Formal.Cl3SecondMoment.L2_4a
import Formal.Cl3SecondMoment.L2_4c
import Formal.Cl3SecondMoment.D_arith_funcs

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

/-- Monotonicity of a finite product of nonnegative real numbers: if `0 ≤ f p ≤ g p`
pointwise on `s`, then `∏ p ∈ s, f p ≤ ∏ p ∈ s, g p`. -/
private lemma prod_le_prod_of_le_aux (f g : ℕ → ℝ) :
    ∀ s : Finset ℕ, (∀ p ∈ s, 0 ≤ f p) → (∀ p ∈ s, f p ≤ g p) →
      ∏ p ∈ s, f p ≤ ∏ p ∈ s, g p := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _ _
    simp
  | insert a s ha ih =>
    intro h0 hle
    have h0a : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have h0s : ∀ p ∈ s, 0 ≤ f p := fun p hp => h0 p (Finset.mem_insert_of_mem hp)
    have hles : ∀ p ∈ s, f p ≤ g p := fun p hp => hle p (Finset.mem_insert_of_mem hp)
    have hgs : 0 ≤ ∏ p ∈ s, g p :=
      Finset.prod_nonneg (fun p hp => le_trans (h0s p hp) (hles p hp))
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    calc f a * ∏ p ∈ s, f p ≤ f a * ∏ p ∈ s, g p :=
          mul_le_mul_of_nonneg_left (ih h0s hles) h0a
      _ ≤ g a * ∏ p ∈ s, g p :=
          mul_le_mul_of_nonneg_right (hle a (Finset.mem_insert_self a s)) hgs

private lemma exp_sub_le_one_add_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x - x ≤ 1 + 3 / 4 * x ^ 2 := by
  have h := Real.exp_bound (x := x) (n := 2) (by rwa [abs_of_nonneg hx0]) (by norm_num)
  rw [Finset.sum_range_succ, Finset.sum_range_one, abs_of_nonneg hx0] at h
  norm_num [Nat.factorial] at h
  linarith [(abs_le.mp h).2]

private lemma sum_inv_sq_Ioc_le_sub (N M : ℕ) (hN : 1 ≤ N) (hNM : N ≤ M) :
    ∑ n ∈ Finset.Ioc N M, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 1 / (N : ℝ) - 1 / (M : ℝ) := by
  induction M, hNM using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    have hIoc : Finset.Ioc N (m + 1) = insert (m + 1) (Finset.Ioc N m) := by
      ext x
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have hnotmem : m + 1 ∉ Finset.Ioc N m := by
      simp
    rw [hIoc, Finset.sum_insert hnotmem]
    have hmpos : (0 : ℝ) < (m : ℝ) := by
      exact_mod_cast (show 0 < m by omega)
    have hm1pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    have hstep : (1 : ℝ) / (((m + 1 : ℕ) : ℝ) ^ 2) ≤
        1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
      push_cast
      rw [div_sub_div _ _ (ne_of_gt hmpos) (ne_of_gt hm1pos)]
      have hnum : (1 : ℝ) * ((m : ℝ) + 1) - (m : ℝ) * 1 = 1 := by ring
      rw [hnum]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    linarith

private lemma sum_inv_sq_Ioc_le (N M : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Ioc N M, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 1 / (N : ℝ) := by
  by_cases hNM : N ≤ M
  · have h := sum_inv_sq_Ioc_le_sub N M hN hNM
    have hM : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
    linarith
  · have hemp : Finset.Ioc N M = ∅ := by
      ext x
      simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]
      omega
    rw [hemp, Finset.sum_empty]
    positivity

private lemma log_log_linear_lt {k : ℕ} (hk : 20 ≤ k) :
    Real.log (Real.log (4 * (k : ℝ) + 10)) + 3 < (k : ℝ) / 4 := by
  have he : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he2 : (5 : ℝ) < Real.exp 2 := by
    have h1 : (5 : ℝ) < (2.718 : ℝ) ^ 2 := by norm_num
    have h2 : (2.718 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := by gcongr
    have h3 : (Real.exp 1) ^ 2 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    linarith
  have he5 : (148 : ℝ) < Real.exp 5 := by
    have h1 : (148 : ℝ) < (2.718 : ℝ) ^ 5 := by norm_num
    have h2 : (2.718 : ℝ) ^ 5 < (Real.exp 1) ^ 5 := by gcongr
    have h3 : (Real.exp 1) ^ 5 = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
    linarith
  have hkR : (20 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  set y : ℝ := (k : ℝ) / 4 - 3
  have hy2 : 0 ≤ y - 2 := by
    dsimp [y]
    linarith
  have hexp_y : 5 + 5 / 4 * ((k : ℝ) - 20) < Real.exp y := by
    have hsplit : Real.exp y = Real.exp 2 * Real.exp (y - 2) := by
      rw [← Real.exp_add]
      ring_nf
    have hlin : 1 + (y - 2) ≤ Real.exp (y - 2) := by
      linarith [Real.add_one_le_exp (y - 2)]
    have hpos : 0 < 1 + (y - 2) := by linarith
    have hmul : 5 * (1 + (y - 2)) < Real.exp 2 * Real.exp (y - 2) := by
      nlinarith [Real.exp_pos (y - 2)]
    rw [hsplit]
    have hEq : 5 * (1 + (y - 2)) = 5 + 5 / 4 * ((k : ℝ) - 20) := by
      dsimp [y]
      ring
    linarith
  have hexp_exp_y : 4 * (k : ℝ) + 10 < Real.exp (Real.exp y) := by
    have hmono : Real.exp (5 + 5 / 4 * ((k : ℝ) - 20)) < Real.exp (Real.exp y) :=
      Real.exp_lt_exp.mpr hexp_y
    rw [Real.exp_add] at hmono
    have hlin : 1 + 5 / 4 * ((k : ℝ) - 20) ≤ Real.exp (5 / 4 * ((k : ℝ) - 20)) := by
      linarith [Real.add_one_le_exp (5 / 4 * ((k : ℝ) - 20))]
    have hpos : 0 < 1 + 5 / 4 * ((k : ℝ) - 20) := by linarith
    have hmul : 148 * (1 + 5 / 4 * ((k : ℝ) - 20)) <
        Real.exp 5 * Real.exp (5 / 4 * ((k : ℝ) - 20)) := by
      nlinarith [Real.exp_pos (5 / 4 * ((k : ℝ) - 20))]
    have hlin2 : 4 * (k : ℝ) + 10 ≤ 148 * (1 + 5 / 4 * ((k : ℝ) - 20)) := by linarith
    linarith
  have h1 : Real.log (4 * (k : ℝ) + 10) < Real.exp y := by
    have h := Real.log_lt_log (by linarith) hexp_exp_y
    rwa [Real.log_exp] at h
  have hlog_pos : 0 < Real.log (4 * (k : ℝ) + 10) := Real.log_pos (by linarith)
  have h2 : Real.log (Real.log (4 * (k : ℝ) + 10)) < y := by
    have h := Real.log_lt_log hlog_pos h1
    rwa [Real.log_exp] at h
  dsimp [y] at h2
  linarith

private lemma euler_prod_bound (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime ∧ 7 ≤ p)
    (k : ℕ) (hk : 20 ≤ k) :
    let Lk : ℝ := Real.log (Real.log (4 * (k : ℝ) + 10)) + 3
    let t : ℝ := (k : ℝ) / Lk
    0 < t ∧ 2 * Lk / (k : ℝ) < 1 / 2 ∧
      ((2 * k).factorial : ℝ) * (t ^ (2 * k))⁻¹ *
        (∏ p ∈ Q, (Real.exp (2 * t / (p : ℝ)) - 2 * t / (p : ℝ))) ≤
        4 * Real.sqrt (k : ℝ) * (2 * Lk) ^ (2 * k) := by
  intro Lk t
  have hkR : (20 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hLk_lt : Lk < (k : ℝ) / 4 := log_log_linear_lt hk
  have hLk_gt3 : 3 < Lk := by
    have he3 : Real.exp 3 < 4 * (k : ℝ) + 10 := by
      have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h2 : (Real.exp 1) ^ 3 < (2.72 : ℝ) ^ 3 := by gcongr
      have h3 : (Real.exp 1) ^ 3 = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
      have h4 : (2.72 : ℝ) ^ 3 < 90 := by norm_num
      linarith
    have hlog1 : 3 < Real.log (4 * (k : ℝ) + 10) := by
      have h := Real.log_lt_log (Real.exp_pos 3) he3
      rwa [Real.log_exp] at h
    have hlog2 : 0 < Real.log (Real.log (4 * (k : ℝ) + 10)) := Real.log_pos (by linarith)
    dsimp [Lk]
    linarith
  have hLk_pos : 0 < Lk := by linarith
  have ht_pos : 0 < t := div_pos hkpos hLk_pos
  have h2Lk : 2 * Lk / (k : ℝ) < 1 / 2 := by
    rw [div_lt_div_iff₀ hkpos (by norm_num)]
    linarith
  refine ⟨ht_pos, h2Lk, ?_⟩
  have ht_gt4 : 4 < t := by
    dsimp [t]
    rw [lt_div_iff₀ hLk_pos]
    linarith
  have ht_lt_k : t < (k : ℝ) := by
    dsimp [t]
    rw [div_lt_iff₀ hLk_pos]
    nlinarith
  have h4t_ge7 : 7 ≤ 4 * t := by linarith
  have hterm_nonneg : ∀ p ∈ Q, 0 ≤ Real.exp (2 * t / (p : ℝ)) - 2 * t / (p : ℝ) := by
    intro p _
    linarith [Real.add_one_le_exp (2 * t / (p : ℝ))]
  let Qle : Finset ℕ := Q.filter (fun p : ℕ => (p : ℝ) ≤ 4 * t)
  let Qgt : Finset ℕ := Q.filter (fun p : ℕ => ¬ (p : ℝ) ≤ 4 * t)
  have hprod_split :
      (∏ p ∈ Q, (Real.exp (2 * t / (p : ℝ)) - 2 * t / (p : ℝ))) =
        (∏ p ∈ Qle, (Real.exp (2 * t / (p : ℝ)) - 2 * t / (p : ℝ))) *
          (∏ p ∈ Qgt, (Real.exp (2 * t / (p : ℝ)) - 2 * t / (p : ℝ))) :=
    (Finset.prod_filter_mul_prod_filter_not Q (fun p : ℕ => (p : ℝ) ≤ 4 * t) _).symm
  have hprod_le :
      (∏ p ∈ Qle, (Real.exp (2 * t / (p : ℝ)) - 2 * t / (p : ℝ))) ≤
        Real.exp (2 * t * (Lk - 2)) := by
    have h1 : (∏ p ∈ Qle, (Real.exp (2 * t / (p : ℝ)) - 2 * t / (p : ℝ))) ≤
        ∏ p ∈ Qle, Real.exp (2 * t / (p : ℝ)) := by
      apply prod_le_prod_of_le_aux
      · intro p hp
        exact hterm_nonneg p (Finset.mem_filter.mp hp).1
      · intro p hp
        have hp_pos : (0 : ℝ) < (p : ℝ) := by
          have := (hQ p (Finset.mem_filter.mp hp).1).2
          exact_mod_cast (show 0 < p by omega)
        have hdiv : 0 ≤ 2 * t / (p : ℝ) := by positivity
        linarith
    rw [← Real.exp_sum] at h1
    refine le_trans h1 (Real.exp_le_exp.mpr ?_)
    have hsum_eq : ∑ p ∈ Qle, 2 * t / (p : ℝ) = 2 * t * ∑ p ∈ Qle, (1 : ℝ) / (p : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      ring
    rw [hsum_eq]
    have hsub : Qle ⊆ (Finset.Icc 7 ⌊4 * t⌋₊).filter Nat.Prime := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpQ, hple⟩
      rcases hQ p hpQ with ⟨hp_prime, hp7⟩
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hp7, Nat.le_floor hple⟩, hp_prime⟩
    have hsum_le1 : ∑ p ∈ Qle, (1 : ℝ) / (p : ℝ) ≤
        ∑ p ∈ (Finset.Icc 7 ⌊4 * t⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)
    have hsum_le2 := sum_inv_prime_explicit.1 (4 * t) h4t_ge7
    have hlog_mono : Real.log (Real.log (4 * t + 10)) ≤ Real.log (Real.log (4 * (k : ℝ) + 10)) := by
      have hlt1 : 1 < 4 * t + 10 := by linarith
      have hlogpos : 0 < Real.log (4 * t + 10) := Real.log_pos hlt1
      exact Real.log_le_log hlogpos (Real.log_le_log (by linarith) (by linarith))
    have hsum_le3 : ∑ p ∈ Qle, (1 : ℝ) / (p : ℝ) ≤ Lk - 2 := by
      dsimp [Lk]
      linarith
    nlinarith
  have hprod_gt :
      (∏ p ∈ Qgt, (Real.exp (2 * t / (p : ℝ)) - 2 * t / (p : ℝ))) ≤ Real.exp (4 * t) := by
    have h1 : (∏ p ∈ Qgt, (Real.exp (2 * t / (p : ℝ)) - 2 * t / (p : ℝ))) ≤
        ∏ p ∈ Qgt, Real.exp (3 * t ^ 2 / (p : ℝ) ^ 2) := by
      apply prod_le_prod_of_le_aux
      · intro p hp
        exact hterm_nonneg p (Finset.mem_filter.mp hp).1
      · intro p hp
        have hpgt : 4 * t < (p : ℝ) := lt_of_not_ge (Finset.mem_filter.mp hp).2
        have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
        have hx0 : 0 ≤ 2 * t / (p : ℝ) := by positivity
        have hx1 : 2 * t / (p : ℝ) ≤ 1 := by
          rw [div_le_one hp_pos]
          linarith
        have hbound := exp_sub_le_one_add_sq hx0 hx1
        have hsq : 1 + 3 / 4 * (2 * t / (p : ℝ)) ^ 2 = 1 + 3 * t ^ 2 / (p : ℝ) ^ 2 := by
          ring
        rw [hsq] at hbound
        exact le_trans hbound (by linarith [Real.add_one_le_exp (3 * t ^ 2 / (p : ℝ) ^ 2)])
    rw [← Real.exp_sum] at h1
    refine le_trans h1 (Real.exp_le_exp.mpr ?_)
    have hsum_eq : ∑ p ∈ Qgt, 3 * t ^ 2 / (p : ℝ) ^ 2 =
        3 * t ^ 2 * ∑ p ∈ Qgt, (1 : ℝ) / ((p : ℝ) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      ring
    rw [hsum_eq]
    set N : ℕ := ⌊4 * t⌋₊
    set M : ℕ := max N (Q.sup id)
    have hN_ge1 : 1 ≤ N := by
      exact Nat.le_floor (by norm_num; linarith)
    have hsub : Qgt ⊆ Finset.Ioc N M := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpQ, hpgt⟩
      have hpgt' : 4 * t < (p : ℝ) := lt_of_not_ge hpgt
      rw [Finset.mem_Ioc]
      refine ⟨(Nat.floor_lt (by linarith)).mpr hpgt', ?_⟩
      exact le_trans (Finset.le_sup (f := id) hpQ) (le_max_right N _)
    have hsum_le1 : ∑ p ∈ Qgt, (1 : ℝ) / ((p : ℝ) ^ 2) ≤
        ∑ n ∈ Finset.Ioc N M, (1 : ℝ) / ((n : ℝ) ^ 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have hsum_le2 := sum_inv_sq_Ioc_le N M hN_ge1
    have hN_gt : 3 * t < (N : ℝ) := by
      have hfl := Nat.lt_floor_add_one (4 * t)
      linarith
    have hinv_le : (1 : ℝ) / (N : ℝ) ≤ 1 / (3 * t) :=
      one_div_le_one_div_of_le (by positivity) (le_of_lt hN_gt)
    have hsum_le3 : ∑ p ∈ Qgt, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 / (3 * t) :=
      le_trans hsum_le1 (le_trans hsum_le2 hinv_le)
    have hmul : 3 * t ^ 2 * (1 / (3 * t)) = t := by
      field_simp
    calc
      3 * t ^ 2 * ∑ p ∈ Qgt, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 3 * t ^ 2 * (1 / (3 * t)) := by
        gcongr
      _ = t := hmul
      _ ≤ 4 * t := by linarith
  have hprod_le_exp :
      (∏ p ∈ Q, (Real.exp (2 * t / (p : ℝ)) - 2 * t / (p : ℝ))) ≤ Real.exp (2 * (k : ℝ)) := by
    rw [hprod_split]
    have hgt_nonneg : 0 ≤ ∏ p ∈ Qgt, (Real.exp (2 * t / (p : ℝ)) - 2 * t / (p : ℝ)) :=
      Finset.prod_nonneg (fun p hp => hterm_nonneg p (Finset.mem_filter.mp hp).1)
    calc
      (∏ p ∈ Qle, (Real.exp (2 * t / (p : ℝ)) - 2 * t / (p : ℝ))) *
          (∏ p ∈ Qgt, (Real.exp (2 * t / (p : ℝ)) - 2 * t / (p : ℝ)))
          ≤ Real.exp (2 * t * (Lk - 2)) * Real.exp (4 * t) :=
        mul_le_mul hprod_le hprod_gt hgt_nonneg (le_of_lt (Real.exp_pos _))
      _ = Real.exp (2 * t * Lk) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ = Real.exp (2 * (k : ℝ)) := by
        congr 1
        dsimp [t]
        field_simp
  have hstirling := factorial_two_mul_le k (by omega)
  have hpow_nonneg : 0 ≤ (t ^ (2 * k))⁻¹ := by positivity
  have hprod_nonneg : 0 ≤ ∏ p ∈ Q, (Real.exp (2 * t / (p : ℝ)) - 2 * t / (p : ℝ)) :=
    Finset.prod_nonneg hterm_nonneg
  have hstep1 :
      ((2 * k).factorial : ℝ) * (t ^ (2 * k))⁻¹ *
        (∏ p ∈ Q, (Real.exp (2 * t / (p : ℝ)) - 2 * t / (p : ℝ))) ≤
      (4 * Real.sqrt (k : ℝ) * (2 * (k : ℝ) / Real.exp 1) ^ (2 * k)) *
        (t ^ (2 * k))⁻¹ * Real.exp (2 * (k : ℝ)) := by
    have hmul1 : ((2 * k).factorial : ℝ) * (t ^ (2 * k))⁻¹ ≤
        (4 * Real.sqrt (k : ℝ) * (2 * (k : ℝ) / Real.exp 1) ^ (2 * k)) * (t ^ (2 * k))⁻¹ :=
      mul_le_mul_of_nonneg_right hstirling hpow_nonneg
    exact mul_le_mul hmul1 hprod_le_exp hprod_nonneg (by positivity)
  have hcancel :
      (4 * Real.sqrt (k : ℝ) * (2 * (k : ℝ) / Real.exp 1) ^ (2 * k)) *
        (t ^ (2 * k))⁻¹ * Real.exp (2 * (k : ℝ)) =
      4 * Real.sqrt (k : ℝ) * (2 * Lk) ^ (2 * k) := by
    have hexp_pow : Real.exp (2 * (k : ℝ)) = (Real.exp 1) ^ (2 * k) := by
      rw [← Real.exp_nat_mul]
      push_cast
      ring_nf
    rw [hexp_pow]
    have hinv_t : (t ^ (2 * k))⁻¹ = (Lk / (k : ℝ)) ^ (2 * k) := by
      rw [← inv_pow]
      dsimp [t]
      rw [inv_div]
    rw [hinv_t]
    have hmul_pow :
        (2 * (k : ℝ) / Real.exp 1) ^ (2 * k) * (Lk / (k : ℝ)) ^ (2 * k) *
          (Real.exp 1) ^ (2 * k) = (2 * Lk) ^ (2 * k) := by
      rw [← mul_pow, ← mul_pow]
      congr 1
      have hexp_ne : Real.exp 1 ≠ 0 := ne_of_gt (Real.exp_pos 1)
      have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hkpos
      field_simp
    calc
      4 * Real.sqrt (k : ℝ) * (2 * (k : ℝ) / Real.exp 1) ^ (2 * k) *
          (Lk / (k : ℝ)) ^ (2 * k) * (Real.exp 1) ^ (2 * k)
        = 4 * Real.sqrt (k : ℝ) *
            ((2 * (k : ℝ) / Real.exp 1) ^ (2 * k) * (Lk / (k : ℝ)) ^ (2 * k) *
              (Real.exp 1) ^ (2 * k)) := by ring
      _ = 4 * Real.sqrt (k : ℝ) * (2 * Lk) ^ (2 * k) := by rw [hmul_pow]
  linarith

private lemma sqrt_mul_exp_div_four_pow_le (u : ℕ) :
    8 * Real.sqrt (u : ℝ) * (1 / 4 : ℝ) ^ u * Real.exp ((u : ℝ) + 1) ≤
      48 * (9 / 10 : ℝ) ^ u := by
  have hsqrt : Real.sqrt (u : ℝ) ≤ 2 * (9 / 7 : ℝ) ^ u := by
    have hbern : 1 + (u : ℝ) * (32 / 49 : ℝ) ≤ (1 + 32 / 49 : ℝ) ^ u :=
      one_add_mul_le_pow (by norm_num) u
    have hsq : (u : ℝ) ≤ (2 * (9 / 7 : ℝ) ^ u) ^ 2 := by
      have h1 : (1 + 32 / 49 : ℝ) ^ u = ((9 / 7 : ℝ) ^ u) ^ 2 := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      rw [h1] at hbern
      have h2 : (u : ℝ) ≤ 4 * ((9 / 7 : ℝ) ^ u) ^ 2 := by linarith
      linarith [show (2 * (9 / 7 : ℝ) ^ u) ^ 2 = 4 * ((9 / 7 : ℝ) ^ u) ^ 2 by ring]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
  have he_lt : Real.exp 1 < 14 / 5 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp_eq : Real.exp ((u : ℝ) + 1) = Real.exp 1 * (Real.exp 1) ^ u := by
    rw [Real.exp_add, ← Real.exp_nat_mul, mul_one, mul_comm]
  rw [hexp_eq]
  have hpow : (1 / 4 : ℝ) ^ u * (Real.exp 1) ^ u ≤ (7 / 10 : ℝ) ^ u := by
    rw [← mul_pow]
    gcongr
    linarith
  have hcomb : (1 / 4 : ℝ) ^ u * (Real.exp 1 * (Real.exp 1) ^ u) ≤ 3 * (7 / 10 : ℝ) ^ u := by
    have h1 : (1 / 4 : ℝ) ^ u * (Real.exp 1 * (Real.exp 1) ^ u) =
        Real.exp 1 * ((1 / 4 : ℝ) ^ u * (Real.exp 1) ^ u) := by ring
    rw [h1]
    have h2 : Real.exp 1 ≤ 3 := by linarith
    exact mul_le_mul h2 hpow (by positivity) (by norm_num)
  have h8 : 8 * Real.sqrt (u : ℝ) * ((1 / 4 : ℝ) ^ u * (Real.exp 1 * (Real.exp 1) ^ u)) ≤
      8 * (2 * (9 / 7 : ℝ) ^ u) * (3 * (7 / 10 : ℝ) ^ u) := by
    apply mul_le_mul
    · gcongr
    · exact hcomb
    · positivity
    · positivity
  have hsimp : 8 * (2 * (9 / 7 : ℝ) ^ u) * (3 * (7 / 10 : ℝ) ^ u) = 48 * (9 / 10 : ℝ) ^ u := by
    have hmul : (9 / 7 : ℝ) ^ u * (7 / 10 : ℝ) ^ u = (9 / 10 : ℝ) ^ u := by
      rw [← mul_pow]
      norm_num
    calc
      8 * (2 * (9 / 7 : ℝ) ^ u) * (3 * (7 / 10 : ℝ) ^ u)
        = 48 * ((9 / 7 : ℝ) ^ u * (7 / 10 : ℝ) ^ u) := by ring
      _ = 48 * (9 / 10 : ℝ) ^ u := by rw [hmul]
  linarith

private lemma sum_geom_tail_le (N : ℕ) :
    ∑ u ∈ Finset.Icc 20 N,
        8 * Real.sqrt (u : ℝ) * (1 / 4 : ℝ) ^ u * Real.exp ((u : ℝ) + 1) ≤ 480 := by
  have h1 :
      ∑ u ∈ Finset.Icc 20 N,
          8 * Real.sqrt (u : ℝ) * (1 / 4 : ℝ) ^ u * Real.exp ((u : ℝ) + 1) ≤
      ∑ u ∈ Finset.Icc 20 N, 48 * (9 / 10 : ℝ) ^ u :=
    Finset.sum_le_sum (fun u _ => sqrt_mul_exp_div_four_pow_le u)
  have hsub : Finset.Icc 20 N ⊆ Finset.range (N + 1) := by
    intro u hu
    rw [Finset.mem_Icc] at hu
    rw [Finset.mem_range]
    omega
  have h2 : ∑ u ∈ Finset.Icc 20 N, 48 * (9 / 10 : ℝ) ^ u ≤
      ∑ u ∈ Finset.range (N + 1), 48 * (9 / 10 : ℝ) ^ u :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have h3 : ∑ u ∈ Finset.range (N + 1), 48 * (9 / 10 : ℝ) ^ u =
      48 * ∑ u ∈ Finset.range (N + 1), (9 / 10 : ℝ) ^ u :=
    (Finset.mul_sum _ _ _).symm
  have hgeom : ∑ u ∈ Finset.range (N + 1), (9 / 10 : ℝ) ^ u =
      ((9 / 10 : ℝ) ^ (N + 1) - 1) / ((9 / 10 : ℝ) - 1) :=
    geom_sum_eq (by norm_num) (N + 1)
  have hgeom_le : ∑ u ∈ Finset.range (N + 1), (9 / 10 : ℝ) ^ u ≤ 10 := by
    rw [hgeom]
    have hpow_nonneg : (0 : ℝ) ≤ (9 / 10 : ℝ) ^ (N + 1) := by positivity
    have hrew : ((9 / 10 : ℝ) ^ (N + 1) - 1) / ((9 / 10 : ℝ) - 1) =
        10 - 10 * (9 / 10 : ℝ) ^ (N + 1) := by ring
    linarith
  linarith

private lemma log_le_linear_ten {t : ℝ} (ht : 0 < t) :
    Real.log t ≤ 4 / 3 + t / 10 := by
  have hlog10 : Real.log 10 < 7 / 3 := by
    have he : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have h1 : (10 : ℝ) ^ 3 < (2.718 : ℝ) ^ 7 := by norm_num
    have h2 : (2.718 : ℝ) ^ 7 < (Real.exp 1) ^ 7 := by gcongr
    have h3 : (Real.exp 1) ^ 7 = Real.exp 7 := by rw [← Real.exp_nat_mul]; norm_num
    have h4 : Real.log ((10 : ℝ) ^ 3) < Real.log (Real.exp 7) :=
      Real.log_lt_log (by norm_num) (by linarith)
    rw [Real.log_pow, Real.log_exp] at h4
    push_cast at h4
    linarith
  have hsplit : Real.log t = Real.log 10 + Real.log (t / 10) := by
    rw [← Real.log_mul (by norm_num) (ne_of_gt (div_pos ht (by norm_num)))]
    congr 1
    ring
  have hsub : Real.log (t / 10) ≤ t / 10 - 1 :=
    Real.log_le_sub_one_of_pos (div_pos ht (by norm_num))
  linarith

private lemma card_Icc_int_le (a₀ U : ℝ) (hU : 1 ≤ U) :
    ((Finset.Icc ⌈a₀⌉ ⌊a₀ + U⌋).card : ℝ) ≤ 2 * U := by
  by_cases hle : ⌈a₀⌉ ≤ ⌊a₀ + U⌋
  · rw [Int.card_Icc]
    have hnonneg : 0 ≤ ⌊a₀ + U⌋ + 1 - ⌈a₀⌉ := by omega
    have hcast : (((⌊a₀ + U⌋ + 1 - ⌈a₀⌉).toNat : ℤ) : ℝ) =
        ((⌊a₀ + U⌋ + 1 - ⌈a₀⌉ : ℤ) : ℝ) := by
      rw [Int.toNat_of_nonneg hnonneg]
    rw [← Int.cast_natCast, hcast]
    push_cast
    have ha : a₀ ≤ (⌈a₀⌉ : ℝ) := Int.le_ceil a₀
    have hb : (⌊a₀ + U⌋ : ℝ) ≤ a₀ + U := Int.floor_le (a₀ + U)
    linarith
  · have hemp : Finset.Icc ⌈a₀⌉ ⌊a₀ + U⌋ = ∅ := by
      ext m
      simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
      omega
    rw [hemp, Finset.card_empty]
    simp
    linarith

private lemma log_quarter_bounds {L : ℝ} (hL : 10000 ≤ L) :
    0 < L ^ (1 / 4 : ℝ) ∧ (L ^ (1 / 4 : ℝ)) ^ 4 = L ∧ 10 ≤ L ^ (1 / 4 : ℝ) ∧
      0 < Real.log L ∧ 0 < Real.log (Real.log L) ∧
      Real.log L ≤ 14 / 15 * L ^ (1 / 4 : ℝ) ∧
      Real.log (Real.log L) ≤ 4 / 3 + 7 / 75 * L ^ (1 / 4 : ℝ) := by
  set x : ℝ := L ^ (1 / 4 : ℝ)
  have hL_pos : 0 < L := by linarith
  have hx_pos : 0 < x := Real.rpow_pos_of_pos hL_pos _
  have hx4 : x ^ 4 = L := by
    dsimp [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hL_pos)]
    norm_num
  have hx_ge10 : 10 ≤ x := by
    by_contra hlt
    have hlt' : x < 10 := lt_of_not_ge hlt
    have hpow : x ^ 4 < 10 ^ 4 := by gcongr
    have h10000 : (10 : ℝ) ^ 4 = 10000 := by norm_num
    linarith
  have hlogL_gt9 : 9 < Real.log L := by
    have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h2 : (Real.exp 1) ^ 9 < (2.72 : ℝ) ^ 9 := by gcongr
    have h3 : (Real.exp 1) ^ 9 = Real.exp 9 := by rw [← Real.exp_nat_mul]; norm_num
    have h4 : (2.72 : ℝ) ^ 9 < 10000 := by norm_num
    have h5 : Real.exp 9 < L := by linarith
    have h6 := Real.log_lt_log (Real.exp_pos 9) h5
    rwa [Real.log_exp] at h6
  have hlogL_pos : 0 < Real.log L := by linarith
  have hloglogL_pos : 0 < Real.log (Real.log L) := Real.log_pos (by linarith)
  have hlogL_le : Real.log L ≤ 14 / 15 * x := by
    have h1 : Real.log L = 4 * Real.log x := by
      rw [← hx4, Real.log_pow]
      push_cast
      ring
    have h2 := log_le_linear_ten hx_pos
    rw [h1]
    linarith
  have hloglogL_le : Real.log (Real.log L) ≤ 4 / 3 + 7 / 75 * x := by
    have h1 := log_le_linear_ten hlogL_pos
    linarith
  exact ⟨hx_pos, hx4, hx_ge10, hlogL_pos, hloglogL_pos, hlogL_le, hloglogL_le⟩

private lemma small_prime_sum_bounds {B : ℝ} (hBpos : 0 < B) (hL10000 : 10000 ≤ Real.log B) :
    let Q₁ : Finset ℕ :=
      (Finset.Icc 7 ⌊cubicCharCutoff B⌋₊).filter (fun p : ℕ => p.Prime ∧ p % 3 = 1)
    (∑ p ∈ Q₁, (1 : ℝ) / (p : ℝ)) ≤ Real.log (Real.log (Real.log B)) + 7 / 2 ∧
      2 * (∑ p ∈ Q₁, (1 : ℝ) / (p : ℝ)) ≤ 4 * Real.log (Real.log B) ∧
      cubicCharCutoff B ≤ B ^ (1 / 10 : ℝ) := by
  intro Q₁
  set L : ℝ := Real.log B
  set Z₁ : ℝ := cubicCharCutoff B
  rcases log_quarter_bounds hL10000 with
    ⟨hx_pos, hx4, hx_ge10, hlogL_pos, hloglogL_pos, hlogL_le, _⟩
  set x : ℝ := L ^ (1 / 4 : ℝ)
  have hL_pos : 0 < L := by linarith
  have hZ1_eq : Z₁ = L ^ 10 := rfl
  have hZ1_pos : 0 < Z₁ := by rw [hZ1_eq]; positivity
  have hZ1_ge7 : 7 ≤ Z₁ := by
    rw [hZ1_eq]
    have h1 : (7 : ℝ) ≤ (10000 : ℝ) ^ 10 := by norm_num
    have h2 : (10000 : ℝ) ^ 10 ≤ L ^ 10 := by gcongr
    linarith
  have hsum_inv_Q1 : ∑ p ∈ Q₁, (1 : ℝ) / (p : ℝ) ≤ Real.log (Real.log L) + 7 / 2 := by
    have hsub : Q₁ ⊆ (Finset.Icc 7 ⌊Z₁⌋₊).filter Nat.Prime := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpI, hp_prime, _⟩
      exact Finset.mem_filter.mpr ⟨hpI, hp_prime⟩
    have h1 : ∑ p ∈ Q₁, (1 : ℝ) / (p : ℝ) ≤
        ∑ p ∈ (Finset.Icc 7 ⌊Z₁⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have h2 := sum_inv_prime_explicit.1 Z₁ hZ1_ge7
    have hZ1_10 : Z₁ + 10 < L ^ 11 := by
      rw [hZ1_eq]
      have h10 : (10000 : ℝ) ^ 10 ≤ L ^ 10 := by gcongr
      have hdiff : L ^ 11 - L ^ 10 = L ^ 10 * (L - 1) := by ring
      nlinarith
    have hlog11 : Real.log 11 < 5 / 2 := by
      have he : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have ha : (11 : ℝ) ^ 2 < (2.718 : ℝ) ^ 5 := by norm_num
      have hb : (2.718 : ℝ) ^ 5 < (Real.exp 1) ^ 5 := by gcongr
      have hc : (Real.exp 1) ^ 5 = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
      have hd : Real.log ((11 : ℝ) ^ 2) < Real.log (Real.exp 5) :=
        Real.log_lt_log (by norm_num) (by linarith)
      rw [Real.log_pow, Real.log_exp] at hd
      push_cast at hd
      linarith
    have hlog_Z1 : Real.log (Z₁ + 10) < 11 * Real.log L := by
      have h := Real.log_lt_log (by linarith) hZ1_10
      rw [Real.log_pow] at h
      push_cast at h
      exact h
    have hloglog_Z1 : Real.log (Real.log (Z₁ + 10)) < Real.log (Real.log L) + 5 / 2 := by
      have hlog_pos1 : 0 < Real.log (Z₁ + 10) := Real.log_pos (by linarith)
      have h := Real.log_lt_log hlog_pos1 hlog_Z1
      rw [Real.log_mul (by norm_num) (ne_of_gt hlogL_pos)] at h
      linarith
    linarith
  have htwo_sum_le : 2 * (∑ p ∈ Q₁, (1 : ℝ) / (p : ℝ)) ≤ 4 * Real.log L := by
    have hll : Real.log (Real.log L) ≤ Real.log L - 1 := Real.log_le_sub_one_of_pos hlogL_pos
    have hlogL_gt9 : 9 < Real.log L := by
      have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h2 : (Real.exp 1) ^ 9 < (2.72 : ℝ) ^ 9 := by gcongr
      have h3 : (Real.exp 1) ^ 9 = Real.exp 9 := by rw [← Real.exp_nat_mul]; norm_num
      have h4 : (2.72 : ℝ) ^ 9 < 10000 := by norm_num
      have h5 := Real.log_lt_log (Real.exp_pos 9) (show Real.exp 9 < L by linarith)
      rwa [Real.log_exp] at h5
    linarith
  have hZ1_le_B01 : Z₁ ≤ B ^ (1 / 10 : ℝ) := by
    rw [← Real.exp_log hZ1_pos, Real.rpow_def_of_pos hBpos]
    apply Real.exp_le_exp.mpr
    rw [hZ1_eq, Real.log_pow]
    push_cast
    have hx2 : 100 ≤ x ^ 2 := by nlinarith only [hx_ge10]
    have hx3 : 1000 * x ≤ x ^ 4 := by
      have hsq : x ^ 4 = x * x * x ^ 2 := by ring
      nlinarith only [hx_ge10, hx2, hsq]
    change 10 * Real.log L ≤ L * (1 / 10)
    linarith only [hlogL_le, hx3, hx4, hx_ge10]
  exact ⟨hsum_inv_Q1, htwo_sum_le, hZ1_le_B01⟩

private lemma small_prime_cutoff_pow_le {B : ℝ} (hBpos : 0 < B) (hL10000 : 10000 ≤ Real.log B)
    {u : ℕ} (hu : (u : ℝ) ≤ 2 * (Real.log B) ^ (1 / 4 : ℝ)) :
    (cubicCharCutoff B) ^ (2 * u) ≤ B ^ (1 / 2 : ℝ) := by
  set L : ℝ := Real.log B
  rcases log_quarter_bounds hL10000 with
    ⟨hx_pos, hx4, hx_ge10, hlogL_pos, _, hlogL_le, _⟩
  set x : ℝ := L ^ (1 / 4 : ℝ)
  have hL_pos : 0 < L := by linarith
  have hZ1_pos : 0 < cubicCharCutoff B := by
    dsimp [cubicCharCutoff]
    positivity
  have hpos : 0 < (cubicCharCutoff B) ^ (2 * u) := pow_pos hZ1_pos _
  rw [← Real.exp_log hpos, Real.rpow_def_of_pos hBpos]
  apply Real.exp_le_exp.mpr
  rw [Real.log_pow]
  dsimp [cubicCharCutoff]
  rw [Real.log_pow]
  push_cast
  have hmul : (2 * (u : ℝ)) * (10 * Real.log L) ≤ (2 * (2 * x)) * (10 * (14 / 15 * x)) := by
    gcongr
  have hrhs_eq : (2 * (2 * x)) * (10 * (14 / 15 * x)) = 112 / 3 * x ^ 2 := by ring
  have hx2 : 100 ≤ x ^ 2 := by nlinarith only [hx_ge10]
  have hx4_ge : 100 * x ^ 2 ≤ x ^ 4 := by
    have hsq : x ^ 4 = x ^ 2 * x ^ 2 := by ring
    nlinarith only [hx2, hsq]
  change 2 * (u : ℝ) * (10 * Real.log L) ≤ L * (1 / 2)
  linarith only [hmul, hrhs_eq, hx2, hx4_ge, hx4]

private lemma small_prime_error_bound {B : ℝ} (hBpos : 0 < B) (hL10000 : 10000 ≤ Real.log B)
    {u : ℕ} (hu : (u : ℝ) ≤ 2 * (Real.log B) ^ (1 / 4 : ℝ))
    {S_inv : ℝ} (hS0 : 0 ≤ S_inv) (hS : 2 * S_inv ≤ 4 * Real.log (Real.log B)) :
    (2 : ℝ) ^ u * B ^ (-0.65 : ℝ) * Real.log B * (2 * S_inv) ^ (2 * u) ≤ B ^ (-0.5 : ℝ) := by
  set L : ℝ := Real.log B
  rcases log_quarter_bounds hL10000 with
    ⟨hx_pos, hx4, hx_ge10, hlogL_pos, hloglogL_pos, hlogL_le, hloglogL_le⟩
  set x : ℝ := L ^ (1 / 4 : ℝ)
  have hL_pos : 0 < L := by linarith
  have hstep1 :
      (2 : ℝ) ^ u * B ^ (-0.65 : ℝ) * L * (2 * S_inv) ^ (2 * u) ≤
      B ^ (-0.65 : ℝ) * ((2 : ℝ) ^ u * L * (4 * Real.log L) ^ (2 * u)) := by
    have hpow : (2 * S_inv) ^ (2 * u) ≤ (4 * Real.log L) ^ (2 * u) :=
      pow_le_pow_left₀ (by linarith) hS _
    have hnonneg : 0 ≤ (2 : ℝ) ^ u * B ^ (-0.65 : ℝ) * L := by positivity
    have h := mul_le_mul_of_nonneg_left hpow hnonneg
    have heq : (2 : ℝ) ^ u * B ^ (-0.65 : ℝ) * L * (4 * Real.log L) ^ (2 * u) =
        B ^ (-0.65 : ℝ) * ((2 : ℝ) ^ u * L * (4 * Real.log L) ^ (2 * u)) := by ring
    linarith only [h, heq]
  have hmain : (2 : ℝ) ^ u * L * (4 * Real.log L) ^ (2 * u) ≤ B ^ (0.15 : ℝ) := by
    have hpos : 0 < (2 : ℝ) ^ u * L * (4 * Real.log L) ^ (2 * u) := by positivity
    rw [← Real.exp_log hpos, Real.rpow_def_of_pos hBpos]
    apply Real.exp_le_exp.mpr
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (ne_of_gt hL_pos),
      Real.log_pow, Real.log_pow, Real.log_mul (by norm_num) (ne_of_gt hlogL_pos)]
    have hlog2 : Real.log 2 < 1 := by
      have h2e : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have h := Real.log_lt_log (by norm_num) h2e
      rwa [Real.log_exp] at h
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [h4, Real.log_pow]
      push_cast
      ring
    rw [hlog4]
    push_cast
    have hfac : 5 * Real.log 2 + 2 * Real.log (Real.log L) ≤ x := by
      linarith only [hlog2, hloglogL_le, hx_ge10]
    have hprod_raw : (u : ℝ) * (5 * Real.log 2 + 2 * Real.log (Real.log L)) ≤ (2 * x) * x :=
      mul_le_mul hu hfac (by positivity) (by positivity)
    have hprod : (u : ℝ) * (5 * Real.log 2 + 2 * Real.log (Real.log L)) ≤ 2 * x ^ 2 := by
      have hsq : (2 * x) * x = 2 * x ^ 2 := by ring
      linarith only [hprod_raw, hsq]
    have hEq : (u : ℝ) * Real.log 2 + Real.log L +
        2 * (u : ℝ) * (2 * Real.log 2 + Real.log (Real.log L)) =
        (u : ℝ) * (5 * Real.log 2 + 2 * Real.log (Real.log L)) + Real.log L := by ring
    rw [hEq]
    have hx2 : 100 ≤ x ^ 2 := by nlinarith only [hx_ge10]
    have hx_le_x2 : x ≤ x ^ 2 := by nlinarith only [hx_ge10]
    have hx4_ge : 100 * x ^ 2 ≤ x ^ 4 := by
      have hsq : x ^ 4 = x ^ 2 * x ^ 2 := by ring
      nlinarith only [hx2, hsq]
    change (u : ℝ) * (5 * Real.log 2 + 2 * Real.log (Real.log L)) + Real.log L ≤ L * 0.15
    linarith only [hprod, hlogL_le, hx_le_x2, hx2, hx4_ge, hx4]
  have hcombine :
      B ^ (-0.65 : ℝ) * ((2 : ℝ) ^ u * L * (4 * Real.log L) ^ (2 * u)) ≤ B ^ (-0.5 : ℝ) := by
    calc
      B ^ (-0.65 : ℝ) * ((2 : ℝ) ^ u * L * (4 * Real.log L) ^ (2 * u))
        ≤ B ^ (-0.65 : ℝ) * B ^ (0.15 : ℝ) :=
          mul_le_mul_of_nonneg_left hmain (Real.rpow_nonneg (le_of_lt hBpos) _)
      _ = B ^ ((-0.65 : ℝ) + 0.15) := (Real.rpow_add hBpos _ _).symm
      _ = B ^ (-0.5 : ℝ) := by norm_num
  exact le_trans hstep1 hcombine

private lemma small_prime_tail_card_bound {B : ℝ} (hBpos : 0 < B) (hL10000 : 10000 ≤ Real.log B)
    {A : ℤ} (hA : A ≠ 0) (a₀ : ℝ) {U : ℝ} (hU : B ^ (0.9 : ℝ) ≤ U)
    {u : ℕ} (hu20 : 20 ≤ u) (hu_le : (u : ℝ) ≤ 2 * (Real.log B) ^ (1 / 4 : ℝ)) :
    (((Finset.Icc ⌈a₀⌉ ⌊a₀ + U⌋).filter (fun m => (u : ℝ) ≤ cubicCharS1 B (A * m))).card : ℝ) ≤
      U * (8 * Real.sqrt (u : ℝ) * (1 / 4 : ℝ) ^ u + B ^ (-0.5 : ℝ)) := by
  set Z₁ : ℝ := cubicCharCutoff B
  set Q₁ : Finset ℕ :=
    (Finset.Icc 7 ⌊Z₁⌋₊).filter (fun p : ℕ => p.Prime ∧ p % 3 = 1)
  set S : Finset ℤ := Finset.Icc ⌈a₀⌉ ⌊a₀ + U⌋
  have hB_ge2 : 2 ≤ B := by
    have h1 : Real.exp 1 ≤ B := by
      rw [← Real.exp_log hBpos]
      exact Real.exp_le_exp.mpr (by linarith)
    linarith [Real.exp_one_gt_d9]
  have hU_pos : 0 < U := lt_of_lt_of_le (Real.rpow_pos_of_pos hBpos _) hU
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
  have hZ1_pos : 0 < Z₁ := by
    dsimp [Z₁, cubicCharCutoff]
    have hL : 0 < Real.log B := by linarith
    positivity
  rcases small_prime_sum_bounds hBpos hL10000 with ⟨_, htwo_sum_le, hZ1_le_B01⟩
  have hQ1_prop : ∀ p ∈ Q₁, p.Prime ∧ p % 3 = 1 ∧ 7 ≤ p ∧ (p : ℝ) ≤ Z₁ := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpI, hp_prime, hp3⟩
    rcases Finset.mem_Icc.mp hpI with ⟨hp7, hp_fl⟩
    exact ⟨hp_prime, hp3, hp7, le_trans (Nat.cast_le.mpr hp_fl) (Nat.floor_le (le_of_lt hZ1_pos))⟩
  have hS_mem : ∀ m ∈ S, (m : ℝ) ∈ Set.Icc a₀ (a₀ + U) := by
    intro m hm
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hm2⟩
    exact ⟨Int.ceil_le.mp hm1, Int.le_floor.mp hm2⟩
  have hS_ord : Set.OrdConnected (S : Set ℤ) := by
    dsimp [S]
    rw [Finset.coe_Icc]
    exact Set.ordConnected_Icc
  have hZ1_pow : Z₁ ^ (2 * u) ≤ B ^ (1 / 2 : ℝ) := small_prime_cutoff_pow_le hBpos hL10000 hu_le
  have hmom := cubic_char_even_moment B Z₁ hB_ge2 hZ1_le_B01 Q₁ hQ1_prop u (by omega) hZ1_pow
  have heuler := euler_prod_bound Q₁ (fun p hp => ⟨(hQ1_prop p hp).1, (hQ1_prop p hp).2.2.1⟩) u hu20
  dsimp only at heuler
  set Lu : ℝ := Real.log (Real.log (4 * (u : ℝ) + 10)) + 3
  set tu : ℝ := (u : ℝ) / Lu
  rcases heuler with ⟨htu_pos, h2Lu_lt, heuler_le⟩
  have hD_le :
      (∑ f ∈ (Fintype.piFinset (fun _ : Fin (2 * u) => Q₁)).filter
          (fun f => ∀ i : Fin (2 * u),
            2 ≤ (Finset.univ.filter (fun j : Fin (2 * u) => f j = f i)).card),
        (2 : ℝ) ^ (2 * u) / (∏ i : Fin (2 * u), (f i : ℝ))) ≤
        4 * Real.sqrt (u : ℝ) * (2 * Lu) ^ (2 * u) := by
    have h1 := hmom.1 tu htu_pos
    exact le_trans (le_trans h1.1 h1.2) heuler_le
  have herr_le :
      (2 : ℝ) ^ u * B ^ (-0.65 : ℝ) * Real.log B *
        (2 * (∑ p ∈ Q₁, (1 : ℝ) / (p : ℝ))) ^ (2 * u) ≤ B ^ (-0.5 : ℝ) :=
    small_prime_error_bound hBpos hL10000 hu_le
      (Finset.sum_nonneg (fun _ _ => by positivity)) htwo_sum_le
  have hmom2 := hmom.2 A hA a₀ U hU S hS_mem hS_ord
  set Su : Finset ℤ := S.filter (fun m => (u : ℝ) ≤ cubicCharS1 B (A * m))
  have hmarkov :
      (Su.card : ℝ) * (u : ℝ) ^ (2 * u) ≤
        ∑ m ∈ S, (cubicCharS1 B (A * m)) ^ (2 * u) := by
    have h1 : (Su.card : ℝ) * (u : ℝ) ^ (2 * u) = ∑ _m ∈ Su, (u : ℝ) ^ (2 * u) := by simp
    rw [h1]
    have h2 : ∑ _m ∈ Su, (u : ℝ) ^ (2 * u) ≤
        ∑ m ∈ Su, (cubicCharS1 B (A * m)) ^ (2 * u) := by
      apply Finset.sum_le_sum
      intro m hm
      exact pow_le_pow_left₀ (le_of_lt hu_pos) (Finset.mem_filter.mp hm).2 _
    have h3 : ∑ m ∈ Su, (cubicCharS1 B (A * m)) ^ (2 * u) ≤
        ∑ m ∈ S, (cubicCharS1 B (A * m)) ^ (2 * u) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro m _ _
      exact Even.pow_nonneg (even_two_mul u) _
    exact le_trans h2 h3
  have hmom_bound :
      (1 / U) * (∑ m ∈ S, (cubicCharS1 B (A * m)) ^ (2 * u)) ≤
        8 * Real.sqrt (u : ℝ) * (2 * Lu) ^ (2 * u) + B ^ (-0.5 : ℝ) := by
    change (1 / U) * (∑ m ∈ S, (∑ p ∈ Q₁, cubicTrace p (A * m) / (p : ℝ)) ^ (2 * u)) ≤ _
    linarith only [hmom2, hD_le, herr_le]
  have hupow_pos : (0 : ℝ) < (u : ℝ) ^ (2 * u) := pow_pos hu_pos _
  have hupow_ge1 : (1 : ℝ) ≤ (u : ℝ) ^ (2 * u) :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ u by omega))
  have hdiv_bound :
      (Su.card : ℝ) / U ≤
        8 * Real.sqrt (u : ℝ) * (2 * Lu / (u : ℝ)) ^ (2 * u) + B ^ (-0.5 : ℝ) := by
    have h1 : (Su.card : ℝ) / U * (u : ℝ) ^ (2 * u) ≤
        (1 / U) * (∑ m ∈ S, (cubicCharS1 B (A * m)) ^ (2 * u)) := by
      have h := mul_le_mul_of_nonneg_left hmarkov (show 0 ≤ 1 / U by positivity)
      have heq : (1 / U) * ((Su.card : ℝ) * (u : ℝ) ^ (2 * u)) =
          (Su.card : ℝ) / U * (u : ℝ) ^ (2 * u) := by ring
      linarith only [h, heq]
    have h2 : (Su.card : ℝ) / U ≤
        (8 * Real.sqrt (u : ℝ) * (2 * Lu) ^ (2 * u) + B ^ (-0.5 : ℝ)) / (u : ℝ) ^ (2 * u) := by
      rw [le_div_iff₀ hupow_pos]
      exact le_trans h1 hmom_bound
    rw [add_div] at h2
    have hterm1 : 8 * Real.sqrt (u : ℝ) * (2 * Lu) ^ (2 * u) / (u : ℝ) ^ (2 * u) =
        8 * Real.sqrt (u : ℝ) * (2 * Lu / (u : ℝ)) ^ (2 * u) := by
      rw [div_pow]
      ring
    have hterm2 : B ^ (-0.5 : ℝ) / (u : ℝ) ^ (2 * u) ≤ B ^ (-0.5 : ℝ) :=
      div_le_self (Real.rpow_nonneg (le_of_lt hBpos) _) hupow_ge1
    linarith only [h2, hterm1, hterm2]
  have hLu_nonneg : 0 ≤ 2 * Lu / (u : ℝ) := by
    have hLu_pos : 0 < Lu := by
      have : 0 < Real.log (Real.log (4 * (u : ℝ) + 10)) := by
        apply Real.log_pos
        have he : Real.exp 1 < 4 * (u : ℝ) + 10 := by
          have huR : (20 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu20
          linarith [Real.exp_one_lt_d9]
        have h := Real.log_lt_log (Real.exp_pos 1) he
        rwa [Real.log_exp] at h
      dsimp [Lu]
      linarith
    positivity
  have hpow_quarter : (2 * Lu / (u : ℝ)) ^ (2 * u) ≤ (1 / 4 : ℝ) ^ u := by
    calc
      (2 * Lu / (u : ℝ)) ^ (2 * u) ≤ (1 / 2 : ℝ) ^ (2 * u) :=
        pow_le_pow_left₀ hLu_nonneg (le_of_lt h2Lu_lt) _
      _ = ((1 / 2 : ℝ) ^ 2) ^ u := by rw [pow_mul]
      _ = (1 / 4 : ℝ) ^ u := by norm_num
  have hfinal_div :
      (Su.card : ℝ) / U ≤ 8 * Real.sqrt (u : ℝ) * (1 / 4 : ℝ) ^ u + B ^ (-0.5 : ℝ) := by
    have hmul : 8 * Real.sqrt (u : ℝ) * (2 * Lu / (u : ℝ)) ^ (2 * u) ≤
        8 * Real.sqrt (u : ℝ) * (1 / 4 : ℝ) ^ u := by gcongr
    linarith only [hdiv_bound, hmul]
  have hmulU := (div_le_iff₀ hU_pos).mp hfinal_div
  linarith only [hmulU]

theorem cubic_exp_moment_main :
    ∃ C : ℝ, 0 < C ∧
      (∀ (B : ℝ), 0 < B → 10000 ≤ Real.log B →
        ∀ (A : ℤ), A ≠ 0 →
        ∀ (a₀ U : ℝ), B ^ (0.9 : ℝ) ≤ U →
          (∑ m ∈ Finset.Icc ⌈a₀⌉ ⌊a₀ + U⌋, Real.exp (cubicCharS1 B (A * m))) ≤ C * U) := by
  refine ⟨2 * Real.exp 20 + 481, by positivity, ?_⟩
  intro B hBpos hL10000 A hA a₀ U hU
  set L : ℝ := Real.log B
  set Q₁ : Finset ℕ :=
    (Finset.Icc 7 ⌊cubicCharCutoff B⌋₊).filter (fun p : ℕ => p.Prime ∧ p % 3 = 1)
  set S : Finset ℤ := Finset.Icc ⌈a₀⌉ ⌊a₀ + U⌋
  rcases log_quarter_bounds hL10000 with
    ⟨hx_pos, hx4, hx_ge10, _, hloglogL_pos, _, hloglogL_le⟩
  set x : ℝ := L ^ (1 / 4 : ℝ)
  have hB_ge1 : 1 ≤ B := by
    have h1 : Real.exp 0 ≤ B := by
      rw [← Real.exp_log hBpos]
      exact Real.exp_le_exp.mpr (by linarith)
    simpa using h1
  have hU_ge1 : 1 ≤ U := le_trans (Real.one_le_rpow hB_ge1 (by norm_num)) hU
  have hU_pos : 0 < U := by linarith
  have hsum_inv_Q1 : ∑ p ∈ Q₁, (1 : ℝ) / (p : ℝ) ≤ Real.log (Real.log L) + 7 / 2 :=
    (small_prime_sum_bounds hBpos hL10000).1
  set u_max : ℕ := ⌊2 * Real.log (Real.log L) + 9⌋₊
  have hu_max_le_2x : (u_max : ℝ) ≤ 2 * x := by
    have h1 : (u_max : ℝ) ≤ 2 * Real.log (Real.log L) + 9 :=
      Nat.floor_le (by linarith)
    linarith only [h1, hloglogL_le, hx_ge10]
  have hS1_lt_umax : ∀ m : ℤ, cubicCharS1 B (A * m) < (u_max : ℝ) := by
    intro m
    have hsum_le : cubicCharS1 B (A * m) ≤ 2 * (∑ p ∈ Q₁, (1 : ℝ) / (p : ℝ)) := by
      unfold cubicCharS1
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨_, hp_prime, hp3⟩
      have htr := ((cubic_trace_props hp_prime hp3).2.1 (A * m)).2.2.1
      have htr_le : cubicTrace p (A * m) ≤ 2 := (abs_le.mp htr).2
      have hp_pos : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
      calc
        cubicTrace p (A * m) / (p : ℝ) ≤ 2 / (p : ℝ) :=
          div_le_div_of_nonneg_right htr_le hp_pos
        _ = 2 * (1 / (p : ℝ)) := by ring
    have hfl : 2 * Real.log (Real.log L) + 9 < (u_max : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    linarith only [hsum_le, hsum_inv_Q1, hfl]
  set S_low : Finset ℤ := S.filter (fun m => cubicCharS1 B (A * m) < 20)
  set S_high : Finset ℤ := S.filter (fun m => ¬ cubicCharS1 B (A * m) < 20)
  have hsum_split :
      (∑ m ∈ S, Real.exp (cubicCharS1 B (A * m))) =
        (∑ m ∈ S_low, Real.exp (cubicCharS1 B (A * m))) +
          (∑ m ∈ S_high, Real.exp (cubicCharS1 B (A * m))) :=
    (Finset.sum_filter_add_sum_filter_not S (fun m => cubicCharS1 B (A * m) < 20) _).symm
  have hlow_bound :
      (∑ m ∈ S_low, Real.exp (cubicCharS1 B (A * m))) ≤ 2 * Real.exp 20 * U := by
    have h1 : (∑ m ∈ S_low, Real.exp (cubicCharS1 B (A * m))) ≤
        ∑ _m ∈ S_low, Real.exp 20 := by
      apply Finset.sum_le_sum
      intro m hm
      exact Real.exp_le_exp.mpr (le_of_lt (Finset.mem_filter.mp hm).2)
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have hcard : (S_low.card : ℝ) ≤ (S.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
    have hScard : (S.card : ℝ) ≤ 2 * U := card_Icc_int_le a₀ U hU_ge1
    have h2 : (S_low.card : ℝ) * Real.exp 20 ≤ 2 * U * Real.exp 20 :=
      mul_le_mul_of_nonneg_right (le_trans hcard hScard) (le_of_lt (Real.exp_pos 20))
    linarith only [h1, h2]
  have hhigh_bound :
      (∑ m ∈ S_high, Real.exp (cubicCharS1 B (A * m))) ≤ 481 * U := by
    have hmaps : ∀ m ∈ S_high, ⌊cubicCharS1 B (A * m)⌋₊ ∈ Finset.Icc 20 u_max := by
      intro m hm
      have hge20 : 20 ≤ cubicCharS1 B (A * m) := le_of_not_gt (Finset.mem_filter.mp hm).2
      rw [Finset.mem_Icc]
      refine ⟨Nat.le_floor (by norm_num; exact hge20), ?_⟩
      exact le_of_lt ((Nat.floor_lt (by linarith)).mpr (hS1_lt_umax m))
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfib_le :
        (∑ u ∈ Finset.Icc 20 u_max,
          ∑ m ∈ S_high.filter (fun m => ⌊cubicCharS1 B (A * m)⌋₊ = u),
            Real.exp (cubicCharS1 B (A * m))) ≤
        ∑ u ∈ Finset.Icc 20 u_max,
          U * (8 * Real.sqrt (u : ℝ) * (1 / 4 : ℝ) ^ u * Real.exp ((u : ℝ) + 1) +
            Real.exp ((u : ℝ) + 1) * B ^ (-0.5 : ℝ)) := by
      apply Finset.sum_le_sum
      intro u hu
      rcases Finset.mem_Icc.mp hu with ⟨hu20, hu_max⟩
      have h1 :
          (∑ m ∈ S_high.filter (fun m => ⌊cubicCharS1 B (A * m)⌋₊ = u),
            Real.exp (cubicCharS1 B (A * m))) ≤
          ∑ _m ∈ S_high.filter (fun m => ⌊cubicCharS1 B (A * m)⌋₊ = u),
            Real.exp ((u : ℝ) + 1) := by
        apply Finset.sum_le_sum
        intro m hm
        have hfl := (Finset.mem_filter.mp hm).2
        have hlt : cubicCharS1 B (A * m) < (u : ℝ) + 1 := by
          rw [← hfl]
          exact Nat.lt_floor_add_one _
        exact Real.exp_le_exp.mpr (le_of_lt hlt)
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      have hsub : S_high.filter (fun m => ⌊cubicCharS1 B (A * m)⌋₊ = u) ⊆
          S.filter (fun m => (u : ℝ) ≤ cubicCharS1 B (A * m)) := by
        intro m hm
        rcases Finset.mem_filter.mp hm with ⟨hm_high, hfl⟩
        rcases Finset.mem_filter.mp hm_high with ⟨hmS, hm_ge⟩
        have hge20 : 20 ≤ cubicCharS1 B (A * m) := le_of_not_gt hm_ge
        rw [Finset.mem_filter]
        refine ⟨hmS, ?_⟩
        rw [← hfl]
        exact Nat.floor_le (by linarith)
      have hcard :
          ((S_high.filter (fun m => ⌊cubicCharS1 B (A * m)⌋₊ = u)).card : ℝ) ≤
          ((S.filter (fun m => (u : ℝ) ≤ cubicCharS1 B (A * m))).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub)
      have htail := small_prime_tail_card_bound hBpos hL10000 hA a₀ hU hu20
        (le_trans (Nat.cast_le.mpr hu_max) hu_max_le_2x)
      have h2 := mul_le_mul_of_nonneg_right (le_trans hcard htail)
        (le_of_lt (Real.exp_pos ((u : ℝ) + 1)))
      have heq : U * (8 * Real.sqrt (u : ℝ) * (1 / 4 : ℝ) ^ u + B ^ (-0.5 : ℝ)) *
          Real.exp ((u : ℝ) + 1) =
          U * (8 * Real.sqrt (u : ℝ) * (1 / 4 : ℝ) ^ u * Real.exp ((u : ℝ) + 1) +
            Real.exp ((u : ℝ) + 1) * B ^ (-0.5 : ℝ)) := by ring
      linarith only [h1, h2, heq]
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at hfib_le
    have hpart1 := sum_geom_tail_le u_max
    have hpart2 :
        ∑ u ∈ Finset.Icc 20 u_max, Real.exp ((u : ℝ) + 1) * B ^ (-0.5 : ℝ) ≤ 1 := by
      have hterm : ∀ u ∈ Finset.Icc 20 u_max,
          Real.exp ((u : ℝ) + 1) * B ^ (-0.5 : ℝ) ≤
            Real.exp ((u_max : ℝ) + 1) * B ^ (-0.5 : ℝ) := by
        intro u hu
        have hu_le : (u : ℝ) ≤ (u_max : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hu).2
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith))
          (Real.rpow_nonneg (le_of_lt hBpos) _)
      have h1 : ∑ u ∈ Finset.Icc 20 u_max, Real.exp ((u : ℝ) + 1) * B ^ (-0.5 : ℝ) ≤
          ((Finset.Icc 20 u_max).card : ℝ) * (Real.exp ((u_max : ℝ) + 1) * B ^ (-0.5 : ℝ)) := by
        calc
          ∑ u ∈ Finset.Icc 20 u_max, Real.exp ((u : ℝ) + 1) * B ^ (-0.5 : ℝ)
            ≤ ∑ _u ∈ Finset.Icc 20 u_max, Real.exp ((u_max : ℝ) + 1) * B ^ (-0.5 : ℝ) :=
              Finset.sum_le_sum hterm
          _ = ((Finset.Icc 20 u_max).card : ℝ) *
                (Real.exp ((u_max : ℝ) + 1) * B ^ (-0.5 : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hcard_le : ((Finset.Icc 20 u_max).card : ℝ) ≤ (u_max : ℝ) + 1 := by
        have hsub : Finset.Icc 20 u_max ⊆ Finset.range (u_max + 1) := by
          intro u hu
          rw [Finset.mem_Icc] at hu
          rw [Finset.mem_range]
          omega
        have hc : (Finset.Icc 20 u_max).card ≤ u_max + 1 := by
          simpa using Finset.card_le_card hsub
        exact_mod_cast hc
      have hcard_exp : ((Finset.Icc 20 u_max).card : ℝ) ≤ Real.exp (u_max : ℝ) :=
        le_trans hcard_le (by linarith [Real.add_one_le_exp (u_max : ℝ)])
      have h2 :
          ((Finset.Icc 20 u_max).card : ℝ) * (Real.exp ((u_max : ℝ) + 1) * B ^ (-0.5 : ℝ)) ≤
            Real.exp (u_max : ℝ) * (Real.exp ((u_max : ℝ) + 1) * B ^ (-0.5 : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard_exp (by positivity)
      have h3 :
          Real.exp (u_max : ℝ) * (Real.exp ((u_max : ℝ) + 1) * B ^ (-0.5 : ℝ)) ≤ 1 := by
        rw [Real.rpow_def_of_pos hBpos, ← mul_assoc, ← Real.exp_add, ← Real.exp_add,
          Real.exp_le_one_iff]
        have hx2 : 100 ≤ x ^ 2 := by nlinarith only [hx_ge10]
        have hx3 : 1000 * x ≤ x ^ 4 := by
          have hsq : x ^ 4 = x * x * x ^ 2 := by ring
          nlinarith only [hx_ge10, hx2, hsq]
        change (u_max : ℝ) + ((u_max : ℝ) + 1) + L * (-0.5) ≤ 0
        linarith only [hu_max_le_2x, hx_ge10, hx3, hx4]
      exact le_trans h1 (le_trans h2 h3)
    have hsum_le :
        (∑ u ∈ Finset.Icc 20 u_max,
          8 * Real.sqrt (u : ℝ) * (1 / 4 : ℝ) ^ u * Real.exp ((u : ℝ) + 1)) +
        (∑ u ∈ Finset.Icc 20 u_max, Real.exp ((u : ℝ) + 1) * B ^ (-0.5 : ℝ)) ≤ 481 := by
      linarith only [hpart1, hpart2]
    have hmul : U * ((∑ u ∈ Finset.Icc 20 u_max,
          8 * Real.sqrt (u : ℝ) * (1 / 4 : ℝ) ^ u * Real.exp ((u : ℝ) + 1)) +
        (∑ u ∈ Finset.Icc 20 u_max, Real.exp ((u : ℝ) + 1) * B ^ (-0.5 : ℝ))) ≤ U * 481 :=
      mul_le_mul_of_nonneg_left hsum_le (le_of_lt hU_pos)
    linarith only [hfib_le, hmul]
  linarith only [hsum_split, hlow_bound, hhigh_bound]

end Cl3SecondMoment
end
