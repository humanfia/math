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

private lemma pow_div_fact_le_exp {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ n / (n.factorial : ℝ) ≤ Real.exp x := by
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg hx (n + 1))
  exact Finset.single_le_sum (f := fun i => x ^ i / (i.factorial : ℝ))
    (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n))

private lemma exp_sub_le_exp_three_quarters_sq {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp u - u ≤ Real.exp ((3 / 4 : ℝ) * u ^ 2) := by
  have hb := Real.exp_bound (x := u) (by rwa [abs_of_nonneg hu0]) (n := 2) (by norm_num)
  rw [Finset.sum_range_succ, Finset.sum_range_one, abs_of_nonneg hu0] at hb
  norm_num [Nat.factorial] at hb
  have h1 : Real.exp u - (1 + u) ≤ u ^ 2 * (3 / 4 : ℝ) := (le_abs_self _).trans hb
  have h2 : Real.exp u - u ≤ (3 / 4 : ℝ) * u ^ 2 + 1 := by linarith
  exact h2.trans (Real.add_one_le_exp _)

private lemma sum_Ioc_inv_sq_le (a b : ℕ) (ha : 1 ≤ a) :
    (∑ n ∈ Finset.Ioc a b, (1 : ℝ) / (n : ℝ) ^ 2) ≤ 1 / (a : ℝ) := by
  by_cases hab : a ≤ b
  · have htel : ∀ m, a ≤ m →
        (∑ n ∈ Finset.Ioc a m, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ))) =
          1 / (a : ℝ) - 1 / (m : ℝ) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        rw [Finset.sum_Ioc_succ_top hm, ih]
        push_cast
        rw [add_sub_cancel_right]
        ring
    calc
      (∑ n ∈ Finset.Ioc a b, (1 : ℝ) / (n : ℝ) ^ 2)
          ≤ ∑ n ∈ Finset.Ioc a b, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have han : a < n := (Finset.mem_Ioc.mp hn).1
            have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
            have hnm1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
            have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
            rw [div_sub_div _ _ hnm1.ne' hnpos.ne']
            have hnum : 1 * (n : ℝ) - ((n : ℝ) - 1) * 1 = 1 := by ring
            rw [hnum]
            refine one_div_le_one_div_of_le (by positivity) ?_
            nlinarith
      _ = 1 / (a : ℝ) - 1 / (b : ℝ) := htel b hab
      _ ≤ 1 / (a : ℝ) := by
            have : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
            linarith
  · rw [Finset.Ioc_eq_empty (fun h => hab h.le), Finset.sum_empty]
    positivity

private lemma four_mul_sqrt_le_exp (k : ℕ) (hk : 2 ≤ k) :
    4 * Real.sqrt (k : ℝ) ≤ Real.exp (k : ℝ) := by
  have hnat : 16 * k ≤ 7 ^ k := by
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      rw [pow_succ]
      omega
  have he2 : (7 : ℝ) ≤ Real.exp 2 := by
    have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    rw [this]
    nlinarith
  have hsq : (4 * Real.sqrt (k : ℝ)) ^ 2 ≤ (Real.exp (k : ℝ)) ^ 2 := by
    calc
      (4 * Real.sqrt (k : ℝ)) ^ 2 = 16 * (k : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
        norm_num
      _ ≤ (7 : ℝ) ^ k := by exact_mod_cast hnat
      _ ≤ (Real.exp 2) ^ k := by gcongr
      _ = Real.exp ((k : ℝ) * 2) := by rw [← Real.exp_nat_mul]
      _ = (Real.exp (k : ℝ)) ^ 2 := by
        rw [sq, ← Real.exp_add]
        ring_nf
  have hpos : 0 ≤ Real.exp (k : ℝ) := (Real.exp_pos _).le
  nlinarith [Real.sqrt_nonneg (k : ℝ)]

private lemma sum_inv_mod_three_le_one {P : ℝ} (hP : 4 ≤ P) {Q : Finset ℕ}
    (hQ : ∀ p ∈ Q, p % 3 = 1 ∧ P < (p : ℝ) ∧ (p : ℝ) ≤ 2 * P) :
    (∑ p ∈ Q, (1 : ℝ) / (p : ℝ)) ≤ 1 := by
  set a := ⌊P⌋₊
  set b := ⌊2 * P⌋₊
  have hab : a ≤ b := Nat.floor_mono (by linarith)
  have hcard : Q.card ≤ (Finset.Icc (a / 3) (b / 3)).card := by
    refine Finset.card_le_card_of_injOn (fun p => p / 3) ?_ ?_
    · intro p hp
      obtain ⟨_, hPlt, hPle⟩ := hQ p hp
      simp only [Finset.mem_coe, Finset.mem_Icc]
      have hap : a ≤ p := by
        exact_mod_cast (Nat.floor_le (by linarith : (0 : ℝ) ≤ P)).trans hPlt.le
      have hpb : p ≤ b := Nat.le_floor hPle
      exact ⟨Nat.div_le_div_right hap, Nat.div_le_div_right hpb⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (hQ p₁ hp₁).1
      have h2 := (hQ p₂ hp₂).1
      dsimp only at heq
      omega
  rw [Nat.card_Icc] at hcard
  have hnat : 3 * Q.card + a ≤ b + 5 := by omega
  have hreal : 3 * (Q.card : ℝ) + (a : ℝ) ≤ (b : ℝ) + 5 := by exact_mod_cast hnat
  have ha_gt : P < (a : ℝ) + 1 := Nat.lt_floor_add_one P
  have hb_le : (b : ℝ) ≤ 2 * P := Nat.floor_le (by linarith)
  have hQcard : (Q.card : ℝ) ≤ P := by linarith
  calc
    (∑ p ∈ Q, (1 : ℝ) / (p : ℝ)) ≤ ∑ _p ∈ Q, (1 : ℝ) / P := by
      refine Finset.sum_le_sum fun p hp => ?_
      exact one_div_le_one_div_of_le (by linarith) (hQ p hp).2.1.le
    _ = (Q.card : ℝ) / P := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ 1 := (div_le_one (by linarith)).mpr hQcard

set_option maxHeartbeats 400000 in
private lemma dyadic_bad_card_le
    {B : ℝ} (hBpos : 0 < B) (hL : 10000 ≤ Real.log B)
    {A : ℤ} (hA : A ≠ 0) {a₀ U : ℝ} (hU : B ^ (9 / 10 : ℝ) ≤ U)
    {P : ℝ} (hP_lo : (Real.log B) ^ 10 ≤ P) (hP_hi : P ≤ B ^ (1 / 10 : ℝ))
    {EP : Finset ℤ}
    (hEP : ∀ m ∈ EP,
      m ∈ Finset.Icc ⌈a₀⌉ ⌊a₀ + U⌋ ∧
      1 < Real.sqrt (Real.sqrt P) *
        |∑ p ∈ (Finset.Ioc ⌊P⌋₊ ⌊min (2 * P) (B ^ (1 / 10 : ℝ))⌋₊).filter
            (fun p : ℕ => p.Prime ∧ p % 3 = 1),
          cubicTrace p (A * m) / (p : ℝ)|) :
    (EP.card : ℝ) ≤ 2 * Real.exp (-(1 / 50 : ℝ) * Real.log B) * U := by
  set L := Real.log B
  set Pmax := min (2 * P) (B ^ (1 / 10 : ℝ))
  set Q : Finset ℕ :=
    (Finset.Ioc ⌊P⌋₊ ⌊Pmax⌋₊).filter (fun p : ℕ => p.Prime ∧ p % 3 = 1)
  set S : Finset ℤ := Finset.Icc ⌈a₀⌉ ⌊a₀ + U⌋
  set r : ℝ := Real.sqrt (Real.sqrt P)
  have hB_exp : B = Real.exp L := (Real.exp_log hBpos).symm
  have hB2 : 2 ≤ B := by
    have := Real.add_one_le_exp L
    linarith only [this, hB_exp, hL]
  have hUpos : 0 < U := lt_of_lt_of_le (Real.rpow_pos_of_pos hBpos _) hU
  have hLpos : 0 < L := by linarith only [hL]
  have hL_le_L10 : L ≤ L ^ 10 := by
    calc
      L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 10 := pow_le_pow_right₀ (by linarith only [hL]) (by norm_num)
  have hL_le_P : L ≤ P := hL_le_L10.trans hP_lo
  have hP_ge : (10000 : ℝ) ≤ P := hL.trans hL_le_P
  have hPpos : 0 < P := by linarith only [hP_ge]
  have hPmax_nn : 0 ≤ Pmax := le_min (by linarith only [hPpos]) (Real.rpow_nonneg hBpos.le _)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hPpos)
  have hr2 : r ^ 2 = Real.sqrt P := Real.sq_sqrt (Real.sqrt_nonneg P)
  have hr4 : r ^ 4 = P := by
    calc
      r ^ 4 = (r ^ 2) ^ 2 := by ring
      _ = (Real.sqrt P) ^ 2 := by rw [hr2]
      _ = P := Real.sq_sqrt hPpos.le
  -- Logarithmic bounds
  have hlogL : 8 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hLpos]
    have he3 : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
    calc
      Real.exp 8 = (Real.exp 1) ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ (3 : ℝ) ^ 8 := pow_le_pow_left₀ (Real.exp_pos 1).le he3 8
      _ ≤ L := by norm_num; linarith only [hL]
  have hlog2_le : Real.log 2 ≤ 7 / 10 := by linarith only [Real.log_two_lt_d9]
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlogP_lo : 10 * Real.log L ≤ Real.log P := by
    have := Real.log_le_log (by positivity : (0 : ℝ) < L ^ 10) hP_lo
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hlogP_80 : 80 ≤ Real.log P := by linarith only [hlogP_lo, hlogL]
  have hlogP_hi : Real.log P ≤ L / 10 := by
    rw [Real.log_le_iff_le_exp hPpos]
    rw [Real.rpow_def_of_pos hBpos] at hP_hi
    convert hP_hi using 2
    ring
  have hlog2P_eq : Real.log (2 * P) = Real.log 2 + Real.log P :=
    Real.log_mul (by norm_num) hPpos.ne'
  have hlog2P_80 : 80 ≤ Real.log (2 * P) := by linarith only [hlog2P_eq, hlog2_nn, hlogP_80]
  have hlog2P_pos : 0 < Real.log (2 * P) := by linarith only [hlog2P_80]
  have hlogP_ratio : (99 / 100 : ℝ) * Real.log (2 * P) ≤ Real.log P := by
    linarith only [hlog2P_eq, hlog2_le, hlogP_80]
  have h4log2P_hi : 4 * Real.log (2 * P) ≤ (41 / 100 : ℝ) * L := by
    linarith only [hlog2P_eq, hlog2_le, hlogP_hi, hL]
  -- Choose k = ⌊L / (4 log (2 P))⌋₊
  set k : ℕ := ⌊L / (4 * Real.log (2 * P))⌋₊
  have hk2 : 2 ≤ k := by
    refine Nat.le_floor ?_
    norm_num
    rw [le_div_iff₀ (by positivity)]
    linarith only [h4log2P_hi, hL]
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk_le : (k : ℝ) ≤ L / (4 * Real.log (2 * P)) := Nat.floor_le (by positivity)
  have hk_mul_le : (k : ℝ) * (4 * Real.log (2 * P)) ≤ L :=
    (le_div_iff₀ (by positivity)).mp hk_le
  have hk_ge : L / (6 * Real.log (2 * P)) ≤ (k : ℝ) := by
    have hlt : L / (4 * Real.log (2 * P)) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hmul : L < ((k : ℝ) + 1) * (4 * Real.log (2 * P)) :=
      (div_lt_iff₀ (by positivity)).mp hlt
    have hk2r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hmul, hk2r, hlog2P_pos]
  have hk_le_L320 : (k : ℝ) ≤ L / 320 := by nlinarith only [hk_mul_le, hlog2P_80, hk_pos]
  have hk_lt_P : (k : ℝ) < P := by linarith only [hk_le_L320, hL_le_P, hLpos]
  -- Verify hypotheses of cubic_char_even_moment
  have hQ_mem : ∀ p ∈ Q, p.Prime ∧ p % 3 = 1 ∧ P < (p : ℝ) ∧ (p : ℝ) ≤ Pmax := by
    intro p hp
    simp only [Q, Finset.mem_filter, Finset.mem_Ioc] at hp
    refine ⟨hp.2.1, hp.2.2, ?_, ?_⟩
    · by_contra hle
      exact absurd (Nat.le_floor (not_lt.mp hle)) (not_le.mpr hp.1.1)
    · exact (Nat.le_floor_iff hPmax_nn).mp hp.1.2
  have hQ_hyp : ∀ p ∈ Q, p.Prime ∧ p % 3 = 1 ∧ 7 ≤ p ∧ (p : ℝ) ≤ Pmax := by
    intro p hp
    obtain ⟨hp1, hp2, hp3, hp4⟩ := hQ_mem p hp
    refine ⟨hp1, hp2, ?_, hp4⟩
    have h7 : (7 : ℝ) ≤ (p : ℝ) := by linarith only [hp3, hP_ge]
    exact_mod_cast h7
  have hPmax_pow : Pmax ^ (2 * k) ≤ B ^ (1 / 2 : ℝ) := by
    calc
      Pmax ^ (2 * k) ≤ (2 * P) ^ (2 * k) :=
        pow_le_pow_left₀ hPmax_nn (min_le_left _ _) _
      _ = Real.exp (((2 * k : ℕ) : ℝ) * Real.log (2 * P)) := by
        rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
      _ ≤ Real.exp (L / 2) := by
        apply Real.exp_le_exp.mpr
        push_cast
        linarith only [hk_mul_le]
      _ = B ^ (1 / 2 : ℝ) := by
        rw [Real.rpow_def_of_pos hBpos]
        congr 1
        ring
  obtain ⟨hdiag, hmom⟩ :=
    cubic_char_even_moment B Pmax hB2 (min_le_right _ _) Q hQ_hyp k hk1 hPmax_pow
  set D : ℝ :=
    ∑ f ∈ (Fintype.piFinset (fun _ : Fin (2 * k) => Q)).filter
        (fun f => ∀ i : Fin (2 * k),
          2 ≤ (Finset.univ.filter (fun j : Fin (2 * k) => f j = f i)).card),
      (2 : ℝ) ^ (2 * k) / (∏ i : Fin (2 * k), (f i : ℝ))
  -- Diagonal bound: D ≤ (16 k / P) ^ k
  have hD : D ≤ (16 * (k : ℝ) / P) ^ k := by
    set t : ℝ := Real.sqrt ((k : ℝ) * P) / 2
    have ht_pos : 0 < t := by positivity
    have ht2 : t ^ 2 = (k : ℝ) * P / 4 := by
      dsimp only [t]
      rw [div_pow, Real.sq_sqrt (by positivity)]
      ring
    have hD1 : D ≤ ((2 * k).factorial : ℝ) * (t ^ (2 * k))⁻¹ *
        (∏ p ∈ Q, (Real.exp (2 * t / (p : ℝ)) - 2 * t / (p : ℝ))) :=
      (hdiag t ht_pos).1.trans (hdiag t ht_pos).2
    have hsum_sq : (∑ p ∈ Q, (1 : ℝ) / (p : ℝ) ^ 2) ≤ 4 / (3 * P) := by
      have hsub : Q ⊆ Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊ := by
        intro p hp
        simp only [Q, Finset.mem_filter, Finset.mem_Ioc] at hp
        exact Finset.mem_Ioc.mpr ⟨hp.1.1, hp.1.2.trans (Nat.floor_mono (min_le_left _ _))⟩
      have h1 : (∑ p ∈ Q, (1 : ℝ) / (p : ℝ) ^ 2) ≤
          ∑ n ∈ Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊, (1 : ℝ) / (n : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      have hfloor1 : 1 ≤ ⌊P⌋₊ := Nat.le_floor (by norm_num; linarith only [hP_ge])
      have h2 := sum_Ioc_inv_sq_le ⌊P⌋₊ ⌊2 * P⌋₊ hfloor1
      have h3 : 1 / (⌊P⌋₊ : ℝ) ≤ 4 / (3 * P) := by
        have hfl_pos : (0 : ℝ) < (⌊P⌋₊ : ℝ) := by exact_mod_cast (show 0 < ⌊P⌋₊ by omega)
        have hfl_gt : P < (⌊P⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one P
        rw [div_le_div_iff₀ hfl_pos (by positivity)]
        linarith only [hfl_gt, hP_ge]
      exact (h1.trans h2).trans h3
    have hprod_nn : 0 ≤ ∏ p ∈ Q, (Real.exp (2 * t / (p : ℝ)) - 2 * t / (p : ℝ)) := by
      refine Finset.prod_nonneg fun p _ => ?_
      linarith only [Real.add_one_le_exp (2 * t / (p : ℝ))]
    have hprod : (∏ p ∈ Q, (Real.exp (2 * t / (p : ℝ)) - 2 * t / (p : ℝ))) ≤
        Real.exp (k : ℝ) := by
      calc
        (∏ p ∈ Q, (Real.exp (2 * t / (p : ℝ)) - 2 * t / (p : ℝ)))
            ≤ ∏ p ∈ Q, Real.exp (3 * t ^ 2 * ((1 : ℝ) / (p : ℝ) ^ 2)) := by
              have hnonneg : ∀ p ∈ Q,
                  (0 : ℝ) ≤ Real.exp (2 * t / (p : ℝ)) - 2 * t / (p : ℝ) := by
                intro p hp
                linarith only [Real.add_one_le_exp (2 * t / (p : ℝ))]
              have hpt : ∀ p ∈ Q, Real.exp (2 * t / (p : ℝ)) - 2 * t / (p : ℝ) ≤
                  Real.exp (3 * t ^ 2 * ((1 : ℝ) / (p : ℝ) ^ 2)) := by
                intro p hp
                have hPp : P < (p : ℝ) := (hQ_mem p hp).2.2.1
                have hppos : (0 : ℝ) < (p : ℝ) := by linarith only [hPp, hPpos]
                have hu0 : 0 ≤ 2 * t / (p : ℝ) := by positivity
                have hu1 : 2 * t / (p : ℝ) ≤ 1 := by
                  rw [div_le_one hppos]
                  have h2t : 2 * t = Real.sqrt ((k : ℝ) * P) := by dsimp only [t]; ring
                  rw [h2t]
                  have hkp : (k : ℝ) * P ≤ P ^ 2 := by nlinarith only [hk_lt_P, hPpos]
                  calc
                    Real.sqrt ((k : ℝ) * P) ≤ Real.sqrt (P ^ 2) := Real.sqrt_le_sqrt hkp
                    _ = P := Real.sqrt_sq hPpos.le
                    _ ≤ (p : ℝ) := hPp.le
                refine (exp_sub_le_exp_three_quarters_sq hu0 hu1).trans_eq ?_
                congr 1
                rw [div_pow, one_div]
                ring
              have hkey : ∀ s : Finset ℕ,
                  (∀ p ∈ s, (0 : ℝ) ≤ Real.exp (2 * t / (p : ℝ)) - 2 * t / (p : ℝ)) →
                  (∀ p ∈ s, Real.exp (2 * t / (p : ℝ)) - 2 * t / (p : ℝ) ≤
                    Real.exp (3 * t ^ 2 * ((1 : ℝ) / (p : ℝ) ^ 2))) →
                  (∏ p ∈ s, (Real.exp (2 * t / (p : ℝ)) - 2 * t / (p : ℝ))) ≤
                    ∏ p ∈ s, Real.exp (3 * t ^ 2 * ((1 : ℝ) / (p : ℝ) ^ 2)) := by
                intro s
                refine Finset.induction_on s ?_ ?_
                · intro h1 h2
                  simp
                · intro a s ha ih h1 h2
                  simp only [Finset.prod_insert ha]
                  exact (mul_le_mul_of_nonneg_right (h2 a (Finset.mem_insert_self a s))
                      (Finset.prod_nonneg fun p hp => h1 p (Finset.mem_insert_of_mem hp))).trans
                    (mul_le_mul_of_nonneg_left
                      (ih (fun p hp => h1 p (Finset.mem_insert_of_mem hp))
                        (fun p hp => h2 p (Finset.mem_insert_of_mem hp)))
                      (le_of_lt (Real.exp_pos _)))
              exact hkey Q hnonneg hpt
        _ = Real.exp (∑ p ∈ Q, 3 * t ^ 2 * ((1 : ℝ) / (p : ℝ) ^ 2)) := (Real.exp_sum _ _).symm
        _ = Real.exp (3 * t ^ 2 * ∑ p ∈ Q, (1 : ℝ) / (p : ℝ) ^ 2) := by
            rw [← Finset.mul_sum]
        _ ≤ Real.exp (3 * t ^ 2 * (4 / (3 * P))) := by
            apply Real.exp_le_exp.mpr
            exact mul_le_mul_of_nonneg_left hsum_sq (by positivity)
        _ = Real.exp (k : ℝ) := by
            congr 1
            rw [ht2]
            field_simp
    have hfac := factorial_two_mul_le k hk1
    have hD2 : D ≤ 4 * Real.sqrt (k : ℝ) * (2 * (k : ℝ) / Real.exp 1) ^ (2 * k) *
        (t ^ (2 * k))⁻¹ * Real.exp (k : ℝ) := by
      refine hD1.trans ?_
      have hmid : ((2 * k).factorial : ℝ) * (t ^ (2 * k))⁻¹ ≤
          4 * Real.sqrt (k : ℝ) * (2 * (k : ℝ) / Real.exp 1) ^ (2 * k) * (t ^ (2 * k))⁻¹ :=
        mul_le_mul_of_nonneg_right hfac (by positivity)
      exact mul_le_mul hmid hprod hprod_nn (by positivity)
    have hbase : (2 * (k : ℝ) / Real.exp 1) ^ 2 * (t ^ 2)⁻¹ * Real.exp 1 =
        (Real.exp 1)⁻¹ * (16 * (k : ℝ) / P) := by
      rw [ht2]
      have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
      have hP_ne : P ≠ 0 := hPpos.ne'
      have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      field_simp
      ring
    have hexpk : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
      rw [← Real.exp_nat_mul, mul_one]
    have halg : 4 * Real.sqrt (k : ℝ) * (2 * (k : ℝ) / Real.exp 1) ^ (2 * k) *
        (t ^ (2 * k))⁻¹ * Real.exp (k : ℝ) =
        (4 * Real.sqrt (k : ℝ) * (Real.exp (k : ℝ))⁻¹) * (16 * (k : ℝ) / P) ^ k := by
      calc
        4 * Real.sqrt (k : ℝ) * (2 * (k : ℝ) / Real.exp 1) ^ (2 * k) *
            (t ^ (2 * k))⁻¹ * Real.exp (k : ℝ)
            = 4 * Real.sqrt (k : ℝ) *
                (((2 * (k : ℝ) / Real.exp 1) ^ 2) ^ k * ((t ^ 2)⁻¹) ^ k * (Real.exp 1) ^ k) := by
              rw [pow_mul, pow_mul, inv_pow, hexpk]
              ring
        _ = 4 * Real.sqrt (k : ℝ) *
              ((2 * (k : ℝ) / Real.exp 1) ^ 2 * (t ^ 2)⁻¹ * Real.exp 1) ^ k := by
            rw [← mul_pow, ← mul_pow]
        _ = 4 * Real.sqrt (k : ℝ) * ((Real.exp 1)⁻¹ * (16 * (k : ℝ) / P)) ^ k := by
            rw [hbase]
        _ = (4 * Real.sqrt (k : ℝ) * (Real.exp (k : ℝ))⁻¹) * (16 * (k : ℝ) / P) ^ k := by
            rw [mul_pow, inv_pow, ← hexpk]
            ring
    rw [halg] at hD2
    have hcoeff : 4 * Real.sqrt (k : ℝ) * (Real.exp (k : ℝ))⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
      exact four_mul_sqrt_le_exp k hk2
    calc
      D ≤ (4 * Real.sqrt (k : ℝ) * (Real.exp (k : ℝ))⁻¹) * (16 * (k : ℝ) / P) ^ k := hD2
      _ ≤ 1 * (16 * (k : ℝ) / P) ^ k := mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = (16 * (k : ℝ) / P) ^ k := one_mul _
  -- Bound ∑_{p ∈ Q} 1 / p ≤ 1
  have hsum_inv : (∑ p ∈ Q, (1 : ℝ) / (p : ℝ)) ≤ 1 := by
    refine sum_inv_mod_three_le_one (P := P) (by linarith only [hP_ge]) fun p hp => ?_
    obtain ⟨_, hp3, hPlt, hPle⟩ := hQ_mem p hp
    exact ⟨hp3, hPlt, hPle.trans (min_le_left _ _)⟩
  -- Apply 2k-th moment bound to S
  have hS_mem : ∀ m ∈ S, (m : ℝ) ∈ Set.Icc a₀ (a₀ + U) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    exact ⟨Int.ceil_le.mp hm.1, Int.le_floor.mp hm.2⟩
  have hS_ord : Set.OrdConnected (S : Set ℤ) := by
    rw [Finset.coe_Icc]
    exact Set.ordConnected_Icc
  have hU09 : B ^ (0.9 : ℝ) ≤ U := by
    convert hU using 2
    norm_num
  have hmomS := hmom A hA a₀ U hU09 S hS_mem hS_ord
  -- Markov's inequality on EP
  have hmarkov : (EP.card : ℝ) ≤
      (Real.sqrt P) ^ k * (∑ m ∈ S, (∑ p ∈ Q, cubicTrace p (A * m) / (p : ℝ)) ^ (2 * k)) := by
    have hcard_eq : (EP.card : ℝ) = ∑ _m ∈ EP, (1 : ℝ) := by simp
    have h1 : (EP.card : ℝ) ≤
        ∑ m ∈ EP, (Real.sqrt P) ^ k * (∑ p ∈ Q, cubicTrace p (A * m) / (p : ℝ)) ^ (2 * k) := by
      rw [hcard_eq]
      refine Finset.sum_le_sum fun m hm => ?_
      have hlt : 1 < r * |∑ p ∈ Q, cubicTrace p (A * m) / (p : ℝ)| := (hEP m hm).2
      have hpow : (1 : ℝ) ≤ (r * |∑ p ∈ Q, cubicTrace p (A * m) / (p : ℝ)|) ^ (2 * k) :=
        one_le_pow₀ hlt.le
      calc
        (1 : ℝ) ≤ (r * |∑ p ∈ Q, cubicTrace p (A * m) / (p : ℝ)|) ^ (2 * k) := hpow
        _ = (r ^ 2) ^ k * (|∑ p ∈ Q, cubicTrace p (A * m) / (p : ℝ)| ^ 2) ^ k := by
            rw [mul_pow, pow_mul, pow_mul]
        _ = (Real.sqrt P) ^ k * (∑ p ∈ Q, cubicTrace p (A * m) / (p : ℝ)) ^ (2 * k) := by
            rw [hr2, sq_abs, ← pow_mul]
    rw [← Finset.mul_sum] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => (hEP m hm).1) fun m _ _ => ?_
    rw [pow_mul]
    positivity
  -- Bound the two resulting terms
  have hterm1 : 2 * (Real.sqrt P) ^ k * (16 * (k : ℝ) / P) ^ k ≤
      Real.exp (-(1 / 50 : ℝ) * L) := by
    have h16k_le_r : 16 * (k : ℝ) ≤ r := by
      refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) hr_pos.le ?_
      rw [hr4]
      have hL6 : (65536 : ℝ) ≤ L ^ 6 :=
        le_trans (by norm_num : (65536 : ℝ) ≤ (10000 : ℝ) ^ 6)
          (pow_le_pow_left₀ (by norm_num) hL 6)
      calc
        (16 * (k : ℝ)) ^ 4 ≤ (16 * L) ^ 4 :=
          pow_le_pow_left₀ (by positivity) (by linarith only [hk_le_L320, hLpos]) 4
        _ = 65536 * L ^ 4 := by ring
        _ ≤ L ^ 6 * L ^ 4 := mul_le_mul_of_nonneg_right hL6 (by positivity)
        _ = L ^ 10 := by ring
        _ ≤ P := hP_lo
    have hbase_le : Real.sqrt P * (16 * (k : ℝ) / P) ≤ r⁻¹ := by
      have hsq : Real.sqrt P * (16 * (k : ℝ) / P) = 16 * (k : ℝ) / r ^ 2 := by
        rw [hr2, eq_div_iff (Real.sqrt_pos.mpr hPpos).ne']
        calc
          Real.sqrt P * (16 * (k : ℝ) / P) * Real.sqrt P
              = (Real.sqrt P * Real.sqrt P) * (16 * (k : ℝ) / P) := by ring
          _ = P * (16 * (k : ℝ) / P) := by rw [Real.mul_self_sqrt hPpos.le]
          _ = 16 * (k : ℝ) := mul_div_cancel₀ _ hPpos.ne'
      rw [hsq, div_le_iff₀ (by positivity)]
      calc
        16 * (k : ℝ) ≤ r := h16k_le_r
        _ = r⁻¹ * r ^ 2 := by
            have := hr_pos.ne'
            field_simp
    have hrinv : r⁻¹ = Real.exp (-(Real.log P / 4)) := by
      rw [Real.exp_neg]
      congr 1
      rw [← Real.exp_log hr_pos]
      congr 1
      dsimp only [r]
      rw [Real.log_sqrt (Real.sqrt_nonneg P), Real.log_sqrt hPpos.le]
      ring
    have hklogP : (99 / 2400 : ℝ) * L ≤ (k : ℝ) * (Real.log P / 4) := by
      have h1 : (L / (6 * Real.log (2 * P))) * ((99 / 100 : ℝ) * Real.log (2 * P)) ≤
          (k : ℝ) * Real.log P :=
        mul_le_mul hk_ge hlogP_ratio (by positivity) hk_pos.le
      have h2 : (L / (6 * Real.log (2 * P))) * ((99 / 100 : ℝ) * Real.log (2 * P)) =
          (99 / 600 : ℝ) * L := by
        have := hlog2P_pos.ne'
        field_simp
        ring
      linarith only [h1, h2]
    calc
      2 * (Real.sqrt P) ^ k * (16 * (k : ℝ) / P) ^ k
          = 2 * (Real.sqrt P * (16 * (k : ℝ) / P)) ^ k := by rw [mul_assoc, ← mul_pow]
      _ ≤ 2 * (r⁻¹) ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase_le k) (by norm_num)
      _ = Real.exp (Real.log 2) * Real.exp ((k : ℝ) * (-(Real.log P / 4))) := by
          rw [Real.exp_log (by norm_num : (0 : ℝ) < 2), hrinv, ← Real.exp_nat_mul]
      _ = Real.exp (Real.log 2 - (k : ℝ) * (Real.log P / 4)) := by
          rw [← Real.exp_add]
          ring_nf
      _ ≤ Real.exp (-(1 / 50 : ℝ) * L) := by
          apply Real.exp_le_exp.mpr
          linarith only [hlog2_le, hklogP, hL]
  have hterm2 : (Real.sqrt P) ^ k * (8 : ℝ) ^ k * B ^ (-0.65 : ℝ) * L ≤
      Real.exp (-(1 / 50 : ℝ) * L) := by
    have hsqrtP_pow : (Real.sqrt P) ^ k ≤ Real.exp (L / 8) := by
      have heq : (Real.sqrt P) ^ k = Real.exp ((k : ℝ) * (Real.log P / 2)) := by
        rw [Real.exp_nat_mul, ← Real.log_sqrt hPpos.le, Real.exp_log (Real.sqrt_pos.mpr hPpos)]
      rw [heq]
      apply Real.exp_le_exp.mpr
      have : (k : ℝ) * Real.log P ≤ (k : ℝ) * Real.log (2 * P) :=
        mul_le_mul_of_nonneg_left (by linarith only [hlog2P_eq, hlog2_nn]) hk_pos.le
      linarith only [this, hk_mul_le]
    have h8_pow : (8 : ℝ) ^ k ≤ Real.exp ((1 / 100 : ℝ) * L) := by
      have heq : (8 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 8) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 8)]
      have hlog8 : Real.log 8 = 3 * Real.log 2 := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
        norm_num
      rw [heq, hlog8]
      apply Real.exp_le_exp.mpr
      nlinarith only [hk_le_L320, hlog2_le, hk_pos, hLpos]
    have hL_exp : L ≤ Real.exp (L / 10) := by
      have h2 := pow_div_fact_le_exp (x := L / 10) (by positivity) 2
      norm_num [Nat.factorial] at h2
      nlinarith only [h2, hL]
    have hB065 : B ^ (-0.65 : ℝ) = Real.exp (-0.65 * L) := by
      rw [Real.rpow_def_of_pos hBpos]
      congr 1
      ring
    calc
      (Real.sqrt P) ^ k * (8 : ℝ) ^ k * B ^ (-0.65 : ℝ) * L
          ≤ Real.exp (L / 8) * Real.exp ((1 / 100 : ℝ) * L) *
              Real.exp (-0.65 * L) * Real.exp (L / 10) := by
            rw [hB065]
            have h12 : (Real.sqrt P) ^ k * (8 : ℝ) ^ k ≤
                Real.exp (L / 8) * Real.exp ((1 / 100 : ℝ) * L) :=
              mul_le_mul hsqrtP_pow h8_pow (by positivity) (by positivity)
            have h123 : (Real.sqrt P) ^ k * (8 : ℝ) ^ k * Real.exp (-0.65 * L) ≤
                Real.exp (L / 8) * Real.exp ((1 / 100 : ℝ) * L) * Real.exp (-0.65 * L) :=
              mul_le_mul_of_nonneg_right h12 (by positivity)
            exact mul_le_mul h123 hL_exp hLpos.le (by positivity)
      _ = Real.exp (L / 8 + (1 / 100 : ℝ) * L + (-0.65 * L) + L / 10) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (-(1 / 50 : ℝ) * L) := by
            apply Real.exp_le_exp.mpr
            linarith only [hLpos]
  -- Combine Markov and the moment bound
  have h2pow : (2 : ℝ) ^ k * (2 * ∑ p ∈ Q, (1 : ℝ) / (p : ℝ)) ^ (2 * k) ≤ (8 : ℝ) ^ k := by
    have h1 : (2 * ∑ p ∈ Q, (1 : ℝ) / (p : ℝ)) ^ (2 * k) ≤ (2 : ℝ) ^ (2 * k) :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hsum_inv]) _
    calc
      (2 : ℝ) ^ k * (2 * ∑ p ∈ Q, (1 : ℝ) / (p : ℝ)) ^ (2 * k)
          ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ (2 * k) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (2 : ℝ) ^ k * (4 : ℝ) ^ k := by rw [pow_mul]; norm_num
      _ = (8 : ℝ) ^ k := by rw [← mul_pow]; norm_num
  have hsum_le : (∑ m ∈ S, (∑ p ∈ Q, cubicTrace p (A * m) / (p : ℝ)) ^ (2 * k)) ≤
      (2 * (16 * (k : ℝ) / P) ^ k + (8 : ℝ) ^ k * B ^ (-0.65 : ℝ) * L) * U := by
    have hm' : (∑ m ∈ S, (∑ p ∈ Q, cubicTrace p (A * m) / (p : ℝ)) ^ (2 * k)) ≤
        (2 * D + (2 : ℝ) ^ k * B ^ (-0.65 : ℝ) * L *
          (2 * ∑ p ∈ Q, (1 : ℝ) / (p : ℝ)) ^ (2 * k)) * U := by
      rw [one_div, inv_mul_le_iff₀ hUpos] at hmomS
      exact hmomS.trans_eq (mul_comm U _)
    refine hm'.trans (mul_le_mul_of_nonneg_right ?_ hUpos.le)
    have hD' : 2 * D ≤ 2 * (16 * (k : ℝ) / P) ^ k := by linarith only [hD]
    have hoff : (2 : ℝ) ^ k * B ^ (-0.65 : ℝ) * L *
        (2 * ∑ p ∈ Q, (1 : ℝ) / (p : ℝ)) ^ (2 * k) ≤
        (8 : ℝ) ^ k * B ^ (-0.65 : ℝ) * L := by
      have hre : (2 : ℝ) ^ k * B ^ (-0.65 : ℝ) * L *
          (2 * ∑ p ∈ Q, (1 : ℝ) / (p : ℝ)) ^ (2 * k) =
          ((2 : ℝ) ^ k * (2 * ∑ p ∈ Q, (1 : ℝ) / (p : ℝ)) ^ (2 * k)) *
            (B ^ (-0.65 : ℝ) * L) := by ring
      rw [hre, mul_assoc ((8 : ℝ) ^ k)]
      exact mul_le_mul_of_nonneg_right h2pow (by positivity)
    linarith only [hD', hoff]
  calc
    (EP.card : ℝ) ≤ (Real.sqrt P) ^ k *
        ((2 * (16 * (k : ℝ) / P) ^ k + (8 : ℝ) ^ k * B ^ (-0.65 : ℝ) * L) * U) :=
      hmarkov.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
    _ = (2 * (Real.sqrt P) ^ k * (16 * (k : ℝ) / P) ^ k +
          (Real.sqrt P) ^ k * (8 : ℝ) ^ k * B ^ (-0.65 : ℝ) * L) * U := by ring
    _ ≤ (2 * Real.exp (-(1 / 50 : ℝ) * L)) * U := by
      refine mul_le_mul_of_nonneg_right ?_ hUpos.le
      linarith only [hterm1, hterm2]

theorem cubic_exp_moment_tail :
    ∃ C : ℝ, 0 < C ∧
      ∀ B : ℝ, 0 < B → 10000 ≤ Real.log B →
      ∀ A : ℤ, A ≠ 0 →
      ∀ a₀ U : ℝ, B ^ (9 / 10 : ℝ) ≤ U →
        ∃ E : Finset ℤ,
          E ⊆ Finset.Icc ⌈a₀⌉ ⌊a₀ + U⌋ ∧
          (∑ m ∈ E, Real.exp (cubicCharSum B (A * m))) ≤ C * U ∧
          ∀ m ∈ Finset.Icc ⌈a₀⌉ ⌊a₀ + U⌋ \ E, |cubicCharS2 B (A * m)| ≤ C := by
  classical
  refine ⟨1, by norm_num, ?_⟩
  intro B hBpos hL A hA a₀ U hU
  set L := Real.log B
  set Z₁ := cubicCharCutoff B
  set W := B ^ (1 / 10 : ℝ)
  set S : Finset ℤ := Finset.Icc ⌈a₀⌉ ⌊a₀ + U⌋
  have hLpos : 0 < L := by linarith only [hL]
  have hZ1_eq : Z₁ = L ^ 10 := rfl
  have hZ1_ge : (10000 : ℝ) ^ 10 ≤ Z₁ := by
    rw [hZ1_eq]
    exact pow_le_pow_left₀ (by norm_num) hL 10
  have hZ1_pos : 0 < Z₁ := by positivity
  have hW_eq : W = Real.exp (L / 10) := by
    dsimp only [W]
    rw [Real.rpow_def_of_pos hBpos]
    congr 1
    ring
  have hW_ge : 1001 ≤ W := by
    rw [hW_eq]
    linarith only [Real.add_one_le_exp (L / 10), hL]
  have hW_pos : 0 < W := by linarith only [hW_ge]
  have hU_pos : 0 < U := lt_of_lt_of_le (Real.rpow_pos_of_pos hBpos _) hU
  let P : ℕ → ℝ := fun j => (2 : ℝ) ^ j * Z₁
  let Js : Finset ℕ := (Finset.range (⌊L⌋₊ + 1)).filter (fun j => P j ≤ W)
  let Q : ℕ → Finset ℕ := fun j =>
    (Finset.Ioc ⌊P j⌋₊ ⌊min (2 * P j) W⌋₊).filter (fun p : ℕ => p.Prime ∧ p % 3 = 1)
  let S2P : ℕ → ℤ → ℝ := fun j m => ∑ p ∈ Q j, cubicTrace p m / (p : ℝ)
  let EP : ℕ → Finset ℤ := fun j =>
    S.filter (fun m => 1 < Real.sqrt (Real.sqrt (P j)) * |S2P j (A * m)|)
  let E : Finset ℤ := Js.biUnion EP
  have hP_pos : ∀ j, 0 < P j := fun j => by dsimp only [P]; positivity
  have hP_ge_Z1 : ∀ j, Z₁ ≤ P j := fun j => by
    dsimp only [P]
    have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    nlinarith only [this, hZ1_pos]
  have hP_succ : ∀ j, P (j + 1) = 2 * P j := fun j => by
    dsimp only [P]
    rw [pow_succ]
    ring
  have hP_gt_W : ∀ j : ℕ, L < (j : ℝ) → W < P j := by
    intro j hj
    have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have hZ1_1 : (1 : ℝ) ≤ Z₁ := by
      rw [hZ1_eq]
      exact one_le_pow₀ (by linarith only [hL])
    calc
      W = Real.exp (L / 10) := hW_eq
      _ < Real.exp ((j : ℝ) * Real.log 2) := by
          apply Real.exp_lt_exp.mpr
          nlinarith only [hj, hlog2, hLpos]
      _ = (2 : ℝ) ^ j := by
          rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      _ ≤ (2 : ℝ) ^ j * Z₁ := by
          nlinarith only [hZ1_1, pow_pos (by norm_num : (0 : ℝ) < 2) j]
  -- Dyadic partition of the prime range for S_2
  have hQ_eq :
      (Finset.Ioc ⌊Z₁⌋₊ ⌊W⌋₊).filter (fun p : ℕ => p.Prime ∧ p % 3 = 1) = Js.biUnion Q := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_biUnion, Js, Q, Finset.mem_range]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hp, hp3⟩
      have hZ1_lt : Z₁ < (p : ℝ) := by
        by_contra hle
        exact absurd (Nat.le_floor (not_lt.mp hle)) (not_le.mpr hlo)
      have hp_le_W : (p : ℝ) ≤ W := (Nat.le_floor_iff hW_pos.le).mp hhi
      let Tj : Finset ℕ := (Finset.range (⌊L⌋₊ + 1)).filter (fun j => P j < (p : ℝ))
      have h0 : 0 ∈ Tj := by
        simp only [Tj, Finset.mem_filter, Finset.mem_range, P, pow_zero, one_mul]
        exact ⟨Nat.succ_pos _, hZ1_lt⟩
      let j := Tj.max' ⟨0, h0⟩
      have hj_mem : j ∈ Tj := Finset.max'_mem Tj ⟨0, h0⟩
      simp only [Tj, Finset.mem_filter, Finset.mem_range] at hj_mem
      have hp_le_2P : (p : ℝ) ≤ 2 * P j := by
        by_contra hgt
        have hgt' : 2 * P j < (p : ℝ) := not_le.mp hgt
        have hPsucc_le : P (j + 1) ≤ W := by
          rw [hP_succ]
          linarith only [hgt', hp_le_W]
        have hj1_le_L : ((j + 1 : ℕ) : ℝ) ≤ L := by
          by_contra hgtL
          exact absurd (hP_gt_W (j + 1) (not_le.mp hgtL)) (not_lt.mpr hPsucc_le)
        have hj1_mem : j + 1 ∈ Tj := by
          simp only [Tj, Finset.mem_filter, Finset.mem_range]
          exact ⟨Nat.lt_succ_of_le (Nat.le_floor hj1_le_L), by rwa [hP_succ]⟩
        have := Finset.le_max' Tj (j + 1) hj1_mem
        omega
      refine ⟨j, ⟨hj_mem.1, hj_mem.2.le.trans hp_le_W⟩, ⟨?_, ?_⟩, hp, hp3⟩
      · exact (Nat.floor_lt (hP_pos j).le).mpr hj_mem.2
      · exact Nat.le_floor (le_min hp_le_2P hp_le_W)
    · rintro ⟨j, ⟨_, _⟩, ⟨hlo, hhi⟩, hp, hp3⟩
      refine ⟨⟨?_, ?_⟩, hp, hp3⟩
      · exact lt_of_le_of_lt (Nat.floor_mono (hP_ge_Z1 j)) hlo
      · exact hhi.trans (Nat.floor_mono (min_le_right _ _))
  have hQ_disj : (Js : Set ℕ).PairwiseDisjoint Q := by
    intro j₁ _ j₂ _ hne
    change Disjoint (Q j₁) (Q j₂)
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Q, Finset.mem_filter, Finset.mem_Ioc] at hp₁ hp₂
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hp1_le : (p : ℝ) ≤ 2 * P j₁ :=
        ((Nat.le_floor_iff (le_min (by linarith only [hP_pos j₁]) hW_pos.le)).mp hp₁.1.2).trans
          (min_le_left _ _)
      have hp2_gt : P j₂ < (p : ℝ) := by
        by_contra hle
        exact absurd (Nat.le_floor (not_lt.mp hle)) (not_le.mpr hp₂.1.1)
      have h2P_le : 2 * P j₁ ≤ P j₂ := by
        rw [← hP_succ]
        dsimp only [P]
        have : (2 : ℝ) ^ (j₁ + 1) ≤ (2 : ℝ) ^ j₂ :=
          pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hlt)
        exact mul_le_mul_of_nonneg_right this hZ1_pos.le
      linarith only [hp1_le, hp2_gt, h2P_le]
    · have hp2_le : (p : ℝ) ≤ 2 * P j₂ :=
        ((Nat.le_floor_iff (le_min (by linarith only [hP_pos j₂]) hW_pos.le)).mp hp₂.1.2).trans
          (min_le_left _ _)
      have hp1_gt : P j₁ < (p : ℝ) := by
        by_contra hle
        exact absurd (Nat.le_floor (not_lt.mp hle)) (not_le.mpr hp₁.1.1)
      have h2P_le : 2 * P j₂ ≤ P j₁ := by
        rw [← hP_succ]
        dsimp only [P]
        have : (2 : ℝ) ^ (j₂ + 1) ≤ (2 : ℝ) ^ j₁ :=
          pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hlt)
        exact mul_le_mul_of_nonneg_right this hZ1_pos.le
      linarith only [hp2_le, hp1_gt, h2P_le]
  have hS2_decomp : ∀ m : ℤ, cubicCharS2 B m = ∑ j ∈ Js, S2P j m := by
    intro m
    unfold cubicCharS2
    change (∑ p ∈ (Finset.Ioc ⌊Z₁⌋₊ ⌊W⌋₊).filter (fun p : ℕ => p.Prime ∧ p % 3 = 1),
      cubicTrace p m / (p : ℝ)) = _
    rw [hQ_eq, Finset.sum_biUnion hQ_disj]
  have hJs_card : (Js.card : ℝ) ≤ 2 * L := by
    have h1 : Js.card ≤ ⌊L⌋₊ + 1 := by
      calc
        Js.card ≤ (Finset.range (⌊L⌋₊ + 1)).card := Finset.card_filter_le _ _
        _ = ⌊L⌋₊ + 1 := Finset.card_range _
    have h2 : (Js.card : ℝ) ≤ (⌊L⌋₊ : ℝ) + 1 := by exact_mod_cast h1
    have h3 : (⌊L⌋₊ : ℝ) ≤ L := Nat.floor_le hLpos.le
    linarith only [h2, h3, hL]
  refine ⟨E, ?_, ?_, ?_⟩
  · -- E ⊆ S
    exact Finset.biUnion_subset.mpr (fun j _ => Finset.filter_subset _ _)
  · -- ∑ m ∈ E, exp(S_B(A * m)) ≤ 1 * U
    have hexp_pt : ∀ m : ℤ, Real.exp (cubicCharSum B (A * m)) ≤ 9 * L ^ 2 := by
      intro m
      have hSB : cubicCharSum B (A * m) ≤ 2 * Real.log L + 2 := by
        calc
          cubicCharSum B (A * m)
              ≤ ∑ p ∈ (Finset.Icc 7 ⌊W⌋₊).filter (fun p : ℕ => p.Prime ∧ p % 3 = 1),
                  2 * ((1 : ℝ) / (p : ℝ)) := by
                refine Finset.sum_le_sum fun p hp => ?_
                have ⟨hp1, hp3⟩ := (Finset.mem_filter.mp hp).2
                have htr : cubicTrace p (A * m) ≤ 2 :=
                  (le_abs_self _).trans ((cubic_trace_props hp1 hp3).2.1 (A * m)).2.2.1
                have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp1.pos
                rw [mul_one_div]
                exact div_le_div_of_nonneg_right htr hppos.le
          _ = 2 * ∑ p ∈ (Finset.Icc 7 ⌊W⌋₊).filter (fun p : ℕ => p.Prime ∧ p % 3 = 1),
                (1 : ℝ) / (p : ℝ) := by rw [← Finset.mul_sum]
          _ ≤ 2 * ∑ p ∈ (Finset.Icc 7 ⌊W⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
              intro p hp
              simp only [Finset.mem_filter] at hp ⊢
              exact ⟨hp.1, hp.2.1⟩
          _ ≤ 2 * (Real.log (Real.log (W + 10)) + 1) := by
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              exact sum_inv_prime_explicit.1 W (by linarith only [hW_ge])
          _ ≤ 2 * (Real.log L + 1) := by
              have hW10_le_B : W + 10 ≤ B := by
                have hB_W10 : B = W ^ 10 := by
                  rw [hW_eq, ← Real.exp_nat_mul]
                  convert (Real.exp_log hBpos).symm using 2
                  ring
                rw [hB_W10]
                have hW2 : W ^ 2 ≤ W ^ 10 :=
                  pow_le_pow_right₀ (by linarith only [hW_ge]) (by norm_num)
                nlinarith only [hW2, hW_ge]
              have hlog_pos : 0 < Real.log (W + 10) := Real.log_pos (by linarith only [hW_ge])
              have hlog_le : Real.log (W + 10) ≤ L :=
                Real.log_le_log (by linarith only [hW_ge]) hW10_le_B
              have hloglog : Real.log (Real.log (W + 10)) ≤ Real.log L :=
                Real.log_le_log hlog_pos hlog_le
              linarith only [hloglog]
          _ = 2 * Real.log L + 2 := by ring
      calc
        Real.exp (cubicCharSum B (A * m)) ≤ Real.exp (2 * Real.log L + 2) :=
          Real.exp_le_exp.mpr hSB
        _ = Real.exp (2 * Real.log L) * Real.exp 2 := Real.exp_add _ _
        _ = L ^ 2 * Real.exp 2 := by
            rw [show (2 : ℝ) * Real.log L = ((2 : ℕ) : ℝ) * Real.log L by norm_num,
              Real.exp_nat_mul, Real.exp_log hLpos]
        _ ≤ L ^ 2 * 9 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have he3 : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
            nlinarith only [he3, Real.exp_pos 1]
        _ = 9 * L ^ 2 := by ring
    have hE_card : (E.card : ℝ) ≤ 4 * L * Real.exp (-(1 / 50 : ℝ) * L) * U := by
      have h1 : (E.card : ℝ) ≤ ∑ j ∈ Js, ((EP j).card : ℝ) := by
        rw [← Nat.cast_sum]
        exact_mod_cast Finset.card_biUnion_le
      calc
        (E.card : ℝ) ≤ ∑ j ∈ Js, ((EP j).card : ℝ) := h1
        _ ≤ ∑ _j ∈ Js, 2 * Real.exp (-(1 / 50 : ℝ) * L) * U := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hPj_hi : P j ≤ W := (Finset.mem_filter.mp hj).2
            exact dyadic_bad_card_le hBpos hL hA hU (hP_ge_Z1 j) hPj_hi
              (fun m hm => Finset.mem_filter.mp hm)
        _ = (Js.card : ℝ) * (2 * Real.exp (-(1 / 50 : ℝ) * L) * U) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * L) * (2 * Real.exp (-(1 / 50 : ℝ) * L) * U) :=
            mul_le_mul_of_nonneg_right hJs_card (by positivity)
        _ = 4 * L * Real.exp (-(1 / 50 : ℝ) * L) * U := by ring
    have h36 : 36 * L ^ 3 ≤ Real.exp ((1 / 50 : ℝ) * L) := by
      have h9 := pow_div_fact_le_exp (x := (1 / 50 : ℝ) * L) (by positivity) 9
      refine le_trans ?_ h9
      rw [le_div_iff₀ (by positivity)]
      have hfact : ((9 : ℕ).factorial : ℝ) = 362880 := by norm_num [Nat.factorial]
      rw [hfact]
      have hL6 : (10000 : ℝ) ^ 6 ≤ L ^ 6 := pow_le_pow_left₀ (by norm_num) hL 6
      have hnum : (36 : ℝ) * 362880 ≤ (1 / 50 : ℝ) ^ 9 * (10000 : ℝ) ^ 6 := by norm_num
      have hcoeff : (36 : ℝ) * 362880 ≤ (1 / 50 : ℝ) ^ 9 * L ^ 6 :=
        hnum.trans (mul_le_mul_of_nonneg_left hL6 (by positivity))
      calc
        36 * L ^ 3 * 362880 = (36 * 362880) * L ^ 3 := by ring
        _ ≤ ((1 / 50 : ℝ) ^ 9 * L ^ 6) * L ^ 3 :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
        _ = ((1 / 50 : ℝ) * L) ^ 9 := by ring
    have h36_le_one : 36 * L ^ 3 * Real.exp (-(1 / 50 : ℝ) * L) ≤ 1 := by
      rw [show -(1 / 50 : ℝ) * L = -((1 / 50 : ℝ) * L) by ring, Real.exp_neg,
        mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
      exact h36
    calc
      (∑ m ∈ E, Real.exp (cubicCharSum B (A * m)))
          ≤ ∑ _m ∈ E, 9 * L ^ 2 := Finset.sum_le_sum (fun m _ => hexp_pt m)
      _ = (E.card : ℝ) * (9 * L ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * L * Real.exp (-(1 / 50 : ℝ) * L) * U) * (9 * L ^ 2) :=
          mul_le_mul_of_nonneg_right hE_card (by positivity)
      _ = (36 * L ^ 3 * Real.exp (-(1 / 50 : ℝ) * L)) * U := by ring
      _ ≤ 1 * U := mul_le_mul_of_nonneg_right h36_le_one hU_pos.le
  · -- ∀ m ∈ S \ E, |S_2(A * m)| ≤ 1
    intro m hm
    rw [Finset.mem_sdiff] at hm
    obtain ⟨hmS, hmnotE⟩ := hm
    rw [hS2_decomp (A * m)]
    set r0 := Real.sqrt (Real.sqrt Z₁)
    have hr0_pos : 0 < r0 := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hZ1_pos)
    have h2L_le_r0 : 2 * L ≤ r0 := by
      refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) hr0_pos.le ?_
      have hr04 : r0 ^ 4 = Z₁ := by
        calc
          r0 ^ 4 = (r0 ^ 2) ^ 2 := by ring
          _ = (Real.sqrt Z₁) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg Z₁)]
          _ = Z₁ := Real.sq_sqrt hZ1_pos.le
      rw [hr04, hZ1_eq]
      have hL6 : (16 : ℝ) ≤ L ^ 6 :=
        le_trans (by norm_num : (16 : ℝ) ≤ (10000 : ℝ) ^ 6)
          (pow_le_pow_left₀ (by norm_num) hL 6)
      calc
        (2 * L) ^ 4 = 16 * L ^ 4 := by ring
        _ ≤ L ^ 6 * L ^ 4 := mul_le_mul_of_nonneg_right hL6 (by positivity)
        _ = L ^ 10 := by ring
    calc
      |∑ j ∈ Js, S2P j (A * m)| ≤ ∑ j ∈ Js, |S2P j (A * m)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Js, r0⁻¹ := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hmnotEP : m ∉ EP j := fun hmem =>
            hmnotE (Finset.mem_biUnion.mpr ⟨j, hj, hmem⟩)
          have hle1 : Real.sqrt (Real.sqrt (P j)) * |S2P j (A * m)| ≤ 1 := by
            simp only [EP, Finset.mem_filter, not_and, not_lt] at hmnotEP
            exact hmnotEP hmS
          have hr0_le : r0 ≤ Real.sqrt (Real.sqrt (P j)) :=
            Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (hP_ge_Z1 j))
          have hmul_le : r0 * |S2P j (A * m)| ≤ 1 :=
            (mul_le_mul_of_nonneg_right hr0_le (abs_nonneg _)).trans hle1
          rw [← one_div, le_div_iff₀ hr0_pos, mul_comm]
          exact hmul_le
      _ = (Js.card : ℝ) * r0⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ r0 * r0⁻¹ := mul_le_mul_of_nonneg_right (hJs_card.trans h2L_le_r0) (by positivity)
      _ = 1 := mul_inv_cancel₀ hr0_pos.ne'

end Cl3SecondMoment
end
