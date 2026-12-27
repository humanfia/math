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
import Formal.Cl3SecondMoment.D_v1_zero_tuple
import Formal.Cl3SecondMoment.L1_divisor_bound
import Formal.Cl3SecondMoment.L1_mult_ineq
import Formal.Cl3SecondMoment.L1_harmonic_and_power_sums
import Formal.Cl3SecondMoment.L4_1_red
import Formal.Cl3SecondMoment.L4_1_hensel
import Formal.Cl3SecondMoment.D_cl_torsion
import Formal.Cl3SecondMoment.D_ideal_prim_conj
import Formal.Cl3SecondMoment.D_imag_quad
import Formal.Cl3SecondMoment.D_minkowski_red_ideal
import Formal.Cl3SecondMoment.D_neg_fund_disc
import Formal.Cl3SecondMoment.D_rank2_datum
import Formal.Cl3SecondMoment.D_rank2_pair

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

/-!
# Proof of `v1_zero_case2`

We follow Proposition 4.1 (Case 2) of the paper:
1. Reduce by $S_3$-symmetry (factor $6$) to the canonical $(2, 3)$ triggers.
2. Fix a base $7$-tuple $(d_2, d_3, d_4, m_2', m_3', q_2', q_3')$ and bound the $(q_4', m_4')$
   fiber via $q_4' \mid (X_2' - X_3')$, the divisor bound, and `v1_zero_m4_residue_classes`.
3. Sum the main term over all valid base $7$-tuples, and sum the $+1$ term separately for
   each of the five canonical triggers.
-/

private lemma lt_of_mul3_lt {a b c M : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (h : a * b * c < M) : a < M := by
  have hbc : 1 ≤ b * c := by nlinarith
  have hle : a ≤ a * (b * c) := by nlinarith
  linarith [show a * (b * c) = a * b * c by ring]

private lemma lt_of_mul4_lt {a b c d M : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (h : a * b * c * d < M) : a < M := by
  have hbc : 1 ≤ b * c := by nlinarith
  have hbcd : 1 ≤ b * c * d := by nlinarith
  have hle : a ≤ a * (b * c * d) := by nlinarith
  linarith [show a * (b * c * d) = a * b * c * d by ring]

private lemma one_add_log_le_rpow {B X : ℝ} (hB : 100 < B) (hX0 : 0 < X) (hX : X ≤ B ^ 2) :
    1 + Real.log X ≤ 20001 * B ^ ((1 / 10000 : ℝ)) := by
  have hBpos : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have hBp : 1 ≤ B ^ ((1 / 10000 : ℝ)) := Real.one_le_rpow hB1 (by norm_num)
  have hlogX : Real.log X ≤ Real.log (B ^ 2) := Real.log_le_log hX0 hX
  have hlogB2 : Real.log (B ^ 2) = 20000 * Real.log (B ^ ((1 / 10000 : ℝ))) := by
    rw [Real.log_pow, Real.log_rpow hBpos]
    push_cast
    ring
  have hlog_step : Real.log (B ^ ((1 / 10000 : ℝ))) ≤ B ^ ((1 / 10000 : ℝ)) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hBpos (1 / 10000 : ℝ))
    linarith
  linarith

private lemma sum_inv_nat_le {B : ℝ} (hB : 100 < B) :
    ∑ n ∈ Finset.Icc 1 ⌊2 * B⌋₊, (1 : ℝ) / (n : ℝ) ≤ 20001 * B ^ ((1 / 10000 : ℝ)) := by
  have h1 := (harmonic_and_power_sum_bounds.1 (2 * B) (by linarith)).2
  have h2 := one_add_log_le_rpow hB (X := 2 * B) (by linarith) (by nlinarith)
  linarith

private lemma sum_inv_sq_le_two_sub (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 2 - 1 / (N : ℝ) := by
  induction N with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp
      norm_num
    | succ m =>
      have hm : 1 ≤ m + 1 := by omega
      have hsplit : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hih := ih hm
      have hpos1 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
      have hpos2 : (0 : ℝ) < (m + 2 : ℕ) := by positivity
      have hstep : (1 : ℝ) / (((m + 2 : ℕ) : ℝ) ^ 2) ≤
          1 / ((m + 1 : ℕ) : ℝ) - 1 / ((m + 2 : ℕ) : ℝ) := by
        have hdiff : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 / ((m + 2 : ℕ) : ℝ) =
            1 / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) := by
          field_simp
          push_cast
          ring
        rw [hdiff]
        apply one_div_le_one_div_of_le (mul_pos hpos1 hpos2)
        have hle : ((m + 1 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : m + 1 ≤ m + 2)
        nlinarith
      linarith

private lemma sum_inv_sq_le_two (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 2 := by
  cases N with
  | zero => simp
  | succ k =>
    have h := sum_inv_sq_le_two_sub (k + 1) (by omega)
    have hpos : (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by positivity
    linarith

private lemma finset_sum_rpow_tail_le {α Y : ℝ} (hα : 1 < α) (hY : 1 ≤ Y)
    (s : Finset ℕ) (hs : ∀ n ∈ s, Y < (n : ℝ)) :
    ∑ n ∈ s, (n : ℝ) ^ (-α) ≤ (α / (α - 1)) * Y ^ (1 - α) := by
  have hbound := harmonic_and_power_sum_bounds.2.2.1 α hα
  have hsumm : Summable (fun m : {n : ℕ // Y < (n : ℝ)} => (m.1 : ℝ) ^ (-α)) :=
    hbound.1.subtype _
  let emb : {n : ℕ // n ∈ s} ↪ {n : ℕ // Y < (n : ℝ)} :=
    ⟨fun x => ⟨x.1, hs x.1 x.2⟩, fun a b h =>
      Subtype.ext (congrArg (fun z : {n : ℕ // Y < (n : ℝ)} => z.1) h)⟩
  let s' : Finset {n : ℕ // Y < (n : ℝ)} := s.attach.map emb
  have hsum_eq : ∑ n ∈ s, (n : ℝ) ^ (-α) = ∑ m ∈ s', (m.1 : ℝ) ^ (-α) := by
    rw [Finset.sum_map]
    conv_lhs => rw [← Finset.sum_attach s (fun n => (n : ℝ) ^ (-α))]
    rfl
  rw [hsum_eq]
  calc
    ∑ m ∈ s', (m.1 : ℝ) ^ (-α)
      ≤ ∑' m : {n : ℕ // Y < (n : ℝ)}, (m.1 : ℝ) ^ (-α) :=
        hsumm.sum_le_tsum s' (fun m _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ ≤ (α / (α - 1)) * Y ^ (1 - α) := hbound.2 Y hY

private lemma sum_tau_Icc_le {B X : ℝ} (hB : 100 < B) (hX0 : 0 < X) (hX : X ≤ B ^ 2) :
    ∑ m ∈ Finset.Icc 1 ⌊X⌋₊, (tau m : ℝ) ≤ X * (20001 * B ^ ((1 / 10000 : ℝ))) := by
  by_cases hX1 : 1 ≤ X
  · have h1 := (harmonic_and_power_sum_bounds.2.2.2 X hX1).1
    have h2 := one_add_log_le_rpow hB hX0 hX
    calc
      ∑ m ∈ Finset.Icc 1 ⌊X⌋₊, (tau m : ℝ) ≤ X * (1 + Real.log X) := h1
      _ ≤ X * (20001 * B ^ ((1 / 10000 : ℝ))) := by
        exact mul_le_mul_of_nonneg_left h2 hX0.le
  · push Not at hX1
    have hfl : ⌊X⌋₊ = 0 := Nat.floor_eq_zero.mpr hX1
    rw [hfl]
    simp only [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty]
    have hBpos : 0 < B := by linarith
    positivity

private lemma card_mul_le_sum_tau (K : ℕ) (s : Finset (ℕ × ℕ))
    (hs : ∀ p ∈ s, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 * p.2 ≤ K) :
    s.card ≤ ∑ m ∈ Finset.Icc 1 K, tau m := by
  classical
  have hmaps : ∀ p ∈ s, p.1 * p.2 ∈ Finset.Icc 1 K := by
    intro p hp
    rcases hs p hp with ⟨h1, h2, h3⟩
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos h1 h2, h3⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  apply Finset.sum_le_sum
  intro m hm
  have hm_pos : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hm_ne : m ≠ 0 := by omega
  change (s.filter (fun p => p.1 * p.2 = m)).card ≤ m.divisors.card
  refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter] at hp
    exact Nat.mem_divisors.mpr ⟨⟨p.2, hp.2.symm⟩, hm_ne⟩
  · intro p hp q hq hpq
    simp only [Finset.mem_coe, Finset.mem_filter] at hp hq
    have hp1 : 0 < p.1 := (hs p hp.1).1
    have h2 : p.2 = q.2 := by
      have heq : p.1 * p.2 = p.1 * q.2 := by rw [hp.2, ← hq.2, hpq]
      exact Nat.eq_of_mul_eq_mul_left hp1 heq
    exact Prod.ext hpq h2

private lemma sum_inv_sqrt_mul_le (K : ℕ) (s : Finset (ℕ × ℕ))
    (hs : ∀ p ∈ s, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 * p.2 ≤ K) :
    ∑ p ∈ s, (Real.sqrt ((p.1 : ℝ) * (p.2 : ℝ)))⁻¹ ≤
      ∑ m ∈ Finset.Icc 1 K, (tau m : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
  classical
  have hmaps : ∀ p ∈ s, p.1 * p.2 ∈ Finset.Icc 1 K := by
    intro p hp
    rcases hs p hp with ⟨h1, h2, h3⟩
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos h1 h2, h3⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_le_sum
  intro m hm
  have hm_pos : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hm_ne : m ≠ 0 := by omega
  have hval : ∀ p ∈ s.filter (fun p => p.1 * p.2 = m),
      (Real.sqrt ((p.1 : ℝ) * (p.2 : ℝ)))⁻¹ = (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro p hp
    simp only [Finset.mem_filter] at hp
    have hcast : (p.1 : ℝ) * (p.2 : ℝ) = (m : ℝ) := by exact_mod_cast hp.2
    rw [hcast, Real.sqrt_eq_rpow, ← Real.rpow_neg (Nat.cast_nonneg m)]
  rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
  have hcard : (s.filter (fun p => p.1 * p.2 = m)).card ≤ tau m := by
    change (s.filter (fun p => p.1 * p.2 = m)).card ≤ m.divisors.card
    refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter] at hp
      exact Nat.mem_divisors.mpr ⟨⟨p.2, hp.2.symm⟩, hm_ne⟩
    · intro p hp q hq hpq
      simp only [Finset.mem_coe, Finset.mem_filter] at hp hq
      have hp1 : 0 < p.1 := (hs p hp.1).1
      have h2 : p.2 = q.2 := by
        have heq : p.1 * p.2 = p.1 * q.2 := by rw [hp.2, ← hq.2, hpq]
        exact Nat.eq_of_mul_eq_mul_left hp1 heq
      exact Prod.ext hpq h2
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.rpow_nonneg (Nat.cast_nonneg m) _)

private lemma card_int_natAbs_dvd_lt (g : ℕ) (hg : 1 ≤ g) (Y : ℝ) (hY : 0 ≤ Y)
    (s : Finset ℤ) (hs : ∀ q ∈ s, q ≠ 0 ∧ g ∣ q.natAbs ∧ (q.natAbs : ℝ) < Y) :
    (s.card : ℝ) ≤ 2 * Y / (g : ℝ) := by
  let T : Finset (Bool × ℕ) := (Finset.univ : Finset Bool) ×ˢ Finset.Icc 1 ⌊Y / (g : ℝ)⌋₊
  have hle : s.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn (fun q : ℤ => (decide (q < 0), q.natAbs / g)) ?_ ?_
    · intro q hq
      rcases hs q hq with ⟨hq0, hgdvd, hqlt⟩
      have hqpos : 1 ≤ q.natAbs := Int.natAbs_pos.mpr hq0
      have hgle : g ≤ q.natAbs := Nat.le_of_dvd hqpos hgdvd
      have hdiv1 : 1 ≤ q.natAbs / g := (Nat.le_div_iff_mul_le (by omega : 0 < g)).mpr (by omega)
      have hmul : g * (q.natAbs / g) = q.natAbs := Nat.mul_div_cancel' hgdvd
      have hdiv_le : q.natAbs / g ≤ ⌊Y / (g : ℝ)⌋₊ := by
        apply Nat.le_floor
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (g : ℝ))]
        have hcast : ((q.natAbs / g : ℕ) : ℝ) * (g : ℝ) = (q.natAbs : ℝ) := by
          have : (q.natAbs / g) * g = q.natAbs := by rw [mul_comm, hmul]
          exact_mod_cast this
        linarith
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mpr ⟨hdiv1, hdiv_le⟩⟩
    · intro q1 hq1 q2 hq2 heq
      have hsign : decide (q1 < 0) = decide (q2 < 0) := congrArg Prod.fst heq
      have hdiv : q1.natAbs / g = q2.natAbs / g := congrArg Prod.snd heq
      have habs : q1.natAbs = q2.natAbs := by
        rw [← Nat.mul_div_cancel' (hs q1 hq1).2.1, ← Nat.mul_div_cancel' (hs q2 hq2).2.1, hdiv]
      have hiff : q1 < 0 ↔ q2 < 0 := by
        simpa [decide_eq_decide] using hsign
      omega
  have hTcard : T.card = 2 * ⌊Y / (g : ℝ)⌋₊ := by
    simp [T, Finset.card_product]
  have h1 : (s.card : ℝ) ≤ (2 * ⌊Y / (g : ℝ)⌋₊ : ℕ) := by
    exact_mod_cast (hle.trans_eq hTcard)
  have hfl : (⌊Y / (g : ℝ)⌋₊ : ℝ) ≤ Y / (g : ℝ) := Nat.floor_le (by positivity)
  push_cast at h1
  rw [mul_div_assoc]
  linarith

private lemma card_triples_prod_eq_le (R : ℕ) (hR : 1 ≤ R) (s : Finset (ℕ × ℕ × ℕ))
    (hs : ∀ p ∈ s, 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 1 ≤ p.2.2 ∧ p.1 * p.2.1 * p.2.2 = R) :
    s.card ≤ tau R ^ 2 := by
  have hR0 : R ≠ 0 := by omega
  have hle : s.card ≤ (R.divisors ×ˢ R.divisors).card := by
    refine Finset.card_le_card_of_injOn (fun p : ℕ × ℕ × ℕ => (p.1, p.2.1)) ?_ ?_
    · intro p hp
      rcases hs p hp with ⟨_, _, _, hprod⟩
      refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · exact Nat.mem_divisors.mpr ⟨⟨p.2.1 * p.2.2, by linarith⟩, hR0⟩
      · exact Nat.mem_divisors.mpr ⟨⟨p.1 * p.2.2, by linarith⟩, hR0⟩
    · intro p hp q hq heq
      simp only [Prod.mk.injEq] at heq
      have h1 : p.1 = q.1 := heq.1
      have h2 : p.2.1 = q.2.1 := heq.2
      have hp12 : 0 < p.1 * p.2.1 := Nat.mul_pos (hs p hp).1 (hs p hp).2.1
      have h3 : p.2.2 = q.2.2 := by
        have hmul : (p.1 * p.2.1) * p.2.2 = (p.1 * p.2.1) * q.2.2 := by
          rw [(hs p hp).2.2.2, ← (hs q hq).2.2.2, h1, h2]
        exact Nat.eq_of_mul_eq_mul_left hp12 hmul
      exact Prod.ext h1 (Prod.ext h2 h3)
  simpa [Finset.card_product, tau, sq] using hle

/-! ### `V1ZeroTuple` symmetries and basic bounds -/

private lemma v1Zero_X_eq (t : V1ZeroTuple) (j : Fin 3) :
    t.X j = (t.d j : ℤ) * (t.m j : ℤ) ^ 3 * t.q j ^ 2 := by
  fin_cases j <;> rfl

private def permuteTuple (σ : Equiv.Perm (Fin 3)) (t : V1ZeroTuple) : V1ZeroTuple :=
  ⟨t.d (σ 0), t.d (σ 1), t.d (σ 2),
   t.m (σ 0), t.m (σ 1), t.m (σ 2),
   t.q (σ 0), t.q (σ 1), t.q (σ 2)⟩

private lemma permuteTuple_d (σ : Equiv.Perm (Fin 3)) (t : V1ZeroTuple) (j : Fin 3) :
    (permuteTuple σ t).d j = t.d (σ j) := by
  fin_cases j <;> rfl

private lemma permuteTuple_m (σ : Equiv.Perm (Fin 3)) (t : V1ZeroTuple) (j : Fin 3) :
    (permuteTuple σ t).m j = t.m (σ j) := by
  fin_cases j <;> rfl

private lemma permuteTuple_q (σ : Equiv.Perm (Fin 3)) (t : V1ZeroTuple) (j : Fin 3) :
    (permuteTuple σ t).q j = t.q (σ j) := by
  fin_cases j <;> rfl

private lemma permuteTuple_X (σ : Equiv.Perm (Fin 3)) (t : V1ZeroTuple) (j : Fin 3) :
    (permuteTuple σ t).X j = t.X (σ j) := by
  rw [v1Zero_X_eq, v1Zero_X_eq, permuteTuple_d, permuteTuple_m, permuteTuple_q]

private lemma permuteTuple_inv_self (σ : Equiv.Perm (Fin 3)) (t : V1ZeroTuple) :
    permuteTuple σ⁻¹ (permuteTuple σ t) = t := by
  have hd : ∀ j : Fin 3, (permuteTuple σ⁻¹ (permuteTuple σ t)).d j = t.d j := fun j => by
    rw [permuteTuple_d, permuteTuple_d]; simp
  have hm : ∀ j : Fin 3, (permuteTuple σ⁻¹ (permuteTuple σ t)).m j = t.m j := fun j => by
    rw [permuteTuple_m, permuteTuple_m]; simp
  have hq : ∀ j : Fin 3, (permuteTuple σ⁻¹ (permuteTuple σ t)).q j = t.q j := fun j => by
    rw [permuteTuple_q, permuteTuple_q]; simp
  exact V1ZeroTuple.ext (hd 0) (hd 1) (hd 2) (hm 0) (hm 1) (hm 2) (hq 0) (hq 1) (hq 2)

private lemma permuteTuple_isV1ZeroTuple {B : ℝ} {t : V1ZeroTuple} (ht : IsV1ZeroTuple B t)
    (σ : Equiv.Perm (Fin 3)) : IsV1ZeroTuple B (permuteTuple σ t) := by
  refine
    { d_pos := fun j => by rw [permuteTuple_d]; exact ht.d_pos (σ j)
      m_pos := fun j => by rw [permuteTuple_m]; exact ht.m_pos (σ j)
      q_ne_zero := fun j => by rw [permuteTuple_q]; exact ht.q_ne_zero (σ j)
      d_squarefree := fun j => by rw [permuteTuple_d]; exact ht.d_squarefree (σ j)
      d_coprime := fun j k hjk => by
        rw [permuteTuple_d, permuteTuple_d]
        exact ht.d_coprime (σ j) (σ k) (σ.injective.ne hjk)
      d_m_coprime := fun j k => by
        rw [permuteTuple_d, permuteTuple_m]
        exact ht.d_m_coprime (σ j) (σ k)
      q_dm_coprime := fun j k l hjk hjl hkl => by
        rw [permuteTuple_q, permuteTuple_d, permuteTuple_m, permuteTuple_d, permuteTuple_m]
        exact ht.q_dm_coprime (σ j) (σ k) (σ l)
          (σ.injective.ne hjk) (σ.injective.ne hjl) (σ.injective.ne hkl)
      ddmm_lt := fun j k l hjk hjl hkl => by
        rw [permuteTuple_d, permuteTuple_d, permuteTuple_m, permuteTuple_m]
        exact ht.ddmm_lt (σ j) (σ k) (σ l)
          (σ.injective.ne hjk) (σ.injective.ne hjl) (σ.injective.ne hkl)
      ddq_lt := fun j k l hjk hjl hkl => by
        rw [permuteTuple_d, permuteTuple_d, permuteTuple_q]
        exact ht.ddq_lt (σ j) (σ k) (σ l)
          (σ.injective.ne hjk) (σ.injective.ne hjl) (σ.injective.ne hkl)
      qq_dvd := fun j k l hjk hjl hkl => by
        rw [permuteTuple_q, permuteTuple_q, permuteTuple_X, permuteTuple_X, permuteTuple_X]
        exact ht.qq_dvd (σ j) (σ k) (σ l)
          (σ.injective.ne hjk) (σ.injective.ne hjl) (σ.injective.ne hkl)
      qprod_sq_dvd := fun j k l hjk hjl hkl => by
        have hqprod : (permuteTuple σ t).q2 * (permuteTuple σ t).q3 * (permuteTuple σ t).q4 =
            t.q2 * t.q3 * t.q4 := by
          have h1 : (permuteTuple σ t).q2 * (permuteTuple σ t).q3 * (permuteTuple σ t).q4 =
              ∏ i : Fin 3, t.q (σ i) := by
            rw [Fin.prod_univ_three]
            rfl
          have h2 : ∏ i : Fin 3, t.q (σ i) = ∏ i : Fin 3, t.q i :=
            Fintype.prod_equiv σ (fun i => t.q (σ i)) (fun i => t.q i) (fun _ => rfl)
          rw [h1, h2, Fin.prod_univ_three]
          rfl
        rw [hqprod, permuteTuple_X, permuteTuple_X, permuteTuple_X]
        exact ht.qprod_sq_dvd (σ j) (σ k) (σ l)
          (σ.injective.ne hjk) (σ.injective.ne hjl) (σ.injective.ne hkl) }

private lemma exists_perm_fin3_pair (j k : Fin 3) (hjk : j ≠ k) :
    ∃ σ : Equiv.Perm (Fin 3), σ 0 = j ∧ σ 1 = k := by
  fin_cases j <;> fin_cases k
  · exact absurd rfl hjk
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨Equiv.swap 1 2, by decide, by decide⟩
  · exact ⟨Equiv.swap 0 1, by decide, by decide⟩
  · exact absurd rfl hjk
  · exact ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by decide, by decide⟩
  · exact ⟨Equiv.swap 0 2 * Equiv.swap 1 2, by decide, by decide⟩
  · exact ⟨Equiv.swap 0 2, by decide, by decide⟩
  · exact absurd rfl hjk

private lemma isV1ZeroTuple_d_lt {B : ℝ} {t : V1ZeroTuple} (ht : IsV1ZeroTuple B t) (j : Fin 3) :
    (t.d j : ℝ) < 2 * B := by
  have hd0 : (1 : ℝ) ≤ t.d 0 := by exact_mod_cast ht.d_pos 0
  have hd1 : (1 : ℝ) ≤ t.d 1 := by exact_mod_cast ht.d_pos 1
  have hd2 : (1 : ℝ) ≤ t.d 2 := by exact_mod_cast ht.d_pos 2
  have hq0 : (1 : ℝ) ≤ (t.q 0).natAbs := by exact_mod_cast Int.natAbs_pos.mpr (ht.q_ne_zero 0)
  have hq1 : (1 : ℝ) ≤ (t.q 1).natAbs := by exact_mod_cast Int.natAbs_pos.mpr (ht.q_ne_zero 1)
  have hq2 : (1 : ℝ) ≤ (t.q 2).natAbs := by exact_mod_cast Int.natAbs_pos.mpr (ht.q_ne_zero 2)
  fin_cases j
  · change (t.d 0 : ℝ) < 2 * B
    have h := ht.ddq_lt 1 0 2 (by decide) (by decide) (by decide)
    exact lt_of_mul3_lt (by positivity) hd2 hq1 h
  · change (t.d 1 : ℝ) < 2 * B
    have h := ht.ddq_lt 2 0 1 (by decide) (by decide) (by decide)
    exact lt_of_mul3_lt (by positivity) hd0 hq2
      (by linarith [show (t.d 1 : ℝ) * t.d 0 * (t.q 2).natAbs = (t.d 0 : ℝ) * t.d 1 * (t.q 2).natAbs by ring])
  · change (t.d 2 : ℝ) < 2 * B
    have h := ht.ddq_lt 0 1 2 (by decide) (by decide) (by decide)
    exact lt_of_mul3_lt (by positivity) hd1 hq0
      (by linarith [show (t.d 2 : ℝ) * t.d 1 * (t.q 0).natAbs = (t.d 1 : ℝ) * t.d 2 * (t.q 0).natAbs by ring])

private lemma isV1ZeroTuple_m_lt {B : ℝ} {t : V1ZeroTuple} (ht : IsV1ZeroTuple B t) (j : Fin 3) :
    (t.m j : ℝ) < B ^ 2 := by
  have hd0 : (1 : ℝ) ≤ t.d 0 := by exact_mod_cast ht.d_pos 0
  have hd1 : (1 : ℝ) ≤ t.d 1 := by exact_mod_cast ht.d_pos 1
  have hd2 : (1 : ℝ) ≤ t.d 2 := by exact_mod_cast ht.d_pos 2
  have hm0 : (1 : ℝ) ≤ t.m 0 := by exact_mod_cast ht.m_pos 0
  have hm1 : (1 : ℝ) ≤ t.m 1 := by exact_mod_cast ht.m_pos 1
  fin_cases j
  · change (t.m 0 : ℝ) < B ^ 2
    have h := ht.ddmm_lt 2 0 1 (by decide) (by decide) (by decide)
    exact lt_of_mul4_lt (by positivity) hd0 hd1 hm1
      (by linarith [show (t.m 0 : ℝ) * t.d 0 * t.d 1 * t.m 1 = (t.d 0 : ℝ) * t.d 1 * t.m 0 * t.m 1 by ring])
  · change (t.m 1 : ℝ) < B ^ 2
    have h := ht.ddmm_lt 2 0 1 (by decide) (by decide) (by decide)
    exact lt_of_mul4_lt (by positivity) hd0 hd1 hm0
      (by linarith [show (t.m 1 : ℝ) * t.d 0 * t.d 1 * t.m 0 = (t.d 0 : ℝ) * t.d 1 * t.m 0 * t.m 1 by ring])
  · change (t.m 2 : ℝ) < B ^ 2
    have h := ht.ddmm_lt 0 1 2 (by decide) (by decide) (by decide)
    exact lt_of_mul4_lt (by positivity) hd1 hd2 hm1
      (by linarith [show (t.m 2 : ℝ) * t.d 1 * t.d 2 * t.m 1 = (t.d 1 : ℝ) * t.d 2 * t.m 1 * t.m 2 by ring])

private lemma isV1ZeroTuple_q_lt {B : ℝ} {t : V1ZeroTuple} (ht : IsV1ZeroTuple B t) (j : Fin 3) :
    ((t.q j).natAbs : ℝ) < 2 * B := by
  have hd0 : (1 : ℝ) ≤ t.d 0 := by exact_mod_cast ht.d_pos 0
  have hd1 : (1 : ℝ) ≤ t.d 1 := by exact_mod_cast ht.d_pos 1
  have hd2 : (1 : ℝ) ≤ t.d 2 := by exact_mod_cast ht.d_pos 2
  fin_cases j
  · change ((t.q 0).natAbs : ℝ) < 2 * B
    have h := ht.ddq_lt 0 1 2 (by decide) (by decide) (by decide)
    exact lt_of_mul3_lt (by positivity) hd1 hd2
      (by linarith [show ((t.q 0).natAbs : ℝ) * t.d 1 * t.d 2 = (t.d 1 : ℝ) * t.d 2 * (t.q 0).natAbs by ring])
  · change ((t.q 1).natAbs : ℝ) < 2 * B
    have h := ht.ddq_lt 1 0 2 (by decide) (by decide) (by decide)
    exact lt_of_mul3_lt (by positivity) hd0 hd2
      (by linarith [show ((t.q 1).natAbs : ℝ) * t.d 0 * t.d 2 = (t.d 0 : ℝ) * t.d 2 * (t.q 1).natAbs by ring])
  · change ((t.q 2).natAbs : ℝ) < 2 * B
    have h := ht.ddq_lt 2 0 1 (by decide) (by decide) (by decide)
    exact lt_of_mul3_lt (by positivity) hd0 hd1
      (by linarith [show ((t.q 2).natAbs : ℝ) * t.d 0 * t.d 1 = (t.d 0 : ℝ) * t.d 1 * (t.q 2).natAbs by ring])

private lemma isV1ZeroTuple_m4_le {B : ℝ} {t : V1ZeroTuple} (ht : IsV1ZeroTuple B t) :
    (t.m4 : ℝ) ≤ B ^ 2 / ((t.d4 : ℝ) * Real.sqrt ((t.d2 : ℝ) * t.d3 * t.m2 * t.m3)) := by
  have h1 := ht.ddmm_lt 1 0 2 (by decide) (by decide) (by decide)
  have h2 := ht.ddmm_lt 0 1 2 (by decide) (by decide) (by decide)
  change (t.d2 : ℝ) * t.d4 * t.m2 * t.m4 < B ^ 2 at h1
  change (t.d3 : ℝ) * t.d4 * t.m3 * t.m4 < B ^ 2 at h2
  have hd2 : (0 : ℝ) < t.d2 := by exact_mod_cast ht.d_pos 0
  have hd3 : (0 : ℝ) < t.d3 := by exact_mod_cast ht.d_pos 1
  have hd4 : (0 : ℝ) < t.d4 := by exact_mod_cast ht.d_pos 2
  have hm2 : (0 : ℝ) < t.m2 := by exact_mod_cast ht.m_pos 0
  have hm3 : (0 : ℝ) < t.m3 := by exact_mod_cast ht.m_pos 1
  have hm4 : (0 : ℝ) < t.m4 := by exact_mod_cast ht.m_pos 2
  have hmul : ((t.d2 : ℝ) * t.d4 * t.m2 * t.m4) * ((t.d3 : ℝ) * t.d4 * t.m3 * t.m4) <
      (B ^ 2) * (B ^ 2) := mul_lt_mul'' h1 h2 (by positivity) (by positivity)
  have hsq : ((t.m4 : ℝ) * (t.d4 : ℝ) * Real.sqrt ((t.d2 : ℝ) * t.d3 * t.m2 * t.m3)) ^ 2 <
      (B ^ 2) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have heq : ((t.m4 : ℝ) ^ 2 * (t.d4 : ℝ) ^ 2) * ((t.d2 : ℝ) * t.d3 * t.m2 * t.m3) =
        ((t.d2 : ℝ) * t.d4 * t.m2 * t.m4) * ((t.d3 : ℝ) * t.d4 * t.m3 * t.m4) := by ring
    linarith [heq, show (B ^ 2) ^ 2 = (B ^ 2) * (B ^ 2) by ring]
  have hle : (t.m4 : ℝ) * ((t.d4 : ℝ) * Real.sqrt ((t.d2 : ℝ) * t.d3 * t.m2 * t.m3)) ≤ B ^ 2 := by
    have hx : 0 ≤ (t.m4 : ℝ) * (t.d4 : ℝ) * Real.sqrt ((t.d2 : ℝ) * t.d3 * t.m2 * t.m3) := by
      positivity
    have hB2 : 0 ≤ B ^ 2 := sq_nonneg B
    have hlt : (t.m4 : ℝ) * (t.d4 : ℝ) * Real.sqrt ((t.d2 : ℝ) * t.d3 * t.m2 * t.m3) < B ^ 2 := by
      nlinarith
    linarith
  have hden : 0 < (t.d4 : ℝ) * Real.sqrt ((t.d2 : ℝ) * t.d3 * t.m2 * t.m3) := by positivity
  exact (le_div_iff₀ hden).mpr hle

private lemma isV1ZeroTuple_q4_dvd_X_diff {B : ℝ} {t : V1ZeroTuple} (ht : IsV1ZeroTuple B t) :
    t.q4 ∣ t.X 0 - t.X 1 := by
  have hdvd1 := ht.qq_dvd 0 1 2 (by decide) (by decide) (by decide)
  change t.q3 * t.q4 ∣ t.X 0 - t.X 1 - t.X 2 at hdvd1
  have h1 : t.q4 ∣ t.X 0 - t.X 1 - t.X 2 := dvd_trans (dvd_mul_left t.q4 t.q3) hdvd1
  have h2 : t.q4 ∣ t.X 2 := by
    change t.q4 ∣ (t.d4 : ℤ) * (t.m4 : ℤ) ^ 3 * t.q4 ^ 2
    exact ⟨(t.d4 : ℤ) * (t.m4 : ℤ) ^ 3 * t.q4, by ring⟩
  have h3 := dvd_add h1 h2
  simpa using h3

private lemma isV1ZeroTuple_X_diff_lt {B : ℝ} (hB : 100 < B) {t : V1ZeroTuple}
    (ht : IsV1ZeroTuple B t) :
    ((t.X 0 - t.X 1).natAbs : ℝ) < 4 * B ^ 10 := by
  have hXbound : ∀ j : Fin 3, (0 : ℝ) < (t.X j : ℝ) ∧ (t.X j : ℝ) < 4 * B ^ 10 := by
    intro j
    have hdpos : (0 : ℝ) < t.d j := by exact_mod_cast ht.d_pos j
    have hmpos : (0 : ℝ) < t.m j := by exact_mod_cast ht.m_pos j
    have hqpos : (0 : ℝ) < (t.q j).natAbs := by exact_mod_cast Int.natAbs_pos.mpr (ht.q_ne_zero j)
    have hdlt : (t.d j : ℝ) < B ^ 2 := by
      have := isV1ZeroTuple_d_lt ht j
      nlinarith
    have hmlt : (t.m j : ℝ) < B ^ 2 := isV1ZeroTuple_m_lt ht j
    have hqlt : ((t.q j).natAbs : ℝ) < 2 * B := isV1ZeroTuple_q_lt ht j
    have hqsq : ((t.q j : ℤ) : ℝ) ^ 2 = ((t.q j).natAbs : ℝ) ^ 2 := by
      rcases Int.natAbs_eq (t.q j) with h | h
      · have hr := congrArg (Int.cast : ℤ → ℝ) h
        simp only [Int.cast_natCast] at hr
        rw [hr]
      · have hr := congrArg (Int.cast : ℤ → ℝ) h
        simp only [Int.cast_neg, Int.cast_natCast] at hr
        rw [hr]
        ring
    have hXeq : (t.X j : ℝ) = (t.d j : ℝ) * (t.m j : ℝ) ^ 3 * ((t.q j).natAbs : ℝ) ^ 2 := by
      rw [v1Zero_X_eq]
      push_cast
      rw [hqsq]
    rw [hXeq]
    refine ⟨by positivity, ?_⟩
    have hm3 : (t.m j : ℝ) ^ 3 < (B ^ 2) ^ 3 :=
      pow_lt_pow_left₀ hmlt hmpos.le (by norm_num)
    have hq2 : ((t.q j).natAbs : ℝ) ^ 2 < (2 * B) ^ 2 :=
      pow_lt_pow_left₀ hqlt hqpos.le (by norm_num)
    have hdm : (t.d j : ℝ) * (t.m j : ℝ) ^ 3 < B ^ 2 * (B ^ 2) ^ 3 :=
      mul_lt_mul'' hdlt hm3 hdpos.le (by positivity)
    have hall : (t.d j : ℝ) * (t.m j : ℝ) ^ 3 * ((t.q j).natAbs : ℝ) ^ 2 <
        (B ^ 2 * (B ^ 2) ^ 3) * (2 * B) ^ 2 :=
      mul_lt_mul'' hdm hq2 (by positivity) (by positivity)
    calc
      (t.d j : ℝ) * (t.m j : ℝ) ^ 3 * ((t.q j).natAbs : ℝ) ^ 2
        < (B ^ 2 * (B ^ 2) ^ 3) * (2 * B) ^ 2 := hall
      _ = 4 * B ^ 10 := by ring
  have h0 := hXbound 0
  have h1 := hXbound 1
  have habs : ((t.X 0 - t.X 1).natAbs : ℝ) = |(t.X 0 : ℝ) - (t.X 1 : ℝ)| := by
    rcases Int.natAbs_eq (t.X 0 - t.X 1) with h | h
    · have hr := congrArg (Int.cast : ℤ → ℝ) h
      simp only [Int.cast_sub, Int.cast_natCast] at hr
      rw [hr, abs_of_nonneg (Nat.cast_nonneg _)]
    · have hr := congrArg (Int.cast : ℤ → ℝ) h
      simp only [Int.cast_sub, Int.cast_neg, Int.cast_natCast] at hr
      rw [hr, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
  rw [habs, abs_lt]
  constructor <;> linarith

private lemma finite_isV1ZeroTuple (B : ℝ) :
    {t : V1ZeroTuple | IsV1ZeroTuple B t}.Finite := by
  let NB := ⌊2 * B⌋₊
  let MB := ⌊B ^ 2⌋₊
  let Box : Finset (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℤ × ℤ × ℤ) :=
    Finset.Icc 1 NB ×ˢ Finset.Icc 1 NB ×ˢ Finset.Icc 1 NB ×ˢ
    Finset.Icc 1 MB ×ˢ Finset.Icc 1 MB ×ˢ Finset.Icc 1 MB ×ˢ
    Finset.Icc (-(NB : ℤ)) (NB : ℤ) ×ˢ Finset.Icc (-(NB : ℤ)) (NB : ℤ) ×ˢ
    Finset.Icc (-(NB : ℤ)) (NB : ℤ)
  let f : V1ZeroTuple → (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℤ × ℤ × ℤ) :=
    fun t => (t.d2, t.d3, t.d4, t.m2, t.m3, t.m4, t.q2, t.q3, t.q4)
  have hf_inj : Function.Injective f := by
    intro a b h
    cases a; cases b
    simp only [f, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl
  refine Set.Finite.of_finite_image (f := f) ?_ hf_inj.injOn
  refine Box.finite_toSet.subset ?_
  rintro _ ⟨t, ht, rfl⟩
  have hd_mem : ∀ j : Fin 3, t.d j ∈ Finset.Icc 1 NB := fun j =>
    Finset.mem_Icc.mpr ⟨ht.d_pos j, Nat.le_floor (isV1ZeroTuple_d_lt ht j).le⟩
  have hm_mem : ∀ j : Fin 3, t.m j ∈ Finset.Icc 1 MB := fun j =>
    Finset.mem_Icc.mpr ⟨ht.m_pos j, Nat.le_floor (isV1ZeroTuple_m_lt ht j).le⟩
  have hq_mem : ∀ j : Fin 3, t.q j ∈ Finset.Icc (-(NB : ℤ)) (NB : ℤ) := fun j => by
    have hle : (t.q j).natAbs ≤ NB := Nat.le_floor (isV1ZeroTuple_q_lt ht j).le
    rw [Finset.mem_Icc]
    omega
  simp only [Finset.mem_coe, Box, Finset.mem_product]
  exact ⟨hd_mem 0, hd_mem 1, hd_mem 2, hm_mem 0, hm_mem 1, hm_mem 2,
    hq_mem 0, hq_mem 1, hq_mem 2⟩

/-! ### Base 7-tuples and fiber bound -/

private structure Base7 where
  d2 : ℕ
  d3 : ℕ
  d4 : ℕ
  m2 : ℕ
  m3 : ℕ
  q2 : ℤ
  q3 : ℤ
  deriving DecidableEq

private def projBase (t : V1ZeroTuple) : Base7 :=
  ⟨t.d2, t.d3, t.d4, t.m2, t.m3, t.q2, t.q3⟩

private def IsValidBase (B : ℝ) (b : Base7) : Prop :=
  1 ≤ b.d2 ∧ 1 ≤ b.d3 ∧ 1 ≤ b.d4 ∧ 1 ≤ b.m2 ∧ 1 ≤ b.m3 ∧
  b.q2 ≠ 0 ∧ b.q3 ≠ 0 ∧
  (b.d2 : ℝ) * b.d3 * b.m2 * b.m3 < B ^ 2 ∧
  (b.d3 : ℝ) * b.d4 * b.q2.natAbs < 2 * B ∧
  (b.d2 : ℝ) * b.d4 * b.q3.natAbs < 2 * B

private lemma isValidBase_of_tuple {B : ℝ} {t : V1ZeroTuple} (ht : IsV1ZeroTuple B t) :
    IsValidBase B (projBase t) :=
  ⟨ht.d_pos 0, ht.d_pos 1, ht.d_pos 2, ht.m_pos 0, ht.m_pos 1,
   ht.q_ne_zero 0, ht.q_ne_zero 1,
   ht.ddmm_lt 2 0 1 (by decide) (by decide) (by decide),
   ht.ddq_lt 0 1 2 (by decide) (by decide) (by decide),
   ht.ddq_lt 1 0 2 (by decide) (by decide) (by decide)⟩

private lemma isValidBase_d_lt {B : ℝ} {b : Base7} (hb : IsValidBase B b) :
    (b.d2 : ℝ) < 2 * B ∧ (b.d3 : ℝ) < 2 * B ∧ (b.d4 : ℝ) < 2 * B := by
  rcases hb with ⟨hd2, hd3, hd4, _, _, hq2, hq3, _, hq2lt, hq3lt⟩
  have hd2' : (1 : ℝ) ≤ b.d2 := by exact_mod_cast hd2
  have hd3' : (1 : ℝ) ≤ b.d3 := by exact_mod_cast hd3
  have hd4' : (1 : ℝ) ≤ b.d4 := by exact_mod_cast hd4
  have hq2' : (1 : ℝ) ≤ b.q2.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hq2
  have hq3' : (1 : ℝ) ≤ b.q3.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hq3
  refine ⟨lt_of_mul3_lt (by positivity) hd4' hq3' hq3lt,
    lt_of_mul3_lt (by positivity) hd4' hq2' hq2lt,
    lt_of_mul3_lt (by positivity) hd3' hq2'
      (by linarith [show (b.d4 : ℝ) * b.d3 * b.q2.natAbs = (b.d3 : ℝ) * b.d4 * b.q2.natAbs by ring])⟩

private lemma isValidBase_q_lt {B : ℝ} {b : Base7} (hb : IsValidBase B b) :
    (b.q2.natAbs : ℝ) < 2 * B ∧ (b.q3.natAbs : ℝ) < 2 * B := by
  rcases hb with ⟨hd2, hd3, hd4, _, _, _, _, _, hq2lt, hq3lt⟩
  have hd2' : (1 : ℝ) ≤ b.d2 := by exact_mod_cast hd2
  have hd3' : (1 : ℝ) ≤ b.d3 := by exact_mod_cast hd3
  have hd4' : (1 : ℝ) ≤ b.d4 := by exact_mod_cast hd4
  exact ⟨lt_of_mul3_lt (by positivity) hd3' hd4'
      (by linarith [show (b.q2.natAbs : ℝ) * b.d3 * b.d4 = (b.d3 : ℝ) * b.d4 * b.q2.natAbs by ring]),
    lt_of_mul3_lt (by positivity) hd2' hd4'
      (by linarith [show (b.q3.natAbs : ℝ) * b.d2 * b.d4 = (b.d2 : ℝ) * b.d4 * b.q3.natAbs by ring])⟩

private def mainTerm (B : ℝ) (b : Base7) : ℝ :=
  B ^ 2 / ((b.d4 : ℝ) * Real.sqrt ((b.d2 : ℝ) * b.d3 * b.m2 * b.m3) *
    (b.q2.natAbs : ℝ) * (b.q3.natAbs : ℝ))

private lemma mainTerm_nonneg (B : ℝ) (b : Base7) : 0 ≤ mainTerm B b := by
  unfold mainTerm
  positivity

private lemma card_m4_fiber_le (B : ℝ) (b : Base7) (q4 : ℤ)
    (hb1 : 1 ≤ b.d2) (hb2 : 1 ≤ b.d3) (hb3 : 1 ≤ b.d4) (hb4 : 1 ≤ b.m2) (hb5 : 1 ≤ b.m3)
    (hq2 : b.q2 ≠ 0) (hq3 : b.q3 ≠ 0) (hq4 : q4 ≠ 0)
    (M_real : ℝ) (hM : 0 ≤ M_real)
    (S_m : Finset ℕ)
    (hSm : ∀ m4 ∈ S_m, IsV1ZeroTuple B ⟨b.d2, b.d3, b.d4, b.m2, b.m3, m4, b.q2, b.q3, q4⟩ ∧
      (m4 : ℝ) ≤ M_real) :
    (S_m.card : ℝ) ≤ (4 / 3 : ℝ) * (6 : ℝ) ^ smallOmega (b.q2 * b.q3).natAbs *
      (M_real / ((b.q2 * b.q3).natAbs : ℝ) + 1) := by
  classical
  set Q := (b.q2 * b.q3).natAbs
  have hQ_pos : 0 < Q := Int.natAbs_pos.mpr (mul_ne_zero hq2 hq3)
  have : NeZero Q := ⟨by omega⟩
  set M := ⌊M_real⌋₊
  let R_fin : Finset (ZMod Q) :=
    Finset.univ.filter (fun r : ZMod Q => ∃ m4 : ℕ, (m4 : ZMod Q) = r ∧
      IsV1ZeroTuple B ⟨b.d2, b.d3, b.d4, b.m2, b.m3, m4, b.q2, b.q3, q4⟩)
  have hmaps : ∀ m4 ∈ S_m, (m4 : ZMod Q) ∈ R_fin := by
    intro m4 hm4
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨m4, rfl, (hSm m4 hm4).1⟩⟩
  have hcard_fib : S_m.card ≤ R_fin.card * (M / Q + 1) := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc
      ∑ r ∈ R_fin, (S_m.filter (fun m4 : ℕ => (m4 : ZMod Q) = r)).card
        ≤ ∑ _r ∈ R_fin, (M / Q + 1) := by
          apply Finset.sum_le_sum
          intro r _
          have hle : (S_m.filter (fun m4 : ℕ => (m4 : ZMod Q) = r)).card ≤
              (Finset.Icc 0 (M / Q)).card := by
            refine Finset.card_le_card_of_injOn (fun m4 : ℕ => m4 / Q) ?_ ?_
            · intro m4 hm4
              simp only [Finset.mem_coe, Finset.mem_filter] at hm4
              have hm4_le : m4 ≤ M := Nat.le_floor (hSm m4 hm4.1).2
              exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.div_le_div_right hm4_le⟩
            · intro a ha b' hb' hab
              simp only [Finset.mem_coe, Finset.mem_filter] at ha hb'
              dsimp only at hab
              have hmod : a % Q = b' % Q := by
                have hcast : ((a : ZMod Q)).val = ((b' : ZMod Q)).val := by
                  rw [ha.2, hb'.2]
                simpa [ZMod.val_natCast] using hcast
              rw [← Nat.div_add_mod a Q, ← Nat.div_add_mod b' Q, hab, hmod]
          simpa using hle
      _ = R_fin.card * (M / Q + 1) := by simp
  have hR_eq : R_fin.card = Nat.card { r : ZMod Q //
      ∃ m4 : ℕ, (m4 : ZMod Q) = r ∧
        IsV1ZeroTuple B ⟨b.d2, b.d3, b.d4, b.m2, b.m3, m4, b.q2, b.q3, q4⟩ } := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hhensel := (v1_zero_m4_residue_classes B b.d2 b.d3 b.d4 b.m2 b.m3 b.q2 b.q3 q4
    hb1 hb2 hb3 hb4 hb5 hq2 hq3 hq4).1
  have hR_le : (R_fin.card : ℝ) ≤ (4 / 3 : ℝ) * (6 : ℝ) ^ smallOmega Q := by
    rw [hR_eq]
    exact hhensel
  have hdiv_le : ((M / Q : ℕ) : ℝ) ≤ M_real / (Q : ℝ) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (Q : ℝ))]
    have h1 : ((M / Q * Q : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.div_mul_le_self M Q
    have h2 : (M : ℝ) ≤ M_real := Nat.floor_le hM
    push_cast at h1
    linarith
  have hcard_r : (S_m.card : ℝ) ≤ (R_fin.card : ℝ) * (((M / Q : ℕ) : ℝ) + 1) := by
    exact_mod_cast hcard_fib
  calc
    (S_m.card : ℝ) ≤ (R_fin.card : ℝ) * (((M / Q : ℕ) : ℝ) + 1) := hcard_r
    _ ≤ ((4 / 3 : ℝ) * (6 : ℝ) ^ smallOmega Q) * (M_real / (Q : ℝ) + 1) := by
      exact mul_le_mul hR_le (by linarith) (by positivity) (by positivity)

private lemma fiber_bound :
    ∃ C_fib : ℝ, 0 < C_fib ∧ ∀ B : ℝ, 100 < B → ∀ b : Base7, ∀ F : Finset V1ZeroTuple,
      (∀ t ∈ F, IsV1ZeroTuple B t ∧ t.X 0 ≠ t.X 1 ∧ projBase t = b) →
      (F.card : ℝ) ≤ C_fib * B ^ ((2 / 10000 : ℝ)) * (mainTerm B b + 1) := by
  classical
  rcases tau_le_const_mul_rpow (1 / 100000 : ℝ) (by norm_num) with ⟨C1, hC1, hτ1⟩
  rcases tau_le_const_mul_rpow (1 / 60000 : ℝ) (by norm_num) with ⟨C2, hC2, hτ2⟩
  refine ⟨(2 * C1 * (4 : ℝ) ^ (1 / 100000 : ℝ)) *
    ((4 / 3 : ℝ) * C2 ^ 3 * (4 : ℝ) ^ (1 / 20000 : ℝ)), by positivity, ?_⟩
  intro B hB b F hF
  have hBpos : 0 < B := by linarith
  by_cases hne : F.Nonempty
  · rcases hne with ⟨t0, ht0⟩
    rcases hF t0 ht0 with ⟨ht0_val, ht0_X, ht0_b⟩
    have hb : IsValidBase B b := ht0_b ▸ isValidBase_of_tuple ht0_val
    have hq_lt := isValidBase_q_lt hb
    set Xdiff : ℤ := t0.X 0 - t0.X 1
    set N : ℕ := Xdiff.natAbs
    have hN_pos : 1 ≤ N := Int.natAbs_pos.mpr (sub_ne_zero.mpr ht0_X)
    have hN_lt : (N : ℝ) < 4 * B ^ 10 := isV1ZeroTuple_X_diff_lt hB ht0_val
    -- Every `t ∈ F` has the same `X 0 - X 1 = Xdiff`, so `t.q4 ∣ Xdiff`.
    have hX_eq : ∀ t ∈ F, t.X 0 - t.X 1 = Xdiff := by
      intro t ht
      have hpb : projBase t = projBase t0 := (hF t ht).2.2.trans ht0_b.symm
      have h1 : t.d2 = t0.d2 ∧ t.d3 = t0.d3 ∧ t.m2 = t0.m2 ∧ t.m3 = t0.m3 ∧
          t.q2 = t0.q2 ∧ t.q3 = t0.q3 := by
        simp only [projBase, Base7.mk.injEq] at hpb
        exact ⟨hpb.1, hpb.2.1, hpb.2.2.2.1, hpb.2.2.2.2.1, hpb.2.2.2.2.2.1, hpb.2.2.2.2.2.2⟩
      simp only [Xdiff, V1ZeroTuple.X, v1ZeroX2, v1ZeroX3, h1.1, h1.2.1, h1.2.2.1,
        h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2]
    let Q4_set : Finset ℤ := F.image V1ZeroTuple.q4
    have hQ4_card : Q4_set.card ≤ 2 * tau N := by
      let T : Finset (Bool × ℕ) := (Finset.univ : Finset Bool) ×ˢ N.divisors
      have hle : Q4_set.card ≤ T.card := by
        refine Finset.card_le_card_of_injOn (fun q : ℤ => (decide (q < 0), q.natAbs)) ?_ ?_
        · intro q hq
          rcases Finset.mem_image.mp hq with ⟨t, htF, rfl⟩
          have hdvd : t.q4 ∣ Xdiff := by
            rw [← hX_eq t htF]
            exact isV1ZeroTuple_q4_dvd_X_diff (hF t htF).1
          have hndvd : t.q4.natAbs ∣ N := Int.natAbs_dvd_natAbs.mpr hdvd
          exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
            Nat.mem_divisors.mpr ⟨hndvd, by omega⟩⟩
        · intro q1 _ q2 _ heq
          have hsign : decide (q1 < 0) = decide (q2 < 0) := congrArg Prod.fst heq
          have habs : q1.natAbs = q2.natAbs := congrArg Prod.snd heq
          have hiff : q1 < 0 ↔ q2 < 0 := by simpa [decide_eq_decide] using hsign
          omega
      simpa [T, Finset.card_product, tau] using hle
    have hQ4_bound : (Q4_set.card : ℝ) ≤ (2 * C1 * (4 : ℝ) ^ (1 / 100000 : ℝ)) * B ^ (1 / 10000 : ℝ) := by
      have h1 : (Q4_set.card : ℝ) ≤ 2 * (tau N : ℝ) := by exact_mod_cast hQ4_card
      have h2 : (tau N : ℝ) ≤ C1 * (N : ℝ) ^ (1 / 100000 : ℝ) := hτ1 N hN_pos
      have h3 : (N : ℝ) ^ (1 / 100000 : ℝ) ≤ (4 * B ^ 10) ^ (1 / 100000 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg N) hN_lt.le (by norm_num)
      have h4 : (4 * B ^ 10) ^ (1 / 100000 : ℝ) = (4 : ℝ) ^ (1 / 100000 : ℝ) * B ^ (1 / 10000 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast B 10,
          ← Real.rpow_mul hBpos.le]
        norm_num
      nlinarith
    -- Bound `(4 / 3) * 6 ^ smallOmega (b.q2 * b.q3).natAbs`
    set Q := (b.q2 * b.q3).natAbs
    have hQ_pos : 1 ≤ Q := Int.natAbs_pos.mpr (mul_ne_zero hb.2.2.2.2.2.1 hb.2.2.2.2.2.2.1)
    have hQ_lt : (Q : ℝ) < 4 * B ^ 2 := by
      have hQmul : (Q : ℝ) = (b.q2.natAbs : ℝ) * (b.q3.natAbs : ℝ) := by
        simp only [Q, Int.natAbs_mul, Nat.cast_mul]
      rw [hQmul]
      have hmul := mul_lt_mul'' hq_lt.1 hq_lt.2 (by positivity) (by positivity)
      linarith
    have h6_bound : (4 / 3 : ℝ) * (6 : ℝ) ^ smallOmega Q ≤
        ((4 / 3 : ℝ) * C2 ^ 3 * (4 : ℝ) ^ (1 / 20000 : ℝ)) * B ^ (1 / 10000 : ℝ) := by
      have hpow : (6 : ℝ) ^ smallOmega Q ≤ (tau Q : ℝ) ^ 3 := by
        exact_mod_cast pow_omega_le_tau_pow.1 Q 6 3 hQ_pos (by omega) (by omega)
      have hτQ : (tau Q : ℝ) ≤ C2 * (Q : ℝ) ^ (1 / 60000 : ℝ) := hτ2 Q hQ_pos
      have hτQ3 : (tau Q : ℝ) ^ 3 ≤ (C2 * (Q : ℝ) ^ (1 / 60000 : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hτQ 3
      have hQ3 : ((Q : ℝ) ^ (1 / 60000 : ℝ)) ^ 3 = (Q : ℝ) ^ (1 / 20000 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg Q)]
        norm_num
      have hQ_rpow : (Q : ℝ) ^ (1 / 20000 : ℝ) ≤ (4 * B ^ 2) ^ (1 / 20000 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg Q) hQ_lt.le (by norm_num)
      have h4B : (4 * B ^ 2) ^ (1 / 20000 : ℝ) = (4 : ℝ) ^ (1 / 20000 : ℝ) * B ^ (1 / 10000 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast B 2,
          ← Real.rpow_mul hBpos.le]
        norm_num
      have hC23 : (C2 * (Q : ℝ) ^ (1 / 60000 : ℝ)) ^ 3 = C2 ^ 3 * (Q : ℝ) ^ (1 / 20000 : ℝ) := by
        rw [mul_pow, hQ3]
      calc
        (4 / 3 : ℝ) * (6 : ℝ) ^ smallOmega Q
          ≤ (4 / 3 : ℝ) * (tau Q : ℝ) ^ 3 := by gcongr
        _ ≤ (4 / 3 : ℝ) * (C2 ^ 3 * (Q : ℝ) ^ (1 / 20000 : ℝ)) := by
          rw [← hC23]; gcongr
        _ ≤ (4 / 3 : ℝ) * (C2 ^ 3 * ((4 : ℝ) ^ (1 / 20000 : ℝ) * B ^ (1 / 10000 : ℝ))) := by
          rw [← h4B]; gcongr
        _ = ((4 / 3 : ℝ) * C2 ^ 3 * (4 : ℝ) ^ (1 / 20000 : ℝ)) * B ^ (1 / 10000 : ℝ) := by ring
    -- Decompose `F` fiberwise over `q4 ∈ Q4_set`
    set M_real : ℝ := B ^ 2 / ((b.d4 : ℝ) * Real.sqrt ((b.d2 : ℝ) * b.d3 * b.m2 * b.m3))
    have hM_nonneg : 0 ≤ M_real := by positivity
    have hM_div : M_real / (Q : ℝ) = mainTerm B b := by
      have hQmul : (Q : ℝ) = (b.q2.natAbs : ℝ) * (b.q3.natAbs : ℝ) := by
        simp only [Q, Int.natAbs_mul, Nat.cast_mul]
      simp only [M_real, mainTerm, hQmul]
      rw [div_div]
      congr 1
      ring
    have hfib_sum : F.card = ∑ q4 ∈ Q4_set, (F.filter (fun t => t.q4 = q4)).card :=
      Finset.card_eq_sum_card_fiberwise (fun t ht => Finset.mem_image_of_mem _ ht)
    have hfib_le : ∀ q4 ∈ Q4_set,
        ((F.filter (fun t => t.q4 = q4)).card : ℝ) ≤
          ((4 / 3 : ℝ) * C2 ^ 3 * (4 : ℝ) ^ (1 / 20000 : ℝ)) * B ^ (1 / 10000 : ℝ) *
            (mainTerm B b + 1) := by
      intro q4 hq4
      rcases Finset.mem_image.mp hq4 with ⟨tq, htqF, rfl⟩
      have hq4_ne : tq.q4 ≠ 0 := (hF tq htqF).1.q_ne_zero 2
      let Fq := F.filter (fun t => t.q4 = tq.q4)
      let Sm := Fq.image V1ZeroTuple.m4
      have hcard_eq : Fq.card ≤ Sm.card := by
        refine Finset.card_le_card_of_injOn V1ZeroTuple.m4 (fun t ht => Finset.mem_image_of_mem _ ht) ?_
        intro t1 ht1 t2 ht2 hm4
        simp only [Finset.mem_coe, Fq, Finset.mem_filter] at ht1 ht2
        have hb1 := (hF t1 ht1.1).2.2
        have hb2 := (hF t2 ht2.1).2.2
        have hpb : projBase t1 = projBase t2 := hb1.trans hb2.symm
        simp only [projBase, Base7.mk.injEq] at hpb
        ext
        · exact hpb.1
        · exact hpb.2.1
        · exact hpb.2.2.1
        · exact hpb.2.2.2.1
        · exact hpb.2.2.2.2.1
        · exact hm4
        · exact hpb.2.2.2.2.2.1
        · exact hpb.2.2.2.2.2.2
        · exact ht1.2.trans ht2.2.symm
      have hSm : ∀ m4 ∈ Sm, IsV1ZeroTuple B ⟨b.d2, b.d3, b.d4, b.m2, b.m3, m4, b.q2, b.q3, tq.q4⟩ ∧
          (m4 : ℝ) ≤ M_real := by
        intro m4 hm4
        rcases Finset.mem_image.mp hm4 with ⟨t, htFq, rfl⟩
        simp only [Fq, Finset.mem_filter] at htFq
        have htb := (hF t htFq.1).2.2
        have hbd2 : t.d2 = b.d2 := congrArg Base7.d2 htb
        have hbd3 : t.d3 = b.d3 := congrArg Base7.d3 htb
        have hbd4 : t.d4 = b.d4 := congrArg Base7.d4 htb
        have hbm2 : t.m2 = b.m2 := congrArg Base7.m2 htb
        have hbm3 : t.m3 = b.m3 := congrArg Base7.m3 htb
        have hbq2 : t.q2 = b.q2 := congrArg Base7.q2 htb
        have hbq3 : t.q3 = b.q3 := congrArg Base7.q3 htb
        have hteq : t = ⟨b.d2, b.d3, b.d4, b.m2, b.m3, t.m4, b.q2, b.q3, tq.q4⟩ :=
          V1ZeroTuple.ext hbd2 hbd3 hbd4 hbm2 hbm3 rfl hbq2 hbq3 htFq.2
        refine ⟨hteq ▸ (hF t htFq.1).1, ?_⟩
        have hm4le := isV1ZeroTuple_m4_le (hF t htFq.1).1
        rw [hbd2, hbd3, hbd4, hbm2, hbm3] at hm4le
        exact hm4le
      have hm4_bound := card_m4_fiber_le B b tq.q4 hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1
        hb.2.2.2.2.2.1 hb.2.2.2.2.2.2.1 hq4_ne M_real hM_nonneg Sm hSm
      rw [hM_div] at hm4_bound
      have hcard_r : (Fq.card : ℝ) ≤ (Sm.card : ℝ) := by exact_mod_cast hcard_eq
      calc
        (Fq.card : ℝ) ≤ (Sm.card : ℝ) := hcard_r
        _ ≤ (4 / 3 : ℝ) * (6 : ℝ) ^ smallOmega Q * (mainTerm B b + 1) := hm4_bound
        _ ≤ ((4 / 3 : ℝ) * C2 ^ 3 * (4 : ℝ) ^ (1 / 20000 : ℝ)) * B ^ (1 / 10000 : ℝ) *
            (mainTerm B b + 1) := by
          exact mul_le_mul_of_nonneg_right h6_bound (by linarith [mainTerm_nonneg B b])
    rw [hfib_sum, Nat.cast_sum]
    calc
      ∑ q4 ∈ Q4_set, ((F.filter (fun t => t.q4 = q4)).card : ℝ)
        ≤ ∑ _q4 ∈ Q4_set,
            (((4 / 3 : ℝ) * C2 ^ 3 * (4 : ℝ) ^ (1 / 20000 : ℝ)) * B ^ (1 / 10000 : ℝ) *
              (mainTerm B b + 1)) := Finset.sum_le_sum hfib_le
      _ = (Q4_set.card : ℝ) *
            (((4 / 3 : ℝ) * C2 ^ 3 * (4 : ℝ) ^ (1 / 20000 : ℝ)) * B ^ (1 / 10000 : ℝ) *
              (mainTerm B b + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 * C1 * (4 : ℝ) ^ (1 / 100000 : ℝ)) * B ^ (1 / 10000 : ℝ)) *
            (((4 / 3 : ℝ) * C2 ^ 3 * (4 : ℝ) ^ (1 / 20000 : ℝ)) * B ^ (1 / 10000 : ℝ) *
              (mainTerm B b + 1)) := by
          exact mul_le_mul_of_nonneg_right hQ4_bound
            (mul_nonneg (by positivity) (by linarith [mainTerm_nonneg B b]))
      _ = (2 * C1 * (4 : ℝ) ^ (1 / 100000 : ℝ)) *
            ((4 / 3 : ℝ) * C2 ^ 3 * (4 : ℝ) ^ (1 / 20000 : ℝ)) *
            (B ^ (1 / 10000 : ℝ) * B ^ (1 / 10000 : ℝ)) * (mainTerm B b + 1) := by ring
      _ = (2 * C1 * (4 : ℝ) ^ (1 / 100000 : ℝ)) *
            ((4 / 3 : ℝ) * C2 ^ 3 * (4 : ℝ) ^ (1 / 20000 : ℝ)) *
            B ^ (2 / 10000 : ℝ) * (mainTerm B b + 1) := by
          rw [← Real.rpow_add hBpos]
          norm_num
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp only [Finset.card_empty, Nat.cast_zero]
    have hmt := mainTerm_nonneg B b
    positivity

/-! ### The six base sums -/

private lemma card_base7_fiber_le (d2 d3 d4 : ℕ) (F : Finset Base7)
    (hF : ∀ b ∈ F, b.d2 = d2 ∧ b.d3 = d3 ∧ b.d4 = d4) :
    F.card ≤ (F.image (fun b => (b.m2, b.m3))).card *
      (F.image Base7.q2).card * (F.image Base7.q3).card := by
  let T := (F.image (fun b => (b.m2, b.m3))) ×ˢ (F.image Base7.q2) ×ˢ (F.image Base7.q3)
  have hle : F.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn (fun b => ((b.m2, b.m3), b.q2, b.q3)) ?_ ?_
    · intro b hb
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hb,
        Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hb, Finset.mem_image_of_mem _ hb⟩⟩
    · intro a ha b hb heq
      have hm2 : a.m2 = b.m2 := congrArg (fun x => x.1.1) heq
      have hm3 : a.m3 = b.m3 := congrArg (fun x => x.1.2) heq
      have hq2 : a.q2 = b.q2 := congrArg (fun x => x.2.1) heq
      have hq3 : a.q3 = b.q3 := congrArg (fun x => x.2.2) heq
      have ha' := hF a ha
      have hb' := hF b hb
      cases a; cases b
      simp only [Base7.mk.injEq] at ha' hb' hm2 hm3 hq2 hq3 ⊢
      exact ⟨ha'.1.trans hb'.1.symm, ha'.2.1.trans hb'.2.1.symm, ha'.2.2.trans hb'.2.2.symm,
        hm2, hm3, hq2, hq3⟩
  simpa [T, Finset.card_product, mul_assoc] using hle

private lemma sum_inv_natAbs_Iq_le {B : ℝ} (hB : 100 < B) :
    ∑ q ∈ (Finset.Icc (-(⌊2 * B⌋₊ : ℤ)) (⌊2 * B⌋₊ : ℤ)).erase 0, (1 : ℝ) / (q.natAbs : ℝ) ≤
      2 * (20001 * B ^ ((1 / 10000 : ℝ))) := by
  classical
  set NB := ⌊2 * B⌋₊
  let Iq := (Finset.Icc (-(NB : ℤ)) (NB : ℤ)).erase 0
  have hmaps : ∀ q ∈ Iq, q.natAbs ∈ Finset.Icc 1 NB := by
    intro q hq
    simp only [Iq, Finset.mem_erase, Finset.mem_Icc] at hq
    refine Finset.mem_Icc.mpr ⟨Int.natAbs_pos.mpr hq.1, ?_⟩
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc
    ∑ n ∈ Finset.Icc 1 NB, ∑ q ∈ Iq.filter (fun q => q.natAbs = n), (1 : ℝ) / (q.natAbs : ℝ)
      ≤ ∑ n ∈ Finset.Icc 1 NB, 2 * ((1 : ℝ) / (n : ℝ)) := by
        apply Finset.sum_le_sum
        intro n hn
        have hval : ∀ q ∈ Iq.filter (fun q => q.natAbs = n),
            (1 : ℝ) / (q.natAbs : ℝ) = (1 : ℝ) / (n : ℝ) := by
          intro q hq
          rw [(Finset.mem_filter.mp hq).2]
        rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
        have hsub : Iq.filter (fun q => q.natAbs = n) ⊆ {(n : ℤ), -(n : ℤ)} := by
          intro q hq
          have habs : q.natAbs = n := (Finset.mem_filter.mp hq).2
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega
        have hcard : (Iq.filter (fun q => q.natAbs = n)).card ≤ 2 :=
          (Finset.card_le_card hsub).trans (by
            have := Finset.card_insert_le (n : ℤ) {-(n : ℤ)}
            simpa using this)
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = 2 * ∑ n ∈ Finset.Icc 1 NB, (1 : ℝ) / (n : ℝ) := by rw [Finset.mul_sum]
    _ ≤ 2 * (20001 * B ^ ((1 / 10000 : ℝ))) := by
        exact mul_le_mul_of_nonneg_left (sum_inv_nat_le hB) (by norm_num)

private lemma main_term_sum_bound :
    ∃ C_main : ℝ, 0 < C_main ∧ ∀ B : ℝ, 100 < B → ∀ U : Finset Base7,
      (∀ b ∈ U, IsValidBase B b) →
      ∑ b ∈ U, mainTerm B b ≤ C_main * B ^ (3.9988 : ℝ) := by
  classical
  rcases tau_le_const_mul_rpow (1 / 20000 : ℝ) (by norm_num) with ⟨C3, hC3, hτ3⟩
  refine ⟨8 * C3 * (20001 : ℝ) ^ 5, by positivity, ?_⟩
  intro B hB U hU
  have hBpos : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  set NB := ⌊2 * B⌋₊
  let Id := Finset.Icc 1 NB
  let Iq := (Finset.Icc (-(NB : ℤ)) (NB : ℤ)).erase 0
  let P := Id ×ˢ Id ×ˢ Id ×ˢ Iq ×ˢ Iq
  let proj : Base7 → ℕ × ℕ × ℕ × ℤ × ℤ := fun b => (b.d2, b.d3, b.d4, b.q2, b.q3)
  have hmaps : ∀ b ∈ U, proj b ∈ P := by
    intro b hb
    have hvb := hU b hb
    have hd := isValidBase_d_lt hvb
    have hq := isValidBase_q_lt hvb
    have hq2le : b.q2.natAbs ≤ NB := Nat.le_floor hq.1.le
    have hq3le : b.q3.natAbs ≤ NB := Nat.le_floor hq.2.le
    simp only [P, Id, Iq, proj, Finset.mem_product, Finset.mem_Icc, Finset.mem_erase]
    refine ⟨⟨hvb.1, Nat.le_floor hd.1.le⟩, ⟨hvb.2.1, Nat.le_floor hd.2.1.le⟩,
      ⟨hvb.2.2.1, Nat.le_floor hd.2.2.le⟩, ⟨hvb.2.2.2.2.2.1, by omega⟩,
      ⟨hvb.2.2.2.2.2.2.1, by omega⟩⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib_le : ∀ x ∈ P,
      ∑ b ∈ U.filter (fun b => proj b = x), mainTerm B b ≤
        (2 * C3 * B ^ (3 + 1 / 10000 : ℝ)) *
          ((1 : ℝ) / (x.1 : ℝ) * ((1 : ℝ) / (x.2.1 : ℝ) *
            ((1 : ℝ) / (x.2.2.1 : ℝ) * ((1 : ℝ) / (x.2.2.2.1.natAbs : ℝ) *
              ((1 : ℝ) / (x.2.2.2.2.natAbs : ℝ)))))) := by
    rintro ⟨d2, d3, d4, q2, q3⟩ hx
    simp only [P, Id, Iq, Finset.mem_product, Finset.mem_Icc, Finset.mem_erase] at hx
    rcases hx with ⟨⟨hd2, _⟩, ⟨hd3, _⟩, ⟨hd4, _⟩, ⟨hq2, _⟩, ⟨hq3, _⟩⟩
    set F := U.filter (fun b => proj b = (d2, d3, d4, q2, q3))
    set X : ℝ := B ^ 2 / ((d2 : ℝ) * d3)
    have hXpos : 0 < X := by positivity
    have hXle : X ≤ B ^ 2 := by
      have hd23 : (1 : ℝ) ≤ (d2 : ℝ) * d3 := by
        have h1 : (1 : ℝ) ≤ d2 := by exact_mod_cast hd2
        have h2 : (1 : ℝ) ≤ d3 := by exact_mod_cast hd3
        nlinarith
      exact div_le_self (by positivity) hd23
    have hfactor : ∀ b ∈ F,
        mainTerm B b =
          (B ^ 2 / ((d4 : ℝ) * Real.sqrt ((d2 : ℝ) * d3) * (q2.natAbs : ℝ) * (q3.natAbs : ℝ))) *
            (Real.sqrt ((b.m2 : ℝ) * b.m3))⁻¹ := by
      intro b hb
      have hproj : proj b = (d2, d3, d4, q2, q3) := (Finset.mem_filter.mp hb).2
      simp only [proj, Prod.mk.injEq] at hproj
      rcases hproj with ⟨hd2', hd3', hd4', hq2', hq3'⟩
      unfold mainTerm
      rw [hd2', hd3', hd4', hq2', hq3']
      have hmul : (d2 : ℝ) * d3 * b.m2 * b.m3 = ((d2 : ℝ) * d3) * ((b.m2 : ℝ) * b.m3) := by
        ring
      rw [hmul, Real.sqrt_mul (by positivity)]
      simp only [div_eq_mul_inv, mul_inv]
      ring
    rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum]
    let Sm := F.image (fun b => (b.m2, b.m3))
    have hinj : Set.InjOn (fun b : Base7 => (b.m2, b.m3)) (F : Set Base7) := by
      intro a ha b hb heq
      have hpa : proj a = (d2, d3, d4, q2, q3) := (Finset.mem_filter.mp ha).2
      have hpb : proj b = (d2, d3, d4, q2, q3) := (Finset.mem_filter.mp hb).2
      simp only [proj, Prod.mk.injEq] at hpa hpb
      cases a; cases b
      simp only [Prod.mk.injEq] at heq
      simp only [Base7.mk.injEq]
      exact ⟨hpa.1.trans hpb.1.symm, hpa.2.1.trans hpb.2.1.symm,
        hpa.2.2.1.trans hpb.2.2.1.symm, heq.1, heq.2,
        hpa.2.2.2.1.trans hpb.2.2.2.1.symm, hpa.2.2.2.2.trans hpb.2.2.2.2.symm⟩
    have hsum_img : ∑ b ∈ F, (Real.sqrt ((b.m2 : ℝ) * b.m3))⁻¹ =
        ∑ p ∈ Sm, (Real.sqrt ((p.1 : ℝ) * p.2))⁻¹ :=
      (Finset.sum_image (f := fun p : ℕ × ℕ => (Real.sqrt ((p.1 : ℝ) * p.2))⁻¹) hinj).symm
    rw [hsum_img]
    have hSm : ∀ p ∈ Sm, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 * p.2 ≤ ⌊X⌋₊ := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨b, hbF, rfl⟩
      have hvb := hU b (Finset.mem_filter.mp hbF).1
      have hproj : proj b = (d2, d3, d4, q2, q3) := (Finset.mem_filter.mp hbF).2
      simp only [proj, Prod.mk.injEq] at hproj
      refine ⟨hvb.2.2.2.1, hvb.2.2.2.2.1, Nat.le_floor ?_⟩
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (d2 : ℝ) * d3)]
      have hlt := hvb.2.2.2.2.2.2.2.1
      rw [hproj.1, hproj.2.1] at hlt
      push_cast
      linarith [show (b.m2 : ℝ) * b.m3 * ((d2 : ℝ) * d3) = (d2 : ℝ) * d3 * b.m2 * b.m3 by ring]
    have hinner1 := sum_inv_sqrt_mul_le ⌊X⌋₊ Sm hSm
    have hinner2 : ∑ m ∈ Finset.Icc 1 ⌊X⌋₊, (tau m : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        2 * C3 * B ^ (1 + 1 / 10000 : ℝ) / Real.sqrt ((d2 : ℝ) * d3) := by
      by_cases hX1 : 1 ≤ X
      · have hstep1 : ∑ m ∈ Finset.Icc 1 ⌊X⌋₊, (tau m : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ)) ≤
            (C3 * B ^ (1 / 10000 : ℝ)) * ∑ m ∈ Finset.Icc 1 ⌊X⌋₊, (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro m hm
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          have hmle : (m : ℝ) ≤ B ^ 2 :=
            (Nat.cast_le.mpr (Finset.mem_Icc.mp hm).2).trans ((Nat.floor_le hXpos.le).trans hXle)
          have hτm : (tau m : ℝ) ≤ C3 * B ^ (1 / 10000 : ℝ) := by
            have h1 := hτ3 m hm1
            have h2 : (m : ℝ) ^ (1 / 20000 : ℝ) ≤ (B ^ 2) ^ (1 / 20000 : ℝ) :=
              Real.rpow_le_rpow (Nat.cast_nonneg m) hmle (by norm_num)
            have h3 : (B ^ 2) ^ (1 / 20000 : ℝ) = B ^ (1 / 10000 : ℝ) := by
              rw [← Real.rpow_natCast B 2, ← Real.rpow_mul hBpos.le]
              norm_num
            rw [h3] at h2
            nlinarith
          exact mul_le_mul_of_nonneg_right hτm (Real.rpow_nonneg (Nat.cast_nonneg m) _)
        have hstep2 := harmonic_and_power_sum_bounds.2.1 X hX1
        have hsqrtX : Real.sqrt X = B / Real.sqrt ((d2 : ℝ) * d3) := by
          simp only [X]
          rw [Real.sqrt_div (by positivity), Real.sqrt_sq hBpos.le]
        calc
          ∑ m ∈ Finset.Icc 1 ⌊X⌋₊, (tau m : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ))
            ≤ (C3 * B ^ (1 / 10000 : ℝ)) * (2 * Real.sqrt X) :=
              hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (by positivity))
          _ = 2 * C3 * (B * B ^ (1 / 10000 : ℝ)) / Real.sqrt ((d2 : ℝ) * d3) := by
              rw [hsqrtX]; ring
          _ = 2 * C3 * B ^ (1 + 1 / 10000 : ℝ) / Real.sqrt ((d2 : ℝ) * d3) := by
              rw [Real.rpow_add hBpos, Real.rpow_one]
      · push Not at hX1
        rw [Nat.floor_eq_zero.mpr hX1]
        simp only [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty]
        positivity
    have hcoeff_nn : 0 ≤ B ^ 2 / ((d4 : ℝ) * Real.sqrt ((d2 : ℝ) * d3) *
        (q2.natAbs : ℝ) * (q3.natAbs : ℝ)) := by positivity
    have hsq : Real.sqrt ((d2 : ℝ) * d3) * Real.sqrt ((d2 : ℝ) * d3) = (d2 : ℝ) * d3 :=
      Real.mul_self_sqrt (by positivity)
    calc
      (B ^ 2 / ((d4 : ℝ) * Real.sqrt ((d2 : ℝ) * d3) * (q2.natAbs : ℝ) * (q3.natAbs : ℝ))) *
          ∑ p ∈ Sm, (Real.sqrt ((p.1 : ℝ) * p.2))⁻¹
        ≤ (B ^ 2 / ((d4 : ℝ) * Real.sqrt ((d2 : ℝ) * d3) * (q2.natAbs : ℝ) * (q3.natAbs : ℝ))) *
            (2 * C3 * B ^ (1 + 1 / 10000 : ℝ) / Real.sqrt ((d2 : ℝ) * d3)) :=
          mul_le_mul_of_nonneg_left (hinner1.trans hinner2) hcoeff_nn
      _ = (2 * C3 * (B ^ 2 * B ^ (1 + 1 / 10000 : ℝ))) /
            ((Real.sqrt ((d2 : ℝ) * d3) * Real.sqrt ((d2 : ℝ) * d3)) *
              (d4 : ℝ) * (q2.natAbs : ℝ) * (q3.natAbs : ℝ)) := by
          simp only [div_eq_mul_inv, mul_inv]
          ring
      _ = (2 * C3 * (B ^ 2 * B ^ (1 + 1 / 10000 : ℝ))) /
            (((d2 : ℝ) * d3) * (d4 : ℝ) * (q2.natAbs : ℝ) * (q3.natAbs : ℝ)) := by
          rw [hsq]
      _ = (2 * C3 * (B ^ 2 * B ^ (1 + 1 / 10000 : ℝ))) *
            ((1 : ℝ) / (d2 : ℝ) * ((1 : ℝ) / (d3 : ℝ) *
              ((1 : ℝ) / (d4 : ℝ) * ((1 : ℝ) / (q2.natAbs : ℝ) *
                ((1 : ℝ) / (q3.natAbs : ℝ)))))) := by
          simp only [div_eq_mul_inv, mul_inv]
          ring
      _ = (2 * C3 * B ^ (3 + 1 / 10000 : ℝ)) *
            ((1 : ℝ) / (d2 : ℝ) * ((1 : ℝ) / (d3 : ℝ) *
              ((1 : ℝ) / (d4 : ℝ) * ((1 : ℝ) / (q2.natAbs : ℝ) *
                ((1 : ℝ) / (q3.natAbs : ℝ)))))) := by
          have hpow : B ^ 2 * B ^ (1 + 1 / 10000 : ℝ) = B ^ (3 + 1 / 10000 : ℝ) := by
            rw [← Real.rpow_natCast B 2, ← Real.rpow_add hBpos]
            norm_num
          rw [hpow]
  calc
    ∑ x ∈ P, ∑ b ∈ U.filter (fun b => proj b = x), mainTerm B b
      ≤ ∑ x ∈ P, (2 * C3 * B ^ (3 + 1 / 10000 : ℝ)) *
          ((1 : ℝ) / (x.1 : ℝ) * ((1 : ℝ) / (x.2.1 : ℝ) *
            ((1 : ℝ) / (x.2.2.1 : ℝ) * ((1 : ℝ) / (x.2.2.2.1.natAbs : ℝ) *
              ((1 : ℝ) / (x.2.2.2.2.natAbs : ℝ)))))) := Finset.sum_le_sum hfib_le
    _ = (2 * C3 * B ^ (3 + 1 / 10000 : ℝ)) *
          ((∑ d2 ∈ Id, (1 : ℝ) / (d2 : ℝ)) *
           (∑ d3 ∈ Id, (1 : ℝ) / (d3 : ℝ)) *
           (∑ d4 ∈ Id, (1 : ℝ) / (d4 : ℝ)) *
           (∑ q2 ∈ Iq, (1 : ℝ) / (q2.natAbs : ℝ)) *
           (∑ q3 ∈ Iq, (1 : ℝ) / (q3.natAbs : ℝ))) := by
        rw [← Finset.mul_sum]
        congr 1
        simp only [P, Finset.sum_product, ← Finset.mul_sum, ← Finset.sum_mul]
        ring
    _ ≤ (2 * C3 * B ^ (3 + 1 / 10000 : ℝ)) *
          ((20001 * B ^ (1 / 10000 : ℝ)) *
           (20001 * B ^ (1 / 10000 : ℝ)) *
           (20001 * B ^ (1 / 10000 : ℝ)) *
           (2 * (20001 * B ^ (1 / 10000 : ℝ))) *
           (2 * (20001 * B ^ (1 / 10000 : ℝ)))) := by
        have hd_le := sum_inv_nat_le hB
        have hq_le := sum_inv_natAbs_Iq_le hB
        have hd_nn : 0 ≤ ∑ d ∈ Id, (1 : ℝ) / (d : ℝ) := Finset.sum_nonneg (fun _ _ => by positivity)
        have hq_nn : 0 ≤ ∑ q ∈ Iq, (1 : ℝ) / (q.natAbs : ℝ) :=
          Finset.sum_nonneg (fun _ _ => by positivity)
        gcongr
    _ = (8 * C3 * (20001 : ℝ) ^ 5) * (B ^ (3 + 1 / 10000 : ℝ) *
          (B ^ (1 / 10000 : ℝ) * B ^ (1 / 10000 : ℝ) * B ^ (1 / 10000 : ℝ) *
           B ^ (1 / 10000 : ℝ) * B ^ (1 / 10000 : ℝ))) := by ring
    _ = (8 * C3 * (20001 : ℝ) ^ 5) * B ^ (3.0006 : ℝ) := by
        congr 1
        simp only [← Real.rpow_add hBpos]
        norm_num
    _ ≤ (8 * C3 * (20001 : ℝ) ^ 5) * B ^ (3.9988 : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)) (by positivity)

private lemma card_m23_dvd_le {B : ℝ} (hB : 100 < B) {d2 d3 g : ℕ}
    (hd2 : 1 ≤ d2) (hd3 : 1 ≤ d3) (hg : 1 ≤ g)
    (F : Finset Base7)
    (hF : ∀ b ∈ F, IsValidBase B b ∧ b.d2 = d2 ∧ b.d3 = d3 ∧ g ∣ b.m2 ∧ g ∣ b.m3) :
    ((F.image (fun b => (b.m2, b.m3))).card : ℝ) ≤
      (B ^ 2 / ((d2 : ℝ) * d3 * (g : ℝ) ^ 2)) * (20001 * B ^ (1 / 10000 : ℝ)) := by
  classical
  have hBpos : 0 < B := by linarith
  set Sm := F.image (fun b => (b.m2, b.m3))
  set Su := Sm.image (fun p => (p.1 / g, p.2 / g))
  have hcard_le : Sm.card ≤ Su.card := by
    refine Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => (p.1 / g, p.2 / g))
      (fun p hp => Finset.mem_image_of_mem _ hp) ?_
    intro p hp q hq heq
    rcases Finset.mem_image.mp hp with ⟨bp, hbpF, rfl⟩
    rcases Finset.mem_image.mp hq with ⟨bq, hbqF, rfl⟩
    have h1 : bp.m2 / g = bq.m2 / g := congrArg Prod.fst heq
    have h2 : bp.m3 / g = bq.m3 / g := congrArg Prod.snd heq
    have hm2 : bp.m2 = bq.m2 := by
      rw [← Nat.mul_div_cancel' (hF bp hbpF).2.2.2.1,
          ← Nat.mul_div_cancel' (hF bq hbqF).2.2.2.1, h1]
    have hm3 : bp.m3 = bq.m3 := by
      rw [← Nat.mul_div_cancel' (hF bp hbpF).2.2.2.2,
          ← Nat.mul_div_cancel' (hF bq hbqF).2.2.2.2, h2]
    exact Prod.ext hm2 hm3
  set X : ℝ := B ^ 2 / ((d2 : ℝ) * d3 * (g : ℝ) ^ 2)
  have hXpos : 0 < X := by positivity
  have hXle : X ≤ B ^ 2 := by
    have hden1 : (1 : ℝ) ≤ (d2 : ℝ) * d3 * (g : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ d2 := by exact_mod_cast hd2
      have h2 : (1 : ℝ) ≤ d3 := by exact_mod_cast hd3
      have h3 : (1 : ℝ) ≤ g := by exact_mod_cast hg
      have h12 : (1 : ℝ) ≤ (d2 : ℝ) * d3 := by nlinarith
      have h32 : (1 : ℝ) ≤ (g : ℝ) ^ 2 := by nlinarith
      nlinarith
    exact div_le_self (by positivity) hden1
  have hSu : ∀ u ∈ Su, 1 ≤ u.1 ∧ 1 ≤ u.2 ∧ u.1 * u.2 ≤ ⌊X⌋₊ := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨p, hpSm, rfl⟩
    rcases Finset.mem_image.mp hpSm with ⟨b, hbF, rfl⟩
    rcases hF b hbF with ⟨hvb, hbd2, hbd3, hgm2, hgm3⟩
    have hm2_le : g ≤ b.m2 := Nat.le_of_dvd hvb.2.2.2.1 hgm2
    have hm3_le : g ≤ b.m3 := Nat.le_of_dvd hvb.2.2.2.2.1 hgm3
    have hu1 : 1 ≤ b.m2 / g := (Nat.le_div_iff_mul_le (by omega : 0 < g)).mpr (by omega)
    have hu2 : 1 ≤ b.m3 / g := (Nat.le_div_iff_mul_le (by omega : 0 < g)).mpr (by omega)
    refine ⟨hu1, hu2, Nat.le_floor ?_⟩
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (d2 : ℝ) * d3 * (g : ℝ) ^ 2)]
    have hmul_nat : (b.m2 / g) * (b.m3 / g) * g ^ 2 = b.m2 * b.m3 := by
      have h1 := Nat.mul_div_cancel' hgm2
      have h2 := Nat.mul_div_cancel' hgm3
      calc
        (b.m2 / g) * (b.m3 / g) * g ^ 2 = (g * (b.m2 / g)) * (g * (b.m3 / g)) := by ring
        _ = b.m2 * b.m3 := by rw [h1, h2]
    have hmul_r : (((b.m2 / g) * (b.m3 / g) : ℕ) : ℝ) * ((d2 : ℝ) * d3 * (g : ℝ) ^ 2) =
        (b.d2 : ℝ) * b.d3 * b.m2 * b.m3 := by
      have hcast : (((b.m2 / g) * (b.m3 / g) : ℕ) : ℝ) * (g : ℝ) ^ 2 = (b.m2 : ℝ) * b.m3 := by
        exact_mod_cast hmul_nat
      rw [hbd2, hbd3]
      calc
        (((b.m2 / g) * (b.m3 / g) : ℕ) : ℝ) * ((d2 : ℝ) * d3 * (g : ℝ) ^ 2)
          = (d2 : ℝ) * d3 * ((((b.m2 / g) * (b.m3 / g) : ℕ) : ℝ) * (g : ℝ) ^ 2) := by ring
        _ = (d2 : ℝ) * d3 * ((b.m2 : ℝ) * b.m3) := by rw [hcast]
        _ = (d2 : ℝ) * d3 * b.m2 * b.m3 := by ring
    linarith [hvb.2.2.2.2.2.2.2.1]
  have h1 : Sm.card ≤ ∑ m ∈ Finset.Icc 1 ⌊X⌋₊, tau m :=
    hcard_le.trans (card_mul_le_sum_tau ⌊X⌋₊ Su hSu)
  have h2 : (Sm.card : ℝ) ≤ ∑ m ∈ Finset.Icc 1 ⌊X⌋₊, (tau m : ℝ) := by
    exact_mod_cast h1
  exact h2.trans (sum_tau_Icc_le hB hXpos hXle)

private lemma card_q2_dvd_le {B : ℝ} (hB : 100 < B) {d3 d4 g : ℕ}
    (hd3 : 1 ≤ d3) (hd4 : 1 ≤ d4) (hg : 1 ≤ g)
    (F : Finset Base7)
    (hF : ∀ b ∈ F, IsValidBase B b ∧ b.d3 = d3 ∧ b.d4 = d4 ∧ g ∣ b.q2.natAbs) :
    ((F.image Base7.q2).card : ℝ) ≤ 4 * B / ((d3 : ℝ) * d4 * g) := by
  have hBpos : 0 < B := by linarith
  have hbound := card_int_natAbs_dvd_lt g hg (2 * B / ((d3 : ℝ) * d4)) (by positivity)
    (F.image Base7.q2) (by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨b, hbF, rfl⟩
      rcases hF b hbF with ⟨hvb, hbd3, hbd4, hgdvd⟩
      refine ⟨hvb.2.2.2.2.2.1, hgdvd, ?_⟩
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < (d3 : ℝ) * d4)]
      have hlt := hvb.2.2.2.2.2.2.2.2.1
      rw [hbd3, hbd4] at hlt
      linarith)
  have heq : 2 * (2 * B / ((d3 : ℝ) * d4)) / (g : ℝ) = 4 * B / ((d3 : ℝ) * d4 * g) := by
    field_simp
    ring
  rwa [heq] at hbound

private lemma card_q3_dvd_le {B : ℝ} (hB : 100 < B) {d2 d4 g : ℕ}
    (hd2 : 1 ≤ d2) (hd4 : 1 ≤ d4) (hg : 1 ≤ g)
    (F : Finset Base7)
    (hF : ∀ b ∈ F, IsValidBase B b ∧ b.d2 = d2 ∧ b.d4 = d4 ∧ g ∣ b.q3.natAbs) :
    ((F.image Base7.q3).card : ℝ) ≤ 4 * B / ((d2 : ℝ) * d4 * g) := by
  have hBpos : 0 < B := by linarith
  have hbound := card_int_natAbs_dvd_lt g hg (2 * B / ((d2 : ℝ) * d4)) (by positivity)
    (F.image Base7.q3) (by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨b, hbF, rfl⟩
      rcases hF b hbF with ⟨hvb, hbd2, hbd4, hgdvd⟩
      refine ⟨hvb.2.2.2.2.2.2.1, hgdvd, ?_⟩
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < (d2 : ℝ) * d4)]
      have hlt := hvb.2.2.2.2.2.2.2.2.2
      rw [hbd2, hbd4] at hlt
      linarith)
  have heq : 2 * (2 * B / ((d2 : ℝ) * d4)) / (g : ℝ) = 4 * B / ((d2 : ℝ) * d4 * g) := by
    field_simp
    ring
  rwa [heq] at hbound

private lemma trigger1_base_bound :
    ∃ C1 : ℝ, 0 < C1 ∧ ∀ B : ℝ, 100 < B → ∀ U : Finset Base7,
      (∀ b ∈ U, IsValidBase B b ∧ B ^ (0.002 : ℝ) < (b.d2 : ℝ) * b.d3 * b.d4) →
      (U.card : ℝ) ≤ C1 * B ^ (3.9988 : ℝ) := by
  classical
  rcases tau_le_const_mul_rpow (1 / 20 : ℝ) (by norm_num) with ⟨C4, hC4, hτ4⟩
  refine ⟨16 * 20001 * C4 ^ 2 * (19 / 9 : ℝ), by positivity, ?_⟩
  intro B hB U hU
  have hBpos : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  let proj : Base7 → ℕ × ℕ × ℕ := fun b => (b.d2, b.d3, b.d4)
  let D_set : Finset (ℕ × ℕ × ℕ) := U.image proj
  have hU_eq : U.card = ∑ d ∈ D_set, (U.filter (fun b => proj b = d)).card :=
    Finset.card_eq_sum_card_fiberwise (fun b hb => Finset.mem_image_of_mem _ hb)
  have hfib_le : ∀ d ∈ D_set,
      ((U.filter (fun b => proj b = d)).card : ℝ) ≤
        (16 * 20001 * B ^ (4 + 1 / 10000 : ℝ)) / (((d.1 * d.2.1 * d.2.2 : ℕ) : ℝ) ^ 2) := by
    rintro ⟨d2, d3, d4⟩ hd
    rcases Finset.mem_image.mp hd with ⟨b0, hb0U, hb0eq⟩
    simp only [proj, Prod.mk.injEq] at hb0eq
    rcases hb0eq with ⟨rfl, rfl, rfl⟩
    have hvb0 := (hU b0 hb0U).1
    set F := U.filter (fun b => proj b = (b0.d2, b0.d3, b0.d4))
    have hF_prop : ∀ b ∈ F, b.d2 = b0.d2 ∧ b.d3 = b0.d3 ∧ b.d4 = b0.d4 := by
      intro b hb
      have hproj := (Finset.mem_filter.mp hb).2
      simp only [proj, Prod.mk.injEq] at hproj
      exact hproj
    have hprod : (F.card : ℝ) ≤ ((F.image (fun b => (b.m2, b.m3))).card : ℝ) *
        ((F.image Base7.q2).card : ℝ) * ((F.image Base7.q3).card : ℝ) := by
      exact_mod_cast card_base7_fiber_le b0.d2 b0.d3 b0.d4 F hF_prop
    have hm := card_m23_dvd_le hB hvb0.1 hvb0.2.1 (by omega : 1 ≤ 1) F (fun b hb =>
      ⟨(hU b (Finset.mem_filter.mp hb).1).1, (hF_prop b hb).1, (hF_prop b hb).2.1,
       one_dvd _, one_dvd _⟩)
    have hq2 := card_q2_dvd_le hB hvb0.2.1 hvb0.2.2.1 (by omega : 1 ≤ 1) F (fun b hb =>
      ⟨(hU b (Finset.mem_filter.mp hb).1).1, (hF_prop b hb).2.1, (hF_prop b hb).2.2, one_dvd _⟩)
    have hq3 := card_q3_dvd_le hB hvb0.1 hvb0.2.2.1 (by omega : 1 ≤ 1) F (fun b hb =>
      ⟨(hU b (Finset.mem_filter.mp hb).1).1, (hF_prop b hb).1, (hF_prop b hb).2.2, one_dvd _⟩)
    have hmul_bound : (F.card : ℝ) ≤
        ((B ^ 2 / ((b0.d2 : ℝ) * b0.d3 * (1 : ℕ) ^ 2)) * (20001 * B ^ (1 / 10000 : ℝ))) *
          (4 * B / ((b0.d3 : ℝ) * b0.d4 * (1 : ℕ))) *
          (4 * B / ((b0.d2 : ℝ) * b0.d4 * (1 : ℕ))) := by
      have hnn1 : 0 ≤ ((F.image (fun b => (b.m2, b.m3))).card : ℝ) := Nat.cast_nonneg _
      have hnn2 : 0 ≤ ((F.image Base7.q2).card : ℝ) := Nat.cast_nonneg _
      have hnn3 : 0 ≤ ((F.image Base7.q3).card : ℝ) := Nat.cast_nonneg _
      have h12 : ((F.image (fun b => (b.m2, b.m3))).card : ℝ) * ((F.image Base7.q2).card : ℝ) ≤
          ((B ^ 2 / ((b0.d2 : ℝ) * b0.d3 * (1 : ℕ) ^ 2)) * (20001 * B ^ (1 / 10000 : ℝ))) *
            (4 * B / ((b0.d3 : ℝ) * b0.d4 * (1 : ℕ))) :=
        mul_le_mul hm hq2 hnn2 (by positivity)
      exact hprod.trans (mul_le_mul h12 hq3 hnn3 (by positivity))
    have hpow : B ^ 2 * B * B * B ^ (1 / 10000 : ℝ) = B ^ (4 + 1 / 10000 : ℝ) := by
      have h4 : B ^ 2 * B * B = B ^ (4 : ℕ) := by ring
      rw [h4, ← Real.rpow_natCast B 4, ← Real.rpow_add hBpos]
      norm_num
    have hd2pos : (0 : ℝ) < b0.d2 := by exact_mod_cast hvb0.1
    have hd3pos : (0 : ℝ) < b0.d3 := by exact_mod_cast hvb0.2.1
    have hd4pos : (0 : ℝ) < b0.d4 := by exact_mod_cast hvb0.2.2.1
    calc
      (F.card : ℝ) ≤ _ := hmul_bound
      _ = (16 * 20001 * (B ^ 2 * B * B * B ^ (1 / 10000 : ℝ))) /
            (((b0.d2 * b0.d3 * b0.d4 : ℕ) : ℝ) ^ 2) := by
          push_cast
          field_simp
          ring
      _ = (16 * 20001 * B ^ (4 + 1 / 10000 : ℝ)) /
            (((b0.d2 * b0.d3 * b0.d4 : ℕ) : ℝ) ^ 2) := by rw [hpow]
  let ρ : ℕ × ℕ × ℕ → ℕ := fun d => d.1 * d.2.1 * d.2.2
  let R_set : Finset ℕ := D_set.image ρ
  have hR_prop : ∀ R ∈ R_set, 1 ≤ R ∧ B ^ (0.002 : ℝ) < (R : ℝ) := by
    intro R hR
    rcases Finset.mem_image.mp hR with ⟨d, hd, rfl⟩
    rcases Finset.mem_image.mp hd with ⟨b, hbU, rfl⟩
    have hvb := (hU b hbU).1
    have htrig := (hU b hbU).2
    refine ⟨Nat.mul_pos (Nat.mul_pos hvb.1 hvb.2.1) hvb.2.2.1, ?_⟩
    simpa [ρ, proj, Nat.cast_mul] using htrig
  have hR_sum : ∑ d ∈ D_set, (16 * 20001 * B ^ (4 + 1 / 10000 : ℝ)) / (((ρ d : ℕ) : ℝ) ^ 2) ≤
      (16 * 20001 * B ^ (4 + 1 / 10000 : ℝ)) * (C4 ^ 2 * ∑ R ∈ R_set, (R : ℝ) ^ (-(1.9 : ℝ))) := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun d hd => Finset.mem_image_of_mem ρ hd)]
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro R hR
    have hR1 : 1 ≤ R := (hR_prop R hR).1
    have hRpos : (0 : ℝ) < R := by exact_mod_cast hR1
    have hval : ∀ d ∈ D_set.filter (fun d => ρ d = R),
        (16 * 20001 * B ^ (4 + 1 / 10000 : ℝ)) / (((ρ d : ℕ) : ℝ) ^ 2) =
          (16 * 20001 * B ^ (4 + 1 / 10000 : ℝ)) / ((R : ℝ) ^ 2) := by
      intro d hd
      rw [(Finset.mem_filter.mp hd).2]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
    have hcard : (D_set.filter (fun d => ρ d = R)).card ≤ tau R ^ 2 := by
      refine card_triples_prod_eq_le R hR1 _ ?_
      intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hdD, hdR⟩
      rcases Finset.mem_image.mp hdD with ⟨b, hbU, rfl⟩
      exact ⟨(hU b hbU).1.1, (hU b hbU).1.2.1, (hU b hbU).1.2.2.1, hdR⟩
    have hτR : (tau R : ℝ) ^ 2 ≤ C4 ^ 2 * (R : ℝ) ^ (1 / 10 : ℝ) := by
      have h1 := hτ4 R hR1
      have h2 : (tau R : ℝ) ^ 2 ≤ (C4 * (R : ℝ) ^ (1 / 20 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
      have h3 : (C4 * (R : ℝ) ^ (1 / 20 : ℝ)) ^ 2 = C4 ^ 2 * (R : ℝ) ^ (1 / 10 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast ((R : ℝ) ^ (1 / 20 : ℝ)) 2,
          ← Real.rpow_mul hRpos.le]
        norm_num
      linarith
    have hRpow : (R : ℝ) ^ (1 / 10 : ℝ) / (R : ℝ) ^ 2 = (R : ℝ) ^ (-(1.9 : ℝ)) := by
      rw [← Real.rpow_natCast (R : ℝ) 2, ← Real.rpow_sub hRpos]
      norm_num
    have hcard_r : ((D_set.filter (fun d => ρ d = R)).card : ℝ) ≤ (tau R : ℝ) ^ 2 := by
      exact_mod_cast hcard
    calc
      ((D_set.filter (fun d => ρ d = R)).card : ℝ) *
          ((16 * 20001 * B ^ (4 + 1 / 10000 : ℝ)) / ((R : ℝ) ^ 2))
        ≤ (C4 ^ 2 * (R : ℝ) ^ (1 / 10 : ℝ)) *
          ((16 * 20001 * B ^ (4 + 1 / 10000 : ℝ)) / ((R : ℝ) ^ 2)) := by
          exact mul_le_mul_of_nonneg_right (hcard_r.trans hτR) (by positivity)
      _ = (16 * 20001 * B ^ (4 + 1 / 10000 : ℝ)) * (C4 ^ 2 * ((R : ℝ) ^ (1 / 10 : ℝ) / (R : ℝ) ^ 2)) := by
          ring
      _ = (16 * 20001 * B ^ (4 + 1 / 10000 : ℝ)) * (C4 ^ 2 * (R : ℝ) ^ (-(1.9 : ℝ))) := by
          rw [hRpow]
  have htail : ∑ R ∈ R_set, (R : ℝ) ^ (-(1.9 : ℝ)) ≤ (19 / 9 : ℝ) * B ^ (-0.0018 : ℝ) := by
    have hY1 : 1 ≤ B ^ (0.002 : ℝ) := Real.one_le_rpow hB1 (by norm_num)
    have h1 := finset_sum_rpow_tail_le (α := 1.9) (Y := B ^ (0.002 : ℝ))
      (by norm_num) hY1 R_set (fun R hR => (hR_prop R hR).2)
    have h2 : (1.9 / (1.9 - 1 : ℝ)) * (B ^ (0.002 : ℝ)) ^ (1 - 1.9 : ℝ) =
        (19 / 9 : ℝ) * B ^ (-0.0018 : ℝ) := by
      rw [← Real.rpow_mul hBpos.le]
      norm_num
    linarith
  rw [hU_eq, Nat.cast_sum]
  calc
    ∑ d ∈ D_set, ((U.filter (fun b => proj b = d)).card : ℝ)
      ≤ ∑ d ∈ D_set, (16 * 20001 * B ^ (4 + 1 / 10000 : ℝ)) / (((ρ d : ℕ) : ℝ) ^ 2) :=
        Finset.sum_le_sum hfib_le
    _ ≤ (16 * 20001 * B ^ (4 + 1 / 10000 : ℝ)) * (C4 ^ 2 * ∑ R ∈ R_set, (R : ℝ) ^ (-(1.9 : ℝ))) :=
        hR_sum
    _ ≤ (16 * 20001 * B ^ (4 + 1 / 10000 : ℝ)) * (C4 ^ 2 * ((19 / 9 : ℝ) * B ^ (-0.0018 : ℝ))) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left htail (by positivity)) (by positivity)
    _ = (16 * 20001 * C4 ^ 2 * (19 / 9 : ℝ)) *
          (B ^ (4 + 1 / 10000 : ℝ) * B ^ (-0.0018 : ℝ)) := by ring
    _ = (16 * 20001 * C4 ^ 2 * (19 / 9 : ℝ)) * B ^ (3.9983 : ℝ) := by
        rw [← Real.rpow_add hBpos]
        norm_num
    _ ≤ (16 * 20001 * C4 ^ 2 * (19 / 9 : ℝ)) * B ^ (3.9988 : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)) (by positivity)

private lemma sum_d234_g_inv_sq_le {B : ℝ} (hB : 100 < B)
    (G : Finset ℕ) (hG : ∀ g ∈ G, B ^ (0.002 : ℝ) < (g : ℝ)) :
    ∑ x ∈ Finset.Icc 1 ⌊2 * B⌋₊ ×ˢ Finset.Icc 1 ⌊2 * B⌋₊ ×ˢ Finset.Icc 1 ⌊2 * B⌋₊ ×ˢ G,
      (16 * 20001 * B ^ (4 + 1 / 10000 : ℝ)) *
        ((1 : ℝ) / ((x.1 : ℝ) ^ 2) *
         ((1 : ℝ) / ((x.2.1 : ℝ) ^ 2) *
          ((1 : ℝ) / ((x.2.2.1 : ℝ) ^ 2) * (x.2.2.2 : ℝ) ^ (-(2 : ℝ))))) ≤
      (16 * 20001 * 16 : ℝ) * B ^ (3.9988 : ℝ) := by
  have hBpos : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  set Id := Finset.Icc 1 ⌊2 * B⌋₊
  have htail : ∑ g ∈ G, (g : ℝ) ^ (-(2 : ℝ)) ≤ 2 * B ^ (-0.002 : ℝ) := by
    have hY1 : 1 ≤ B ^ (0.002 : ℝ) := Real.one_le_rpow hB1 (by norm_num)
    have h1 := finset_sum_rpow_tail_le (α := 2) (Y := B ^ (0.002 : ℝ))
      (by norm_num) hY1 G hG
    have h2 : ((2 : ℝ) / (2 - 1)) * (B ^ (0.002 : ℝ)) ^ (1 - 2 : ℝ) = 2 * B ^ (-0.002 : ℝ) := by
      rw [← Real.rpow_mul hBpos.le]
      norm_num
    linarith
  have hd_le := sum_inv_sq_le_two ⌊2 * B⌋₊
  have hd_nn : 0 ≤ ∑ d ∈ Id, (1 : ℝ) / ((d : ℝ) ^ 2) := Finset.sum_nonneg (fun _ _ => by positivity)
  have hg_nn : 0 ≤ ∑ g ∈ G, (g : ℝ) ^ (-(2 : ℝ)) :=
    Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
  calc
    ∑ x ∈ Id ×ˢ Id ×ˢ Id ×ˢ G,
        (16 * 20001 * B ^ (4 + 1 / 10000 : ℝ)) *
          ((1 : ℝ) / ((x.1 : ℝ) ^ 2) *
           ((1 : ℝ) / ((x.2.1 : ℝ) ^ 2) *
            ((1 : ℝ) / ((x.2.2.1 : ℝ) ^ 2) * (x.2.2.2 : ℝ) ^ (-(2 : ℝ)))))
      = (16 * 20001 * B ^ (4 + 1 / 10000 : ℝ)) *
          ((∑ d2 ∈ Id, (1 : ℝ) / ((d2 : ℝ) ^ 2)) *
           (∑ d3 ∈ Id, (1 : ℝ) / ((d3 : ℝ) ^ 2)) *
           (∑ d4 ∈ Id, (1 : ℝ) / ((d4 : ℝ) ^ 2)) *
           (∑ g ∈ G, (g : ℝ) ^ (-(2 : ℝ)))) := by
          rw [← Finset.mul_sum]
          congr 1
          simp only [Finset.sum_product, ← Finset.mul_sum, ← Finset.sum_mul]
          ring
    _ ≤ (16 * 20001 * B ^ (4 + 1 / 10000 : ℝ)) * (2 * 2 * 2 * (2 * B ^ (-0.002 : ℝ))) := by
          gcongr
    _ = (16 * 20001 * 16 : ℝ) * (B ^ (4 + 1 / 10000 : ℝ) * B ^ (-0.002 : ℝ)) := by ring
    _ = (16 * 20001 * 16 : ℝ) * B ^ (3.9981 : ℝ) := by
          rw [← Real.rpow_add hBpos]
          norm_num
    _ ≤ (16 * 20001 * 16 : ℝ) * B ^ (3.9988 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)) (by positivity)

private lemma trigger2_base_bound :
    ∃ C2 : ℝ, 0 < C2 ∧ ∀ B : ℝ, 100 < B → ∀ U : Finset Base7,
      (∀ b ∈ U, IsValidBase B b ∧ B ^ (0.002 : ℝ) < (Nat.gcd b.q2.natAbs b.q3.natAbs : ℝ)) →
      (U.card : ℝ) ≤ C2 * B ^ (3.9988 : ℝ) := by
  classical
  refine ⟨16 * 20001 * 16, by norm_num, ?_⟩
  intro B hB U hU
  have hBpos : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  set Id := Finset.Icc 1 ⌊2 * B⌋₊
  let G : Finset ℕ := U.image (fun b => Nat.gcd b.q2.natAbs b.q3.natAbs)
  have hG : ∀ g ∈ G, B ^ (0.002 : ℝ) < (g : ℝ) := by
    intro g hg
    rcases Finset.mem_image.mp hg with ⟨b, hbU, rfl⟩
    exact (hU b hbU).2
  let P := Id ×ˢ Id ×ˢ Id ×ˢ G
  let proj : Base7 → ℕ × ℕ × ℕ × ℕ := fun b => (b.d2, b.d3, b.d4, Nat.gcd b.q2.natAbs b.q3.natAbs)
  have hmaps : ∀ b ∈ U, proj b ∈ P := by
    intro b hb
    have hvb := (hU b hb).1
    have hd := isValidBase_d_lt hvb
    simp only [P, Id, proj, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨hvb.1, Nat.le_floor hd.1.le⟩, ⟨hvb.2.1, Nat.le_floor hd.2.1.le⟩,
      ⟨hvb.2.2.1, Nat.le_floor hd.2.2.le⟩, Finset.mem_image_of_mem _ hb⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
  refine (Finset.sum_le_sum ?_).trans (sum_d234_g_inv_sq_le hB G hG)
  rintro ⟨d2, d3, d4, g⟩ hx
  simp only [P, Id, Finset.mem_product, Finset.mem_Icc] at hx
  rcases hx with ⟨⟨hd2, _⟩, ⟨hd3, _⟩, ⟨hd4, _⟩, hgG⟩
  have hg_gt : 1 < (g : ℝ) := lt_of_le_of_lt (Real.one_le_rpow hB1 (by norm_num)) (hG g hgG)
  have hg1 : 1 ≤ g := by
    have : (1 : ℝ) < g := hg_gt
    exact_mod_cast this.le
  set F := U.filter (fun b => proj b = (d2, d3, d4, g))
  have hF_prop : ∀ b ∈ F, b.d2 = d2 ∧ b.d3 = d3 ∧ b.d4 = d4 := by
    intro b hb
    have hproj := (Finset.mem_filter.mp hb).2
    simp only [proj, Prod.mk.injEq] at hproj
    exact ⟨hproj.1, hproj.2.1, hproj.2.2.1⟩
  have hF_gcd : ∀ b ∈ F, g ∣ b.q2.natAbs ∧ g ∣ b.q3.natAbs := by
    intro b hb
    have hproj := (Finset.mem_filter.mp hb).2
    simp only [proj, Prod.mk.injEq] at hproj
    rw [← hproj.2.2.2]
    exact ⟨Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩
  have hprod : (F.card : ℝ) ≤ ((F.image (fun b => (b.m2, b.m3))).card : ℝ) *
      ((F.image Base7.q2).card : ℝ) * ((F.image Base7.q3).card : ℝ) := by
    exact_mod_cast card_base7_fiber_le d2 d3 d4 F hF_prop
  have hm := card_m23_dvd_le hB hd2 hd3 (by omega : 1 ≤ 1) F (fun b hb =>
    ⟨(hU b (Finset.mem_filter.mp hb).1).1, (hF_prop b hb).1, (hF_prop b hb).2.1,
     one_dvd _, one_dvd _⟩)
  have hq2 := card_q2_dvd_le hB hd3 hd4 hg1 F (fun b hb =>
    ⟨(hU b (Finset.mem_filter.mp hb).1).1, (hF_prop b hb).2.1, (hF_prop b hb).2.2,
     (hF_gcd b hb).1⟩)
  have hq3 := card_q3_dvd_le hB hd2 hd4 hg1 F (fun b hb =>
    ⟨(hU b (Finset.mem_filter.mp hb).1).1, (hF_prop b hb).1, (hF_prop b hb).2.2,
     (hF_gcd b hb).2⟩)
  have hmul : (F.card : ℝ) ≤
      ((B ^ 2 / ((d2 : ℝ) * d3 * (1 : ℕ) ^ 2)) * (20001 * B ^ (1 / 10000 : ℝ))) *
        (4 * B / ((d3 : ℝ) * d4 * g)) * (4 * B / ((d2 : ℝ) * d4 * g)) := by
    have h12 := mul_le_mul hm hq2 (Nat.cast_nonneg _) (by positivity)
    exact hprod.trans (mul_le_mul h12 hq3 (Nat.cast_nonneg _) (by positivity))
  have hpow : B ^ 2 * B * B * B ^ (1 / 10000 : ℝ) = B ^ (4 + 1 / 10000 : ℝ) := by
    have h4 : B ^ 2 * B * B = B ^ (4 : ℕ) := by ring
    rw [h4, ← Real.rpow_natCast B 4, ← Real.rpow_add hBpos]
    norm_num
  have hgpow : (g : ℝ) ^ (-(2 : ℝ)) = 1 / ((g : ℝ) ^ 2) := by
    rw [Real.rpow_neg (Nat.cast_nonneg g), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, one_div]
  have hd2pos : (0 : ℝ) < d2 := by exact_mod_cast hd2
  have hd3pos : (0 : ℝ) < d3 := by exact_mod_cast hd3
  have hd4pos : (0 : ℝ) < d4 := by exact_mod_cast hd4
  have hgpos : (0 : ℝ) < g := by exact_mod_cast hg1
  calc
    (F.card : ℝ) ≤ _ := hmul
    _ = (16 * 20001 * (B ^ 2 * B * B * B ^ (1 / 10000 : ℝ))) *
          ((1 : ℝ) / ((d2 : ℝ) ^ 2) *
           ((1 : ℝ) / ((d3 : ℝ) ^ 2) *
            ((1 : ℝ) / ((d4 : ℝ) ^ 2) * (1 / ((g : ℝ) ^ 2))))) := by
        push_cast
        field_simp
        ring
    _ = (16 * 20001 * B ^ (4 + 1 / 10000 : ℝ)) *
          ((1 : ℝ) / ((d2 : ℝ) ^ 2) *
           ((1 : ℝ) / ((d3 : ℝ) ^ 2) *
            ((1 : ℝ) / ((d4 : ℝ) ^ 2) * (g : ℝ) ^ (-(2 : ℝ))))) := by
        rw [hpow, hgpow]

private lemma trigger3_base_bound :
    ∃ C3 : ℝ, 0 < C3 ∧ ∀ B : ℝ, 100 < B → ∀ U : Finset Base7,
      (∀ b ∈ U, IsValidBase B b ∧ B ^ (0.002 : ℝ) < (Nat.gcd b.m2 b.m3 : ℝ)) →
      (U.card : ℝ) ≤ C3 * B ^ (3.9988 : ℝ) := by
  classical
  refine ⟨16 * 20001 * 16, by norm_num, ?_⟩
  intro B hB U hU
  have hBpos : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  set Id := Finset.Icc 1 ⌊2 * B⌋₊
  let G : Finset ℕ := U.image (fun b => Nat.gcd b.m2 b.m3)
  have hG : ∀ g ∈ G, B ^ (0.002 : ℝ) < (g : ℝ) := by
    intro g hg
    rcases Finset.mem_image.mp hg with ⟨b, hbU, rfl⟩
    exact (hU b hbU).2
  let P := Id ×ˢ Id ×ˢ Id ×ˢ G
  let proj : Base7 → ℕ × ℕ × ℕ × ℕ := fun b => (b.d2, b.d3, b.d4, Nat.gcd b.m2 b.m3)
  have hmaps : ∀ b ∈ U, proj b ∈ P := by
    intro b hb
    have hvb := (hU b hb).1
    have hd := isValidBase_d_lt hvb
    simp only [P, Id, proj, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨hvb.1, Nat.le_floor hd.1.le⟩, ⟨hvb.2.1, Nat.le_floor hd.2.1.le⟩,
      ⟨hvb.2.2.1, Nat.le_floor hd.2.2.le⟩, Finset.mem_image_of_mem _ hb⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
  refine (Finset.sum_le_sum ?_).trans (sum_d234_g_inv_sq_le hB G hG)
  rintro ⟨d2, d3, d4, g⟩ hx
  simp only [P, Id, Finset.mem_product, Finset.mem_Icc] at hx
  rcases hx with ⟨⟨hd2, _⟩, ⟨hd3, _⟩, ⟨hd4, _⟩, hgG⟩
  have hg_gt : 1 < (g : ℝ) := lt_of_le_of_lt (Real.one_le_rpow hB1 (by norm_num)) (hG g hgG)
  have hg1 : 1 ≤ g := by
    have : (1 : ℝ) < g := hg_gt
    exact_mod_cast this.le
  set F := U.filter (fun b => proj b = (d2, d3, d4, g))
  have hF_prop : ∀ b ∈ F, b.d2 = d2 ∧ b.d3 = d3 ∧ b.d4 = d4 := by
    intro b hb
    have hproj := (Finset.mem_filter.mp hb).2
    simp only [proj, Prod.mk.injEq] at hproj
    exact ⟨hproj.1, hproj.2.1, hproj.2.2.1⟩
  have hF_gcd : ∀ b ∈ F, g ∣ b.m2 ∧ g ∣ b.m3 := by
    intro b hb
    have hproj := (Finset.mem_filter.mp hb).2
    simp only [proj, Prod.mk.injEq] at hproj
    rw [← hproj.2.2.2]
    exact ⟨Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩
  have hprod : (F.card : ℝ) ≤ ((F.image (fun b => (b.m2, b.m3))).card : ℝ) *
      ((F.image Base7.q2).card : ℝ) * ((F.image Base7.q3).card : ℝ) := by
    exact_mod_cast card_base7_fiber_le d2 d3 d4 F hF_prop
  have hm := card_m23_dvd_le hB hd2 hd3 hg1 F (fun b hb =>
    ⟨(hU b (Finset.mem_filter.mp hb).1).1, (hF_prop b hb).1, (hF_prop b hb).2.1,
     (hF_gcd b hb).1, (hF_gcd b hb).2⟩)
  have hq2 := card_q2_dvd_le hB hd3 hd4 (by omega : 1 ≤ 1) F (fun b hb =>
    ⟨(hU b (Finset.mem_filter.mp hb).1).1, (hF_prop b hb).2.1, (hF_prop b hb).2.2, one_dvd _⟩)
  have hq3 := card_q3_dvd_le hB hd2 hd4 (by omega : 1 ≤ 1) F (fun b hb =>
    ⟨(hU b (Finset.mem_filter.mp hb).1).1, (hF_prop b hb).1, (hF_prop b hb).2.2, one_dvd _⟩)
  have hmul : (F.card : ℝ) ≤
      ((B ^ 2 / ((d2 : ℝ) * d3 * (g : ℝ) ^ 2)) * (20001 * B ^ (1 / 10000 : ℝ))) *
        (4 * B / ((d3 : ℝ) * d4 * (1 : ℕ))) * (4 * B / ((d2 : ℝ) * d4 * (1 : ℕ))) := by
    have h12 := mul_le_mul hm hq2 (Nat.cast_nonneg _) (by positivity)
    exact hprod.trans (mul_le_mul h12 hq3 (Nat.cast_nonneg _) (by positivity))
  have hpow : B ^ 2 * B * B * B ^ (1 / 10000 : ℝ) = B ^ (4 + 1 / 10000 : ℝ) := by
    have h4 : B ^ 2 * B * B = B ^ (4 : ℕ) := by ring
    rw [h4, ← Real.rpow_natCast B 4, ← Real.rpow_add hBpos]
    norm_num
  have hgpow : (g : ℝ) ^ (-(2 : ℝ)) = 1 / ((g : ℝ) ^ 2) := by
    rw [Real.rpow_neg (Nat.cast_nonneg g), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, one_div]
  have hd2pos : (0 : ℝ) < d2 := by exact_mod_cast hd2
  have hd3pos : (0 : ℝ) < d3 := by exact_mod_cast hd3
  have hd4pos : (0 : ℝ) < d4 := by exact_mod_cast hd4
  have hgpos : (0 : ℝ) < g := by exact_mod_cast hg1
  calc
    (F.card : ℝ) ≤ _ := hmul
    _ = (16 * 20001 * (B ^ 2 * B * B * B ^ (1 / 10000 : ℝ))) *
          ((1 : ℝ) / ((d2 : ℝ) ^ 2) *
           ((1 : ℝ) / ((d3 : ℝ) ^ 2) *
            ((1 : ℝ) / ((d4 : ℝ) ^ 2) * (1 / ((g : ℝ) ^ 2))))) := by
        push_cast
        field_simp
        ring
    _ = (16 * 20001 * B ^ (4 + 1 / 10000 : ℝ)) *
          ((1 : ℝ) / ((d2 : ℝ) ^ 2) *
           ((1 : ℝ) / ((d3 : ℝ) ^ 2) *
            ((1 : ℝ) / ((d4 : ℝ) ^ 2) * (g : ℝ) ^ (-(2 : ℝ))))) := by
        rw [hpow, hgpow]

private lemma trigger4_base_bound :
    ∃ C4 : ℝ, 0 < C4 ∧ ∀ B : ℝ, 100 < B → ∀ U : Finset Base7,
      (∀ b ∈ U, IsValidBase B b ∧ (b.q2.natAbs : ℝ) < B ^ (0.996 : ℝ)) →
      (U.card : ℝ) ≤ C4 * B ^ (3.9988 : ℝ) := by
  classical
  refine ⟨16 * (20001 : ℝ) ^ 3, by norm_num, ?_⟩
  intro B hB U hU
  have hBpos : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  set Id := Finset.Icc 1 ⌊2 * B⌋₊
  let P := Id ×ˢ Id ×ˢ Id
  let proj : Base7 → ℕ × ℕ × ℕ := fun b => (b.d2, b.d3, b.d4)
  have hmaps : ∀ b ∈ U, proj b ∈ P := by
    intro b hb
    have hvb := (hU b hb).1
    have hd := isValidBase_d_lt hvb
    simp only [P, Id, proj, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨hvb.1, Nat.le_floor hd.1.le⟩, ⟨hvb.2.1, Nat.le_floor hd.2.1.le⟩,
      ⟨hvb.2.2.1, Nat.le_floor hd.2.2.le⟩⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
  have hfib_le : ∀ x ∈ P,
      ((U.filter (fun b => proj b = x)).card : ℝ) ≤
        (8 * 20001 * B ^ (3.9961 : ℝ)) *
          ((1 : ℝ) / ((x.1 : ℝ) ^ 2) * ((1 : ℝ) / (x.2.1 : ℝ) * ((1 : ℝ) / (x.2.2 : ℝ)))) := by
    rintro ⟨d2, d3, d4⟩ hx
    simp only [P, Id, Finset.mem_product, Finset.mem_Icc] at hx
    rcases hx with ⟨⟨hd2, _⟩, ⟨hd3, _⟩, ⟨hd4, _⟩⟩
    set F := U.filter (fun b => proj b = (d2, d3, d4))
    have hF_prop : ∀ b ∈ F, b.d2 = d2 ∧ b.d3 = d3 ∧ b.d4 = d4 := by
      intro b hb
      have hproj := (Finset.mem_filter.mp hb).2
      simp only [proj, Prod.mk.injEq] at hproj
      exact hproj
    have hprod : (F.card : ℝ) ≤ ((F.image (fun b => (b.m2, b.m3))).card : ℝ) *
        ((F.image Base7.q2).card : ℝ) * ((F.image Base7.q3).card : ℝ) := by
      exact_mod_cast card_base7_fiber_le d2 d3 d4 F hF_prop
    have hm := card_m23_dvd_le hB hd2 hd3 (by omega : 1 ≤ 1) F (fun b hb =>
      ⟨(hU b (Finset.mem_filter.mp hb).1).1, (hF_prop b hb).1, (hF_prop b hb).2.1,
       one_dvd _, one_dvd _⟩)
    have hq2 : ((F.image Base7.q2).card : ℝ) ≤ 2 * B ^ (0.996 : ℝ) := by
      have h := card_int_natAbs_dvd_lt 1 (by omega) (B ^ (0.996 : ℝ)) (by positivity)
        (F.image Base7.q2) (by
          intro q hq
          rcases Finset.mem_image.mp hq with ⟨b, hbF, rfl⟩
          have hbU := (Finset.mem_filter.mp hbF).1
          exact ⟨(hU b hbU).1.2.2.2.2.2.1, one_dvd _, (hU b hbU).2⟩)
      simpa using h
    have hq3 := card_q3_dvd_le hB hd2 hd4 (by omega : 1 ≤ 1) F (fun b hb =>
      ⟨(hU b (Finset.mem_filter.mp hb).1).1, (hF_prop b hb).1, (hF_prop b hb).2.2, one_dvd _⟩)
    have hmul : (F.card : ℝ) ≤
        ((B ^ 2 / ((d2 : ℝ) * d3 * (1 : ℕ) ^ 2)) * (20001 * B ^ (1 / 10000 : ℝ))) *
          (2 * B ^ (0.996 : ℝ)) * (4 * B / ((d2 : ℝ) * d4 * (1 : ℕ))) := by
      have h12 := mul_le_mul hm hq2 (Nat.cast_nonneg _) (by positivity)
      exact hprod.trans (mul_le_mul h12 hq3 (Nat.cast_nonneg _) (by positivity))
    have hpow : B ^ 2 * B * B ^ (1 / 10000 : ℝ) * B ^ (0.996 : ℝ) = B ^ (3.9961 : ℝ) := by
      have h3 : B ^ 2 * B = B ^ (3 : ℕ) := by ring
      rw [h3, ← Real.rpow_natCast B 3, ← Real.rpow_add hBpos, ← Real.rpow_add hBpos]
      norm_num
    have hd2pos : (0 : ℝ) < d2 := by exact_mod_cast hd2
    have hd3pos : (0 : ℝ) < d3 := by exact_mod_cast hd3
    have hd4pos : (0 : ℝ) < d4 := by exact_mod_cast hd4
    calc
      (F.card : ℝ) ≤ _ := hmul
      _ = (8 * 20001 * (B ^ 2 * B * B ^ (1 / 10000 : ℝ) * B ^ (0.996 : ℝ))) *
            ((1 : ℝ) / ((d2 : ℝ) ^ 2) * ((1 : ℝ) / (d3 : ℝ) * ((1 : ℝ) / (d4 : ℝ)))) := by
          push_cast
          field_simp
          ring
      _ = (8 * 20001 * B ^ (3.9961 : ℝ)) *
            ((1 : ℝ) / ((d2 : ℝ) ^ 2) * ((1 : ℝ) / (d3 : ℝ) * ((1 : ℝ) / (d4 : ℝ)))) := by
          rw [hpow]
  have hd2_le := sum_inv_sq_le_two ⌊2 * B⌋₊
  have hd1_le := sum_inv_nat_le hB
  have hd2_nn : 0 ≤ ∑ d ∈ Id, (1 : ℝ) / ((d : ℝ) ^ 2) := Finset.sum_nonneg (fun _ _ => by positivity)
  have hd1_nn : 0 ≤ ∑ d ∈ Id, (1 : ℝ) / (d : ℝ) := Finset.sum_nonneg (fun _ _ => by positivity)
  calc
    ∑ x ∈ P, ((U.filter (fun b => proj b = x)).card : ℝ)
      ≤ ∑ x ∈ P, (8 * 20001 * B ^ (3.9961 : ℝ)) *
          ((1 : ℝ) / ((x.1 : ℝ) ^ 2) * ((1 : ℝ) / (x.2.1 : ℝ) * ((1 : ℝ) / (x.2.2 : ℝ)))) :=
        Finset.sum_le_sum hfib_le
    _ = (8 * 20001 * B ^ (3.9961 : ℝ)) *
          ((∑ d2 ∈ Id, (1 : ℝ) / ((d2 : ℝ) ^ 2)) *
           (∑ d3 ∈ Id, (1 : ℝ) / (d3 : ℝ)) *
           (∑ d4 ∈ Id, (1 : ℝ) / (d4 : ℝ))) := by
        rw [← Finset.mul_sum]
        congr 1
        simp only [P, Finset.sum_product, ← Finset.mul_sum, ← Finset.sum_mul]
        ring
    _ ≤ (8 * 20001 * B ^ (3.9961 : ℝ)) *
          (2 * (20001 * B ^ (1 / 10000 : ℝ)) * (20001 * B ^ (1 / 10000 : ℝ))) := by
        gcongr
    _ = (16 * (20001 : ℝ) ^ 3) *
          (B ^ (3.9961 : ℝ) * B ^ (1 / 10000 : ℝ) * B ^ (1 / 10000 : ℝ)) := by ring
    _ = (16 * (20001 : ℝ) ^ 3) * B ^ (3.9963 : ℝ) := by
        rw [← Real.rpow_add hBpos, ← Real.rpow_add hBpos]
        norm_num
    _ ≤ (16 * (20001 : ℝ) ^ 3) * B ^ (3.9988 : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)) (by positivity)

private lemma trigger5_base_bound :
    ∃ C5 : ℝ, 0 < C5 ∧ ∀ B : ℝ, 100 < B → ∀ U : Finset Base7,
      (∀ b ∈ U, IsValidBase B b ∧ (b.m2 : ℝ) * b.m3 < B ^ (1.996 : ℝ)) →
      (U.card : ℝ) ≤ C5 * B ^ (3.9988 : ℝ) := by
  classical
  refine ⟨32 * (20001 : ℝ) ^ 3, by norm_num, ?_⟩
  intro B hB U hU
  have hBpos : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  set Id := Finset.Icc 1 ⌊2 * B⌋₊
  let P := Id ×ˢ Id ×ˢ Id
  let proj : Base7 → ℕ × ℕ × ℕ := fun b => (b.d2, b.d3, b.d4)
  have hmaps : ∀ b ∈ U, proj b ∈ P := by
    intro b hb
    have hvb := (hU b hb).1
    have hd := isValidBase_d_lt hvb
    simp only [P, Id, proj, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨hvb.1, Nat.le_floor hd.1.le⟩, ⟨hvb.2.1, Nat.le_floor hd.2.1.le⟩,
      ⟨hvb.2.2.1, Nat.le_floor hd.2.2.le⟩⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
  have hfib_le : ∀ x ∈ P,
      ((U.filter (fun b => proj b = x)).card : ℝ) ≤
        (16 * 20001 * B ^ (3.9961 : ℝ)) *
          ((1 : ℝ) / (x.1 : ℝ) * ((1 : ℝ) / (x.2.1 : ℝ) * ((1 : ℝ) / ((x.2.2 : ℝ) ^ 2)))) := by
    rintro ⟨d2, d3, d4⟩ hx
    simp only [P, Id, Finset.mem_product, Finset.mem_Icc] at hx
    rcases hx with ⟨⟨hd2, _⟩, ⟨hd3, _⟩, ⟨hd4, _⟩⟩
    set F := U.filter (fun b => proj b = (d2, d3, d4))
    have hF_prop : ∀ b ∈ F, b.d2 = d2 ∧ b.d3 = d3 ∧ b.d4 = d4 := by
      intro b hb
      have hproj := (Finset.mem_filter.mp hb).2
      simp only [proj, Prod.mk.injEq] at hproj
      exact hproj
    have hprod : (F.card : ℝ) ≤ ((F.image (fun b => (b.m2, b.m3))).card : ℝ) *
        ((F.image Base7.q2).card : ℝ) * ((F.image Base7.q3).card : ℝ) := by
      exact_mod_cast card_base7_fiber_le d2 d3 d4 F hF_prop
    have hm : ((F.image (fun b => (b.m2, b.m3))).card : ℝ) ≤
        B ^ (1.996 : ℝ) * (20001 * B ^ (1 / 10000 : ℝ)) := by
      have hle1 : (F.image (fun b => (b.m2, b.m3))).card ≤
          ∑ m ∈ Finset.Icc 1 ⌊B ^ (1.996 : ℝ)⌋₊, tau m := by
        refine card_mul_le_sum_tau ⌊B ^ (1.996 : ℝ)⌋₊ _ ?_
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨b, hbF, rfl⟩
        have hbU := (Finset.mem_filter.mp hbF).1
        refine ⟨(hU b hbU).1.2.2.2.1, (hU b hbU).1.2.2.2.2.1, Nat.le_floor ?_⟩
        push_cast
        exact (hU b hbU).2.le
      have hle2 : ((F.image (fun b => (b.m2, b.m3))).card : ℝ) ≤
          ∑ m ∈ Finset.Icc 1 ⌊B ^ (1.996 : ℝ)⌋₊, (tau m : ℝ) := by
        exact_mod_cast hle1
      have hXle : B ^ (1.996 : ℝ) ≤ B ^ 2 := by
        rw [← Real.rpow_natCast B 2]
        exact Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)
      exact hle2.trans (sum_tau_Icc_le hB (Real.rpow_pos_of_pos hBpos _) hXle)
    have hq2 := card_q2_dvd_le hB hd3 hd4 (by omega : 1 ≤ 1) F (fun b hb =>
      ⟨(hU b (Finset.mem_filter.mp hb).1).1, (hF_prop b hb).2.1, (hF_prop b hb).2.2, one_dvd _⟩)
    have hq3 := card_q3_dvd_le hB hd2 hd4 (by omega : 1 ≤ 1) F (fun b hb =>
      ⟨(hU b (Finset.mem_filter.mp hb).1).1, (hF_prop b hb).1, (hF_prop b hb).2.2, one_dvd _⟩)
    have hmul : (F.card : ℝ) ≤
        (B ^ (1.996 : ℝ) * (20001 * B ^ (1 / 10000 : ℝ))) *
          (4 * B / ((d3 : ℝ) * d4 * (1 : ℕ))) * (4 * B / ((d2 : ℝ) * d4 * (1 : ℕ))) := by
      have h12 := mul_le_mul hm hq2 (Nat.cast_nonneg _) (by positivity)
      exact hprod.trans (mul_le_mul h12 hq3 (Nat.cast_nonneg _) (by positivity))
    have hpow : B * B * B ^ (1.996 : ℝ) * B ^ (1 / 10000 : ℝ) = B ^ (3.9961 : ℝ) := by
      have h2 : B * B = B ^ (2 : ℕ) := by ring
      rw [h2, ← Real.rpow_natCast B 2, ← Real.rpow_add hBpos, ← Real.rpow_add hBpos]
      norm_num
    have hd2pos : (0 : ℝ) < d2 := by exact_mod_cast hd2
    have hd3pos : (0 : ℝ) < d3 := by exact_mod_cast hd3
    have hd4pos : (0 : ℝ) < d4 := by exact_mod_cast hd4
    calc
      (F.card : ℝ) ≤ _ := hmul
      _ = (16 * 20001 * (B * B * B ^ (1.996 : ℝ) * B ^ (1 / 10000 : ℝ))) *
            ((1 : ℝ) / (d2 : ℝ) * ((1 : ℝ) / (d3 : ℝ) * ((1 : ℝ) / ((d4 : ℝ) ^ 2)))) := by
          push_cast
          field_simp
          ring
      _ = (16 * 20001 * B ^ (3.9961 : ℝ)) *
            ((1 : ℝ) / (d2 : ℝ) * ((1 : ℝ) / (d3 : ℝ) * ((1 : ℝ) / ((d4 : ℝ) ^ 2)))) := by
          rw [hpow]
  have hd2_le := sum_inv_sq_le_two ⌊2 * B⌋₊
  have hd1_le := sum_inv_nat_le hB
  have hd2_nn : 0 ≤ ∑ d ∈ Id, (1 : ℝ) / ((d : ℝ) ^ 2) := Finset.sum_nonneg (fun _ _ => by positivity)
  have hd1_nn : 0 ≤ ∑ d ∈ Id, (1 : ℝ) / (d : ℝ) := Finset.sum_nonneg (fun _ _ => by positivity)
  calc
    ∑ x ∈ P, ((U.filter (fun b => proj b = x)).card : ℝ)
      ≤ ∑ x ∈ P, (16 * 20001 * B ^ (3.9961 : ℝ)) *
          ((1 : ℝ) / (x.1 : ℝ) * ((1 : ℝ) / (x.2.1 : ℝ) * ((1 : ℝ) / ((x.2.2 : ℝ) ^ 2)))) :=
        Finset.sum_le_sum hfib_le
    _ = (16 * 20001 * B ^ (3.9961 : ℝ)) *
          ((∑ d2 ∈ Id, (1 : ℝ) / (d2 : ℝ)) *
           (∑ d3 ∈ Id, (1 : ℝ) / (d3 : ℝ)) *
           (∑ d4 ∈ Id, (1 : ℝ) / ((d4 : ℝ) ^ 2))) := by
        rw [← Finset.mul_sum]
        congr 1
        simp only [P, Finset.sum_product, ← Finset.mul_sum, ← Finset.sum_mul]
        ring
    _ ≤ (16 * 20001 * B ^ (3.9961 : ℝ)) *
          ((20001 * B ^ (1 / 10000 : ℝ)) * (20001 * B ^ (1 / 10000 : ℝ)) * 2) := by
        gcongr
    _ = (32 * (20001 : ℝ) ^ 3) *
          (B ^ (3.9961 : ℝ) * B ^ (1 / 10000 : ℝ) * B ^ (1 / 10000 : ℝ)) := by ring
    _ = (32 * (20001 : ℝ) ^ 3) * B ^ (3.9963 : ℝ) := by
        rw [← Real.rpow_add hBpos, ← Real.rpow_add hBpos]
        norm_num
    _ ≤ (32 * (20001 : ℝ) ^ 3) * B ^ (3.9988 : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)) (by positivity)

private def CanonicalTrigger (B : ℝ) (b : Base7) : Prop :=
  B ^ (0.002 : ℝ) < (b.d2 : ℝ) * b.d3 * b.d4 ∨
  B ^ (0.002 : ℝ) < (Nat.gcd b.q2.natAbs b.q3.natAbs : ℝ) ∨
  B ^ (0.002 : ℝ) < (Nat.gcd b.m2 b.m3 : ℝ) ∨
  (b.q2.natAbs : ℝ) < B ^ (0.996 : ℝ) ∨
  (b.m2 : ℝ) * b.m3 < B ^ (1.996 : ℝ)

theorem v1_zero_case2 :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 100 < B →
      ∀ S : Set V1ZeroTuple,
        S = {t : V1ZeroTuple | IsV1ZeroTuple B t ∧
          (∀ j k : Fin 3, j ≠ k → t.X j ≠ t.X k) ∧
          (B ^ (0.002 : ℝ) < (t.d2 : ℝ) * (t.d3 : ℝ) * (t.d4 : ℝ) ∨
            (∃ j k : Fin 3, j ≠ k ∧
              B ^ (0.002 : ℝ) < (Nat.gcd (t.q j).natAbs (t.q k).natAbs : ℝ)) ∨
            (∃ j k : Fin 3, j ≠ k ∧
              B ^ (0.002 : ℝ) < (Nat.gcd (t.m j) (t.m k) : ℝ)) ∨
            (∃ j : Fin 3, ((t.q j).natAbs : ℝ) < B ^ (0.996 : ℝ)) ∨
            (∃ j k : Fin 3, j ≠ k ∧ (t.m j : ℝ) * (t.m k : ℝ) < B ^ (1.996 : ℝ)))} →
        S.Finite ∧ (S.ncard : ℝ) ≤ C * B ^ (3.999 : ℝ) := by
  classical
  rcases fiber_bound with ⟨C_fib, hC_fib, hfib⟩
  rcases main_term_sum_bound with ⟨C_main, hC_main, hmain⟩
  rcases trigger1_base_bound with ⟨C1, hC1, htrig1⟩
  rcases trigger2_base_bound with ⟨C2, hC2, htrig2⟩
  rcases trigger3_base_bound with ⟨C3, hC3, htrig3⟩
  rcases trigger4_base_bound with ⟨C4, hC4, htrig4⟩
  rcases trigger5_base_bound with ⟨C5, hC5, htrig5⟩
  refine ⟨6 * C_fib * (C_main + C1 + C2 + C3 + C4 + C5), by positivity, ?_⟩
  rintro B hB S rfl
  have hBpos : 0 < B := by linarith
  have hall_fin := finite_isV1ZeroTuple B
  let S0 : Set V1ZeroTuple :=
    {t : V1ZeroTuple | IsV1ZeroTuple B t ∧ t.X 0 ≠ t.X 1 ∧ CanonicalTrigger B (projBase t)}
  have hS_fin : {t : V1ZeroTuple | IsV1ZeroTuple B t ∧
      (∀ j k : Fin 3, j ≠ k → t.X j ≠ t.X k) ∧
      (B ^ (0.002 : ℝ) < (t.d2 : ℝ) * (t.d3 : ℝ) * (t.d4 : ℝ) ∨
        (∃ j k : Fin 3, j ≠ k ∧
          B ^ (0.002 : ℝ) < (Nat.gcd (t.q j).natAbs (t.q k).natAbs : ℝ)) ∨
        (∃ j k : Fin 3, j ≠ k ∧
          B ^ (0.002 : ℝ) < (Nat.gcd (t.m j) (t.m k) : ℝ)) ∨
        (∃ j : Fin 3, ((t.q j).natAbs : ℝ) < B ^ (0.996 : ℝ)) ∨
        (∃ j k : Fin 3, j ≠ k ∧ (t.m j : ℝ) * (t.m k : ℝ) < B ^ (1.996 : ℝ)))}.Finite :=
    hall_fin.subset (fun _ ht => ht.1)
  have hS0_fin : S0.Finite := hall_fin.subset (fun _ ht => ht.1)
  refine ⟨hS_fin, ?_⟩
  -- Step 1: S_3-symmetry reduction to `S0` (factor `6`)
  let F := hS_fin.toFinset
  let F0 := hS0_fin.toFinset
  have hF_sub : F ⊆ Finset.univ.biUnion (fun σ : Equiv.Perm (Fin 3) => F0.image (permuteTuple σ)) := by
    intro t htF
    have ht : t ∈ {t : V1ZeroTuple | IsV1ZeroTuple B t ∧
        (∀ j k : Fin 3, j ≠ k → t.X j ≠ t.X k) ∧
        (B ^ (0.002 : ℝ) < (t.d2 : ℝ) * (t.d3 : ℝ) * (t.d4 : ℝ) ∨
          (∃ j k : Fin 3, j ≠ k ∧
            B ^ (0.002 : ℝ) < (Nat.gcd (t.q j).natAbs (t.q k).natAbs : ℝ)) ∨
          (∃ j k : Fin 3, j ≠ k ∧
            B ^ (0.002 : ℝ) < (Nat.gcd (t.m j) (t.m k) : ℝ)) ∨
          (∃ j : Fin 3, ((t.q j).natAbs : ℝ) < B ^ (0.996 : ℝ)) ∨
          (∃ j k : Fin 3, j ≠ k ∧ (t.m j : ℝ) * (t.m k : ℝ) < B ^ (1.996 : ℝ)))} :=
      hS_fin.mem_toFinset.mp htF
    rcases ht with ⟨ht_val, ht_X, htrig⟩
    have hex : ∃ σ : Equiv.Perm (Fin 3), permuteTuple σ t ∈ S0 := by
      rcases htrig with h1 | ⟨j, k, hjk, h2⟩ | ⟨j, k, hjk, h3⟩ | ⟨j, h4⟩ | ⟨j, k, hjk, h5⟩
      · refine ⟨1, permuteTuple_isV1ZeroTuple ht_val 1, ?_, Or.inl ?_⟩
        · rw [permuteTuple_X, permuteTuple_X]
          exact ht_X 0 1 (by decide)
        · simpa [permuteTuple, projBase, V1ZeroTuple.d] using h1
      · rcases exists_perm_fin3_pair j k hjk with ⟨σ, hσ0, hσ1⟩
        refine ⟨σ, permuteTuple_isV1ZeroTuple ht_val σ, ?_, Or.inr (Or.inl ?_)⟩
        · rw [permuteTuple_X, permuteTuple_X]
          exact ht_X (σ 0) (σ 1) (σ.injective.ne (by decide))
        · simpa [permuteTuple, projBase, hσ0, hσ1] using h2
      · rcases exists_perm_fin3_pair j k hjk with ⟨σ, hσ0, hσ1⟩
        refine ⟨σ, permuteTuple_isV1ZeroTuple ht_val σ, ?_, Or.inr (Or.inr (Or.inl ?_))⟩
        · rw [permuteTuple_X, permuteTuple_X]
          exact ht_X (σ 0) (σ 1) (σ.injective.ne (by decide))
        · simpa [permuteTuple, projBase, hσ0, hσ1] using h3
      · refine ⟨Equiv.swap 0 j, permuteTuple_isV1ZeroTuple ht_val (Equiv.swap 0 j), ?_,
          Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩
        · rw [permuteTuple_X, permuteTuple_X]
          exact ht_X _ _ ((Equiv.swap 0 j).injective.ne (by decide))
        · simpa [permuteTuple, projBase] using h4
      · rcases exists_perm_fin3_pair j k hjk with ⟨σ, hσ0, hσ1⟩
        refine ⟨σ, permuteTuple_isV1ZeroTuple ht_val σ, ?_, Or.inr (Or.inr (Or.inr (Or.inr ?_)))⟩
        · rw [permuteTuple_X, permuteTuple_X]
          exact ht_X (σ 0) (σ 1) (σ.injective.ne (by decide))
        · simpa [permuteTuple, projBase, hσ0, hσ1] using h5
    rcases hex with ⟨σ, hσ⟩
    refine Finset.mem_biUnion.mpr ⟨σ⁻¹, Finset.mem_univ _, ?_⟩
    exact Finset.mem_image.mpr ⟨permuteTuple σ t, hS0_fin.mem_toFinset.mpr hσ,
      permuteTuple_inv_self σ t⟩
  have hF_card : F.card ≤ 6 * F0.card := by
    calc
      F.card ≤ (Finset.univ.biUnion (fun σ : Equiv.Perm (Fin 3) => F0.image (permuteTuple σ))).card :=
        Finset.card_le_card hF_sub
      _ ≤ ∑ σ : Equiv.Perm (Fin 3), (F0.image (permuteTuple σ)).card := Finset.card_biUnion_le
      _ ≤ ∑ _σ : Equiv.Perm (Fin 3), F0.card := Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
      _ = Fintype.card (Equiv.Perm (Fin 3)) * F0.card := by simp
      _ = 6 * F0.card := by rw [Fintype.card_perm, Fintype.card_fin]; rfl
  -- Step 2: Bound `F0.card` via the base projection `U := F0.image projBase`
  let U : Finset Base7 := F0.image projBase
  have hU_valid : ∀ b ∈ U, IsValidBase B b := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨t, htF0, rfl⟩
    exact isValidBase_of_tuple (hS0_fin.mem_toFinset.mp htF0).1
  have hU_trig : ∀ b ∈ U, CanonicalTrigger B b := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨t, htF0, rfl⟩
    exact (hS0_fin.mem_toFinset.mp htF0).2.2
  have hF0_bound : (F0.card : ℝ) ≤
      C_fib * B ^ (2 / 10000 : ℝ) * ((∑ b ∈ U, mainTerm B b) + (U.card : ℝ)) := by
    rw [Finset.card_eq_sum_card_fiberwise (fun t ht => Finset.mem_image_of_mem projBase ht),
      Nat.cast_sum]
    calc
      ∑ b ∈ U, ((F0.filter (fun t => projBase t = b)).card : ℝ)
        ≤ ∑ b ∈ U, C_fib * B ^ (2 / 10000 : ℝ) * (mainTerm B b + 1) := by
          apply Finset.sum_le_sum
          intro b _
          apply hfib B hB b
          intro t ht
          rcases Finset.mem_filter.mp ht with ⟨htF0, htb⟩
          have htS0 := hS0_fin.mem_toFinset.mp htF0
          exact ⟨htS0.1, htS0.2.1, htb⟩
      _ = C_fib * B ^ (2 / 10000 : ℝ) * ∑ b ∈ U, (mainTerm B b + 1) := by
          rw [← Finset.mul_sum]
      _ = C_fib * B ^ (2 / 10000 : ℝ) * ((∑ b ∈ U, mainTerm B b) + (U.card : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  -- Step 3: Split `U` into the 5 trigger subsets
  let U1 := U.filter (fun b => B ^ (0.002 : ℝ) < (b.d2 : ℝ) * b.d3 * b.d4)
  let U2 := U.filter (fun b => B ^ (0.002 : ℝ) < (Nat.gcd b.q2.natAbs b.q3.natAbs : ℝ))
  let U3 := U.filter (fun b => B ^ (0.002 : ℝ) < (Nat.gcd b.m2 b.m3 : ℝ))
  let U4 := U.filter (fun b => (b.q2.natAbs : ℝ) < B ^ (0.996 : ℝ))
  let U5 := U.filter (fun b => (b.m2 : ℝ) * b.m3 < B ^ (1.996 : ℝ))
  have hU_sub : U ⊆ U1 ∪ (U2 ∪ (U3 ∪ (U4 ∪ U5))) := by
    intro b hb
    rcases hU_trig b hb with h1 | h2 | h3 | h4 | h5
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb, h2⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb, h3⟩)))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb, h4⟩))))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb, h5⟩))))
  have hU_card : (U.card : ℝ) ≤
      (U1.card : ℝ) + (U2.card : ℝ) + (U3.card : ℝ) + (U4.card : ℝ) + (U5.card : ℝ) := by
    have hnat : U.card ≤ U1.card + U2.card + U3.card + U4.card + U5.card := by
      have h0 := Finset.card_le_card hU_sub
      have h1 := Finset.card_union_le U1 (U2 ∪ (U3 ∪ (U4 ∪ U5)))
      have h2 := Finset.card_union_le U2 (U3 ∪ (U4 ∪ U5))
      have h3 := Finset.card_union_le U3 (U4 ∪ U5)
      have h4 := Finset.card_union_le U4 U5
      omega
    exact_mod_cast hnat
  have hm_bd := hmain B hB U hU_valid
  have h1_bd := htrig1 B hB U1 (fun b hb => ⟨hU_valid b (Finset.mem_filter.mp hb).1,
    (Finset.mem_filter.mp hb).2⟩)
  have h2_bd := htrig2 B hB U2 (fun b hb => ⟨hU_valid b (Finset.mem_filter.mp hb).1,
    (Finset.mem_filter.mp hb).2⟩)
  have h3_bd := htrig3 B hB U3 (fun b hb => ⟨hU_valid b (Finset.mem_filter.mp hb).1,
    (Finset.mem_filter.mp hb).2⟩)
  have h4_bd := htrig4 B hB U4 (fun b hb => ⟨hU_valid b (Finset.mem_filter.mp hb).1,
    (Finset.mem_filter.mp hb).2⟩)
  have h5_bd := htrig5 B hB U5 (fun b hb => ⟨hU_valid b (Finset.mem_filter.mp hb).1,
    (Finset.mem_filter.mp hb).2⟩)
  have hsum_bd : (∑ b ∈ U, mainTerm B b) + (U.card : ℝ) ≤
      (C_main + C1 + C2 + C3 + C4 + C5) * B ^ (3.9988 : ℝ) := by
    linarith
  have hncard_eq : Set.ncard {t : V1ZeroTuple | IsV1ZeroTuple B t ∧
      (∀ j k : Fin 3, j ≠ k → t.X j ≠ t.X k) ∧
      (B ^ (0.002 : ℝ) < (t.d2 : ℝ) * (t.d3 : ℝ) * (t.d4 : ℝ) ∨
        (∃ j k : Fin 3, j ≠ k ∧
          B ^ (0.002 : ℝ) < (Nat.gcd (t.q j).natAbs (t.q k).natAbs : ℝ)) ∨
        (∃ j k : Fin 3, j ≠ k ∧
          B ^ (0.002 : ℝ) < (Nat.gcd (t.m j) (t.m k) : ℝ)) ∨
        (∃ j : Fin 3, ((t.q j).natAbs : ℝ) < B ^ (0.996 : ℝ)) ∨
        (∃ j k : Fin 3, j ≠ k ∧ (t.m j : ℝ) * (t.m k : ℝ) < B ^ (1.996 : ℝ)))} = F.card :=
    Set.ncard_eq_toFinset_card _ hS_fin
  rw [hncard_eq]
  have hF_r : (F.card : ℝ) ≤ 6 * (F0.card : ℝ) := by exact_mod_cast hF_card
  calc
    (F.card : ℝ) ≤ 6 * (F0.card : ℝ) := hF_r
    _ ≤ 6 * (C_fib * B ^ (2 / 10000 : ℝ) * ((∑ b ∈ U, mainTerm B b) + (U.card : ℝ))) :=
        mul_le_mul_of_nonneg_left hF0_bound (by norm_num)
    _ ≤ 6 * (C_fib * B ^ (2 / 10000 : ℝ) *
          ((C_main + C1 + C2 + C3 + C4 + C5) * B ^ (3.9988 : ℝ))) := by
        gcongr
    _ = 6 * C_fib * (C_main + C1 + C2 + C3 + C4 + C5) *
          (B ^ (2 / 10000 : ℝ) * B ^ (3.9988 : ℝ)) := by ring
    _ = 6 * C_fib * (C_main + C1 + C2 + C3 + C4 + C5) * B ^ (3.999 : ℝ) := by
        rw [← Real.rpow_add hBpos]
        norm_num

end Cl3SecondMoment
end
