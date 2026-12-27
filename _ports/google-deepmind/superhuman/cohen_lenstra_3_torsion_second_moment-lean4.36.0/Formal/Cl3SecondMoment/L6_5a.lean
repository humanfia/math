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
import Formal.Cl3SecondMoment.D_box_saving
import Formal.Cl3SecondMoment.D_regimes
import Formal.Cl3SecondMoment.L6_3a
import Formal.Cl3SecondMoment.L6_3b
import Formal.Cl3SecondMoment.L6_norm_ineq
import Formal.Cl3SecondMoment.D_arith_funcs
import Formal.Cl3SecondMoment.D_cl_torsion
import Formal.Cl3SecondMoment.D_ideal_prim_conj
import Formal.Cl3SecondMoment.D_imag_quad
import Formal.Cl3SecondMoment.D_minkowski_red_ideal
import Formal.Cl3SecondMoment.D_neg_fund_disc
import Formal.Cl3SecondMoment.D_parallelepiped_Kn
import Formal.Cl3SecondMoment.D_rank2_datum
import Formal.Cl3SecondMoment.D_rank2_pair

set_option autoImplicit false
set_option maxRecDepth 4096
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma rpow_inv_nat_pow {x : ℝ} (hx : 0 ≤ x) {k : ℕ} (hk : 0 < k) :
    (x ^ (1 / (k : ℝ))) ^ k = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [one_div_mul_cancel hk0, Real.rpow_one]

private lemma n4_div_vm_mul_delta_le {n4 vm : ℝ} {k : ℕ}
    (hk : 0 < k) (hn4 : 0 < n4) (hle : n4 ≤ vm) :
    (n4 / vm) * (max (1 : ℝ) (1 / vm)) ^ (-(1 / (k : ℝ))) ≤ n4 ^ (1 / (k : ℝ)) := by
  have hvm : 0 < vm := lt_of_lt_of_le hn4 hle
  have hmax : 0 < max (1 : ℝ) (1 / vm) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  refine le_of_pow_le_pow_left₀ hk.ne' (by positivity) ?_
  rw [mul_pow, rpow_inv_nat_pow hn4.le hk]
  have hpow : ((max (1 : ℝ) (1 / vm)) ^ (-(1 / (k : ℝ)))) ^ k = (max (1 : ℝ) (1 / vm))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hmax.le]
    have hneg : -(1 / (k : ℝ)) * (k : ℝ) = -1 := by field_simp [hk0]
    rw [hneg, Real.rpow_neg_one]
  rw [hpow]
  have hinv : (max (1 : ℝ) (1 / vm))⁻¹ ≤ vm := by
    have h1 : 1 / vm ≤ max (1 : ℝ) (1 / vm) := le_max_right _ _
    have h2 : (max (1 : ℝ) (1 / vm))⁻¹ ≤ (1 / vm)⁻¹ := inv_anti₀ (by positivity) h1
    simpa [one_div, inv_inv] using h2
  calc
    (n4 / vm) ^ k * (max (1 : ℝ) (1 / vm))⁻¹ ≤ (n4 / vm) ^ k * vm :=
      mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = (n4 / vm) ^ (k - 1) * n4 := by
      conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
      rw [mul_assoc, div_mul_cancel₀ _ hvm.ne']
    _ ≤ 1 * n4 := by
      gcongr
      exact pow_le_one₀ (by positivity) ((div_le_one hvm).mpr hle)
    _ = n4 := one_mul n4

private lemma n4_lt_h_of_delta {n4 v m y h : ℝ}
    (hn4 : 0 < n4) (hv : 0 < v) (hy : 0 < y) (hh : 0 < h)
    (hv2 : v < 2) (hn4_32 : n4 < 32) (hn4_vm : n4 ≤ v * m)
    (hn4_y : n4 ^ 2 < 2048 * y ^ 3)
    (hd : y * m / (v * h ^ 2) < (1 : ℝ) / 1000) :
    n4 < h := by
  have h1 : 1000 * (y * m) < v * h ^ 2 := by
    have h' := (div_lt_iff₀ (by positivity : 0 < v * h ^ 2)).mp hd
    linarith
  have h2 : 1000 * y * (v * m) < v ^ 2 * h ^ 2 := by
    have h' := mul_lt_mul_of_pos_left h1 hv
    linarith
  have hvsq : v ^ 2 < 4 := by nlinarith
  have hvh2 : v ^ 2 * h ^ 2 < 4 * h ^ 2 := mul_lt_mul_of_pos_right hvsq (by positivity)
  have h3 : 1000 * y * n4 ≤ 1000 * y * (v * m) :=
    mul_le_mul_of_nonneg_left hn4_vm (by positivity)
  have h250 : 250 * y * n4 < h ^ 2 := by linarith
  have hcube : (250 * y * n4) ^ 3 < (h ^ 2) ^ 3 :=
    pow_lt_pow_left₀ h250 (by positivity) (by norm_num)
  have hn4_5 : n4 ^ 5 < 2048 * y ^ 3 * n4 ^ 3 := by
    have h' := mul_lt_mul_of_pos_right hn4_y (by positivity : 0 < n4 ^ 3)
    linarith
  have hn4_6 : n4 ^ 6 < 32 * n4 ^ 5 := by
    have h' := mul_lt_mul_of_pos_right hn4_32 (by positivity : 0 < n4 ^ 5)
    linarith
  have hyn_pos : 0 < y ^ 3 * n4 ^ 3 := by positivity
  have h6 : n4 ^ 6 < h ^ 6 := by
    have hcube' : 15625000 * (y ^ 3 * n4 ^ 3) < h ^ 6 := by linarith
    have hleft : n4 ^ 6 < 65536 * (y ^ 3 * n4 ^ 3) := by linarith
    linarith
  exact lt_of_pow_lt_pow_left₀ 6 hh.le h6

private lemma norm_n4_pow_38_lt {y1 y2 y3 y4 v q2 q3 q4 m h2 h3 h4 : ℝ}
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy4 : 0 < y4)
    (hv : 0 < v) (hq2 : 0 < q2) (hq3 : 0 < q3) (hq4 : 0 < q4)
    (hm : 0 < m) (hh2 : 0 < h2) (hh3 : 0 < h3) (hh4 : 0 < h4)
    (hy21 : y2 ≤ y1)
    (hv2 : v < 2) (hq2_2 : q2 < 2) (hq3_2 : q3 < 2) (hq4_2 : q4 < 2)
    (hh3_2 : h3 < 2) (hm16 : m < 16)
    (hq2_sq : q2 ^ 2 < 32 * y2 ^ 3)
    (hq3_sq : q3 ^ 2 < 32 * y3 ^ 3)
    (hq4_sq : q4 ^ 2 < 32 * y4 ^ 3)
    (hvh2 : v * h2 ^ 2 < 8 * q2 * h3 * h4 + 4 * y2 * m)
    (hd2 : y2 * m / (v * h2 ^ 2) < (1 : ℝ) / 1000)
    (hd3 : y3 * m / (v * h3 ^ 2) < (1 : ℝ) / 1000) :
    let n4 := min (v * q2 * q3 * q4) (v * m)
    let P := y1 * y2 * y3 * y4 * v * q2 * q3 * q4 * m * h2 * h3 * h4
    0 < n4 ∧ n4 < 32 ∧ n4 ^ 38 < (2 : ℝ) ^ 116 * P ^ 3 := by
  intro n4 P
  have hn4_pos : 0 < n4 := lt_min (by positivity) (by positivity)
  have hn4_le_q : n4 ≤ v * q2 * q3 * q4 := min_le_left _ _
  have hn4_le_vm : n4 ≤ v * m := min_le_right _ _
  have hn4_lt_v : n4 < 16 * v := by nlinarith
  have hn4_lt_32 : n4 < 32 := by linarith
  have hn4_lt_m : n4 < 2 * m := by nlinarith
  have hn4_lt_q2 : n4 < 8 * q2 := by
    have h1 : v * q3 * q4 < 8 := by nlinarith [mul_pos hv hq3]
    have h2 : (v * q3 * q4) * q2 < 8 * q2 := mul_lt_mul_of_pos_right h1 hq2
    linarith
  have hn4_lt_q3 : n4 < 8 * q3 := by
    have h1 : v * q2 * q4 < 8 := by nlinarith [mul_pos hv hq2]
    have h2 : (v * q2 * q4) * q3 < 8 * q3 := mul_lt_mul_of_pos_right h1 hq3
    linarith
  have hn4_lt_q4 : n4 < 8 * q4 := by
    have h1 : v * q2 * q3 < 8 := by nlinarith [mul_pos hv hq2]
    have h2 : (v * q2 * q3) * q4 < 8 * q4 := mul_lt_mul_of_pos_right h1 hq4
    linarith
  have hn4_lt_y2 : n4 ^ 2 < 2048 * y2 ^ 3 := by
    have h1 : n4 ^ 2 < (8 * q2) ^ 2 := pow_lt_pow_left₀ hn4_lt_q2 hn4_pos.le (by norm_num)
    linarith
  have hn4_lt_y3 : n4 ^ 2 < 2048 * y3 ^ 3 := by
    have h1 : n4 ^ 2 < (8 * q3) ^ 2 := pow_lt_pow_left₀ hn4_lt_q3 hn4_pos.le (by norm_num)
    linarith
  have hn4_lt_y4 : n4 ^ 2 < 2048 * y4 ^ 3 := by
    have h1 : n4 ^ 2 < (8 * q4) ^ 2 := pow_lt_pow_left₀ hn4_lt_q4 hn4_pos.le (by norm_num)
    linarith
  have hn4_lt_y1 : n4 ^ 2 < 2048 * y1 ^ 3 := by
    have hy21_3 : y2 ^ 3 ≤ y1 ^ 3 := pow_le_pow_left₀ hy2.le hy21 3
    linarith
  have hn4_lt_h2 : n4 < h2 :=
    n4_lt_h_of_delta hn4_pos hv hy2 hh2 hv2 hn4_lt_32 hn4_le_vm hn4_lt_y2 hd2
  have hn4_lt_h3 : n4 < h3 :=
    n4_lt_h_of_delta hn4_pos hv hy3 hh3 hv2 hn4_lt_32 hn4_le_vm hn4_lt_y3 hd3
  have hn4_lt_h4 : n4 ^ 3 < 576 * h4 := by
    have hd2' : 1000 * (y2 * m) < v * h2 ^ 2 := by
      have h' := (div_lt_iff₀ (by positivity : 0 < v * h2 ^ 2)).mp hd2
      linarith
    have hvh2_pos : 0 < v * h2 ^ 2 := by positivity
    have h9 : v * h2 ^ 2 < 9 * q2 * h3 * h4 := by linarith
    have hq2h3 : q2 * h3 < 4 := by nlinarith
    have h36 : v * h2 ^ 2 < 36 * h4 := by
      have h' := mul_lt_mul_of_pos_right hq2h3 hh4
      linarith
    have hn4_sq : n4 ^ 2 < h2 ^ 2 := pow_lt_pow_left₀ hn4_lt_h2 hn4_pos.le (by norm_num)
    have hmul : n4 * n4 ^ 2 < (16 * v) * h2 ^ 2 :=
      mul_lt_mul'' hn4_lt_v hn4_sq hn4_pos.le (by positivity)
    linarith
  have hv3 : n4 ^ 3 < (16 * v) ^ 3 := pow_lt_pow_left₀ hn4_lt_v hn4_pos.le (by norm_num)
  have hq2_3 : n4 ^ 3 < (8 * q2) ^ 3 := pow_lt_pow_left₀ hn4_lt_q2 hn4_pos.le (by norm_num)
  have hq3_3 : n4 ^ 3 < (8 * q3) ^ 3 := pow_lt_pow_left₀ hn4_lt_q3 hn4_pos.le (by norm_num)
  have hq4_3 : n4 ^ 3 < (8 * q4) ^ 3 := pow_lt_pow_left₀ hn4_lt_q4 hn4_pos.le (by norm_num)
  have hm3 : n4 ^ 3 < (2 * m) ^ 3 := pow_lt_pow_left₀ hn4_lt_m hn4_pos.le (by norm_num)
  have hh2_3 : n4 ^ 3 < h2 ^ 3 := pow_lt_pow_left₀ hn4_lt_h2 hn4_pos.le (by norm_num)
  have hh3_3 : n4 ^ 3 < h3 ^ 3 := pow_lt_pow_left₀ hn4_lt_h3 hn4_pos.le (by norm_num)
  have hh4_3 : (n4 ^ 3) ^ 3 < (576 * h4) ^ 3 :=
    pow_lt_pow_left₀ hn4_lt_h4 (by positivity) (by norm_num)
  have hprod :
      n4 ^ 2 * n4 ^ 2 * n4 ^ 2 * n4 ^ 2 * n4 ^ 3 * n4 ^ 3 * n4 ^ 3 * n4 ^ 3 *
        n4 ^ 3 * n4 ^ 3 * n4 ^ 3 * (n4 ^ 3) ^ 3 <
      (2048 * y1 ^ 3) * (2048 * y2 ^ 3) * (2048 * y3 ^ 3) * (2048 * y4 ^ 3) *
        (16 * v) ^ 3 * (8 * q2) ^ 3 * (8 * q3) ^ 3 * (8 * q4) ^ 3 *
        (2 * m) ^ 3 * h2 ^ 3 * h3 ^ 3 * (576 * h4) ^ 3 := by
    gcongr
  have hP3 : 0 < P ^ 3 := by positivity
  have hconst : (2048 : ℝ) ^ 4 * 16 ^ 3 * 8 ^ 9 * 2 ^ 3 * 576 ^ 3 ≤ (2 : ℝ) ^ 116 := by
    norm_num
  have h38 : n4 ^ 38 < (2 : ℝ) ^ 116 * P ^ 3 := by
    calc
      n4 ^ 38 = n4 ^ 2 * n4 ^ 2 * n4 ^ 2 * n4 ^ 2 * n4 ^ 3 * n4 ^ 3 * n4 ^ 3 * n4 ^ 3 *
          n4 ^ 3 * n4 ^ 3 * n4 ^ 3 * (n4 ^ 3) ^ 3 := by ring
      _ < (2048 * y1 ^ 3) * (2048 * y2 ^ 3) * (2048 * y3 ^ 3) * (2048 * y4 ^ 3) *
          (16 * v) ^ 3 * (8 * q2) ^ 3 * (8 * q3) ^ 3 * (8 * q4) ^ 3 *
          (2 * m) ^ 3 * h2 ^ 3 * h3 ^ 3 * (576 * h4) ^ 3 := hprod
      _ = ((2048 : ℝ) ^ 4 * 16 ^ 3 * 8 ^ 9 * 2 ^ 3 * 576 ^ 3) * P ^ 3 := by
        dsimp only [P]; ring
      _ ≤ (2 : ℝ) ^ 116 * P ^ 3 := mul_le_mul_of_nonneg_right hconst hP3.le
  exact ⟨hn4_pos, hn4_lt_32, h38⟩

private lemma n4_bounds_from_pow_38 {n4 P : ℝ}
    (hn4 : 0 < n4) (hn4_32 : n4 < 32) (hP : 0 < P)
    (h38 : n4 ^ 38 < (2 : ℝ) ^ 116 * P ^ 3) :
    n4 ≤ 64 * P ^ (1 / 200 : ℝ) ∧
    n4 ^ (1 / 2 : ℝ) ≤ 64 * P ^ (1 / 200 : ℝ) ∧
    n4 ^ (1 / 14 : ℝ) ≤ 64 * P ^ (1 / 200 : ℝ) := by
  have h14 : n4 ^ (1 / 14 : ℝ) ≤ 2 * P ^ (1 / 200 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 4200 ≠ 0) (by positivity) ?_
    have hlhs : (n4 ^ (1 / 14 : ℝ)) ^ 4200 = n4 ^ 300 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn4.le]
      have h : (1 / 14 : ℝ) * (4200 : ℕ) = (300 : ℕ) := by norm_num
      rw [h, Real.rpow_natCast]
    have hrhs : (2 * P ^ (1 / 200 : ℝ)) ^ 4200 = (2 : ℝ) ^ 4200 * P ^ 21 := by
      rw [mul_pow, ← Real.rpow_natCast (P ^ (1 / 200 : ℝ)) 4200, ← Real.rpow_mul hP.le]
      have h : (1 / 200 : ℝ) * (4200 : ℕ) = (21 : ℕ) := by norm_num
      rw [h, Real.rpow_natCast]
    rw [hlhs, hrhs]
    have h34 : n4 ^ 34 ≤ (32 : ℝ) ^ 34 := pow_le_pow_left₀ hn4.le hn4_32.le 34
    have h266 : (n4 ^ 38) ^ 7 ≤ ((2 : ℝ) ^ 116 * P ^ 3) ^ 7 :=
      pow_le_pow_left₀ (by positivity) h38.le 7
    have hpow2 : (32 : ℝ) ^ 34 * ((2 : ℝ) ^ 116) ^ 7 ≤ (2 : ℝ) ^ 4200 := by
      calc
        (32 : ℝ) ^ 34 * ((2 : ℝ) ^ 116) ^ 7
            = ((2 : ℝ) ^ 5) ^ 34 * ((2 : ℝ) ^ 116) ^ 7 := by
              rw [show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num]
        _ = (2 : ℝ) ^ (5 * 34 + 116 * 7) := by rw [← pow_mul, ← pow_mul, ← pow_add]
        _ ≤ (2 : ℝ) ^ 4200 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    calc
      n4 ^ 300 = n4 ^ 34 * (n4 ^ 38) ^ 7 := by ring
      _ ≤ (32 : ℝ) ^ 34 * ((2 : ℝ) ^ 116 * P ^ 3) ^ 7 :=
        mul_le_mul h34 h266 (by positivity) (by positivity)
      _ = ((32 : ℝ) ^ 34 * ((2 : ℝ) ^ 116) ^ 7) * P ^ 21 := by ring
      _ ≤ (2 : ℝ) ^ 4200 * P ^ 21 := mul_le_mul_of_nonneg_right hpow2 (by positivity)
  have hr14 : (n4 ^ (1 / 14 : ℝ)) ^ 14 = n4 := by
    simpa using rpow_inv_nat_pow hn4.le (by norm_num : 0 < 14)
  have hn4_le_14 : n4 ≤ 32 * n4 ^ (1 / 14 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 14 ≠ 0) (by positivity) ?_
    rw [mul_pow, hr14]
    have h13 : n4 ^ 13 ≤ (32 : ℝ) ^ 13 := pow_le_pow_left₀ hn4.le hn4_32.le 13
    have h13_14 : (32 : ℝ) ^ 13 ≤ (32 : ℝ) ^ 14 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    calc
      n4 ^ 14 = n4 ^ 13 * n4 := by ring
      _ ≤ (32 : ℝ) ^ 14 * n4 := mul_le_mul_of_nonneg_right (h13.trans h13_14) hn4.le
  have h2_le_14 : n4 ^ (1 / 2 : ℝ) ≤ 32 * n4 ^ (1 / 14 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 14 ≠ 0) (by positivity) ?_
    have hlhs : (n4 ^ (1 / 2 : ℝ)) ^ 14 = n4 ^ 7 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn4.le]
      have h : (1 / 2 : ℝ) * (14 : ℕ) = (7 : ℕ) := by norm_num
      rw [h, Real.rpow_natCast]
    rw [hlhs, mul_pow, hr14]
    have h6 : n4 ^ 6 ≤ (32 : ℝ) ^ 6 := pow_le_pow_left₀ hn4.le hn4_32.le 6
    have h6_14 : (32 : ℝ) ^ 6 ≤ (32 : ℝ) ^ 14 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    calc
      n4 ^ 7 = n4 ^ 6 * n4 := by ring
      _ ≤ (32 : ℝ) ^ 14 * n4 := mul_le_mul_of_nonneg_right (h6.trans h6_14) hn4.le
  have hPr : 0 ≤ P ^ (1 / 200 : ℝ) := by positivity
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma unnorm_vh2 {B v h1 q h2 h3 y m : ℝ} (hB : 0 < B)
    (h : (v / B) * (h1 / B ^ 2) ^ 2 <
      8 * (q / B) * (h2 / B ^ 2) * (h3 / B ^ 2) + 4 * (y / B ^ 2) * (m / B ^ 3)) :
    v * h1 ^ 2 < 8 * q * h2 * h3 + 4 * y * m := by
  have h1' := mul_lt_mul_of_pos_right h (by positivity : 0 < B ^ 5)
  have hl : ((v / B) * (h1 / B ^ 2) ^ 2) * B ^ 5 = v * h1 ^ 2 := by
    field_simp [hB.ne']
  have hr : (8 * (q / B) * (h2 / B ^ 2) * (h3 / B ^ 2) +
      4 * (y / B ^ 2) * (m / B ^ 3)) * B ^ 5 = 8 * q * h2 * h3 + 4 * y * m := by
    field_simp [hB.ne']
  linarith

private lemma unnorm_qhh {B q h2 h3 v h1 y m : ℝ} (hB : 0 < B)
    (h : (q / B) * (h2 / B ^ 2) * (h3 / B ^ 2) <
      8 * (v / B) * (h1 / B ^ 2) ^ 2 + 4 * (y / B ^ 2) * (m / B ^ 3)) :
    q * h2 * h3 < 8 * v * h1 ^ 2 + 4 * y * m := by
  have h1' := mul_lt_mul_of_pos_right h (by positivity : 0 < B ^ 5)
  have hl : ((q / B) * (h2 / B ^ 2) * (h3 / B ^ 2)) * B ^ 5 = q * h2 * h3 := by
    field_simp [hB.ne']
  have hr : (8 * (v / B) * (h1 / B ^ 2) ^ 2 +
      4 * (y / B ^ 2) * (m / B ^ 3)) * B ^ 5 = 8 * v * h1 ^ 2 + 4 * y * m := by
    field_simp [hB.ne']
  linarith

private lemma unnorm_m {B m q2 q3 q4 v : ℝ} (hB : 0 < B)
    (h : m / B ^ 3 < 8 * (q2 / B) * (q3 / B) * (q4 / B) + 8 * (v / B) ^ 3) :
    m < 8 * q2 * q3 * q4 + 8 * v ^ 3 := by
  have h1' := mul_lt_mul_of_pos_right h (by positivity : 0 < B ^ 3)
  have hl : (m / B ^ 3) * B ^ 3 = m := by field_simp [hB.ne']
  have hr : (8 * (q2 / B) * (q3 / B) * (q4 / B) + 8 * (v / B) ^ 3) * B ^ 3 =
      8 * q2 * q3 * q4 + 8 * v ^ 3 := by
    field_simp [hB.ne']
  linarith

theorem geometric_decay_regime2 :
    ∃ C : ℝ, 0 < C ∧
      ∀ B : ℝ, 2 ≤ B →
        ∀ b2 : BoxR2, NonemptyR2 B b2 →
          b2.A2_2D ≤ C * B ^ 4 * (b2.Delta B) ^ (-(1 / 2 : ℝ)) ∧
          b2.A2_3D ≤ C * B ^ 4 * (b2.Delta B) ^ (-(1 / 14 : ℝ)) ∧
          b2.T2_0D ≤ C * B ^ 4 * (b2.Pi2 B) ^ (-(1 / 200 : ℝ)) ∧
          b2.T2_2D ≤ C * B ^ 4 * (b2.Pi2 B) ^ (-(1 / 200 : ℝ)) ∧
          b2.T2_3D ≤ C * B ^ 4 * (b2.Pi2 B) ^ (-(1 / 200 : ℝ)) := by
  rcases deficit_saving_A3 with ⟨C3, hC3_pos, hA3⟩
  refine ⟨max 64 (64 * C3), by positivity, ?_⟩
  set C : ℝ := max 64 (64 * C3)
  have h64_le : (64 : ℝ) ≤ C := le_max_left _ _
  have h64C3_le : 64 * C3 ≤ C := le_max_right _ _
  have hC3_le : C3 ≤ C := by linarith
  intro B hB b2 ⟨p, d, hD_lo, hD_hi, hnd, hb, hd23, _, hd3_lt⟩
  have hBpos : 0 < B := by linarith
  have hB2 : 0 < B ^ 2 := by positivity
  have hnorm := datum_dyadic_norm_ineq d hB hnd hD_lo hD_hi hb
  rcases hnorm with ⟨h0, ⟨hy_le, hy1_lt, hv_lt, hq_lt, hh_lt, hm_lt, hvm_lt⟩, hrel, h4eff⟩
  have hr0 := hrel 0 1 2 (by decide) (by decide) (by decide)
  have hr1 := hrel 1 2 0 (by decide) (by decide) (by decide)
  have hr2 := hrel 2 0 1 (by decide) (by decide) (by decide)
  have hy21_n : (b2.Y2 : ℝ) / B ^ 2 ≤ (b2.Y1 : ℝ) / B ^ 2 := hy_le 0
  have hy31_n : (b2.Y3 : ℝ) / B ^ 2 ≤ (b2.Y1 : ℝ) / B ^ 2 := hy_le 1
  have hy41_n : (b2.Y4 : ℝ) / B ^ 2 ≤ (b2.Y1 : ℝ) / B ^ 2 := hy_le 2
  have hq2_n : (b2.Q2' : ℝ) / B < 2 := hq_lt 0
  have hq3_n : (b2.Q3' : ℝ) / B < 2 := hq_lt 1
  have hq4_n : (b2.Q4' : ℝ) / B < 2 := hq_lt 2
  have hh2_n : (b2.H2 : ℝ) / B ^ 2 < 2 := hh_lt 0
  have hh3_n : (b2.H3 : ℝ) / B ^ 2 < 2 := hh_lt 1
  have hh4_n : (b2.H4 : ℝ) / B ^ 2 < 2 := hh_lt 2
  have hq2_sq_n : ((b2.Q2' : ℝ) / B) ^ 2 < 32 * ((b2.Y2 : ℝ) / B ^ 2) ^ 3 := hr0.2.1
  have hq3_sq_n : ((b2.Q3' : ℝ) / B) ^ 2 < 32 * ((b2.Y3 : ℝ) / B ^ 2) ^ 3 := hr1.2.1
  have hq4_sq_n : ((b2.Q4' : ℝ) / B) ^ 2 < 32 * ((b2.Y4 : ℝ) / B ^ 2) ^ 3 := hr2.2.1
  have hm_rel_n : (b2.M : ℝ) / B ^ 3 <
      8 * ((b2.Q2' : ℝ) / B) * ((b2.Q3' : ℝ) / B) * ((b2.Q4' : ℝ) / B) +
        8 * ((b2.V : ℝ) / B) ^ 3 := hr0.2.2.2.1
  have hqhh0_n : ((b2.Q2' : ℝ) / B) * ((b2.H3 : ℝ) / B ^ 2) * ((b2.H4 : ℝ) / B ^ 2) <
      8 * ((b2.V : ℝ) / B) * ((b2.H2 : ℝ) / B ^ 2) ^ 2 +
        4 * ((b2.Y2 : ℝ) / B ^ 2) * ((b2.M : ℝ) / B ^ 3) := hr0.2.2.2.2.1
  have hvh0_n : ((b2.V : ℝ) / B) * ((b2.H2 : ℝ) / B ^ 2) ^ 2 <
      8 * ((b2.Q2' : ℝ) / B) * ((b2.H3 : ℝ) / B ^ 2) * ((b2.H4 : ℝ) / B ^ 2) +
        4 * ((b2.Y2 : ℝ) / B ^ 2) * ((b2.M : ℝ) / B ^ 3) := hr0.2.2.2.2.2.1
  have hqhh1_n : ((b2.Q3' : ℝ) / B) * ((b2.H4 : ℝ) / B ^ 2) * ((b2.H2 : ℝ) / B ^ 2) <
      8 * ((b2.V : ℝ) / B) * ((b2.H3 : ℝ) / B ^ 2) ^ 2 +
        4 * ((b2.Y3 : ℝ) / B ^ 2) * ((b2.M : ℝ) / B ^ 3) := hr1.2.2.2.2.1
  have hvh1_n : ((b2.V : ℝ) / B) * ((b2.H3 : ℝ) / B ^ 2) ^ 2 <
      8 * ((b2.Q3' : ℝ) / B) * ((b2.H4 : ℝ) / B ^ 2) * ((b2.H2 : ℝ) / B ^ 2) +
        4 * ((b2.Y3 : ℝ) / B ^ 2) * ((b2.M : ℝ) / B ^ 3) := hr1.2.2.2.2.2.1
  have hqhh2_n : ((b2.Q4' : ℝ) / B) * ((b2.H2 : ℝ) / B ^ 2) * ((b2.H3 : ℝ) / B ^ 2) <
      8 * ((b2.V : ℝ) / B) * ((b2.H4 : ℝ) / B ^ 2) ^ 2 +
        4 * ((b2.Y4 : ℝ) / B ^ 2) * ((b2.M : ℝ) / B ^ 3) := hr2.2.2.2.2.1
  have hvh2_n : ((b2.V : ℝ) / B) * ((b2.H4 : ℝ) / B ^ 2) ^ 2 <
      8 * ((b2.Q4' : ℝ) / B) * ((b2.H2 : ℝ) / B ^ 2) * ((b2.H3 : ℝ) / B ^ 2) +
        4 * ((b2.Y4 : ℝ) / B ^ 2) * ((b2.M : ℝ) / B ^ 3) := hr2.2.2.2.2.2.1
  clear h0 hvm_lt h4eff hD_lo hD_hi hnd hb hy_le hq_lt hh_lt hrel hr0 hr1 hr2 d p
  have hY1 : (0 : ℝ) < (b2.Y1 : ℝ) := by unfold BoxR1.Y1; positivity
  have hY2 : (0 : ℝ) < (b2.Y2 : ℝ) := by unfold BoxR1.Y2; positivity
  have hY3 : (0 : ℝ) < (b2.Y3 : ℝ) := by unfold BoxR1.Y3; positivity
  have hY4 : (0 : ℝ) < (b2.Y4 : ℝ) := by unfold BoxR1.Y4; positivity
  have hV : (0 : ℝ) < (b2.V : ℝ) := by unfold BoxR1.V; positivity
  have hQ2 : (0 : ℝ) < (b2.Q2' : ℝ) := by unfold BoxR1.Q2'; positivity
  have hQ3 : (0 : ℝ) < (b2.Q3' : ℝ) := by unfold BoxR1.Q3'; positivity
  have hQ4 : (0 : ℝ) < (b2.Q4' : ℝ) := by unfold BoxR1.Q4'; positivity
  have hM : (0 : ℝ) < (b2.M : ℝ) := by unfold BoxR1.M; positivity
  have hH2 : (0 : ℝ) < (b2.H2 : ℝ) := by unfold BoxR1.H2; positivity
  have hH3 : (0 : ℝ) < (b2.H3 : ℝ) := by unfold BoxR1.H3; positivity
  have hH4 : (0 : ℝ) < (b2.H4 : ℝ) := by unfold BoxR2.H4; positivity
  have hY21 : (b2.Y2 : ℝ) ≤ (b2.Y1 : ℝ) := (div_le_div_iff_of_pos_right hB2).mp hy21_n
  have hY31 : (b2.Y3 : ℝ) ≤ (b2.Y1 : ℝ) := (div_le_div_iff_of_pos_right hB2).mp hy31_n
  have hY41 : (b2.Y4 : ℝ) ≤ (b2.Y1 : ℝ) := (div_le_div_iff_of_pos_right hB2).mp hy41_n
  have hY1_lt : (b2.Y1 : ℝ) < B ^ 2 := by
    have := (div_lt_one hB2).mp hy1_lt; linarith
  have ⟨hA3_raw, hA2_raw⟩ :=
    hA3 B (b2.V : ℝ) (b2.M : ℝ) (b2.Y1 : ℝ) (b2.Y2 : ℝ) (b2.Y3 : ℝ) (b2.Y4 : ℝ)
      (b2.H2 : ℝ) (b2.H3 : ℝ) (b2.H4 : ℝ) (b2.Q2' : ℝ) (b2.Q3' : ℝ) (b2.Q4' : ℝ)
      hBpos hV hM hY1 hY2 hY3 hY4 hH2 hH3 hH4 hQ2 hQ3 hQ4
      hY21 hY31 hY41
      (lt_of_le_of_lt hY21 hY1_lt) (lt_of_le_of_lt hY31 hY1_lt) (lt_of_le_of_lt hY41 hY1_lt)
      ((div_lt_iff₀ hBpos).mp hv_lt)
      ((div_lt_iff₀ hB2).mp hh2_n) ((div_lt_iff₀ hB2).mp hh3_n) ((div_lt_iff₀ hB2).mp hh4_n)
      ((div_lt_iff₀ hBpos).mp hq2_n) ((div_lt_iff₀ hBpos).mp hq3_n) ((div_lt_iff₀ hBpos).mp hq4_n)
      (unnorm_vh2 hBpos hvh0_n) (unnorm_vh2 hBpos hvh1_n) (unnorm_vh2 hBpos hvh2_n)
      (unnorm_qhh hBpos hqhh0_n) (unnorm_qhh hBpos hqhh1_n) (unnorm_qhh hBpos hqhh2_n)
      (unnorm_m hBpos hm_rel_n)
  set y1 : ℝ := (b2.Y1 : ℝ) / B ^ 2
  set y2 : ℝ := (b2.Y2 : ℝ) / B ^ 2
  set y3 : ℝ := (b2.Y3 : ℝ) / B ^ 2
  set y4 : ℝ := (b2.Y4 : ℝ) / B ^ 2
  set v : ℝ := (b2.V : ℝ) / B
  set q2 : ℝ := (b2.Q2' : ℝ) / B
  set q3 : ℝ := (b2.Q3' : ℝ) / B
  set q4 : ℝ := (b2.Q4' : ℝ) / B
  set m : ℝ := (b2.M : ℝ) / B ^ 3
  set h2 : ℝ := (b2.H2 : ℝ) / B ^ 2
  set h3 : ℝ := (b2.H3 : ℝ) / B ^ 2
  set h4 : ℝ := (b2.H4 : ℝ) / B ^ 2
  have hd2_eq : y2 * m / (v * h2 ^ 2) = b2.delta2 := by
    unfold BoxR1.delta2 boxDelta
    dsimp only [y2, m, v, h2]
    field_simp [hBpos.ne', hV.ne', hH2.ne']
  have hd3_eq : y3 * m / (v * h3 ^ 2) = b2.delta3 := by
    unfold BoxR1.delta3 boxDelta
    dsimp only [y3, m, v, h3]
    field_simp [hBpos.ne', hV.ne', hH3.ne']
  have hd2_lt : y2 * m / (v * h2 ^ 2) < (1 : ℝ) / 1000 := by linarith
  have hd3_lt' : y3 * m / (v * h3 ^ 2) < (1 : ℝ) / 1000 := by linarith
  have ⟨hn4_pos, hn4_lt_32, h38⟩ :=
    norm_n4_pow_38_lt (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity) (by positivity) (by positivity) (by positivity)
      hy21_n hv_lt hq2_n hq3_n hq4_n hh3_n hm_lt
      hq2_sq_n hq3_sq_n hq4_sq_n hvh0_n hd2_lt hd3_lt'
  set n4 : ℝ := min (v * q2 * q3 * q4) (v * m)
  set P : ℝ := y1 * y2 * y3 * y4 * v * q2 * q3 * q4 * m * h2 * h3 * h4
  have hP_pos : 0 < P := by positivity
  have ⟨hn4_b0, hn4_b2, hn4_b14⟩ := n4_bounds_from_pow_38 hn4_pos hn4_lt_32 hP_pos h38
  have hn4_le_vm : n4 ≤ v * m := min_le_right _ _
  have hN4_eq : b2.N4 = B ^ 4 * n4 := by
    unfold BoxR1.N4
    have hmul_min : ∀ a b : ℝ, B ^ 4 * min a b = min (B ^ 4 * a) (B ^ 4 * b) := fun a b => by
      rcases le_total a b with hab | hba
      · rw [min_eq_left hab, min_eq_left (mul_le_mul_of_nonneg_left hab (by positivity))]
      · rw [min_eq_right hba, min_eq_right (mul_le_mul_of_nonneg_left hba (by positivity))]
    rw [hmul_min]
    congr 1 <;> dsimp only [v, q2, q3, q4, m] <;> field_simp [hBpos.ne']
  have hN4_pos : 0 < b2.N4 := by rw [hN4_eq]; positivity
  have hratio : b2.N4 / ((b2.V : ℝ) * (b2.M : ℝ)) = n4 / (v * m) := by
    rw [hN4_eq]
    dsimp only [v, m]
    field_simp [hBpos.ne', hV.ne', hM.ne']
  have hDelta_eq : b2.Delta B = max (1 : ℝ) (1 / (v * m)) := by
    unfold BoxR1.Delta
    congr 1
    dsimp only [v, m]
    field_simp [hBpos.ne', hV.ne', hM.ne']
  have hDelta_pos : 0 < b2.Delta B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hPi2_eq : b2.Pi2 B = P⁻¹ := by
    unfold BoxR2.Pi2 BoxR1.Pi1
    dsimp only [P, y1, y2, y3, y4, v, q2, q3, q4, m, h2, h3, h4]
    field_simp [hBpos.ne', hY1.ne', hY2.ne', hY3.ne', hY4.ne', hV.ne', hQ2.ne', hQ3.ne',
      hQ4.ne', hM.ne', hH2.ne', hH3.ne', hH4.ne']
  have hPi2_pos : 0 < b2.Pi2 B := by rw [hPi2_eq]; positivity
  have hPi2_rpow : P ^ (1 / 200 : ℝ) = (b2.Pi2 B) ^ (-(1 / 200 : ℝ)) := by
    rw [hPi2_eq, Real.rpow_neg (by positivity), Real.inv_rpow hP_pos.le, inv_inv]
  have hA2_2D : b2.A2_2D ≤ C * B ^ 4 * (b2.Delta B) ^ (-(1 / 2 : ℝ)) := by
    calc
      b2.A2_2D ≤ C3 * B ^ 4 * (b2.Delta B) ^ (-(1 / 2 : ℝ)) := hA2_raw
      _ ≤ C * B ^ 4 * (b2.Delta B) ^ (-(1 / 2 : ℝ)) := by gcongr
  have hA2_3D : b2.A2_3D ≤ C * B ^ 4 * (b2.Delta B) ^ (-(1 / 14 : ℝ)) := by
    calc
      b2.A2_3D ≤ C3 * B ^ 4 * (b2.Delta B) ^ (-(1 / 14 : ℝ)) := hA3_raw
      _ ≤ C * B ^ 4 * (b2.Delta B) ^ (-(1 / 14 : ℝ)) := by gcongr
  have hT2_0D : b2.T2_0D ≤ C * B ^ 4 * (b2.Pi2 B) ^ (-(1 / 200 : ℝ)) := by
    calc
      b2.T2_0D = B ^ 4 * n4 := hN4_eq
      _ ≤ B ^ 4 * (64 * P ^ (1 / 200 : ℝ)) := by gcongr
      _ = 64 * B ^ 4 * (b2.Pi2 B) ^ (-(1 / 200 : ℝ)) := by rw [hPi2_rpow]; ring
      _ ≤ C * B ^ 4 * (b2.Pi2 B) ^ (-(1 / 200 : ℝ)) := by gcongr
  have hT2_2D : b2.T2_2D ≤ C * B ^ 4 * (b2.Pi2 B) ^ (-(1 / 200 : ℝ)) := by
    have hstep : (n4 / (v * m)) * (max (1 : ℝ) (1 / (v * m))) ^ (-(1 / 2 : ℝ)) ≤
        n4 ^ (1 / 2 : ℝ) := by
      simpa using n4_div_vm_mul_delta_le (k := 2) (by norm_num) hn4_pos hn4_le_vm
    calc
      b2.T2_2D = (b2.N4 / ((b2.V : ℝ) * (b2.M : ℝ))) * b2.A2_2D := rfl
      _ ≤ (b2.N4 / ((b2.V : ℝ) * (b2.M : ℝ))) *
            (C3 * B ^ 4 * (b2.Delta B) ^ (-(1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hA2_raw (by positivity)
      _ = C3 * B ^ 4 * ((n4 / (v * m)) * (max (1 : ℝ) (1 / (v * m))) ^ (-(1 / 2 : ℝ))) := by
        rw [hratio, hDelta_eq]; ring
      _ ≤ C3 * B ^ 4 * (n4 ^ (1 / 2 : ℝ)) := by gcongr
      _ ≤ C3 * B ^ 4 * (64 * P ^ (1 / 200 : ℝ)) := by gcongr
      _ = (64 * C3) * B ^ 4 * (b2.Pi2 B) ^ (-(1 / 200 : ℝ)) := by rw [hPi2_rpow]; ring
      _ ≤ C * B ^ 4 * (b2.Pi2 B) ^ (-(1 / 200 : ℝ)) := by gcongr
  have hT2_3D : b2.T2_3D ≤ C * B ^ 4 * (b2.Pi2 B) ^ (-(1 / 200 : ℝ)) := by
    have hstep : (n4 / (v * m)) * (max (1 : ℝ) (1 / (v * m))) ^ (-(1 / 14 : ℝ)) ≤
        n4 ^ (1 / 14 : ℝ) := by
      simpa using n4_div_vm_mul_delta_le (k := 14) (by norm_num) hn4_pos hn4_le_vm
    calc
      b2.T2_3D = (b2.N4 / ((b2.V : ℝ) * (b2.M : ℝ))) * b2.A2_3D := rfl
      _ ≤ (b2.N4 / ((b2.V : ℝ) * (b2.M : ℝ))) *
            (C3 * B ^ 4 * (b2.Delta B) ^ (-(1 / 14 : ℝ))) :=
        mul_le_mul_of_nonneg_left hA3_raw (by positivity)
      _ = C3 * B ^ 4 * ((n4 / (v * m)) * (max (1 : ℝ) (1 / (v * m))) ^ (-(1 / 14 : ℝ))) := by
        rw [hratio, hDelta_eq]; ring
      _ ≤ C3 * B ^ 4 * (n4 ^ (1 / 14 : ℝ)) := by gcongr
      _ ≤ C3 * B ^ 4 * (64 * P ^ (1 / 200 : ℝ)) := by gcongr
      _ = (64 * C3) * B ^ 4 * (b2.Pi2 B) ^ (-(1 / 200 : ℝ)) := by rw [hPi2_rpow]; ring
      _ ≤ C * B ^ 4 * (b2.Pi2 B) ^ (-(1 / 200 : ℝ)) := by gcongr
  exact ⟨hA2_2D, hA2_3D, hT2_0D, hT2_2D, hT2_3D⟩

end Cl3SecondMoment
end
