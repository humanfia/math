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
import Formal.Cl3SecondMoment.L6_norm_ineq
import Formal.Cl3SecondMoment.D_arith_funcs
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

private lemma rpow_neg_inv_nat_pow {x : ℝ} {k : ℕ} (hk : k ≠ 0) (hx : 0 < x) :
    (x ^ (-(1 / (k : ℝ)))) ^ k = x⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hexp : -(1 / (k : ℝ)) * (k : ℝ) = -1 := by field_simp
  rw [hexp, Real.rpow_neg_one]

private lemma le_mul_rpow_neg_inv_of_pow_le {a c x : ℝ} {k : ℕ}
    (hk : k ≠ 0) (hc : 0 ≤ c) (hx : 0 < x)
    (h : a ^ k ≤ c ^ k * x⁻¹) :
    a ≤ c * x ^ (-(1 / (k : ℝ))) := by
  apply le_of_pow_le_pow_left₀ hk (by positivity)
  calc
    a ^ k ≤ c ^ k * x⁻¹ := h
    _ = c ^ k * (x ^ (-(1 / (k : ℝ)))) ^ k := by rw [rpow_neg_inv_nat_pow hk hx]
    _ = (c * x ^ (-(1 / (k : ℝ)))) ^ k := (mul_pow _ _ _).symm

private lemma rpow_neg_le_1024_mul {x a b : ℝ}
    (hx : (1 : ℝ) / 1024 < x) (hab : a ≤ b) (hba : b - a ≤ 1) :
    x ^ (-b) ≤ 1024 * x ^ (-a) := by
  have hx0 : 0 < x := by linarith
  have hsplit : x ^ (-b) = x ^ (a - b) * x ^ (-a) := by
    rw [← Real.rpow_add hx0]
    congr 1
    ring
  rw [hsplit]
  have hfac : x ^ (a - b) ≤ 1024 := by
    calc
      x ^ (a - b) ≤ ((1 : ℝ) / 1024) ^ (a - b) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hx.le (by linarith)
      _ = (1024 : ℝ) ^ (b - a) := by
        rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
        congr 1
        ring
      _ ≤ (1024 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hba
      _ = 1024 := Real.rpow_one _
  exact mul_le_mul_of_nonneg_right hfac (Real.rpow_nonneg hx0.le _)

private lemma ratio_mul_delta_rpow_le {n4 vm delta pi1 : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hk200 : 6 * k ≤ 200)
    (hn4 : 0 < n4) (hvm : 0 < vm) (hle : n4 ≤ vm)
    (hdelta_pos : 0 < delta) (hdelta_inv : delta⁻¹ ≤ vm)
    (hpi1_gt : (1 : ℝ) / 1024 < pi1)
    (hn4_6 : n4 ^ 6 ≤ 2 ^ 35 * pi1⁻¹) :
    (n4 / vm) * delta ^ (-(1 / (k : ℝ))) ≤ 65536 * pi1 ^ (-(1 / 200) : ℝ) := by
  have hk0 : k ≠ 0 := by omega
  have hpi1_pos : 0 < pi1 := by linarith
  have hr_pos : 0 < n4 / vm := div_pos hn4 hvm
  have hr_le1 : n4 / vm ≤ 1 := (div_le_one hvm).mpr hle
  have hpowk : ((n4 / vm) * delta ^ (-(1 / (k : ℝ)))) ^ k ≤ n4 := by
    rw [mul_pow, rpow_neg_inv_nat_pow hk0 hdelta_pos]
    have hrk : (n4 / vm) ^ k ≤ n4 / vm := by
      simpa using pow_le_pow_of_le_one hr_pos.le hr_le1 hk
    calc
      (n4 / vm) ^ k * delta⁻¹ ≤ (n4 / vm) * vm := by gcongr
      _ = n4 := div_mul_cancel₀ n4 hvm.ne'
  have hconst : (2 : ℝ) ^ 35 ≤ (64 : ℝ) ^ (6 * k) := by
    calc
      (2 : ℝ) ^ 35 ≤ (64 : ℝ) ^ 6 := by norm_num
      _ ≤ (64 : ℝ) ^ (6 * k) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hpow6k : ((n4 / vm) * delta ^ (-(1 / (k : ℝ)))) ^ (6 * k) ≤
      (64 : ℝ) ^ (6 * k) * pi1⁻¹ := by
    calc
      ((n4 / vm) * delta ^ (-(1 / (k : ℝ)))) ^ (6 * k)
          = (((n4 / vm) * delta ^ (-(1 / (k : ℝ)))) ^ k) ^ 6 := by
            rw [mul_comm 6 k, pow_mul]
      _ ≤ n4 ^ 6 := by gcongr
      _ ≤ (2 : ℝ) ^ 35 * pi1⁻¹ := hn4_6
      _ ≤ (64 : ℝ) ^ (6 * k) * pi1⁻¹ := by gcongr
  have hstep : (n4 / vm) * delta ^ (-(1 / (k : ℝ))) ≤
      64 * pi1 ^ (-(1 / ((6 * k : ℕ) : ℝ))) :=
    le_mul_rpow_neg_inv_of_pow_le (by omega) (by norm_num) hpi1_pos hpow6k
  have h6k_pos : (0 : ℝ) < ((6 * k : ℕ) : ℝ) := by positivity
  have h6k_ge1 : (1 : ℝ) ≤ ((6 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 6 * k)
  have h6k_le : ((6 * k : ℕ) : ℝ) ≤ 200 := by exact_mod_cast hk200
  have hab : (1 : ℝ) / 200 ≤ 1 / ((6 * k : ℕ) : ℝ) :=
    one_div_le_one_div_of_le h6k_pos h6k_le
  have hba : 1 / ((6 * k : ℕ) : ℝ) - (1 : ℝ) / 200 ≤ 1 := by
    have : 1 / ((6 * k : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ h6k_ge1 h6k_pos.le
    linarith
  have hrp : pi1 ^ (-(1 / ((6 * k : ℕ) : ℝ))) ≤ 1024 * pi1 ^ (-(1 / 200) : ℝ) :=
    rpow_neg_le_1024_mul hpi1_gt hab hba
  calc
    (n4 / vm) * delta ^ (-(1 / (k : ℝ)))
        ≤ 64 * pi1 ^ (-(1 / ((6 * k : ℕ) : ℝ))) := hstep
    _ ≤ 64 * (1024 * pi1 ^ (-(1 / 200) : ℝ)) := by gcongr
    _ = 65536 * pi1 ^ (-(1 / 200) : ℝ) := by ring

private lemma median3_ge_imp_fst_or_snd {c x y z : ℝ} (h : c ≤ median3 x y z) :
    c ≤ x ∨ c ≤ y := by
  unfold median3 at h
  rcases le_max_iff.mp h with h1 | h2
  · exact Or.inl (le_min_iff.mp h1).1
  · exact le_max_iff.mp (le_min_iff.mp h2).1

private lemma vm_le_32_delta_inv {vm : ℝ} (hvm : 0 < vm) (hvm_lt : vm < 32) :
    vm ≤ 32 * (max (1 : ℝ) (1 / vm))⁻¹ := by
  rcases le_total (1 : ℝ) (1 / vm) with h | h
  · rw [max_eq_right h, one_div, inv_inv]
    linarith
  · rw [max_eq_left h, inv_one, mul_one]
    exact hvm_lt.le

private lemma boxDelta_rescale {B Y V M H : ℝ} (hB : 0 < B) (hV : 0 < V) (hH : 0 < H) :
    boxDelta Y V M H = boxDelta (Y / B ^ 2) (V / B) (M / B ^ 3) (H / B ^ 2) := by
  unfold boxDelta
  field_simp

private lemma unscale_M {B M Q2 Q3 Q4 V : ℝ} (hB : 0 < B)
    (h : M / B ^ 3 < 8 * (Q2 / B) * (Q3 / B) * (Q4 / B) + 8 * (V / B) ^ 3) :
    M < 8 * Q2 * Q3 * Q4 + 8 * V ^ 3 := by
  have h' := mul_lt_mul_of_pos_right h (pow_pos hB 3)
  have hL : M / B ^ 3 * B ^ 3 = M := by field_simp
  have hR : (8 * (Q2 / B) * (Q3 / B) * (Q4 / B) + 8 * (V / B) ^ 3) * B ^ 3 =
      8 * Q2 * Q3 * Q4 + 8 * V ^ 3 := by
    field_simp
  rwa [hL, hR] at h'

private lemma unscale_bilin_q {B Q Hk Hl V Hj Y M : ℝ} (hB : 0 < B)
    (h : (Q / B) * (Hk / B ^ 2) * (Hl / B ^ 2) <
      8 * (V / B) * (Hj / B ^ 2) ^ 2 + 4 * (Y / B ^ 2) * (M / B ^ 3)) :
    Q * Hk * Hl < 8 * V * Hj ^ 2 + 4 * Y * M := by
  have h' := mul_lt_mul_of_pos_right h (pow_pos hB 5)
  have hL : (Q / B) * (Hk / B ^ 2) * (Hl / B ^ 2) * B ^ 5 = Q * Hk * Hl := by
    field_simp
  have hR : (8 * (V / B) * (Hj / B ^ 2) ^ 2 + 4 * (Y / B ^ 2) * (M / B ^ 3)) * B ^ 5 =
      8 * V * Hj ^ 2 + 4 * Y * M := by
    field_simp
  rwa [hL, hR] at h'

private lemma unscale_bilin_v {B Q Hk Hl V Hj Y M : ℝ} (hB : 0 < B)
    (h : (V / B) * (Hj / B ^ 2) ^ 2 <
      8 * (Q / B) * (Hk / B ^ 2) * (Hl / B ^ 2) + 4 * (Y / B ^ 2) * (M / B ^ 3)) :
    V * Hj ^ 2 < 8 * Q * Hk * Hl + 4 * Y * M := by
  have h' := mul_lt_mul_of_pos_right h (pow_pos hB 5)
  have hL : (V / B) * (Hj / B ^ 2) ^ 2 * B ^ 5 = V * Hj ^ 2 := by
    field_simp
  have hR : (8 * (Q / B) * (Hk / B ^ 2) * (Hl / B ^ 2) + 4 * (Y / B ^ 2) * (M / B ^ 3)) * B ^ 5 =
      8 * Q * Hk * Hl + 4 * Y * M := by
    field_simp
  rwa [hL, hR] at h'

private lemma norm_A1_2D_le {y2 y3 y4 v m h2 h3 h4 : ℝ}
    (hy2 : 0 < y2) (hv : 0 < v) (hm : 0 < m) (hh2 : 0 < h2) (hh3 : 0 < h3)
    (hy2_lt : y2 < 1) (hy3_lt : y3 < 1) (hh32 : h3 ≤ h2) (hvm_lt : v * m < 32)
    (hmed : (1 : ℝ) / 1000 ≤ boxDeltaMid y2 y3 y4 v m h2 h3 h4) :
    v * h3 * Real.sqrt y2 ≤ 180 * (max (1 : ℝ) (1 / (v * m))) ^ (-(1 / 2) : ℝ) := by
  have hDelta_pos : 0 < max (1 : ℝ) (1 / (v * m)) :=
    lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hvm_le : v * m ≤ 32 * (max (1 : ℝ) (1 / (v * m)))⁻¹ :=
    vm_le_32_delta_inv (mul_pos hv hm) hvm_lt
  have hvh3_le : v * h3 ^ 2 ≤ 1000 * m := by
    rcases median3_ge_imp_fst_or_snd hmed with h2m | h3m
    · unfold boxDelta at h2m
      have h1 : (1 : ℝ) / 1000 * (v * h2 ^ 2) ≤ y2 * m := (le_div_iff₀ (by positivity)).mp h2m
      have hvh : v * h3 ^ 2 ≤ v * h2 ^ 2 := by gcongr
      nlinarith
    · unfold boxDelta at h3m
      have h1 : (1 : ℝ) / 1000 * (v * h3 ^ 2) ≤ y3 * m := (le_div_iff₀ (by positivity)).mp h3m
      nlinarith
  have hsq : (v * h3 * Real.sqrt y2) ^ 2 ≤ 180 ^ 2 * (max (1 : ℝ) (1 / (v * m)))⁻¹ := by
    have hsq_eq : (v * h3 * Real.sqrt y2) ^ 2 = v * y2 * (v * h3 ^ 2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hy2.le]
      ring
    rw [hsq_eq]
    have hy2_le : y2 ≤ 1 := hy2_lt.le
    calc
      v * y2 * (v * h3 ^ 2) ≤ v * 1 * (1000 * m) := by gcongr
      _ = 1000 * (v * m) := by ring
      _ ≤ 1000 * (32 * (max (1 : ℝ) (1 / (v * m)))⁻¹) := by gcongr
      _ = 32000 * (max (1 : ℝ) (1 / (v * m)))⁻¹ := by ring
      _ ≤ 180 ^ 2 * (max (1 : ℝ) (1 / (v * m)))⁻¹ := by
        have : (0 : ℝ) ≤ (max (1 : ℝ) (1 / (v * m)))⁻¹ := by positivity
        linarith
  simpa using le_mul_rpow_neg_inv_of_pow_le (k := 2) (by norm_num) (by norm_num) hDelta_pos hsq

private lemma norm_h4eff_le_81_h4 {y2 v q2 m h2 h3 h4 : ℝ}
    (hy2 : 0 < y2) (hq2 : 0 < q2) (hm : 0 < m) (hh3 : 0 < h3)
    (hcase : 1000 * y2 * m < v * h2 ^ 2)
    (hbilin : v * h2 ^ 2 < 8 * q2 * h3 * h4 + 4 * y2 * m) :
    (8 * v * h2 ^ 2 + 4 * y2 * m) / (q2 * h3) ≤ 81 * h4 := by
  have hy2m : 0 < y2 * m := mul_pos hy2 hm
  rw [div_le_iff₀ (mul_pos hq2 hh3)]
  have h1 : 8 * v * h2 ^ 2 + 4 * y2 * m ≤ 9 * v * h2 ^ 2 := by linarith
  have h2 : v * h2 ^ 2 ≤ 9 * q2 * h3 * h4 := by linarith
  linarith

private lemma norm_A1_3D_case_b {y2 y3 y4 v q2 q3 q4 m h2 h3 h4 h4eff : ℝ}
    (hv : 0 < v) (hq2 : 0 < q2) (hq3 : 0 < q3) (hq4 : 0 < q4) (hm : 0 < m)
    (hh2 : 0 < h2) (hh3 : 0 < h3) (hh4 : 0 < h4) (hh4eff : 0 < h4eff)
    (hy2_lt : y2 < 1) (hy3_lt : y3 < 1) (hy4_lt : y4 < 1)
    (hh32 : h3 ≤ h2) (hh43 : h4 ≤ h3)
    (hvm_lt : v * m < 32)
    (hm_ub : m < 8 * q2 * q3 * q4 + 8 * v ^ 3)
    (hq4_h23 : q4 * h2 * h3 < 8 * v * h4 ^ 2 + 4 * y4 * m)
    (hvh2_le : v * h2 ^ 2 ≤ 1000 * y2 * m)
    (heff1 : h4eff ≤ 2 * h3)
    (heff2 : h4eff ≤ (8 * v * h2 ^ 2 + 4 * y2 * m) / (q2 * h3))
    (heff3 : h4eff ≤ (8 * v * h3 ^ 2 + 4 * y3 * m) / (q3 * h2)) :
    v * h2 * h3 * h4eff / m ≤ (10 ^ 7 : ℝ) * (max (1 : ℝ) (1 / (v * m))) ^ (-(1 / 14) : ℝ) := by
  have hΔ_ge1 : (1 : ℝ) ≤ max (1 : ℝ) (1 / (v * m)) := le_max_left _ _
  have hΔ_pos : 0 < max (1 : ℝ) (1 / (v * m)) := lt_of_lt_of_le zero_lt_one hΔ_ge1
  have hvm_le : v * m ≤ 32 * (max (1 : ℝ) (1 / (v * m)))⁻¹ :=
    vm_le_32_delta_inv (mul_pos hv hm) hvm_lt
  have hvh2 : v * h2 ^ 2 ≤ 1000 * m := by nlinarith
  have hvh3 : v * h3 ^ 2 ≤ 1000 * m := le_trans (by gcongr) hvh2
  have hvh4 : v * h4 ^ 2 ≤ 1000 * m := le_trans (by gcongr) hvh3
  set a : ℝ := v * h2 * h3 * h4eff / m
  have ha_pos : 0 < a := by positivity
  have ha_sq1 : a ^ 2 ≤ 4 * 1000 ^ 3 * (m / v) := by
    have ha_le1 : a ≤ 2 * v * h2 * h3 ^ 2 / m := by
      calc
        a = v * h2 * h3 * h4eff / m := rfl
        _ ≤ v * h2 * h3 * (2 * h3) / m := by gcongr
        _ = 2 * v * h2 * h3 ^ 2 / m := by ring
    calc
      a ^ 2 ≤ (2 * v * h2 * h3 ^ 2 / m) ^ 2 := by gcongr
      _ = 4 * (v * h2 ^ 2) * (v * h3 ^ 2) ^ 2 / (v * m ^ 2) := by
        field_simp
        ring
      _ ≤ 4 * (1000 * m) * (1000 * m) ^ 2 / (v * m ^ 2) := by gcongr
      _ = 4 * 1000 ^ 3 * (m / v) := by field_simp
  have ha_le2 : a ≤ 8004 * v * h2 / q2 := by
    have hnum2 : 8 * v * h2 ^ 2 + 4 * y2 * m ≤ 8004 * m := by nlinarith
    calc
      a = v * h2 * h3 * h4eff / m := rfl
      _ ≤ v * h2 * h3 * ((8 * v * h2 ^ 2 + 4 * y2 * m) / (q2 * h3)) / m := by gcongr
      _ ≤ v * h2 * h3 * (8004 * m / (q2 * h3)) / m := by gcongr
      _ = 8004 * v * h2 / q2 := by field_simp
  have ha_le3 : a ≤ 8004 * v * h3 / q3 := by
    have hnum3 : 8 * v * h3 ^ 2 + 4 * y3 * m ≤ 8004 * m := by nlinarith
    calc
      a = v * h2 * h3 * h4eff / m := rfl
      _ ≤ v * h2 * h3 * ((8 * v * h3 ^ 2 + 4 * y3 * m) / (q3 * h2)) / m := by gcongr
      _ ≤ v * h2 * h3 * (8004 * m / (q3 * h2)) / m := by gcongr
      _ = 8004 * v * h3 / q3 := by field_simp
  have hh23 : h2 * h3 ≤ 8004 * m / q4 := by
    have hnum4 : q4 * h2 * h3 ≤ 8004 * m := by nlinarith
    rw [le_div_iff₀ hq4]
    linarith
  have ha_sq2 : a ^ 2 ≤ 8004 ^ 3 * v ^ 2 * m / (q2 * q3 * q4) := by
    calc
      a ^ 2 = a * a := sq a
      _ ≤ (8004 * v * h2 / q2) * (8004 * v * h3 / q3) := by gcongr
      _ = 8004 ^ 2 * v ^ 2 * (h2 * h3) / (q2 * q3) := by ring
      _ ≤ 8004 ^ 2 * v ^ 2 * (8004 * m / q4) / (q2 * q3) := by gcongr
      _ = 8004 ^ 3 * v ^ 2 * m / (q2 * q3 * q4) := by field_simp
  have ha4 : a ^ 4 ≤ (10 ^ 7 : ℝ) ^ 4 * (max (1 : ℝ) (1 / (v * m)))⁻¹ := by
    by_cases hmq : m ≤ 16 * q2 * q3 * q4
    · have hq_rat : m / (q2 * q3 * q4) ≤ 16 :=
        (div_le_iff₀ (by positivity)).mpr (by linarith)
      calc
        a ^ 4 = a ^ 2 * a ^ 2 := by ring
        _ ≤ (8004 ^ 3 * v ^ 2 * m / (q2 * q3 * q4)) * (4 * 1000 ^ 3 * (m / v)) := by gcongr
        _ = 4 * 1000 ^ 3 * 8004 ^ 3 * (v * m) * (m / (q2 * q3 * q4)) := by field_simp
        _ ≤ 4 * 1000 ^ 3 * 8004 ^ 3 * (32 * (max (1 : ℝ) (1 / (v * m)))⁻¹) * 16 := by gcongr
        _ = (4 * 1000 ^ 3 * 8004 ^ 3 * 32 * 16) * (max (1 : ℝ) (1 / (v * m)))⁻¹ := by ring
        _ ≤ (10 ^ 7 : ℝ) ^ 4 * (max (1 : ℝ) (1 / (v * m)))⁻¹ :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    · have hm_v3 : m ≤ 16 * v ^ 3 := by linarith
      have hv_rat : m / v ^ 3 ≤ 16 :=
        (div_le_iff₀ (by positivity)).mpr (by linarith)
      calc
        a ^ 4 = (a ^ 2) ^ 2 := by ring
        _ ≤ (4 * 1000 ^ 3 * (m / v)) ^ 2 := by gcongr
        _ = 16 * 1000 ^ 6 * (v * m) * (m / v ^ 3) := by
          field_simp
          ring
        _ ≤ 16 * 1000 ^ 6 * (32 * (max (1 : ℝ) (1 / (v * m)))⁻¹) * 16 := by gcongr
        _ = (16 * 1000 ^ 6 * 32 * 16) * (max (1 : ℝ) (1 / (v * m)))⁻¹ := by ring
        _ ≤ (10 ^ 7 : ℝ) ^ 4 * (max (1 : ℝ) (1 / (v * m)))⁻¹ :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have ha_4 : a ≤ (10 ^ 7 : ℝ) * (max (1 : ℝ) (1 / (v * m))) ^ (-(1 / 4) : ℝ) := by
    simpa using le_mul_rpow_neg_inv_of_pow_le (k := 4) (by norm_num) (by norm_num) hΔ_pos ha4
  exact ha_4.trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hΔ_ge1 (by norm_num)) (by positivity))

private lemma norm_n4_pow6_le {y1 y2 y3 y4 v q2 q3 q4 m h2 h3 h4 : ℝ}
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy4 : 0 < y4)
    (hv : 0 < v) (hq2 : 0 < q2) (hq3 : 0 < q3) (hq4 : 0 < q4) (hm : 0 < m)
    (hh2 : 0 < h2) (hh3 : 0 < h3) (hh4 : 0 < h4)
    (hy2_le_y1 : y2 ≤ y1) (hy2_le1 : y2 ≤ 1) (hy3_le1 : y3 ≤ 1) (hy4_le1 : y4 ≤ 1)
    (hv_le2 : v ≤ 2) (hq3_le2 : q3 ≤ 2) (hh2_le2 : h2 ≤ 2) (hh3_le2 : h3 ≤ 2)
    (hh32 : h3 ≤ h2) (hh43 : h4 ≤ h3)
    (hv_sq : v ^ 2 ≤ 32 * y2 * y3 * y4)
    (hq2_sq : q2 ^ 2 ≤ 32 * y2 ^ 3)
    (hq3_sq : q3 ^ 2 ≤ 32 * y3 ^ 3)
    (hq4_sq : q4 ^ 2 ≤ 32 * y4 ^ 3)
    (hy3_m : y3 * m ≤ 8 * q3 * h2 * h4 + 8 * v * h3 ^ 2) :
    (min (v * q2 * q3 * q4) (v * m)) ^ 6 ≤
      (2 : ℝ) ^ 35 * (y1 * y2 * y3 * y4 * v * q2 * q3 * q4 * m * h2 * h3) := by
  set n4 : ℝ := min (v * q2 * q3 * q4) (v * m)
  have hn4_vq : n4 ≤ v * q2 * q3 * q4 := min_le_left _ _
  have hn4_vm : n4 ≤ v * m := min_le_right _ _
  have hn4_pos : 0 < n4 := lt_min (by positivity) (by positivity)
  have hn4_m : n4 ≤ 2 * m := by nlinarith
  have hn4_y234_sq : n4 ^ 2 ≤ (2 ^ 10 * (y2 * y3 * y4) ^ 2) ^ 2 := by
    calc
      n4 ^ 2 ≤ (v * q2 * q3 * q4) ^ 2 := by gcongr
      _ = v ^ 2 * q2 ^ 2 * q3 ^ 2 * q4 ^ 2 := by ring
      _ ≤ (32 * y2 * y3 * y4) * (32 * y2 ^ 3) * (32 * y3 ^ 3) * (32 * y4 ^ 3) := by gcongr
      _ = (2 ^ 10 * (y2 * y3 * y4) ^ 2) ^ 2 := by ring
  have hn4_y234 : n4 ≤ 2 ^ 10 * (y2 * y3 * y4) ^ 2 :=
    le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hn4_y234_sq
  have hy234_le_y1 : y2 * y3 * y4 ≤ y1 := by
    calc
      y2 * y3 * y4 ≤ y1 * 1 * 1 := by gcongr
      _ = y1 := by ring
  have hn4_y1234 : n4 ≤ 2 ^ 10 * (y1 * y2 * y3 * y4) := by
    calc
      n4 ≤ 2 ^ 10 * (y2 * y3 * y4) ^ 2 := hn4_y234
      _ = 2 ^ 10 * ((y2 * y3 * y4) * (y2 * y3 * y4)) := by ring
      _ ≤ 2 ^ 10 * (y1 * (y2 * y3 * y4)) := by gcongr
      _ = 2 ^ 10 * (y1 * y2 * y3 * y4) := by ring
  have hy234_le_y3 : y2 * y3 * y4 ≤ y3 := by
    calc
      y2 * y3 * y4 ≤ 1 * y3 * 1 := by gcongr
      _ = y3 := by ring
  have hn4_y3sq : n4 ≤ 2 ^ 10 * y3 ^ 2 := hn4_y234.trans (by gcongr)
  have hy3m_le_h3 : y3 * m ≤ 64 * h3 := by
    have ht1 : 8 * q3 * h2 * h4 ≤ 32 * h3 := by
      calc
        8 * q3 * h2 * h4 ≤ 8 * 2 * 2 * h3 := by gcongr
        _ = 32 * h3 := by ring
    have ht2 : 8 * v * h3 ^ 2 ≤ 32 * h3 := by
      calc
        8 * v * h3 ^ 2 = 8 * v * h3 * h3 := by ring
        _ ≤ 8 * 2 * 2 * h3 := by gcongr
        _ = 32 * h3 := by ring
    linarith
  have hy3m_le_h2 : y3 * m ≤ 64 * h2 := by linarith
  have hn4_h23 : n4 ^ 3 ≤ 2 ^ 24 * (h2 * h3) := by
    calc
      n4 ^ 3 = n4 * n4 ^ 2 := by ring
      _ ≤ (2 ^ 10 * y3 ^ 2) * (2 * m) ^ 2 := by gcongr
      _ = 2 ^ 12 * ((y3 * m) * (y3 * m)) := by ring
      _ ≤ 2 ^ 12 * ((64 * h2) * (64 * h3)) := by gcongr
      _ = 2 ^ 24 * (h2 * h3) := by ring
  calc
    n4 ^ 6 = n4 * n4 * n4 * n4 ^ 3 := by ring
    _ ≤ (2 ^ 10 * (y1 * y2 * y3 * y4)) * (v * q2 * q3 * q4) * (2 * m) *
          (2 ^ 24 * (h2 * h3)) := by gcongr
    _ = (2 : ℝ) ^ 35 * (y1 * y2 * y3 * y4 * v * q2 * q3 * q4 * m * h2 * h3) := by ring

private lemma norm_prod_lt_1024 {y1 y2 y3 y4 v q2 q3 q4 m h2 h3 : ℝ}
    (hy1 : 0 < y1) (hy3 : 0 < y3) (hy4 : 0 < y4)
    (hv : 0 < v) (hq2 : 0 < q2) (hq3 : 0 < q3) (hq4 : 0 < q4) (hm : 0 < m)
    (hh2 : 0 < h2) (hh3 : 0 < h3)
    (hy1_lt : y1 < 1) (hy2_le : y2 ≤ 1) (hy3_le : y3 ≤ 1) (hy4_le : y4 ≤ 1)
    (hv_le : v ≤ 2) (hq2_le : q2 ≤ 2) (hq3_le : q3 ≤ 2) (hq4_le : q4 ≤ 2)
    (hm_le : m ≤ 16) (hh2_le : h2 ≤ 2) (hh3_le : h3 ≤ 2) :
    y1 * y2 * y3 * y4 * v * q2 * q3 * q4 * m * h2 * h3 < 1024 := by
  have hle : y1 * y2 * y3 * y4 * v * q2 * q3 * q4 * m * h2 * h3 ≤
      y1 * 1 * 1 * 1 * 2 * 2 * 2 * 2 * 16 * 2 * 2 := by gcongr
  linarith

theorem geometric_decay_regime1 :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 2 ≤ B → ∀ b1 : BoxR1, NonemptyR1 B b1 →
      b1.A1_2D ≤ C * B ^ 4 * (b1.Delta B) ^ (-(1 / 2) : ℝ) ∧
      b1.A1_3D ≤ C * B ^ 4 * (b1.Delta B) ^ (-(1 / 14) : ℝ) ∧
      b1.T1_0D ≤ C * B ^ 4 * (b1.Pi1 B) ^ (-(1 / 200) : ℝ) ∧
      b1.T1_2D ≤ C * B ^ 4 * (b1.Pi1 B) ^ (-(1 / 200) : ℝ) ∧
      b1.T1_3D ≤ C * B ^ 4 * (b1.Pi1 B) ^ (-(1 / 200) : ℝ) := by
  rcases deficit_saving_A2_and_case1 with ⟨C0, _, hL63a⟩
  let C3D : ℝ := max (81 * C0) (10 ^ 7)
  have hC3D_ge1 : 81 * C0 ≤ C3D := le_max_left _ _
  have hC3D_ge2 : (10 ^ 7 : ℝ) ≤ C3D := le_max_right _ _
  refine ⟨65536 * C3D, by linarith, ?_⟩
  intro B hB b1 ⟨p, d, hD_lo, hD_hi, hnd, hbox, hn32, hn43, hmed⟩
  have hB_pos : 0 < B := by linarith
  have hB2_pos : 0 < B ^ 2 := sq_pos_of_pos hB_pos
  have hB3_pos : 0 < B ^ 3 := pow_pos hB_pos 3
  let b2 : BoxR2 := ⟨b1, dyadExp d.n4.natAbs⟩
  have hb2 : d.toBoxR2 = b2 := congrArg (BoxR2.mk · (dyadExp d.n4.natAbs)) hbox
  have hY1_pos : (0 : ℝ) < b1.Y1 := by simp [BoxR1.Y1]
  have hY2_pos : (0 : ℝ) < b1.Y2 := by simp [BoxR1.Y2]
  have hY3_pos : (0 : ℝ) < b1.Y3 := by simp [BoxR1.Y3]
  have hY4_pos : (0 : ℝ) < b1.Y4 := by simp [BoxR1.Y4]
  have hV_pos : (0 : ℝ) < b1.V := by simp [BoxR1.V]
  have hQ2'_pos : (0 : ℝ) < b1.Q2' := by simp [BoxR1.Q2']
  have hQ3'_pos : (0 : ℝ) < b1.Q3' := by simp [BoxR1.Q3']
  have hQ4'_pos : (0 : ℝ) < b1.Q4' := by simp [BoxR1.Q4']
  have hM_pos : (0 : ℝ) < b1.M := by simp [BoxR1.M]
  have hH2_pos : (0 : ℝ) < b1.H2 := by simp [BoxR1.H2]
  have hH3_pos : (0 : ℝ) < b1.H3 := by simp [BoxR1.H3]
  have hH4_pos : (0 : ℝ) < b2.H4 := by simp [BoxR2.H4]
  obtain ⟨_, ⟨hYF_le, hy1_lt, hv_lt, hQF_lt, hHF_lt, hm_lt, hvm_lt⟩, htri, hord⟩ :=
    datum_dyadic_norm_ineq d hB hnd hD_lo hD_hi hb2
  obtain ⟨hH32_nat, hH43_nat, _, _⟩ := hord hn32 hn43
  obtain ⟨hv_sq, hq2_sq, _, hm_ub, hq2_h34, hv_h2sq, _⟩ :=
    htri 0 1 2 (by decide) (by decide) (by decide)
  obtain ⟨_, hq3_sq, _, _, hq3_h24, hv_h3sq, hy3_m⟩ :=
    htri 1 0 2 (by decide) (by decide) (by decide)
  obtain ⟨_, hq4_sq, _, _, hq4_h23, hv_h4sq, _⟩ :=
    htri 2 0 1 (by decide) (by decide) (by decide)
  let y1 : ℝ := (b1.Y1 : ℝ) / B ^ 2
  let y2 : ℝ := (b1.Y2 : ℝ) / B ^ 2
  let y3 : ℝ := (b1.Y3 : ℝ) / B ^ 2
  let y4 : ℝ := (b1.Y4 : ℝ) / B ^ 2
  let v : ℝ := (b1.V : ℝ) / B
  let q2 : ℝ := (b1.Q2' : ℝ) / B
  let q3 : ℝ := (b1.Q3' : ℝ) / B
  let q4 : ℝ := (b1.Q4' : ℝ) / B
  let m : ℝ := (b1.M : ℝ) / B ^ 3
  let h2 : ℝ := (b1.H2 : ℝ) / B ^ 2
  let h3 : ℝ := (b1.H3 : ℝ) / B ^ 2
  let h4 : ℝ := (b2.H4 : ℝ) / B ^ 2
  have hy1_pos : 0 < y1 := div_pos hY1_pos hB2_pos
  have hy2_pos : 0 < y2 := div_pos hY2_pos hB2_pos
  have hy3_pos : 0 < y3 := div_pos hY3_pos hB2_pos
  have hy4_pos : 0 < y4 := div_pos hY4_pos hB2_pos
  have hv_pos : 0 < v := div_pos hV_pos hB_pos
  have hq2_pos : 0 < q2 := div_pos hQ2'_pos hB_pos
  have hq3_pos : 0 < q3 := div_pos hQ3'_pos hB_pos
  have hq4_pos : 0 < q4 := div_pos hQ4'_pos hB_pos
  have hm_pos : 0 < m := div_pos hM_pos hB3_pos
  have hh2_pos : 0 < h2 := div_pos hH2_pos hB2_pos
  have hh3_pos : 0 < h3 := div_pos hH3_pos hB2_pos
  have hh4_pos : 0 < h4 := div_pos hH4_pos hB2_pos
  have hy2_le_y1 : y2 ≤ y1 := hYF_le 0
  have hy3_le_y1 : y3 ≤ y1 := hYF_le 1
  have hy4_le_y1 : y4 ≤ y1 := hYF_le 2
  have hy2_lt : y2 < 1 := lt_of_le_of_lt hy2_le_y1 hy1_lt
  have hy3_lt : y3 < 1 := lt_of_le_of_lt hy3_le_y1 hy1_lt
  have hy4_lt : y4 < 1 := lt_of_le_of_lt hy4_le_y1 hy1_lt
  have hq2_lt : q2 < 2 := hQF_lt 0
  have hq3_lt : q3 < 2 := hQF_lt 1
  have hq4_lt : q4 < 2 := hQF_lt 2
  have hh2_lt : h2 < 2 := hHF_lt 0
  have hh3_lt : h3 < 2 := hHF_lt 1
  have hh4_lt : h4 < 2 := hHF_lt 2
  have hh32 : h3 ≤ h2 :=
    div_le_div_of_nonneg_right (by exact_mod_cast hH32_nat) hB2_pos.le
  have hh43 : h4 ≤ h3 :=
    div_le_div_of_nonneg_right (by exact_mod_cast hH43_nat) hB2_pos.le
  let h4eff : ℝ :=
    min (2 * h3)
      (min ((8 * v * h2 ^ 2 + 4 * y2 * m) / (q2 * h3))
           ((8 * v * h3 ^ 2 + 4 * y3 * m) / (q3 * h2)))
  let n4 : ℝ := min (v * q2 * q3 * q4) (v * m)
  have hh4eff_pos : 0 < h4eff :=
    lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hn4_pos : 0 < n4 := lt_min (by positivity) (by positivity)
  have hDelta_eq : b1.Delta B = max (1 : ℝ) (1 / (v * m)) := by
    unfold BoxR1.Delta
    congr 1
    dsimp only [v, m]
    field_simp
  have hDelta_pos : 0 < b1.Delta B := by
    rw [hDelta_eq]
    exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hDelta_inv : (b1.Delta B)⁻¹ ≤ v * m := by
    rw [hDelta_eq]
    have h1 : 1 / (v * m) ≤ max (1 : ℝ) (1 / (v * m)) := le_max_right _ _
    have h2' := inv_anti₀ (by positivity : (0 : ℝ) < 1 / (v * m)) h1
    simpa only [one_div, inv_inv] using h2'
  have hH4eff_eq : b1.H4eff = B ^ 2 * h4eff := by
    unfold BoxR1.H4eff
    dsimp only [h4eff]
    rw [mul_min_of_nonneg _ _ hB2_pos.le, mul_min_of_nonneg _ _ hB2_pos.le]
    congr 1
    · dsimp only [h3]
      field_simp
    · congr 1
      · dsimp only [v, h2, y2, m, q2, h3]
        field_simp
      · dsimp only [v, h3, y3, m, q3, h2]
        field_simp
  have hA1_2D_eq : b1.A1_2D = B ^ 4 * (v * h3 * Real.sqrt y2) := by
    unfold BoxR1.A1_2D
    dsimp only [v, h3, y2]
    rw [Real.sqrt_div hY2_pos.le, Real.sqrt_sq hB_pos.le]
    field_simp
  have hA1_3D_eq : b1.A1_3D = B ^ 4 * (v * h2 * h3 * h4eff / m) := by
    unfold BoxR1.A1_3D
    rw [hH4eff_eq]
    dsimp only [v, h2, h3, m]
    field_simp
  have hN4_eq : b1.N4 = B ^ 4 * n4 := by
    unfold BoxR1.N4
    dsimp only [n4]
    rw [mul_min_of_nonneg _ _ (by positivity)]
    congr 1
    · dsimp only [v, q2, q3, q4]
      field_simp
    · dsimp only [v, m]
      field_simp
  have hrat_eq : b1.N4 / ((b1.V : ℝ) * b1.M) = n4 / (v * m) := by
    rw [hN4_eq]
    dsimp only [v, m]
    field_simp
  have hPi1_inv : (b1.Pi1 B)⁻¹ =
      y1 * y2 * y3 * y4 * v * q2 * q3 * q4 * m * h2 * h3 := by
    unfold BoxR1.Pi1
    simp only [mul_inv, inv_div]
    dsimp only [y1, y2, y3, y4, v, q2, q3, q4, m, h2, h3]
    ring
  have hPi1_inv_pos : 0 < (b1.Pi1 B)⁻¹ := by
    rw [hPi1_inv]
    positivity
  have hPi1_pos : 0 < b1.Pi1 B := inv_pos.mp hPi1_inv_pos
  have hPi1_inv_lt : (b1.Pi1 B)⁻¹ < 1024 := by
    rw [hPi1_inv]
    exact norm_prod_lt_1024 hy1_pos hy3_pos hy4_pos hv_pos hq2_pos hq3_pos hq4_pos
      hm_pos hh2_pos hh3_pos hy1_lt hy2_lt.le hy3_lt.le hy4_lt.le hv_lt.le hq2_lt.le hq3_lt.le
      hq4_lt.le hm_lt.le hh2_lt.le hh3_lt.le
  have hPi1_gt : (1 : ℝ) / 1024 < b1.Pi1 B := by
    rw [one_div, ← inv_inv (b1.Pi1 B)]
    exact inv_strictAnti₀ hPi1_inv_pos hPi1_inv_lt
  have hmed_norm : (1 : ℝ) / 1000 ≤ boxDeltaMid y2 y3 y4 v m h2 h3 h4 := by
    have h : (1 : ℝ) / 1000 ≤
        boxDeltaMid (b1.Y2 : ℝ) b1.Y3 b1.Y4 b1.V b1.M b1.H2 b1.H3 b2.H4 := hmed
    unfold boxDeltaMid at h ⊢
    rw [boxDelta_rescale hB_pos hV_pos hH2_pos,
        boxDelta_rescale hB_pos hV_pos hH3_pos,
        boxDelta_rescale hB_pos hV_pos hH4_pos] at h
    exact h
  -- 1. Bound on `A1_2D`
  have hA1_2D_180 : b1.A1_2D ≤ 180 * B ^ 4 * (b1.Delta B) ^ (-(1 / 2) : ℝ) := by
    have hnorm := norm_A1_2D_le hy2_pos hv_pos hm_pos hh2_pos hh3_pos
      hy2_lt hy3_lt hh32 hvm_lt hmed_norm
    rw [hA1_2D_eq, hDelta_eq]
    calc
      B ^ 4 * (v * h3 * Real.sqrt y2)
          ≤ B ^ 4 * (180 * (max (1 : ℝ) (1 / (v * m))) ^ (-(1 / 2) : ℝ)) := by gcongr
      _ = 180 * B ^ 4 * (max (1 : ℝ) (1 / (v * m))) ^ (-(1 / 2) : ℝ) := by ring
  -- 2. Bound on `A1_3D`
  have hA1_3D_C3D : b1.A1_3D ≤ C3D * B ^ 4 * (b1.Delta B) ^ (-(1 / 14) : ℝ) := by
    by_cases hcase : 1000 * y2 * m < v * h2 ^ 2
    · have hh4eff_le : h4eff ≤ 81 * h4 :=
        ((min_le_right _ _).trans (min_le_left _ _)).trans
          (norm_h4eff_le_81_h4 hy2_pos hq2_pos hm_pos hh3_pos hcase hv_h2sq)
      have hH4eff_le : b1.H4eff ≤ 81 * (b2.H4 : ℝ) := by
        rw [hH4eff_eq]
        calc
          B ^ 2 * h4eff ≤ B ^ 2 * (81 * h4) := by gcongr
          _ = 81 * (b2.H4 : ℝ) := by
            dsimp only [h4]
            field_simp
      have hVM_lt : (b1.V : ℝ) * b1.M < 32 * B ^ 4 := by
        have h' := mul_lt_mul_of_pos_right hvm_lt (pow_pos hB_pos 4)
        have hL : ((b1.V : ℝ) / B) * ((b1.M : ℝ) / B ^ 3) * B ^ 4 = (b1.V : ℝ) * b1.M := by
          field_simp
        rwa [hL] at h'
      have hcase1 := (hL63a B b1.Y1 b1.Y2 b1.Y3 b1.Y4 b1.V b1.Q2' b1.Q3' b1.Q4' b1.M
        b1.H2 b1.H3 b2.H4
        hB_pos hY1_pos hY2_pos hY3_pos hY4_pos hV_pos hQ2'_pos hQ3'_pos hQ4'_pos hM_pos
        hH2_pos hH3_pos hH4_pos
        ((div_le_div_iff_of_pos_right hB2_pos).mp hy2_le_y1)
        ((div_le_div_iff_of_pos_right hB2_pos).mp hy3_le_y1)
        ((div_le_div_iff_of_pos_right hB2_pos).mp hy4_le_y1)
        (by simpa only [one_mul] using (div_lt_iff₀ hB2_pos).mp hy1_lt)
        ((div_lt_iff₀ hB_pos).mp hv_lt)
        ((div_lt_iff₀ hB_pos).mp hq2_lt)
        ((div_lt_iff₀ hB_pos).mp hq3_lt)
        ((div_lt_iff₀ hB_pos).mp hq4_lt)
        ((div_lt_iff₀ hB2_pos).mp hh2_lt)
        ((div_lt_iff₀ hB2_pos).mp hh3_lt)
        ((div_lt_iff₀ hB2_pos).mp hh4_lt)
        hVM_lt
        (unscale_M hB_pos hm_ub)
        (unscale_bilin_q hB_pos hq2_h34)
        (unscale_bilin_v hB_pos hv_h2sq)
        (unscale_bilin_q hB_pos hq3_h24)
        (unscale_bilin_v hB_pos hv_h3sq)
        (unscale_bilin_q hB_pos hq4_h23)
        (unscale_bilin_v hB_pos hv_h4sq)).2 hmed
      have hDmid : boxDmid (b1.Y2 : ℝ) b1.Y3 b1.Y4 b1.V b1.M b1.H2 b1.H3 b2.H4 = 1 := by
        unfold boxDmid
        exact if_pos hmed
      rw [hDmid, one_pow, mul_one, show ((-1 : ℝ) / 14) = -(1 / 14 : ℝ) by ring] at hcase1
      calc
        b1.A1_3D = ((b1.V : ℝ) * b1.H2 * b1.H3 * b1.H4eff) / b1.M := rfl
        _ ≤ ((b1.V : ℝ) * b1.H2 * b1.H3 * (81 * (b2.H4 : ℝ))) / b1.M := by gcongr
        _ = 81 * (((b1.V : ℝ) * b1.H2 * b1.H3 * (b2.H4 : ℝ)) / b1.M) := by ring
        _ ≤ 81 * (C0 * B ^ 4 * (b1.Delta B) ^ (-(1 / 14) : ℝ)) :=
          mul_le_mul_of_nonneg_left hcase1 (by norm_num)
        _ = (81 * C0) * B ^ 4 * (b1.Delta B) ^ (-(1 / 14) : ℝ) := by ring
        _ ≤ C3D * B ^ 4 * (b1.Delta B) ^ (-(1 / 14) : ℝ) := by gcongr
    · have hnorm := norm_A1_3D_case_b hv_pos hq2_pos hq3_pos hq4_pos hm_pos
        hh2_pos hh3_pos hh4_pos hh4eff_pos
        hy2_lt hy3_lt hy4_lt hh32 hh43 hvm_lt hm_ub hq4_h23 (le_of_not_gt hcase)
        (min_le_left _ _)
        ((min_le_right _ _).trans (min_le_left _ _))
        ((min_le_right _ _).trans (min_le_right _ _))
      rw [hA1_3D_eq, hDelta_eq]
      calc
        B ^ 4 * (v * h2 * h3 * h4eff / m)
            ≤ B ^ 4 * ((10 ^ 7 : ℝ) * (max (1 : ℝ) (1 / (v * m))) ^ (-(1 / 14) : ℝ)) := by gcongr
        _ = (10 ^ 7 : ℝ) * B ^ 4 * (max (1 : ℝ) (1 / (v * m))) ^ (-(1 / 14) : ℝ) := by ring
        _ ≤ C3D * B ^ 4 * (max (1 : ℝ) (1 / (v * m))) ^ (-(1 / 14) : ℝ) := by gcongr
  -- 3–5. Bounds on `T1_0D`, `T1_2D`, `T1_3D`
  have hn4_6 : n4 ^ 6 ≤ (2 : ℝ) ^ 35 * (b1.Pi1 B)⁻¹ := by
    rw [hPi1_inv]
    exact norm_n4_pow6_le hy1_pos hy2_pos hy3_pos hy4_pos hv_pos hq2_pos hq3_pos hq4_pos hm_pos
      hh2_pos hh3_pos hh4_pos hy2_le_y1 hy2_lt.le hy3_lt.le hy4_lt.le hv_lt.le hq3_lt.le hh2_lt.le
      hh3_lt.le hh32 hh43 hv_sq.le hq2_sq.le hq3_sq.le hq4_sq.le hy3_m.le
  have hT1_0D : b1.T1_0D ≤ 65536 * C3D * B ^ 4 * (b1.Pi1 B) ^ (-(1 / 200) : ℝ) := by
    have h6 : n4 ^ 6 ≤ (64 : ℝ) ^ 6 * (b1.Pi1 B)⁻¹ :=
      hn4_6.trans (mul_le_mul_of_nonneg_right (by norm_num) hPi1_inv_pos.le)
    have hn4_le : n4 ≤ 64 * (b1.Pi1 B) ^ (-(1 / 6) : ℝ) := by
      simpa using le_mul_rpow_neg_inv_of_pow_le (k := 6) (by norm_num) (by norm_num) hPi1_pos h6
    have hpi6 : (b1.Pi1 B) ^ (-(1 / 6) : ℝ) ≤ 1024 * (b1.Pi1 B) ^ (-(1 / 200) : ℝ) :=
      rpow_neg_le_1024_mul hPi1_gt (by norm_num) (by norm_num)
    have hC1 : (1 : ℝ) ≤ C3D := by linarith
    calc
      b1.T1_0D = B ^ 4 * n4 := hN4_eq
      _ ≤ B ^ 4 * (64 * (b1.Pi1 B) ^ (-(1 / 6) : ℝ)) := by gcongr
      _ ≤ B ^ 4 * (64 * (1024 * (b1.Pi1 B) ^ (-(1 / 200) : ℝ))) := by gcongr
      _ = 65536 * 1 * B ^ 4 * (b1.Pi1 B) ^ (-(1 / 200) : ℝ) := by ring
      _ ≤ 65536 * C3D * B ^ 4 * (b1.Pi1 B) ^ (-(1 / 200) : ℝ) := by gcongr
  have hT1_2D : b1.T1_2D ≤ 65536 * C3D * B ^ 4 * (b1.Pi1 B) ^ (-(1 / 200) : ℝ) := by
    have hrat2 : (n4 / (v * m)) * (b1.Delta B) ^ (-(1 / 2) : ℝ) ≤
        65536 * (b1.Pi1 B) ^ (-(1 / 200) : ℝ) := by
      simpa using ratio_mul_delta_rpow_le (k := 2) (by norm_num) (by norm_num)
        hn4_pos (mul_pos hv_pos hm_pos) (min_le_right _ _) hDelta_pos hDelta_inv hPi1_gt hn4_6
    have hC180 : (180 : ℝ) ≤ C3D := by linarith
    calc
      b1.T1_2D = (n4 / (v * m)) * b1.A1_2D := by
        unfold BoxR1.T1_2D
        rw [hrat_eq]
      _ ≤ (n4 / (v * m)) * (180 * B ^ 4 * (b1.Delta B) ^ (-(1 / 2) : ℝ)) := by gcongr
      _ = 180 * B ^ 4 * ((n4 / (v * m)) * (b1.Delta B) ^ (-(1 / 2) : ℝ)) := by ring
      _ ≤ 180 * B ^ 4 * (65536 * (b1.Pi1 B) ^ (-(1 / 200) : ℝ)) := by gcongr
      _ = 65536 * 180 * B ^ 4 * (b1.Pi1 B) ^ (-(1 / 200) : ℝ) := by ring
      _ ≤ 65536 * C3D * B ^ 4 * (b1.Pi1 B) ^ (-(1 / 200) : ℝ) := by gcongr
  have hT1_3D : b1.T1_3D ≤ 65536 * C3D * B ^ 4 * (b1.Pi1 B) ^ (-(1 / 200) : ℝ) := by
    have hrat14 : (n4 / (v * m)) * (b1.Delta B) ^ (-(1 / 14) : ℝ) ≤
        65536 * (b1.Pi1 B) ^ (-(1 / 200) : ℝ) := by
      simpa using ratio_mul_delta_rpow_le (k := 14) (by norm_num) (by norm_num)
        hn4_pos (mul_pos hv_pos hm_pos) (min_le_right _ _) hDelta_pos hDelta_inv hPi1_gt hn4_6
    calc
      b1.T1_3D = (n4 / (v * m)) * b1.A1_3D := by
        unfold BoxR1.T1_3D
        rw [hrat_eq]
      _ ≤ (n4 / (v * m)) * (C3D * B ^ 4 * (b1.Delta B) ^ (-(1 / 14) : ℝ)) := by gcongr
      _ = C3D * B ^ 4 * ((n4 / (v * m)) * (b1.Delta B) ^ (-(1 / 14) : ℝ)) := by ring
      _ ≤ C3D * B ^ 4 * (65536 * (b1.Pi1 B) ^ (-(1 / 200) : ℝ)) := by gcongr
      _ = 65536 * C3D * B ^ 4 * (b1.Pi1 B) ^ (-(1 / 200) : ℝ) := by ring
  refine ⟨?_, ?_, hT1_0D, hT1_2D, hT1_3D⟩
  · have h180 : (180 : ℝ) ≤ 65536 * C3D := by linarith
    exact hA1_2D_180.trans (by gcongr)
  · have hC : C3D ≤ 65536 * C3D := by linarith
    exact hA1_3D_C3D.trans (by gcongr)

end Cl3SecondMoment
end
