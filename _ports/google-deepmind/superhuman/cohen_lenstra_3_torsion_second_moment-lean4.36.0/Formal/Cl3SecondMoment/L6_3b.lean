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
import Formal.Cl3SecondMoment.L6_3a
import Formal.Cl3SecondMoment.D_regimes
import Formal.Cl3SecondMoment.D_parallelepiped_Kn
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

private lemma median3_eq_mid {α : Type*} [LinearOrder α] {x y z : α}
    (hxy : x ≤ y) (hyz : y ≤ z) : median3 x y z = y := by
  simp [median3, hxy, hyz]

private lemma median3_swap12 {α : Type*} [LinearOrder α] (x y z : α) :
    median3 y x z = median3 x y z := by
  simp [median3, min_comm, max_comm]

private lemma median3_swap23 {α : Type*} [LinearOrder α] (x y z : α) :
    median3 x z y = median3 x y z := by
  unfold median3
  rcases le_total x y with hxy | hyx
  · rcases le_total y z with hyz | hzy
    · have hxz := le_trans hxy hyz
      simp [hxy, hyz, hxz]
    · rcases le_total x z with hxz | hzx
      · simp [hxy, hzy, hxz]
      · simp [hxy, hzy, hzx]
  · rcases le_total x z with hxz | hzx
    · have hyz := le_trans hyx hxz
      simp [hyx, hxz, hyz]
    · rcases le_total y z with hyz | hzy
      · simp [hyx, hzx, hyz]
      · simp [hyx, hzx, hzy]

private lemma boxDelta_pos {Y V M H : ℝ} (hY : 0 < Y) (hV : 0 < V) (hM : 0 < M) (hH : 0 < H) :
    0 < boxDelta Y V M H := by
  unfold boxDelta
  positivity

private lemma median3_pos {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    0 < median3 x y z := by
  unfold median3
  exact lt_max_of_lt_left (lt_min hx hy)

private lemma boxDmid_pos {Y2 Y3 Y4 V M H2 H3 H4 : ℝ}
    (hY2 : 0 < Y2) (hY3 : 0 < Y3) (hY4 : 0 < Y4) (hV : 0 < V) (hM : 0 < M)
    (hH2 : 0 < H2) (hH3 : 0 < H3) (hH4 : 0 < H4) :
    0 < boxDmid Y2 Y3 Y4 V M H2 H3 H4 := by
  unfold boxDmid
  split_ifs
  · norm_num
  · exact inv_pos.mpr (median3_pos (boxDelta_pos hY2 hV hM hH2)
      (boxDelta_pos hY3 hV hM hH3) (boxDelta_pos hY4 hV hM hH4))

private lemma boxWMid_nonneg {Y2 Y3 Y4 H2 H3 H4 : ℝ}
    (hH2 : 0 < H2) (hH3 : 0 < H3) :
    0 ≤ boxWMid Y2 Y3 Y4 H2 H3 H4 := by
  unfold boxWMid boxW median3
  exact le_max_of_le_left (le_min (by positivity) (by positivity))

private lemma deficit_saving_A3_case2_sorted
    {B V M Y2 Y3 Y4 H2 H3 H4 Q2' Q3' Q4' : ℝ}
    (hB : 0 < B) (hV : 0 < V) (hM : 0 < M)
    (hY2 : 0 < Y2) (hY3 : 0 < Y3) (hY4 : 0 < Y4)
    (hH2 : 0 < H2) (hH3 : 0 < H3) (hH4 : 0 < H4)
    (hQ2 : 0 < Q2') (hQ3 : 0 < Q3') (hQ4 : 0 < Q4')
    (hY3B : Y3 < B ^ 2) (hY4B : Y4 < B ^ 2)
    (hVB : V < 2 * B)
    (hH2B : H2 < 2 * B ^ 2)
    (hQ2B : Q2' < 2 * B) (hQ3B : Q3' < 2 * B) (hQ4B : Q4' < 2 * B)
    (hVH2 : V * H2 ^ 2 < 8 * Q2' * H3 * H4 + 4 * Y2 * M)
    (hQ2H : Q2' * H3 * H4 < 8 * V * H2 ^ 2 + 4 * Y2 * M)
    (hQ3H : Q3' * H4 * H2 < 8 * V * H3 ^ 2 + 4 * Y3 * M)
    (hQ4H : Q4' * H2 * H3 < 8 * V * H4 ^ 2 + 4 * Y4 * M)
    (hM_ub : M < 8 * Q2' * Q3' * Q4' + 8 * V ^ 3)
    (hd23 : boxDelta Y2 V M H2 ≤ boxDelta Y3 V M H3)
    (hd34 : boxDelta Y3 V M H3 ≤ boxDelta Y4 V M H4)
    (hd3_lt : boxDelta Y3 V M H3 < (1 : ℝ) / 1000) :
    (V * H2 * H3 * H4) / (M * (boxDelta Y3 V M H3)⁻¹ ^ 2) ≤
      1600 * B ^ 4 * (max (1 : ℝ) (B ^ 4 / (V * M))) ^ (-(1 / 14 : ℝ)) := by
  set δ2 := boxDelta Y2 V M H2
  set δ3 := boxDelta Y3 V M H3
  set δ4 := boxDelta Y4 V M H4
  set A3 := (V * H2 * H3 * H4) / (M * δ3⁻¹ ^ 2)
  set Δ := max (1 : ℝ) (B ^ 4 / (V * M))
  have hd2_pos : 0 < δ2 := boxDelta_pos hY2 hV hM hH2
  have hd3_pos : 0 < δ3 := boxDelta_pos hY3 hV hM hH3
  have hd4_pos : 0 < δ4 := boxDelta_pos hY4 hV hM hH4
  have hA3_pos : 0 < A3 := by positivity
  have hΔ_ge1 : 1 ≤ Δ := le_max_left _ _
  have hΔ_pos : 0 < Δ := lt_of_lt_of_le zero_lt_one hΔ_ge1
  have hd2_lt : δ2 < (1 : ℝ) / 1000 := lt_of_le_of_lt hd23 hd3_lt
  have hY2M : Y2 * M = δ2 * (V * H2 ^ 2) := by
    change Y2 * M = (Y2 * M) / (V * H2 ^ 2) * (V * H2 ^ 2)
    field_simp
  have hY3M : Y3 * M = δ3 * (V * H3 ^ 2) := by
    change Y3 * M = (Y3 * M) / (V * H3 ^ 2) * (V * H3 ^ 2)
    field_simp
  have hY4M : Y4 * M = δ4 * (V * H4 ^ 2) := by
    change Y4 * M = (Y4 * M) / (V * H4 ^ 2) * (V * H4 ^ 2)
    field_simp
  -- Step 1: Exact identity A3 ^ 2 * δ4 = H2 ^ 2 * Y3 * Y4 * δ3 ^ 3
  have hA3_sq : A3 ^ 2 * δ4 = H2 ^ 2 * Y3 * Y4 * δ3 ^ 3 := by
    change ((V * H2 * H3 * H4) / (M * ((Y3 * M) / (V * H3 ^ 2))⁻¹ ^ 2)) ^ 2 *
        ((Y4 * M) / (V * H4 ^ 2)) =
      H2 ^ 2 * Y3 * Y4 * ((Y3 * M) / (V * H3 ^ 2)) ^ 3
    field_simp
  -- Step 2: First bound A3 ^ 6 * δ4 ^ 3 ≤ 64 * B ^ 24
  have hA3_bd1 : A3 ^ 2 * δ4 ≤ 4 * B ^ 8 := by
    rw [hA3_sq]
    have hH2_sq : H2 ^ 2 ≤ 4 * B ^ 4 := by
      calc H2 ^ 2 ≤ (2 * B ^ 2) ^ 2 := by gcongr
        _ = 4 * B ^ 4 := by ring
    have hd3_cb : δ3 ^ 3 ≤ 1 := by
      calc δ3 ^ 3 ≤ 1 ^ 3 := by gcongr; linarith only [hd3_lt]
        _ = 1 := one_pow 3
    calc H2 ^ 2 * Y3 * Y4 * δ3 ^ 3
        ≤ (4 * B ^ 4) * B ^ 2 * B ^ 2 * 1 := by gcongr
      _ = 4 * B ^ 8 := by ring
  have hA3_bd1_cb : A3 ^ 6 * δ4 ^ 3 ≤ 64 * B ^ 24 := by
    calc A3 ^ 6 * δ4 ^ 3 = (A3 ^ 2 * δ4) ^ 3 := by ring
      _ ≤ (4 * B ^ 8) ^ 3 := by gcongr
      _ = 64 * B ^ 24 := by ring
  -- Step 3: Bound V * H2 ^ 2 < 16 * Q2' * H3 * H4 and V ^ 4 * H2 ^ 4 * δ3 * δ4
  have hVH2_tight : V * H2 ^ 2 < 16 * Q2' * H3 * H4 := by
    have h4Y2M : 4 * Y2 * M < (1 / 2 : ℝ) * (V * H2 ^ 2) := by
      rw [mul_assoc, hY2M]
      have hpos : 0 < V * H2 ^ 2 := by positivity
      nlinarith only [hd2_lt, hpos]
    linarith only [hVH2, h4Y2M]
  have hH2_4 : V ^ 4 * H2 ^ 4 * δ3 * δ4 ≤ 1024 * B ^ 6 * M ^ 2 := by
    have hsq : (V * H2 ^ 2) ^ 2 ≤ (16 * Q2' * H3 * H4) ^ 2 := by gcongr
    have hmul : (V * H2 ^ 2) ^ 2 * (V ^ 2 * δ3 * δ4) ≤
        (16 * Q2' * H3 * H4) ^ 2 * (V ^ 2 * δ3 * δ4) := by gcongr
    have hlhs : (V * H2 ^ 2) ^ 2 * (V ^ 2 * δ3 * δ4) = V ^ 4 * H2 ^ 4 * δ3 * δ4 := by ring
    have hrhs : (16 * Q2' * H3 * H4) ^ 2 * (V ^ 2 * δ3 * δ4) =
        256 * Q2' ^ 2 * (δ3 * (V * H3 ^ 2)) * (δ4 * (V * H4 ^ 2)) := by ring
    rw [hlhs, hrhs, ← hY3M, ← hY4M] at hmul
    have hQ2_sq : Q2' ^ 2 ≤ 4 * B ^ 2 := by
      calc Q2' ^ 2 ≤ (2 * B) ^ 2 := by gcongr
        _ = 4 * B ^ 2 := by ring
    calc V ^ 4 * H2 ^ 4 * δ3 * δ4
        ≤ 256 * Q2' ^ 2 * (Y3 * M) * (Y4 * M) := hmul
      _ ≤ 256 * (4 * B ^ 2) * (B ^ 2 * M) * (B ^ 2 * M) := by gcongr
      _ = 1024 * B ^ 6 * M ^ 2 := by ring
  -- Step 4: Bound A3 ^ 8 * V ^ 9 ≤ 1024 ^ 2 * B ^ 28 * M ^ 3 * (V * M)
  have hA3_4 : A3 ^ 4 * V ^ 4 ≤ 1024 * B ^ 14 * M ^ 2 := by
    have hstep : A3 ^ 4 * V ^ 4 * δ4 ^ 3 ≤ 1024 * B ^ 14 * M ^ 2 * δ4 ^ 3 := by
      have hid : A3 ^ 4 * V ^ 4 * δ4 ^ 3 =
          (V ^ 4 * H2 ^ 4 * δ3 * δ4) * Y3 ^ 2 * Y4 ^ 2 * δ3 ^ 5 := by
        calc A3 ^ 4 * V ^ 4 * δ4 ^ 3 = (A3 ^ 2 * δ4) ^ 2 * V ^ 4 * δ4 := by ring
          _ = (H2 ^ 2 * Y3 * Y4 * δ3 ^ 3) ^ 2 * V ^ 4 * δ4 := by rw [hA3_sq]
          _ = (V ^ 4 * H2 ^ 4 * δ3 * δ4) * Y3 ^ 2 * Y4 ^ 2 * δ3 ^ 5 := by ring
      have hd3_5 : δ3 ^ 5 ≤ δ4 ^ 3 := by
        calc δ3 ^ 5 = δ3 ^ 3 * δ3 ^ 2 := by ring
          _ ≤ δ4 ^ 3 * 1 ^ 2 := by gcongr; linarith only [hd3_lt]
          _ = δ4 ^ 3 := by ring
      rw [hid]
      calc (V ^ 4 * H2 ^ 4 * δ3 * δ4) * Y3 ^ 2 * Y4 ^ 2 * δ3 ^ 5
          ≤ (1024 * B ^ 6 * M ^ 2) * (B ^ 2) ^ 2 * (B ^ 2) ^ 2 * δ4 ^ 3 := by gcongr
        _ = 1024 * B ^ 14 * M ^ 2 * δ4 ^ 3 := by ring
    exact le_of_mul_le_mul_right hstep (by positivity : 0 < δ4 ^ 3)
  have hA3_8 : A3 ^ 8 * V ^ 9 ≤ 1024 ^ 2 * B ^ 28 * M ^ 3 * (V * M) := by
    calc A3 ^ 8 * V ^ 9 = (A3 ^ 4 * V ^ 4) ^ 2 * V := by ring
      _ ≤ (1024 * B ^ 14 * M ^ 2) ^ 2 * V := by gcongr
      _ = 1024 ^ 2 * B ^ 28 * M ^ 3 * (V * M) := by ring
  -- Step 5: Bound M ≤ 10000 * V ^ 3 * (1 + δ4)
  have hM_V3 : M ≤ 10000 * V ^ 3 * (1 + δ4) := by
    have h2 : Q2' * H3 * H4 < 12 * V * H2 ^ 2 := by
      have hpos : 0 < V * H2 ^ 2 := by positivity
      have h4Y : 4 * Y2 * M < 4 * (V * H2 ^ 2) := by
        rw [mul_assoc, hY2M]
        nlinarith only [hd2_lt, hpos]
      linarith only [hQ2H, h4Y]
    have h3 : Q3' * H4 * H2 < 12 * V * H3 ^ 2 := by
      have hpos : 0 < V * H3 ^ 2 := by positivity
      have h4Y : 4 * Y3 * M < 4 * (V * H3 ^ 2) := by
        rw [mul_assoc, hY3M]
        nlinarith only [hd3_lt, hpos]
      linarith only [hQ3H, h4Y]
    have h4 : Q4' * H2 * H3 < 8 * (1 + δ4) * V * H4 ^ 2 := by
      have hpos : 0 < V * H4 ^ 2 := by positivity
      have h4Y : 4 * Y4 * M = 4 * δ4 * (V * H4 ^ 2) := by
        rw [mul_assoc, hY4M]
        ring
      have hmul_pos : 0 < δ4 * (V * H4 ^ 2) := mul_pos hd4_pos hpos
      linarith only [hQ4H, h4Y, hmul_pos]
    have hprod : (Q2' * Q3' * Q4') * (H2 ^ 2 * H3 ^ 2 * H4 ^ 2) ≤
        (1152 * V ^ 3 * (1 + δ4)) * (H2 ^ 2 * H3 ^ 2 * H4 ^ 2) := by
      calc (Q2' * Q3' * Q4') * (H2 ^ 2 * H3 ^ 2 * H4 ^ 2)
          = (Q2' * H3 * H4) * (Q3' * H4 * H2) * (Q4' * H2 * H3) := by ring
        _ ≤ (12 * V * H2 ^ 2) * (12 * V * H3 ^ 2) * (8 * (1 + δ4) * V * H4 ^ 2) := by gcongr
        _ = (1152 * V ^ 3 * (1 + δ4)) * (H2 ^ 2 * H3 ^ 2 * H4 ^ 2) := by ring
    have hQprod : Q2' * Q3' * Q4' ≤ 1152 * V ^ 3 * (1 + δ4) :=
      le_of_mul_le_mul_right hprod (by positivity)
    have hV3_pos : 0 < V ^ 3 := by positivity
    nlinarith only [hM_ub, hQprod, hV3_pos, hd4_pos]
  -- Step 6: Bound V * M * Δ ≤ 256 * B ^ 4
  have hVM_Δ : V * M * Δ ≤ 256 * B ^ 4 := by
    have hQprodB : Q2' * Q3' * Q4' ≤ 8 * B ^ 3 := by
      calc Q2' * Q3' * Q4' ≤ (2 * B) * (2 * B) * (2 * B) := by gcongr
        _ = 8 * B ^ 3 := by ring
    have hV3B : V ^ 3 ≤ 8 * B ^ 3 := by
      calc V ^ 3 ≤ (2 * B) ^ 3 := by gcongr
        _ = 8 * B ^ 3 := by ring
    have hMB : M ≤ 128 * B ^ 3 := by linarith only [hM_ub, hQprodB, hV3B]
    have hVMB : V * M ≤ 256 * B ^ 4 := by
      calc V * M ≤ (2 * B) * (128 * B ^ 3) := by gcongr
        _ = 256 * B ^ 4 := by ring
    rcases le_total (1 : ℝ) (B ^ 4 / (V * M)) with h1 | h1
    · have hΔ_eq : Δ = B ^ 4 / (V * M) := max_eq_right h1
      rw [hΔ_eq]
      have hmul : V * M * (B ^ 4 / (V * M)) = B ^ 4 := by field_simp
      rw [hmul]
      linarith only [pow_pos hB 4]
    · have hΔ_eq : Δ = 1 := max_eq_left h1
      rw [hΔ_eq, mul_one]
      exact hVMB
  -- Step 7: Combine into A3 ^ 8 * Δ ≤ (1024 ^ 2 * 10000 ^ 3 * 256) * B ^ 32 * (1 + δ4) ^ 3
  have hA3_8_Δ : A3 ^ 8 * Δ ≤ (1024 ^ 2 * 10000 ^ 3 * 256) * B ^ 32 * (1 + δ4) ^ 3 := by
    have hstep : (A3 ^ 8 * Δ) * V ^ 9 ≤
        ((1024 ^ 2 * 10000 ^ 3 * 256) * B ^ 32 * (1 + δ4) ^ 3) * V ^ 9 := by
      calc (A3 ^ 8 * Δ) * V ^ 9 = (A3 ^ 8 * V ^ 9) * Δ := by ring
        _ ≤ (1024 ^ 2 * B ^ 28 * M ^ 3 * (V * M)) * Δ := by gcongr
        _ = 1024 ^ 2 * B ^ 28 * M ^ 3 * (V * M * Δ) := by ring
        _ ≤ 1024 ^ 2 * B ^ 28 * (10000 * V ^ 3 * (1 + δ4)) ^ 3 * (256 * B ^ 4) := by gcongr
        _ = ((1024 ^ 2 * 10000 ^ 3 * 256) * B ^ 32 * (1 + δ4) ^ 3) * V ^ 9 := by ring
    exact le_of_mul_le_mul_right hstep (by positivity : 0 < V ^ 9)
  -- Step 8: Case split on δ4 ≤ 1 vs 1 < δ4 to obtain A3 ^ 14 * Δ ≤ (1600 * B ^ 4) ^ 14
  have hA3_14 : A3 ^ 14 * Δ ≤ (1600 * B ^ 4) ^ 14 := by
    rcases le_or_gt δ4 1 with hd4_le | hd4_gt
    · have h1d4 : (1 + δ4) ^ 3 ≤ 8 := by
        calc (1 + δ4) ^ 3 ≤ (1 + 1) ^ 3 := by gcongr
          _ = 8 := by norm_num
      have h8 : A3 ^ 8 * Δ ≤ (1600 * B ^ 4) ^ 8 := by
        calc A3 ^ 8 * Δ
            ≤ (1024 ^ 2 * 10000 ^ 3 * 256) * B ^ 32 * (1 + δ4) ^ 3 := hA3_8_Δ
          _ ≤ (1024 ^ 2 * 10000 ^ 3 * 256) * B ^ 32 * 8 := by gcongr
          _ = (8 * 1024 ^ 2 * 10000 ^ 3 * 256) * B ^ 32 := by ring
          _ ≤ 1600 ^ 8 * B ^ 32 := by gcongr; norm_num
          _ = (1600 * B ^ 4) ^ 8 := by ring
      have hΔ47 : Δ ^ 4 ≤ Δ ^ 7 := by
        calc Δ ^ 4 = Δ ^ 4 * 1 ^ 3 := by ring
          _ ≤ Δ ^ 4 * Δ ^ 3 := by gcongr
          _ = Δ ^ 7 := by ring
      have h56 : (A3 ^ 14 * Δ) ^ 4 ≤ ((1600 * B ^ 4) ^ 14) ^ 4 := by
        calc (A3 ^ 14 * Δ) ^ 4 = A3 ^ 56 * Δ ^ 4 := by ring
          _ ≤ A3 ^ 56 * Δ ^ 7 := by gcongr
          _ = (A3 ^ 8 * Δ) ^ 7 := by ring
          _ ≤ ((1600 * B ^ 4) ^ 8) ^ 7 := by gcongr
          _ = ((1600 * B ^ 4) ^ 14) ^ 4 := by ring
      exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) h56
    · have h1d4 : (1 + δ4) ^ 3 ≤ 8 * δ4 ^ 3 := by
        calc (1 + δ4) ^ 3 ≤ (2 * δ4) ^ 3 := by gcongr; linarith only [hd4_gt]
          _ = 8 * δ4 ^ 3 := by ring
      have h8 : A3 ^ 8 * Δ ≤ (8 * 1024 ^ 2 * 10000 ^ 3 * 256) * B ^ 32 * δ4 ^ 3 := by
        calc A3 ^ 8 * Δ
            ≤ (1024 ^ 2 * 10000 ^ 3 * 256) * B ^ 32 * (1 + δ4) ^ 3 := hA3_8_Δ
          _ ≤ (1024 ^ 2 * 10000 ^ 3 * 256) * B ^ 32 * (8 * δ4 ^ 3) := by gcongr
          _ = (8 * 1024 ^ 2 * 10000 ^ 3 * 256) * B ^ 32 * δ4 ^ 3 := by ring
      have hstep : (A3 ^ 14 * Δ) * δ4 ^ 3 ≤ (1600 * B ^ 4) ^ 14 * δ4 ^ 3 := by
        calc (A3 ^ 14 * Δ) * δ4 ^ 3 = (A3 ^ 6 * δ4 ^ 3) * (A3 ^ 8 * Δ) := by ring
          _ ≤ (64 * B ^ 24) * ((8 * 1024 ^ 2 * 10000 ^ 3 * 256) * B ^ 32 * δ4 ^ 3) := by gcongr
          _ = (64 * 8 * 1024 ^ 2 * 10000 ^ 3 * 256) * B ^ 56 * δ4 ^ 3 := by ring
          _ ≤ 1600 ^ 14 * B ^ 56 * δ4 ^ 3 := by gcongr; norm_num
          _ = (1600 * B ^ 4) ^ 14 * δ4 ^ 3 := by ring
      exact le_of_mul_le_mul_right hstep (by positivity : 0 < δ4 ^ 3)
  -- Step 9: Take 14th roots
  refine le_of_pow_le_pow_left₀ (by norm_num : 14 ≠ 0) (by positivity) ?_
  have hrpow : (Δ ^ (-(1 / 14 : ℝ))) ^ (14 : ℕ) = Δ⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hΔ_pos.le]
    norm_num [Real.rpow_neg_one]
  rw [mul_pow, hrpow, ← div_eq_mul_inv]
  exact (le_div_iff₀ hΔ_pos).mpr hA3_14

private lemma deficit_saving_A3_case2
    {B V M Y2 Y3 Y4 H2 H3 H4 Q2' Q3' Q4' : ℝ}
    (hB : 0 < B) (hV : 0 < V) (hM : 0 < M)
    (hY2 : 0 < Y2) (hY3 : 0 < Y3) (hY4 : 0 < Y4)
    (hH2 : 0 < H2) (hH3 : 0 < H3) (hH4 : 0 < H4)
    (hQ2 : 0 < Q2') (hQ3 : 0 < Q3') (hQ4 : 0 < Q4')
    (hY2B : Y2 < B ^ 2) (hY3B : Y3 < B ^ 2) (hY4B : Y4 < B ^ 2)
    (hVB : V < 2 * B)
    (hH2B : H2 < 2 * B ^ 2) (hH3B : H3 < 2 * B ^ 2) (hH4B : H4 < 2 * B ^ 2)
    (hQ2B : Q2' < 2 * B) (hQ3B : Q3' < 2 * B) (hQ4B : Q4' < 2 * B)
    (hVH2 : V * H2 ^ 2 < 8 * Q2' * H3 * H4 + 4 * Y2 * M)
    (hVH3 : V * H3 ^ 2 < 8 * Q3' * H4 * H2 + 4 * Y3 * M)
    (hVH4 : V * H4 ^ 2 < 8 * Q4' * H2 * H3 + 4 * Y4 * M)
    (hQ2H : Q2' * H3 * H4 < 8 * V * H2 ^ 2 + 4 * Y2 * M)
    (hQ3H : Q3' * H4 * H2 < 8 * V * H3 ^ 2 + 4 * Y3 * M)
    (hQ4H : Q4' * H2 * H3 < 8 * V * H4 ^ 2 + 4 * Y4 * M)
    (hM_ub : M < 8 * Q2' * Q3' * Q4' + 8 * V ^ 3)
    (hlt : boxDeltaMid Y2 Y3 Y4 V M H2 H3 H4 < (1 : ℝ) / 1000) :
    (V * H2 * H3 * H4) / (M * (boxDmid Y2 Y3 Y4 V M H2 H3 H4) ^ 2) ≤
      1600 * B ^ 4 * (max (1 : ℝ) (B ^ 4 / (V * M))) ^ (-(1 / 14 : ℝ)) := by
  have hDmid_inv :
      boxDmid Y2 Y3 Y4 V M H2 H3 H4 = (boxDeltaMid Y2 Y3 Y4 V M H2 H3 H4)⁻¹ := by
    unfold boxDmid
    exact if_neg (not_le.mpr hlt)
  rw [hDmid_inv]
  set δ2 := boxDelta Y2 V M H2
  set δ3 := boxDelta Y3 V M H3
  set δ4 := boxDelta Y4 V M H4
  rcases le_total δ2 δ3 with h23 | h32
  · rcases le_total δ3 δ4 with h34 | h43
    · have hmid : boxDeltaMid Y2 Y3 Y4 V M H2 H3 H4 = δ3 := median3_eq_mid h23 h34
      rw [hmid] at hlt ⊢
      exact deficit_saving_A3_case2_sorted hB hV hM hY2 hY3 hY4 hH2 hH3 hH4 hQ2 hQ3 hQ4
        hY3B hY4B hVB hH2B hQ2B hQ3B hQ4B hVH2 hQ2H hQ3H hQ4H hM_ub h23 h34 hlt
    · rcases le_total δ2 δ4 with h24 | h42
      · have hmid : boxDeltaMid Y2 Y3 Y4 V M H2 H3 H4 = δ4 := by
          show median3 δ2 δ3 δ4 = δ4
          rw [← median3_swap23]
          exact median3_eq_mid h24 h43
        rw [hmid] at hlt ⊢
        rw [show V * H2 * H3 * H4 = V * H2 * H4 * H3 by ring]
        exact deficit_saving_A3_case2_sorted hB hV hM hY2 hY4 hY3 hH2 hH4 hH3 hQ2 hQ4 hQ3
          hY4B hY3B hVB hH2B hQ2B hQ4B hQ3B
          (by linarith only [hVH2, show Q2' * H4 * H3 = Q2' * H3 * H4 by ring])
          (by linarith only [hQ2H, show Q2' * H4 * H3 = Q2' * H3 * H4 by ring])
          (by linarith only [hQ4H, show Q4' * H3 * H2 = Q4' * H2 * H3 by ring])
          (by linarith only [hQ3H, show Q3' * H2 * H4 = Q3' * H4 * H2 by ring])
          (by linarith only [hM_ub, show Q2' * Q4' * Q3' = Q2' * Q3' * Q4' by ring])
          h24 h43 hlt
      · have hmid : boxDeltaMid Y2 Y3 Y4 V M H2 H3 H4 = δ2 := by
          show median3 δ2 δ3 δ4 = δ2
          rw [← median3_swap23, ← median3_swap12]
          exact median3_eq_mid h42 h23
        rw [hmid] at hlt ⊢
        rw [show V * H2 * H3 * H4 = V * H4 * H2 * H3 by ring]
        exact deficit_saving_A3_case2_sorted hB hV hM hY4 hY2 hY3 hH4 hH2 hH3 hQ4 hQ2 hQ3
          hY2B hY3B hVB hH4B hQ4B hQ2B hQ3B hVH4 hQ4H hQ2H hQ3H
          (by linarith only [hM_ub, show Q4' * Q2' * Q3' = Q2' * Q3' * Q4' by ring])
          h42 h23 hlt
  · rcases le_total δ2 δ4 with h24 | h42
    · have hmid : boxDeltaMid Y2 Y3 Y4 V M H2 H3 H4 = δ2 := by
        show median3 δ2 δ3 δ4 = δ2
        rw [← median3_swap12]
        exact median3_eq_mid h32 h24
      rw [hmid] at hlt ⊢
      rw [show V * H2 * H3 * H4 = V * H3 * H2 * H4 by ring]
      exact deficit_saving_A3_case2_sorted hB hV hM hY3 hY2 hY4 hH3 hH2 hH4 hQ3 hQ2 hQ4
        hY2B hY4B hVB hH3B hQ3B hQ2B hQ4B
        (by linarith only [hVH3, show Q3' * H2 * H4 = Q3' * H4 * H2 by ring])
        (by linarith only [hQ3H, show Q3' * H2 * H4 = Q3' * H4 * H2 by ring])
        (by linarith only [hQ2H, show Q2' * H4 * H3 = Q2' * H3 * H4 by ring])
        (by linarith only [hQ4H, show Q4' * H3 * H2 = Q4' * H2 * H3 by ring])
        (by linarith only [hM_ub, show Q3' * Q2' * Q4' = Q2' * Q3' * Q4' by ring])
        h32 h24 hlt
    · rcases le_total δ3 δ4 with h34 | h43
      · have hmid : boxDeltaMid Y2 Y3 Y4 V M H2 H3 H4 = δ4 := by
          show median3 δ2 δ3 δ4 = δ4
          rw [← median3_swap12, ← median3_swap23]
          exact median3_eq_mid h34 h42
        rw [hmid] at hlt ⊢
        rw [show V * H2 * H3 * H4 = V * H3 * H4 * H2 by ring]
        exact deficit_saving_A3_case2_sorted hB hV hM hY3 hY4 hY2 hH3 hH4 hH2 hQ3 hQ4 hQ2
          hY4B hY2B hVB hH3B hQ3B hQ4B hQ2B hVH3 hQ3H hQ4H hQ2H
          (by linarith only [hM_ub, show Q3' * Q4' * Q2' = Q2' * Q3' * Q4' by ring])
          h34 h42 hlt
      · have hmid : boxDeltaMid Y2 Y3 Y4 V M H2 H3 H4 = δ3 := by
          show median3 δ2 δ3 δ4 = δ3
          rw [← median3_swap12, ← median3_swap23, ← median3_swap12]
          exact median3_eq_mid h43 h32
        rw [hmid] at hlt ⊢
        rw [show V * H2 * H3 * H4 = V * H4 * H3 * H2 by ring]
        exact deficit_saving_A3_case2_sorted hB hV hM hY4 hY3 hY2 hH4 hH3 hH2 hQ4 hQ3 hQ2
          hY3B hY2B hVB hH4B hQ4B hQ3B hQ2B
          (by linarith only [hVH4, show Q4' * H3 * H2 = Q4' * H2 * H3 by ring])
          (by linarith only [hQ4H, show Q4' * H3 * H2 = Q4' * H2 * H3 by ring])
          (by linarith only [hQ3H, show Q3' * H2 * H4 = Q3' * H4 * H2 by ring])
          (by linarith only [hQ2H, show Q2' * H4 * H3 = Q2' * H3 * H4 by ring])
          (by linarith only [hM_ub, show Q4' * Q3' * Q2' = Q2' * Q3' * Q4' by ring])
          h43 h32 hlt

theorem deficit_saving_A3 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (B V M Y1 Y2 Y3 Y4 H2 H3 H4 Q2' Q3' Q4' : ℝ),
        0 < B → 0 < V → 0 < M →
        0 < Y1 → 0 < Y2 → 0 < Y3 → 0 < Y4 →
        0 < H2 → 0 < H3 → 0 < H4 →
        0 < Q2' → 0 < Q3' → 0 < Q4' →
        Y2 ≤ Y1 → Y3 ≤ Y1 → Y4 ≤ Y1 →
        Y2 < B ^ 2 → Y3 < B ^ 2 → Y4 < B ^ 2 →
        V < 2 * B →
        H2 < 2 * B ^ 2 → H3 < 2 * B ^ 2 → H4 < 2 * B ^ 2 →
        Q2' < 2 * B → Q3' < 2 * B → Q4' < 2 * B →
        V * H2 ^ 2 < 8 * Q2' * H3 * H4 + 4 * Y2 * M →
        V * H3 ^ 2 < 8 * Q3' * H4 * H2 + 4 * Y3 * M →
        V * H4 ^ 2 < 8 * Q4' * H2 * H3 + 4 * Y4 * M →
        Q2' * H3 * H4 < 8 * V * H2 ^ 2 + 4 * Y2 * M →
        Q3' * H4 * H2 < 8 * V * H3 ^ 2 + 4 * Y3 * M →
        Q4' * H2 * H3 < 8 * V * H4 ^ 2 + 4 * Y4 * M →
        M < 8 * Q2' * Q3' * Q4' + 8 * V ^ 3 →
        (V * H2 * H3 * H4) / (M * (boxDmid Y2 Y3 Y4 V M H2 H3 H4) ^ 2) ≤
          C * B ^ 4 * (max (1 : ℝ) (B ^ 4 / (V * M))) ^ (-(1 / 14 : ℝ)) ∧
        (V * Real.sqrt (Y2 * Y3 * Y4) * boxWMid Y2 Y3 Y4 H2 H3 H4) /
            (Real.sqrt Y1 * boxDmid Y2 Y3 Y4 V M H2 H3 H4) ≤
          C * B ^ 4 * (max (1 : ℝ) (B ^ 4 / (V * M))) ^ (-(1 / 2 : ℝ)) := by
  rcases deficit_saving_A2_and_case1 with ⟨C1, hC1_pos, hL63a⟩
  refine ⟨max (16 * C1) 1600, by positivity, ?_⟩
  intro B V M Y1 Y2 Y3 Y4 H2 H3 H4 Q2' Q3' Q4'
    hB hV hM hY1 hY2 hY3 hY4 hH2 hH3 hH4 hQ2 hQ3 hQ4
    hY21 hY31 hY41 hY2B hY3B hY4B hVB hH2B hH3B hH4B hQ2B hQ3B hQ4B
    hVH2 hVH3 hVH4 hQ2H hQ3H hQ4H hM_ub
  set Y1' := max Y2 (max Y3 Y4)
  have hY1'_pos : 0 < Y1' := lt_of_lt_of_le hY2 (le_max_left _ _)
  have hY2_le : Y2 ≤ Y1' := le_max_left _ _
  have hY3_le : Y3 ≤ Y1' := le_trans (le_max_left _ _) (le_max_right _ _)
  have hY4_le : Y4 ≤ Y1' := le_trans (le_max_right _ _) (le_max_right _ _)
  have hY1'_le : Y1' ≤ Y1 := max_le hY21 (max_le hY31 hY41)
  have hY1'_lt : Y1' < (2 * B) ^ 2 := by
    have hlt : Y1' < B ^ 2 := max_lt hY2B (max_lt hY3B hY4B)
    nlinarith only [hlt, hB]
  have hVM_lt : V * M < 32 * (2 * B) ^ 4 := by
    have hQprodB : Q2' * Q3' * Q4' ≤ 8 * B ^ 3 := by
      calc Q2' * Q3' * Q4' ≤ (2 * B) * (2 * B) * (2 * B) := by gcongr
        _ = 8 * B ^ 3 := by ring
    have hV3B : V ^ 3 ≤ 8 * B ^ 3 := by
      calc V ^ 3 ≤ (2 * B) ^ 3 := by gcongr
        _ = 8 * B ^ 3 := by ring
    have hMB : M < 128 * B ^ 3 := by linarith only [hM_ub, hQprodB, hV3B]
    have hVMB : V * M < 256 * B ^ 4 := by
      calc V * M < (2 * B) * (128 * B ^ 3) := mul_lt_mul'' hVB hMB hV.le hM.le
        _ = 256 * B ^ 4 := by ring
    linarith only [hVMB, pow_pos hB 4]
  have hbase := hL63a (2 * B) Y1' Y2 Y3 Y4 V Q2' Q3' Q4' M H2 H3 H4
    (by linarith only [hB]) hY1'_pos hY2 hY3 hY4 hV hQ2 hQ3 hQ4 hM hH2 hH3 hH4
    hY2_le hY3_le hY4_le hY1'_lt
    (by linarith only [hVB, hB]) (by linarith only [hQ2B, hB])
    (by linarith only [hQ3B, hB]) (by linarith only [hQ4B, hB])
    (by nlinarith only [hH2B, hB]) (by nlinarith only [hH3B, hB]) (by nlinarith only [hH4B, hB])
    hVM_lt hM_ub hQ2H hVH2
    (by linarith only [hQ3H, show Q3' * H2 * H4 = Q3' * H4 * H2 by ring])
    (by linarith only [hVH3, show Q3' * H2 * H4 = Q3' * H4 * H2 by ring])
    hQ4H hVH4
  have hΔ_le : max (1 : ℝ) (B ^ 4 / (V * M)) ≤ max (1 : ℝ) ((2 * B) ^ 4 / (V * M)) := by
    refine max_le_max_left 1 ?_
    gcongr
    linarith only [hB]
  have hΔ_pos : 0 < max (1 : ℝ) (B ^ 4 / (V * M)) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  constructor
  · by_cases hmid : (1 : ℝ) / 1000 ≤ boxDeltaMid Y2 Y3 Y4 V M H2 H3 H4
    · have h1 := hbase.2 hmid
      have hrpow_le : (max (1 : ℝ) ((2 * B) ^ 4 / (V * M))) ^ (-(1 / 14 : ℝ)) ≤
          (max (1 : ℝ) (B ^ 4 / (V * M))) ^ (-(1 / 14 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hΔ_pos hΔ_le (by norm_num)
      have hexp : ((-1 : ℝ) / 14) = -(1 / 14 : ℝ) := by norm_num
      rw [hexp] at h1
      calc (V * H2 * H3 * H4) / (M * (boxDmid Y2 Y3 Y4 V M H2 H3 H4) ^ 2)
          ≤ C1 * (2 * B) ^ 4 * (max (1 : ℝ) ((2 * B) ^ 4 / (V * M))) ^ (-(1 / 14 : ℝ)) := h1
        _ ≤ C1 * (2 * B) ^ 4 * (max (1 : ℝ) (B ^ 4 / (V * M))) ^ (-(1 / 14 : ℝ)) := by gcongr
        _ = (16 * C1) * B ^ 4 * (max (1 : ℝ) (B ^ 4 / (V * M))) ^ (-(1 / 14 : ℝ)) := by ring
        _ ≤ max (16 * C1) 1600 * B ^ 4 * (max (1 : ℝ) (B ^ 4 / (V * M))) ^ (-(1 / 14 : ℝ)) := by
            gcongr; exact le_max_left _ _
    · have hlt : boxDeltaMid Y2 Y3 Y4 V M H2 H3 H4 < (1 : ℝ) / 1000 := not_le.mp hmid
      have h2 := deficit_saving_A3_case2 hB hV hM hY2 hY3 hY4 hH2 hH3 hH4 hQ2 hQ3 hQ4
        hY2B hY3B hY4B hVB hH2B hH3B hH4B hQ2B hQ3B hQ4B
        hVH2 hVH3 hVH4 hQ2H hQ3H hQ4H hM_ub hlt
      calc (V * H2 * H3 * H4) / (M * (boxDmid Y2 Y3 Y4 V M H2 H3 H4) ^ 2)
          ≤ 1600 * B ^ 4 * (max (1 : ℝ) (B ^ 4 / (V * M))) ^ (-(1 / 14 : ℝ)) := h2
        _ ≤ max (16 * C1) 1600 * B ^ 4 * (max (1 : ℝ) (B ^ 4 / (V * M))) ^ (-(1 / 14 : ℝ)) := by
            gcongr; exact le_max_right _ _
  · have h1 := hbase.1
    have hexp : ((-1 : ℝ) / 2) = -(1 / 2 : ℝ) := by norm_num
    rw [hexp] at h1
    have hDmid_pos : 0 < boxDmid Y2 Y3 Y4 V M H2 H3 H4 :=
      boxDmid_pos hY2 hY3 hY4 hV hM hH2 hH3 hH4
    have hW_nn : 0 ≤ boxWMid Y2 Y3 Y4 H2 H3 H4 := boxWMid_nonneg hH2 hH3
    have hrpow_le : (max (1 : ℝ) ((2 * B) ^ 4 / (V * M))) ^ (-(1 / 2 : ℝ)) ≤
        (max (1 : ℝ) (B ^ 4 / (V * M))) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hΔ_pos hΔ_le (by norm_num)
    have hnum_nn : 0 ≤ V * Real.sqrt (Y2 * Y3 * Y4) * boxWMid Y2 Y3 Y4 H2 H3 H4 := by
      positivity
    have hden_pos : 0 < Real.sqrt Y1' * boxDmid Y2 Y3 Y4 V M H2 H3 H4 := by positivity
    have hden_le : Real.sqrt Y1' * boxDmid Y2 Y3 Y4 V M H2 H3 H4 ≤
        Real.sqrt Y1 * boxDmid Y2 Y3 Y4 V M H2 H3 H4 := by gcongr
    calc (V * Real.sqrt (Y2 * Y3 * Y4) * boxWMid Y2 Y3 Y4 H2 H3 H4) /
            (Real.sqrt Y1 * boxDmid Y2 Y3 Y4 V M H2 H3 H4)
        ≤ (V * Real.sqrt (Y2 * Y3 * Y4) * boxWMid Y2 Y3 Y4 H2 H3 H4) /
            (Real.sqrt Y1' * boxDmid Y2 Y3 Y4 V M H2 H3 H4) :=
          div_le_div_of_nonneg_left hnum_nn hden_pos hden_le
      _ ≤ C1 * (2 * B) ^ 4 * (max (1 : ℝ) ((2 * B) ^ 4 / (V * M))) ^ (-(1 / 2 : ℝ)) := h1
      _ ≤ C1 * (2 * B) ^ 4 * (max (1 : ℝ) (B ^ 4 / (V * M))) ^ (-(1 / 2 : ℝ)) := by gcongr
      _ = (16 * C1) * B ^ 4 * (max (1 : ℝ) (B ^ 4 / (V * M))) ^ (-(1 / 2 : ℝ)) := by ring
      _ ≤ max (16 * C1) 1600 * B ^ 4 * (max (1 : ℝ) (B ^ 4 / (V * M))) ^ (-(1 / 2 : ℝ)) := by
          gcongr; exact le_max_left _ _

end Cl3SecondMoment
end
