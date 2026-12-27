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
import Formal.Cl3SecondMoment.D_regimes
import Formal.Cl3SecondMoment.D_adm_spec
import Formal.Cl3SecondMoment.L6_norm_ineq
import Formal.Cl3SecondMoment.D_arith_funcs
import Formal.Cl3SecondMoment.D_bad_data
import Formal.Cl3SecondMoment.D_box_saving
import Formal.Cl3SecondMoment.D_cl_torsion
import Formal.Cl3SecondMoment.D_ideal_prim_conj
import Formal.Cl3SecondMoment.D_imag_quad
import Formal.Cl3SecondMoment.D_local_type
import Formal.Cl3SecondMoment.D_minkowski_red_ideal
import Formal.Cl3SecondMoment.D_neg_fund_disc
import Formal.Cl3SecondMoment.D_rank2_datum
import Formal.Cl3SecondMoment.D_rank2_pair
import Formal.Cl3SecondMoment.D_refined_lattice

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma box_pow2_pos (m : ℕ) : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by
  positivity

private lemma two_le_of_thresholdB1_le {B : ℝ} (hB : thresholdB1 ≤ B) : (2 : ℝ) ≤ B := by
  have hexp : (2 : ℝ) ^ (100 : ℕ) + 1 ≤ thresholdB1 := by
    unfold thresholdB1
    exact Real.add_one_le_exp _
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (100 : ℕ) + 1 := by norm_num
  linarith

private lemma pow_11_mul_rpow_lt {B : ℝ} (hB : thresholdB1 ≤ B) :
    (2 : ℝ) ^ (11 : ℕ) * B ^ (1 / 100 : ℝ) < B ^ (2 / 100 : ℝ) := (by
  have hB_pos : 0 < B := lt_of_lt_of_le thresholdB1_pos hB
  have hpow_le : thresholdB1 ^ (1 / 100 : ℝ) ≤ B ^ (1 / 100 : ℝ) :=
    Real.rpow_le_rpow thresholdB1_pos.le hB (by norm_num)
  have h11 : (2 : ℝ) ^ (11 : ℕ) < thresholdB1 ^ (1 / 100 : ℝ) := by
    unfold thresholdB1
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    have hp : (2 : ℝ) ^ (18 : ℕ) ≤ (2 : ℝ) ^ (100 : ℕ) :=
      pow_le_pow_right₀ (by norm_num) (by norm_num)
    calc
      (2 : ℝ) ^ (11 : ℕ) < (2 : ℝ) ^ (18 : ℕ) * (1 / 100 : ℝ) + 1 := by norm_num
      _ ≤ (2 : ℝ) ^ (100 : ℕ) * (1 / 100 : ℝ) + 1 :=
        add_le_add_left (mul_le_mul_of_nonneg_right hp (by norm_num)) _
      _ ≤ Real.exp ((2 : ℝ) ^ (100 : ℕ) * (1 / 100 : ℝ)) :=
        Real.add_one_le_exp ((2 : ℝ) ^ (100 : ℕ) * (1 / 100 : ℝ))
  have h11B := lt_of_lt_of_le h11 hpow_le
  have hmul : B ^ (1 / 100 : ℝ) * B ^ (1 / 100 : ℝ) = B ^ (2 / 100 : ℝ) := by
    rw [← Real.rpow_add hB_pos]
    congr 1
    norm_num
  rw [← hmul]
  exact mul_lt_mul_of_pos_right h11B (Real.rpow_pos_of_pos hB_pos _)
  )

private lemma one_le_mul_div_of_div_lt {c peak Z : ℝ} (hpeak : 0 < peak) (hZ : 0 < Z)
    (h : Z / peak < c) : 1 ≤ c * (peak / Z) := by
  have h1 : Z < c * peak := (div_lt_iff₀ hpeak).mp h
  have h2 : (1 : ℝ) < (c * peak) / Z := (one_lt_div hZ).mpr h1
  rw [mul_div_assoc] at h2
  exact h2.le

private lemma lt_of_mul_lt_of_one_le {a b X : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (h : a * b < X) :
    a < X ∧ b < X :=
  ⟨lt_of_le_of_lt (le_mul_of_one_le_right (by linarith) hb) h,
   lt_of_le_of_lt (le_mul_of_one_le_left (by linarith) ha) h⟩

private lemma each_lt_of_prod12_lt
    {u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 X : ℝ}
    (h1 : 1 ≤ u1) (h2 : 1 ≤ u2) (h3 : 1 ≤ u3) (h4 : 1 ≤ u4)
    (h5 : 1 ≤ u5) (h6 : 1 ≤ u6) (h7 : 1 ≤ u7) (h8 : 1 ≤ u8)
    (h9 : 1 ≤ u9) (h10 : 1 ≤ u10) (h11 : 1 ≤ u11) (h12 : 1 ≤ u12)
    (hprod : u1 * u2 * u3 * u4 * u5 * u6 * u7 * u8 * u9 * u10 * u11 * u12 < X) :
    u1 < X ∧ u2 < X ∧ u3 < X ∧ u4 < X ∧ u5 < X ∧ u6 < X ∧
    u7 < X ∧ u8 < X ∧ u9 < X ∧ u10 < X ∧ u11 < X ∧ u12 < X := by
  have hp2 : 1 ≤ u1 * u2 := one_le_mul_of_one_le_of_one_le h1 h2
  have hp3 : 1 ≤ u1 * u2 * u3 := one_le_mul_of_one_le_of_one_le hp2 h3
  have hp4 : 1 ≤ u1 * u2 * u3 * u4 := one_le_mul_of_one_le_of_one_le hp3 h4
  have hp5 : 1 ≤ u1 * u2 * u3 * u4 * u5 := one_le_mul_of_one_le_of_one_le hp4 h5
  have hp6 : 1 ≤ u1 * u2 * u3 * u4 * u5 * u6 := one_le_mul_of_one_le_of_one_le hp5 h6
  have hp7 : 1 ≤ u1 * u2 * u3 * u4 * u5 * u6 * u7 := one_le_mul_of_one_le_of_one_le hp6 h7
  have hp8 : 1 ≤ u1 * u2 * u3 * u4 * u5 * u6 * u7 * u8 := one_le_mul_of_one_le_of_one_le hp7 h8
  have hp9 : 1 ≤ u1 * u2 * u3 * u4 * u5 * u6 * u7 * u8 * u9 :=
    one_le_mul_of_one_le_of_one_le hp8 h9
  have hp10 : 1 ≤ u1 * u2 * u3 * u4 * u5 * u6 * u7 * u8 * u9 * u10 :=
    one_le_mul_of_one_le_of_one_le hp9 h10
  have hp11 : 1 ≤ u1 * u2 * u3 * u4 * u5 * u6 * u7 * u8 * u9 * u10 * u11 :=
    one_le_mul_of_one_le_of_one_le hp10 h11
  rcases lt_of_mul_lt_of_one_le hp11 h12 hprod with ⟨hq11, hl12⟩
  rcases lt_of_mul_lt_of_one_le hp10 h11 hq11 with ⟨hq10, hl11⟩
  rcases lt_of_mul_lt_of_one_le hp9 h10 hq10 with ⟨hq9, hl10⟩
  rcases lt_of_mul_lt_of_one_le hp8 h9 hq9 with ⟨hq8, hl9⟩
  rcases lt_of_mul_lt_of_one_le hp7 h8 hq8 with ⟨hq7, hl8⟩
  rcases lt_of_mul_lt_of_one_le hp6 h7 hq7 with ⟨hq6, hl7⟩
  rcases lt_of_mul_lt_of_one_le hp5 h6 hq6 with ⟨hq5, hl6⟩
  rcases lt_of_mul_lt_of_one_le hp4 h5 hq5 with ⟨hq4, hl5⟩
  rcases lt_of_mul_lt_of_one_le hp3 h4 hq4 with ⟨hq3, hl4⟩
  rcases lt_of_mul_lt_of_one_le hp2 h3 hq3 with ⟨hq2, hl3⟩
  rcases lt_of_mul_lt_of_one_le h1 h2 hq2 with ⟨hl1, hl2⟩
  exact ⟨hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12⟩

private lemma rpow_lt_of_mul_pow_div_lt (k : ℕ) {B Z c e : ℝ}
    (hB : 0 < B) (hZ : 0 < Z) (hc : 1 ≤ c)
    (hk : e + (2 / 100 : ℝ) = (k : ℝ))
    (hdiv : c * (B ^ k / Z) < B ^ (2 / 100 : ℝ)) :
    B ^ e < Z := by
  have hdiv' : B ^ k / Z < B ^ (2 / 100 : ℝ) :=
    lt_of_le_of_lt (le_mul_of_one_le_left (div_pos (pow_pos hB k) hZ).le hc) hdiv
  have h1 : B ^ (k : ℝ) < B ^ (2 / 100 : ℝ) * Z := by
    rw [Real.rpow_natCast]
    exact (div_lt_iff₀ hZ).mp hdiv'
  rw [← hk, Real.rpow_add hB, mul_comm (B ^ e)] at h1
  exact lt_of_mul_lt_mul_left h1 (Real.rpow_pos_of_pos hB _).le

private lemma peak_box_lower_bounds_real
    {B Y1 Y2 Y3 Y4 V Q2 Q3 Q4 M H2 H3 H4 : ℝ}
    (hB : thresholdB1 ≤ B)
    (hY1_pos : 0 < Y1) (hY2_pos : 0 < Y2) (hY3_pos : 0 < Y3) (hY4_pos : 0 < Y4)
    (hV_pos : 0 < V) (hQ2_pos : 0 < Q2) (hQ3_pos : 0 < Q3) (hQ4_pos : 0 < Q4)
    (hM_pos : 0 < M) (hH2_pos : 0 < H2) (hH3_pos : 0 < H3) (hH4_pos : 0 < H4)
    (hY1 : Y1 / B ^ 2 < 1) (hY2 : Y2 / B ^ 2 < 1) (hY3 : Y3 / B ^ 2 < 1) (hY4 : Y4 / B ^ 2 < 1)
    (hV : V / B < 2) (hQ2 : Q2 / B < 2) (hQ3 : Q3 / B < 2) (hQ4 : Q4 / B < 2)
    (hM : M / B ^ 3 < 16)
    (hH2 : H2 / B ^ 2 < 2) (hH3 : H3 / B ^ 2 < 2) (hH4 : H4 / B ^ 2 < 2)
    (hPi :
      (((B ^ 2 / Y1) * (B ^ 2 / Y2) * (B ^ 2 / Y3) * (B ^ 2 / Y4)) *
        (B / V) *
        ((B / Q2) * (B / Q3) * (B / Q4)) *
        (B ^ 3 / M) *
        (B ^ 2 / H2) *
        (B ^ 2 / H3)) *
        (B ^ 2 / H4) ≤ B ^ (1 / 100 : ℝ)) :
    B ^ (198 / 100 : ℝ) < Y1 ∧
    B ^ (198 / 100 : ℝ) < Y2 ∧
    B ^ (198 / 100 : ℝ) < Y3 ∧
    B ^ (198 / 100 : ℝ) < Y4 ∧
    B ^ (198 / 100 : ℝ) < H2 ∧
    B ^ (198 / 100 : ℝ) < H3 ∧
    B ^ (198 / 100 : ℝ) < H4 ∧
    B ^ (98 / 100 : ℝ) < V ∧
    B ^ (98 / 100 : ℝ) < Q2 ∧
    B ^ (98 / 100 : ℝ) < Q3 ∧
    B ^ (98 / 100 : ℝ) < Q4 ∧
    B ^ (298 / 100 : ℝ) < M ∧
    B ^ (396 / 100 : ℝ) < V * M ∧
    B ^ (294 / 100 : ℝ) < Q2 * Q3 * Q4 ∧
    (1 / 4 : ℝ) * B ^ (98 / 100 : ℝ) < M / (Q2 * Q3) := by
  have hB2 : (2 : ℝ) ≤ B := two_le_of_thresholdB1_le hB
  have hB_pos : 0 < B := by linarith
  have hB2_pos : 0 < B ^ 2 := pow_pos hB_pos 2
  have hB3_pos : 0 < B ^ 3 := pow_pos hB_pos 3
  have hu1 : 1 ≤ 1 * (B ^ 2 / Y1) := one_le_mul_div_of_div_lt hB2_pos hY1_pos hY1
  have hu2 : 1 ≤ 1 * (B ^ 2 / Y2) := one_le_mul_div_of_div_lt hB2_pos hY2_pos hY2
  have hu3 : 1 ≤ 1 * (B ^ 2 / Y3) := one_le_mul_div_of_div_lt hB2_pos hY3_pos hY3
  have hu4 : 1 ≤ 1 * (B ^ 2 / Y4) := one_le_mul_div_of_div_lt hB2_pos hY4_pos hY4
  have hu5 : 1 ≤ 2 * (B / V) := one_le_mul_div_of_div_lt hB_pos hV_pos hV
  have hu6 : 1 ≤ 2 * (B / Q2) := one_le_mul_div_of_div_lt hB_pos hQ2_pos hQ2
  have hu7 : 1 ≤ 2 * (B / Q3) := one_le_mul_div_of_div_lt hB_pos hQ3_pos hQ3
  have hu8 : 1 ≤ 2 * (B / Q4) := one_le_mul_div_of_div_lt hB_pos hQ4_pos hQ4
  have hu9 : 1 ≤ 16 * (B ^ 3 / M) := one_le_mul_div_of_div_lt hB3_pos hM_pos hM
  have hu10 : 1 ≤ 2 * (B ^ 2 / H2) := one_le_mul_div_of_div_lt hB2_pos hH2_pos hH2
  have hu11 : 1 ≤ 2 * (B ^ 2 / H3) := one_le_mul_div_of_div_lt hB2_pos hH3_pos hH3
  have hu12 : 1 ≤ 2 * (B ^ 2 / H4) := one_le_mul_div_of_div_lt hB2_pos hH4_pos hH4
  have hprod_eq :
      (1 * (B ^ 2 / Y1)) * (1 * (B ^ 2 / Y2)) * (1 * (B ^ 2 / Y3)) * (1 * (B ^ 2 / Y4)) *
        (2 * (B / V)) * (2 * (B / Q2)) * (2 * (B / Q3)) * (2 * (B / Q4)) *
        (16 * (B ^ 3 / M)) * (2 * (B ^ 2 / H2)) * (2 * (B ^ 2 / H3)) * (2 * (B ^ 2 / H4)) =
      (2 : ℝ) ^ (11 : ℕ) *
        ((((B ^ 2 / Y1) * (B ^ 2 / Y2) * (B ^ 2 / Y3) * (B ^ 2 / Y4)) *
          (B / V) *
          ((B / Q2) * (B / Q3) * (B / Q4)) *
          (B ^ 3 / M) *
          (B ^ 2 / H2) *
          (B ^ 2 / H3)) *
          (B ^ 2 / H4)) := by
    ring
  have hprod_lt :
      (1 * (B ^ 2 / Y1)) * (1 * (B ^ 2 / Y2)) * (1 * (B ^ 2 / Y3)) * (1 * (B ^ 2 / Y4)) *
        (2 * (B / V)) * (2 * (B / Q2)) * (2 * (B / Q3)) * (2 * (B / Q4)) *
        (16 * (B ^ 3 / M)) * (2 * (B ^ 2 / H2)) * (2 * (B ^ 2 / H3)) * (2 * (B ^ 2 / H4)) <
      B ^ (2 / 100 : ℝ) := by
    rw [hprod_eq]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hPi (by positivity)) (pow_11_mul_rpow_lt hB)
  rcases each_lt_of_prod12_lt hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hprod_lt with
    ⟨hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12⟩
  have hY1_lo : B ^ (198 / 100 : ℝ) < Y1 :=
    rpow_lt_of_mul_pow_div_lt 2 hB_pos hY1_pos le_rfl (by norm_num) hl1
  have hY2_lo : B ^ (198 / 100 : ℝ) < Y2 :=
    rpow_lt_of_mul_pow_div_lt 2 hB_pos hY2_pos le_rfl (by norm_num) hl2
  have hY3_lo : B ^ (198 / 100 : ℝ) < Y3 :=
    rpow_lt_of_mul_pow_div_lt 2 hB_pos hY3_pos le_rfl (by norm_num) hl3
  have hY4_lo : B ^ (198 / 100 : ℝ) < Y4 :=
    rpow_lt_of_mul_pow_div_lt 2 hB_pos hY4_pos le_rfl (by norm_num) hl4
  have hV_lo : B ^ (98 / 100 : ℝ) < V :=
    rpow_lt_of_mul_pow_div_lt 1 hB_pos hV_pos (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)
      (by rw [pow_one]; exact hl5)
  have hQ2_lo : B ^ (98 / 100 : ℝ) < Q2 :=
    rpow_lt_of_mul_pow_div_lt 1 hB_pos hQ2_pos (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)
      (by rw [pow_one]; exact hl6)
  have hQ3_lo : B ^ (98 / 100 : ℝ) < Q3 :=
    rpow_lt_of_mul_pow_div_lt 1 hB_pos hQ3_pos (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)
      (by rw [pow_one]; exact hl7)
  have hQ4_lo : B ^ (98 / 100 : ℝ) < Q4 :=
    rpow_lt_of_mul_pow_div_lt 1 hB_pos hQ4_pos (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)
      (by rw [pow_one]; exact hl8)
  have hM_lo : B ^ (298 / 100 : ℝ) < M :=
    rpow_lt_of_mul_pow_div_lt 3 hB_pos hM_pos (by norm_num) (by norm_num) hl9
  have hH2_lo : B ^ (198 / 100 : ℝ) < H2 :=
    rpow_lt_of_mul_pow_div_lt 2 hB_pos hH2_pos (by norm_num) (by norm_num) hl10
  have hH3_lo : B ^ (198 / 100 : ℝ) < H3 :=
    rpow_lt_of_mul_pow_div_lt 2 hB_pos hH3_pos (by norm_num) (by norm_num) hl11
  have hH4_lo : B ^ (198 / 100 : ℝ) < H4 :=
    rpow_lt_of_mul_pow_div_lt 2 hB_pos hH4_pos (by norm_num) (by norm_num) hl12
  have hVM_lo : B ^ (396 / 100 : ℝ) < V * M := by
    have hmul : B ^ (98 / 100 : ℝ) * B ^ (298 / 100 : ℝ) < V * M :=
      mul_lt_mul'' hV_lo hM_lo
        (Real.rpow_pos_of_pos hB_pos _).le (Real.rpow_pos_of_pos hB_pos _).le
    have hexp : B ^ (98 / 100 : ℝ) * B ^ (298 / 100 : ℝ) = B ^ (396 / 100 : ℝ) := by
      rw [← Real.rpow_add hB_pos]
      congr 1
      norm_num
    rwa [hexp] at hmul
  have hQ234_lo : B ^ (294 / 100 : ℝ) < Q2 * Q3 * Q4 := by
    have h12 : B ^ (98 / 100 : ℝ) * B ^ (98 / 100 : ℝ) < Q2 * Q3 :=
      mul_lt_mul'' hQ2_lo hQ3_lo
        (Real.rpow_pos_of_pos hB_pos _).le (Real.rpow_pos_of_pos hB_pos _).le
    have h123 : (B ^ (98 / 100 : ℝ) * B ^ (98 / 100 : ℝ)) * B ^ (98 / 100 : ℝ) <
        Q2 * Q3 * Q4 :=
      mul_lt_mul'' h12 hQ4_lo
        (mul_pos (Real.rpow_pos_of_pos hB_pos _) (Real.rpow_pos_of_pos hB_pos _)).le
        (Real.rpow_pos_of_pos hB_pos _).le
    have hexp : (B ^ (98 / 100 : ℝ) * B ^ (98 / 100 : ℝ)) * B ^ (98 / 100 : ℝ) =
        B ^ (294 / 100 : ℝ) := by
      rw [← Real.rpow_add hB_pos, ← Real.rpow_add hB_pos]
      congr 1
      norm_num
    rwa [hexp] at h123
  have hM_div_lo : (1 / 4 : ℝ) * B ^ (98 / 100 : ℝ) < M / (Q2 * Q3) := by
    rw [lt_div_iff₀ (mul_pos hQ2_pos hQ3_pos)]
    have hQ2_hi : Q2 < 2 * B := (div_lt_iff₀ hB_pos).mp hQ2
    have hQ3_hi : Q3 < 2 * B := (div_lt_iff₀ hB_pos).mp hQ3
    have hQ23_hi : Q2 * Q3 < 4 * B ^ 2 := by
      calc Q2 * Q3 < (2 * B) * (2 * B) := mul_lt_mul'' hQ2_hi hQ3_hi hQ2_pos.le hQ3_pos.le
        _ = 4 * B ^ 2 := by ring
    have hcoef_pos : 0 < (1 / 4 : ℝ) * B ^ (98 / 100 : ℝ) :=
      mul_pos (by norm_num) (Real.rpow_pos_of_pos hB_pos _)
    have hstep : (1 / 4 : ℝ) * B ^ (98 / 100 : ℝ) * (Q2 * Q3) <
        (1 / 4 : ℝ) * B ^ (98 / 100 : ℝ) * (4 * B ^ 2) :=
      mul_lt_mul_of_pos_left hQ23_hi hcoef_pos
    have heq : (1 / 4 : ℝ) * B ^ (98 / 100 : ℝ) * (4 * B ^ 2) = B ^ (298 / 100 : ℝ) := by
      calc (1 / 4 : ℝ) * B ^ (98 / 100 : ℝ) * (4 * B ^ 2)
          = B ^ (98 / 100 : ℝ) * B ^ (2 : ℕ) := by ring
        _ = B ^ (98 / 100 : ℝ) * B ^ ((2 : ℕ) : ℝ) := by rw [Real.rpow_natCast]
        _ = B ^ ((98 / 100 : ℝ) + ((2 : ℕ) : ℝ)) := (Real.rpow_add hB_pos _ _).symm
        _ = B ^ (298 / 100 : ℝ) := by congr 1; norm_num
    rw [heq] at hstep
    exact lt_trans hstep hM_lo
  exact ⟨hY1_lo, hY2_lo, hY3_lo, hY4_lo, hH2_lo, hH3_lo, hH4_lo,
    hV_lo, hQ2_lo, hQ3_lo, hQ4_lo, hM_lo, hVM_lo, hQ234_lo, hM_div_lo⟩

theorem peak_box_lower_bounds {B : ℝ} (hB : thresholdB1 ≤ B) :
    (∀ b1 : BoxR1, NonemptyR1 B b1 → b1.Pi1 B ≤ B ^ (1 / 100 : ℝ) →
      B ^ (198 / 100 : ℝ) < (b1.Y1 : ℝ) ∧
      B ^ (198 / 100 : ℝ) < (b1.Y2 : ℝ) ∧
      B ^ (198 / 100 : ℝ) < (b1.Y3 : ℝ) ∧
      B ^ (198 / 100 : ℝ) < (b1.Y4 : ℝ) ∧
      B ^ (198 / 100 : ℝ) < (b1.H2 : ℝ) ∧
      B ^ (198 / 100 : ℝ) < (b1.H3 : ℝ) ∧
      B ^ (98 / 100 : ℝ) < (b1.V : ℝ) ∧
      B ^ (98 / 100 : ℝ) < (b1.Q2' : ℝ) ∧
      B ^ (98 / 100 : ℝ) < (b1.Q3' : ℝ) ∧
      B ^ (98 / 100 : ℝ) < (b1.Q4' : ℝ) ∧
      B ^ (298 / 100 : ℝ) < (b1.M : ℝ) ∧
      B ^ (396 / 100 : ℝ) < (b1.V : ℝ) * (b1.M : ℝ) ∧
      B ^ (294 / 100 : ℝ) < (b1.Q2' : ℝ) * (b1.Q3' : ℝ) * (b1.Q4' : ℝ) ∧
      (1 / 4 : ℝ) * B ^ (98 / 100 : ℝ) < (b1.M : ℝ) / ((b1.Q2' : ℝ) * (b1.Q3' : ℝ))) ∧
    (∀ b2 : BoxR2, NonemptyR2 B b2 → b2.Pi2 B ≤ B ^ (1 / 100 : ℝ) →
      B ^ (198 / 100 : ℝ) < (b2.Y1 : ℝ) ∧
      B ^ (198 / 100 : ℝ) < (b2.Y2 : ℝ) ∧
      B ^ (198 / 100 : ℝ) < (b2.Y3 : ℝ) ∧
      B ^ (198 / 100 : ℝ) < (b2.Y4 : ℝ) ∧
      B ^ (198 / 100 : ℝ) < (b2.H2 : ℝ) ∧
      B ^ (198 / 100 : ℝ) < (b2.H3 : ℝ) ∧
      B ^ (198 / 100 : ℝ) < (b2.H4 : ℝ) ∧
      B ^ (98 / 100 : ℝ) < (b2.V : ℝ) ∧
      B ^ (98 / 100 : ℝ) < (b2.Q2' : ℝ) ∧
      B ^ (98 / 100 : ℝ) < (b2.Q3' : ℝ) ∧
      B ^ (98 / 100 : ℝ) < (b2.Q4' : ℝ) ∧
      B ^ (298 / 100 : ℝ) < (b2.M : ℝ) ∧
      B ^ (396 / 100 : ℝ) < (b2.V : ℝ) * (b2.M : ℝ) ∧
      B ^ (294 / 100 : ℝ) < (b2.Q2' : ℝ) * (b2.Q3' : ℝ) * (b2.Q4' : ℝ) ∧
      (1 / 4 : ℝ) * B ^ (98 / 100 : ℝ) < (b2.M : ℝ) / ((b2.Q2' : ℝ) * (b2.Q3' : ℝ))) := by
  have hB2 : (2 : ℝ) ≤ B := two_le_of_thresholdB1_le hB
  have hB_pos : 0 < B := by linarith
  have hB2_pos : 0 < B ^ 2 := pow_pos hB_pos 2
  have hB2_div : B ^ 2 / B ^ 2 = 1 := div_self hB2_pos.ne'
  constructor
  · intro b1 hne hPi
    rcases hne with ⟨p, d, hD_lo, hD_hi, hnd, htoBox, _⟩
    let b : BoxR2 := ⟨b1, dyadExp d.n4.natAbs⟩
    have hb : d.toBoxR2 = b := congrArg (fun x => BoxR2.mk x (dyadExp d.n4.natAbs)) htoBox
    rcases (datum_dyadic_norm_ineq d hB2 hnd hD_lo hD_hi hb).2.1 with
      ⟨hYF_le, hY1, hV, hQF, hHF, hM, _⟩
    have hPi' : b1.Pi1 B * (B ^ 2 / B ^ 2) ≤ B ^ (1 / 100 : ℝ) := by
      rw [hB2_div, mul_one]
      exact hPi
    rcases peak_box_lower_bounds_real hB
        (box_pow2_pos b1.mY1) (box_pow2_pos b1.mY2) (box_pow2_pos b1.mY3) (box_pow2_pos b1.mY4)
        (box_pow2_pos b1.mV) (box_pow2_pos b1.mQ2') (box_pow2_pos b1.mQ3') (box_pow2_pos b1.mQ4')
        (box_pow2_pos b1.mM) (box_pow2_pos b1.mH2) (box_pow2_pos b1.mH3) hB2_pos
        hY1 (lt_of_le_of_lt (hYF_le 0) hY1) (lt_of_le_of_lt (hYF_le 1) hY1)
        (lt_of_le_of_lt (hYF_le 2) hY1)
        hV (hQF 0) (hQF 1) (hQF 2) hM (hHF 0) (hHF 1)
        (by rw [hB2_div]; norm_num) hPi' with
      ⟨r1, r2, r3, r4, r5, r6, _, r8, r9, r10, r11, r12, r13, r14, r15⟩
    exact ⟨r1, r2, r3, r4, r5, r6, r8, r9, r10, r11, r12, r13, r14, r15⟩
  · intro b2 hne hPi
    rcases hne with ⟨p, d, hD_lo, hD_hi, hnd, htoBox, _⟩
    rcases (datum_dyadic_norm_ineq d hB2 hnd hD_lo hD_hi htoBox).2.1 with
      ⟨hYF_le, hY1, hV, hQF, hHF, hM, _⟩
    exact peak_box_lower_bounds_real hB
      (box_pow2_pos b2.mY1) (box_pow2_pos b2.mY2) (box_pow2_pos b2.mY3) (box_pow2_pos b2.mY4)
      (box_pow2_pos b2.mV) (box_pow2_pos b2.mQ2') (box_pow2_pos b2.mQ3') (box_pow2_pos b2.mQ4')
      (box_pow2_pos b2.mM) (box_pow2_pos b2.mH2) (box_pow2_pos b2.mH3) (box_pow2_pos b2.mH4)
      hY1 (lt_of_le_of_lt (hYF_le 0) hY1) (lt_of_le_of_lt (hYF_le 1) hY1)
      (lt_of_le_of_lt (hYF_le 2) hY1)
      hV (hQF 0) (hQF 1) (hQF 2) hM (hHF 0) (hHF 1) (hHF 2) hPi

end Cl3SecondMoment
end
