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
import Formal.Cl3SecondMoment.D_rank2_pair
import Formal.Cl3SecondMoment.D_rank2_datum
import Formal.Cl3SecondMoment.D_regimes
import Formal.Cl3SecondMoment.L3_2_exists
import Formal.Cl3SecondMoment.L3_2_ids
import Formal.Cl3SecondMoment.L3_2_quad
import Formal.Cl3SecondMoment.L3_3
import Formal.Cl3SecondMoment.D_arith_funcs
import Formal.Cl3SecondMoment.D_box_saving
import Formal.Cl3SecondMoment.D_cl_torsion
import Formal.Cl3SecondMoment.D_ideal_prim_conj
import Formal.Cl3SecondMoment.D_imag_quad
import Formal.Cl3SecondMoment.D_minkowski_red_ideal
import Formal.Cl3SecondMoment.D_neg_fund_disc

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma fin3_eq (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by
  fin_cases j
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private lemma fin3_forall {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ j : Fin 3, P j := by
  intro j
  rcases fin3_eq j with rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2

private lemma fin3_perm_prod (f : Fin 3 → ℕ) {j k l : Fin 3}
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    f j * f k * f l = f 0 * f 1 * f 2 := by
  rcases fin3_eq j with rfl | rfl | rfl <;>
    rcases fin3_eq k with rfl | rfl | rfl <;>
    rcases fin3_eq l with rfl | rfl | rfl <;>
    (try contradiction) <;> ring

private lemma dyadExp_pow_bounds {z m : ℕ} (hz : z ≠ 0) (hm : dyadExp z = m) :
    2 ^ m ≤ z ∧ z < 2 * 2 ^ m := by
  subst hm
  unfold dyadExp
  refine ⟨Nat.pow_log_le_self 2 hz, ?_⟩
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) z
  rw [Nat.pow_succ] at h
  omega

private lemma dyadExp_pow_mono {x y mx my : ℕ} (h : x ≤ y)
    (hx : dyadExp x = mx) (hy : dyadExp y = my) :
    2 ^ mx ≤ 2 ^ my := by
  subst hx
  subst hy
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.log_mono_right h)

private lemma nat_mul_lt_mul {a a' b b' : ℕ} (ha : a < a') (hb : b < b') :
    a * b < a' * b' := by
  have hb' : 0 < b' := by omega
  nlinarith

private lemma nat_pow_three_lt {a a' : ℕ} (ha : a < a') : a ^ 3 < a' ^ 3 := by
  have h2 := nat_mul_lt_mul ha ha
  have h3 := nat_mul_lt_mul h2 ha
  linarith [show a ^ 3 = a * a * a by ring, show a' ^ 3 = a' * a' * a' by ring]

private lemma nat_mul_sq_le_of_int_norm {D rhs : ℕ} {u z : ℤ}
    (h : u ^ 2 + (D : ℤ) * z ^ 2 = (rhs : ℤ)) :
    D * z.natAbs ^ 2 ≤ rhs := by
  have hz2 : ((z.natAbs : ℕ) : ℤ) ^ 2 = z ^ 2 := by
    rcases (by omega : ((z.natAbs : ℕ) : ℤ) = z ∨ ((z.natAbs : ℕ) : ℤ) = -z) with h1 | h1
    · rw [h1]
    · rw [h1]; ring
  have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
  have hle : ((D * z.natAbs ^ 2 : ℕ) : ℤ) ≤ (rhs : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_pow, hz2]
    linarith
  exact Nat.cast_le.mp hle

private lemma m1_tri_nat {q2 q3 q4 v1 : ℤ} {M : ℕ}
    (hM : M ≤ (q2 * q3 * q4 - v1 ^ 3).natAbs) :
    M ≤ q2.natAbs * q3.natAbs * q4.natAbs + v1.natAbs ^ 3 := by
  set X : ℤ := q2 * q3 * q4
  set W : ℤ := v1 ^ 3
  have htri : (X - W).natAbs ≤ X.natAbs + W.natAbs := by omega
  have hX : X.natAbs = q2.natAbs * q3.natAbs * q4.natAbs := by simp only [X, Int.natAbs_mul]
  have hW : W.natAbs = v1.natAbs ^ 3 := by simp only [W, Int.natAbs_pow]
  omega

private lemma bound_YF_le_Y1 {Y Y1 : ℕ} {B : ℝ} (hle : Y ≤ Y1) :
    (Y : ℝ) / B ^ 2 ≤ (Y1 : ℝ) / B ^ 2 := by
  have hleR : (Y : ℝ) ≤ (Y1 : ℝ) := Nat.cast_le.mpr hle
  gcongr

private lemma bound_Y_div_B2 {Y y D : ℕ} {B : ℝ} (hB : 0 < B)
    (hY : Y ≤ y) (hy : 3 * y ^ 2 ≤ D) (hD : (D : ℝ) < 2 * B ^ 4) :
    (Y : ℝ) / B ^ 2 < 1 := by
  have hB2 : 0 < B ^ 2 := by positivity
  have hyR : 3 * (y : ℝ) ^ 2 ≤ (D : ℝ) := by
    have : ((3 * y ^ 2 : ℕ) : ℝ) ≤ (D : ℝ) := Nat.cast_le.mpr hy
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using this
  have hYR : (Y : ℝ) ≤ (y : ℝ) := Nat.cast_le.mpr hY
  have hlt : (Y : ℝ) < B ^ 2 := by
    by_contra! hge
    have hy_ge : B ^ 2 ≤ (y : ℝ) := le_trans hge hYR
    have hsq : (B ^ 2) ^ 2 ≤ (y : ℝ) ^ 2 := by gcongr
    linarith [show (B ^ 2) ^ 2 = B ^ 4 by ring]
  calc (Y : ℝ) / B ^ 2 < B ^ 2 / B ^ 2 := by gcongr
    _ = 1 := div_self hB2.ne'

private lemma bound_coord_lt_two_B {x y2 y3 y4 D : ℕ} {B : ℝ} (hB : 0 < B) (hD_pos : 0 < D)
    (hx : D * x ^ 2 ≤ 4 * y2 * y3 * y4)
    (hy2 : 3 * y2 ^ 2 ≤ D) (hy3 : 3 * y3 ^ 2 ≤ D) (hy4 : 3 * y4 ^ 2 ≤ D)
    (hD_hi : (D : ℝ) < 2 * B ^ 4) :
    (x : ℝ) < 2 * B := by
  have h1 : 27 * (D * x ^ 2) ^ 2 ≤ 27 * (4 * y2 * y3 * y4) ^ 2 := by gcongr
  have h2 : (3 * y2 ^ 2) * (3 * y3 ^ 2) * (3 * y4 ^ 2) ≤ D * D * D := by gcongr
  have h3 : D ^ 2 * (27 * x ^ 4) ≤ D ^ 2 * (16 * D) := by
    linarith [show 27 * (D * x ^ 2) ^ 2 = D ^ 2 * (27 * x ^ 4) by ring,
      show 27 * (4 * y2 * y3 * y4) ^ 2 =
        16 * ((3 * y2 ^ 2) * (3 * y3 ^ 2) * (3 * y4 ^ 2)) by ring,
      show 16 * (D * D * D) = D ^ 2 * (16 * D) by ring]
  have hD2_pos : 0 < D ^ 2 := by positivity
  have h4 : 27 * x ^ 4 ≤ 16 * D := Nat.le_of_mul_le_mul_left h3 hD2_pos
  have h4R : 27 * (x : ℝ) ^ 4 ≤ 16 * (D : ℝ) := by
    have : ((27 * x ^ 4 : ℕ) : ℝ) ≤ ((16 * D : ℕ) : ℝ) := Nat.cast_le.mpr h4
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using this
  have hB4 : 0 < B ^ 4 := by positivity
  by_contra! hge
  have h5 : (2 * B) ^ 4 ≤ (x : ℝ) ^ 4 := by gcongr
  linarith [show (2 * B) ^ 4 = 16 * B ^ 4 by ring]

private lemma bound_n_lt_two_B2 {n yj yk yl D : ℕ} {B : ℝ} (hB : 0 < B) (hD_pos : 0 < D)
    (hn : D * n ^ 2 ≤ 4 * yj ^ 2 * yk * yl)
    (hyj : 3 * yj ^ 2 ≤ D) (hyk : 3 * yk ^ 2 ≤ D) (hyl : 3 * yl ^ 2 ≤ D)
    (hD_hi : (D : ℝ) < 2 * B ^ 4) :
    (n : ℝ) < 2 * B ^ 2 := by
  have h1 : 81 * (D * n ^ 2) ^ 2 ≤ 81 * (4 * yj ^ 2 * yk * yl) ^ 2 := by gcongr
  have h2 : (3 * yj ^ 2) ^ 2 * (3 * yk ^ 2) * (3 * yl ^ 2) ≤ D ^ 2 * D * D := by gcongr
  have h3 : D ^ 2 * (81 * n ^ 4) ≤ D ^ 2 * (16 * D ^ 2) := by
    linarith [show 81 * (D * n ^ 2) ^ 2 = D ^ 2 * (81 * n ^ 4) by ring,
      show 81 * (4 * yj ^ 2 * yk * yl) ^ 2 =
        16 * ((3 * yj ^ 2) ^ 2 * (3 * yk ^ 2) * (3 * yl ^ 2)) by ring,
      show 16 * (D ^ 2 * D * D) = D ^ 2 * (16 * D ^ 2) by ring]
  have hD2_pos : 0 < D ^ 2 := by positivity
  have h4 : 81 * n ^ 4 ≤ 16 * D ^ 2 := Nat.le_of_mul_le_mul_left h3 hD2_pos
  have h4R : 81 * (n : ℝ) ^ 4 ≤ 16 * (D : ℝ) ^ 2 := by
    have : ((81 * n ^ 4 : ℕ) : ℝ) ≤ ((16 * D ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr h4
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using this
  have hD2_hi : (D : ℝ) ^ 2 < (2 * B ^ 4) ^ 2 := by gcongr
  have hB8 : 0 < B ^ 8 := by positivity
  by_contra! hge
  have h5 : (2 * B ^ 2) ^ 4 ≤ (n : ℝ) ^ 4 := by gcongr
  linarith [show (2 * B ^ 4) ^ 2 = 4 * B ^ 8 by ring,
    show (2 * B ^ 2) ^ 4 = 16 * B ^ 8 by ring]

private lemma bound_div_lt_two {Z z : ℕ} {S : ℝ} (hS : 0 < S)
    (hZ : Z ≤ z) (hz : (z : ℝ) < 2 * S) :
    (Z : ℝ) / S < 2 := by
  have hZR : (Z : ℝ) ≤ (z : ℝ) := Nat.cast_le.mpr hZ
  have hlt : (Z : ℝ) < 2 * S := lt_of_le_of_lt hZR hz
  calc (Z : ℝ) / S < (2 * S) / S := by gcongr
    _ = 2 := by field_simp

private lemma bound_M_div_B3 {M q2 q3 q4 v : ℕ} {B : ℝ} (hB : 0 < B)
    (hM : M ≤ q2 * q3 * q4 + v ^ 3)
    (hq2 : (q2 : ℝ) < 2 * B) (hq3 : (q3 : ℝ) < 2 * B) (hq4 : (q4 : ℝ) < 2 * B)
    (hv : (v : ℝ) < 2 * B) :
    (M : ℝ) / B ^ 3 < 16 := by
  have hB3 : 0 < B ^ 3 := by positivity
  have hMR : (M : ℝ) ≤ (q2 : ℝ) * (q3 : ℝ) * (q4 : ℝ) + (v : ℝ) ^ 3 := by
    have : (M : ℝ) ≤ ((q2 * q3 * q4 + v ^ 3 : ℕ) : ℝ) := Nat.cast_le.mpr hM
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using this
  have hq2' := hq2.le
  have hq3' := hq3.le
  have hq4' := hq4.le
  have hv' := hv.le
  have hq_prod : (q2 : ℝ) * (q3 : ℝ) * (q4 : ℝ) ≤ (2 * B) * (2 * B) * (2 * B) := by gcongr
  have hv2 : (v : ℝ) ^ 2 ≤ (2 * B) ^ 2 := by gcongr
  have hv3 : (v : ℝ) ^ 3 < (2 * B) ^ 3 := by
    calc (v : ℝ) ^ 3 = (v : ℝ) ^ 2 * (v : ℝ) := by ring
      _ ≤ (2 * B) ^ 2 * (v : ℝ) := by gcongr
      _ < (2 * B) ^ 2 * (2 * B) := by gcongr
      _ = (2 * B) ^ 3 := by ring
  have hlt : (M : ℝ) < 16 * B ^ 3 := by
    linarith [show (2 * B) * (2 * B) * (2 * B) = 8 * B ^ 3 by ring,
      show (2 * B) ^ 3 = 8 * B ^ 3 by ring]
  calc (M : ℝ) / B ^ 3 < (16 * B ^ 3) / B ^ 3 := by gcongr
    _ = 16 := by field_simp

private lemma bound_VM_lt_32 {V M : ℕ} {B : ℝ} (hB : 0 < B)
    (hV : (V : ℝ) / B < 2) (hM : (M : ℝ) / B ^ 3 < 16) :
    ((V : ℝ) / B) * ((M : ℝ) / B ^ 3) < 32 := by
  have hM_nn : 0 ≤ (M : ℝ) / B ^ 3 := by positivity
  calc ((V : ℝ) / B) * ((M : ℝ) / B ^ 3)
      ≤ 2 * ((M : ℝ) / B ^ 3) := by have := hV.le; gcongr
    _ < 2 * 16 := by gcongr
    _ = 32 := by norm_num

private lemma norm_ineq_V_or_Q {X x Y2 y2 Y3 y3 Y4 y4 D : ℕ} {B : ℝ}
    (hB : 0 < B) (hD_lo : B ^ 4 ≤ (D : ℝ))
    (hX : X ≤ x) (hY2 : y2 < 2 * Y2) (hY3 : y3 < 2 * Y3) (hY4 : y4 < 2 * Y4)
    (hxD : D * x ^ 2 ≤ 4 * y2 * y3 * y4) :
    ((X : ℝ) / B) ^ 2 <
      32 * ((Y2 : ℝ) / B ^ 2) * ((Y3 : ℝ) / B ^ 2) * ((Y4 : ℝ) / B ^ 2) := by
  have hy_nat : y2 * y3 * y4 < 8 * Y2 * Y3 * Y4 := by
    have h12 := nat_mul_lt_mul hY2 hY3
    have h123 := nat_mul_lt_mul h12 hY4
    linarith [show (2 * Y2) * (2 * Y3) * (2 * Y4) = 8 * Y2 * Y3 * Y4 by ring]
  have hDX : D * X ^ 2 < 32 * Y2 * Y3 * Y4 :=
    calc D * X ^ 2 ≤ D * x ^ 2 := by gcongr
      _ ≤ 4 * y2 * y3 * y4 := hxD
      _ = 4 * (y2 * y3 * y4) := by ring
      _ < 4 * (8 * Y2 * Y3 * Y4) := Nat.mul_lt_mul_of_pos_left hy_nat (by decide : 0 < 4)
      _ = 32 * Y2 * Y3 * Y4 := by ring
  have hDX_R : (D : ℝ) * (X : ℝ) ^ 2 < 32 * (Y2 : ℝ) * (Y3 : ℝ) * (Y4 : ℝ) := by
    have : ((D * X ^ 2 : ℕ) : ℝ) < ((32 * Y2 * Y3 * Y4 : ℕ) : ℝ) := Nat.cast_lt.mpr hDX
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using this
  have hBX : B ^ 4 * (X : ℝ) ^ 2 ≤ (D : ℝ) * (X : ℝ) ^ 2 := by gcongr
  have hBX_lt : B ^ 4 * (X : ℝ) ^ 2 < 32 * (Y2 : ℝ) * (Y3 : ℝ) * (Y4 : ℝ) :=
    lt_of_le_of_lt hBX hDX_R
  have hB6 : 0 < B ^ 6 := by positivity
  calc ((X : ℝ) / B) ^ 2 = (B ^ 4 * (X : ℝ) ^ 2) / B ^ 6 := by field_simp
    _ < (32 * (Y2 : ℝ) * (Y3 : ℝ) * (Y4 : ℝ)) / B ^ 6 := by gcongr
    _ = 32 * ((Y2 : ℝ) / B ^ 2) * ((Y3 : ℝ) / B ^ 2) * ((Y4 : ℝ) / B ^ 2) := by field_simp

private lemma norm_ineq_Q {Q q Y y D : ℕ} {B : ℝ}
    (hB : 0 < B) (hD_lo : B ^ 4 ≤ (D : ℝ))
    (hQ : Q ≤ q) (hY : y < 2 * Y)
    (hqD : D * q ^ 2 ≤ 4 * y ^ 3) :
    ((Q : ℝ) / B) ^ 2 < 32 * ((Y : ℝ) / B ^ 2) ^ 3 := by
  have hqD' : D * q ^ 2 ≤ 4 * y * y * y :=
    le_trans hqD (le_of_eq (by ring))
  have h := norm_ineq_V_or_Q hB hD_lo hQ hY hY hY hqD'
  linarith [h, show 32 * ((Y : ℝ) / B ^ 2) * ((Y : ℝ) / B ^ 2) * ((Y : ℝ) / B ^ 2) =
    32 * ((Y : ℝ) / B ^ 2) ^ 3 by ring]

private lemma norm_ineq_H {Hj nj Yj yj Yk yk Yl yl D : ℕ} {B : ℝ}
    (hB : 0 < B) (hD_lo : B ^ 4 ≤ (D : ℝ))
    (hH : Hj ≤ nj) (hYj : yj < 2 * Yj) (hYk : yk < 2 * Yk) (hYl : yl < 2 * Yl)
    (hnD : D * nj ^ 2 ≤ 4 * yj ^ 2 * yk * yl) :
    ((Hj : ℝ) / B ^ 2) ^ 2 <
      64 * ((Yj : ℝ) / B ^ 2) ^ 2 * ((Yk : ℝ) / B ^ 2) * ((Yl : ℝ) / B ^ 2) := by
  have hy_nat : yj ^ 2 * yk * yl < 16 * Yj ^ 2 * Yk * Yl := by
    have hjj := nat_mul_lt_mul hYj hYj
    have hjjk := nat_mul_lt_mul hjj hYk
    have hjjkl := nat_mul_lt_mul hjjk hYl
    linarith [show yj * yj * yk * yl = yj ^ 2 * yk * yl by ring,
      show (2 * Yj) * (2 * Yj) * (2 * Yk) * (2 * Yl) = 16 * Yj ^ 2 * Yk * Yl by ring]
  have hDH : D * Hj ^ 2 < 64 * Yj ^ 2 * Yk * Yl :=
    calc D * Hj ^ 2 ≤ D * nj ^ 2 := by gcongr
      _ ≤ 4 * yj ^ 2 * yk * yl := hnD
      _ = 4 * (yj ^ 2 * yk * yl) := by ring
      _ < 4 * (16 * Yj ^ 2 * Yk * Yl) := Nat.mul_lt_mul_of_pos_left hy_nat (by decide : 0 < 4)
      _ = 64 * Yj ^ 2 * Yk * Yl := by ring
  have hDH_R : (D : ℝ) * (Hj : ℝ) ^ 2 < 64 * (Yj : ℝ) ^ 2 * (Yk : ℝ) * (Yl : ℝ) := by
    have : ((D * Hj ^ 2 : ℕ) : ℝ) < ((64 * Yj ^ 2 * Yk * Yl : ℕ) : ℝ) := Nat.cast_lt.mpr hDH
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using this
  have hBH : B ^ 4 * (Hj : ℝ) ^ 2 ≤ (D : ℝ) * (Hj : ℝ) ^ 2 := by gcongr
  have hBH_lt : B ^ 4 * (Hj : ℝ) ^ 2 < 64 * (Yj : ℝ) ^ 2 * (Yk : ℝ) * (Yl : ℝ) :=
    lt_of_le_of_lt hBH hDH_R
  have hB8 : 0 < B ^ 8 := by positivity
  calc ((Hj : ℝ) / B ^ 2) ^ 2 = (B ^ 4 * (Hj : ℝ) ^ 2) / B ^ 8 := by field_simp
    _ < (64 * (Yj : ℝ) ^ 2 * (Yk : ℝ) * (Yl : ℝ)) / B ^ 8 := by gcongr
    _ = 64 * ((Yj : ℝ) / B ^ 2) ^ 2 * ((Yk : ℝ) / B ^ 2) * ((Yl : ℝ) / B ^ 2) := by field_simp

private lemma norm_ineq_M {M Q2 q2 Q3 q3 Q4 q4 V v : ℕ} {B : ℝ} (hB : 0 < B)
    (hM : M ≤ q2 * q3 * q4 + v ^ 3)
    (hq2 : q2 < 2 * Q2) (hq3 : q3 < 2 * Q3) (hq4 : q4 < 2 * Q4) (hv : v < 2 * V) :
    (M : ℝ) / B ^ 3 <
      8 * ((Q2 : ℝ) / B) * ((Q3 : ℝ) / B) * ((Q4 : ℝ) / B) + 8 * ((V : ℝ) / B) ^ 3 := by
  have hq_nat : q2 * q3 * q4 < 8 * Q2 * Q3 * Q4 := by
    have h12 := nat_mul_lt_mul hq2 hq3
    have h123 := nat_mul_lt_mul h12 hq4
    linarith [show (2 * Q2) * (2 * Q3) * (2 * Q4) = 8 * Q2 * Q3 * Q4 by ring]
  have hv_nat : v ^ 3 < 8 * V ^ 3 := by
    have h1 := nat_pow_three_lt hv
    linarith [show (2 * V) ^ 3 = 8 * V ^ 3 by ring]
  have hM_nat : M < 8 * Q2 * Q3 * Q4 + 8 * V ^ 3 := by omega
  have hM_R : (M : ℝ) < 8 * (Q2 : ℝ) * (Q3 : ℝ) * (Q4 : ℝ) + 8 * (V : ℝ) ^ 3 := by
    have : (M : ℝ) < ((8 * Q2 * Q3 * Q4 + 8 * V ^ 3 : ℕ) : ℝ) := Nat.cast_lt.mpr hM_nat
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using this
  have hB3 : 0 < B ^ 3 := by positivity
  calc (M : ℝ) / B ^ 3
      < (8 * (Q2 : ℝ) * (Q3 : ℝ) * (Q4 : ℝ) + 8 * (V : ℝ) ^ 3) / B ^ 3 := by gcongr
    _ = 8 * ((Q2 : ℝ) / B) * ((Q3 : ℝ) / B) * ((Q4 : ℝ) / B) +
          8 * ((V : ℝ) / B) ^ 3 := by field_simp

private lemma quad_eq_dyad_nat {q nk nl v nj M1 : ℤ} {y : ℕ}
    {Q Hk Hl V Hj Y M : ℕ}
    (hquad : q * nk * nl - v * nj ^ 2 = (y : ℤ) * M1)
    (hQ : Q ≤ q.natAbs ∧ q.natAbs < 2 * Q)
    (hHk : Hk ≤ nk.natAbs ∧ nk.natAbs < 2 * Hk)
    (hHl : Hl ≤ nl.natAbs ∧ nl.natAbs < 2 * Hl)
    (hV : V ≤ v.natAbs ∧ v.natAbs < 2 * V)
    (hHj : Hj ≤ nj.natAbs ∧ nj.natAbs < 2 * Hj)
    (hY : Y ≤ y ∧ y < 2 * Y)
    (hM : M ≤ M1.natAbs ∧ M1.natAbs < 2 * M) :
    (q.natAbs * nk.natAbs * nl.natAbs < 8 * V * Hj ^ 2 + 4 * Y * M) ∧
    (Q * Hk * Hl < 8 * V * Hj ^ 2 + 4 * Y * M) ∧
    (V * Hj ^ 2 < 8 * Q * Hk * Hl + 4 * Y * M) ∧
    (Y * M < 8 * Q * Hk * Hl + 8 * V * Hj ^ 2) := by
  set X : ℤ := q * nk * nl
  set W : ℤ := v * nj ^ 2
  set Z : ℤ := (y : ℤ) * M1
  have hXZW : X - W = Z := hquad
  have htri : X.natAbs ≤ W.natAbs + Z.natAbs ∧
      W.natAbs ≤ X.natAbs + Z.natAbs ∧
      Z.natAbs ≤ X.natAbs + W.natAbs := by omega
  have hX_eq : X.natAbs = q.natAbs * nk.natAbs * nl.natAbs := by
    simp only [X, Int.natAbs_mul]
  have hW_eq : W.natAbs = v.natAbs * nj.natAbs ^ 2 := by
    simp only [W, Int.natAbs_mul, Int.natAbs_pow]
  have hZ_eq : Z.natAbs = y * M1.natAbs := by
    rw [Int.natAbs_mul]
    have hy_abs : (y : ℤ).natAbs = y := by omega
    rw [hy_abs]
  have hX_lo : Q * Hk * Hl ≤ X.natAbs := by
    rw [hX_eq]
    have := hQ.1; have := hHk.1; have := hHl.1; gcongr
  have hW_lo : V * Hj ^ 2 ≤ W.natAbs := by
    rw [hW_eq]
    have := hV.1; have := hHj.1; gcongr
  have hZ_lo : Y * M ≤ Z.natAbs := by
    rw [hZ_eq]
    have := hY.1; have := hM.1; gcongr
  have hX_hi : X.natAbs < 8 * Q * Hk * Hl := by
    rw [hX_eq]
    have h12 := nat_mul_lt_mul hQ.2 hHk.2
    have h123 := nat_mul_lt_mul h12 hHl.2
    linarith [show (2 * Q) * (2 * Hk) * (2 * Hl) = 8 * Q * Hk * Hl by ring]
  have hW_hi : W.natAbs < 8 * V * Hj ^ 2 := by
    rw [hW_eq]
    have hnj2 := nat_mul_lt_mul hHj.2 hHj.2
    have h123 := nat_mul_lt_mul hV.2 hnj2
    linarith [show v.natAbs * (nj.natAbs * nj.natAbs) = v.natAbs * nj.natAbs ^ 2 by ring,
      show (2 * V) * ((2 * Hj) * (2 * Hj)) = 8 * V * Hj ^ 2 by ring]
  have hZ_hi : Z.natAbs < 4 * Y * M := by
    rw [hZ_eq]
    have h12 := nat_mul_lt_mul hY.2 hM.2
    linarith [show (2 * Y) * (2 * M) = 4 * Y * M by ring]
  rw [← hX_eq]
  omega

private lemma bilin_norm_div_B5 {Q Hk Hl V Hj Y M : ℕ} {B : ℝ} (hB : 0 < B)
    (h1 : Q * Hk * Hl < 8 * V * Hj ^ 2 + 4 * Y * M)
    (h2 : V * Hj ^ 2 < 8 * Q * Hk * Hl + 4 * Y * M)
    (h3 : Y * M < 8 * Q * Hk * Hl + 8 * V * Hj ^ 2) :
    ((Q : ℝ) / B) * ((Hk : ℝ) / B ^ 2) * ((Hl : ℝ) / B ^ 2) <
      8 * ((V : ℝ) / B) * ((Hj : ℝ) / B ^ 2) ^ 2 +
        4 * ((Y : ℝ) / B ^ 2) * ((M : ℝ) / B ^ 3) ∧
    ((V : ℝ) / B) * ((Hj : ℝ) / B ^ 2) ^ 2 <
      8 * ((Q : ℝ) / B) * ((Hk : ℝ) / B ^ 2) * ((Hl : ℝ) / B ^ 2) +
        4 * ((Y : ℝ) / B ^ 2) * ((M : ℝ) / B ^ 3) ∧
    ((Y : ℝ) / B ^ 2) * ((M : ℝ) / B ^ 3) <
      8 * ((Q : ℝ) / B) * ((Hk : ℝ) / B ^ 2) * ((Hl : ℝ) / B ^ 2) +
        8 * ((V : ℝ) / B) * ((Hj : ℝ) / B ^ 2) ^ 2 := by
  have hB5 : 0 < B ^ 5 := by positivity
  have h1R : (Q : ℝ) * (Hk : ℝ) * (Hl : ℝ) <
      8 * (V : ℝ) * (Hj : ℝ) ^ 2 + 4 * (Y : ℝ) * (M : ℝ) := by
    have : ((Q * Hk * Hl : ℕ) : ℝ) < ((8 * V * Hj ^ 2 + 4 * Y * M : ℕ) : ℝ) :=
      Nat.cast_lt.mpr h1
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using this
  have h2R : (V : ℝ) * (Hj : ℝ) ^ 2 <
      8 * (Q : ℝ) * (Hk : ℝ) * (Hl : ℝ) + 4 * (Y : ℝ) * (M : ℝ) := by
    have : ((V * Hj ^ 2 : ℕ) : ℝ) < ((8 * Q * Hk * Hl + 4 * Y * M : ℕ) : ℝ) :=
      Nat.cast_lt.mpr h2
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using this
  have h3R : (Y : ℝ) * (M : ℝ) <
      8 * (Q : ℝ) * (Hk : ℝ) * (Hl : ℝ) + 8 * (V : ℝ) * (Hj : ℝ) ^ 2 := by
    have : ((Y * M : ℕ) : ℝ) < ((8 * Q * Hk * Hl + 8 * V * Hj ^ 2 : ℕ) : ℝ) :=
      Nat.cast_lt.mpr h3
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using this
  refine ⟨?_, ?_, ?_⟩
  · calc ((Q : ℝ) / B) * ((Hk : ℝ) / B ^ 2) * ((Hl : ℝ) / B ^ 2)
        = ((Q : ℝ) * (Hk : ℝ) * (Hl : ℝ)) / B ^ 5 := by field_simp
      _ < (8 * (V : ℝ) * (Hj : ℝ) ^ 2 + 4 * (Y : ℝ) * (M : ℝ)) / B ^ 5 := by gcongr
      _ = 8 * ((V : ℝ) / B) * ((Hj : ℝ) / B ^ 2) ^ 2 +
            4 * ((Y : ℝ) / B ^ 2) * ((M : ℝ) / B ^ 3) := by field_simp
  · calc ((V : ℝ) / B) * ((Hj : ℝ) / B ^ 2) ^ 2
        = ((V : ℝ) * (Hj : ℝ) ^ 2) / B ^ 5 := by field_simp
      _ < (8 * (Q : ℝ) * (Hk : ℝ) * (Hl : ℝ) + 4 * (Y : ℝ) * (M : ℝ)) / B ^ 5 := by gcongr
      _ = 8 * ((Q : ℝ) / B) * ((Hk : ℝ) / B ^ 2) * ((Hl : ℝ) / B ^ 2) +
            4 * ((Y : ℝ) / B ^ 2) * ((M : ℝ) / B ^ 3) := by field_simp
  · calc ((Y : ℝ) / B ^ 2) * ((M : ℝ) / B ^ 3)
        = ((Y : ℝ) * (M : ℝ)) / B ^ 5 := by field_simp
      _ < (8 * (Q : ℝ) * (Hk : ℝ) * (Hl : ℝ) + 8 * (V : ℝ) * (Hj : ℝ) ^ 2) / B ^ 5 := by gcongr
      _ = 8 * ((Q : ℝ) / B) * ((Hk : ℝ) / B ^ 2) * ((Hl : ℝ) / B ^ 2) +
            8 * ((V : ℝ) / B) * ((Hj : ℝ) / B ^ 2) ^ 2 := by field_simp

private lemma bound_n4_div {q Q nk Hk n4 V Hj Y M : ℕ}
    (hQ_pos : 0 < Q) (hHk_pos : 0 < Hk)
    (hQ : Q ≤ q) (hHk : Hk ≤ nk)
    (hlt : q * nk * n4 < 8 * V * Hj ^ 2 + 4 * Y * M) :
    (n4 : ℝ) <
      (8 * (V : ℝ) * (Hj : ℝ) ^ 2 + 4 * (Y : ℝ) * (M : ℝ)) / ((Q : ℝ) * (Hk : ℝ)) := by
  have hQR : 0 < (Q : ℝ) := Nat.cast_pos.mpr hQ_pos
  have hHkR : 0 < (Hk : ℝ) := Nat.cast_pos.mpr hHk_pos
  have hlo : Q * Hk * n4 ≤ q * nk * n4 := by gcongr
  have hlt' : Q * Hk * n4 < 8 * V * Hj ^ 2 + 4 * Y * M := lt_of_le_of_lt hlo hlt
  have hltR : (Q : ℝ) * (Hk : ℝ) * (n4 : ℝ) <
      8 * (V : ℝ) * (Hj : ℝ) ^ 2 + 4 * (Y : ℝ) * (M : ℝ) := by
    have : ((Q * Hk * n4 : ℕ) : ℝ) < ((8 * V * Hj ^ 2 + 4 * Y * M : ℕ) : ℝ) :=
      Nat.cast_lt.mpr hlt'
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using this
  calc (n4 : ℝ)
      = ((Q : ℝ) * (Hk : ℝ) * (n4 : ℝ)) / ((Q : ℝ) * (Hk : ℝ)) := by field_simp
    _ < (8 * (V : ℝ) * (Hj : ℝ) ^ 2 + 4 * (Y : ℝ) * (M : ℝ)) /
          ((Q : ℝ) * (Hk : ℝ)) := by gcongr

theorem datum_dyadic_norm_ineq {B : ℝ} {p : Rank2Pair} (d : Rank2Datum p) {b : BoxR2}
    (hB : 2 ≤ B) (hnd : d.IsNondeg) (hD_lo : B ^ 4 ≤ (p.D : ℝ)) (hD_hi : (p.D : ℝ) < 2 * B ^ 4)
    (hb : d.toBoxR2 = b) :
    ((b.Y1 ≤ d.y1 ∧ d.y1 < 2 * b.Y1) ∧
      (∀ j : Fin 3, b.YF j ≤ d.yF j ∧ d.yF j < 2 * b.YF j) ∧
      ((b.V : ℤ) ≤ d.v1 ∧ d.v1 < 2 * (b.V : ℤ)) ∧
      (∀ j : Fin 3, b.Q'F j ≤ (d.qF j).natAbs ∧ (d.qF j).natAbs < 2 * b.Q'F j) ∧
      (b.M ≤ d.M1.natAbs ∧ d.M1.natAbs < 2 * b.M) ∧
      (∀ j : Fin 3, b.HF j ≤ (d.nF j).natAbs ∧ (d.nF j).natAbs < 2 * b.HF j)) ∧
    ((∀ j : Fin 3, (b.YF j : ℝ) / B ^ 2 ≤ (b.Y1 : ℝ) / B ^ 2) ∧
      (b.Y1 : ℝ) / B ^ 2 < 1 ∧
      (b.V : ℝ) / B < 2 ∧
      (∀ j : Fin 3, (b.Q'F j : ℝ) / B < 2) ∧
      (∀ j : Fin 3, (b.HF j : ℝ) / B ^ 2 < 2) ∧
      (b.M : ℝ) / B ^ 3 < 16 ∧
      ((b.V : ℝ) / B) * ((b.M : ℝ) / B ^ 3) < 32) ∧
    (∀ (j k l : Fin 3), j ≠ k → j ≠ l → k ≠ l →
      ((b.V : ℝ) / B) ^ 2 <
        32 * ((b.Y2 : ℝ) / B ^ 2) * ((b.Y3 : ℝ) / B ^ 2) * ((b.Y4 : ℝ) / B ^ 2) ∧
      ((b.Q'F j : ℝ) / B) ^ 2 < 32 * ((b.YF j : ℝ) / B ^ 2) ^ 3 ∧
      ((b.HF j : ℝ) / B ^ 2) ^ 2 <
        64 * ((b.YF j : ℝ) / B ^ 2) ^ 2 * ((b.YF k : ℝ) / B ^ 2) * ((b.YF l : ℝ) / B ^ 2) ∧
      (b.M : ℝ) / B ^ 3 <
        8 * ((b.Q2' : ℝ) / B) * ((b.Q3' : ℝ) / B) * ((b.Q4' : ℝ) / B) +
          8 * ((b.V : ℝ) / B) ^ 3 ∧
      ((b.Q'F j : ℝ) / B) * ((b.HF k : ℝ) / B ^ 2) * ((b.HF l : ℝ) / B ^ 2) <
        8 * ((b.V : ℝ) / B) * ((b.HF j : ℝ) / B ^ 2) ^ 2 +
          4 * ((b.YF j : ℝ) / B ^ 2) * ((b.M : ℝ) / B ^ 3) ∧
      ((b.V : ℝ) / B) * ((b.HF j : ℝ) / B ^ 2) ^ 2 <
        8 * ((b.Q'F j : ℝ) / B) * ((b.HF k : ℝ) / B ^ 2) * ((b.HF l : ℝ) / B ^ 2) +
          4 * ((b.YF j : ℝ) / B ^ 2) * ((b.M : ℝ) / B ^ 3) ∧
      ((b.YF j : ℝ) / B ^ 2) * ((b.M : ℝ) / B ^ 3) <
        8 * ((b.Q'F j : ℝ) / B) * ((b.HF k : ℝ) / B ^ 2) * ((b.HF l : ℝ) / B ^ 2) +
          8 * ((b.V : ℝ) / B) * ((b.HF j : ℝ) / B ^ 2) ^ 2) ∧
    (d.n3.natAbs ≤ d.n2.natAbs → d.n4.natAbs ≤ d.n3.natAbs →
      b.H3 ≤ b.H2 ∧ b.H4 ≤ b.H3 ∧ 1 ≤ d.n4.natAbs ∧ (d.n4.natAbs : ℝ) < b.H4eff) := by
  rcases (d.toBoxR2_eq_iff b).mp hb with
    ⟨hmY1, hmY2, hmY3, hmY4, hmV, hmQ2, hmQ3, hmQ4, hmM, hmH2, hmH3, hmH4⟩
  rcases hnd with ⟨hv1_ge, hM1_ne, hn_prod_ne⟩
  have hn2_ne : d.n2 ≠ 0 := fun h => hn_prod_ne (by rw [h]; ring)
  have hn3_ne : d.n3 ≠ 0 := fun h => hn_prod_ne (by rw [h]; ring)
  have hn4_ne : d.n4 ≠ 0 := fun h => hn_prod_ne (by rw [h]; ring)
  have hB_pos : 0 < B := by linarith
  have hB2_pos : 0 < B ^ 2 := by positivity
  have hD_pos : 0 < p.D := by have := p.hD_gt; omega
  -- Part (1): Dyadic interval bounds
  have hY1_dyad : b.Y1 ≤ d.y1 ∧ d.y1 < 2 * b.Y1 :=
    dyadExp_pow_bounds (by have := d.hy1_gt; omega) hmY1
  have hY2_dyad : b.Y2 ≤ d.y2 ∧ d.y2 < 2 * b.Y2 :=
    dyadExp_pow_bounds (by have := d.hy2_gt; omega) hmY2
  have hY3_dyad : b.Y3 ≤ d.y3 ∧ d.y3 < 2 * b.Y3 :=
    dyadExp_pow_bounds (by have := d.hy3_gt; omega) hmY3
  have hY4_dyad : b.Y4 ≤ d.y4 ∧ d.y4 < 2 * b.Y4 :=
    dyadExp_pow_bounds (by have := d.hy4_gt; omega) hmY4
  have hYF_dyad : ∀ j : Fin 3, b.YF j ≤ d.yF j ∧ d.yF j < 2 * b.YF j :=
    fin3_forall hY2_dyad hY3_dyad hY4_dyad
  have hV_nat : b.V ≤ d.v1.natAbs ∧ d.v1.natAbs < 2 * b.V :=
    dyadExp_pow_bounds (by omega) hmV
  have hV_dyad : (b.V : ℤ) ≤ d.v1 ∧ d.v1 < 2 * (b.V : ℤ) := by omega
  have hQ2_dyad : b.Q2' ≤ d.q2.natAbs ∧ d.q2.natAbs < 2 * b.Q2' :=
    dyadExp_pow_bounds (Int.natAbs_ne_zero.mpr (datum_q_ne_zero_and_gcd d 0).1) hmQ2
  have hQ3_dyad : b.Q3' ≤ d.q3.natAbs ∧ d.q3.natAbs < 2 * b.Q3' :=
    dyadExp_pow_bounds (Int.natAbs_ne_zero.mpr (datum_q_ne_zero_and_gcd d 1).1) hmQ3
  have hQ4_dyad : b.Q4' ≤ d.q4.natAbs ∧ d.q4.natAbs < 2 * b.Q4' :=
    dyadExp_pow_bounds (Int.natAbs_ne_zero.mpr (datum_q_ne_zero_and_gcd d 2).1) hmQ4
  have hQ_dyad : ∀ j : Fin 3, b.Q'F j ≤ (d.qF j).natAbs ∧ (d.qF j).natAbs < 2 * b.Q'F j :=
    fin3_forall hQ2_dyad hQ3_dyad hQ4_dyad
  have hM_dyad : b.M ≤ d.M1.natAbs ∧ d.M1.natAbs < 2 * b.M :=
    dyadExp_pow_bounds (Int.natAbs_ne_zero.mpr hM1_ne) hmM
  have hH2_dyad : b.H2 ≤ d.n2.natAbs ∧ d.n2.natAbs < 2 * b.H2 :=
    dyadExp_pow_bounds (Int.natAbs_ne_zero.mpr hn2_ne) hmH2
  have hH3_dyad : b.H3 ≤ d.n3.natAbs ∧ d.n3.natAbs < 2 * b.H3 :=
    dyadExp_pow_bounds (Int.natAbs_ne_zero.mpr hn3_ne) hmH3
  have hH4_dyad : b.H4 ≤ d.n4.natAbs ∧ d.n4.natAbs < 2 * b.H4 :=
    dyadExp_pow_bounds (Int.natAbs_ne_zero.mpr hn4_ne) hmH4
  have hHF_dyad : ∀ j : Fin 3, b.HF j ≤ (d.nF j).natAbs ∧ (d.nF j).natAbs < 2 * b.HF j :=
    fin3_forall hH2_dyad hH3_dyad hH4_dyad
  -- Norm inequalities from Lemma 3.2
  rcases (datum_syzygy_and_norms d).2.1 with ⟨⟨hu1, _, _, _⟩, ⟨hw2, hw3, hw4⟩, ⟨hr2, hr3, hr4⟩⟩
  have hv_D : p.D * d.v1.natAbs ^ 2 ≤ 4 * d.y2 * d.y3 * d.y4 :=
    nat_mul_sq_le_of_int_norm
      (by simp only [Nat.cast_mul, Nat.cast_ofNat]; exact hu1)
  have hq2_D : p.D * d.q2.natAbs ^ 2 ≤ 4 * d.y2 ^ 3 :=
    nat_mul_sq_le_of_int_norm
      (by simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; exact hw2)
  have hq3_D : p.D * d.q3.natAbs ^ 2 ≤ 4 * d.y3 ^ 3 :=
    nat_mul_sq_le_of_int_norm
      (by simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; exact hw3)
  have hq4_D : p.D * d.q4.natAbs ^ 2 ≤ 4 * d.y4 ^ 3 :=
    nat_mul_sq_le_of_int_norm
      (by simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; exact hw4)
  have hq_D : ∀ j : Fin 3, p.D * (d.qF j).natAbs ^ 2 ≤ 4 * d.yF j ^ 3 :=
    fin3_forall hq2_D hq3_D hq4_D
  have hn2_D : p.D * d.n2.natAbs ^ 2 ≤ 4 * d.y2 ^ 2 * d.y3 * d.y4 :=
    nat_mul_sq_le_of_int_norm
      (by simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; exact hr2)
  have hn3_D : p.D * d.n3.natAbs ^ 2 ≤ 4 * d.y3 ^ 2 * d.y2 * d.y4 :=
    nat_mul_sq_le_of_int_norm
      (by simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; exact hr3)
  have hn4_D : p.D * d.n4.natAbs ^ 2 ≤ 4 * d.y4 ^ 2 * d.y2 * d.y3 :=
    nat_mul_sq_le_of_int_norm
      (by simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; exact hr4)
  have hn_D_prod : ∀ j : Fin 3,
      p.D * (d.nF j).natAbs ^ 2 ≤ 4 * d.yF j * (d.y2 * d.y3 * d.y4) :=
    fin3_forall
      (le_trans hn2_D (le_of_eq (by rw [Rank2Datum.yF_zero]; ring)))
      (le_trans hn3_D (le_of_eq (by rw [Rank2Datum.yF_one]; ring)))
      (le_trans hn4_D (le_of_eq (by rw [Rank2Datum.yF_two]; ring)))
  have hn_D : ∀ (j k l : Fin 3), j ≠ k → j ≠ l → k ≠ l →
      p.D * (d.nF j).natAbs ^ 2 ≤ 4 * d.yF j ^ 2 * d.yF k * d.yF l := by
    intro j k l hjk hjl hkl
    have hperm : d.yF j * d.yF k * d.yF l = d.y2 * d.y3 * d.y4 :=
      fin3_perm_prod d.yF hjk hjl hkl
    calc p.D * (d.nF j).natAbs ^ 2
        ≤ 4 * d.yF j * (d.y2 * d.y3 * d.y4) := hn_D_prod j
      _ = 4 * d.yF j * (d.yF j * d.yF k * d.yF l) := by rw [← hperm]
      _ = 4 * d.yF j ^ 2 * d.yF k * d.yF l := by ring
  -- Part (2): Upper bounds on normalized ratios
  have hYF_le_Y1 : ∀ j : Fin 3, (b.YF j : ℝ) / B ^ 2 ≤ (b.Y1 : ℝ) / B ^ 2 :=
    fin3_forall
      (bound_YF_le_Y1 (dyadExp_pow_mono d.hy2_le_y1 hmY2 hmY1))
      (bound_YF_le_Y1 (dyadExp_pow_mono d.hy3_le_y1 hmY3 hmY1))
      (bound_YF_le_Y1 (dyadExp_pow_mono d.hy4_le_y1 hmY4 hmY1))
  have hY1_lt_1 : (b.Y1 : ℝ) / B ^ 2 < 1 :=
    bound_Y_div_B2 hB_pos hY1_dyad.1 d.hy1_sq hD_hi
  have hv1_lt_2B : (d.v1.natAbs : ℝ) < 2 * B :=
    bound_coord_lt_two_B hB_pos hD_pos hv_D d.hy2_sq d.hy3_sq d.hy4_sq hD_hi
  have hV_lt_2 : (b.V : ℝ) / B < 2 :=
    bound_div_lt_two hB_pos hV_nat.1 hv1_lt_2B
  have hq2_lt_2B : (d.q2.natAbs : ℝ) < 2 * B :=
    bound_coord_lt_two_B hB_pos hD_pos
      (le_trans hq2_D (le_of_eq (by ring))) d.hy2_sq d.hy2_sq d.hy2_sq hD_hi
  have hq3_lt_2B : (d.q3.natAbs : ℝ) < 2 * B :=
    bound_coord_lt_two_B hB_pos hD_pos
      (le_trans hq3_D (le_of_eq (by ring))) d.hy3_sq d.hy3_sq d.hy3_sq hD_hi
  have hq4_lt_2B : (d.q4.natAbs : ℝ) < 2 * B :=
    bound_coord_lt_two_B hB_pos hD_pos
      (le_trans hq4_D (le_of_eq (by ring))) d.hy4_sq d.hy4_sq d.hy4_sq hD_hi
  have hQ_lt_2 : ∀ j : Fin 3, (b.Q'F j : ℝ) / B < 2 :=
    fin3_forall
      (bound_div_lt_two hB_pos hQ2_dyad.1 hq2_lt_2B)
      (bound_div_lt_two hB_pos hQ3_dyad.1 hq3_lt_2B)
      (bound_div_lt_two hB_pos hQ4_dyad.1 hq4_lt_2B)
  have hn2_lt_2B2 : (d.n2.natAbs : ℝ) < 2 * B ^ 2 :=
    bound_n_lt_two_B2 hB_pos hD_pos hn2_D d.hy2_sq d.hy3_sq d.hy4_sq hD_hi
  have hn3_lt_2B2 : (d.n3.natAbs : ℝ) < 2 * B ^ 2 :=
    bound_n_lt_two_B2 hB_pos hD_pos hn3_D d.hy3_sq d.hy2_sq d.hy4_sq hD_hi
  have hn4_lt_2B2 : (d.n4.natAbs : ℝ) < 2 * B ^ 2 :=
    bound_n_lt_two_B2 hB_pos hD_pos hn4_D d.hy4_sq d.hy2_sq d.hy3_sq hD_hi
  have hH_lt_2 : ∀ j : Fin 3, (b.HF j : ℝ) / B ^ 2 < 2 :=
    fin3_forall
      (bound_div_lt_two hB2_pos hH2_dyad.1 hn2_lt_2B2)
      (bound_div_lt_two hB2_pos hH3_dyad.1 hn3_lt_2B2)
      (bound_div_lt_two hB2_pos hH4_dyad.1 hn4_lt_2B2)
  have hM1_tri : b.M ≤ d.q2.natAbs * d.q3.natAbs * d.q4.natAbs + d.v1.natAbs ^ 3 :=
    m1_tri_nat hM_dyad.1
  have hM_lt_16 : (b.M : ℝ) / B ^ 3 < 16 :=
    bound_M_div_B3 hB_pos hM1_tri hq2_lt_2B hq3_lt_2B hq4_lt_2B hv1_lt_2B
  have hVM_lt_32 : ((b.V : ℝ) / B) * ((b.M : ℝ) / B ^ 3) < 32 :=
    bound_VM_lt_32 hB_pos hV_lt_2 hM_lt_16
  -- Part (3): Equation (6.4)
  have h_bilin : ∀ (j k l : Fin 3), j ≠ k → j ≠ l → k ≠ l →
      ((d.qF j).natAbs * (d.nF k).natAbs * (d.nF l).natAbs <
        8 * b.V * b.HF j ^ 2 + 4 * b.YF j * b.M) ∧
      (b.Q'F j * b.HF k * b.HF l < 8 * b.V * b.HF j ^ 2 + 4 * b.YF j * b.M) ∧
      (b.V * b.HF j ^ 2 < 8 * b.Q'F j * b.HF k * b.HF l + 4 * b.YF j * b.M) ∧
      (b.YF j * b.M < 8 * b.Q'F j * b.HF k * b.HF l + 8 * b.V * b.HF j ^ 2) :=
    fun j k l hjk hjl hkl =>
      quad_eq_dyad_nat (datum_norm_and_quad_eq d j k l hjk hjl hkl).2
        (hQ_dyad j) (hHF_dyad k) (hHF_dyad l) hV_nat (hHF_dyad j) (hYF_dyad j) hM_dyad
  have hPart3_1 : ((b.V : ℝ) / B) ^ 2 <
      32 * ((b.Y2 : ℝ) / B ^ 2) * ((b.Y3 : ℝ) / B ^ 2) * ((b.Y4 : ℝ) / B ^ 2) :=
    norm_ineq_V_or_Q hB_pos hD_lo hV_nat.1 hY2_dyad.2 hY3_dyad.2 hY4_dyad.2 hv_D
  have hPart3_4 : (b.M : ℝ) / B ^ 3 <
      8 * ((b.Q2' : ℝ) / B) * ((b.Q3' : ℝ) / B) * ((b.Q4' : ℝ) / B) +
        8 * ((b.V : ℝ) / B) ^ 3 :=
    norm_ineq_M hB_pos hM1_tri hQ2_dyad.2 hQ3_dyad.2 hQ4_dyad.2 hV_nat.2
  have hPart3 : ∀ (j k l : Fin 3), j ≠ k → j ≠ l → k ≠ l →
      ((b.V : ℝ) / B) ^ 2 <
        32 * ((b.Y2 : ℝ) / B ^ 2) * ((b.Y3 : ℝ) / B ^ 2) * ((b.Y4 : ℝ) / B ^ 2) ∧
      ((b.Q'F j : ℝ) / B) ^ 2 < 32 * ((b.YF j : ℝ) / B ^ 2) ^ 3 ∧
      ((b.HF j : ℝ) / B ^ 2) ^ 2 <
        64 * ((b.YF j : ℝ) / B ^ 2) ^ 2 * ((b.YF k : ℝ) / B ^ 2) * ((b.YF l : ℝ) / B ^ 2) ∧
      (b.M : ℝ) / B ^ 3 <
        8 * ((b.Q2' : ℝ) / B) * ((b.Q3' : ℝ) / B) * ((b.Q4' : ℝ) / B) +
          8 * ((b.V : ℝ) / B) ^ 3 ∧
      ((b.Q'F j : ℝ) / B) * ((b.HF k : ℝ) / B ^ 2) * ((b.HF l : ℝ) / B ^ 2) <
        8 * ((b.V : ℝ) / B) * ((b.HF j : ℝ) / B ^ 2) ^ 2 +
          4 * ((b.YF j : ℝ) / B ^ 2) * ((b.M : ℝ) / B ^ 3) ∧
      ((b.V : ℝ) / B) * ((b.HF j : ℝ) / B ^ 2) ^ 2 <
        8 * ((b.Q'F j : ℝ) / B) * ((b.HF k : ℝ) / B ^ 2) * ((b.HF l : ℝ) / B ^ 2) +
          4 * ((b.YF j : ℝ) / B ^ 2) * ((b.M : ℝ) / B ^ 3) ∧
      ((b.YF j : ℝ) / B ^ 2) * ((b.M : ℝ) / B ^ 3) <
        8 * ((b.Q'F j : ℝ) / B) * ((b.HF k : ℝ) / B ^ 2) * ((b.HF l : ℝ) / B ^ 2) +
          8 * ((b.V : ℝ) / B) * ((b.HF j : ℝ) / B ^ 2) ^ 2 := by
    intro j k l hjk hjl hkl
    rcases h_bilin j k l hjk hjl hkl with ⟨_, hb1, hb2, hb3⟩
    rcases bilin_norm_div_B5 hB_pos hb1 hb2 hb3 with ⟨h3_5, h3_6, h3_7⟩
    exact ⟨hPart3_1,
      norm_ineq_Q hB_pos hD_lo (hQ_dyad j).1 (hYF_dyad j).2 (hq_D j),
      norm_ineq_H hB_pos hD_lo (hHF_dyad j).1 (hYF_dyad j).2 (hYF_dyad k).2 (hYF_dyad l).2
        (hn_D j k l hjk hjl hkl),
      hPart3_4, h3_5, h3_6, h3_7⟩
  -- Part (4): Ordering of H_j and effective H_4 bound
  have hPart4 : d.n3.natAbs ≤ d.n2.natAbs → d.n4.natAbs ≤ d.n3.natAbs →
      b.H3 ≤ b.H2 ∧ b.H4 ≤ b.H3 ∧ 1 ≤ d.n4.natAbs ∧ (d.n4.natAbs : ℝ) < b.H4eff := by
    intro hn32 hn43
    have hH32 : b.H3 ≤ b.H2 := dyadExp_pow_mono hn32 hmH3 hmH2
    have hH43 : b.H4 ≤ b.H3 := dyadExp_pow_mono hn43 hmH4 hmH3
    have hn4_ge1 : 1 ≤ d.n4.natAbs :=
      Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hn4_ne)
    have heff1 : (d.n4.natAbs : ℝ) < 2 * (b.H3 : ℝ) := by
      have : (d.n4.natAbs : ℝ) < ((2 * b.H3 : ℕ) : ℝ) :=
        Nat.cast_lt.mpr (lt_of_le_of_lt hn43 hH3_dyad.2)
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using this
    have heff2 := bound_n4_div (by positivity : 0 < 2 ^ b.mQ2') (by positivity : 0 < 2 ^ b.mH3)
      hQ2_dyad.1 hH3_dyad.1 (h_bilin 0 1 2 (by decide) (by decide) (by decide)).1
    have heff3 := bound_n4_div (by positivity : 0 < 2 ^ b.mQ3') (by positivity : 0 < 2 ^ b.mH2)
      hQ3_dyad.1 hH2_dyad.1 (h_bilin 1 0 2 (by decide) (by decide) (by decide)).1
    refine ⟨hH32, hH43, hn4_ge1, ?_⟩
    rw [BoxR1.H4eff, lt_min_iff, lt_min_iff]
    exact ⟨heff1, heff2, heff3⟩
  exact ⟨⟨hY1_dyad, hYF_dyad, hV_dyad, hQ_dyad, hM_dyad, hHF_dyad⟩,
    ⟨hYF_le_Y1, hY1_lt_1, hV_lt_2, hQ_lt_2, hH_lt_2, hM_lt_16, hVM_lt_32⟩,
    hPart3, hPart4⟩

end Cl3SecondMoment
end
