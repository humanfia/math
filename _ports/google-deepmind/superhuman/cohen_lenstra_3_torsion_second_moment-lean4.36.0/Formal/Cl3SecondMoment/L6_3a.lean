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
import Formal.Cl3SecondMoment.D_arith_funcs

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma median3_eq_mid {α : Type*} [LinearOrder α] {x y z : α}
    (hxy : x ≤ y) (hyz : y ≤ z) : median3 x y z = y := by
  unfold median3
  rw [min_eq_left hxy, max_eq_right hxy, min_eq_left hyz, max_eq_right hxy]

private lemma median3_eq_mid_rev {α : Type*} [LinearOrder α] {x y z : α}
    (hzy : z ≤ y) (hyx : y ≤ x) : median3 x y z = y := by
  unfold median3
  rw [min_eq_right hyx, max_eq_left hyx, min_eq_right (le_trans hzy hyx), max_eq_left hzy]

private lemma median3_swap12 {α : Type*} [LinearOrder α] (x y z : α) :
    median3 x y z = median3 y x z := by
  unfold median3
  rw [min_comm x y, max_comm x y]

private lemma median3_swap23 {α : Type*} [LinearOrder α] (x y z : α) :
    median3 x y z = median3 x z y := by
  rcases le_total x y with hxy | hyx <;>
  rcases le_total y z with hyz | hzy <;>
  rcases le_total x z with hxz | hzx <;>
  unfold median3 <;>
  simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, *]
  · exact le_antisymm (le_trans hyz hzx) hxy
  · exact le_antisymm hxz (le_trans hzy hyx)

private lemma boxWMid_swap23 (Y2 Y3 Y4 H2 H3 H4 : ℝ) :
    boxWMid Y2 Y3 Y4 H2 H3 H4 = boxWMid Y3 Y2 Y4 H3 H2 H4 :=
  median3_swap12 _ _ _

private lemma boxWMid_swap34 (Y2 Y3 Y4 H2 H3 H4 : ℝ) :
    boxWMid Y2 Y3 Y4 H2 H3 H4 = boxWMid Y2 Y4 Y3 H2 H4 H3 :=
  median3_swap23 _ _ _

private lemma boxDeltaMid_swap23 (Y2 Y3 Y4 V M H2 H3 H4 : ℝ) :
    boxDeltaMid Y2 Y3 Y4 V M H2 H3 H4 = boxDeltaMid Y3 Y2 Y4 V M H3 H2 H4 :=
  median3_swap12 _ _ _

private lemma boxDeltaMid_swap34 (Y2 Y3 Y4 V M H2 H3 H4 : ℝ) :
    boxDeltaMid Y2 Y3 Y4 V M H2 H3 H4 = boxDeltaMid Y2 Y4 Y3 V M H2 H4 H3 :=
  median3_swap23 _ _ _

private lemma boxDmid_swap23 (Y2 Y3 Y4 V M H2 H3 H4 : ℝ) :
    boxDmid Y2 Y3 Y4 V M H2 H3 H4 = boxDmid Y3 Y2 Y4 V M H3 H2 H4 := by
  simp only [boxDmid, boxDeltaMid_swap23]

private lemma boxDmid_swap34 (Y2 Y3 Y4 V M H2 H3 H4 : ℝ) :
    boxDmid Y2 Y3 Y4 V M H2 H3 H4 = boxDmid Y2 Y4 Y3 V M H2 H4 H3 := by
  simp only [boxDmid, boxDeltaMid_swap34]

private lemma boxW_le_of_boxDelta_le {Ya Yb V M Ha Hb : ℝ}
    (hYa : 0 < Ya) (hYb : 0 < Yb) (hV : 0 < V) (hM : 0 < M)
    (hHa : 0 < Ha) (hHb : 0 < Hb)
    (h : boxDelta Ya V M Ha ≤ boxDelta Yb V M Hb) :
    boxW Yb Hb ≤ boxW Ya Ha := by
  unfold boxDelta at h
  unfold boxW
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at h
  have hsq : Hb ^ 2 * Ya ≤ Ha ^ 2 * Yb := by
    have h1 : (M * V) * (Hb ^ 2 * Ya) ≤ (M * V) * (Ha ^ 2 * Yb) := by nlinarith
    exact le_of_mul_le_mul_left h1 (by positivity)
  have hpow : (Hb / Real.sqrt Yb) ^ 2 ≤ (Ha / Real.sqrt Ya) ^ 2 := by
    rw [div_pow, div_pow, Real.sq_sqrt hYb.le, Real.sq_sqrt hYa.le,
      div_le_div_iff₀ hYb hYa]
    exact hsq
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow

private lemma mul_sq_le_of_le_boxDelta {Y V M H B k : ℝ}
    (hV : 0 < V) (hM : 0 < M) (hH : 0 < H) (hk : 0 < k)
    (hYB : Y ≤ B ^ 2) (hδ : 1 / k ≤ boxDelta Y V M H) :
    V * H ^ 2 ≤ k * B ^ 2 * M := by
  unfold boxDelta at hδ
  rw [div_le_div_iff₀ hk (by positivity)] at hδ
  calc V * H ^ 2 = 1 * (V * H ^ 2) := by ring
    _ ≤ Y * M * k := hδ
    _ = k * (Y * M) := by ring
    _ ≤ k * (B ^ 2 * M) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hYB hM.le) hk.le
    _ = k * B ^ 2 * M := by ring

private lemma le_mul_rpow_neg_of_pow_mul_le {x y Δ : ℝ} {n : ℕ} {e : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hΔ : 1 ≤ Δ) (hn : n ≠ 0)
    (he : (-1 : ℝ) ≤ (n : ℝ) * e)
    (h : x ^ n * Δ ≤ y ^ n) :
    x ≤ y * Δ ^ e := by
  have hΔ_pos : 0 < Δ := by linarith
  have hΔe_nonneg : 0 ≤ Δ ^ e := Real.rpow_nonneg hΔ_pos.le e
  apply le_of_pow_le_pow_left₀ hn (mul_nonneg hy hΔe_nonneg)
  have h1 : x ^ n ≤ y ^ n * Δ⁻¹ := (le_mul_inv_iff₀ hΔ_pos).2 h
  have h2 : Δ⁻¹ ≤ Δ ^ ((n : ℝ) * e) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hΔ he
  have h3 : (y * Δ ^ e) ^ n = y ^ n * Δ ^ ((n : ℝ) * e) := by
    rw [mul_pow, ← Real.rpow_natCast (Δ ^ e) n, ← Real.rpow_mul hΔ_pos.le, mul_comm e (n : ℝ)]
  rw [h3]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (pow_nonneg hy n))

private structure BoxData where
  B : ℝ
  Y1 : ℝ
  Y2 : ℝ
  Y3 : ℝ
  Y4 : ℝ
  V : ℝ
  Q2' : ℝ
  Q3' : ℝ
  Q4' : ℝ
  M : ℝ
  H2 : ℝ
  H3 : ℝ
  H4 : ℝ
  hB : 0 < B
  hY1 : 0 < Y1
  hY2 : 0 < Y2
  hY3 : 0 < Y3
  hY4 : 0 < Y4
  hV : 0 < V
  hQ2' : 0 < Q2'
  hQ3' : 0 < Q3'
  hQ4' : 0 < Q4'
  hM : 0 < M
  hH2 : 0 < H2
  hH3 : 0 < H3
  hH4 : 0 < H4
  hY21 : Y2 ≤ Y1
  hY31 : Y3 ≤ Y1
  hY41 : Y4 ≤ Y1
  hY1B : Y1 < B ^ 2
  hVB : V < 2 * B
  hQ2B : Q2' < 2 * B
  hQ3B : Q3' < 2 * B
  hQ4B : Q4' < 2 * B
  hH2B : H2 < 2 * B ^ 2
  hH3B : H3 < 2 * B ^ 2
  hH4B : H4 < 2 * B ^ 2
  hVM : V * M < 32 * B ^ 4
  hMub : M < 8 * Q2' * Q3' * Q4' + 8 * V ^ 3
  hQ2 : Q2' * H3 * H4 < 8 * V * H2 ^ 2 + 4 * Y2 * M
  hV2 : V * H2 ^ 2 < 8 * Q2' * H3 * H4 + 4 * Y2 * M
  hQ3 : Q3' * H2 * H4 < 8 * V * H3 ^ 2 + 4 * Y3 * M
  hV3 : V * H3 ^ 2 < 8 * Q3' * H2 * H4 + 4 * Y3 * M
  hQ4 : Q4' * H2 * H3 < 8 * V * H4 ^ 2 + 4 * Y4 * M
  hV4 : V * H4 ^ 2 < 8 * Q4' * H2 * H3 + 4 * Y4 * M

private def BoxData.δ2 (p : BoxData) : ℝ := boxDelta p.Y2 p.V p.M p.H2
private def BoxData.δ3 (p : BoxData) : ℝ := boxDelta p.Y3 p.V p.M p.H3
private def BoxData.δ4 (p : BoxData) : ℝ := boxDelta p.Y4 p.V p.M p.H4
private def BoxData.Δ (p : BoxData) : ℝ := max (1 : ℝ) (p.B ^ 4 / (p.V * p.M))
private def BoxData.A3 (p : BoxData) : ℝ := p.V * p.H2 * p.H3 * p.H4 / p.M

private def BoxData.Goal (p : BoxData) : Prop :=
  (p.V * Real.sqrt (p.Y2 * p.Y3 * p.Y4) * boxWMid p.Y2 p.Y3 p.Y4 p.H2 p.H3 p.H4) /
      (Real.sqrt p.Y1 * boxDmid p.Y2 p.Y3 p.Y4 p.V p.M p.H2 p.H3 p.H4) ≤
    ((2 : ℝ) ^ 24) * p.B ^ 4 * (max (1 : ℝ) (p.B ^ 4 / (p.V * p.M))) ^ ((-1 : ℝ) / 2) ∧
  ((1 : ℝ) / 1000 ≤ boxDeltaMid p.Y2 p.Y3 p.Y4 p.V p.M p.H2 p.H3 p.H4 →
    (p.V * p.H2 * p.H3 * p.H4) / (p.M * (boxDmid p.Y2 p.Y3 p.Y4 p.V p.M p.H2 p.H3 p.H4) ^ 2) ≤
      ((2 : ℝ) ^ 24) * p.B ^ 4 * (max (1 : ℝ) (p.B ^ 4 / (p.V * p.M))) ^ ((-1 : ℝ) / 14))

private def BoxData.swap23 (p : BoxData) : BoxData where
  B := p.B
  Y1 := p.Y1
  Y2 := p.Y3
  Y3 := p.Y2
  Y4 := p.Y4
  V := p.V
  Q2' := p.Q3'
  Q3' := p.Q2'
  Q4' := p.Q4'
  M := p.M
  H2 := p.H3
  H3 := p.H2
  H4 := p.H4
  hB := p.hB
  hY1 := p.hY1
  hY2 := p.hY3
  hY3 := p.hY2
  hY4 := p.hY4
  hV := p.hV
  hQ2' := p.hQ3'
  hQ3' := p.hQ2'
  hQ4' := p.hQ4'
  hM := p.hM
  hH2 := p.hH3
  hH3 := p.hH2
  hH4 := p.hH4
  hY21 := p.hY31
  hY31 := p.hY21
  hY41 := p.hY41
  hY1B := p.hY1B
  hVB := p.hVB
  hQ2B := p.hQ3B
  hQ3B := p.hQ2B
  hQ4B := p.hQ4B
  hH2B := p.hH3B
  hH3B := p.hH2B
  hH4B := p.hH4B
  hVM := p.hVM
  hMub := by convert p.hMub using 1; ring
  hQ2 := p.hQ3
  hV2 := p.hV3
  hQ3 := p.hQ2
  hV3 := p.hV2
  hQ4 := by convert p.hQ4 using 1; ring
  hV4 := by convert p.hV4 using 1; ring

private def BoxData.swap34 (p : BoxData) : BoxData where
  B := p.B
  Y1 := p.Y1
  Y2 := p.Y2
  Y3 := p.Y4
  Y4 := p.Y3
  V := p.V
  Q2' := p.Q2'
  Q3' := p.Q4'
  Q4' := p.Q3'
  M := p.M
  H2 := p.H2
  H3 := p.H4
  H4 := p.H3
  hB := p.hB
  hY1 := p.hY1
  hY2 := p.hY2
  hY3 := p.hY4
  hY4 := p.hY3
  hV := p.hV
  hQ2' := p.hQ2'
  hQ3' := p.hQ4'
  hQ4' := p.hQ3'
  hM := p.hM
  hH2 := p.hH2
  hH3 := p.hH4
  hH4 := p.hH3
  hY21 := p.hY21
  hY31 := p.hY41
  hY41 := p.hY31
  hY1B := p.hY1B
  hVB := p.hVB
  hQ2B := p.hQ2B
  hQ3B := p.hQ4B
  hQ4B := p.hQ3B
  hH2B := p.hH2B
  hH3B := p.hH4B
  hH4B := p.hH3B
  hVM := p.hVM
  hMub := by convert p.hMub using 1; ring
  hQ2 := by convert p.hQ2 using 1; ring
  hV2 := by convert p.hV2 using 1; ring
  hQ3 := p.hQ4
  hV3 := p.hV4
  hQ4 := p.hQ3
  hV4 := p.hV3

private lemma BoxData.goal_iff_swap23 (p : BoxData) : p.Goal ↔ p.swap23.Goal := by
  dsimp only [BoxData.Goal, BoxData.swap23]
  rw [boxWMid_swap23, boxDeltaMid_swap23, boxDmid_swap23]
  have hY : p.Y2 * p.Y3 * p.Y4 = p.Y3 * p.Y2 * p.Y4 := by ring
  have hH : p.V * p.H2 * p.H3 * p.H4 = p.V * p.H3 * p.H2 * p.H4 := by ring
  rw [hY, hH]

private lemma BoxData.goal_iff_swap34 (p : BoxData) : p.Goal ↔ p.swap34.Goal := by
  dsimp only [BoxData.Goal, BoxData.swap34]
  rw [boxWMid_swap34, boxDeltaMid_swap34, boxDmid_swap34]
  have hY : p.Y2 * p.Y3 * p.Y4 = p.Y2 * p.Y4 * p.Y3 := by ring
  have hH : p.V * p.H2 * p.H3 * p.H4 = p.V * p.H2 * p.H4 * p.H3 := by ring
  rw [hY, hH]

private lemma BoxData.one_le_Δ (p : BoxData) : 1 ≤ p.Δ := le_max_left _ _

private lemma BoxData.hY2B (p : BoxData) : p.Y2 ≤ p.B ^ 2 := (lt_of_le_of_lt p.hY21 p.hY1B).le
private lemma BoxData.hY3B (p : BoxData) : p.Y3 ≤ p.B ^ 2 := (lt_of_le_of_lt p.hY31 p.hY1B).le
private lemma BoxData.hY4B (p : BoxData) : p.Y4 ≤ p.B ^ 2 := (lt_of_le_of_lt p.hY41 p.hY1B).le

private lemma BoxData.hδ2_pos (p : BoxData) : 0 < p.δ2 := by
  have := p.hY2; have := p.hV; have := p.hM; have := p.hH2
  dsimp only [BoxData.δ2, boxDelta]; positivity

private lemma BoxData.hδ3_pos (p : BoxData) : 0 < p.δ3 := by
  have := p.hY3; have := p.hV; have := p.hM; have := p.hH3
  dsimp only [BoxData.δ3, boxDelta]; positivity

private lemma BoxData.hδ4_pos (p : BoxData) : 0 < p.δ4 := by
  have := p.hY4; have := p.hV; have := p.hM; have := p.hH4
  dsimp only [BoxData.δ4, boxDelta]; positivity

private lemma BoxData.hYM2 (p : BoxData) : p.Y2 * p.M = p.δ2 * p.V * p.H2 ^ 2 := by
  have := p.hV; have := p.hH2
  dsimp only [BoxData.δ2, boxDelta]; field_simp

private lemma BoxData.hYM3 (p : BoxData) : p.Y3 * p.M = p.δ3 * p.V * p.H3 ^ 2 := by
  have := p.hV; have := p.hH3
  dsimp only [BoxData.δ3, boxDelta]; field_simp

private lemma BoxData.hYM4 (p : BoxData) : p.Y4 * p.M = p.δ4 * p.V * p.H4 ^ 2 := by
  have := p.hV; have := p.hH4
  dsimp only [BoxData.δ4, boxDelta]; field_simp

private lemma BoxData.vm_mul_Δ_le (p : BoxData) : p.V * p.M * p.Δ ≤ 32 * p.B ^ 4 := by
  have := p.hB; have := p.hV; have := p.hM
  dsimp only [BoxData.Δ]
  rcases le_total (1 : ℝ) (p.B ^ 4 / (p.V * p.M)) with h | h
  · rw [max_eq_right h, mul_div_cancel₀ _ (by positivity)]
    have : 0 < p.B ^ 4 := by positivity
    linarith
  · rw [max_eq_left h, mul_one]
    linarith [p.hVM]

private lemma BoxData.q_prod_lt (p : BoxData) :
    p.Q2' * p.Q3' * p.Q4' <
      p.V ^ 3 * (8 + 4 * p.δ2) * (8 + 4 * p.δ3) * (8 + 4 * p.δ4) := by
  have := p.hV; have := p.hQ2'; have := p.hQ3'; have := p.hQ4'
  have := p.hH2; have := p.hH3; have := p.hH4
  have hq2 : p.Q2' * p.H3 * p.H4 < p.V * p.H2 ^ 2 * (8 + 4 * p.δ2) := by
    calc p.Q2' * p.H3 * p.H4 < 8 * p.V * p.H2 ^ 2 + 4 * p.Y2 * p.M := p.hQ2
      _ = 8 * p.V * p.H2 ^ 2 + 4 * (p.Y2 * p.M) := by ring
      _ = p.V * p.H2 ^ 2 * (8 + 4 * p.δ2) := by rw [p.hYM2]; ring
  have hq3 : p.Q3' * p.H2 * p.H4 < p.V * p.H3 ^ 2 * (8 + 4 * p.δ3) := by
    calc p.Q3' * p.H2 * p.H4 < 8 * p.V * p.H3 ^ 2 + 4 * p.Y3 * p.M := p.hQ3
      _ = 8 * p.V * p.H3 ^ 2 + 4 * (p.Y3 * p.M) := by ring
      _ = p.V * p.H3 ^ 2 * (8 + 4 * p.δ3) := by rw [p.hYM3]; ring
  have hq4 : p.Q4' * p.H2 * p.H3 < p.V * p.H4 ^ 2 * (8 + 4 * p.δ4) := by
    calc p.Q4' * p.H2 * p.H3 < 8 * p.V * p.H4 ^ 2 + 4 * p.Y4 * p.M := p.hQ4
      _ = 8 * p.V * p.H4 ^ 2 + 4 * (p.Y4 * p.M) := by ring
      _ = p.V * p.H4 ^ 2 * (8 + 4 * p.δ4) := by rw [p.hYM4]; ring
  have hmul : (p.Q2' * p.Q3' * p.Q4') * (p.H2 * p.H3 * p.H4) ^ 2 <
      (p.V ^ 3 * (8 + 4 * p.δ2) * (8 + 4 * p.δ3) * (8 + 4 * p.δ4)) *
        (p.H2 * p.H3 * p.H4) ^ 2 := by
    calc (p.Q2' * p.Q3' * p.Q4') * (p.H2 * p.H3 * p.H4) ^ 2
        = (p.Q2' * p.H3 * p.H4) * (p.Q3' * p.H2 * p.H4) * (p.Q4' * p.H2 * p.H3) := by ring
      _ < (p.V * p.H2 ^ 2 * (8 + 4 * p.δ2)) * (p.V * p.H3 ^ 2 * (8 + 4 * p.δ3)) *
            (p.V * p.H4 ^ 2 * (8 + 4 * p.δ4)) := by gcongr
      _ = (p.V ^ 3 * (8 + 4 * p.δ2) * (8 + 4 * p.δ3) * (8 + 4 * p.δ4)) *
            (p.H2 * p.H3 * p.H4) ^ 2 := by ring
  exact lt_of_mul_lt_mul_right hmul (by positivity)

private lemma BoxData.part1_of_sorted (p : BoxData) (h23 : p.δ2 ≤ p.δ3) (h34 : p.δ3 ≤ p.δ4) :
    (p.V * Real.sqrt (p.Y2 * p.Y3 * p.Y4) * boxWMid p.Y2 p.Y3 p.Y4 p.H2 p.H3 p.H4) /
        (Real.sqrt p.Y1 * boxDmid p.Y2 p.Y3 p.Y4 p.V p.M p.H2 p.H3 p.H4) ≤
      ((2 : ℝ) ^ 24) * p.B ^ 4 * p.Δ ^ ((-1 : ℝ) / 2) := by
  have hB := p.hB; have hY1 := p.hY1; have hY2 := p.hY2; have hY3 := p.hY3; have hY4 := p.hY4
  have hV := p.hV; have hM := p.hM; have hH2 := p.hH2; have hH3 := p.hH3; have hH4 := p.hH4
  have hδ3_pos := p.hδ3_pos
  have hDeltaMid : boxDeltaMid p.Y2 p.Y3 p.Y4 p.V p.M p.H2 p.H3 p.H4 = p.δ3 :=
    median3_eq_mid h23 h34
  have hW32 : boxW p.Y3 p.H3 ≤ boxW p.Y2 p.H2 :=
    boxW_le_of_boxDelta_le hY2 hY3 hV hM hH2 hH3 h23
  have hW43 : boxW p.Y4 p.H4 ≤ boxW p.Y3 p.H3 :=
    boxW_le_of_boxDelta_le hY3 hY4 hV hM hH3 hH4 h34
  have hWMid : boxWMid p.Y2 p.Y3 p.Y4 p.H2 p.H3 p.H4 = boxW p.Y3 p.H3 :=
    median3_eq_mid_rev hW43 hW32
  rw [hWMid]
  set D := boxDmid p.Y2 p.Y3 p.Y4 p.V p.M p.H2 p.H3 p.H4
  have hD_pos : 0 < D := by
    dsimp only [D, boxDmid]
    rw [hDeltaMid]
    split_ifs <;> positivity
  have hδ3D : 1 ≤ 1000 * p.δ3 * D ^ 2 := by
    dsimp only [D, boxDmid]
    rw [hDeltaMid]
    split_ifs with h
    · nlinarith
    · rw [not_le] at h
      have hsq : p.δ3 * (p.δ3⁻¹) ^ 2 = p.δ3⁻¹ := by field_simp
      rw [mul_assoc, hsq, ← div_eq_mul_inv, one_le_div hδ3_pos]
      linarith
  apply le_mul_rpow_neg_of_pow_mul_le (n := 2) (by unfold boxW; positivity) (by positivity)
    p.one_le_Δ (by norm_num) (by norm_num)
  have hA2_sq :
      ((p.V * Real.sqrt (p.Y2 * p.Y3 * p.Y4) * boxW p.Y3 p.H3) / (Real.sqrt p.Y1 * D)) ^ 2 =
        (p.Y2 * p.Y3 * p.Y4 / p.Y1) * (p.V * p.M / (p.δ3 * D ^ 2)) := by
    dsimp only [boxW, BoxData.δ3, boxDelta]
    rw [div_pow, mul_pow, mul_pow, mul_pow, div_pow,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp
  have hY_ratio : p.Y2 * p.Y3 * p.Y4 / p.Y1 ≤ p.B ^ 4 := by
    have h1 : p.Y2 * p.Y3 * p.Y4 ≤ p.Y1 * p.Y1 * p.Y1 := by
      have := p.hY21; have := p.hY31; have := p.hY41
      gcongr
    have h2 : p.Y2 * p.Y3 * p.Y4 / p.Y1 ≤ p.Y1 ^ 2 := by
      rw [div_le_iff₀ hY1]
      linarith [show p.Y1 * p.Y1 * p.Y1 = p.Y1 ^ 2 * p.Y1 by ring]
    have h3 : p.Y1 ^ 2 ≤ (p.B ^ 2) ^ 2 := by
      have := p.hY1B.le
      gcongr
    linarith [show (p.B ^ 2) ^ 2 = p.B ^ 4 by ring]
  have hVM_div : p.V * p.M / (p.δ3 * D ^ 2) ≤ 1000 * (p.V * p.M) := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : p.V * p.M * 1 ≤ p.V * p.M * (1000 * p.δ3 * D ^ 2) :=
      mul_le_mul_of_nonneg_left hδ3D (by positivity)
    linarith
  have hA2_le :
      ((p.V * Real.sqrt (p.Y2 * p.Y3 * p.Y4) * boxW p.Y3 p.H3) / (Real.sqrt p.Y1 * D)) ^ 2 ≤
        p.B ^ 4 * (1000 * (p.V * p.M)) := by
    rw [hA2_sq]
    exact mul_le_mul hY_ratio hVM_div (by positivity) (by positivity)
  have hΔ_pos : 0 < p.Δ := lt_of_lt_of_le zero_lt_one p.one_le_Δ
  calc ((p.V * Real.sqrt (p.Y2 * p.Y3 * p.Y4) * boxW p.Y3 p.H3) / (Real.sqrt p.Y1 * D)) ^ 2 * p.Δ
      ≤ p.B ^ 4 * (1000 * (p.V * p.M)) * p.Δ := by gcongr
    _ = 1000 * p.B ^ 4 * (p.V * p.M * p.Δ) := by ring
    _ ≤ 1000 * p.B ^ 4 * (32 * p.B ^ 4) := by have := p.vm_mul_Δ_le; gcongr
    _ = 32000 * p.B ^ 8 := by ring
    _ ≤ ((2 : ℝ) ^ 24) ^ 2 * p.B ^ 8 :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = ((2 : ℝ) ^ 24 * p.B ^ 4) ^ 2 := by ring

private lemma BoxData.eq63_of_sorted (p : BoxData) (h34 : p.δ3 ≤ p.δ4)
    (hδ3 : (1 : ℝ) / 1000 ≤ p.δ3) :
    p.A3 ^ 2 * p.V ^ 2 ≤ 128000 ^ 2 * p.B ^ 7 * p.M := by
  have hB := p.hB; have hY2 := p.hY2; have hV := p.hV; have hQ2' := p.hQ2'
  have hM := p.hM; have hH2 := p.hH2; have hH3 := p.hH3; have hH4 := p.hH4
  have hVH3 : p.V * p.H3 ^ 2 ≤ 1000 * p.B ^ 2 * p.M :=
    mul_sq_le_of_le_boxDelta hV hM hH3 (by norm_num) p.hY3B hδ3
  have hVH4 : p.V * p.H4 ^ 2 ≤ 1000 * p.B ^ 2 * p.M :=
    mul_sq_le_of_le_boxDelta hV hM hH4 (by norm_num) p.hY4B (le_trans hδ3 h34)
  have hVH34 : p.V * p.H3 * p.H4 ≤ 1000 * p.B ^ 2 * p.M := by
    apply le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (by positivity)
    calc (p.V * p.H3 * p.H4) ^ 2
        = (p.V * p.H3 ^ 2) * (p.V * p.H4 ^ 2) := by ring
      _ ≤ (1000 * p.B ^ 2 * p.M) * (1000 * p.B ^ 2 * p.M) :=
          mul_le_mul hVH3 hVH4 (by positivity) (by positivity)
      _ = (1000 * p.B ^ 2 * p.M) ^ 2 := by ring
  have hVH2_sq : (p.V * p.H2) ^ 2 ≤ 128 ^ 2 * p.B ^ 3 * p.M := by
    have h1 : p.V * (p.V * p.H2 ^ 2) < p.V * (8 * p.Q2' * p.H3 * p.H4 + 4 * p.Y2 * p.M) :=
      mul_lt_mul_of_pos_left p.hV2 hV
    have h2 : 8 * p.Q2' * (p.V * p.H3 * p.H4) ≤ 16000 * p.B ^ 3 * p.M := by
      calc 8 * p.Q2' * (p.V * p.H3 * p.H4)
          ≤ 8 * (2 * p.B) * (1000 * p.B ^ 2 * p.M) := by
            have := p.hQ2B.le; gcongr
        _ = 16000 * p.B ^ 3 * p.M := by ring
    have h3 : 4 * p.Y2 * p.M * p.V ≤ 8 * p.B ^ 3 * p.M := by
      calc 4 * p.Y2 * p.M * p.V
          ≤ 4 * p.B ^ 2 * p.M * (2 * p.B) := by
            have := p.hY2B; have := p.hVB.le; gcongr
        _ = 8 * p.B ^ 3 * p.M := by ring
    have hBM_nonneg : 0 ≤ p.B ^ 3 * p.M := by positivity
    calc (p.V * p.H2) ^ 2 = p.V * (p.V * p.H2 ^ 2) := by ring
      _ ≤ 8 * p.Q2' * (p.V * p.H3 * p.H4) + 4 * p.Y2 * p.M * p.V := by linarith
      _ ≤ 16000 * p.B ^ 3 * p.M + 8 * p.B ^ 3 * p.M := add_le_add h2 h3
      _ ≤ 128 ^ 2 * p.B ^ 3 * p.M := by nlinarith
  have hmul : p.A3 ^ 2 * p.V ^ 2 * p.M ^ 2 ≤ (128000 ^ 2 * p.B ^ 7 * p.M) * p.M ^ 2 := by
    have hLHS : p.A3 ^ 2 * p.V ^ 2 * p.M ^ 2 = (p.V * p.H2) ^ 2 * (p.V * p.H3 * p.H4) ^ 2 := by
      dsimp only [BoxData.A3]; field_simp
    rw [hLHS]
    calc (p.V * p.H2) ^ 2 * (p.V * p.H3 * p.H4) ^ 2
        ≤ (128 ^ 2 * p.B ^ 3 * p.M) * (1000 * p.B ^ 2 * p.M) ^ 2 := by gcongr
      _ = (128000 ^ 2 * p.B ^ 7 * p.M) * p.M ^ 2 := by ring
  exact le_of_mul_le_mul_right hmul (by positivity)

private lemma BoxData.part2_sub1a (p : BoxData)
    (h63 : p.A3 ^ 2 * p.V ^ 2 ≤ 128000 ^ 2 * p.B ^ 7 * p.M)
    (h1a : p.M ≤ 16 * p.V ^ 3) :
    p.A3 ≤ ((2 : ℝ) ^ 24) * p.B ^ 4 * p.Δ ^ ((-1 : ℝ) / 14) := by
  have hB := p.hB; have hV := p.hV; have hM := p.hM
  have hH2 := p.hH2; have hH3 := p.hH3; have hH4 := p.hH4
  have hA3_nonneg : 0 ≤ p.A3 := by dsimp only [BoxData.A3]; positivity
  have hΔ_pos : 0 < p.Δ := lt_of_lt_of_le zero_lt_one p.one_le_Δ
  apply le_mul_rpow_neg_of_pow_mul_le (n := 8) hA3_nonneg (by positivity)
    p.one_le_Δ (by norm_num) (by norm_num)
  have h8 : p.A3 ^ 8 * p.V ^ 8 ≤ 128000 ^ 8 * p.B ^ 28 * p.M ^ 4 := by
    calc p.A3 ^ 8 * p.V ^ 8 = (p.A3 ^ 2 * p.V ^ 2) ^ 4 := by ring
      _ ≤ (128000 ^ 2 * p.B ^ 7 * p.M) ^ 4 := by gcongr
      _ = 128000 ^ 8 * p.B ^ 28 * p.M ^ 4 := by ring
  have hM3 : p.M ^ 3 ≤ 16 ^ 3 * p.V ^ 9 := by
    calc p.M ^ 3 ≤ (16 * p.V ^ 3) ^ 3 := by gcongr
      _ = 16 ^ 3 * p.V ^ 9 := by ring
  have hmul : p.A3 ^ 8 * p.Δ * p.V ^ 9 ≤ ((2 : ℝ) ^ 24 * p.B ^ 4) ^ 8 * p.V ^ 9 := by
    calc p.A3 ^ 8 * p.Δ * p.V ^ 9
        = (p.A3 ^ 8 * p.V ^ 8) * (p.V * p.Δ) := by ring
      _ ≤ (128000 ^ 8 * p.B ^ 28 * p.M ^ 4) * (p.V * p.Δ) := by gcongr
      _ = 128000 ^ 8 * p.B ^ 28 * p.M ^ 3 * (p.V * p.M * p.Δ) := by ring
      _ ≤ 128000 ^ 8 * p.B ^ 28 * (16 ^ 3 * p.V ^ 9) * (32 * p.B ^ 4) := by
          have := p.vm_mul_Δ_le; gcongr
      _ = (128000 ^ 8 * 16 ^ 3 * 32) * (p.B ^ 32 * p.V ^ 9) := by ring
      _ ≤ ((2 : ℝ) ^ 24) ^ 8 * (p.B ^ 32 * p.V ^ 9) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = ((2 : ℝ) ^ 24 * p.B ^ 4) ^ 8 * p.V ^ 9 := by ring
  exact le_of_mul_le_mul_right hmul (by positivity)

private lemma BoxData.part2_sub1b (p : BoxData) (h23 : p.δ2 ≤ p.δ3) (h34 : p.δ3 ≤ p.δ4)
    (hM16 : p.M < 16 * p.Q2' * p.Q3' * p.Q4') (h1b : (1 : ℝ) / 8 ≤ p.δ2) :
    p.A3 ≤ ((2 : ℝ) ^ 24) * p.B ^ 4 * p.Δ ^ ((-1 : ℝ) / 14) := by
  have hB := p.hB; have hY2 := p.hY2; have hY3 := p.hY3; have hY4 := p.hY4
  have hV := p.hV; have hM := p.hM; have hH2 := p.hH2; have hH3 := p.hH3; have hH4 := p.hH4
  have hδ2_pos := p.hδ2_pos; have hδ3_pos := p.hδ3_pos; have hδ4_pos := p.hδ4_pos
  have hA3_nonneg : 0 ≤ p.A3 := by dsimp only [BoxData.A3]; positivity
  have hΔ_pos : 0 < p.Δ := lt_of_lt_of_le zero_lt_one p.one_le_Δ
  apply le_mul_rpow_neg_of_pow_mul_le (n := 4) hA3_nonneg (by positivity)
    p.one_le_Δ (by norm_num) (by norm_num)
  have hδ3_18 : (1 : ℝ) / 8 ≤ p.δ3 := le_trans h1b h23
  have hδ4_18 : (1 : ℝ) / 8 ≤ p.δ4 := le_trans hδ3_18 h34
  have hf2 : 8 + 4 * p.δ2 ≤ 68 * p.δ2 := by linarith
  have hf3 : 8 + 4 * p.δ3 ≤ 68 * p.δ3 := by linarith
  have hf4 : 8 + 4 * p.δ4 ≤ 68 * p.δ4 := by linarith
  have hM_δ : p.M < 16 * 68 ^ 3 * (p.V ^ 3 * p.δ2 * p.δ3 * p.δ4) := by
    have hQ := p.q_prod_lt
    calc p.M < 16 * (p.Q2' * p.Q3' * p.Q4') := by linarith
      _ < 16 * (p.V ^ 3 * (8 + 4 * p.δ2) * (8 + 4 * p.δ3) * (8 + 4 * p.δ4)) := by gcongr
      _ ≤ 16 * (p.V ^ 3 * (68 * p.δ2) * (68 * p.δ3) * (68 * p.δ4)) := by gcongr
      _ = 16 * 68 ^ 3 * (p.V ^ 3 * p.δ2 * p.δ3 * p.δ4) := by ring
  have hH_prod_sq : (p.H2 * p.H3 * p.H4) ^ 2 ≤ 16 * 68 ^ 3 * p.B ^ 6 * p.M ^ 2 := by
    have h1 : p.M * (p.H2 * p.H3 * p.H4) ^ 2 ≤ (16 * 68 ^ 3 * p.B ^ 6 * p.M ^ 2) * p.M := by
      calc p.M * (p.H2 * p.H3 * p.H4) ^ 2
          ≤ 16 * 68 ^ 3 * (p.V ^ 3 * p.δ2 * p.δ3 * p.δ4) * (p.H2 * p.H3 * p.H4) ^ 2 :=
            mul_le_mul_of_nonneg_right hM_δ.le (by positivity)
        _ = 16 * 68 ^ 3 * ((p.δ2 * p.V * p.H2 ^ 2) * (p.δ3 * p.V * p.H3 ^ 2) *
              (p.δ4 * p.V * p.H4 ^ 2)) := by ring
        _ = 16 * 68 ^ 3 * ((p.Y2 * p.M) * (p.Y3 * p.M) * (p.Y4 * p.M)) := by
            rw [← p.hYM2, ← p.hYM3, ← p.hYM4]
        _ = 16 * 68 ^ 3 * (p.Y2 * p.Y3 * p.Y4) * p.M ^ 3 := by ring
        _ ≤ 16 * 68 ^ 3 * (p.B ^ 2 * p.B ^ 2 * p.B ^ 2) * p.M ^ 3 := by
            have := p.hY2B; have := p.hY3B; have := p.hY4B; gcongr
        _ = (16 * 68 ^ 3 * p.B ^ 6 * p.M ^ 2) * p.M := by ring
    exact le_of_mul_le_mul_right (by linarith) hM
  have h1b_1 : p.A3 ^ 2 ≤ 16 * 68 ^ 3 * p.B ^ 6 * p.V ^ 2 := by
    have h1 : p.A3 ^ 2 * p.M ^ 2 ≤ (16 * 68 ^ 3 * p.B ^ 6 * p.V ^ 2) * p.M ^ 2 := by
      have hLHS : p.A3 ^ 2 * p.M ^ 2 = p.V ^ 2 * (p.H2 * p.H3 * p.H4) ^ 2 := by
        dsimp only [BoxData.A3]; field_simp
      rw [hLHS]
      calc p.V ^ 2 * (p.H2 * p.H3 * p.H4) ^ 2
          ≤ p.V ^ 2 * (16 * 68 ^ 3 * p.B ^ 6 * p.M ^ 2) := by gcongr
        _ = (16 * 68 ^ 3 * p.B ^ 6 * p.V ^ 2) * p.M ^ 2 := by ring
    exact le_of_mul_le_mul_right h1 (by positivity)
  have hVH2_8 : p.V * p.H2 ^ 2 ≤ 8 * p.B ^ 2 * p.M :=
    mul_sq_le_of_le_boxDelta hV hM hH2 (by norm_num) p.hY2B h1b
  have hVH3_8 : p.V * p.H3 ^ 2 ≤ 8 * p.B ^ 2 * p.M :=
    mul_sq_le_of_le_boxDelta hV hM hH3 (by norm_num) p.hY3B hδ3_18
  have hVH4_8 : p.V * p.H4 ^ 2 ≤ 8 * p.B ^ 2 * p.M :=
    mul_sq_le_of_le_boxDelta hV hM hH4 (by norm_num) p.hY4B hδ4_18
  have h1b_2 : p.A3 ^ 2 * p.V ≤ 512 * p.B ^ 6 * p.M := by
    have h1 : p.A3 ^ 2 * p.V * p.M ^ 2 ≤ (512 * p.B ^ 6 * p.M) * p.M ^ 2 := by
      have hLHS : p.A3 ^ 2 * p.V * p.M ^ 2 =
          (p.V * p.H2 ^ 2) * (p.V * p.H3 ^ 2) * (p.V * p.H4 ^ 2) := by
        dsimp only [BoxData.A3]; field_simp
      rw [hLHS]
      calc (p.V * p.H2 ^ 2) * (p.V * p.H3 ^ 2) * (p.V * p.H4 ^ 2)
          ≤ (8 * p.B ^ 2 * p.M) * (8 * p.B ^ 2 * p.M) * (8 * p.B ^ 2 * p.M) := by gcongr
        _ = (512 * p.B ^ 6 * p.M) * p.M ^ 2 := by ring
    exact le_of_mul_le_mul_right h1 (by positivity)
  have hmul : p.A3 ^ 4 * p.Δ * p.V ≤ ((2 : ℝ) ^ 24 * p.B ^ 4) ^ 4 * p.V := by
    calc p.A3 ^ 4 * p.Δ * p.V
        = p.A3 ^ 2 * (p.A3 ^ 2 * p.V) * p.Δ := by ring
      _ ≤ (16 * 68 ^ 3 * p.B ^ 6 * p.V ^ 2) * (512 * p.B ^ 6 * p.M) * p.Δ := by gcongr
      _ = (16 * 68 ^ 3 * 512) * p.B ^ 12 * (p.V * p.M * p.Δ) * p.V := by ring
      _ ≤ (16 * 68 ^ 3 * 512) * p.B ^ 12 * (32 * p.B ^ 4) * p.V := by
          have := p.vm_mul_Δ_le; gcongr
      _ = (16 * 68 ^ 3 * 512 * 32) * (p.B ^ 16 * p.V) := by ring
      _ ≤ ((2 : ℝ) ^ 24) ^ 4 * (p.B ^ 16 * p.V) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = ((2 : ℝ) ^ 24 * p.B ^ 4) ^ 4 * p.V := by ring
  exact le_of_mul_le_mul_right hmul hV

private lemma BoxData.part2_sub1c (p : BoxData) (h34 : p.δ3 ≤ p.δ4)
    (hδ3 : (1 : ℝ) / 1000 ≤ p.δ3)
    (h63 : p.A3 ^ 2 * p.V ^ 2 ≤ 128000 ^ 2 * p.B ^ 7 * p.M)
    (hM16 : p.M < 16 * p.Q2' * p.Q3' * p.Q4') (h1c : p.δ2 < (1 : ℝ) / 8) :
    p.A3 ≤ ((2 : ℝ) ^ 24) * p.B ^ 4 * p.Δ ^ ((-1 : ℝ) / 14) := by
  have hB := p.hB; have hY3 := p.hY3; have hY4 := p.hY4
  have hV := p.hV; have hQ2' := p.hQ2'; have hM := p.hM
  have hH2 := p.hH2; have hH3 := p.hH3; have hH4 := p.hH4
  have hδ2_pos := p.hδ2_pos; have hδ3_pos := p.hδ3_pos; have hδ4_pos := p.hδ4_pos
  have hA3_nonneg : 0 ≤ p.A3 := by dsimp only [BoxData.A3]; positivity
  have hΔ_pos : 0 < p.Δ := lt_of_lt_of_le zero_lt_one p.one_le_Δ
  apply le_mul_rpow_neg_of_pow_mul_le (n := 8) hA3_nonneg (by positivity)
    p.one_le_Δ (by norm_num) (by norm_num)
  have hδ4_ge : (1 : ℝ) / 1000 ≤ p.δ4 := le_trans hδ3 h34
  have hf2 : 8 + 4 * p.δ2 ≤ 9 := by linarith
  have hf3 : 8 + 4 * p.δ3 ≤ 8004 * p.δ3 := by linarith
  have hf4 : 8 + 4 * p.δ4 ≤ 8004 * p.δ4 := by linarith
  have hM_δ : p.M < 16 * 9 * 8004 ^ 2 * (p.V ^ 3 * p.δ3 * p.δ4) := by
    have hQ := p.q_prod_lt
    calc p.M < 16 * (p.Q2' * p.Q3' * p.Q4') := by linarith
      _ < 16 * (p.V ^ 3 * (8 + 4 * p.δ2) * (8 + 4 * p.δ3) * (8 + 4 * p.δ4)) := by gcongr
      _ ≤ 16 * (p.V ^ 3 * 9 * (8004 * p.δ3) * (8004 * p.δ4)) := by gcongr
      _ = 16 * 9 * 8004 ^ 2 * (p.V ^ 3 * p.δ3 * p.δ4) := by ring
  have hH34_sq : (p.H3 * p.H4) ^ 2 ≤ (16 * 9 * 8004 ^ 2) * p.B ^ 4 * p.V * p.M := by
    have h1 : p.M * (p.H3 * p.H4) ^ 2 ≤
        ((16 * 9 * 8004 ^ 2) * p.B ^ 4 * p.V * p.M) * p.M := by
      calc p.M * (p.H3 * p.H4) ^ 2
          ≤ 16 * 9 * 8004 ^ 2 * (p.V ^ 3 * p.δ3 * p.δ4) * (p.H3 * p.H4) ^ 2 :=
            mul_le_mul_of_nonneg_right hM_δ.le (by positivity)
        _ = 16 * 9 * 8004 ^ 2 * p.V *
              ((p.δ3 * p.V * p.H3 ^ 2) * (p.δ4 * p.V * p.H4 ^ 2)) := by ring
        _ = 16 * 9 * 8004 ^ 2 * p.V * ((p.Y3 * p.M) * (p.Y4 * p.M)) := by
            rw [← p.hYM3, ← p.hYM4]
        _ = 16 * 9 * 8004 ^ 2 * (p.Y3 * p.Y4) * p.V * p.M ^ 2 := by ring
        _ ≤ 16 * 9 * 8004 ^ 2 * (p.B ^ 2 * p.B ^ 2) * p.V * p.M ^ 2 := by
            have := p.hY3B; have := p.hY4B; gcongr
        _ = ((16 * 9 * 8004 ^ 2) * p.B ^ 4 * p.V * p.M) * p.M := by ring
    exact le_of_mul_le_mul_right (by linarith) hM
  have hVH2_lin : p.V * p.H2 ^ 2 ≤ 32 * p.B * p.H3 * p.H4 := by
    have h4YM : 4 * p.Y2 * p.M < (1 / 2 : ℝ) * p.V * p.H2 ^ 2 := by
      calc 4 * p.Y2 * p.M = 4 * (p.Y2 * p.M) := by ring
        _ = 4 * (p.δ2 * p.V * p.H2 ^ 2) := by rw [p.hYM2]
        _ = p.δ2 * (4 * p.V * p.H2 ^ 2) := by ring
        _ < (1 / 8 : ℝ) * (4 * p.V * p.H2 ^ 2) :=
            mul_lt_mul_of_pos_right h1c (by positivity)
        _ = (1 / 2 : ℝ) * p.V * p.H2 ^ 2 := by ring
    have h1 : p.V * p.H2 ^ 2 < 16 * p.Q2' * p.H3 * p.H4 := by linarith [p.hV2]
    have h2 : 16 * p.Q2' * p.H3 * p.H4 ≤ 16 * (2 * p.B) * p.H3 * p.H4 := by
      have := p.hQ2B.le; gcongr
    linarith
  have hVH2_4 : p.V ^ 2 * p.H2 ^ 4 ≤ 32 ^ 2 * p.B ^ 2 * (p.H3 * p.H4) ^ 2 := by
    calc p.V ^ 2 * p.H2 ^ 4 = (p.V * p.H2 ^ 2) ^ 2 := by ring
      _ ≤ (32 * p.B * p.H3 * p.H4) ^ 2 := by gcongr
      _ = 32 ^ 2 * p.B ^ 2 * (p.H3 * p.H4) ^ 2 := by ring
  have h1c_1 :
      p.A3 ^ 4 * p.M ≤ 32 ^ 2 * (16 * 9 * 8004 ^ 2) ^ 3 * p.B ^ 14 * p.V ^ 5 := by
    have h1 : p.A3 ^ 4 * p.M * p.M ^ 3 ≤
        (32 ^ 2 * (16 * 9 * 8004 ^ 2) ^ 3 * p.B ^ 14 * p.V ^ 5) * p.M ^ 3 := by
      have hLHS : p.A3 ^ 4 * p.M * p.M ^ 3 =
          p.V ^ 2 * (p.V ^ 2 * p.H2 ^ 4) * ((p.H3 * p.H4) ^ 2) ^ 2 := by
        dsimp only [BoxData.A3]; field_simp
      rw [hLHS]
      calc p.V ^ 2 * (p.V ^ 2 * p.H2 ^ 4) * ((p.H3 * p.H4) ^ 2) ^ 2
          ≤ p.V ^ 2 * (32 ^ 2 * p.B ^ 2 * (p.H3 * p.H4) ^ 2) * ((p.H3 * p.H4) ^ 2) ^ 2 := by
            gcongr
        _ = 32 ^ 2 * p.B ^ 2 * p.V ^ 2 * ((p.H3 * p.H4) ^ 2) ^ 3 := by ring
        _ ≤ 32 ^ 2 * p.B ^ 2 * p.V ^ 2 *
              ((16 * 9 * 8004 ^ 2) * p.B ^ 4 * p.V * p.M) ^ 3 := by gcongr
        _ = (32 ^ 2 * (16 * 9 * 8004 ^ 2) ^ 3 * p.B ^ 14 * p.V ^ 5) * p.M ^ 3 := by ring
    exact le_of_mul_le_mul_right h1 (by positivity)
  have h1c_2 : p.A3 ^ 4 * p.V ^ 4 ≤ 128000 ^ 4 * p.B ^ 14 * p.M ^ 2 := by
    calc p.A3 ^ 4 * p.V ^ 4 = (p.A3 ^ 2 * p.V ^ 2) ^ 2 := by ring
      _ ≤ (128000 ^ 2 * p.B ^ 7 * p.M) ^ 2 := by gcongr
      _ = 128000 ^ 4 * p.B ^ 14 * p.M ^ 2 := by ring
  have hmul :
      p.A3 ^ 8 * p.Δ * (p.V ^ 4 * p.M) ≤ ((2 : ℝ) ^ 24 * p.B ^ 4) ^ 8 * (p.V ^ 4 * p.M) := by
    calc p.A3 ^ 8 * p.Δ * (p.V ^ 4 * p.M)
        = (p.A3 ^ 4 * p.M) * (p.A3 ^ 4 * p.V ^ 4) * p.Δ := by ring
      _ ≤ (32 ^ 2 * (16 * 9 * 8004 ^ 2) ^ 3 * p.B ^ 14 * p.V ^ 5) *
            (128000 ^ 4 * p.B ^ 14 * p.M ^ 2) * p.Δ := by gcongr
      _ = (32 ^ 2 * (16 * 9 * 8004 ^ 2) ^ 3 * 128000 ^ 4) * p.B ^ 28 *
            (p.V * p.M * p.Δ) * (p.V ^ 4 * p.M) := by ring
      _ ≤ (32 ^ 2 * (16 * 9 * 8004 ^ 2) ^ 3 * 128000 ^ 4) * p.B ^ 28 *
            (32 * p.B ^ 4) * (p.V ^ 4 * p.M) := by
          have := p.vm_mul_Δ_le; gcongr
      _ = (32 ^ 3 * (16 * 9 * 8004 ^ 2) ^ 3 * 128000 ^ 4) *
            (p.B ^ 32 * (p.V ^ 4 * p.M)) := by ring
      _ ≤ ((2 : ℝ) ^ 24) ^ 8 * (p.B ^ 32 * (p.V ^ 4 * p.M)) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = ((2 : ℝ) ^ 24 * p.B ^ 4) ^ 8 * (p.V ^ 4 * p.M) := by ring
  exact le_of_mul_le_mul_right hmul (by positivity)

private lemma BoxData.goal_of_sorted (p : BoxData) (h23 : p.δ2 ≤ p.δ3) (h34 : p.δ3 ≤ p.δ4) :
    p.Goal := by
  constructor
  · exact p.part1_of_sorted h23 h34
  · intro hδmid
    have hDeltaMid : boxDeltaMid p.Y2 p.Y3 p.Y4 p.V p.M p.H2 p.H3 p.H4 = p.δ3 :=
      median3_eq_mid h23 h34
    rw [hDeltaMid] at hδmid
    have hD1 : boxDmid p.Y2 p.Y3 p.Y4 p.V p.M p.H2 p.H3 p.H4 = 1 := by
      simp only [boxDmid, hDeltaMid, if_pos hδmid]
    rw [hD1, one_pow, mul_one]
    have h63 := p.eq63_of_sorted h34 hδmid
    by_cases h1a : p.M ≤ 16 * p.V ^ 3
    · exact p.part2_sub1a h63 h1a
    · rw [not_le] at h1a
      have hM16 : p.M < 16 * p.Q2' * p.Q3' * p.Q4' := by linarith [p.hMub]
      by_cases h1b : (1 : ℝ) / 8 ≤ p.δ2
      · exact p.part2_sub1b h23 h34 hM16 h1b
      · rw [not_le] at h1b
        exact p.part2_sub1c h34 hδmid h63 hM16 h1b

private lemma BoxData.goal (p : BoxData) : p.Goal := by
  have step2 : ∀ q : BoxData, q.δ2 ≤ q.δ3 → q.Goal := by
    intro q h23
    rcases le_total q.δ3 q.δ4 with h34 | h43
    · exact q.goal_of_sorted h23 h34
    · rw [q.goal_iff_swap34]
      set q' := q.swap34
      have h34' : q'.δ3 ≤ q'.δ4 := h43
      have h24' : q'.δ2 ≤ q'.δ4 := h23
      rcases le_total q'.δ2 q'.δ3 with h23' | h32'
      · exact q'.goal_of_sorted h23' h34'
      · rw [q'.goal_iff_swap23]
        exact q'.swap23.goal_of_sorted h32' h24'
  rcases le_total p.δ2 p.δ3 with h23 | h32
  · exact step2 p h23
  · rw [p.goal_iff_swap23]
    exact step2 p.swap23 h32

theorem deficit_saving_A2_and_case1 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (B Y1 Y2 Y3 Y4 V Q2' Q3' Q4' M H2 H3 H4 : ℝ),
        0 < B →
        0 < Y1 → 0 < Y2 → 0 < Y3 → 0 < Y4 →
        0 < V →
        0 < Q2' → 0 < Q3' → 0 < Q4' →
        0 < M →
        0 < H2 → 0 < H3 → 0 < H4 →
        Y2 ≤ Y1 → Y3 ≤ Y1 → Y4 ≤ Y1 → Y1 < B ^ 2 →
        V < 2 * B → Q2' < 2 * B → Q3' < 2 * B → Q4' < 2 * B →
        H2 < 2 * B ^ 2 → H3 < 2 * B ^ 2 → H4 < 2 * B ^ 2 →
        V * M < 32 * B ^ 4 →
        M < 8 * Q2' * Q3' * Q4' + 8 * V ^ 3 →
        Q2' * H3 * H4 < 8 * V * H2 ^ 2 + 4 * Y2 * M →
        V * H2 ^ 2 < 8 * Q2' * H3 * H4 + 4 * Y2 * M →
        Q3' * H2 * H4 < 8 * V * H3 ^ 2 + 4 * Y3 * M →
        V * H3 ^ 2 < 8 * Q3' * H2 * H4 + 4 * Y3 * M →
        Q4' * H2 * H3 < 8 * V * H4 ^ 2 + 4 * Y4 * M →
        V * H4 ^ 2 < 8 * Q4' * H2 * H3 + 4 * Y4 * M →
        ((V * Real.sqrt (Y2 * Y3 * Y4) * boxWMid Y2 Y3 Y4 H2 H3 H4) /
            (Real.sqrt Y1 * boxDmid Y2 Y3 Y4 V M H2 H3 H4) ≤
          C * B ^ 4 * (max (1 : ℝ) (B ^ 4 / (V * M))) ^ ((-1 : ℝ) / 2) ∧
        ((1 : ℝ) / 1000 ≤ boxDeltaMid Y2 Y3 Y4 V M H2 H3 H4 →
          (V * H2 * H3 * H4) / (M * (boxDmid Y2 Y3 Y4 V M H2 H3 H4) ^ 2) ≤
            C * B ^ 4 * (max (1 : ℝ) (B ^ 4 / (V * M))) ^ ((-1 : ℝ) / 14))) := by
  refine ⟨(2 : ℝ) ^ 24, by positivity, ?_⟩
  intro B Y1 Y2 Y3 Y4 V Q2' Q3' Q4' M H2 H3 H4
    hB hY1 hY2 hY3 hY4 hV hQ2' hQ3' hQ4' hM hH2 hH3 hH4
    hY21 hY31 hY41 hY1B hVB hQ2B hQ3B hQ4B hH2B hH3B hH4B hVM hMub
    hQ2 hV2 hQ3 hV3 hQ4 hV4
  exact (BoxData.mk B Y1 Y2 Y3 Y4 V Q2' Q3' Q4' M H2 H3 H4
    hB hY1 hY2 hY3 hY4 hV hQ2' hQ3' hQ4' hM hH2 hH3 hH4
    hY21 hY31 hY41 hY1B hVB hQ2B hQ3B hQ4B hH2B hH3B hH4B hVM hMub
    hQ2 hV2 hQ3 hV3 hQ4 hV4).goal

end Cl3SecondMoment
end
