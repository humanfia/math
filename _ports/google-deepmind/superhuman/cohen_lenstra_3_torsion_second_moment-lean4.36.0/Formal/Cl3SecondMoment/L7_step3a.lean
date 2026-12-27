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
import Formal.Cl3SecondMoment.D_rank2_pair
import Formal.Cl3SecondMoment.D_rank2_datum
import Formal.Cl3SecondMoment.D_local_type
import Formal.Cl3SecondMoment.D_bad_data
import Formal.Cl3SecondMoment.D_refined_lattice
import Formal.Cl3SecondMoment.D_regimes
import Formal.Cl3SecondMoment.D_adm_spec
import Formal.Cl3SecondMoment.L1_divisor_bound
import Formal.Cl3SecondMoment.L1_mult_ineq
import Formal.Cl3SecondMoment.L1_harmonic_and_power_sums
import Formal.Cl3SecondMoment.L1_unit_cube_roots
import Formal.Cl3SecondMoment.L5_2a
import Formal.Cl3SecondMoment.L5_3b
import Formal.Cl3SecondMoment.L6_5a
import Formal.Cl3SecondMoment.L6_5b
import Formal.Cl3SecondMoment.L7_box_count
import Formal.Cl3SecondMoment.L7_div_mult
import Formal.Cl3SecondMoment.L7_master_fiber
import Formal.Cl3SecondMoment.L7_peak_box
import Formal.Cl3SecondMoment.D_P12
import Formal.Cl3SecondMoment.D_box_saving
import Formal.Cl3SecondMoment.D_cl_torsion
import Formal.Cl3SecondMoment.D_fourth_ideal
import Formal.Cl3SecondMoment.D_ideal_prim_conj
import Formal.Cl3SecondMoment.D_imag_quad
import Formal.Cl3SecondMoment.D_lattice_geom
import Formal.Cl3SecondMoment.D_minkowski_red_ideal
import Formal.Cl3SecondMoment.D_neg_fund_disc
import Formal.Cl3SecondMoment.D_parallelepiped_Kn

set_option autoImplicit false
set_option maxRecDepth 4000
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma thresholdB1_gt_two : (2 : ℝ) < thresholdB1 := by
  unfold thresholdB1
  have h1 : (2 : ℝ) ^ (100 : ℕ) + 1 ≤ Real.exp ((2 : ℝ) ^ (100 : ℕ)) :=
    Real.add_one_le_exp _
  have h2 : (2 : ℝ) < (2 : ℝ) ^ (100 : ℕ) + 1 := by
    have hpow : (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ (100 : ℕ) :=
      pow_le_pow_right₀ (by norm_num) (by norm_num)
    rw [pow_one] at hpow
    refine lt_of_le_of_lt hpow ?_
    first
      | exact lt_add_one _
      | simpa using add_lt_add_left (by norm_num : (0 : ℝ) < 1) ((2 : ℝ) ^ (100 : ℕ))
      | simpa [add_comm] using add_lt_add_left (by norm_num : (0 : ℝ) < 1) ((2 : ℝ) ^ (100 : ℕ))
      | simpa using add_lt_add_right (by norm_num : (0 : ℝ) < 1) ((2 : ℝ) ^ (100 : ℕ))
      | simpa [add_comm] using add_lt_add_right (by norm_num : (0 : ℝ) < 1) ((2 : ℝ) ^ (100 : ℕ))
  exact lt_of_lt_of_le h2 h1

private lemma half_B_pow_49_ge_one {B : ℝ} (hB : thresholdB1 ≤ B) :
    (1 : ℝ) ≤ (1 / 2 : ℝ) * B ^ (49 / 100 : ℝ) := by
  have hpos : (0 : ℝ) ≤ thresholdB1 := thresholdB1_pos.le
  have h1 : thresholdB1 ^ (49 / 100 : ℝ) ≤ B ^ (49 / 100 : ℝ) :=
    Real.rpow_le_rpow hpos hB (by norm_num)
  have h2 : thresholdB1 ^ (49 / 100 : ℝ) = Real.exp ((2 : ℝ) ^ (100 : ℕ) * (49 / 100 : ℝ)) := by
    unfold thresholdB1
    rw [← Real.exp_mul]
  have h3 : (2 : ℝ) ^ (100 : ℕ) * (49 / 100 : ℝ) + 1 ≤
      Real.exp ((2 : ℝ) ^ (100 : ℕ) * (49 / 100 : ℝ)) :=
    Real.add_one_le_exp _
  have h4 : (2 : ℝ) ≤ (2 : ℝ) ^ (100 : ℕ) * (49 / 100 : ℝ) + 1 := by
    have hpow : (2 : ℝ) ^ (2 : ℕ) ≤ (2 : ℝ) ^ (100 : ℕ) :=
      pow_le_pow_right₀ (by norm_num) (by norm_num)
    have hsq : (2 : ℝ) ^ (2 : ℕ) = 4 := by norm_num
    rw [hsq] at hpow
    linarith
  linarith

private lemma log_pow_12_le {B : ℝ} (hB : 1 ≤ B) :
    (Real.log B) ^ 12 ≤ (12000 / 7 : ℝ) ^ 12 * B ^ (7 / 1000 : ℝ) := by
  have hBpos : (0 : ℝ) < B := by linarith
  have hlog : 0 ≤ Real.log B := Real.log_nonneg hB
  let x : ℝ := (7 / 12000 : ℝ) * Real.log B
  have hx0 : 0 ≤ x := by positivity
  have hx_exp : x ≤ Real.exp x := by
    have := Real.add_one_le_exp x
    linarith
  have hexp_eq : Real.exp x = B ^ (7 / 12000 : ℝ) := by
    rw [Real.rpow_def_of_pos hBpos, mul_comm]
  have hpow : x ^ 12 ≤ (B ^ (7 / 12000 : ℝ)) ^ 12 := by
    rw [← hexp_eq]
    exact pow_le_pow_left₀ hx0 hx_exp 12
  have hrpow : (B ^ (7 / 12000 : ℝ)) ^ (12 : ℕ) = B ^ (7 / 1000 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hBpos.le]
    norm_num
  rw [hrpow] at hpow
  have hxpow : x ^ 12 = (7 / 12000 : ℝ) ^ 12 * (Real.log B) ^ 12 := by
    dsimp [x]
    ring
  rw [hxpow] at hpow
  have hmul := mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℝ) ≤ (12000 / 7 : ℝ) ^ 12)
  have hcancel : (12000 / 7 : ℝ) ^ 12 * ((7 / 12000 : ℝ) ^ 12 * (Real.log B) ^ 12) =
      (Real.log B) ^ 12 := by ring
  linarith

private lemma natCast_natAbs_eq_abs (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
  have hnn : (0 : ℝ) ≤ (z.natAbs : ℝ) := Nat.cast_nonneg z.natAbs
  rcases Int.natAbs_eq z with h | h
  · conv_rhs => rw [h, Int.cast_natCast]
    exact (abs_of_nonneg hnn).symm
  · conv_rhs => rw [h, Int.cast_neg, Int.cast_natCast, abs_neg]
    exact (abs_of_nonneg hnn).symm

private lemma ncard_biUnion_finset_le {α ι : Type*} (s : Finset ι) (f : ι → Set α)
    (hfin : ∀ i ∈ s, (f i).Finite) :
    (⋃ i ∈ s, f i).Finite ∧ (⋃ i ∈ s, f i).ncard ≤ ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    have hfa : (f a).Finite := hfin a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, (f i).Finite := fun i hi => hfin i (Finset.mem_insert_of_mem hi)
    rcases ih hfs with ⟨hfin_s, hcard_s⟩
    have hunion : (⋃ i ∈ insert a s, f i) = f a ∪ ⋃ i ∈ s, f i := by
      ext x
      simp
    rw [hunion, Finset.sum_insert ha]
    refine ⟨hfa.union hfin_s, ?_⟩
    exact (Set.ncard_union_le (f a) (⋃ i ∈ s, f i)).trans (Nat.add_le_add_left hcard_s _)

private def imagQuadFin2Equiv (D : ℕ) : ImagQuadField D ≃ₗ[ℚ] (Fin 2 → ℚ) where
  toFun z := ![z.re, z.im]
  invFun v := ⟨v 0, v 1⟩
  left_inv z := by ext <;> rfl
  right_inv v := by
    ext i
    fin_cases i <;> rfl
  map_add' z w := by
    ext i
    fin_cases i <;> simp
  map_smul' q z := by
    ext i
    fin_cases i <;> simp

private lemma imagQuadField_algebraNorm_mkHalf (D : ℕ) [Fact (IsNegFundDisc D)] (x y : ℤ) :
    Algebra.norm ℚ (ImagQuadField.mkHalf D (x : ℚ) (y : ℚ)) =
      ((x : ℚ) ^ 2 + (D : ℚ) * (y : ℚ) ^ 2) / 4 := by
  let b : Module.Basis (Fin 2) ℚ (ImagQuadField D) :=
    Module.Basis.ofEquivFun (imagQuadFin2Equiv D)
  have hb0 : b 0 = (⟨1, 0⟩ : ImagQuadField D) := by
    ext <;> simp [b, imagQuadFin2Equiv, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  have hb1 : b 1 = (⟨0, 1⟩ : ImagQuadField D) := by
    ext <;> simp [b, imagQuadFin2Equiv]
  rw [Algebra.norm_eq_matrix_det b, Matrix.det_fin_two]
  simp only [Algebra.leftMulMatrix_eq_repr_mul, hb0, hb1]
  have hrepr : ∀ (z : ImagQuadField D) (i : Fin 2), b.repr z i = ![z.re, z.im] i := by
    intro z i
    simp [b, imagQuadFin2Equiv]
  rw [hrepr, hrepr, hrepr, hrepr]
  simp [ImagQuadField.mkHalf]
  ring

private lemma datum_norm_eq {p : Rank2Pair}
    (x : NumberField.RingOfIntegers (ImagQuadField p.D)) (u v : ℤ) (N : ℕ)
    (hx : (x : ImagQuadField p.D) = ImagQuadField.mkHalf p.D (u : ℚ) (v : ℚ))
    (hN : idealNorm (Ideal.span {x}) = N) :
    u ^ 2 + (p.D : ℤ) * v ^ 2 = 4 * (N : ℤ) := by
  have h1 : (N : ℕ) = (Algebra.norm ℤ x).natAbs := by
    rw [← hN, idealNorm, Ideal.absNorm_span_singleton]
  have h2 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : ImagQuadField p.D) :=
    Algebra.coe_norm_int x
  rw [hx, imagQuadField_algebraNorm_mkHalf] at h2
  have h3 : (4 : ℚ) * ((Algebra.norm ℤ x : ℤ) : ℚ) =
      (u : ℚ) ^ 2 + (p.D : ℚ) * (v : ℚ) ^ 2 := by
    linarith
  have h4 : 4 * Algebra.norm ℤ x = u ^ 2 + (p.D : ℤ) * v ^ 2 := by
    exact_mod_cast h3
  have hnonneg : 0 ≤ Algebra.norm ℤ x := by
    have : 0 ≤ u ^ 2 + (p.D : ℤ) * v ^ 2 := by positivity
    linarith
  have hnat : ((Algebra.norm ℤ x).natAbs : ℤ) = Algebra.norm ℤ x :=
    Int.natAbs_of_nonneg hnonneg
  rw [h1, hnat]
  linarith

private lemma natAbs_lt_two_mul_of_norm {B : ℝ} (hB : 2 ≤ B) {D : ℕ}
    (hD_pos : 0 < D) (hD_lt : (D : ℝ) < 2 * B ^ 4)
    {u v : ℤ} {a b c : ℕ}
    (hnorm : u ^ 2 + (D : ℤ) * v ^ 2 = 4 * ((a * b * c : ℕ) : ℤ))
    (ha : 3 * a ^ 2 ≤ D) (hb : 3 * b ^ 2 ≤ D) (hc : 3 * c ^ 2 ≤ D) :
    (v.natAbs : ℝ) < 2 * B := by
  have hnormR : (u : ℝ) ^ 2 + (D : ℝ) * (v.natAbs : ℝ) ^ 2 =
      4 * (a : ℝ) * (b : ℝ) * (c : ℝ) := by
    have h : (u : ℝ) ^ 2 + (D : ℝ) * (v : ℝ) ^ 2 = 4 * ((a * b * c : ℕ) : ℝ) := by
      exact_mod_cast hnorm
    rw [natCast_natAbs_eq_abs, sq_abs]
    push_cast at h
    linarith
  have hDv : (D : ℝ) * (v.natAbs : ℝ) ^ 2 ≤ 4 * (a : ℝ) * (b : ℝ) * (c : ℝ) := by
    nlinarith [sq_nonneg (u : ℝ)]
  have hsq : ((D : ℝ) * (v.natAbs : ℝ) ^ 2) ^ 2 ≤
      (4 * (a : ℝ) * (b : ℝ) * (c : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hDv 2
  have haR : 3 * (a : ℝ) ^ 2 ≤ (D : ℝ) := by exact_mod_cast ha
  have hbR : 3 * (b : ℝ) ^ 2 ≤ (D : ℝ) := by exact_mod_cast hb
  have hcR : 3 * (c : ℝ) ^ 2 ≤ (D : ℝ) := by exact_mod_cast hc
  have hprod : (4 * (a : ℝ) * (b : ℝ) * (c : ℝ)) ^ 2 =
      (16 / 27 : ℝ) * (3 * (a : ℝ) ^ 2) * (3 * (b : ℝ) ^ 2) * (3 * (c : ℝ) ^ 2) := by ring
  have hprod_le : (4 * (a : ℝ) * (b : ℝ) * (c : ℝ)) ^ 2 ≤ (16 / 27 : ℝ) * (D : ℝ) ^ 3 := by
    rw [hprod]
    have h1 : (3 * (a : ℝ) ^ 2) * (3 * (b : ℝ) ^ 2) ≤ (D : ℝ) * (D : ℝ) :=
      mul_le_mul haR hbR (by positivity) (by positivity)
    have h2 : (3 * (a : ℝ) ^ 2) * (3 * (b : ℝ) ^ 2) * (3 * (c : ℝ) ^ 2) ≤
        ((D : ℝ) * (D : ℝ)) * (D : ℝ) :=
      mul_le_mul h1 hcR (by positivity) (by positivity)
    nlinarith
  have hDposR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
  have hv4_le : (v.natAbs : ℝ) ^ 4 < (D : ℝ) := by
    have hcomb : (D : ℝ) ^ 2 * (v.natAbs : ℝ) ^ 4 ≤ (16 / 27 : ℝ) * (D : ℝ) ^ 3 := by
      have : ((D : ℝ) * (v.natAbs : ℝ) ^ 2) ^ 2 = (D : ℝ) ^ 2 * (v.natAbs : ℝ) ^ 4 := by ring
      linarith
    have hlt : (D : ℝ) ^ 2 * (v.natAbs : ℝ) ^ 4 < (D : ℝ) ^ 2 * (D : ℝ) := by
      have : (0 : ℝ) < (D : ℝ) ^ 3 := by positivity
      linarith
    exact lt_of_mul_lt_mul_left hlt (by positivity)
  have hv4_lt : (v.natAbs : ℝ) ^ 4 < (2 * B) ^ 4 := by
    have : 2 * B ^ 4 < (2 * B) ^ 4 := by
      have : (0 : ℝ) < B ^ 4 := by positivity
      linarith
    linarith
  refine lt_of_not_ge fun hge => ?_
  have : (2 * B) ^ 4 ≤ (v.natAbs : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) hge 4
  linarith

private lemma datum_coord_upper_bounds {B : ℝ} (hB : 2 ≤ B) {p : Rank2Pair} (d : Rank2Datum p)
    (hD_lt : (p.D : ℝ) < 2 * B ^ 4) :
    (d.v1.natAbs : ℝ) < 2 * B ∧
    (d.q2.natAbs : ℝ) < 2 * B ∧
    (d.q3.natAbs : ℝ) < 2 * B ∧
    (d.q4.natAbs : ℝ) < 2 * B ∧
    (d.M1.natAbs : ℝ) < 16 * B ^ 3 := by
  have hD_pos : 0 < p.D := by linarith [p.hD_gt]
  have hnb1 : idealNorm (Ideal.span {d.beta1}) = d.y2 * d.y3 * d.y4 := by
    rw [d.hbeta1_span, d.hy2_def, d.hy3_def, d.hy4_def]
    simp only [idealNorm, map_mul]
  have hna2 : idealNorm (Ideal.span {d.alpha2}) = d.y2 * d.y2 * d.y2 := by
    rw [d.halpha2_span, d.hy2_def]
    simp only [idealNorm, map_pow]
    ring
  have hna3 : idealNorm (Ideal.span {d.alpha3}) = d.y3 * d.y3 * d.y3 := by
    rw [d.halpha3_span, d.hy3_def]
    simp only [idealNorm, map_pow]
    ring
  have hna4 : idealNorm (Ideal.span {d.alpha4}) = d.y4 * d.y4 * d.y4 := by
    rw [d.halpha4_span, d.hy4_def]
    simp only [idealNorm, map_pow]
    ring
  have hv1 : (d.v1.natAbs : ℝ) < 2 * B :=
    natAbs_lt_two_mul_of_norm hB hD_pos hD_lt
      (datum_norm_eq d.beta1 d.u1 d.v1 _ d.hbeta1_eq hnb1) d.hy2_sq d.hy3_sq d.hy4_sq
  have hq2 : (d.q2.natAbs : ℝ) < 2 * B :=
    natAbs_lt_two_mul_of_norm hB hD_pos hD_lt
      (datum_norm_eq d.alpha2 d.w2 d.q2 _ d.halpha2_eq hna2) d.hy2_sq d.hy2_sq d.hy2_sq
  have hq3 : (d.q3.natAbs : ℝ) < 2 * B :=
    natAbs_lt_two_mul_of_norm hB hD_pos hD_lt
      (datum_norm_eq d.alpha3 d.w3 d.q3 _ d.halpha3_eq hna3) d.hy3_sq d.hy3_sq d.hy3_sq
  have hq4 : (d.q4.natAbs : ℝ) < 2 * B :=
    natAbs_lt_two_mul_of_norm hB hD_pos hD_lt
      (datum_norm_eq d.alpha4 d.w4 d.q4 _ d.halpha4_eq hna4) d.hy4_sq d.hy4_sq d.hy4_sq
  have hM1 : (d.M1.natAbs : ℝ) < 16 * B ^ 3 := by
    have htri : (d.M1.natAbs : ℝ) ≤
        (d.q2.natAbs : ℝ) * (d.q3.natAbs : ℝ) * (d.q4.natAbs : ℝ) + (d.v1.natAbs : ℝ) ^ 3 := by
      have : (d.M1.natAbs : ℝ) = |(d.q2 : ℝ) * (d.q3 : ℝ) * (d.q4 : ℝ) - (d.v1 : ℝ) ^ 3| := by
        rw [Rank2Datum.M1, natCast_natAbs_eq_abs]
        push_cast
        rfl
      rw [this]
      calc |(d.q2 : ℝ) * (d.q3 : ℝ) * (d.q4 : ℝ) - (d.v1 : ℝ) ^ 3|
          ≤ |(d.q2 : ℝ) * (d.q3 : ℝ) * (d.q4 : ℝ)| + |(d.v1 : ℝ) ^ 3| := abs_sub _ _
        _ = (d.q2.natAbs : ℝ) * (d.q3.natAbs : ℝ) * (d.q4.natAbs : ℝ) + (d.v1.natAbs : ℝ) ^ 3 := by
            simp only [abs_mul, abs_pow, ← natCast_natAbs_eq_abs]
    have hq23 : (d.q2.natAbs : ℝ) * (d.q3.natAbs : ℝ) < (2 * B) * (2 * B) :=
      mul_lt_mul'' hq2 hq3 (by positivity) (by positivity)
    have hq234 : (d.q2.natAbs : ℝ) * (d.q3.natAbs : ℝ) * (d.q4.natAbs : ℝ) <
        ((2 * B) * (2 * B)) * (2 * B) :=
      mul_lt_mul'' hq23 hq4 (by positivity) (by positivity)
    have hv13 : (d.v1.natAbs : ℝ) ^ 3 < (2 * B) ^ 3 :=
      pow_lt_pow_left₀ hv1 (by positivity) (by norm_num)
    linarith [show ((2 * B) * (2 * B)) * (2 * B) + (2 * B) ^ 3 = 16 * B ^ 3 by ring]
  exact ⟨hv1, hq2, hq3, hq4, hM1⟩

private lemma dyadPow_le_of_lt {z : ℕ} {X : ℝ} (hX : 1 < X) (hz : (z : ℝ) < X) :
    ((2 ^ dyadExp z : ℕ) : ℝ) < X := by
  by_cases h0 : z = 0
  · subst h0
    simpa [dyadExp] using hX
  · have hle : 2 ^ dyadExp z ≤ z := Nat.pow_log_le_self 2 h0
    exact lt_of_le_of_lt (by exact_mod_cast hle) hz

private lemma box_coord_upper_bounds {B : ℝ} (hB : 2 ≤ B) {p : Rank2Pair} (d : Rank2Datum p)
    (hD_lt : (p.D : ℝ) < 2 * B ^ 4) {b : BoxR1} (hb : d.toBoxR1 = b) :
    (b.V : ℝ) < 2 * B ∧
    (b.Q2' : ℝ) < 2 * B ∧
    (b.Q3' : ℝ) < 2 * B ∧
    (b.Q4' : ℝ) < 2 * B ∧
    (b.M : ℝ) < 16 * B ^ 3 := by
  rcases datum_coord_upper_bounds hB d hD_lt with ⟨hv1, hq2, hq3, hq4, hM1⟩
  have h16 : (1 : ℝ) < 16 * B ^ 3 := by
    have hsq : (4 : ℝ) ≤ B ^ 2 := by nlinarith
    nlinarith
  subst hb
  exact ⟨dyadPow_le_of_lt (by linarith) hv1,
         dyadPow_le_of_lt (by linarith) hq2,
         dyadPow_le_of_lt (by linarith) hq3,
         dyadPow_le_of_lt (by linarith) hq4,
         dyadPow_le_of_lt h16 hM1⟩

private lemma dyad_bounds_of_ne_zero {z m : ℕ} (hz : z ≠ 0) (hm : dyadExp z = m) :
    2 ^ m ≤ z ∧ z < 2 * 2 ^ m := by
  rw [← hm, dyadExp]
  refine ⟨Nat.pow_log_le_self 2 hz, ?_⟩
  have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) z
  rwa [pow_succ'] at h

private lemma rho3PrimeCount_le_three {p : ℕ} (hp : p.Prime) (C : ℤ) :
    rho3PrimeCount p C ≤ 3 := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hC : (C : ZMod p) = 0
  · rw [rho3PrimeCount_eq_card_filter]
    have hemp : Finset.univ.filter (fun r : (ZMod p)ˣ => (r : ZMod p) ^ 3 = (C : ZMod p)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro r _ hr
      rw [hC] at hr
      have h1 : (r : ZMod p) * ((r : ZMod p) * (r : ZMod p)) = 0 := by rw [← hr]; ring
      rcases mul_eq_zero.mp h1 with hr0 | h2
      · exact Units.ne_zero r hr0
      · rcases mul_eq_zero.mp h2 with hr0 | hr0 <;> exact Units.ne_zero r hr0
    rw [hemp, Finset.card_empty]
    omega
  · unfold rho3PrimeCount
    let U : (ZMod p)ˣ := Units.mk0 (C : ZMod p) hC
    have hcard_eq :
        Nat.card {r : (ZMod p)ˣ // (r : ZMod p) ^ 3 = (C : ZMod p)} =
        Nat.card {r : (ZMod p)ˣ // r ^ 3 = U} := by
      refine Nat.card_congr
        { toFun := fun ⟨r, hr⟩ => ⟨r, Units.ext (by simpa [U] using hr)⟩
          invFun := fun ⟨r, hr⟩ => ⟨r, by simpa [U] using congrArg Units.val hr⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hcard_eq]
    have hgen : ∀ (m : ℕ), m = p ^ 1 → ∀ (V : (ZMod m)ˣ),
        Nat.card {x : (ZMod m)ˣ // x ^ 3 = V} ≤ 3 := by
      rintro _ rfl V
      exact (card_unit_cube_roots_prime_pow hp le_rfl V).1
    exact hgen p (pow_one p).symm U

private lemma rho3Count_le_three_pow_omega (m : ℕ) (C : ℤ) :
    rho3Count m C ≤ 3 ^ smallOmega m := by
  unfold rho3Count smallOmega
  calc ∏ p ∈ m.primeFactors.filter (fun p => p % 3 = 1), rho3PrimeCount p C
      ≤ ∏ _p ∈ m.primeFactors.filter (fun p => p % 3 = 1), 3 :=
        Finset.prod_le_prod' fun p hp =>
          rho3PrimeCount_le_three (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1 C
    _ = 3 ^ (m.primeFactors.filter (fun p => p % 3 = 1)).card := by simp
    _ ≤ 3 ^ m.primeFactors.card :=
        Nat.pow_le_pow_right (by norm_num) (Finset.card_filter_le _ _)

private lemma datum_Mbad_dvd_M1 {p : Rank2Pair} (d : Rank2Datum p) (hM1 : d.M1 ≠ 0) :
    d.Mbad ∣ d.M1.natAbs := by
  have heq : d.Mbad = ∏ q ∈ d.badPrimes, q ^ (d.M1.natAbs.factorization q) := by
    unfold Rank2Datum.Mbad BadPrimeSpec.Mbad
    rw [d.badPrimeSpec_primes]
    refine Finset.prod_congr rfl fun q hq => ?_
    rw [d.badPrimeSpec_tau hq]
    rfl
  rw [heq]
  have hdvd : (∏ q ∈ d.badPrimes, q ^ (d.M1.natAbs.factorization q)) ∣
      ∏ q ∈ d.M1.natAbs.primeFactors, q ^ (d.M1.natAbs.factorization q) :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  have hself : ∏ q ∈ d.M1.natAbs.primeFactors, q ^ (d.M1.natAbs.factorization q) = d.M1.natAbs := by
    have h := Nat.prod_factorization_pow_eq_self (Int.natAbs_ne_zero.mpr hM1)
    simpa [Finsupp.prod] using h
  rwa [hself] at hdvd

private lemma rho3_mul_three_omega_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (B : ℝ), 2 ≤ B →
        ∀ {p : Rank2Pair} (d : Rank2Datum p),
          d.M1 ≠ 0 →
          (d.M1.natAbs : ℝ) < 32 * B ^ 3 →
          (rho3Count d.Mgood (d.q3 * d.q2 ^ 2) : ℝ) * (3 : ℝ) ^ (smallOmega d.Mbad) ≤
            C * B ^ (1 / 1000 : ℝ) := by
  rcases tau_le_const_mul_rpow (1 / 12000 : ℝ) (by norm_num) with ⟨Cτ, hCτ_pos, hCτ⟩
  refine ⟨(Cτ * (32 : ℝ) ^ (1 / 12000 : ℝ)) ^ 4, by positivity, fun B hB p d hM1 hM1_lt => ?_⟩
  have hM1_pos : 1 ≤ d.M1.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hM1)
  have hMbad_dvd : d.Mbad ∣ d.M1.natAbs := datum_Mbad_dvd_M1 d hM1
  have hMgood_dvd : d.Mgood ∣ d.M1.natAbs := Nat.div_dvd_of_dvd hMbad_dvd
  have hsub_bad : d.Mbad.primeFactors ⊆ d.M1.natAbs.primeFactors :=
    Nat.primeFactors_mono hMbad_dvd (by omega)
  have hsub_good : d.Mgood.primeFactors ⊆ d.M1.natAbs.primeFactors :=
    Nat.primeFactors_mono hMgood_dvd (by omega)
  have hnat : rho3Count d.Mgood (d.q3 * d.q2 ^ 2) * 3 ^ smallOmega d.Mbad ≤
      tau d.M1.natAbs ^ 4 := by
    calc rho3Count d.Mgood (d.q3 * d.q2 ^ 2) * 3 ^ smallOmega d.Mbad
        ≤ 3 ^ smallOmega d.Mgood * 3 ^ smallOmega d.Mbad :=
          Nat.mul_le_mul_right _ (rho3Count_le_three_pow_omega _ _)
      _ ≤ 3 ^ smallOmega d.M1.natAbs * 3 ^ smallOmega d.M1.natAbs :=
          Nat.mul_le_mul
            (Nat.pow_le_pow_right (by norm_num) (Finset.card_le_card hsub_good))
            (Nat.pow_le_pow_right (by norm_num) (Finset.card_le_card hsub_bad))
      _ = 9 ^ smallOmega d.M1.natAbs := by rw [← mul_pow]; norm_num
      _ ≤ tau d.M1.natAbs ^ 4 :=
          pow_omega_le_tau_pow.1 d.M1.natAbs 9 4 hM1_pos (by norm_num) (by norm_num)
  have hreal : (rho3Count d.Mgood (d.q3 * d.q2 ^ 2) : ℝ) * (3 : ℝ) ^ (smallOmega d.Mbad) ≤
      (tau d.M1.natAbs : ℝ) ^ 4 := by
    exact_mod_cast hnat
  have htau1 : (tau d.M1.natAbs : ℝ) ≤ Cτ * (d.M1.natAbs : ℝ) ^ (1 / 12000 : ℝ) :=
    hCτ d.M1.natAbs hM1_pos
  have htau2 : (d.M1.natAbs : ℝ) ^ (1 / 12000 : ℝ) ≤ (32 * B ^ 3) ^ (1 / 12000 : ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hM1_lt.le (by norm_num)
  have htau3 : (32 * B ^ 3) ^ (1 / 12000 : ℝ) =
      (32 : ℝ) ^ (1 / 12000 : ℝ) * B ^ (1 / 4000 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast B 3,
      ← Real.rpow_mul (by linarith)]
    norm_num
  have htau4 : (tau d.M1.natAbs : ℝ) ≤
      (Cτ * (32 : ℝ) ^ (1 / 12000 : ℝ)) * B ^ (1 / 4000 : ℝ) := by
    calc (tau d.M1.natAbs : ℝ)
        ≤ Cτ * (32 * B ^ 3) ^ (1 / 12000 : ℝ) :=
          htau1.trans (mul_le_mul_of_nonneg_left htau2 hCτ_pos.le)
      _ = (Cτ * (32 : ℝ) ^ (1 / 12000 : ℝ)) * B ^ (1 / 4000 : ℝ) := by rw [htau3]; ring
  have hpow4 := pow_le_pow_left₀ (Nat.cast_nonneg _) htau4 4
  have hBpow : (B ^ (1 / 4000 : ℝ)) ^ (4 : ℕ) = B ^ (1 / 1000 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  calc (rho3Count d.Mgood (d.q3 * d.q2 ^ 2) : ℝ) * (3 : ℝ) ^ (smallOmega d.Mbad)
      ≤ (tau d.M1.natAbs : ℝ) ^ 4 := hreal
    _ ≤ ((Cτ * (32 : ℝ) ^ (1 / 12000 : ℝ)) * B ^ (1 / 4000 : ℝ)) ^ 4 := hpow4
    _ = (Cτ * (32 : ℝ) ^ (1 / 12000 : ℝ)) ^ 4 * B ^ (1 / 1000 : ℝ) := by
        rw [mul_pow, hBpow]

private lemma s2_prod_ge_Eext (S : BadPrimeSpec) :
    (S.Eext : ℝ) ≤
      ∏ p ∈ S.primes,
        (p : ℝ) ^ ((S.tau p).s2 - (S.tau p).a + (if p ∣ S.Plin then (1 : ℕ) else 0)) := by
  unfold BadPrimeSpec.Eext
  rw [Nat.cast_prod]
  refine Finset.prod_le_prod₀ (fun p _ => by positivity) fun p hp => ?_
  rw [Nat.cast_pow]
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (S.prime_of_mem_primes hp).one_le
  have hexp : (S.tau p).extra ≤
      (S.tau p).s2 - (S.tau p).a + (if p ∣ S.Plin then (1 : ℕ) else 0) := by
    unfold LocalType.s2
    omega
  exact pow_le_pow_right₀ hp1 hexp

private lemma s3_prod_ge_Eext_cube_div_A0 {S : BadPrimeSpec} (hS : S.IsValid) :
    (S.Eext : ℝ) ^ 3 / (S.A0 : ℝ) ≤
      ∏ p ∈ S.primes,
        (p : ℝ) ^ ((S.tau p).s3 - ((S.tau p).a : ℤ) + (if p ∣ S.Plin then (1 : ℤ) else 0)) := by
  have hlhs : (S.Eext : ℝ) ^ 3 / (S.A0 : ℝ) =
      ∏ p ∈ S.primes, (p : ℝ) ^ (3 * ((S.tau p).extra : ℤ) - ((S.tau p).a : ℤ)) := by
    unfold BadPrimeSpec.Eext BadPrimeSpec.A0
    rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_pow, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (S.prime_of_mem_primes hp).ne_zero
    rw [zpow_sub₀ hp0, show (3 : ℤ) * ((S.tau p).extra : ℤ) = ((3 * (S.tau p).extra : ℕ) : ℤ) by push_cast; rfl,
      zpow_natCast, zpow_natCast, Nat.cast_pow, Nat.cast_pow, ← pow_mul, mul_comm]
  rw [hlhs]
  refine Finset.prod_le_prod₀ (fun p _ => by positivity) fun p hp => ?_
  have hpr : p.Prime := S.prime_of_mem_primes hp
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.one_le
  have hv : (S.tau p).IsValid p := hS p hp
  have hs3 := (s3_ge_ceil_sixth hpr).1 (S.tau p) hv
  have hceil_nonneg : (0 : ℤ) ≤ Int.ceil (((S.tau p).e : ℝ) / 6) :=
    Int.ceil_nonneg (by positivity)
  have hif : (0 : ℤ) ≤ (if p ∣ S.Plin then (1 : ℤ) else 0) := by
    split_ifs <;> omega
  have hexp : 3 * ((S.tau p).extra : ℤ) - ((S.tau p).a : ℤ) ≤
      (S.tau p).s3 - ((S.tau p).a : ℤ) + (if p ∣ S.Plin then (1 : ℤ) else 0) := by
    linarith [hs3.1]
  exact zpow_le_zpow_right₀ hp1 hexp

private lemma exists_mul_eq_of_dvd_mul {m a b : ℕ} (hm : 1 ≤ m) (hd : m ∣ a * b) :
    ∃ d1 d2 : ℕ, 1 ≤ d1 ∧ 1 ≤ d2 ∧ d1 * d2 = m ∧ d1 ∣ a ∧ d2 ∣ b := by
  let d1 := Nat.gcd m a
  have hd1_m : d1 ∣ m := Nat.gcd_dvd_left m a
  have hd1_a : d1 ∣ a := Nat.gcd_dvd_right m a
  have hd1_pos : 0 < d1 := Nat.pos_of_dvd_of_pos hd1_m (by omega)
  let d2 := m / d1
  have hmul : d1 * d2 = m := Nat.mul_div_cancel' hd1_m
  have hd2_pos : 0 < d2 := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at hmul
    omega
  have hcop : Nat.Coprime d2 (a / d1) := Nat.coprime_div_gcd_div_gcd hd1_pos
  have hd2_dvd : d2 ∣ (a / d1) * b := by
    have h1 : d1 * d2 ∣ d1 * ((a / d1) * b) := by
      rw [hmul, ← mul_assoc, Nat.mul_div_cancel' hd1_a]
      exact hd
    exact (Nat.mul_dvd_mul_iff_left hd1_pos).mp h1
  exact ⟨d1, d2, hd1_pos, hd2_pos, hmul, hd1_a, hcop.dvd_of_dvd_mul_left hd2_dvd⟩

private def fact4 (m : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (m.divisors ×ˢ m.divisors ×ˢ m.divisors ×ˢ m.divisors).filter
    (fun d => d.1 * d.2.1 * d.2.2.1 * d.2.2.2 = m)

private lemma mem_fact4_iff {m : ℕ} (hm : 1 ≤ m) (d : ℕ × ℕ × ℕ × ℕ) :
    d ∈ fact4 m ↔
      1 ≤ d.1 ∧ 1 ≤ d.2.1 ∧ 1 ≤ d.2.2.1 ∧ 1 ≤ d.2.2.2 ∧
      d.1 * d.2.1 * d.2.2.1 * d.2.2.2 = m := by
  unfold fact4
  simp only [Finset.mem_filter, Finset.mem_product, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨⟨h1, _⟩, ⟨h2, _⟩, ⟨h3, _⟩, ⟨h4, _⟩⟩, hmul⟩
    exact ⟨Nat.pos_of_dvd_of_pos h1 (by omega),
           Nat.pos_of_dvd_of_pos h2 (by omega),
           Nat.pos_of_dvd_of_pos h3 (by omega),
           Nat.pos_of_dvd_of_pos h4 (by omega),
           hmul⟩
  · rintro ⟨_, _, _, _, hmul⟩
    have hm0 : m ≠ 0 := by omega
    refine ⟨⟨⟨⟨d.2.1 * d.2.2.1 * d.2.2.2, by linarith⟩, hm0⟩,
             ⟨⟨d.1 * d.2.2.1 * d.2.2.2, by linarith⟩, hm0⟩,
             ⟨⟨d.1 * d.2.1 * d.2.2.2, by linarith⟩, hm0⟩,
             ⟨⟨d.1 * d.2.1 * d.2.2.1, by linarith⟩, hm0⟩⟩,
            hmul⟩

private lemma exists_mem_fact4_of_dvd {m a1 a2 a3 a4 : ℕ} (hm : 1 ≤ m)
    (hd : m ∣ a1 * a2 * a3 * a4) :
    ∃ d ∈ fact4 m, d.1 ∣ a1 ∧ d.2.1 ∣ a2 ∧ d.2.2.1 ∣ a3 ∧ d.2.2.2 ∣ a4 := by
  rcases exists_mul_eq_of_dvd_mul hm hd with ⟨m123, d4, hm123, hd4, hmul4, hd123, h4⟩
  rcases exists_mul_eq_of_dvd_mul hm123 hd123 with ⟨m12, d3, hm12, hd3, hmul3, hd12, h3⟩
  rcases exists_mul_eq_of_dvd_mul hm12 hd12 with ⟨d1, d2, hd1, hd2, hmul2, h1, h2⟩
  refine ⟨(d1, d2, d3, d4), (mem_fact4_iff hm _).mpr ⟨hd1, hd2, hd3, hd4, ?_⟩, h1, h2, h3, h4⟩
  rw [hmul2, hmul3, hmul4]

private lemma card_fact4_le_tau_cube {m : ℕ} (hm : 1 ≤ m) :
    (fact4 m).card ≤ tau m ^ 3 := by
  have htauK : tauK 4 m =
      Set.ncard {g : Fin 4 → ℕ | (∀ i : Fin 4, 1 ≤ g i) ∧ (∏ i : Fin 4, g i) = m} :=
    pow_omega_le_tau_pow.2.2.2.2.2 m 4 hm (by norm_num)
  let f : ℕ × ℕ × ℕ × ℕ → (Fin 4 → ℕ) := fun d => ![d.1, d.2.1, d.2.2.1, d.2.2.2]
  have hf_inj : Function.Injective f := by
    rintro ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩ h
    have h0 : a1 = b1 := congrFun h 0
    have h1 : a2 = b2 := congrFun h 1
    have h2 : a3 = b3 := congrFun h 2
    have h3 : a4 = b4 := congrFun h 3
    simp [h0, h1, h2, h3]
  have himg : f '' (fact4 m : Set (ℕ × ℕ × ℕ × ℕ)) =
      {g : Fin 4 → ℕ | (∀ i : Fin 4, 1 ≤ g i) ∧ (∏ i : Fin 4, g i) = m} := by
    ext g
    simp only [Set.mem_image, Finset.mem_coe, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨d, hd, rfl⟩
      rcases (mem_fact4_iff hm d).mp hd with ⟨h1, h2, h3, h4, hmul⟩
      refine ⟨fun i => by fin_cases i <;> simpa [f], ?_⟩
      simpa [f, Fin.prod_univ_four, mul_assoc] using hmul
    · rintro ⟨hge, hprod⟩
      refine ⟨(g 0, g 1, g 2, g 3), (mem_fact4_iff hm _).mpr ⟨hge 0, hge 1, hge 2, hge 3, ?_⟩, ?_⟩
      · simpa [Fin.prod_univ_four, mul_assoc] using hprod
      · ext i
        fin_cases i <;> rfl
  have hcard : (fact4 m).card = tauK 4 m := by
    rw [htauK, ← himg, Set.ncard_image_of_injective _ hf_inj, Set.ncard_coe_finset]
  rw [hcard]
  exact pow_omega_le_tau_pow.2.2.2.2.1 m 4 hm (by norm_num)

private lemma card_fact4_sq_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (B : ℝ), 2 ≤ B →
        ∀ (D0 : ℕ), 1 ≤ D0 → (D0 : ℝ) ≤ 2 * B ^ 2 →
          ((fact4 (D0 ^ 2)).card : ℝ) ≤ C * B ^ (1 / 1000 : ℝ) := by
  rcases tau_le_const_mul_rpow (1 / 12000 : ℝ) (by norm_num) with ⟨Cτ, hCτ_pos, hCτ⟩
  refine ⟨(Cτ * (4 : ℝ) ^ (1 / 12000 : ℝ)) ^ 3, by positivity, fun B hB D0 hD0 hD0_le => ?_⟩
  have hsq_pos : 1 ≤ D0 ^ 2 := by nlinarith
  have hsq_le : ((D0 ^ 2 : ℕ) : ℝ) ≤ 4 * B ^ 4 := by
    push_cast
    nlinarith
  have h1 : ((fact4 (D0 ^ 2)).card : ℝ) ≤ (tau (D0 ^ 2) : ℝ) ^ 3 := by
    exact_mod_cast card_fact4_le_tau_cube hsq_pos
  have h2 : (tau (D0 ^ 2) : ℝ) ≤ Cτ * ((D0 ^ 2 : ℕ) : ℝ) ^ (1 / 12000 : ℝ) :=
    hCτ (D0 ^ 2) hsq_pos
  have h3 : ((D0 ^ 2 : ℕ) : ℝ) ^ (1 / 12000 : ℝ) ≤ (4 * B ^ 4) ^ (1 / 12000 : ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hsq_le (by norm_num)
  have h4 : (4 * B ^ 4) ^ (1 / 12000 : ℝ) =
      (4 : ℝ) ^ (1 / 12000 : ℝ) * B ^ (1 / 3000 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast B 4,
      ← Real.rpow_mul (by linarith)]
    norm_num
  have h5 : (tau (D0 ^ 2) : ℝ) ≤
      (Cτ * (4 : ℝ) ^ (1 / 12000 : ℝ)) * B ^ (1 / 3000 : ℝ) := by
    calc (tau (D0 ^ 2) : ℝ)
        ≤ Cτ * (4 * B ^ 4) ^ (1 / 12000 : ℝ) :=
          h2.trans (mul_le_mul_of_nonneg_left h3 hCτ_pos.le)
      _ = (Cτ * (4 : ℝ) ^ (1 / 12000 : ℝ)) * B ^ (1 / 3000 : ℝ) := by rw [h4]; ring
  have hBpow : (B ^ (1 / 3000 : ℝ)) ^ (3 : ℕ) = B ^ (1 / 1000 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  calc ((fact4 (D0 ^ 2)).card : ℝ)
      ≤ (tau (D0 ^ 2) : ℝ) ^ 3 := h1
    _ ≤ ((Cτ * (4 : ℝ) ^ (1 / 12000 : ℝ)) * B ^ (1 / 3000 : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) h5 3
    _ = (Cτ * (4 : ℝ) ^ (1 / 12000 : ℝ)) ^ 3 * B ^ (1 / 1000 : ℝ) := by
        rw [mul_pow, hBpow]

private lemma card_int_mul_mem_Icc_le (A L U : ℤ) (W : ℕ) (hA : A ≠ 0) (hLU : U - L ≤ (W : ℤ)) :
    Set.Finite {z : ℤ | L ≤ A * z ∧ A * z ≤ U} ∧
    Set.ncard {z : ℤ | L ≤ A * z ∧ A * z ≤ U} ≤ W / A.natAbs + 1 := by
  classical
  let S : Set ℤ := {z : ℤ | L ≤ A * z ∧ A * z ≤ U}
  let K : ℤ := (max L.natAbs U.natAbs : ℤ)
  have hApos : 0 < A.natAbs := Int.natAbs_pos.mpr hA
  have hsub : S ⊆ (Finset.Icc (-K) K : Set ℤ) := by
    intro z hz
    simp only [Finset.mem_coe, Finset.mem_Icc]
    have hAz : (A * z).natAbs ≤ max L.natAbs U.natAbs := by
      rcases hz with ⟨h1, h2⟩
      omega
    have hle : z.natAbs ≤ A.natAbs * z.natAbs := Nat.le_mul_of_pos_left z.natAbs hApos
    rw [← Int.natAbs_mul] at hle
    have hzK : z.natAbs ≤ max L.natAbs U.natAbs := hle.trans hAz
    omega
  have hfin : S.Finite := (Finset.finite_toSet _).subset hsub
  refine ⟨hfin, ?_⟩
  let F : Finset ℤ := hfin.toFinset
  rw [Set.ncard_eq_toFinset_card S hfin]
  change F.card ≤ W / A.natAbs + 1
  by_cases hne : F.Nonempty
  · let z1 : ℤ := F.min' hne
    let z2 : ℤ := F.max' hne
    have hz1 : z1 ∈ S := hfin.mem_toFinset.mp (F.min'_mem hne)
    have hz2 : z2 ∈ S := hfin.mem_toFinset.mp (F.max'_mem hne)
    have hz12 : z1 ≤ z2 := F.min'_le z2 (F.max'_mem hne)
    have hFsub : F ⊆ Finset.Icc z1 z2 := fun z hz =>
      Finset.mem_Icc.mpr ⟨F.min'_le z hz, F.le_max' z hz⟩
    have hdiff : (A * (z2 - z1)).natAbs ≤ W := by
      have : A * (z2 - z1) = A * z2 - A * z1 := by ring
      rw [this]
      rcases hz1 with ⟨h1l, h1u⟩
      rcases hz2 with ⟨h2l, h2u⟩
      omega
    rw [Int.natAbs_mul] at hdiff
    have hq : (z2 - z1).natAbs ≤ W / A.natAbs :=
      (Nat.le_div_iff_mul_le hApos).mpr (by rw [mul_comm]; exact hdiff)
    calc F.card
        ≤ (Finset.Icc z1 z2).card := Finset.card_le_card hFsub
      _ = (z2 + 1 - z1).toNat := Int.card_Icc z1 z2
      _ ≤ W / A.natAbs + 1 := by
          generalize W / A.natAbs = q at hq ⊢
          omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

private def v1Set (V d1 : ℕ) : Finset ℤ :=
  (Finset.Ico (V : ℤ) (2 * (V : ℤ))).filter (fun v => d1 ∣ v.natAbs)

private def qjSet (Q d : ℕ) : Finset ℤ :=
  (Finset.Icc (-(2 * (Q : ℤ))) (2 * (Q : ℤ))).filter
    (fun q => Q ≤ q.natAbs ∧ q.natAbs < 2 * Q ∧ d ∣ q.natAbs)

private lemma card_v1Set_le {V d1 : ℕ} (_hV : 1 ≤ V) (hd1 : 1 ≤ d1) :
    ((v1Set V d1).card : ℝ) ≤ 2 * (V : ℝ) / (d1 : ℝ) := by
  have hsub : v1Set V d1 ⊆
      (Finset.Icc 1 ((2 * V) / d1)).image (fun k => ((d1 * k : ℕ) : ℤ)) := by
    intro v hv
    simp only [v1Set, Finset.mem_filter, Finset.mem_Ico] at hv
    rcases hv with ⟨⟨hvL, hvU⟩, hdvd⟩
    refine Finset.mem_image.mpr ⟨v.natAbs / d1, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (by omega)
    · exact Nat.div_le_div_right (by omega)
    · rw [Nat.mul_div_cancel' hdvd]
      omega
  have hnat : (v1Set V d1).card ≤ (2 * V) / d1 := by
    calc (v1Set V d1).card
        ≤ ((Finset.Icc 1 ((2 * V) / d1)).image (fun k => ((d1 * k : ℕ) : ℤ))).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.Icc 1 ((2 * V) / d1)).card := Finset.card_image_le
      _ = (2 * V) / d1 := by simp
  calc ((v1Set V d1).card : ℝ)
      ≤ (((2 * V) / d1 : ℕ) : ℝ) := by exact_mod_cast hnat
    _ ≤ ((2 * V : ℕ) : ℝ) / (d1 : ℝ) := Nat.cast_div_le
    _ = 2 * (V : ℝ) / (d1 : ℝ) := by push_cast; rfl

private lemma card_qjSet_le {Q d : ℕ} (_hQ : 1 ≤ Q) (hd : 1 ≤ d) :
    ((qjSet Q d).card : ℝ) ≤ 4 * (Q : ℝ) / (d : ℝ) := by
  let I := Finset.Icc 1 ((2 * Q) / d)
  have hsub : qjSet Q d ⊆
      I.image (fun k => ((d * k : ℕ) : ℤ)) ∪ I.image (fun k => -((d * k : ℕ) : ℤ)) := by
    intro q hq
    simp only [qjSet, Finset.mem_filter, Finset.mem_Icc] at hq
    rcases hq with ⟨_, hqL, hqU, hdvd⟩
    have hk : q.natAbs / d ∈ I := Finset.mem_Icc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (by omega),
       Nat.div_le_div_right (by omega)⟩
    have hmul : d * (q.natAbs / d) = q.natAbs := Nat.mul_div_cancel' hdvd
    rw [Finset.mem_union]
    rcases Int.natAbs_eq q with hpos | hneg
    · exact Or.inl (Finset.mem_image.mpr ⟨q.natAbs / d, hk, by rw [hmul, ← hpos]⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨q.natAbs / d, hk, by rw [hmul, ← hneg]⟩)
  have hnat : (qjSet Q d).card ≤ 2 * ((2 * Q) / d) := by
    calc (qjSet Q d).card
        ≤ (I.image (fun k => ((d * k : ℕ) : ℤ)) ∪
            I.image (fun k => -((d * k : ℕ) : ℤ))).card := Finset.card_le_card hsub
      _ ≤ (I.image (fun k => ((d * k : ℕ) : ℤ))).card +
            (I.image (fun k => -((d * k : ℕ) : ℤ))).card := Finset.card_union_le _ _
      _ ≤ I.card + I.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * ((2 * Q) / d) := by simp [I, two_mul]
  calc ((qjSet Q d).card : ℝ)
      ≤ 2 * (((2 * Q) / d : ℕ) : ℝ) := by exact_mod_cast hnat
    _ ≤ 2 * (((2 * Q : ℕ) : ℝ) / (d : ℝ)) :=
        mul_le_mul_of_nonneg_left Nat.cast_div_le (by norm_num)
    _ = 4 * (Q : ℝ) / (d : ℝ) := by push_cast; ring

private def qTuples (b : BoxR1) (d1 d2 d3 d4 : ℕ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  (v1Set b.V d1 ×ˢ qjSet b.Q2' d2 ×ˢ qjSet b.Q3' d3 ×ˢ qjSet b.Q4' d4).filter
    (fun t =>
      b.M ≤ (t.2.1 * t.2.2.1 * t.2.2.2 - t.1 ^ 3).natAbs ∧
      (t.2.1 * t.2.2.1 * t.2.2.2 - t.1 ^ 3).natAbs < 2 * b.M)

private lemma box_scales_pos (b : BoxR1) :
    1 ≤ b.V ∧ 1 ≤ b.Q2' ∧ 1 ≤ b.Q3' ∧ 1 ≤ b.Q4' ∧ 1 ≤ b.M :=
  ⟨Nat.one_le_two_pow, Nat.one_le_two_pow, Nat.one_le_two_pow,
   Nat.one_le_two_pow, Nat.one_le_two_pow⟩

private lemma card_qTuples_direct_le (b : BoxR1) {D0 : ℕ} {d : ℕ × ℕ × ℕ × ℕ}
    (hD0 : 1 ≤ D0) (hd : d ∈ fact4 (D0 ^ 2)) :
    ((qTuples b d.1 d.2.1 d.2.2.1 d.2.2.2).card : ℝ) ≤
      128 * (b.V : ℝ) * (b.Q2' : ℝ) * (b.Q3' : ℝ) * (b.Q4' : ℝ) / (D0 : ℝ) ^ 2 := by
  rcases box_scales_pos b with ⟨hV, hQ2, hQ3, hQ4, _⟩
  rcases (mem_fact4_iff (by nlinarith : 1 ≤ D0 ^ 2) d).mp hd with ⟨hd1, hd2, hd3, hd4, hmul⟩
  have hnat : (qTuples b d.1 d.2.1 d.2.2.1 d.2.2.2).card ≤
      (v1Set b.V d.1).card * (qjSet b.Q2' d.2.1).card *
      (qjSet b.Q3' d.2.2.1).card * (qjSet b.Q4' d.2.2.2).card := by
    calc (qTuples b d.1 d.2.1 d.2.2.1 d.2.2.2).card
        ≤ (v1Set b.V d.1 ×ˢ qjSet b.Q2' d.2.1 ×ˢ
            qjSet b.Q3' d.2.2.1 ×ˢ qjSet b.Q4' d.2.2.2).card :=
          Finset.card_filter_le _ _
      _ = (v1Set b.V d.1).card * (qjSet b.Q2' d.2.1).card *
            (qjSet b.Q3' d.2.2.1).card * (qjSet b.Q4' d.2.2.2).card := by
          simp only [Finset.card_product]
          ring
  have h1 := card_v1Set_le hV hd1
  have h2 := card_qjSet_le hQ2 hd2
  have h3 := card_qjSet_le hQ3 hd3
  have h4 := card_qjSet_le hQ4 hd4
  have hmulR : (d.1 : ℝ) * (d.2.1 : ℝ) * (d.2.2.1 : ℝ) * (d.2.2.2 : ℝ) = (D0 : ℝ) ^ 2 := by
    exact_mod_cast hmul
  calc ((qTuples b d.1 d.2.1 d.2.2.1 d.2.2.2).card : ℝ)
      ≤ ((v1Set b.V d.1).card : ℝ) * ((qjSet b.Q2' d.2.1).card : ℝ) *
          ((qjSet b.Q3' d.2.2.1).card : ℝ) * ((qjSet b.Q4' d.2.2.2).card : ℝ) := by
        exact_mod_cast hnat
    _ ≤ (2 * (b.V : ℝ) / (d.1 : ℝ)) * (4 * (b.Q2' : ℝ) / (d.2.1 : ℝ)) *
          (4 * (b.Q3' : ℝ) / (d.2.2.1 : ℝ)) * (4 * (b.Q4' : ℝ) / (d.2.2.2 : ℝ)) := by
        gcongr
    _ = 128 * (b.V : ℝ) * (b.Q2' : ℝ) * (b.Q3' : ℝ) * (b.Q4' : ℝ) /
          ((d.1 : ℝ) * (d.2.1 : ℝ) * (d.2.2.1 : ℝ) * (d.2.2.2 : ℝ)) := by ring
    _ = 128 * (b.V : ℝ) * (b.Q2' : ℝ) * (b.Q3' : ℝ) * (b.Q4' : ℝ) / (D0 : ℝ) ^ 2 := by
        rw [hmulR]

private lemma card_qTuples_M_le (b : BoxR1) {D0 : ℕ} {d : ℕ × ℕ × ℕ × ℕ}
    (hD0 : 1 ≤ D0) (hd : d ∈ fact4 (D0 ^ 2))
    (hd4_le : (d.2.2.2 : ℝ) ≤ (b.M : ℝ) / ((b.Q2' : ℝ) * (b.Q3' : ℝ))) :
    ((qTuples b d.1 d.2.1 d.2.2.1 d.2.2.2).card : ℝ) ≤
      128 * (b.V : ℝ) * (b.M : ℝ) / (D0 : ℝ) ^ 2 := by
  classical
  rcases box_scales_pos b with ⟨hV, hQ2, hQ3, hQ4, hM⟩
  rcases (mem_fact4_iff (by nlinarith : 1 ≤ D0 ^ 2) d).mp hd with ⟨hd1, hd2, hd3, hd4, hmul⟩
  let P3 := v1Set b.V d.1 ×ˢ qjSet b.Q2' d.2.1 ×ˢ qjSet b.Q3' d.2.2.1
  let fib : ℤ × ℤ × ℤ → Finset ℤ := fun x =>
    (qjSet b.Q4' d.2.2.2).filter (fun q4 =>
      b.M ≤ (x.2.1 * x.2.2 * q4 - x.1 ^ 3).natAbs ∧
      (x.2.1 * x.2.2 * q4 - x.1 ^ 3).natAbs < 2 * b.M)
  have hsub : qTuples b d.1 d.2.1 d.2.2.1 d.2.2.2 ⊆
      P3.biUnion (fun x => (fib x).image (fun q4 => (x.1, x.2.1, x.2.2, q4))) := by
    intro t ht
    simp only [qTuples, Finset.mem_filter, Finset.mem_product] at ht
    rcases ht with ⟨⟨hv1, hq2, hq3, hq4⟩, hML, hMU⟩
    refine Finset.mem_biUnion.mpr ⟨(t.1, t.2.1, t.2.2.1),
      Finset.mem_product.mpr ⟨hv1, Finset.mem_product.mpr ⟨hq2, hq3⟩⟩,
      Finset.mem_image.mpr ⟨t.2.2.2, Finset.mem_filter.mpr ⟨hq4, hML, hMU⟩, rfl⟩⟩
  have hfib_le : ∀ x ∈ P3,
      ((fib x).card : ℝ) ≤ 4 * (b.M : ℝ) / ((b.Q2' : ℝ) * (b.Q3' : ℝ) * (d.2.2.2 : ℝ)) := by
    intro x hx
    simp only [P3, Finset.mem_product, qjSet, Finset.mem_filter] at hx
    rcases hx with ⟨_, ⟨_, hq2L, _, _⟩, ⟨_, hq3L, _, _⟩⟩
    let A : ℤ := x.2.1 * x.2.2 * (d.2.2.2 : ℤ)
    let C : ℤ := x.1 ^ 3
    have hA_abs : b.Q2' * b.Q3' * d.2.2.2 ≤ A.natAbs := by
      have : A.natAbs = x.2.1.natAbs * x.2.2.natAbs * d.2.2.2 := by
        simp [A, Int.natAbs_mul]
      rw [this]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hq2L hq3L)
    have hA_ne : A ≠ 0 := by
      intro h0
      rw [h0, Int.natAbs_zero] at hA_abs
      have : 0 < b.Q2' * b.Q3' * d.2.2.2 := by positivity
      omega
    let Spos : Set ℤ := {z : ℤ | C + (b.M : ℤ) ≤ A * z ∧ A * z ≤ C + 2 * (b.M : ℤ) - 1}
    let Sneg : Set ℤ := {z : ℤ | C - 2 * (b.M : ℤ) + 1 ≤ A * z ∧ A * z ≤ C - (b.M : ℤ)}
    have hpos := card_int_mul_mem_Icc_le A (C + (b.M : ℤ)) (C + 2 * (b.M : ℤ) - 1) b.M hA_ne
      (by omega)
    have hneg := card_int_mul_mem_Icc_le A (C - 2 * (b.M : ℤ) + 1) (C - (b.M : ℤ)) b.M hA_ne
      (by omega)
    have himg_sub : (fib x : Set ℤ) ⊆ (fun z : ℤ => (d.2.2.2 : ℤ) * z) '' (Spos ∪ Sneg) := by
      intro q4 hq4
      simp only [Finset.mem_coe, fib, qjSet, Finset.mem_filter] at hq4
      rcases hq4 with ⟨⟨_, _, _, hdvd4⟩, hML, hMU⟩
      rcases Int.natCast_dvd.mpr hdvd4 with ⟨z, rfl⟩
      refine ⟨z, ?_, rfl⟩
      have hAz : x.2.1 * x.2.2 * ((d.2.2.2 : ℤ) * z) - x.1 ^ 3 = A * z - C := by
        dsimp [A, C]; ring
      rw [hAz] at hML hMU
      by_cases hsign : 0 ≤ A * z - C
      · left; exact ⟨by omega, by omega⟩
      · right; exact ⟨by omega, by omega⟩
    have hcard_nat : (fib x).card ≤ 2 * (b.M / A.natAbs + 1) := by
      calc (fib x).card
          = (fib x : Set ℤ).ncard := (Set.ncard_coe_finset _).symm
        _ ≤ ((fun z : ℤ => (d.2.2.2 : ℤ) * z) '' (Spos ∪ Sneg)).ncard :=
            Set.ncard_le_ncard himg_sub ((hpos.1.union hneg.1).image _)
        _ ≤ (Spos ∪ Sneg).ncard := Set.ncard_image_le (hpos.1.union hneg.1)
        _ ≤ Spos.ncard + Sneg.ncard := Set.ncard_union_le Spos Sneg
        _ ≤ (b.M / A.natAbs + 1) + (b.M / A.natAbs + 1) := Nat.add_le_add hpos.2 hneg.2
        _ = 2 * (b.M / A.natAbs + 1) := by ring
    have hA_absR : (b.Q2' : ℝ) * (b.Q3' : ℝ) * (d.2.2.2 : ℝ) ≤ (A.natAbs : ℝ) := by
      exact_mod_cast hA_abs
    have hdiv1 : ((b.M / A.natAbs : ℕ) : ℝ) ≤ (b.M : ℝ) / (A.natAbs : ℝ) := Nat.cast_div_le
    have hdiv2 : (b.M : ℝ) / (A.natAbs : ℝ) ≤
        (b.M : ℝ) / ((b.Q2' : ℝ) * (b.Q3' : ℝ) * (d.2.2.2 : ℝ)) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hA_absR
    have hone_le : (1 : ℝ) ≤ (b.M : ℝ) / ((b.Q2' : ℝ) * (b.Q3' : ℝ) * (d.2.2.2 : ℝ)) := by
      rw [one_le_div (by positivity)]
      have h' := (le_div_iff₀ (by positivity : (0 : ℝ) < (b.Q2' : ℝ) * (b.Q3' : ℝ))).mp hd4_le
      linarith
    have h4eq : 4 * (b.M : ℝ) / ((b.Q2' : ℝ) * (b.Q3' : ℝ) * (d.2.2.2 : ℝ)) =
        4 * ((b.M : ℝ) / ((b.Q2' : ℝ) * (b.Q3' : ℝ) * (d.2.2.2 : ℝ))) := by ring
    calc ((fib x).card : ℝ)
        ≤ 2 * (((b.M / A.natAbs : ℕ) : ℝ) + 1) := by exact_mod_cast hcard_nat
      _ ≤ 2 * ((b.M : ℝ) / ((b.Q2' : ℝ) * (b.Q3' : ℝ) * (d.2.2.2 : ℝ)) + 1) := by linarith
      _ ≤ 4 * (b.M : ℝ) / ((b.Q2' : ℝ) * (b.Q3' : ℝ) * (d.2.2.2 : ℝ)) := by linarith
  have hsum_nat : (qTuples b d.1 d.2.1 d.2.2.1 d.2.2.2).card ≤ ∑ x ∈ P3, (fib x).card := by
    calc (qTuples b d.1 d.2.1 d.2.2.1 d.2.2.2).card
        ≤ (P3.biUnion (fun x => (fib x).image (fun q4 => (x.1, x.2.1, x.2.2, q4)))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ x ∈ P3, ((fib x).image (fun q4 => (x.1, x.2.1, x.2.2, q4))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ x ∈ P3, (fib x).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
  have hP3 : (P3.card : ℝ) ≤
      (2 * (b.V : ℝ) / (d.1 : ℝ)) * (4 * (b.Q2' : ℝ) / (d.2.1 : ℝ)) *
      (4 * (b.Q3' : ℝ) / (d.2.2.1 : ℝ)) := by
    have hcardP3 : (P3.card : ℝ) =
        ((v1Set b.V d.1).card : ℝ) * ((qjSet b.Q2' d.2.1).card : ℝ) *
        ((qjSet b.Q3' d.2.2.1).card : ℝ) := by
      simp only [P3, Finset.card_product, Nat.cast_mul]
      ring
    rw [hcardP3]
    have h1 := card_v1Set_le hV hd1
    have h2 := card_qjSet_le hQ2 hd2
    have h3 := card_qjSet_le hQ3 hd3
    gcongr
  have hmulR : (d.1 : ℝ) * (d.2.1 : ℝ) * (d.2.2.1 : ℝ) * (d.2.2.2 : ℝ) = (D0 : ℝ) ^ 2 := by
    exact_mod_cast hmul
  have hQ2_ne : (b.Q2' : ℝ) ≠ 0 := by positivity
  have hQ3_ne : (b.Q3' : ℝ) ≠ 0 := by positivity
  calc ((qTuples b d.1 d.2.1 d.2.2.1 d.2.2.2).card : ℝ)
      ≤ ∑ x ∈ P3, ((fib x).card : ℝ) := by exact_mod_cast hsum_nat
    _ ≤ ∑ _x ∈ P3, (4 * (b.M : ℝ) / ((b.Q2' : ℝ) * (b.Q3' : ℝ) * (d.2.2.2 : ℝ))) :=
        Finset.sum_le_sum hfib_le
    _ = (P3.card : ℝ) * (4 * (b.M : ℝ) / ((b.Q2' : ℝ) * (b.Q3' : ℝ) * (d.2.2.2 : ℝ))) := by
        simp
    _ ≤ ((2 * (b.V : ℝ) / (d.1 : ℝ)) * (4 * (b.Q2' : ℝ) / (d.2.1 : ℝ)) *
          (4 * (b.Q3' : ℝ) / (d.2.2.1 : ℝ))) *
          (4 * (b.M : ℝ) / ((b.Q2' : ℝ) * (b.Q3' : ℝ) * (d.2.2.2 : ℝ))) :=
        mul_le_mul_of_nonneg_right hP3 (by positivity)
    _ = 128 * (b.V : ℝ) * (b.M : ℝ) /
          ((d.1 : ℝ) * (d.2.1 : ℝ) * (d.2.2.1 : ℝ) * (d.2.2.2 : ℝ)) := by
        field_simp
        ring
    _ = 128 * (b.V : ℝ) * (b.M : ℝ) / (D0 : ℝ) ^ 2 := by rw [hmulR]

private lemma sum_rpow_neg_of_gt {s : Finset ℕ} {Y α : ℝ}
    (hα : 1 < α) (hY : 1 ≤ Y) (hs : ∀ n ∈ s, Y < (n : ℝ)) :
    (∑ n ∈ s, (n : ℝ) ^ (-α)) ≤ (α / (α - 1)) * Y ^ (1 - α) := by
  have hpack := harmonic_and_power_sum_bounds.2.2.1 α hα
  have hsum_sub : Summable (fun m : {n : ℕ // Y < (n : ℝ)} => (m.1 : ℝ) ^ (-α)) :=
    hpack.1.subtype _
  let emb : {n // n ∈ s} ↪ {n : ℕ // Y < (n : ℝ)} :=
    ⟨fun x => ⟨x.1, hs x.1 x.2⟩, fun x y h => by
      cases x; cases y
      simp only [Subtype.mk.injEq] at h
      subst h; rfl⟩
  let s' : Finset {n : ℕ // Y < (n : ℝ)} := s.attach.map emb
  have hsum_eq : (∑ n ∈ s, (n : ℝ) ^ (-α)) = ∑ m ∈ s', (m.1 : ℝ) ^ (-α) := by
    rw [Finset.sum_map]
    exact (Finset.sum_attach s (fun n => (n : ℝ) ^ (-α))).symm
  rw [hsum_eq]
  exact (hsum_sub.sum_le_tsum s' (fun _ _ => by positivity)).trans (hpack.2 Y hY)

private lemma sum_inv_sq_of_gt {s : Finset ℕ} {Y : ℝ} (hY : 1 ≤ Y) (hs : ∀ n ∈ s, Y < (n : ℝ)) :
    (∑ n ∈ s, (1 : ℝ) / (n : ℝ) ^ 2) ≤ 2 * Y ^ (-(1 : ℝ)) := by
  have heq : ∀ n ∈ s, (1 : ℝ) / (n : ℝ) ^ 2 = (n : ℝ) ^ (-(2 : ℝ)) := by
    intro n _
    rw [Real.rpow_neg (Nat.cast_nonneg n), one_div]
    norm_cast
  rw [Finset.sum_congr rfl heq]
  have h := sum_rpow_neg_of_gt (by norm_num : (1 : ℝ) < 2) hY hs
  have hrhs : (2 : ℝ) / ((2 : ℝ) - 1) * Y ^ ((1 : ℝ) - 2) = 2 * Y ^ (-(1 : ℝ)) := by
    norm_num
  linarith

private lemma sum_inv_cube_of_gt {s : Finset ℕ} {Y : ℝ} (hY : 1 ≤ Y) (hs : ∀ n ∈ s, Y < (n : ℝ)) :
    (∑ n ∈ s, (1 : ℝ) / (n : ℝ) ^ 3) ≤ (3 / 2 : ℝ) * Y ^ (-(2 : ℝ)) := by
  have heq : ∀ n ∈ s, (1 : ℝ) / (n : ℝ) ^ 3 = (n : ℝ) ^ (-(3 : ℝ)) := by
    intro n _
    rw [Real.rpow_neg (Nat.cast_nonneg n), one_div]
    norm_cast
  rw [Finset.sum_congr rfl heq]
  have h := sum_rpow_neg_of_gt (by norm_num : (1 : ℝ) < 3) hY hs
  have hrhs : (3 : ℝ) / ((3 : ℝ) - 1) * Y ^ ((1 : ℝ) - 3) = (3 / 2 : ℝ) * Y ^ (-(2 : ℝ)) := by
    norm_num
  linarith

private lemma fiber_step3a_of_master {B C_fib C_g C_rho : ℝ}
    (hB : 2 ≤ B) (hC_fib : 0 < C_fib) (hC_g : 0 < C_g) (_hC_rho : 0 < C_rho)
    (b : BoxR1) (A2D A3D : ℝ) (hA2D : A2D ≤ C_g * B ^ 4) (hA3D : A3D ≤ C_g * B ^ 4)
    (P_box : ∀ {p : Rank2Pair}, Rank2Datum p → Prop)
    (hP_D : ∀ {p : Rank2Pair} (d : Rank2Datum p), P_box d →
      B ^ 4 ≤ (p.D : ℝ) ∧ (p.D : ℝ) < 2 * B ^ 4 ∧ d.IsNondeg)
    (hmaster : ∀ (v1 q2 q3 q4 : ℤ),
      (b.V : ℤ) ≤ v1 → v1 < 2 * (b.V : ℤ) →
      b.Q2' ≤ q2.natAbs → q2.natAbs < 2 * b.Q2' →
      b.Q3' ≤ q3.natAbs → q3.natAbs < 2 * b.Q3' →
      b.Q4' ≤ q4.natAbs → q4.natAbs < 2 * b.Q4' →
      b.M ≤ (q2 * q3 * q4 - v1 ^ 3).natAbs →
      (q2 * q3 * q4 - v1 ^ 3).natAbs < 2 * b.M →
      ∀ (g0 : ℕ), 1 ≤ g0 → ∀ (S : BadPrimeSpec),
        Set.Finite
          {n : ℤ × ℤ × ℤ | ∃ (p : Rank2Pair) (d : Rank2Datum p),
            P_box d ∧ d.Realizes g0 S v1 q2 q3 q4 ∧ d.nVec = n} ∧
        (Set.ncard
          {n : ℤ × ℤ × ℤ | ∃ (p : Rank2Pair) (d : Rank2Datum p),
            P_box d ∧ d.Realizes g0 S v1 q2 q3 q4 ∧ d.nVec = n} : ℝ) ≤
          C_fib * (rho3Count (S.Mgood (q2 * q3 * q4 - v1 ^ 3)) (q3 * q2 ^ 2) : ℝ) *
            (3 : ℝ) ^ (smallOmega S.Mbad) *
            (1 +
              (A2D / ((b.V : ℝ) * (b.M : ℝ))) *
                ((S.Mbad : ℝ) /
                  ((g0 : ℝ) *
                    (∏ p ∈ S.primes,
                      (p : ℝ) ^ ((S.tau p).s2 - (S.tau p).a +
                        (if p ∣ S.Plin then (1 : ℕ) else 0))))) +
              (A3D / ((b.V : ℝ) * (b.M : ℝ))) *
                ((S.Mbad : ℝ) /
                  ((g0 : ℝ) ^ 3 *
                    (∏ p ∈ S.primes,
                      (p : ℝ) ^ ((S.tau p).s3 - ((S.tau p).a : ℤ) +
                        (if p ∣ S.Plin then (1 : ℤ) else 0)))))))
    (hrho : ∀ {p : Rank2Pair} (d : Rank2Datum p),
      d.M1 ≠ 0 → (d.M1.natAbs : ℝ) < 32 * B ^ 3 →
      (rho3Count d.Mgood (d.q3 * d.q2 ^ 2) : ℝ) * (3 : ℝ) ^ (smallOmega d.Mbad) ≤
        C_rho * B ^ (1 / 1000 : ℝ))
    (hbM : (b.M : ℝ) < 16 * B ^ 3)
    {v1 q2 q3 q4 : ℤ}
    (hv1L : (b.V : ℤ) ≤ v1) (hv1U : v1 < 2 * (b.V : ℤ))
    (hq2L : b.Q2' ≤ q2.natAbs) (hq2U : q2.natAbs < 2 * b.Q2')
    (hq3L : b.Q3' ≤ q3.natAbs) (hq3U : q3.natAbs < 2 * b.Q3')
    (hq4L : b.Q4' ≤ q4.natAbs) (hq4U : q4.natAbs < 2 * b.Q4')
    (hML : b.M ≤ (q2 * q3 * q4 - v1 ^ 3).natAbs)
    (hMU : (q2 * q3 * q4 - v1 ^ 3).natAbs < 2 * b.M)
    {g0 D0 : ℕ} {S : BadPrimeSpec}
    (hex : ∃ (p : Rank2Pair) (d : Rank2Datum p), P_box d ∧ d.Realizes g0 S v1 q2 q3 q4)
    (hD0_eq : S.D0 g0 = D0)
    (hAM : (S.A0 : ℝ) * (S.Mbad : ℝ) ≤ B ^ (1 / 1000000 : ℝ)) :
    Set.Finite
      {n : ℤ × ℤ × ℤ | ∃ (p : Rank2Pair) (d : Rank2Datum p),
        P_box d ∧ d.Realizes g0 S v1 q2 q3 q4 ∧ d.nVec = n} ∧
    (Set.ncard
      {n : ℤ × ℤ × ℤ | ∃ (p : Rank2Pair) (d : Rank2Datum p),
        P_box d ∧ d.Realizes g0 S v1 q2 q3 q4 ∧ d.nVec = n} : ℝ) ≤
      (C_fib * C_rho * (1 + 2 * C_g)) * B ^ (1 / 1000 : ℝ) *
        (1 + B ^ (4 + 1 / 1000000 : ℝ) / ((b.V : ℝ) * (b.M : ℝ) * (D0 : ℝ))) := by
  rcases hex with ⟨p0, d0, hP0, hreal0⟩
  rcases hP_D d0 hP0 with ⟨hD_ge, hD_lt, hnd0⟩
  have hg0 : 1 ≤ g0 := by
    rw [← hreal0.2.1]
    exact d0.g0_pos
  have hS_valid : S.IsValid := by
    rw [← hreal0.2.2.1]
    exact (datum_divisibilities_and_mult.1 B hB d0 hD_ge hD_lt hnd0).1.isValid
  have hD0_pos : 1 ≤ D0 := by
    rw [← hD0_eq]
    exact S.D0_pos hg0
  have hD0_posR : (0 : ℝ) < (D0 : ℝ) := by positivity
  have hD0_ge1 : (1 : ℝ) ≤ (D0 : ℝ) := by exact_mod_cast hD0_pos
  rcases box_scales_pos b with ⟨hVpos, _, _, _, hMpos⟩
  have hVM_pos : (0 : ℝ) < (b.V : ℝ) * (b.M : ℝ) := by positivity
  have hm := hmaster v1 q2 q3 q4 hv1L hv1U hq2L hq2U hq3L hq3U hq4L hq4U hML hMU g0 hg0 S
  refine ⟨hm.1, ?_⟩
  have hrho_bound :
      (rho3Count (S.Mgood (q2 * q3 * q4 - v1 ^ 3)) (q3 * q2 ^ 2) : ℝ) *
        (3 : ℝ) ^ (smallOmega S.Mbad) ≤ C_rho * B ^ (1 / 1000 : ℝ) := by
    have hM1_eq : d0.M1 = q2 * q3 * q4 - v1 ^ 3 := hreal0.M1_eq
    have hM1_lt : (d0.M1.natAbs : ℝ) < 32 * B ^ 3 := by
      have : (d0.M1.natAbs : ℝ) < 2 * (b.M : ℝ) := by
        rw [hM1_eq]
        exact_mod_cast hMU
      linarith
    have := hrho d0 hnd0.2.1 hM1_lt
    rcases hreal0 with ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩
    exact this
  have h2D_frac :
      (S.Mbad : ℝ) /
        ((g0 : ℝ) *
          (∏ p ∈ S.primes,
            (p : ℝ) ^ ((S.tau p).s2 - (S.tau p).a + (if p ∣ S.Plin then (1 : ℕ) else 0)))) ≤
      B ^ (1 / 1000000 : ℝ) / (D0 : ℝ) := by
    have hden : (D0 : ℝ) ≤
        (g0 : ℝ) *
          (∏ p ∈ S.primes,
            (p : ℝ) ^ ((S.tau p).s2 - (S.tau p).a + (if p ∣ S.Plin then (1 : ℕ) else 0))) := by
      rw [← hD0_eq, BadPrimeSpec.D0, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (s2_prod_ge_Eext S) (Nat.cast_nonneg _)
    have hnum : (S.Mbad : ℝ) ≤ B ^ (1 / 1000000 : ℝ) := by
      have hA0_ge : (1 : ℝ) ≤ (S.A0 : ℝ) := by exact_mod_cast S.A0_pos
      nlinarith [show (0 : ℝ) ≤ (S.Mbad : ℝ) from Nat.cast_nonneg _]
    exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hD0_posR hden).trans
      (div_le_div_of_nonneg_right hnum hD0_posR.le)
  have h3D_frac :
      (S.Mbad : ℝ) /
        ((g0 : ℝ) ^ 3 *
          (∏ p ∈ S.primes,
            (p : ℝ) ^ ((S.tau p).s3 - ((S.tau p).a : ℤ) + (if p ∣ S.Plin then (1 : ℤ) else 0)))) ≤
      B ^ (1 / 1000000 : ℝ) / (D0 : ℝ) := by
    have hA0_pos : (0 : ℝ) < (S.A0 : ℝ) := by exact_mod_cast S.A0_pos
    have hden : (D0 : ℝ) ^ 3 / (S.A0 : ℝ) ≤
        (g0 : ℝ) ^ 3 *
          (∏ p ∈ S.primes,
            (p : ℝ) ^ ((S.tau p).s3 - ((S.tau p).a : ℤ) +
              (if p ∣ S.Plin then (1 : ℤ) else 0))) := by
      have : (D0 : ℝ) ^ 3 / (S.A0 : ℝ) = (g0 : ℝ) ^ 3 * ((S.Eext : ℝ) ^ 3 / (S.A0 : ℝ)) := by
        rw [← hD0_eq, BadPrimeSpec.D0, Nat.cast_mul, mul_pow]
        ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (s3_prod_ge_Eext_cube_div_A0 hS_valid) (by positivity)
    have hstep1 :
        (S.Mbad : ℝ) /
          ((g0 : ℝ) ^ 3 *
            (∏ p ∈ S.primes,
              (p : ℝ) ^ ((S.tau p).s3 - ((S.tau p).a : ℤ) +
                (if p ∣ S.Plin then (1 : ℤ) else 0)))) ≤
        (S.A0 : ℝ) * (S.Mbad : ℝ) / (D0 : ℝ) ^ 3 := by
      have h := div_le_div_of_nonneg_left (Nat.cast_nonneg S.Mbad) (by positivity) hden
      have heq : (S.Mbad : ℝ) / ((D0 : ℝ) ^ 3 / (S.A0 : ℝ)) =
          (S.A0 : ℝ) * (S.Mbad : ℝ) / (D0 : ℝ) ^ 3 := by field_simp
      linarith
    have hD0_cube : (D0 : ℝ) ≤ (D0 : ℝ) ^ 3 := by
      have hsq : (1 : ℝ) ≤ (D0 : ℝ) ^ 2 := by nlinarith
      nlinarith
    calc (S.Mbad : ℝ) / _
        ≤ (S.A0 : ℝ) * (S.Mbad : ℝ) / (D0 : ℝ) ^ 3 := hstep1
      _ ≤ B ^ (1 / 1000000 : ℝ) / (D0 : ℝ) ^ 3 :=
          div_le_div_of_nonneg_right hAM (by positivity)
      _ ≤ B ^ (1 / 1000000 : ℝ) / (D0 : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hD0_posR hD0_cube
  have hB4_eq : B ^ 4 * B ^ (1 / 1000000 : ℝ) = B ^ (4 + 1 / 1000000 : ℝ) := by
    rw [← Real.rpow_natCast B 4, ← Real.rpow_add (by linarith)]
    norm_num
  have h2D_term :
      (A2D / ((b.V : ℝ) * (b.M : ℝ))) *
        ((S.Mbad : ℝ) /
          ((g0 : ℝ) *
            (∏ p ∈ S.primes,
              (p : ℝ) ^ ((S.tau p).s2 - (S.tau p).a + (if p ∣ S.Plin then (1 : ℕ) else 0))))) ≤
      C_g * (B ^ (4 + 1 / 1000000 : ℝ) / ((b.V : ℝ) * (b.M : ℝ) * (D0 : ℝ))) := by
    have h1 : A2D / ((b.V : ℝ) * (b.M : ℝ)) ≤ C_g * B ^ 4 / ((b.V : ℝ) * (b.M : ℝ)) :=
      div_le_div_of_nonneg_right hA2D hVM_pos.le
    calc (A2D / ((b.V : ℝ) * (b.M : ℝ))) * _
        ≤ (C_g * B ^ 4 / ((b.V : ℝ) * (b.M : ℝ))) * (B ^ (1 / 1000000 : ℝ) / (D0 : ℝ)) := by
          have hf_nn : 0 ≤ (S.Mbad : ℝ) /
              ((g0 : ℝ) *
                (∏ p ∈ S.primes,
                  (p : ℝ) ^ ((S.tau p).s2 - (S.tau p).a +
                    (if p ∣ S.Plin then (1 : ℕ) else 0)))) := by positivity
          exact (mul_le_mul_of_nonneg_right h1 hf_nn).trans
            (mul_le_mul_of_nonneg_left h2D_frac (by positivity))
      _ = C_g * (B ^ (4 + 1 / 1000000 : ℝ) / ((b.V : ℝ) * (b.M : ℝ) * (D0 : ℝ))) := by
          rw [← hB4_eq]; ring
  have h3D_term :
      (A3D / ((b.V : ℝ) * (b.M : ℝ))) *
        ((S.Mbad : ℝ) /
          ((g0 : ℝ) ^ 3 *
            (∏ p ∈ S.primes,
              (p : ℝ) ^ ((S.tau p).s3 - ((S.tau p).a : ℤ) +
                (if p ∣ S.Plin then (1 : ℤ) else 0))))) ≤
      C_g * (B ^ (4 + 1 / 1000000 : ℝ) / ((b.V : ℝ) * (b.M : ℝ) * (D0 : ℝ))) := by
    have h1 : A3D / ((b.V : ℝ) * (b.M : ℝ)) ≤ C_g * B ^ 4 / ((b.V : ℝ) * (b.M : ℝ)) :=
      div_le_div_of_nonneg_right hA3D hVM_pos.le
    calc (A3D / ((b.V : ℝ) * (b.M : ℝ))) * _
        ≤ (C_g * B ^ 4 / ((b.V : ℝ) * (b.M : ℝ))) * (B ^ (1 / 1000000 : ℝ) / (D0 : ℝ)) := by
          have hf_nn : 0 ≤ (S.Mbad : ℝ) /
              ((g0 : ℝ) ^ 3 *
                (∏ p ∈ S.primes,
                  (p : ℝ) ^ ((S.tau p).s3 - ((S.tau p).a : ℤ) +
                    (if p ∣ S.Plin then (1 : ℤ) else 0)))) := by positivity
          exact (mul_le_mul_of_nonneg_right h1 hf_nn).trans
            (mul_le_mul_of_nonneg_left h3D_frac (by positivity))
      _ = C_g * (B ^ (4 + 1 / 1000000 : ℝ) / ((b.V : ℝ) * (b.M : ℝ) * (D0 : ℝ))) := by
          rw [← hB4_eq]; ring
  have hbracket :
      1 +
        (A2D / ((b.V : ℝ) * (b.M : ℝ))) *
          ((S.Mbad : ℝ) /
            ((g0 : ℝ) *
              (∏ p ∈ S.primes,
                (p : ℝ) ^ ((S.tau p).s2 - (S.tau p).a + (if p ∣ S.Plin then (1 : ℕ) else 0))))) +
        (A3D / ((b.V : ℝ) * (b.M : ℝ))) *
          ((S.Mbad : ℝ) /
            ((g0 : ℝ) ^ 3 *
              (∏ p ∈ S.primes,
                (p : ℝ) ^ ((S.tau p).s3 - ((S.tau p).a : ℤ) +
                  (if p ∣ S.Plin then (1 : ℤ) else 0))))) ≤
      (1 + 2 * C_g) * (1 + B ^ (4 + 1 / 1000000 : ℝ) / ((b.V : ℝ) * (b.M : ℝ) * (D0 : ℝ))) := by
    have hx_nn : 0 ≤ B ^ (4 + 1 / 1000000 : ℝ) / ((b.V : ℝ) * (b.M : ℝ) * (D0 : ℝ)) := by
      positivity
    linarith [mul_nonneg hC_g.le (show (0 : ℝ) ≤ 2 by norm_num),
              mul_nonneg (show (0 : ℝ) ≤ 1 by norm_num) hx_nn]
  have hpre_nn : 0 ≤ C_fib * (rho3Count (S.Mgood (q2 * q3 * q4 - v1 ^ 3)) (q3 * q2 ^ 2) : ℝ) *
      (3 : ℝ) ^ (smallOmega S.Mbad) := by positivity
  have hpre_le : C_fib * (rho3Count (S.Mgood (q2 * q3 * q4 - v1 ^ 3)) (q3 * q2 ^ 2) : ℝ) *
      (3 : ℝ) ^ (smallOmega S.Mbad) ≤ C_fib * (C_rho * B ^ (1 / 1000 : ℝ)) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hrho_bound hC_fib.le
  calc (Set.ncard _ : ℝ)
      ≤ C_fib * (rho3Count (S.Mgood (q2 * q3 * q4 - v1 ^ 3)) (q3 * q2 ^ 2) : ℝ) *
          (3 : ℝ) ^ (smallOmega S.Mbad) * _ := hm.2
    _ ≤ C_fib * (rho3Count (S.Mgood (q2 * q3 * q4 - v1 ^ 3)) (q3 * q2 ^ 2) : ℝ) *
          (3 : ℝ) ^ (smallOmega S.Mbad) *
          ((1 + 2 * C_g) * (1 + B ^ (4 + 1 / 1000000 : ℝ) /
            ((b.V : ℝ) * (b.M : ℝ) * (D0 : ℝ)))) :=
        mul_le_mul_of_nonneg_left hbracket hpre_nn
    _ ≤ (C_fib * (C_rho * B ^ (1 / 1000 : ℝ))) *
          ((1 + 2 * C_g) * (1 + B ^ (4 + 1 / 1000000 : ℝ) /
            ((b.V : ℝ) * (b.M : ℝ) * (D0 : ℝ)))) :=
        mul_le_mul_of_nonneg_right hpre_le (by positivity)
    _ = (C_fib * C_rho * (1 + 2 * C_g)) * B ^ (1 / 1000 : ℝ) *
          (1 + B ^ (4 + 1 / 1000000 : ℝ) / ((b.V : ℝ) * (b.M : ℝ) * (D0 : ℝ))) := by ring

private lemma datum_mem_fact4_qTuples {B : ℝ} (hB2 : 2 ≤ B) (b : BoxR1)
    {p : Rank2Pair} (d : Rank2Datum p)
    (hD_ge : B ^ 4 ≤ (p.D : ℝ)) (hD_lt : (p.D : ℝ) < 2 * B ^ 4)
    (hnd : d.IsNondeg) (hbox : d.toBoxR1 = b) :
    1 ≤ d.D0 ∧ d.D0 ≤ Nat.floor (2 * B ^ 2) ∧
    ∃ fac ∈ fact4 (d.D0 ^ 2),
      (d.v1, d.q2, d.q3, d.q4) ∈ qTuples b fac.1 fac.2.1 fac.2.2.1 fac.2.2.2 := by
  have hdiv := datum_divisibilities_and_mult.1 B hB2 d hD_ge hD_lt hnd
  have hD0_lt : (d.D0 : ℝ) < 2 * B ^ 2 := hdiv.2.2.2.1
  have hD0_pos : 1 ≤ d.D0 := d.badPrimeSpec.D0_pos d.g0_pos
  refine ⟨hD0_pos, Nat.le_floor hD0_lt.le, ?_⟩
  have hdvd : d.D0 ^ 2 ∣ d.v1.natAbs * d.q2.natAbs * d.q3.natAbs * d.q4.natAbs := by
    have h := hdiv.2.2.2.2.2.2.2.2.1
    simpa [Int.natAbs_mul, mul_assoc] using h
  rcases exists_mem_fact4_of_dvd (by nlinarith : 1 ≤ d.D0 ^ 2) hdvd with
    ⟨fac, hfac, hf1, hf2, hf3, hf4⟩
  rcases hdiv.2.2.2.2.2.2.2.2.2 with
    ⟨v1', q2', q3', q4', _, hq2e, hq3e, hq4e, _, hq2n, hq3n, hq4n, _⟩
  have hq2_ne : d.q2.natAbs ≠ 0 := by
    rw [hq2e, Int.natAbs_mul, Int.natAbs_natCast]
    exact mul_ne_zero (Nat.ne_of_gt d.badPrimeSpec.B2_pos) (Int.natAbs_ne_zero.mpr hq2n)
  have hq3_ne : d.q3.natAbs ≠ 0 := by
    rw [hq3e, Int.natAbs_mul, Int.natAbs_natCast]
    exact mul_ne_zero (Nat.ne_of_gt d.badPrimeSpec.B3_pos) (Int.natAbs_ne_zero.mpr hq3n)
  have hq4_ne : d.q4.natAbs ≠ 0 := by
    rw [hq4e, Int.natAbs_mul, Int.natAbs_natCast]
    exact mul_ne_zero (Nat.ne_of_gt d.badPrimeSpec.B4_pos) (Int.natAbs_ne_zero.mpr hq4n)
  have hv1_ne : d.v1.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (by linarith [hnd.1])
  have hM1_ne : d.M1.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hnd.2.1
  have hbox_iff := (d.toBoxR1_eq_iff b).mp hbox
  have hv1_b : b.V ≤ d.v1.natAbs ∧ d.v1.natAbs < 2 * b.V :=
    dyad_bounds_of_ne_zero hv1_ne hbox_iff.2.2.2.2.1
  have hq2_b : b.Q2' ≤ d.q2.natAbs ∧ d.q2.natAbs < 2 * b.Q2' :=
    dyad_bounds_of_ne_zero hq2_ne hbox_iff.2.2.2.2.2.1
  have hq3_b : b.Q3' ≤ d.q3.natAbs ∧ d.q3.natAbs < 2 * b.Q3' :=
    dyad_bounds_of_ne_zero hq3_ne hbox_iff.2.2.2.2.2.2.1
  have hq4_b : b.Q4' ≤ d.q4.natAbs ∧ d.q4.natAbs < 2 * b.Q4' :=
    dyad_bounds_of_ne_zero hq4_ne hbox_iff.2.2.2.2.2.2.2.1
  have hM1_b : b.M ≤ d.M1.natAbs ∧ d.M1.natAbs < 2 * b.M :=
    dyad_bounds_of_ne_zero hM1_ne hbox_iff.2.2.2.2.2.2.2.2.1
  refine ⟨fac, hfac, ?_⟩
  simp only [qTuples, v1Set, qjSet, Finset.mem_filter, Finset.mem_product,
    Finset.mem_Ico, Finset.mem_Icc]
  have hv1_pos : 1 ≤ d.v1 := hnd.1
  exact ⟨⟨⟨⟨by omega, by omega⟩, hf1⟩,
          ⟨⟨by omega, by omega⟩, hq2_b.1, hq2_b.2, hf2⟩,
          ⟨⟨by omega, by omega⟩, hq3_b.1, hq3_b.2, hf3⟩,
          ⟨⟨by omega, by omega⟩, hq4_b.1, hq4_b.2, hf4⟩⟩,
         hM1_b.1, hM1_b.2⟩

private lemma tupSet_step3a_bound {B C_mult C_f : ℝ} (hB2 : 2 ≤ B) (_hC_mult : 0 < C_mult)
    (hC_f : 0 < C_f) (b : BoxR1)
    (hbV : (b.V : ℝ) < 2 * B) (hbQ2 : (b.Q2' : ℝ) < 2 * B)
    (hbQ3 : (b.Q3' : ℝ) < 2 * B) (hbQ4 : (b.Q4' : ℝ) < 2 * B) (hbM : (b.M : ℝ) < 16 * B ^ 3)
    (P_box : ∀ {p : Rank2Pair}, Rank2Datum p → Prop)
    (hP_nd : ∀ {p : Rank2Pair} (d : Rank2Datum p), P_box d → d.IsNondeg)
    (hfib : ∀ (v1 q2 q3 q4 : ℤ),
      (b.V : ℤ) ≤ v1 → v1 < 2 * (b.V : ℤ) →
      b.Q2' ≤ q2.natAbs → q2.natAbs < 2 * b.Q2' →
      b.Q3' ≤ q3.natAbs → q3.natAbs < 2 * b.Q3' →
      b.Q4' ≤ q4.natAbs → q4.natAbs < 2 * b.Q4' →
      b.M ≤ (q2 * q3 * q4 - v1 ^ 3).natAbs →
      (q2 * q3 * q4 - v1 ^ 3).natAbs < 2 * b.M →
      ∀ (g0 D0 : ℕ) (S : BadPrimeSpec),
        (∃ (p : Rank2Pair) (d : Rank2Datum p), P_box d ∧ d.Realizes g0 S v1 q2 q3 q4) →
        S.D0 g0 = D0 →
        (S.A0 : ℝ) * (S.Mbad : ℝ) ≤ B ^ (1 / 1000000 : ℝ) →
        Set.Finite
          {n : ℤ × ℤ × ℤ | ∃ (p : Rank2Pair) (d : Rank2Datum p),
            P_box d ∧ d.Realizes g0 S v1 q2 q3 q4 ∧ d.nVec = n} ∧
        (Set.ncard
          {n : ℤ × ℤ × ℤ | ∃ (p : Rank2Pair) (d : Rank2Datum p),
            P_box d ∧ d.Realizes g0 S v1 q2 q3 q4 ∧ d.nVec = n} : ℝ) ≤
          C_f * B ^ (1 / 1000 : ℝ) *
            (1 + B ^ (4 + 1 / 1000000 : ℝ) / ((b.V : ℝ) * (b.M : ℝ) * (D0 : ℝ))))
    (hmult : ∀ (v1 q2 q3 q4 : ℤ),
      1 ≤ v1 → q2 * q3 * q4 ≠ 0 → q2 * q3 * q4 - v1 ^ 3 ≠ 0 →
      ((v1.natAbs * (q2 * q3 * q4).natAbs : ℕ) : ℝ) < 256 * B ^ 4 →
      ((q2 * q3 * q4 - v1 ^ 3).natAbs : ℝ) < 32 * B ^ 3 →
      (Set.ncard
        {x : ℕ × BadPrimeSpec |
          ∃ (pair : Rank2Pair) (d : Rank2Datum pair),
            d.Realizes x.1 x.2 v1 q2 q3 q4} : ℝ) ≤ C_mult * B ^ (1 / 1000 : ℝ))
    {D0 d1 d2 d3 d4 : ℕ} {q : ℤ × ℤ × ℤ × ℤ} (hq : q ∈ qTuples b d1 d2 d3 d4) :
    Set.Finite
      {t : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ |
        ∃ (p : Rank2Pair) (d : Rank2Datum p),
          P_box d ∧
          d.v1 = q.1 ∧ d.q2 = q.2.1 ∧ d.q3 = q.2.2.1 ∧ d.q4 = q.2.2.2 ∧
          d.D0 = D0 ∧
          (d.A0 : ℝ) * (d.Mbad : ℝ) ≤ B ^ (1 / 1000000 : ℝ) ∧
          d.sevenTuple = t} ∧
    (Set.ncard
      {t : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ |
        ∃ (p : Rank2Pair) (d : Rank2Datum p),
          P_box d ∧
          d.v1 = q.1 ∧ d.q2 = q.2.1 ∧ d.q3 = q.2.2.1 ∧ d.q4 = q.2.2.2 ∧
          d.D0 = D0 ∧
          (d.A0 : ℝ) * (d.Mbad : ℝ) ≤ B ^ (1 / 1000000 : ℝ) ∧
          d.sevenTuple = t} : ℝ) ≤
      (C_mult * C_f) * B ^ (2 / 1000 : ℝ) *
        (1 + B ^ (4 + 1 / 1000000 : ℝ) / ((b.V : ℝ) * (b.M : ℝ) * (D0 : ℝ))) := by
  classical
  have hBpos : 0 < B := by linarith
  rcases box_scales_pos b with ⟨hVpos, hQ2pos, hQ3pos, hQ4pos, hMpos⟩
  simp only [qTuples, v1Set, qjSet, Finset.mem_filter, Finset.mem_product,
    Finset.mem_Ico, Finset.mem_Icc] at hq
  rcases hq with ⟨⟨⟨⟨hv1L, hv1U⟩, _⟩, ⟨_, hq2L, hq2U, _⟩, ⟨_, hq3L, hq3U, _⟩, ⟨_, hq4L, hq4U, _⟩⟩,
    hML, hMU⟩
  have hv1_1 : 1 ≤ q.1 := by omega
  have hq_nz : q.2.1 * q.2.2.1 * q.2.2.2 ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;> intro h0 <;>
      simp [h0] at hq2L hq3L hq4L <;> omega
  have hM_nz : q.2.1 * q.2.2.1 * q.2.2.2 - q.1 ^ 3 ≠ 0 := by
    intro h0
    rw [h0, Int.natAbs_zero] at hML
    omega
  have hprod_lt : ((q.1.natAbs * (q.2.1 * q.2.2.1 * q.2.2.2).natAbs : ℕ) : ℝ) < 256 * B ^ 4 := by
    simp only [Int.natAbs_mul, Nat.cast_mul]
    have h1 : (q.1.natAbs : ℝ) < 4 * B := by
      have : (q.1.natAbs : ℝ) < 2 * (b.V : ℝ) := by exact_mod_cast (by omega : q.1.natAbs < 2 * b.V)
      linarith
    have h2 : (q.2.1.natAbs : ℝ) < 4 * B := by
      have : (q.2.1.natAbs : ℝ) < 2 * (b.Q2' : ℝ) := by exact_mod_cast hq2U
      linarith
    have h3 : (q.2.2.1.natAbs : ℝ) < 4 * B := by
      have : (q.2.2.1.natAbs : ℝ) < 2 * (b.Q3' : ℝ) := by exact_mod_cast hq3U
      linarith
    have h4 : (q.2.2.2.natAbs : ℝ) < 4 * B := by
      have : (q.2.2.2.natAbs : ℝ) < 2 * (b.Q4' : ℝ) := by exact_mod_cast hq4U
      linarith
    have h12 : (q.1.natAbs : ℝ) * (q.2.1.natAbs : ℝ) < (4 * B) * (4 * B) :=
      mul_lt_mul'' h1 h2 (by positivity) (by positivity)
    have h34 : (q.2.2.1.natAbs : ℝ) * (q.2.2.2.natAbs : ℝ) < (4 * B) * (4 * B) :=
      mul_lt_mul'' h3 h4 (by positivity) (by positivity)
    calc (q.1.natAbs : ℝ) * ((q.2.1.natAbs : ℝ) * (q.2.2.1.natAbs : ℝ) * (q.2.2.2.natAbs : ℝ))
        = ((q.1.natAbs : ℝ) * (q.2.1.natAbs : ℝ)) *
            ((q.2.2.1.natAbs : ℝ) * (q.2.2.2.natAbs : ℝ)) := by ring
      _ < ((4 * B) * (4 * B)) * ((4 * B) * (4 * B)) :=
          mul_lt_mul'' h12 h34 (by positivity) (by positivity)
      _ = 256 * B ^ 4 := by ring
  have hM_lt : ((q.2.1 * q.2.2.1 * q.2.2.2 - q.1 ^ 3).natAbs : ℝ) < 32 * B ^ 3 := by
    have : ((q.2.1 * q.2.2.1 * q.2.2.2 - q.1 ^ 3).natAbs : ℝ) < 2 * (b.M : ℝ) := by
      exact_mod_cast hMU
    linarith
  let CompatAll : Set (ℕ × BadPrimeSpec) :=
    {x | ∃ (pair : Rank2Pair) (d : Rank2Datum pair),
      d.Realizes x.1 x.2 q.1 q.2.1 q.2.2.1 q.2.2.2}
  have hCAll_fin : CompatAll.Finite :=
    (datum_divisibilities_and_mult.2.1 q.1 q.2.1 q.2.2.1 q.2.2.2 hv1_1 hq_nz hM_nz).1
  let Compat : Set (ℕ × BadPrimeSpec) :=
    {x | (∃ (p : Rank2Pair) (d : Rank2Datum p),
          P_box d ∧ d.Realizes x.1 x.2 q.1 q.2.1 q.2.2.1 q.2.2.2) ∧
        x.2.D0 x.1 = D0 ∧
        (x.2.A0 : ℝ) * (x.2.Mbad : ℝ) ≤ B ^ (1 / 1000000 : ℝ)}
  have hC_sub : Compat ⊆ CompatAll := fun x ⟨⟨p, d, _, hr⟩, _, _⟩ => ⟨p, d, hr⟩
  have hC_fin : Compat.Finite := hCAll_fin.subset hC_sub
  let CompatFin : Finset (ℕ × BadPrimeSpec) := hC_fin.toFinset
  let fibX : ℕ × BadPrimeSpec → Set (ℤ × ℤ × ℤ) := fun x =>
    {n | ∃ (p : Rank2Pair) (d : Rank2Datum p),
      P_box d ∧ d.Realizes x.1 x.2 q.1 q.2.1 q.2.2.1 q.2.2.2 ∧ d.nVec = n}
  let emb7 : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ :=
    fun n => (q.1, q.2.1, q.2.2.1, q.2.2.2, n.1, n.2.1, n.2.2)
  let T : Set (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) :=
    {t | ∃ (p : Rank2Pair) (d : Rank2Datum p),
      P_box d ∧
      d.v1 = q.1 ∧ d.q2 = q.2.1 ∧ d.q3 = q.2.2.1 ∧ d.q4 = q.2.2.2 ∧
      d.D0 = D0 ∧
      (d.A0 : ℝ) * (d.Mbad : ℝ) ≤ B ^ (1 / 1000000 : ℝ) ∧
      d.sevenTuple = t}
  have htup_sub : T ⊆ emb7 '' (⋃ x ∈ CompatFin, fibX x) := by
    intro t ht
    rcases ht with ⟨p, d, hPd, hv1e, hq2e, hq3e, hq4e, hD0e, hAM, rfl⟩
    have hreal : d.Realizes d.g0 d.badPrimeSpec q.1 q.2.1 q.2.2.1 q.2.2.2 :=
      ⟨hP_nd d hPd, rfl, rfl, hv1e, hq2e, hq3e, hq4e⟩
    have hx_mem : (d.g0, d.badPrimeSpec) ∈ CompatFin :=
      hC_fin.mem_toFinset.mpr ⟨⟨p, d, hPd, hreal⟩, hD0e, hAM⟩
    refine ⟨d.nVec, Set.mem_iUnion₂.mpr ⟨(d.g0, d.badPrimeSpec), hx_mem,
      ⟨p, d, hPd, hreal, rfl⟩⟩, ?_⟩
    simp [emb7, Rank2Datum.sevenTuple, Rank2Datum.nVec, hv1e, hq2e, hq3e, hq4e]
  have hfib_each : ∀ x ∈ CompatFin,
      (fibX x).Finite ∧
      ((fibX x).ncard : ℝ) ≤
        C_f * B ^ (1 / 1000 : ℝ) *
          (1 + B ^ (4 + 1 / 1000000 : ℝ) / ((b.V : ℝ) * (b.M : ℝ) * (D0 : ℝ))) := by
    intro x hx
    rcases hC_fin.mem_toFinset.mp hx with ⟨hex, hD0x, hAMx⟩
    exact hfib q.1 q.2.1 q.2.2.1 q.2.2.2 hv1L hv1U hq2L hq2U hq3L hq3U hq4L hq4U hML hMU
      x.1 D0 x.2 hex hD0x hAMx
  rcases ncard_biUnion_finset_le CompatFin fibX (fun x hx => (hfib_each x hx).1) with
    ⟨hU_fin, hU_card⟩
  refine ⟨(hU_fin.image emb7).subset htup_sub, ?_⟩
  have hC_card : (CompatFin.card : ℝ) ≤ C_mult * B ^ (1 / 1000 : ℝ) := by
    have hle : CompatFin.card ≤ CompatAll.ncard := by
      rw [← Set.ncard_eq_toFinset_card Compat hC_fin]
      exact Set.ncard_le_ncard hC_sub hCAll_fin
    exact (by exact_mod_cast hle : (CompatFin.card : ℝ) ≤ (CompatAll.ncard : ℝ)).trans
      (hmult q.1 q.2.1 q.2.2.1 q.2.2.2 hv1_1 hq_nz hM_nz hprod_lt hM_lt)
  have hsum_R : ((⋃ x ∈ CompatFin, fibX x).ncard : ℝ) ≤
      (CompatFin.card : ℝ) * (C_f * B ^ (1 / 1000 : ℝ) *
        (1 + B ^ (4 + 1 / 1000000 : ℝ) / ((b.V : ℝ) * (b.M : ℝ) * (D0 : ℝ)))) := by
    calc ((⋃ x ∈ CompatFin, fibX x).ncard : ℝ)
        ≤ ∑ x ∈ CompatFin, ((fibX x).ncard : ℝ) := by exact_mod_cast hU_card
      _ ≤ ∑ _x ∈ CompatFin, (C_f * B ^ (1 / 1000 : ℝ) *
            (1 + B ^ (4 + 1 / 1000000 : ℝ) / ((b.V : ℝ) * (b.M : ℝ) * (D0 : ℝ)))) :=
          Finset.sum_le_sum fun x hx => (hfib_each x hx).2
      _ = _ := by simp
  have htup_le : (T.ncard : ℝ) ≤ ((⋃ x ∈ CompatFin, fibX x).ncard : ℝ) := by
    exact_mod_cast (Set.ncard_le_ncard htup_sub (hU_fin.image emb7)).trans
      (Set.ncard_image_le hU_fin)
  have hB_exp : B ^ (1 / 1000 : ℝ) * B ^ (1 / 1000 : ℝ) = B ^ (2 / 1000 : ℝ) := by
    rw [← Real.rpow_add hBpos]
    norm_num
  calc (T.ncard : ℝ)
      ≤ ((⋃ x ∈ CompatFin, fibX x).ncard : ℝ) := htup_le
    _ ≤ (CompatFin.card : ℝ) * (C_f * B ^ (1 / 1000 : ℝ) *
          (1 + B ^ (4 + 1 / 1000000 : ℝ) / ((b.V : ℝ) * (b.M : ℝ) * (D0 : ℝ)))) := hsum_R
    _ ≤ (C_mult * B ^ (1 / 1000 : ℝ)) * (C_f * B ^ (1 / 1000 : ℝ) *
          (1 + B ^ (4 + 1 / 1000000 : ℝ) / ((b.V : ℝ) * (b.M : ℝ) * (D0 : ℝ)))) :=
        mul_le_mul_of_nonneg_right hC_card (by positivity)
    _ = (C_mult * C_f) * B ^ (2 / 1000 : ℝ) *
          (1 + B ^ (4 + 1 / 1000000 : ℝ) / ((b.V : ℝ) * (b.M : ℝ) * (D0 : ℝ))) := by
        rw [← hB_exp]; ring

private lemma D0_union_step3a_bound {B C_fact C_mult C_f : ℝ} (hB2 : 2 ≤ B)
    (_hC_fact : 0 < C_fact) (hC_mult : 0 < C_mult) (hC_f : 0 < C_f)
    (b : BoxR1)
    (hbV : (b.V : ℝ) < 2 * B) (hbQ2 : (b.Q2' : ℝ) < 2 * B)
    (hbQ3 : (b.Q3' : ℝ) < 2 * B) (hbQ4 : (b.Q4' : ℝ) < 2 * B)
    (hb_VM_gt : B ^ (396 / 100 : ℝ) < (b.V : ℝ) * (b.M : ℝ))
    (hb_MQ_gt : (1 / 4 : ℝ) * B ^ (98 / 100 : ℝ) < (b.M : ℝ) / ((b.Q2' : ℝ) * (b.Q3' : ℝ)))
    (tupSet : ℕ → ℤ × ℤ × ℤ × ℤ → Set (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ))
    {D0 : ℕ} (hD0_pos : 1 ≤ D0) (hfc : ((fact4 (D0 ^ 2)).card : ℝ) ≤ C_fact * B ^ (1 / 1000 : ℝ))
    (htup : ∀ fac ∈ fact4 (D0 ^ 2), ∀ q ∈ qTuples b fac.1 fac.2.1 fac.2.2.1 fac.2.2.2,
      (tupSet D0 q).Finite ∧
      ((tupSet D0 q).ncard : ℝ) ≤
        (C_mult * C_f) * B ^ (2 / 1000 : ℝ) *
          (1 + B ^ (4 + 1 / 1000000 : ℝ) / ((b.V : ℝ) * (b.M : ℝ) * (D0 : ℝ)))) :
    (⋃ fac ∈ fact4 (D0 ^ 2), ⋃ q ∈ qTuples b fac.1 fac.2.1 fac.2.2.1 fac.2.2.2,
      tupSet D0 q).Finite ∧
    ((⋃ fac ∈ fact4 (D0 ^ 2), ⋃ q ∈ qTuples b fac.1 fac.2.1 fac.2.2.1 fac.2.2.2,
      tupSet D0 q).ncard : ℝ) ≤
      (C_fact * C_mult * C_f) * B ^ (3 / 1000 : ℝ) *
        (128 * ((b.V : ℝ) * (b.M : ℝ)) * (1 / (D0 : ℝ) ^ 2) +
         128 * B ^ (4 + 1 / 1000000 : ℝ) * (1 / (D0 : ℝ) ^ 3) +
         if (1 / 2 : ℝ) * B ^ (49 / 100 : ℝ) < (D0 : ℝ) then
           2048 * B ^ 4 * (1 / (D0 : ℝ) ^ 2) +
           2048 * B ^ (404 / 100 + 1 / 1000000 : ℝ) * (1 / (D0 : ℝ) ^ 3)
         else 0) := by
  classical
  have hBpos : 0 < B := by linarith
  rcases box_scales_pos b with ⟨hVpos, hQ2pos, hQ3pos, hQ4pos, hMpos⟩
  let Y2 : ℝ := (1 / 2 : ℝ) * B ^ (49 / 100 : ℝ)
  have hfac_each : ∀ fac ∈ fact4 (D0 ^ 2),
      (⋃ q ∈ qTuples b fac.1 fac.2.1 fac.2.2.1 fac.2.2.2, tupSet D0 q).Finite ∧
      ((⋃ q ∈ qTuples b fac.1 fac.2.1 fac.2.2.1 fac.2.2.2, tupSet D0 q).ncard : ℝ) ≤
        (C_mult * C_f) * B ^ (2 / 1000 : ℝ) *
          (1 + B ^ (4 + 1 / 1000000 : ℝ) / ((b.V : ℝ) * (b.M : ℝ) * (D0 : ℝ))) *
          (128 * (b.V : ℝ) * (b.M : ℝ) / (D0 : ℝ) ^ 2 +
           if Y2 < (D0 : ℝ) then
             128 * (b.V : ℝ) * (b.Q2' : ℝ) * (b.Q3' : ℝ) * (b.Q4' : ℝ) / (D0 : ℝ) ^ 2
           else 0) := by
    intro fac hfac
    rcases ncard_biUnion_finset_le (qTuples b fac.1 fac.2.1 fac.2.2.1 fac.2.2.2) (tupSet D0)
      (fun q hq => (htup fac hfac q hq).1) with ⟨hf_fin, hf_card⟩
    refine ⟨hf_fin, ?_⟩
    have hq_card : ((qTuples b fac.1 fac.2.1 fac.2.2.1 fac.2.2.2).card : ℝ) ≤
        128 * (b.V : ℝ) * (b.M : ℝ) / (D0 : ℝ) ^ 2 +
        if Y2 < (D0 : ℝ) then
          128 * (b.V : ℝ) * (b.Q2' : ℝ) * (b.Q3' : ℝ) * (b.Q4' : ℝ) / (D0 : ℝ) ^ 2
        else 0 := by
      by_cases hd4_le : (fac.2.2.2 : ℝ) ≤ (b.M : ℝ) / ((b.Q2' : ℝ) * (b.Q3' : ℝ))
      · have h1 := card_qTuples_M_le b hD0_pos hfac hd4_le
        have h2 : (0 : ℝ) ≤ if Y2 < (D0 : ℝ) then
            128 * (b.V : ℝ) * (b.Q2' : ℝ) * (b.Q3' : ℝ) * (b.Q4' : ℝ) / (D0 : ℝ) ^ 2
          else 0 := by split_ifs <;> positivity
        linarith
      · have hd4_gt : (b.M : ℝ) / ((b.Q2' : ℝ) * (b.Q3' : ℝ)) < (fac.2.2.2 : ℝ) :=
          lt_of_not_ge hd4_le
        have hY2_lt : Y2 < (D0 : ℝ) := by
          rcases (mem_fact4_iff (by nlinarith : 1 ≤ D0 ^ 2) fac).mp hfac with
            ⟨hf1, hf2, hf3, _, hmul⟩
          have hd4_le_sq : fac.2.2.2 ≤ D0 ^ 2 := by
            rw [← hmul]
            exact Nat.le_mul_of_pos_left _ (by positivity)
          have hsq_lt : Y2 ^ 2 < (D0 : ℝ) ^ 2 := by
            have hY2_sq : Y2 ^ 2 = (1 / 4 : ℝ) * B ^ (98 / 100 : ℝ) := by
              dsimp [Y2]
              rw [mul_pow, ← Real.rpow_natCast (B ^ (49 / 100 : ℝ)) 2, ← Real.rpow_mul hBpos.le]
              norm_num
            have hle_R : (fac.2.2.2 : ℝ) ≤ (D0 : ℝ) ^ 2 := by exact_mod_cast hd4_le_sq
            linarith
          nlinarith [show (0 : ℝ) ≤ Y2 by positivity, show (0 : ℝ) ≤ (D0 : ℝ) by positivity]
        rw [if_pos hY2_lt]
        have h1 := card_qTuples_direct_le b hD0_pos hfac
        linarith [show (0 : ℝ) ≤ 128 * (b.V : ℝ) * (b.M : ℝ) / (D0 : ℝ) ^ 2 by positivity]
    calc ((⋃ q ∈ qTuples b fac.1 fac.2.1 fac.2.2.1 fac.2.2.2, tupSet D0 q).ncard : ℝ)
        ≤ ∑ q ∈ qTuples b fac.1 fac.2.1 fac.2.2.1 fac.2.2.2, ((tupSet D0 q).ncard : ℝ) := by
          exact_mod_cast hf_card
      _ ≤ ∑ _q ∈ qTuples b fac.1 fac.2.1 fac.2.2.1 fac.2.2.2,
            ((C_mult * C_f) * B ^ (2 / 1000 : ℝ) *
              (1 + B ^ (4 + 1 / 1000000 : ℝ) / ((b.V : ℝ) * (b.M : ℝ) * (D0 : ℝ)))) :=
          Finset.sum_le_sum fun q hq => (htup fac hfac q hq).2
      _ = ((qTuples b fac.1 fac.2.1 fac.2.2.1 fac.2.2.2).card : ℝ) *
            ((C_mult * C_f) * B ^ (2 / 1000 : ℝ) *
              (1 + B ^ (4 + 1 / 1000000 : ℝ) / ((b.V : ℝ) * (b.M : ℝ) * (D0 : ℝ)))) := by simp
      _ ≤ _ := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left hq_card (by positivity)
  rcases ncard_biUnion_finset_le (fact4 (D0 ^ 2))
    (fun fac => ⋃ q ∈ qTuples b fac.1 fac.2.1 fac.2.2.1 fac.2.2.2, tupSet D0 q)
    (fun fac hfac => (hfac_each fac hfac).1) with ⟨hD_fin, hD_card⟩
  refine ⟨hD_fin, ?_⟩
  have hV_ne : (b.V : ℝ) ≠ 0 := by positivity
  have hM_ne : (b.M : ℝ) ≠ 0 := by positivity
  have hD0_ne : (D0 : ℝ) ≠ 0 := by positivity
  have halg1 :
      (1 + B ^ (4 + 1 / 1000000 : ℝ) / ((b.V : ℝ) * (b.M : ℝ) * (D0 : ℝ))) *
        (128 * (b.V : ℝ) * (b.M : ℝ) / (D0 : ℝ) ^ 2) =
      128 * ((b.V : ℝ) * (b.M : ℝ)) * (1 / (D0 : ℝ) ^ 2) +
        128 * B ^ (4 + 1 / 1000000 : ℝ) * (1 / (D0 : ℝ) ^ 3) := by
    field_simp
  have hVQQQ : (b.V : ℝ) * (b.Q2' : ℝ) * (b.Q3' : ℝ) * (b.Q4' : ℝ) ≤ 16 * B ^ 4 := by
    have h12 : (b.V : ℝ) * (b.Q2' : ℝ) ≤ (2 * B) * (2 * B) :=
      mul_le_mul hbV.le hbQ2.le (by positivity) (by positivity)
    have h34 : (b.Q3' : ℝ) * (b.Q4' : ℝ) ≤ (2 * B) * (2 * B) :=
      mul_le_mul hbQ3.le hbQ4.le (by positivity) (by positivity)
    calc (b.V : ℝ) * (b.Q2' : ℝ) * (b.Q3' : ℝ) * (b.Q4' : ℝ)
        = ((b.V : ℝ) * (b.Q2' : ℝ)) * ((b.Q3' : ℝ) * (b.Q4' : ℝ)) := by ring
      _ ≤ ((2 * B) * (2 * B)) * ((2 * B) * (2 * B)) :=
          mul_le_mul h12 h34 (by positivity) (by positivity)
      _ = 16 * B ^ 4 := by ring
  have hinv_VM : 1 / ((b.V : ℝ) * (b.M : ℝ)) ≤ B ^ (-(396 / 100 : ℝ)) := by
    rw [Real.rpow_neg hBpos.le, one_div]
    exact inv_anti₀ (by positivity) hb_VM_gt.le
  have halg2 :
      (1 + B ^ (4 + 1 / 1000000 : ℝ) / ((b.V : ℝ) * (b.M : ℝ) * (D0 : ℝ))) *
        (128 * (b.V : ℝ) * (b.Q2' : ℝ) * (b.Q3' : ℝ) * (b.Q4' : ℝ) / (D0 : ℝ) ^ 2) ≤
      2048 * B ^ 4 * (1 / (D0 : ℝ) ^ 2) +
        2048 * B ^ (404 / 100 + 1 / 1000000 : ℝ) * (1 / (D0 : ℝ) ^ 3) := by
    have hs1 : 128 * (b.V : ℝ) * (b.Q2' : ℝ) * (b.Q3' : ℝ) * (b.Q4' : ℝ) / (D0 : ℝ) ^ 2 ≤
        2048 * B ^ 4 * (1 / (D0 : ℝ) ^ 2) := by
      calc 128 * (b.V : ℝ) * (b.Q2' : ℝ) * (b.Q3' : ℝ) * (b.Q4' : ℝ) / (D0 : ℝ) ^ 2
          = ((b.V : ℝ) * (b.Q2' : ℝ) * (b.Q3' : ℝ) * (b.Q4' : ℝ)) *
              (128 / (D0 : ℝ) ^ 2) := by ring
        _ ≤ (16 * B ^ 4) * (128 / (D0 : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hVQQQ (by positivity)
        _ = 2048 * B ^ 4 * (1 / (D0 : ℝ) ^ 2) := by ring
    have hBexp : B ^ 4 * B ^ (4 + 1 / 1000000 : ℝ) * B ^ (-(396 / 100 : ℝ)) =
        B ^ (404 / 100 + 1 / 1000000 : ℝ) := by
      rw [← Real.rpow_natCast B 4, ← Real.rpow_add hBpos, ← Real.rpow_add hBpos]
      norm_num
    have hs2 :
        (B ^ (4 + 1 / 1000000 : ℝ) / ((b.V : ℝ) * (b.M : ℝ) * (D0 : ℝ))) *
          (128 * (b.V : ℝ) * (b.Q2' : ℝ) * (b.Q3' : ℝ) * (b.Q4' : ℝ) / (D0 : ℝ) ^ 2) ≤
        2048 * B ^ (404 / 100 + 1 / 1000000 : ℝ) * (1 / (D0 : ℝ) ^ 3) := by
      calc _ = 128 * ((b.V : ℝ) * (b.Q2' : ℝ) * (b.Q3' : ℝ) * (b.Q4' : ℝ)) *
              B ^ (4 + 1 / 1000000 : ℝ) * (1 / ((b.V : ℝ) * (b.M : ℝ))) *
              (1 / (D0 : ℝ) ^ 3) := by field_simp
        _ ≤ 128 * (16 * B ^ 4) * B ^ (4 + 1 / 1000000 : ℝ) *
              B ^ (-(396 / 100 : ℝ)) * (1 / (D0 : ℝ) ^ 3) := by gcongr
        _ = 2048 * B ^ (404 / 100 + 1 / 1000000 : ℝ) * (1 / (D0 : ℝ) ^ 3) := by
            rw [← hBexp]; ring
    rw [add_mul, one_mul]
    linarith
  have hprod_comb :
      (1 + B ^ (4 + 1 / 1000000 : ℝ) / ((b.V : ℝ) * (b.M : ℝ) * (D0 : ℝ))) *
        (128 * (b.V : ℝ) * (b.M : ℝ) / (D0 : ℝ) ^ 2 +
         if Y2 < (D0 : ℝ) then
           128 * (b.V : ℝ) * (b.Q2' : ℝ) * (b.Q3' : ℝ) * (b.Q4' : ℝ) / (D0 : ℝ) ^ 2
         else 0) ≤
      128 * ((b.V : ℝ) * (b.M : ℝ)) * (1 / (D0 : ℝ) ^ 2) +
        128 * B ^ (4 + 1 / 1000000 : ℝ) * (1 / (D0 : ℝ) ^ 3) +
        if Y2 < (D0 : ℝ) then
          2048 * B ^ 4 * (1 / (D0 : ℝ) ^ 2) +
          2048 * B ^ (404 / 100 + 1 / 1000000 : ℝ) * (1 / (D0 : ℝ) ^ 3)
        else 0 := by
    rw [mul_add, halg1]
    split_ifs
    · linarith
    · simp
  have hBexp3 : B ^ (1 / 1000 : ℝ) * B ^ (2 / 1000 : ℝ) = B ^ (3 / 1000 : ℝ) := by
    rw [← Real.rpow_add hBpos]
    norm_num
  let R : ℝ :=
    128 * ((b.V : ℝ) * (b.M : ℝ)) * (1 / (D0 : ℝ) ^ 2) +
    128 * B ^ (4 + 1 / 1000000 : ℝ) * (1 / (D0 : ℝ) ^ 3) +
    if Y2 < (D0 : ℝ) then
      2048 * B ^ 4 * (1 / (D0 : ℝ) ^ 2) +
      2048 * B ^ (404 / 100 + 1 / 1000000 : ℝ) * (1 / (D0 : ℝ) ^ 3)
    else 0
  have hR_nn : 0 ≤ R := by
    dsimp [R]
    split_ifs <;> positivity
  have hfac_le_R : ∀ fac ∈ fact4 (D0 ^ 2),
      ((⋃ q ∈ qTuples b fac.1 fac.2.1 fac.2.2.1 fac.2.2.2, tupSet D0 q).ncard : ℝ) ≤
        (C_mult * C_f) * B ^ (2 / 1000 : ℝ) * R := by
    intro fac hfac
    have h1 := (hfac_each fac hfac).2
    rw [mul_assoc ((C_mult * C_f) * B ^ (2 / 1000 : ℝ))] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hprod_comb (by positivity))
  calc ((⋃ fac ∈ fact4 (D0 ^ 2), ⋃ q ∈ qTuples b fac.1 fac.2.1 fac.2.2.1 fac.2.2.2,
          tupSet D0 q).ncard : ℝ)
      ≤ ∑ fac ∈ fact4 (D0 ^ 2),
          ((⋃ q ∈ qTuples b fac.1 fac.2.1 fac.2.2.1 fac.2.2.2, tupSet D0 q).ncard : ℝ) := by
        exact_mod_cast hD_card
    _ ≤ ∑ _fac ∈ fact4 (D0 ^ 2), ((C_mult * C_f) * B ^ (2 / 1000 : ℝ) * R) :=
        Finset.sum_le_sum hfac_le_R
    _ = ((fact4 (D0 ^ 2)).card : ℝ) * ((C_mult * C_f) * B ^ (2 / 1000 : ℝ) * R) := by simp
    _ ≤ (C_fact * B ^ (1 / 1000 : ℝ)) * ((C_mult * C_f) * B ^ (2 / 1000 : ℝ) * R) :=
        mul_le_mul_of_nonneg_right hfc (by positivity)
    _ = (C_fact * C_mult * C_f) * B ^ (3 / 1000 : ℝ) * R := by
        rw [← hBexp3]; ring

private lemma peak_box_step3a_bound {B C_fib C_g C_rho C_mult C_fact : ℝ}
    (hB : thresholdB1 ≤ B)
    (hC_fib : 0 < C_fib) (hC_g : 0 < C_g) (hC_rho : 0 < C_rho)
    (hC_mult : 0 < C_mult) (hC_fact : 0 < C_fact)
    (b : BoxR1) (A2D A3D : ℝ) (hA2D : A2D ≤ C_g * B ^ 4) (hA3D : A3D ≤ C_g * B ^ 4)
    (hb_VM_gt : B ^ (396 / 100 : ℝ) < (b.V : ℝ) * (b.M : ℝ))
    (hb_MQ_gt : (1 / 4 : ℝ) * B ^ (98 / 100 : ℝ) < (b.M : ℝ) / ((b.Q2' : ℝ) * (b.Q3' : ℝ)))
    (P_box : ∀ {p : Rank2Pair}, Rank2Datum p → Prop)
    (hP_nonempty : ∃ (p : Rank2Pair) (d : Rank2Datum p), P_box d)
    (hP_spec : ∀ {p : Rank2Pair} (d : Rank2Datum p), P_box d →
      B ^ 4 ≤ (p.D : ℝ) ∧ (p.D : ℝ) < 2 * B ^ 4 ∧ d.IsNondeg ∧ d.toBoxR1 = b)
    (hmaster : ∀ (v1 q2 q3 q4 : ℤ),
      (b.V : ℤ) ≤ v1 → v1 < 2 * (b.V : ℤ) →
      b.Q2' ≤ q2.natAbs → q2.natAbs < 2 * b.Q2' →
      b.Q3' ≤ q3.natAbs → q3.natAbs < 2 * b.Q3' →
      b.Q4' ≤ q4.natAbs → q4.natAbs < 2 * b.Q4' →
      b.M ≤ (q2 * q3 * q4 - v1 ^ 3).natAbs →
      (q2 * q3 * q4 - v1 ^ 3).natAbs < 2 * b.M →
      ∀ (g0 : ℕ), 1 ≤ g0 → ∀ (S : BadPrimeSpec),
        Set.Finite
          {n : ℤ × ℤ × ℤ | ∃ (p : Rank2Pair) (d : Rank2Datum p),
            P_box d ∧ d.Realizes g0 S v1 q2 q3 q4 ∧ d.nVec = n} ∧
        (Set.ncard
          {n : ℤ × ℤ × ℤ | ∃ (p : Rank2Pair) (d : Rank2Datum p),
            P_box d ∧ d.Realizes g0 S v1 q2 q3 q4 ∧ d.nVec = n} : ℝ) ≤
          C_fib * (rho3Count (S.Mgood (q2 * q3 * q4 - v1 ^ 3)) (q3 * q2 ^ 2) : ℝ) *
            (3 : ℝ) ^ (smallOmega S.Mbad) *
            (1 +
              (A2D / ((b.V : ℝ) * (b.M : ℝ))) *
                ((S.Mbad : ℝ) /
                  ((g0 : ℝ) *
                    (∏ p ∈ S.primes,
                      (p : ℝ) ^ ((S.tau p).s2 - (S.tau p).a +
                        (if p ∣ S.Plin then (1 : ℕ) else 0))))) +
              (A3D / ((b.V : ℝ) * (b.M : ℝ))) *
                ((S.Mbad : ℝ) /
                  ((g0 : ℝ) ^ 3 *
                    (∏ p ∈ S.primes,
                      (p : ℝ) ^ ((S.tau p).s3 - ((S.tau p).a : ℤ) +
                        (if p ∣ S.Plin then (1 : ℤ) else 0)))))))
    (hrho : ∀ {p : Rank2Pair} (d : Rank2Datum p),
      d.M1 ≠ 0 → (d.M1.natAbs : ℝ) < 32 * B ^ 3 →
      (rho3Count d.Mgood (d.q3 * d.q2 ^ 2) : ℝ) * (3 : ℝ) ^ (smallOmega d.Mbad) ≤
        C_rho * B ^ (1 / 1000 : ℝ))
    (hmult : ∀ (v1 q2 q3 q4 : ℤ),
      1 ≤ v1 → q2 * q3 * q4 ≠ 0 → q2 * q3 * q4 - v1 ^ 3 ≠ 0 →
      ((v1.natAbs * (q2 * q3 * q4).natAbs : ℕ) : ℝ) < 256 * B ^ 4 →
      ((q2 * q3 * q4 - v1 ^ 3).natAbs : ℝ) < 32 * B ^ 3 →
      (Set.ncard
        {x : ℕ × BadPrimeSpec |
          ∃ (pair : Rank2Pair) (d : Rank2Datum pair),
            d.Realizes x.1 x.2 v1 q2 q3 q4} : ℝ) ≤ C_mult * B ^ (1 / 1000 : ℝ))
    (hfact : ∀ (D0 : ℕ), 1 ≤ D0 → (D0 : ℝ) ≤ 2 * B ^ 2 →
      ((fact4 (D0 ^ 2)).card : ℝ) ≤ C_fact * B ^ (1 / 1000 : ℝ)) :
    Set.Finite
      {t : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ |
        ∃ (p : Rank2Pair) (d : Rank2Datum p),
          P_box d ∧
          (d.A0 : ℝ) * (d.Mbad : ℝ) ≤ B ^ (1 / 1000000 : ℝ) ∧
          B ^ (1 / 100 : ℝ) < (d.D0 : ℝ) ∧
          d.sevenTuple = t} ∧
    (Set.ncard
      {t : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ |
        ∃ (p : Rank2Pair) (d : Rank2Datum p),
          P_box d ∧
          (d.A0 : ℝ) * (d.Mbad : ℝ) ≤ B ^ (1 / 1000000 : ℝ) ∧
          B ^ (1 / 100 : ℝ) < (d.D0 : ℝ) ∧
          d.sevenTuple = t} : ℝ) ≤
      (28864 * C_fact * C_mult * C_fib * C_rho * (1 + 2 * C_g)) * B ^ (3993 / 1000 : ℝ) := by
  classical
  have hB2 : 2 ≤ B := thresholdB1_gt_two.le.trans hB
  have hB1 : 1 ≤ B := by linarith
  have hBpos : 0 < B := by linarith
  rcases hP_nonempty with ⟨p_w, d_w, hPw⟩
  rcases hP_spec d_w hPw with ⟨_, hDw_lt, _, hbw⟩
  rcases box_coord_upper_bounds hB2 d_w hDw_lt hbw with ⟨hbV, hbQ2, hbQ3, hbQ4, hbM⟩
  let C_f : ℝ := C_fib * C_rho * (1 + 2 * C_g)
  have hC_f : 0 < C_f := by positivity
  let T_box : Set (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) :=
    {t | ∃ (p : Rank2Pair) (d : Rank2Datum p),
      P_box d ∧
      (d.A0 : ℝ) * (d.Mbad : ℝ) ≤ B ^ (1 / 1000000 : ℝ) ∧
      B ^ (1 / 100 : ℝ) < (d.D0 : ℝ) ∧
      d.sevenTuple = t}
  let D0_set : Finset ℕ :=
    (Finset.Icc 1 (Nat.floor (2 * B ^ 2))).filter (fun D0 => B ^ (1 / 100 : ℝ) < (D0 : ℝ))
  let tupSet : ℕ → ℤ × ℤ × ℤ × ℤ → Set (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) :=
    fun D0 q =>
      {t | ∃ (p : Rank2Pair) (d : Rank2Datum p),
        P_box d ∧
        d.v1 = q.1 ∧ d.q2 = q.2.1 ∧ d.q3 = q.2.2.1 ∧ d.q4 = q.2.2.2 ∧
        d.D0 = D0 ∧
        (d.A0 : ℝ) * (d.Mbad : ℝ) ≤ B ^ (1 / 1000000 : ℝ) ∧
        d.sevenTuple = t}
  let D0_union : ℕ → Set (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) :=
    fun D0 => ⋃ fac ∈ fact4 (D0 ^ 2), ⋃ q ∈ qTuples b fac.1 fac.2.1 fac.2.2.1 fac.2.2.2,
      tupSet D0 q
  have hT_sub : T_box ⊆ ⋃ D0 ∈ D0_set, D0_union D0 := by
    intro t ht
    rcases ht with ⟨p, d, hPd, hAM, hD0_gt, rfl⟩
    rcases hP_spec d hPd with ⟨hD_ge, hD_lt, hnd, hbox⟩
    rcases datum_mem_fact4_qTuples hB2 b d hD_ge hD_lt hnd hbox with
      ⟨hD0_pos, hD0_fl, fac, hfac, hq_mem⟩
    have hD0_mem : d.D0 ∈ D0_set :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hD0_pos, hD0_fl⟩, hD0_gt⟩
    exact Set.mem_iUnion₂.mpr ⟨d.D0, hD0_mem,
      Set.mem_iUnion₂.mpr ⟨fac, hfac,
        Set.mem_iUnion₂.mpr ⟨(d.v1, d.q2, d.q3, d.q4), hq_mem,
          ⟨p, d, hPd, rfl, rfl, rfl, rfl, rfl, hAM, rfl⟩⟩⟩⟩
  let Y1 : ℝ := B ^ (1 / 100 : ℝ)
  let Y2 : ℝ := (1 / 2 : ℝ) * B ^ (49 / 100 : ℝ)
  have hD0_bound : ∀ D0 ∈ D0_set,
      (D0_union D0).Finite ∧
      ((D0_union D0).ncard : ℝ) ≤
        (C_fact * C_mult * C_f) * B ^ (3 / 1000 : ℝ) *
          (128 * ((b.V : ℝ) * (b.M : ℝ)) * (1 / (D0 : ℝ) ^ 2) +
           128 * B ^ (4 + 1 / 1000000 : ℝ) * (1 / (D0 : ℝ) ^ 3) +
           if Y2 < (D0 : ℝ) then
             2048 * B ^ 4 * (1 / (D0 : ℝ) ^ 2) +
             2048 * B ^ (404 / 100 + 1 / 1000000 : ℝ) * (1 / (D0 : ℝ) ^ 3)
           else 0) := by
    intro D0 hD0
    have hmem := Finset.mem_filter.mp hD0
    have hicc := Finset.mem_Icc.mp hmem.1
    have hD0_le : (D0 : ℝ) ≤ 2 * B ^ 2 :=
      (by exact_mod_cast hicc.2 : (D0 : ℝ) ≤ (Nat.floor (2 * B ^ 2) : ℝ)).trans
        (Nat.floor_le (by positivity))
    exact D0_union_step3a_bound hB2 hC_fact hC_mult hC_f b hbV hbQ2 hbQ3 hbQ4 hb_VM_gt hb_MQ_gt
      tupSet hicc.1 (hfact D0 hicc.1 hD0_le) fun fac _ q hq =>
        tupSet_step3a_bound hB2 hC_mult hC_f b hbV hbQ2 hbQ3 hbQ4 hbM P_box
          (fun d hd => (hP_spec d hd).2.2.1)
          (fun v1 q2 q3 q4 hv1L hv1U hq2L hq2U hq3L hq3U hq4L hq4U hML hMU
              g0 D0 S hex hD0x hAMx =>
            fiber_step3a_of_master hB2 hC_fib hC_g hC_rho b A2D A3D hA2D hA3D
              P_box (fun d hd => ⟨(hP_spec d hd).1, (hP_spec d hd).2.1, (hP_spec d hd).2.2.1⟩)
              hmaster hrho hbM hv1L hv1U hq2L hq2U hq3L hq3U hq4L hq4U hML hMU hex hD0x hAMx)
          hmult hq
  rcases ncard_biUnion_finset_le D0_set D0_union (fun D0 hD0 => (hD0_bound D0 hD0).1) with
    ⟨hAll_fin, hAll_card⟩
  refine ⟨hAll_fin.subset hT_sub, ?_⟩
  let D0_set2 : Finset ℕ := D0_set.filter (fun D0 => Y2 < (D0 : ℝ))
  have hY1_ge1 : (1 : ℝ) ≤ Y1 := Real.one_le_rpow hB1 (by norm_num)
  have hY2_ge1 : (1 : ℝ) ≤ Y2 := half_B_pow_49_ge_one hB
  have hsum1_sq : (∑ D0 ∈ D0_set, (1 : ℝ) / (D0 : ℝ) ^ 2) ≤ 2 * B ^ (-(1 / 100 : ℝ)) := by
    have h := sum_inv_sq_of_gt (s := D0_set) hY1_ge1 (fun n hn => (Finset.mem_filter.mp hn).2)
    have hY1_inv : Y1 ^ (-(1 : ℝ)) = B ^ (-(1 / 100 : ℝ)) := by
      dsimp [Y1]
      rw [← Real.rpow_mul hBpos.le]
      norm_num
    rwa [hY1_inv] at h
  have hsum1_cu : (∑ D0 ∈ D0_set, (1 : ℝ) / (D0 : ℝ) ^ 3) ≤ (3 / 2 : ℝ) * B ^ (-(2 / 100 : ℝ)) := by
    have h := sum_inv_cube_of_gt (s := D0_set) hY1_ge1 (fun n hn => (Finset.mem_filter.mp hn).2)
    have hY1_inv : Y1 ^ (-(2 : ℝ)) = B ^ (-(2 / 100 : ℝ)) := by
      dsimp [Y1]
      rw [← Real.rpow_mul hBpos.le]
      norm_num
    rwa [hY1_inv] at h
  have hsum2_sq : (∑ D0 ∈ D0_set2, (1 : ℝ) / (D0 : ℝ) ^ 2) ≤ 4 * B ^ (-(49 / 100 : ℝ)) := by
    have h := sum_inv_sq_of_gt (s := D0_set2) hY2_ge1 (fun n hn => (Finset.mem_filter.mp hn).2)
    have hY2_inv : Y2 ^ (-(1 : ℝ)) = 2 * B ^ (-(49 / 100 : ℝ)) := by
      dsimp [Y2]
      rw [Real.mul_rpow (by norm_num) (by positivity),
        Real.rpow_neg (by norm_num), Real.rpow_one,
        ← Real.rpow_mul hBpos.le]
      norm_num
    rw [hY2_inv] at h
    linarith
  have hsum2_cu : (∑ D0 ∈ D0_set2, (1 : ℝ) / (D0 : ℝ) ^ 3) ≤ 6 * B ^ (-(98 / 100 : ℝ)) := by
    have h := sum_inv_cube_of_gt (s := D0_set2) hY2_ge1 (fun n hn => (Finset.mem_filter.mp hn).2)
    have hY2_inv : Y2 ^ (-(2 : ℝ)) = 4 * B ^ (-(98 / 100 : ℝ)) := by
      dsimp [Y2]
      have hhalf : ((1 / 2 : ℝ) ^ (-(2 : ℝ))) = 4 := by
        rw [Real.rpow_neg (by norm_num),
          show (1 / 2 : ℝ) ^ (2 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℕ) by
            rw [← Real.rpow_natCast]; norm_num]
        norm_num
      rw [Real.mul_rpow (by norm_num) (by positivity), hhalf, ← Real.rpow_mul hBpos.le]
      norm_num
    rw [hY2_inv] at h
    linarith
  have hVM_le : (b.V : ℝ) * (b.M : ℝ) ≤ 32 * B ^ 4 := by
    calc (b.V : ℝ) * (b.M : ℝ)
        ≤ (2 * B) * (16 * B ^ 3) := mul_le_mul hbV.le hbM.le (by positivity) (by positivity)
      _ = 32 * B ^ 4 := by ring
  have ht1 : 128 * ((b.V : ℝ) * (b.M : ℝ)) * (∑ D0 ∈ D0_set, (1 : ℝ) / (D0 : ℝ) ^ 2) ≤
      8192 * B ^ (399 / 100 : ℝ) := by
    have hexp : B ^ 4 * B ^ (-(1 / 100 : ℝ)) = B ^ (399 / 100 : ℝ) := by
      rw [← Real.rpow_natCast B 4, ← Real.rpow_add hBpos]
      norm_num
    calc _ ≤ 128 * (32 * B ^ 4) * (2 * B ^ (-(1 / 100 : ℝ))) := by gcongr
      _ = 8192 * B ^ (399 / 100 : ℝ) := by rw [← hexp]; ring
  have ht2 : 128 * B ^ (4 + 1 / 1000000 : ℝ) * (∑ D0 ∈ D0_set, (1 : ℝ) / (D0 : ℝ) ^ 3) ≤
      192 * B ^ (399 / 100 : ℝ) := by
    have hexp : B ^ (4 + 1 / 1000000 : ℝ) * B ^ (-(2 / 100 : ℝ)) =
        B ^ (398 / 100 + 1 / 1000000 : ℝ) := by
      rw [← Real.rpow_add hBpos]
      norm_num
    have hmono : B ^ (398 / 100 + 1 / 1000000 : ℝ) ≤ B ^ (399 / 100 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)
    calc _ ≤ 128 * B ^ (4 + 1 / 1000000 : ℝ) * ((3 / 2 : ℝ) * B ^ (-(2 / 100 : ℝ))) := by gcongr
      _ = 192 * B ^ (398 / 100 + 1 / 1000000 : ℝ) := by rw [← hexp]; ring
      _ ≤ 192 * B ^ (399 / 100 : ℝ) := by gcongr
  have ht3 : 2048 * B ^ 4 * (∑ D0 ∈ D0_set2, (1 : ℝ) / (D0 : ℝ) ^ 2) ≤
      8192 * B ^ (399 / 100 : ℝ) := by
    have hexp : B ^ 4 * B ^ (-(49 / 100 : ℝ)) = B ^ (351 / 100 : ℝ) := by
      rw [← Real.rpow_natCast B 4, ← Real.rpow_add hBpos]
      norm_num
    have hmono : B ^ (351 / 100 : ℝ) ≤ B ^ (399 / 100 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)
    calc _ ≤ 2048 * B ^ 4 * (4 * B ^ (-(49 / 100 : ℝ))) := by gcongr
      _ = 8192 * B ^ (351 / 100 : ℝ) := by rw [← hexp]; ring
      _ ≤ 8192 * B ^ (399 / 100 : ℝ) := by gcongr
  have ht4 : 2048 * B ^ (404 / 100 + 1 / 1000000 : ℝ) *
      (∑ D0 ∈ D0_set2, (1 : ℝ) / (D0 : ℝ) ^ 3) ≤ 12288 * B ^ (399 / 100 : ℝ) := by
    have hexp : B ^ (404 / 100 + 1 / 1000000 : ℝ) * B ^ (-(98 / 100 : ℝ)) =
        B ^ (306 / 100 + 1 / 1000000 : ℝ) := by
      rw [← Real.rpow_add hBpos]
      norm_num
    have hmono : B ^ (306 / 100 + 1 / 1000000 : ℝ) ≤ B ^ (399 / 100 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)
    calc _ ≤ 2048 * B ^ (404 / 100 + 1 / 1000000 : ℝ) * (6 * B ^ (-(98 / 100 : ℝ))) := by gcongr
      _ = 12288 * B ^ (306 / 100 + 1 / 1000000 : ℝ) := by rw [← hexp]; ring
      _ ≤ 12288 * B ^ (399 / 100 : ℝ) := by gcongr
  have hsum_inner :
      (∑ D0 ∈ D0_set,
        (128 * ((b.V : ℝ) * (b.M : ℝ)) * (1 / (D0 : ℝ) ^ 2) +
         128 * B ^ (4 + 1 / 1000000 : ℝ) * (1 / (D0 : ℝ) ^ 3) +
         if Y2 < (D0 : ℝ) then
           2048 * B ^ 4 * (1 / (D0 : ℝ) ^ 2) +
           2048 * B ^ (404 / 100 + 1 / 1000000 : ℝ) * (1 / (D0 : ℝ) ^ 3)
         else 0)) ≤ 28864 * B ^ (399 / 100 : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_filter (s := D0_set) (p := fun D0 => Y2 < (D0 : ℝ)),
      Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    change 128 * ((b.V : ℝ) * (b.M : ℝ)) * (∑ D0 ∈ D0_set, (1 : ℝ) / (D0 : ℝ) ^ 2) +
      128 * B ^ (4 + 1 / 1000000 : ℝ) * (∑ D0 ∈ D0_set, (1 : ℝ) / (D0 : ℝ) ^ 3) +
      (2048 * B ^ 4 * (∑ D0 ∈ D0_set2, (1 : ℝ) / (D0 : ℝ) ^ 2) +
       2048 * B ^ (404 / 100 + 1 / 1000000 : ℝ) * (∑ D0 ∈ D0_set2, (1 : ℝ) / (D0 : ℝ) ^ 3)) ≤ _
    linarith
  have hT_le : (T_box.ncard : ℝ) ≤ ((⋃ D0 ∈ D0_set, D0_union D0).ncard : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard hT_sub hAll_fin
  have hB_final : B ^ (3 / 1000 : ℝ) * B ^ (399 / 100 : ℝ) = B ^ (3993 / 1000 : ℝ) := by
    rw [← Real.rpow_add hBpos]
    norm_num
  calc (T_box.ncard : ℝ)
      ≤ ((⋃ D0 ∈ D0_set, D0_union D0).ncard : ℝ) := hT_le
    _ ≤ ∑ D0 ∈ D0_set, ((D0_union D0).ncard : ℝ) := by exact_mod_cast hAll_card
    _ ≤ ∑ D0 ∈ D0_set,
          ((C_fact * C_mult * C_f) * B ^ (3 / 1000 : ℝ) *
            (128 * ((b.V : ℝ) * (b.M : ℝ)) * (1 / (D0 : ℝ) ^ 2) +
             128 * B ^ (4 + 1 / 1000000 : ℝ) * (1 / (D0 : ℝ) ^ 3) +
             if Y2 < (D0 : ℝ) then
               2048 * B ^ 4 * (1 / (D0 : ℝ) ^ 2) +
               2048 * B ^ (404 / 100 + 1 / 1000000 : ℝ) * (1 / (D0 : ℝ) ^ 3)
             else 0)) := Finset.sum_le_sum fun D0 hD0 => (hD0_bound D0 hD0).2
    _ = (C_fact * C_mult * C_f) * B ^ (3 / 1000 : ℝ) * _ := by rw [← Finset.mul_sum]
    _ ≤ (C_fact * C_mult * C_f) * B ^ (3 / 1000 : ℝ) * (28864 * B ^ (399 / 100 : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_inner (by positivity)
    _ = (28864 * C_fact * C_mult * C_fib * C_rho * (1 + 2 * C_g)) * B ^ (3993 / 1000 : ℝ) := by
        dsimp [C_f]; rw [← hB_final]; ring

private lemma delta_rpow_neg_le_one {b : BoxR1} {B α : ℝ} (hα : 0 ≤ α) :
    (b.Delta B) ^ (-α) ≤ 1 := by
  have hge1 : (1 : ℝ) ≤ b.Delta B := le_max_left 1 _
  calc (b.Delta B) ^ (-α)
      ≤ (b.Delta B) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)
    _ = 1 := Real.rpow_zero _

theorem nondeg_step3a_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, thresholdB1 ≤ B →
      Set.Finite
        {t : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ |
          ∃ (p : Rank2Pair) (d : Rank2Datum p),
            ((∃ b1 : BoxR1, RealizesBoxR1 B b1 d ∧ b1.Pi1 B ≤ B ^ (1 / 100 : ℝ)) ∨
             (∃ b2 : BoxR2, RealizesBoxR2 B b2 d ∧ b2.Pi2 B ≤ B ^ (1 / 100 : ℝ))) ∧
            (d.A0 : ℝ) * (d.Mbad : ℝ) ≤ B ^ (1 / 1000000 : ℝ) ∧
            B ^ (1 / 100 : ℝ) < (d.D0 : ℝ) ∧
            d.sevenTuple = t} ∧
      (Set.ncard
        {t : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ |
          ∃ (p : Rank2Pair) (d : Rank2Datum p),
            ((∃ b1 : BoxR1, RealizesBoxR1 B b1 d ∧ b1.Pi1 B ≤ B ^ (1 / 100 : ℝ)) ∨
             (∃ b2 : BoxR2, RealizesBoxR2 B b2 d ∧ b2.Pi2 B ≤ B ^ (1 / 100 : ℝ))) ∧
            (d.A0 : ℝ) * (d.Mbad : ℝ) ≤ B ^ (1 / 1000000 : ℝ) ∧
            B ^ (1 / 100 : ℝ) < (d.D0 : ℝ) ∧
            d.sevenTuple = t} : ℝ) ≤ C * B ^ 4 := by
  classical
  rcases master_fiber_bound with ⟨C_fib, hC_fib, hmaster1, hmaster2⟩
  rcases geometric_decay_regime1 with ⟨Cg1, hCg1, hgeom1⟩
  rcases geometric_decay_regime2 with ⟨Cg2, hCg2, hgeom2⟩
  rcases dyadic_box_count_and_geom_sum with ⟨C_box, hC_box, hbox_cnt⟩
  rcases rho3_mul_three_omega_bound with ⟨C_rho, hC_rho, hrho⟩
  rcases datum_divisibilities_and_mult.2.2 (1 / 1000 : ℝ) (by norm_num) with
    ⟨C_mult, hC_mult, hmult⟩
  rcases card_fact4_sq_bound with ⟨C_fact, hC_fact, hfact⟩
  let C_g : ℝ := max Cg1 Cg2
  have hC_g : 0 < C_g := lt_of_lt_of_le hCg1 (le_max_left _ _)
  let K : ℝ := 28864 * C_fact * C_mult * C_fib * C_rho * (1 + 2 * C_g)
  refine ⟨C_box * (12000 / 7 : ℝ) ^ 12 * K, by positivity, fun B hB => ?_⟩
  have hB2 : 2 ≤ B := thresholdB1_gt_two.le.trans hB
  have hB1 : 1 ≤ B := by linarith
  have hBpos : 0 < B := by linarith
  rcases hbox_cnt B hB2 with ⟨S1, S2, hS1, hS2, hcard_boxes, _, _⟩
  let S1p : Finset BoxR1 := S1.filter (fun b1 => b1.Pi1 B ≤ B ^ (1 / 100 : ℝ))
  let S2p : Finset BoxR2 := S2.filter (fun b2 => b2.Pi2 B ≤ B ^ (1 / 100 : ℝ))
  let T1 : BoxR1 → Set (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) := fun b1 =>
    {t | ∃ (p : Rank2Pair) (d : Rank2Datum p),
      RealizesBoxR1 B b1 d ∧
      (d.A0 : ℝ) * (d.Mbad : ℝ) ≤ B ^ (1 / 1000000 : ℝ) ∧
      B ^ (1 / 100 : ℝ) < (d.D0 : ℝ) ∧
      d.sevenTuple = t}
  let T2 : BoxR2 → Set (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) := fun b2 =>
    {t | ∃ (p : Rank2Pair) (d : Rank2Datum p),
      RealizesBoxR2 B b2 d ∧
      (d.A0 : ℝ) * (d.Mbad : ℝ) ≤ B ^ (1 / 1000000 : ℝ) ∧
      B ^ (1 / 100 : ℝ) < (d.D0 : ℝ) ∧
      d.sevenTuple = t}
  have hT1_bound : ∀ b1 ∈ S1p, (T1 b1).Finite ∧ ((T1 b1).ncard : ℝ) ≤ K * B ^ (3993 / 1000 : ℝ) := by
    intro b1 hb1
    have hmem : b1 ∈ S1 ∧ b1.Pi1 B ≤ B ^ (1 / 100 : ℝ) := Finset.mem_filter.mp hb1
    have hne : NonemptyR1 B b1 := (hS1 b1).mp hmem.1
    have hgd := hgeom1 B hB2 b1 hne
    have hA2 : b1.A1_2D ≤ C_g * B ^ 4 := by
      have h1 : b1.A1_2D ≤ Cg1 * B ^ 4 := by
        calc b1.A1_2D ≤ Cg1 * B ^ 4 * (b1.Delta B) ^ (-(1 / 2 : ℝ)) := hgd.1
          _ ≤ Cg1 * B ^ 4 * 1 :=
              mul_le_mul_of_nonneg_left (delta_rpow_neg_le_one (by norm_num)) (by positivity)
          _ = Cg1 * B ^ 4 := mul_one _
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have hA3 : b1.A1_3D ≤ C_g * B ^ 4 := by
      have h1 : b1.A1_3D ≤ Cg1 * B ^ 4 := by
        calc b1.A1_3D ≤ Cg1 * B ^ 4 * (b1.Delta B) ^ (-(1 / 14 : ℝ)) := hgd.2.1
          _ ≤ Cg1 * B ^ 4 * 1 :=
              mul_le_mul_of_nonneg_left (delta_rpow_neg_le_one (by norm_num)) (by positivity)
          _ = Cg1 * B ^ 4 := mul_one _
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have hpk := (peak_box_lower_bounds hB).1 b1 hne hmem.2
    have hVM : B ^ (396 / 100 : ℝ) < (b1.V : ℝ) * (b1.M : ℝ) :=
      hpk.2.2.2.2.2.2.2.2.2.2.2.1
    have hMQ : (1 / 4 : ℝ) * B ^ (98 / 100 : ℝ) < (b1.M : ℝ) / ((b1.Q2' : ℝ) * (b1.Q3' : ℝ)) :=
      hpk.2.2.2.2.2.2.2.2.2.2.2.2.2
    refine peak_box_step3a_bound hB hC_fib hC_g hC_rho hC_mult hC_fact
      b1 b1.A1_2D b1.A1_3D hA2 hA3 hVM hMQ (RealizesBoxR1 B b1) hne
      (fun d hd => ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1⟩) ?_
      (fun d => hrho B hB2 d) (hmult B hB2) (hfact B hB2)
    intro v1 q2 q3 q4 hv1L hv1U hq2L hq2U hq3L hq3U hq4L hq4U hML hMU g0 hg0 S
    have hm := hmaster1 B hB2 b1 hne v1 q2 q3 q4 hv1L hv1U hq2L hq2U hq3L hq3U hq4L hq4U
      hML hMU g0 hg0 S 1 (Or.inl rfl)
    simpa [smallOmega] using hm
  have hT2_bound : ∀ b2 ∈ S2p, (T2 b2).Finite ∧ ((T2 b2).ncard : ℝ) ≤ K * B ^ (3993 / 1000 : ℝ) := by
    intro b2 hb2
    have hmem : b2 ∈ S2 ∧ b2.Pi2 B ≤ B ^ (1 / 100 : ℝ) := Finset.mem_filter.mp hb2
    have hne : NonemptyR2 B b2 := (hS2 b2).mp hmem.1
    have hgd := hgeom2 B hB2 b2 hne
    have hA2 : b2.A2_2D ≤ C_g * B ^ 4 := by
      have h1 : b2.A2_2D ≤ Cg2 * B ^ 4 := by
        calc b2.A2_2D ≤ Cg2 * B ^ 4 * (b2.Delta B) ^ (-(1 / 2 : ℝ)) := hgd.1
          _ ≤ Cg2 * B ^ 4 * 1 :=
              mul_le_mul_of_nonneg_left (delta_rpow_neg_le_one (by norm_num)) (by positivity)
          _ = Cg2 * B ^ 4 := mul_one _
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    have hA3 : b2.A2_3D ≤ C_g * B ^ 4 := by
      have h1 : b2.A2_3D ≤ Cg2 * B ^ 4 := by
        calc b2.A2_3D ≤ Cg2 * B ^ 4 * (b2.Delta B) ^ (-(1 / 14 : ℝ)) := hgd.2.1
          _ ≤ Cg2 * B ^ 4 * 1 :=
              mul_le_mul_of_nonneg_left (delta_rpow_neg_le_one (by norm_num)) (by positivity)
          _ = Cg2 * B ^ 4 := mul_one _
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    have hpk := (peak_box_lower_bounds hB).2 b2 hne hmem.2
    have hVM : B ^ (396 / 100 : ℝ) < (b2.V : ℝ) * (b2.M : ℝ) :=
      hpk.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hMQ : (1 / 4 : ℝ) * B ^ (98 / 100 : ℝ) < (b2.M : ℝ) / ((b2.Q2' : ℝ) * (b2.Q3' : ℝ)) :=
      hpk.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    refine peak_box_step3a_bound hB hC_fib hC_g hC_rho hC_mult hC_fact
      b2.toBoxR1 b2.A2_2D b2.A2_3D hA2 hA3 hVM hMQ (RealizesBoxR2 B b2) hne
      (fun d hd => ⟨hd.1, hd.2.1, hd.2.2.1, congrArg BoxR2.toBoxR1 hd.2.2.2.1⟩) ?_
      (fun d => hrho B hB2 d) (hmult B hB2) (hfact B hB2)
    intro v1 q2 q3 q4 hv1L hv1U hq2L hq2U hq3L hq3U hq4L hq4U hML hMU g0 hg0 S
    have hm := hmaster2 B hB2 b2 hne v1 q2 q3 q4 hv1L hv1U hq2L hq2U hq3L hq3U hq4L hq4U
      hML hMU g0 hg0 S 1 (Or.inl rfl)
    simpa [smallOmega] using hm
  rcases ncard_biUnion_finset_le S1p T1 (fun b1 hb1 => (hT1_bound b1 hb1).1) with ⟨hU1_fin, hU1_card⟩
  rcases ncard_biUnion_finset_le S2p T2 (fun b2 hb2 => (hT2_bound b2 hb2).1) with ⟨hU2_fin, hU2_card⟩
  let T_all : Set (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) :=
    {t | ∃ (p : Rank2Pair) (d : Rank2Datum p),
      ((∃ b1 : BoxR1, RealizesBoxR1 B b1 d ∧ b1.Pi1 B ≤ B ^ (1 / 100 : ℝ)) ∨
       (∃ b2 : BoxR2, RealizesBoxR2 B b2 d ∧ b2.Pi2 B ≤ B ^ (1 / 100 : ℝ))) ∧
      (d.A0 : ℝ) * (d.Mbad : ℝ) ≤ B ^ (1 / 1000000 : ℝ) ∧
      B ^ (1 / 100 : ℝ) < (d.D0 : ℝ) ∧
      d.sevenTuple = t}
  have hsub : T_all ⊆ (⋃ b1 ∈ S1p, T1 b1) ∪ (⋃ b2 ∈ S2p, T2 b2) := by
    rintro t ⟨p, d, (⟨b1, hb1, hpi1⟩ | ⟨b2, hb2, hpi2⟩), hAM, hD0, rfl⟩
    · left
      refine Set.mem_iUnion₂.mpr ⟨b1, Finset.mem_filter.mpr ⟨(hS1 b1).mpr ⟨p, d, hb1⟩, hpi1⟩,
        ⟨p, d, hb1, hAM, hD0, rfl⟩⟩
    · right
      refine Set.mem_iUnion₂.mpr ⟨b2, Finset.mem_filter.mpr ⟨(hS2 b2).mpr ⟨p, d, hb2⟩, hpi2⟩,
        ⟨p, d, hb2, hAM, hD0, rfl⟩⟩
  refine ⟨(hU1_fin.union hU2_fin).subset hsub, ?_⟩
  have hnc_le :
      (T_all.ncard : ℝ) ≤
        ((⋃ b1 ∈ S1p, T1 b1).ncard : ℝ) + ((⋃ b2 ∈ S2p, T2 b2).ncard : ℝ) := by
    exact_mod_cast (Set.ncard_le_ncard hsub (hU1_fin.union hU2_fin)).trans
      (Set.ncard_union_le _ _)
  have h1_le : ((⋃ b1 ∈ S1p, T1 b1).ncard : ℝ) ≤ (S1p.card : ℝ) * (K * B ^ (3993 / 1000 : ℝ)) := by
    calc ((⋃ b1 ∈ S1p, T1 b1).ncard : ℝ)
        ≤ ∑ b1 ∈ S1p, ((T1 b1).ncard : ℝ) := by exact_mod_cast hU1_card
      _ ≤ ∑ _b1 ∈ S1p, (K * B ^ (3993 / 1000 : ℝ)) :=
          Finset.sum_le_sum fun b1 hb1 => (hT1_bound b1 hb1).2
      _ = _ := by simp
  have h2_le : ((⋃ b2 ∈ S2p, T2 b2).ncard : ℝ) ≤ (S2p.card : ℝ) * (K * B ^ (3993 / 1000 : ℝ)) := by
    calc ((⋃ b2 ∈ S2p, T2 b2).ncard : ℝ)
        ≤ ∑ b2 ∈ S2p, ((T2 b2).ncard : ℝ) := by exact_mod_cast hU2_card
      _ ≤ ∑ _b2 ∈ S2p, (K * B ^ (3993 / 1000 : ℝ)) :=
          Finset.sum_le_sum fun b2 hb2 => (hT2_bound b2 hb2).2
      _ = _ := by simp
  have hSp_card : (S1p.card : ℝ) + (S2p.card : ℝ) ≤ C_box * (Real.log B) ^ 12 := by
    have h1 : (S1p.card : ℝ) ≤ (S1.card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
    have h2 : (S2p.card : ℝ) ≤ (S2.card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
    linarith
  have hlog : (Real.log B) ^ 12 ≤ (12000 / 7 : ℝ) ^ 12 * B ^ (7 / 1000 : ℝ) :=
    log_pow_12_le hB1
  have hB4 : B ^ (7 / 1000 : ℝ) * B ^ (3993 / 1000 : ℝ) = B ^ 4 := by
    rw [← Real.rpow_add hBpos, ← Real.rpow_natCast B 4]
    norm_num
  calc (T_all.ncard : ℝ)
      ≤ ((⋃ b1 ∈ S1p, T1 b1).ncard : ℝ) + ((⋃ b2 ∈ S2p, T2 b2).ncard : ℝ) := hnc_le
    _ ≤ ((S1p.card : ℝ) + (S2p.card : ℝ)) * (K * B ^ (3993 / 1000 : ℝ)) := by linarith
    _ ≤ (C_box * (Real.log B) ^ 12) * (K * B ^ (3993 / 1000 : ℝ)) :=
        mul_le_mul_of_nonneg_right hSp_card (by positivity)
    _ ≤ (C_box * ((12000 / 7 : ℝ) ^ 12 * B ^ (7 / 1000 : ℝ))) * (K * B ^ (3993 / 1000 : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hC_box.le) (by positivity)
    _ = (C_box * (12000 / 7 : ℝ) ^ 12 * K) * B ^ 4 := by rw [← hB4]; ring

end Cl3SecondMoment
end
