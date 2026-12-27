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
import Formal.Cl3SecondMoment.L7_tuple_counts
import Formal.Cl3SecondMoment.L7_crude_euler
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
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma two_le_thresholdB1 : (2 : ℝ) ≤ thresholdB1 := by
  unfold thresholdB1
  have h1 : (2 : ℝ) ^ (100 : ℕ) + 1 ≤ Real.exp ((2 : ℝ) ^ (100 : ℕ)) :=
    Real.add_one_le_exp _
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (100 : ℕ) := by norm_num
  linarith

private lemma natAbs_cast_real (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
  rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]

private lemma natAbs_sq_cast_real (z : ℤ) : (z.natAbs : ℝ) ^ (2 : ℕ) = (z : ℝ) ^ (2 : ℕ) := by
  rw [natAbs_cast_real, sq_abs]

private lemma log_le_inv_mul_rpow {α : ℝ} (hα : 0 < α) {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ α⁻¹ * x ^ α := by
  have hxpos : 0 < x := by linarith
  have hrpos : 0 < x ^ α := Real.rpow_pos_of_pos hxpos α
  have hlog : α * Real.log x = Real.log (x ^ α) := (Real.log_rpow hxpos α).symm
  have hle : Real.log (x ^ α) ≤ x ^ α := by
    have := Real.log_le_sub_one_of_pos hrpos
    linarith
  rw [← hlog] at hle
  calc Real.log x = α⁻¹ * (α * Real.log x) := by field_simp
    _ ≤ α⁻¹ * x ^ α := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hα.le)

private lemma log_pow12_mul_rpow_le :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 2 ≤ B →
      (Real.log B) ^ (12 : ℕ) * B ^ (-((5 : ℝ) / 10 ^ 7)) ≤ C := by
  let α : ℝ := (5 : ℝ) / (12 * 10 ^ 7)
  have hα : 0 < α := by norm_num [α]
  refine ⟨α⁻¹ ^ (12 : ℕ), by positivity, fun B hB => ?_⟩
  have hB1 : 1 ≤ B := by linarith
  have hBpos : 0 < B := by linarith
  have hlog_nonneg : 0 ≤ Real.log B := Real.log_nonneg hB1
  have hlog : Real.log B ≤ α⁻¹ * B ^ α := log_le_inv_mul_rpow hα hB1
  have hpow : (Real.log B) ^ (12 : ℕ) ≤ (α⁻¹ * B ^ α) ^ (12 : ℕ) :=
    pow_le_pow_left₀ hlog_nonneg hlog 12
  have hpow_eq : (α⁻¹ * B ^ α) ^ (12 : ℕ) = α⁻¹ ^ (12 : ℕ) * B ^ ((5 : ℝ) / 10 ^ 7) := by
    rw [mul_pow, ← Real.rpow_natCast (B ^ α) 12, ← Real.rpow_mul hBpos.le]
    congr 2
    norm_num [α]
  calc (Real.log B) ^ (12 : ℕ) * B ^ (-((5 : ℝ) / 10 ^ 7))
      ≤ (α⁻¹ ^ (12 : ℕ) * B ^ ((5 : ℝ) / 10 ^ 7)) * B ^ (-((5 : ℝ) / 10 ^ 7)) := by
        rw [← hpow_eq]
        exact mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hBpos.le _)
    _ = α⁻¹ ^ (12 : ℕ) * (B ^ ((5 : ℝ) / 10 ^ 7) * B ^ (-((5 : ℝ) / 10 ^ 7))) := by ring
    _ = α⁻¹ ^ (12 : ℕ) * 1 := by
        rw [← Real.rpow_add hBpos, add_neg_cancel, Real.rpow_zero]
    _ = α⁻¹ ^ (12 : ℕ) := mul_one _

private lemma one_add_log_two_mul_sq_le (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 2 ≤ B →
      1 + Real.log (2 * B ^ (2 : ℕ)) ≤ C * B ^ η := by
  refine ⟨1 + Real.log 2 + 2 * η⁻¹, ?_, fun B hB => ?_⟩
  · have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  · have hB1 : 1 ≤ B := by linarith
    have hBpos : 0 < B := by linarith
    have hBη : 1 ≤ B ^ η := Real.one_le_rpow hB1 hη.le
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hsplit : Real.log (2 * B ^ (2 : ℕ)) = Real.log 2 + 2 * Real.log B := by
      rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hBpos.ne'), Real.log_pow]
      push_cast
      rfl
    have hlogB : Real.log B ≤ η⁻¹ * B ^ η := log_le_inv_mul_rpow hη hB1
    rw [hsplit]
    nlinarith

private lemma absNorm_map_conjAut {D : ℕ} [Fact (IsNegFundDisc D)]
    (I : Ideal (NumberField.RingOfIntegers (ImagQuadField D))) :
    Ideal.absNorm (Ideal.map (conjAut D).toRingHom I) = Ideal.absNorm I := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply]
  have e := Ideal.quotientEquiv I (Ideal.map (conjAut D).toRingHom I) (conjAut D) rfl
  exact (Nat.card_congr e.toEquiv).symm

private lemma absNorm_span_natCast {D : ℕ} [Fact (IsNegFundDisc D)] (n : ℕ) :
    Ideal.absNorm (Ideal.span {(n : NumberField.RingOfIntegers (ImagQuadField D))}) = n ^ 2 := by
  rw [Ideal.absNorm_span_singleton]
  have hcast : (n : NumberField.RingOfIntegers (ImagQuadField D)) =
      algebraMap ℤ (NumberField.RingOfIntegers (ImagQuadField D)) (n : ℤ) := by simp
  rw [hcast, Algebra.norm_algebraMap]
  have hrank : Module.finrank ℤ (NumberField.RingOfIntegers (ImagQuadField D)) = 2 := by
    rw [NumberField.RingOfIntegers.rank, ImagQuadField.finrank_eq_two]
  rw [hrank]
  norm_cast

private lemma ringOfIntegers_mkHalf_norm {D : ℕ} [Fact (IsNegFundDisc D)]
    (x : NumberField.RingOfIntegers (ImagQuadField D)) (u v : ℤ)
    (hx : (x : ImagQuadField D) = ImagQuadField.mkHalf D (u : ℚ) (v : ℚ)) :
    u ^ 2 + (D : ℤ) * v ^ 2 = 4 * (Ideal.absNorm (Ideal.span {x}) : ℤ) := by
  have hnonneg : 0 ≤ u ^ 2 + (D : ℤ) * v ^ 2 := by positivity
  let N : ℕ := (u ^ 2 + (D : ℤ) * v ^ 2).toNat
  have hN : (N : ℤ) = u ^ 2 + (D : ℤ) * v ^ 2 := Int.toNat_of_nonneg hnonneg
  have hnat_eq : ∀ k : ℕ, (k : ImagQuadField D) = ⟨(k : ℚ), 0⟩ := by
    intro k
    induction k with
    | zero => ext <;> simp
    | succ k ih =>
      rw [Nat.cast_succ, Nat.cast_succ, ih]
      ext <;> simp <;> rfl
  have hmul : ((4 : ℕ) : NumberField.RingOfIntegers (ImagQuadField D)) * (x * conjAut D x) =
      (N : NumberField.RingOfIntegers (ImagQuadField D)) := by
    let emb := algebraMap (NumberField.RingOfIntegers (ImagQuadField D)) (ImagQuadField D)
    have hemb :
        emb (((4 : ℕ) : NumberField.RingOfIntegers (ImagQuadField D)) * (x * conjAut D x)) =
        emb (N : NumberField.RingOfIntegers (ImagQuadField D)) := by
      rw [map_mul, map_mul, map_natCast, map_natCast]
      change ((4 : ℕ) : ImagQuadField D) *
          ((x : ImagQuadField D) * ImagQuadField.conj (x : ImagQuadField D)) =
        (N : ImagQuadField D)
      have h1 : (N : ℚ) = (u : ℚ) ^ 2 + (D : ℚ) * (v : ℚ) ^ 2 := by exact_mod_cast hN
      have h4 : (4 : ImagQuadField D) = ⟨(4 : ℚ), 0⟩ := by
        simpa using hnat_eq 4
      rw [hx, hnat_eq 4, hnat_eq N, h1]
      ext <;> simp [ImagQuadField.conj, ImagQuadField.mkHalf] <;>
        rw [h4] <;> simp <;> ring
    exact Subtype.ext hemb
  have hspan : Ideal.span {(N : NumberField.RingOfIntegers (ImagQuadField D))} =
      Ideal.span {((4 : ℕ) : NumberField.RingOfIntegers (ImagQuadField D))} *
        (Ideal.span {x} * Ideal.span {conjAut D x}) := by
    rw [← hmul, Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton]
  have hnorm : Ideal.absNorm (Ideal.span {(N : NumberField.RingOfIntegers (ImagQuadField D))}) =
      Ideal.absNorm (Ideal.span {((4 : ℕ) : NumberField.RingOfIntegers (ImagQuadField D))}) *
        (Ideal.absNorm (Ideal.span {x}) * Ideal.absNorm (Ideal.span {conjAut D x})) := by
    rw [hspan, map_mul, map_mul]
  have hconj : Ideal.absNorm (Ideal.span {conjAut D x}) = Ideal.absNorm (Ideal.span {x}) := by
    have hmap : Ideal.span {conjAut D x} = Ideal.map (conjAut D).toRingHom (Ideal.span {x}) := by
      rw [Ideal.map_span, Set.image_singleton]
      rfl
    rw [hmap, absNorm_map_conjAut]
  rw [absNorm_span_natCast N, absNorm_span_natCast 4, hconj] at hnorm
  have hNeq : N = 4 * Ideal.absNorm (Ideal.span {x}) := by nlinarith
  omega

private lemma datum_coord_upper_bounds {B : ℝ} (hB : 2 ≤ B)
    {p : Rank2Pair} (d : Rank2Datum p)
    (hD_lo : B ^ 4 ≤ (p.D : ℝ)) (hD_hi : (p.D : ℝ) < 2 * B ^ 4) (hnd : d.IsNondeg) :
    (d.v1.natAbs : ℝ) < 2 * B ∧
    (d.q2.natAbs : ℝ) < 2 * B ∧
    (d.q3.natAbs : ℝ) < 2 * B ∧
    (d.q4.natAbs : ℝ) < 2 * B ∧
    (d.M1.natAbs : ℝ) < 16 * B ^ 3 ∧
    d.q2 ≠ 0 ∧ d.q3 ≠ 0 ∧ d.q4 ≠ 0 := by
  have hBpos : 0 < B := by linarith
  have hy_lt : ∀ y : ℕ, 3 * y ^ 2 ≤ p.D → (y : ℝ) < B ^ 2 := by
    intro y hy
    have h1 : 3 * (y : ℝ) ^ 2 ≤ (p.D : ℝ) := by exact_mod_cast hy
    have h2 : (y : ℝ) ^ 2 < (B ^ 2) ^ 2 := by nlinarith
    nlinarith [Nat.cast_nonneg (α := ℝ) y]
  have hy2 : (d.y2 : ℝ) < B ^ 2 := hy_lt d.y2 d.hy2_sq
  have hy3 : (d.y3 : ℝ) < B ^ 2 := hy_lt d.y3 d.hy3_sq
  have hy4 : (d.y4 : ℝ) < B ^ 2 := hy_lt d.y4 d.hy4_sq
  have hbeta1 : d.u1 ^ 2 + (p.D : ℤ) * d.v1 ^ 2 = 4 * ((d.y2 * d.y3 * d.y4 : ℕ) : ℤ) := by
    have h := ringOfIntegers_mkHalf_norm d.beta1 d.u1 d.v1 d.hbeta1_eq
    rw [d.hbeta1_span, map_mul, map_mul] at h
    simpa [d.hy2_def, d.hy3_def, d.hy4_def, idealNorm] using h
  have hv1_lt : (d.v1.natAbs : ℝ) < 2 * B := by
    have h1 : (d.u1 : ℝ) ^ 2 + (p.D : ℝ) * (d.v1 : ℝ) ^ 2 =
        4 * (d.y2 : ℝ) * (d.y3 : ℝ) * (d.y4 : ℝ) := by
      have := congrArg (Int.cast (R := ℝ)) hbeta1
      push_cast at this
      linarith
    have hprod : (d.y2 : ℝ) * (d.y3 : ℝ) * (d.y4 : ℝ) < B ^ 6 := by
      have hy23 : (d.y2 : ℝ) * (d.y3 : ℝ) < B ^ 2 * B ^ 2 :=
        mul_lt_mul'' hy2 hy3 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hy234 : (d.y2 : ℝ) * (d.y3 : ℝ) * (d.y4 : ℝ) < (B ^ 2 * B ^ 2) * B ^ 2 :=
        mul_lt_mul'' hy23 hy4 (by positivity) (Nat.cast_nonneg _)
      linarith
    have hsq : (d.v1 : ℝ) ^ 2 < (2 * B) ^ 2 := by
      have hDv : B ^ 4 * (d.v1 : ℝ) ^ 2 ≤ (p.D : ℝ) * (d.v1 : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hD_lo (sq_nonneg _)
      have hDv_lt : B ^ 4 * (d.v1 : ℝ) ^ 2 < B ^ 4 * (2 * B) ^ 2 := by
        nlinarith [sq_nonneg (d.u1 : ℝ)]
      exact lt_of_mul_lt_mul_left hDv_lt (by positivity)
    have habs : (d.v1.natAbs : ℝ) ^ 2 = (d.v1 : ℝ) ^ 2 := natAbs_sq_cast_real d.v1
    nlinarith [Nat.cast_nonneg (α := ℝ) d.v1.natAbs]
  have hq_lt : ∀ (α : NumberField.RingOfIntegers (ImagQuadField p.D))
      (a : Ideal (NumberField.RingOfIntegers (ImagQuadField p.D)))
      (y : ℕ) (w q : ℤ),
      (α : ImagQuadField p.D) = ImagQuadField.mkHalf p.D (w : ℚ) (q : ℚ) →
      Ideal.span {α} = a ^ 3 →
      y = idealNorm a →
      (y : ℝ) < B ^ 2 →
      (q.natAbs : ℝ) < 2 * B := by
    intro α a y w q hαeq hαspan hydef hylt
    have h := ringOfIntegers_mkHalf_norm α w q hαeq
    rw [hαspan, map_pow] at h
    have h1 : (w : ℝ) ^ 2 + (p.D : ℝ) * (q : ℝ) ^ 2 = 4 * (y : ℝ) ^ 3 := by
      have h' : w ^ 2 + (p.D : ℤ) * q ^ 2 = 4 * ((y ^ 3 : ℕ) : ℤ) := by
        simpa [hydef, idealNorm] using h
      have := congrArg (Int.cast (R := ℝ)) h'
      push_cast at this
      exact this
    have hy3_lt : (y : ℝ) ^ 3 < B ^ 6 := by
      have h2 : (y : ℝ) * (y : ℝ) < B ^ 2 * B ^ 2 :=
        mul_lt_mul'' hylt hylt (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have h3 : (y : ℝ) * (y : ℝ) * (y : ℝ) < (B ^ 2 * B ^ 2) * B ^ 2 :=
        mul_lt_mul'' h2 hylt (by positivity) (Nat.cast_nonneg _)
      linarith
    have hsq : (q : ℝ) ^ 2 < (2 * B) ^ 2 := by
      have hDq : B ^ 4 * (q : ℝ) ^ 2 ≤ (p.D : ℝ) * (q : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hD_lo (sq_nonneg _)
      have hDq_lt : B ^ 4 * (q : ℝ) ^ 2 < B ^ 4 * (2 * B) ^ 2 := by
        nlinarith [sq_nonneg (w : ℝ)]
      exact lt_of_mul_lt_mul_left hDq_lt (by positivity)
    have habs : (q.natAbs : ℝ) ^ 2 = (q : ℝ) ^ 2 := natAbs_sq_cast_real q
    nlinarith [Nat.cast_nonneg (α := ℝ) q.natAbs]
  have hq2_lt : (d.q2.natAbs : ℝ) < 2 * B :=
    hq_lt d.alpha2 d.a2 d.y2 d.w2 d.q2 d.halpha2_eq d.halpha2_span d.hy2_def hy2
  have hq3_lt : (d.q3.natAbs : ℝ) < 2 * B :=
    hq_lt d.alpha3 d.a3 d.y3 d.w3 d.q3 d.halpha3_eq d.halpha3_span d.hy3_def hy3
  have hq4_lt : (d.q4.natAbs : ℝ) < 2 * B :=
    hq_lt d.alpha4 d.a4 d.y4 d.w4 d.q4 d.halpha4_eq d.halpha4_span d.hy4_def hy4
  have hM1_lt : (d.M1.natAbs : ℝ) < 16 * B ^ 3 := by
    have hq2' : |(d.q2 : ℝ)| < 2 * B := by rwa [← natAbs_cast_real]
    have hq3' : |(d.q3 : ℝ)| < 2 * B := by rwa [← natAbs_cast_real]
    have hq4' : |(d.q4 : ℝ)| < 2 * B := by rwa [← natAbs_cast_real]
    have hv1' : |(d.v1 : ℝ)| < 2 * B := by rwa [← natAbs_cast_real]
    have hprod : |(d.q2 : ℝ)| * |(d.q3 : ℝ)| * |(d.q4 : ℝ)| < 8 * B ^ 3 := by
      have h23 : |(d.q2 : ℝ)| * |(d.q3 : ℝ)| < (2 * B) * (2 * B) :=
        mul_lt_mul'' hq2' hq3' (abs_nonneg _) (abs_nonneg _)
      have h234 : |(d.q2 : ℝ)| * |(d.q3 : ℝ)| * |(d.q4 : ℝ)| < ((2 * B) * (2 * B)) * (2 * B) :=
        mul_lt_mul'' h23 hq4' (by positivity) (abs_nonneg _)
      linarith
    have hv3 : |(d.v1 : ℝ)| ^ 3 < 8 * B ^ 3 := by
      have hv2 : |(d.v1 : ℝ)| * |(d.v1 : ℝ)| < (2 * B) * (2 * B) :=
        mul_lt_mul'' hv1' hv1' (abs_nonneg _) (abs_nonneg _)
      have hv23 : |(d.v1 : ℝ)| * |(d.v1 : ℝ)| * |(d.v1 : ℝ)| < ((2 * B) * (2 * B)) * (2 * B) :=
        mul_lt_mul'' hv2 hv1' (by positivity) (abs_nonneg _)
      linarith
    have htri : |(d.M1 : ℝ)| ≤ |(d.q2 : ℝ) * (d.q3 : ℝ) * (d.q4 : ℝ)| + |(d.v1 : ℝ) ^ 3| := by
      rw [show (d.M1 : ℝ) = (d.q2 : ℝ) * (d.q3 : ℝ) * (d.q4 : ℝ) - (d.v1 : ℝ) ^ 3 by
        simp [Rank2Datum.M1]]
      exact abs_sub _ _
    rw [abs_mul, abs_mul, abs_pow] at htri
    rw [natAbs_cast_real]
    linarith
  have hdiv := datum_divisibilities_and_mult.1 B hB d hD_lo hD_hi hnd
  rcases hdiv.2.2.2.2.2.2.2.2.2 with ⟨_, q2', q3', q4', _, hq2e, hq3e, hq4e, _, hq2n, hq3n, hq4n, _⟩
  have hq2_ne : d.q2 ≠ 0 := by
    rw [hq2e]
    exact mul_ne_zero (Int.natCast_ne_zero.mpr d.badPrimeSpec.B2_pos.ne') hq2n
  have hq3_ne : d.q3 ≠ 0 := by
    rw [hq3e]
    exact mul_ne_zero (Int.natCast_ne_zero.mpr d.badPrimeSpec.B3_pos.ne') hq3n
  have hq4_ne : d.q4 ≠ 0 := by
    rw [hq4e]
    exact mul_ne_zero (Int.natCast_ne_zero.mpr d.badPrimeSpec.B4_pos.ne') hq4n
  exact ⟨hv1_lt, hq2_lt, hq3_lt, hq4_lt, hM1_lt, hq2_ne, hq3_ne, hq4_ne⟩

private lemma dyadExp_bounds {z m : ℕ} (hz : 1 ≤ z) (hm : dyadExp z = m) :
    2 ^ m ≤ z ∧ z < 2 * 2 ^ m := by
  unfold dyadExp at hm
  subst hm
  refine ⟨Nat.pow_log_le_self 2 (by omega), ?_⟩
  have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) z
  rw [pow_succ'] at h
  exact h

private lemma int_abs_iff_natAbs (a : ℕ) (z : ℤ) :
    ((a : ℤ) ≤ |z| ∧ |z| < 2 * (a : ℤ)) ↔ (a ≤ z.natAbs ∧ z.natAbs < 2 * a) := by
  rw [Int.abs_eq_natAbs]
  omega

private lemma rho3PrimeCount_le_three {p : ℕ} (hp : p.Prime) (C : ℤ) :
    rho3PrimeCount p C ≤ 3 := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hC : (C : ZMod p) = 0
  · rw [rho3PrimeCount_eq_card_filter]
    have hemp :
        Finset.univ.filter (fun r : (ZMod p)ˣ => (r : ZMod p) ^ 3 = (C : ZMod p)) = ∅ := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rw [hC]
      exact pow_ne_zero 3 r.ne_zero
    rw [hemp, Finset.card_empty]
    omega
  · let U : (ZMod p)ˣ := Units.mk0 (C : ZMod p) hC
    have h1 : ∀ (q : ℕ), q = p ^ 1 → ∀ (V : (ZMod q)ˣ),
        Nat.card {x : (ZMod q)ˣ // x ^ 3 = V} ≤ 3 := by
      rintro _ rfl V
      exact (card_unit_cube_roots_prime_pow hp (le_refl 1) V).1
    have hcard : Nat.card {r : (ZMod p)ˣ // r ^ 3 = U} ≤ 3 :=
      h1 p (pow_one p).symm U
    have heq : rho3PrimeCount p C = Nat.card {r : (ZMod p)ˣ // r ^ 3 = U} := by
      unfold rho3PrimeCount
      refine Nat.card_congr (Equiv.subtypeEquivRight fun r => ?_)
      rw [Units.ext_iff, Units.val_pow_eq_pow_val]
      simp [U]
    rw [heq]
    exact hcard

private lemma rho3Count_le_three_pow_omega (m : ℕ) (C : ℤ) :
    rho3Count m C ≤ 3 ^ smallOmega m := by
  unfold rho3Count smallOmega
  calc ∏ p ∈ m.primeFactors.filter (fun p => p % 3 = 1), rho3PrimeCount p C
      ≤ ∏ _p ∈ m.primeFactors.filter (fun p => p % 3 = 1), 3 := by
        refine Finset.prod_le_prod' fun p hp => ?_
        exact rho3PrimeCount_le_three (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1 C
    _ = 3 ^ (m.primeFactors.filter (fun p => p % 3 = 1)).card := by simp
    _ ≤ 3 ^ m.primeFactors.card :=
        Nat.pow_le_pow_right (by norm_num) (Finset.card_le_card (Finset.filter_subset _ _))

private lemma smallOmega_le_of_dvd {a b : ℕ} (hab : a ∣ b) (hb : b ≠ 0) :
    smallOmega a ≤ smallOmega b := by
  unfold smallOmega
  refine Finset.card_le_card fun p hp => ?_
  rw [Nat.mem_primeFactors] at hp ⊢
  exact ⟨hp.1, dvd_trans hp.2.1 hab, hb⟩

private lemma datum_Mbad_dvd_M1 {pair : Rank2Pair} (d : Rank2Datum pair) (hM1 : d.M1 ≠ 0) :
    d.Mbad ∣ d.M1.natAbs := by
  have hne : d.M1.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hM1
  have hself := Nat.prod_factorization_pow_eq_self hne
  rw [Finsupp.prod] at hself
  rw [← hself]
  unfold Rank2Datum.Mbad BadPrimeSpec.Mbad
  rw [d.badPrimeSpec_primes]
  have heq : ∏ p ∈ d.badPrimes, p ^ (d.badPrimeSpec.tau p).e =
      ∏ p ∈ d.badPrimes, p ^ (d.M1.natAbs.factorization p) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [d.badPrimeSpec_tau hp]
    rfl
  rw [heq]
  refine Finset.prod_dvd_prod_of_subset _ _ _ ?_
  intro p hp
  have hpf : p ∈ d.M1.natAbs.primeFactors := (Finset.mem_filter.mp hp).1
  simpa using hpf

private lemma rho3_mul_three_pow_omega_bound (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : ℝ), 2 ≤ B →
      ∀ (S : BadPrimeSpec) (M1 C0 : ℤ),
        M1 ≠ 0 →
        S.Mbad ∣ M1.natAbs →
        (M1.natAbs : ℝ) < 32 * B ^ (3 : ℕ) →
        (rho3Count (S.Mgood M1) C0 : ℝ) * (3 : ℝ) ^ (smallOmega S.Mbad) ≤ C * B ^ η := by
  obtain ⟨C0', hC0', htau⟩ := tau_le_const_mul_rpow (η / 12) (by positivity)
  refine ⟨C0' ^ (4 : ℕ) * (32 : ℝ) ^ (η / 3), by positivity,
    fun B hB S M1 C0 hM1 hMbad_dvd hM1_lt => ?_⟩
  have hBpos : 0 < B := by linarith
  have hM1_ne : M1.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hM1
  have hM1_pos : 1 ≤ M1.natAbs := Nat.pos_of_ne_zero hM1_ne
  have hgood_dvd : S.Mgood M1 ∣ M1.natAbs := Nat.div_dvd_of_dvd hMbad_dvd
  have hnat : rho3Count (S.Mgood M1) C0 * 3 ^ smallOmega S.Mbad ≤ tau M1.natAbs ^ 4 := by
    have h1 : rho3Count (S.Mgood M1) C0 ≤ 3 ^ smallOmega M1.natAbs :=
      le_trans (rho3Count_le_three_pow_omega _ _)
        (Nat.pow_le_pow_right (by norm_num) (smallOmega_le_of_dvd hgood_dvd hM1_ne))
    have h2 : 3 ^ smallOmega S.Mbad ≤ 3 ^ smallOmega M1.natAbs :=
      Nat.pow_le_pow_right (by norm_num) (smallOmega_le_of_dvd hMbad_dvd hM1_ne)
    calc rho3Count (S.Mgood M1) C0 * 3 ^ smallOmega S.Mbad
        ≤ 3 ^ smallOmega M1.natAbs * 3 ^ smallOmega M1.natAbs := Nat.mul_le_mul h1 h2
      _ = 9 ^ smallOmega M1.natAbs := by
          rw [← mul_pow]
          norm_num
      _ ≤ tau M1.natAbs ^ 4 :=
          pow_omega_le_tau_pow.1 M1.natAbs 9 4 hM1_pos (by norm_num) (by norm_num)
  have hcast : (rho3Count (S.Mgood M1) C0 : ℝ) * (3 : ℝ) ^ (smallOmega S.Mbad) ≤
      (tau M1.natAbs : ℝ) ^ (4 : ℕ) := by
    exact_mod_cast hnat
  have htau4 : (tau M1.natAbs : ℝ) ^ (4 : ℕ) ≤
      C0' ^ (4 : ℕ) * (M1.natAbs : ℝ) ^ (η / 3) := by
    calc (tau M1.natAbs : ℝ) ^ (4 : ℕ)
        ≤ (C0' * (M1.natAbs : ℝ) ^ (η / 12)) ^ (4 : ℕ) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (htau M1.natAbs hM1_pos) 4
      _ = C0' ^ (4 : ℕ) * ((M1.natAbs : ℝ) ^ (η / 12)) ^ (4 : ℕ) := mul_pow _ _ _
      _ = C0' ^ (4 : ℕ) * (M1.natAbs : ℝ) ^ (η / 3) := by
          rw [← Real.rpow_natCast ((M1.natAbs : ℝ) ^ (η / 12)) 4,
              ← Real.rpow_mul (Nat.cast_nonneg _)]
          congr 2
          ring
  have hrpow : (M1.natAbs : ℝ) ^ (η / 3) ≤ (32 : ℝ) ^ (η / 3) * B ^ η := by
    calc (M1.natAbs : ℝ) ^ (η / 3)
        ≤ (32 * B ^ (3 : ℕ)) ^ (η / 3) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hM1_lt.le (by positivity)
      _ = (32 : ℝ) ^ (η / 3) * (B ^ (3 : ℕ)) ^ (η / 3) :=
          Real.mul_rpow (by norm_num) (by positivity)
      _ = (32 : ℝ) ^ (η / 3) * B ^ η := by
          rw [← Real.rpow_natCast B 3, ← Real.rpow_mul hBpos.le]
          congr 2
          ring
  calc (rho3Count (S.Mgood M1) C0 : ℝ) * (3 : ℝ) ^ (smallOmega S.Mbad)
      ≤ C0' ^ (4 : ℕ) * (M1.natAbs : ℝ) ^ (η / 3) := le_trans hcast htau4
    _ ≤ C0' ^ (4 : ℕ) * ((32 : ℝ) ^ (η / 3) * B ^ η) :=
        mul_le_mul_of_nonneg_left hrpow (by positivity)
    _ = C0' ^ (4 : ℕ) * (32 : ℝ) ^ (η / 3) * B ^ η := by ring

private lemma inv_prod_s2_le (S : BadPrimeSpec) :
    (∏ p ∈ S.primes,
      (p : ℝ) ^ ((S.tau p).s2 - (S.tau p).a + (if p ∣ S.Plin then (1 : ℕ) else 0)))⁻¹ ≤
    (S.A0 : ℝ) * ∏ p ∈ S.primes, (p : ℝ) ^ (-((S.tau p).s2 : ℤ)) := by
  have hpos : 0 < ∏ p ∈ S.primes, (p : ℝ) ^ ((S.tau p).s2 - (S.tau p).a) := by
    refine Finset.prod_pos fun p hp => ?_
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (S.prime_of_mem_primes hp).pos
    positivity
  have hle : (∏ p ∈ S.primes, (p : ℝ) ^ ((S.tau p).s2 - (S.tau p).a)) ≤
      ∏ p ∈ S.primes,
        (p : ℝ) ^ ((S.tau p).s2 - (S.tau p).a + (if p ∣ S.Plin then (1 : ℕ) else 0)) := by
    refine Finset.prod_le_prod₀ (fun p _ => by positivity) fun p hp => ?_
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (S.prime_of_mem_primes hp).one_lt.le
    exact pow_le_pow_right₀ hp1 (Nat.le_add_right _ _)
  refine le_trans (inv_anti₀ hpos hle) ?_
  rw [← Finset.prod_inv_distrib]
  unfold BadPrimeSpec.A0
  rw [Nat.cast_prod, ← Finset.prod_mul_distrib]
  refine le_of_eq (Finset.prod_congr rfl fun p hp => ?_)
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (S.prime_of_mem_primes hp).ne_zero
  have ha_le : (S.tau p).a ≤ (S.tau p).s2 := by unfold LocalType.s2; omega
  rw [Nat.cast_pow, ← zpow_natCast (p : ℝ) ((S.tau p).s2 - (S.tau p).a), ← zpow_neg,
      ← zpow_natCast (p : ℝ) (S.tau p).a, ← zpow_add₀ hp0]
  congr 1
  omega

private lemma inv_prod_s3_le (S : BadPrimeSpec) :
    (∏ p ∈ S.primes,
      (p : ℝ) ^ ((S.tau p).s3 - ((S.tau p).a : ℤ) +
        (if p ∣ S.Plin then (1 : ℤ) else 0)))⁻¹ ≤
    (S.A0 : ℝ) * ∏ p ∈ S.primes, (p : ℝ) ^ (-(S.tau p).s3) := by
  have hpos : 0 < ∏ p ∈ S.primes, (p : ℝ) ^ ((S.tau p).s3 - ((S.tau p).a : ℤ)) := by
    refine Finset.prod_pos fun p hp => ?_
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (S.prime_of_mem_primes hp).pos
    exact zpow_pos hp_pos _
  have hle : (∏ p ∈ S.primes, (p : ℝ) ^ ((S.tau p).s3 - ((S.tau p).a : ℤ))) ≤
      ∏ p ∈ S.primes,
        (p : ℝ) ^ ((S.tau p).s3 - ((S.tau p).a : ℤ) +
          (if p ∣ S.Plin then (1 : ℤ) else 0)) := by
    refine Finset.prod_le_prod₀ (fun p _ => zpow_nonneg (Nat.cast_nonneg _) _) fun p hp => ?_
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (S.prime_of_mem_primes hp).one_lt.le
    apply zpow_le_zpow_right₀ hp1
    split_ifs <;> omega
  refine le_trans (inv_anti₀ hpos hle) ?_
  rw [← Finset.prod_inv_distrib]
  unfold BadPrimeSpec.A0
  rw [Nat.cast_prod, ← Finset.prod_mul_distrib]
  refine le_of_eq (Finset.prod_congr rfl fun p hp => ?_)
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (S.prime_of_mem_primes hp).ne_zero
  rw [Nat.cast_pow, ← zpow_neg, ← zpow_natCast (p : ℝ) (S.tau p).a, ← zpow_add₀ hp0]
  congr 1
  ring

private lemma prod_s2_le_one (S : BadPrimeSpec) :
    (∏ p ∈ S.primes, (p : ℝ) ^ (-((S.tau p).s2 : ℤ))) ≤ 1 := by
  refine Finset.prod_le_one₀ (fun p _ => zpow_nonneg (Nat.cast_nonneg _) _) fun p hp => ?_
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast (S.prime_of_mem_primes hp).one_lt.le
  exact zpow_le_one_of_nonpos₀ hp1 (by omega)

private lemma prod_s3_le_one {S : BadPrimeSpec} (hS : S.IsValid) :
    (∏ p ∈ S.primes, (p : ℝ) ^ (-(S.tau p).s3)) ≤ 1 := by
  refine Finset.prod_le_one₀ (fun p _ => zpow_nonneg (Nat.cast_nonneg _) _) fun p hp => ?_
  have hpr : p.Prime := S.prime_of_mem_primes hp
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.one_lt.le
  have hs3 := (s3_ge_ceil_sixth hpr).1 (S.tau p) (hS p hp)
  exact zpow_le_one_of_nonpos₀ hp1 (by omega)

private lemma boxR1_A1_2D_nonneg (b : BoxR1) : 0 ≤ b.A1_2D := by
  unfold BoxR1.A1_2D
  positivity

private lemma boxR1_A1_3D_nonneg (b : BoxR1) : 0 ≤ b.A1_3D := by
  unfold BoxR1.A1_3D
  have hH4 : 0 ≤ b.H4eff := by
    unfold BoxR1.H4eff
    exact le_min (by positivity) (le_min (by positivity) (by positivity))
  positivity

private lemma boxR2_Dmid_pos (b : BoxR2) : 0 < b.Dmid := by
  have hd2 : 0 < boxDelta (b.Y2 : ℝ) (b.V : ℝ) (b.M : ℝ) (b.H2 : ℝ) := by
    unfold boxDelta BoxR1.Y2 BoxR1.V BoxR1.M BoxR1.H2
    positivity
  have hd3 : 0 < boxDelta (b.Y3 : ℝ) (b.V : ℝ) (b.M : ℝ) (b.H3 : ℝ) := by
    unfold boxDelta BoxR1.Y3 BoxR1.V BoxR1.M BoxR1.H3
    positivity
  have hdmid : 0 < boxDeltaMid (b.Y2 : ℝ) (b.Y3 : ℝ) (b.Y4 : ℝ) (b.V : ℝ) (b.M : ℝ)
      (b.H2 : ℝ) (b.H3 : ℝ) (b.H4 : ℝ) := by
    unfold boxDeltaMid median3
    exact lt_max_of_lt_left (lt_min hd2 hd3)
  unfold BoxR2.Dmid boxDmid
  split_ifs
  · norm_num
  · exact inv_pos.mpr hdmid

private lemma boxR2_Wmid_nonneg (b : BoxR2) : 0 ≤ b.Wmid := by
  unfold BoxR2.Wmid boxWMid median3 boxW
  exact le_max_of_le_left (le_min (by positivity) (by positivity))

private lemma boxR2_A2_2D_nonneg (b : BoxR2) : 0 ≤ b.A2_2D := by
  have hD := boxR2_Dmid_pos b
  have hW := boxR2_Wmid_nonneg b
  unfold BoxR2.A2_2D
  positivity

private lemma boxR2_A2_3D_nonneg (b : BoxR2) : 0 ≤ b.A2_3D := by
  have hD := boxR2_Dmid_pos b
  unfold BoxR2.A2_3D
  positivity

private lemma step1_fiber_pointwise_bound
    {C_fib C_rho B A2D A3D VM : ℝ} {g0 : ℕ} {S : BadPrimeSpec} {M1 C0 : ℤ}
    (hC_fib : 0 < C_fib) (hC_rho : 0 < C_rho) (hB : 0 < B)
    (hVM : 0 < VM) (hA2D : 0 ≤ A2D) (hA3D : 0 ≤ A3D) (hg0 : 1 ≤ g0)
    (hrho : (rho3Count (S.Mgood M1) C0 : ℝ) * (3 : ℝ) ^ (smallOmega S.Mbad) ≤
      C_rho * B ^ ((10 : ℝ) ^ (-8 : ℤ))) :
    C_fib * (rho3Count (S.Mgood M1) C0 : ℝ) * (3 : ℝ) ^ (smallOmega S.Mbad) *
      ((1 : ℝ) +
        (A2D / VM) *
          ((S.Mbad : ℝ) /
            ((g0 : ℝ) *
              (∏ p ∈ S.primes,
                (p : ℝ) ^ ((S.tau p).s2 - (S.tau p).a +
                  (if p ∣ S.Plin then (1 : ℕ) else 0))))) +
        (A3D / VM) *
          ((S.Mbad : ℝ) /
            ((g0 : ℝ) ^ 3 *
              (∏ p ∈ S.primes,
                (p : ℝ) ^ ((S.tau p).s3 - ((S.tau p).a : ℤ) +
                  (if p ∣ S.Plin then (1 : ℤ) else 0)))))) ≤
    C_fib * C_rho * B ^ ((10 : ℝ) ^ (-8 : ℤ)) *
      (1 +
        (A2D / VM) * ((S.A0 : ℝ) * (S.Mbad : ℝ)) * (g0 : ℝ)⁻¹ *
          (∏ p ∈ S.primes, (p : ℝ) ^ (-((S.tau p).s2 : ℤ))) +
        (A3D / VM) * ((S.A0 : ℝ) * (S.Mbad : ℝ)) * (g0 : ℝ)⁻¹ *
          (∏ p ∈ S.primes, (p : ℝ) ^ (-(S.tau p).s3))) := by
  have hg0_ge1 : (1 : ℝ) ≤ (g0 : ℝ) := by exact_mod_cast hg0
  have hg0_pos : (0 : ℝ) < (g0 : ℝ) := by linarith
  let p2 : ℝ := ∏ p ∈ S.primes,
    (p : ℝ) ^ ((S.tau p).s2 - (S.tau p).a + (if p ∣ S.Plin then (1 : ℕ) else 0))
  let p3 : ℝ := ∏ p ∈ S.primes,
    (p : ℝ) ^ ((S.tau p).s3 - ((S.tau p).a : ℤ) + (if p ∣ S.Plin then (1 : ℤ) else 0))
  let w2 : ℝ := ∏ p ∈ S.primes, (p : ℝ) ^ (-((S.tau p).s2 : ℤ))
  let w3 : ℝ := ∏ p ∈ S.primes, (p : ℝ) ^ (-(S.tau p).s3)
  have hp2_nn : 0 ≤ p2 := Finset.prod_nonneg fun p _ => by positivity
  have hp3_nn : 0 ≤ p3 := Finset.prod_nonneg fun p _ => zpow_nonneg (Nat.cast_nonneg _) _
  have hi2 : p2⁻¹ ≤ (S.A0 : ℝ) * w2 := inv_prod_s2_le S
  have hi3 : p3⁻¹ ≤ (S.A0 : ℝ) * w3 := inv_prod_s3_le S
  have hg3 : ((g0 : ℝ) ^ (3 : ℕ))⁻¹ ≤ (g0 : ℝ)⁻¹ :=
    inv_anti₀ hg0_pos (le_self_pow₀ hg0_ge1 (by norm_num : 3 ≠ 0))
  have ht2 : (A2D / VM) * ((S.Mbad : ℝ) / ((g0 : ℝ) * p2)) ≤
      (A2D / VM) * ((S.A0 : ℝ) * (S.Mbad : ℝ)) * (g0 : ℝ)⁻¹ * w2 := by
    have hf : (S.Mbad : ℝ) / ((g0 : ℝ) * p2) ≤ ((S.A0 : ℝ) * (S.Mbad : ℝ)) * (g0 : ℝ)⁻¹ * w2 := by
      rw [div_eq_mul_inv, mul_inv]
      calc (S.Mbad : ℝ) * ((g0 : ℝ)⁻¹ * p2⁻¹)
          ≤ (S.Mbad : ℝ) * ((g0 : ℝ)⁻¹ * ((S.A0 : ℝ) * w2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hi2 (by positivity)) (Nat.cast_nonneg _)
        _ = ((S.A0 : ℝ) * (S.Mbad : ℝ)) * (g0 : ℝ)⁻¹ * w2 := by ring
    calc (A2D / VM) * ((S.Mbad : ℝ) / ((g0 : ℝ) * p2))
        ≤ (A2D / VM) * (((S.A0 : ℝ) * (S.Mbad : ℝ)) * (g0 : ℝ)⁻¹ * w2) :=
          mul_le_mul_of_nonneg_left hf (by positivity)
      _ = (A2D / VM) * ((S.A0 : ℝ) * (S.Mbad : ℝ)) * (g0 : ℝ)⁻¹ * w2 := by ring
  have ht3 : (A3D / VM) * ((S.Mbad : ℝ) / ((g0 : ℝ) ^ (3 : ℕ) * p3)) ≤
      (A3D / VM) * ((S.A0 : ℝ) * (S.Mbad : ℝ)) * (g0 : ℝ)⁻¹ * w3 := by
    have hf : (S.Mbad : ℝ) / ((g0 : ℝ) ^ (3 : ℕ) * p3) ≤
        ((S.A0 : ℝ) * (S.Mbad : ℝ)) * (g0 : ℝ)⁻¹ * w3 := by
      rw [div_eq_mul_inv, mul_inv]
      calc (S.Mbad : ℝ) * (((g0 : ℝ) ^ (3 : ℕ))⁻¹ * p3⁻¹)
          ≤ (S.Mbad : ℝ) * ((g0 : ℝ)⁻¹ * ((S.A0 : ℝ) * w3)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hg3 hi3 (inv_nonneg.mpr hp3_nn) (by positivity)) (Nat.cast_nonneg _)
        _ = ((S.A0 : ℝ) * (S.Mbad : ℝ)) * (g0 : ℝ)⁻¹ * w3 := by ring
    calc (A3D / VM) * ((S.Mbad : ℝ) / ((g0 : ℝ) ^ (3 : ℕ) * p3))
        ≤ (A3D / VM) * (((S.A0 : ℝ) * (S.Mbad : ℝ)) * (g0 : ℝ)⁻¹ * w3) :=
          mul_le_mul_of_nonneg_left hf (by positivity)
      _ = (A3D / VM) * ((S.A0 : ℝ) * (S.Mbad : ℝ)) * (g0 : ℝ)⁻¹ * w3 := by ring
  let brL : ℝ := (1 : ℝ) + (A2D / VM) * ((S.Mbad : ℝ) / ((g0 : ℝ) * p2)) +
      (A3D / VM) * ((S.Mbad : ℝ) / ((g0 : ℝ) ^ (3 : ℕ) * p3))
  let brR : ℝ := (1 : ℝ) +
      (A2D / VM) * ((S.A0 : ℝ) * (S.Mbad : ℝ)) * (g0 : ℝ)⁻¹ * w2 +
      (A3D / VM) * ((S.A0 : ℝ) * (S.Mbad : ℝ)) * (g0 : ℝ)⁻¹ * w3
  have hbrL_nn : 0 ≤ brL := by dsimp only [brL]; positivity
  have hbr_le : brL ≤ brR := by dsimp only [brL, brR]; linarith
  change C_fib * (rho3Count (S.Mgood M1) C0 : ℝ) * (3 : ℝ) ^ (smallOmega S.Mbad) * brL ≤
      C_fib * C_rho * B ^ ((10 : ℝ) ^ (-8 : ℤ)) * brR
  calc C_fib * (rho3Count (S.Mgood M1) C0 : ℝ) * (3 : ℝ) ^ (smallOmega S.Mbad) * brL
      = (C_fib * ((rho3Count (S.Mgood M1) C0 : ℝ) * (3 : ℝ) ^ (smallOmega S.Mbad))) * brL := by
        ring
    _ ≤ (C_fib * (C_rho * B ^ ((10 : ℝ) ^ (-8 : ℤ)))) * brR :=
        mul_le_mul (mul_le_mul_of_nonneg_left hrho hC_fib.le) hbr_le hbrL_nn (by positivity)
    _ = C_fib * C_rho * B ^ ((10 : ℝ) ^ (-8 : ℤ)) * brR := by ring

private lemma step1_swap_single_sum
    {C_tup C_log C_eul B A : ℝ} {V M : ℕ}
    (hC_tup : 0 < C_tup) (hC_log : 0 < C_log)
    (hB : 2 ≤ B) (hV1 : 1 ≤ V) (hM1 : 1 ≤ M) (hA : 0 ≤ A)
    (S4 : Finset (ℤ × ℤ × ℤ × ℤ))
    (badFin : ℤ × ℤ × ℤ × ℤ → Finset (ℕ × BadPrimeSpec))
    (w : BadPrimeSpec → ℝ) (hw : ∀ S, 0 ≤ w S)
    (hx_ok : ∀ q ∈ S4, ∀ x ∈ badFin q,
      1 ≤ x.1 ∧ (x.1 : ℝ) < 2 * B ^ (2 : ℕ) ∧
      x.2.IsValid ∧ (x.2.Mbad : ℝ) < 16 * B ^ (3 : ℕ) ∧ (x.2.Eext : ℝ) < 2 * B ^ (2 : ℕ) ∧
      (x.2.A0 : ℤ) ∣ q.1 ∧
      (x.2.Mbad : ℤ) ∣ (q.2.1 * q.2.2.1 * q.2.2.2 - q.1 ^ 3))
    (hS4_filter : ∀ (A0 Mbad : ℕ), 1 ≤ A0 → 1 ≤ Mbad →
      ((S4.filter (fun t : ℤ × ℤ × ℤ × ℤ =>
          (A0 : ℤ) ∣ t.1 ∧
          (Mbad : ℤ) ∣ (t.2.1 * t.2.2.1 * t.2.2.2 - t.1 ^ 3))).card : ℝ) ≤
        C_tup * B ^ ((10 : ℝ) ^ (-8 : ℤ)) *
          (((V : ℝ) * (M : ℝ)) / ((A0 : ℝ) * (Mbad : ℝ))))
    (hlog : 1 + Real.log (2 * B ^ (2 : ℕ)) ≤ C_log * B ^ ((10 : ℝ) ^ (-8 : ℤ)))
    (heul_w : ∀ specs : Finset BadPrimeSpec,
      (∀ S ∈ specs,
        S.IsValid ∧ (S.Mbad : ℝ) < 16 * B ^ (3 : ℕ) ∧ (S.Eext : ℝ) < 2 * B ^ (2 : ℕ)) →
      (∑ S ∈ specs, w S) ≤ C_eul * B ^ ((10 : ℝ) ^ (-8 : ℤ))) :
    (∑ q ∈ S4, ∑ x ∈ badFin q,
      (A / ((V : ℝ) * (M : ℝ))) * ((x.2.A0 : ℝ) * (x.2.Mbad : ℝ)) * (x.1 : ℝ)⁻¹ * w x.2) ≤
    C_tup * C_log * C_eul * B ^ (3 * (10 : ℝ) ^ (-8 : ℤ)) * A := by
  classical
  let η₁ : ℝ := (10 : ℝ) ^ (-8 : ℤ)
  have hBpos : 0 < B := by linarith
  have hVpos : (0 : ℝ) < (V : ℝ) := Nat.cast_pos.mpr hV1
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  let G0 : Finset ℕ := Finset.Icc 1 (Nat.floor (2 * B ^ (2 : ℕ)))
  let allSpecs : Finset BadPrimeSpec := S4.biUnion fun q => (badFin q).image Prod.snd
  let S4div : BadPrimeSpec → Finset (ℤ × ℤ × ℤ × ℤ) := fun S =>
    S4.filter fun t =>
      (S.A0 : ℤ) ∣ t.1 ∧ (S.Mbad : ℤ) ∣ (t.2.1 * t.2.2.1 * t.2.2.2 - t.1 ^ 3)
  let f : ℕ → BadPrimeSpec → ℝ := fun g0 S =>
    (A / ((V : ℝ) * (M : ℝ))) * ((S.A0 : ℝ) * (S.Mbad : ℝ)) * (g0 : ℝ)⁻¹ * w S
  have hf_nn : ∀ g0 S, 0 ≤ f g0 S := fun g0 S => by
    have := hw S
    dsimp only [f]
    positivity
  have hswap : ∑ q ∈ S4, ∑ x ∈ badFin q, f x.1 x.2 ≤
      ∑ g0 ∈ G0, ∑ S ∈ allSpecs, ((S4div S).card : ℝ) * f g0 S := by
    calc ∑ q ∈ S4, ∑ x ∈ badFin q, f x.1 x.2
        ≤ ∑ q ∈ S4, ∑ x ∈ (G0 ×ˢ allSpecs).filter (fun x => q ∈ S4div x.2), f x.1 x.2 := by
          refine Finset.sum_le_sum fun q hq =>
            Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hf_nn _ _)
          intro x hx
          have hxp := hx_ok q hq x hx
          rw [Finset.mem_filter, Finset.mem_product]
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · rw [Finset.mem_Icc]
            exact ⟨hxp.1, Nat.le_floor hxp.2.1.le⟩
          · exact Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
          · rw [Finset.mem_filter]
            exact ⟨hq, hxp.2.2.2.2.2.1, hxp.2.2.2.2.2.2⟩
      _ = ∑ q ∈ S4, ∑ x ∈ G0 ×ˢ allSpecs, if q ∈ S4div x.2 then f x.1 x.2 else 0 := by
          refine Finset.sum_congr rfl fun q _ => Finset.sum_filter _ _
      _ = ∑ x ∈ G0 ×ˢ allSpecs, ∑ q ∈ S4, if q ∈ S4div x.2 then f x.1 x.2 else 0 :=
          Finset.sum_comm
      _ = ∑ x ∈ G0 ×ˢ allSpecs, ((S4div x.2).card : ℝ) * f x.1 x.2 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hfilt : S4.filter (fun q => q ∈ S4div x.2) = S4div x.2 := by
            ext q
            simp [S4div]
          rw [hfilt]
      _ = ∑ g0 ∈ G0, ∑ S ∈ allSpecs, ((S4div S).card : ℝ) * f g0 S :=
          Finset.sum_product _ _ _
  have hallSpecs_ok : ∀ S ∈ allSpecs,
      S.IsValid ∧ (S.Mbad : ℝ) < 16 * B ^ (3 : ℕ) ∧ (S.Eext : ℝ) < 2 * B ^ (2 : ℕ) := by
    intro S hS
    rcases Finset.mem_biUnion.mp hS with ⟨q, hq, hS'⟩
    rcases Finset.mem_image.mp hS' with ⟨x, hx, rfl⟩
    have hxp := hx_ok q hq x hx
    exact ⟨hxp.2.2.1, hxp.2.2.2.1, hxp.2.2.2.2.1⟩
  have hG0_sum : (∑ g0 ∈ G0, (g0 : ℝ)⁻¹) ≤ C_log * B ^ η₁ := by
    have hharm := (harmonic_and_power_sum_bounds.1 (2 * B ^ (2 : ℕ)) (by nlinarith)).2
    have heq : (∑ g0 ∈ G0, (g0 : ℝ)⁻¹) =
        ∑ n ∈ Finset.Icc 1 (Nat.floor (2 * B ^ (2 : ℕ))), (1 : ℝ) / (n : ℝ) :=
      Finset.sum_congr rfl fun n _ => by rw [one_div]
    rw [heq]
    exact le_trans hharm hlog
  have hterm : ∀ g0 S, ((S4div S).card : ℝ) * f g0 S ≤ C_tup * B ^ η₁ * A * (g0 : ℝ)⁻¹ * w S := by
    intro g0 S
    have hA0pos : (0 : ℝ) < (S.A0 : ℝ) := Nat.cast_pos.mpr S.A0_pos
    have hMbadpos : (0 : ℝ) < (S.Mbad : ℝ) := Nat.cast_pos.mpr S.Mbad_pos
    have hfilt := hS4_filter S.A0 S.Mbad S.A0_pos S.Mbad_pos
    have hwS := hw S
    calc ((S4div S).card : ℝ) * f g0 S
        ≤ (C_tup * B ^ η₁ * (((V : ℝ) * (M : ℝ)) / ((S.A0 : ℝ) * (S.Mbad : ℝ)))) * f g0 S :=
          mul_le_mul_of_nonneg_right hfilt (hf_nn g0 S)
      _ = C_tup * B ^ η₁ * A * (g0 : ℝ)⁻¹ * w S := by
          dsimp only [f]
          field_simp [hVpos.ne', hMpos.ne', hA0pos.ne', hMbadpos.ne']
  calc ∑ q ∈ S4, ∑ x ∈ badFin q, f x.1 x.2
      ≤ ∑ g0 ∈ G0, ∑ S ∈ allSpecs, ((S4div S).card : ℝ) * f g0 S := hswap
    _ ≤ ∑ g0 ∈ G0, ∑ S ∈ allSpecs, C_tup * B ^ η₁ * A * (g0 : ℝ)⁻¹ * w S :=
        Finset.sum_le_sum fun g0 _ => Finset.sum_le_sum fun S _ => hterm g0 S
    _ = C_tup * B ^ η₁ * A * (∑ g0 ∈ G0, (g0 : ℝ)⁻¹) * (∑ S ∈ allSpecs, w S) := by
        simp only [← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ C_tup * B ^ η₁ * A * (C_log * B ^ η₁) * (C_eul * B ^ η₁) := by
        refine mul_le_mul ?_ (heul_w allSpecs hallSpecs_ok)
          (Finset.sum_nonneg fun S _ => hw S) (by positivity)
        exact mul_le_mul_of_nonneg_left hG0_sum (by positivity)
    _ = C_tup * C_log * C_eul * (B ^ η₁ * B ^ η₁ * B ^ η₁) * A := by ring
    _ = C_tup * C_log * C_eul * B ^ (3 * η₁) * A := by
        rw [← Real.rpow_add hBpos, ← Real.rpow_add hBpos]
        congr 3
        ring

private lemma step1_subcases_1ab
    {C_geom B A2D A3D Pi : ℝ} {V Q2' Q3' Q4' M : ℕ}
    (hC_geom : 0 < C_geom) (hB : 2 ≤ B)
    (hV1 : 1 ≤ V) (hQ21 : 1 ≤ Q2') (hQ31 : 1 ≤ Q3') (hQ41 : 1 ≤ Q4') (hM1 : 1 ≤ M)
    (hVlt : (V : ℝ) < 2 * B) (hMlt : (M : ℝ) < 16 * B ^ 3)
    (hA2D_nn : 0 ≤ A2D) (hA3D_nn : 0 ≤ A3D)
    (hPi_rpow : Pi ^ (-(1 / 200 : ℝ)) ≤ B ^ (-((5 : ℝ) / 10 ^ 5)))
    (hgeom_A2 : A2D ≤ C_geom * B ^ 4 * (max (1 : ℝ) (B ^ 4 / ((V : ℝ) * (M : ℝ)))) ^ (-(1 / 2 : ℝ)))
    (hgeom_A3 : A3D ≤ C_geom * B ^ 4 * (max (1 : ℝ) (B ^ 4 / ((V : ℝ) * (M : ℝ)))) ^ (-(1 / 14 : ℝ)))
    (hgeom_T2 : (min ((V : ℝ) * (Q2' : ℝ) * (Q3' : ℝ) * (Q4' : ℝ)) ((V : ℝ) * (M : ℝ)) /
      ((V : ℝ) * (M : ℝ))) * A2D ≤ C_geom * B ^ 4 * Pi ^ (-(1 / 200 : ℝ)))
    (hgeom_T3 : (min ((V : ℝ) * (Q2' : ℝ) * (Q3' : ℝ) * (Q4' : ℝ)) ((V : ℝ) * (M : ℝ)) /
      ((V : ℝ) * (M : ℝ))) * A3D ≤ C_geom * B ^ 4 * Pi ^ (-(1 / 200 : ℝ)))
    (hcase : (V : ℝ) * (M : ℝ) ≤ B ^ ((4 : ℝ) - (10 : ℝ) ^ (-5 : ℤ)) ∨
      (B ^ ((4 : ℝ) - (10 : ℝ) ^ (-5 : ℤ)) < (V : ℝ) * (M : ℝ) ∧
       B ^ ((4 : ℝ) - 2 * (10 : ℝ) ^ (-5 : ℤ)) ≤ (V : ℝ) * (Q2' : ℝ) * (Q3' : ℝ) * (Q4' : ℝ))) :
    B ^ (4 * (10 : ℝ) ^ (-8 : ℤ)) * (A2D + A3D) ≤
      64 * C_geom * B ^ (4 : ℕ) * B ^ (-((5 : ℝ) / 10 ^ 7)) := by
  let η₁ : ℝ := (10 : ℝ) ^ (-8 : ℤ)
  have hBpos : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have hB4 : B ^ (4 : ℝ) = B ^ (4 : ℕ) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hVpos : (0 : ℝ) < (V : ℝ) := Nat.cast_pos.mpr hV1
  have hQ2pos : (0 : ℝ) < (Q2' : ℝ) := Nat.cast_pos.mpr hQ21
  have hQ3pos : (0 : ℝ) < (Q3' : ℝ) := Nat.cast_pos.mpr hQ31
  have hQ4pos : (0 : ℝ) < (Q4' : ℝ) := Nat.cast_pos.mpr hQ41
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hVMpos : (0 : ℝ) < (V : ℝ) * (M : ℝ) := mul_pos hVpos hMpos
  rcases hcase with h1a | ⟨h1a_gt, h1b⟩
  · let Delta : ℝ := max (1 : ℝ) (B ^ (4 : ℕ) / ((V : ℝ) * (M : ℝ)))
    have hDelta_ge1 : 1 ≤ Delta := le_max_left _ _
    have hDelta_ge : B ^ ((10 : ℝ) ^ (-5 : ℤ)) ≤ Delta := by
      refine le_trans ?_ (le_max_right 1 _)
      calc B ^ ((10 : ℝ) ^ (-5 : ℤ))
          = B ^ ((4 : ℝ) - ((4 : ℝ) - (10 : ℝ) ^ (-5 : ℤ))) := by congr 1; ring
        _ = B ^ (4 : ℝ) / B ^ ((4 : ℝ) - (10 : ℝ) ^ (-5 : ℤ)) := Real.rpow_sub hBpos _ _
        _ = B ^ (4 : ℕ) / B ^ ((4 : ℝ) - (10 : ℝ) ^ (-5 : ℤ)) := by rw [hB4]
        _ ≤ B ^ (4 : ℕ) / ((V : ℝ) * (M : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) hVMpos h1a
    have hDelta_pow : Delta ^ (-(1 / 14 : ℝ)) ≤ B ^ (-((10 : ℝ) ^ (-5 : ℤ) / 14)) := by
      calc Delta ^ (-(1 / 14 : ℝ))
          ≤ (B ^ ((10 : ℝ) ^ (-5 : ℤ))) ^ (-(1 / 14 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hBpos _) hDelta_ge (by norm_num)
        _ = B ^ (-((10 : ℝ) ^ (-5 : ℤ) / 14)) := by
            rw [← Real.rpow_mul hBpos.le]
            congr 1
            ring
    have hA2_le : A2D ≤ C_geom * B ^ (4 : ℕ) * B ^ (-((10 : ℝ) ^ (-5 : ℤ) / 14)) := by
      calc A2D ≤ C_geom * B ^ (4 : ℕ) * Delta ^ (-(1 / 2 : ℝ)) := hgeom_A2
        _ ≤ C_geom * B ^ (4 : ℕ) * Delta ^ (-(1 / 14 : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hDelta_ge1 (by norm_num)) (by positivity)
        _ ≤ C_geom * B ^ (4 : ℕ) * B ^ (-((10 : ℝ) ^ (-5 : ℤ) / 14)) :=
            mul_le_mul_of_nonneg_left hDelta_pow (by positivity)
    have hA3_le : A3D ≤ C_geom * B ^ (4 : ℕ) * B ^ (-((10 : ℝ) ^ (-5 : ℤ) / 14)) :=
      le_trans hgeom_A3 (mul_le_mul_of_nonneg_left hDelta_pow (by positivity))
    have hexp : B ^ (4 * η₁) * B ^ (-((10 : ℝ) ^ (-5 : ℤ) / 14)) ≤
        B ^ (-((5 : ℝ) / 10 ^ 7)) := by
      rw [← Real.rpow_add hBpos]
      exact Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num [η₁])
    have h2 : B ^ (4 * η₁) * (A2D + A3D) ≤
        2 * C_geom * B ^ (4 : ℕ) * B ^ (-((5 : ℝ) / 10 ^ 7)) := by
      calc B ^ (4 * η₁) * (A2D + A3D)
          ≤ B ^ (4 * η₁) * (2 * C_geom * B ^ (4 : ℕ) * B ^ (-((10 : ℝ) ^ (-5 : ℤ) / 14))) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 2 * C_geom * B ^ (4 : ℕ) * (B ^ (4 * η₁) * B ^ (-((10 : ℝ) ^ (-5 : ℤ) / 14))) := by
            ring
        _ ≤ 2 * C_geom * B ^ (4 : ℕ) * B ^ (-((5 : ℝ) / 10 ^ 7)) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
    have hrhs_nn : 0 ≤ C_geom * B ^ (4 : ℕ) * B ^ (-((5 : ℝ) / 10 ^ 7)) := by positivity
    linarith
  · let N4 : ℝ := min ((V : ℝ) * (Q2' : ℝ) * (Q3' : ℝ) * (Q4' : ℝ)) ((V : ℝ) * (M : ℝ))
    have hN4pos : 0 < N4 := lt_min (by positivity) hVMpos
    have hpow_cmp : B ^ ((4 : ℝ) - 2 * (10 : ℝ) ^ (-5 : ℤ)) ≤
        B ^ ((4 : ℝ) - (10 : ℝ) ^ (-5 : ℤ)) :=
      Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)
    have hN4_ge : B ^ ((4 : ℝ) - 2 * (10 : ℝ) ^ (-5 : ℤ)) ≤ N4 :=
      le_min h1b (le_trans hpow_cmp h1a_gt.le)
    have hVM_lt : (V : ℝ) * (M : ℝ) < 32 * B ^ (4 : ℕ) := by
      have := mul_lt_mul'' hVlt hMlt hVpos.le hMpos.le
      linarith
    have hratio : ((V : ℝ) * (M : ℝ)) / N4 ≤ 32 * B ^ (2 * (10 : ℝ) ^ (-5 : ℤ)) := by
      calc ((V : ℝ) * (M : ℝ)) / N4
          ≤ (32 * B ^ (4 : ℕ)) / B ^ ((4 : ℝ) - 2 * (10 : ℝ) ^ (-5 : ℤ)) :=
            div_le_div₀ (by positivity) hVM_lt.le (Real.rpow_pos_of_pos hBpos _) hN4_ge
        _ = 32 * (B ^ (4 : ℝ) / B ^ ((4 : ℝ) - 2 * (10 : ℝ) ^ (-5 : ℤ))) := by
            rw [hB4, mul_div_assoc]
        _ = 32 * B ^ (2 * (10 : ℝ) ^ (-5 : ℤ)) := by
            rw [← Real.rpow_sub hBpos]
            congr 2
            ring
    have hT23 : (N4 / ((V : ℝ) * (M : ℝ))) * (A2D + A3D) ≤
        2 * C_geom * B ^ (4 : ℕ) * B ^ (-((5 : ℝ) / 10 ^ 5)) := by
      have h2 := le_trans hgeom_T2 (mul_le_mul_of_nonneg_left hPi_rpow (by positivity))
      have h3 := le_trans hgeom_T3 (mul_le_mul_of_nonneg_left hPi_rpow (by positivity))
      change (N4 / ((V : ℝ) * (M : ℝ))) * A2D ≤ _ at h2
      change (N4 / ((V : ℝ) * (M : ℝ))) * A3D ≤ _ at h3
      linarith
    have hA23 : A2D + A3D ≤
        (32 * B ^ (2 * (10 : ℝ) ^ (-5 : ℤ))) *
          (2 * C_geom * B ^ (4 : ℕ) * B ^ (-((5 : ℝ) / 10 ^ 5))) := by
      have hid : A2D + A3D = (((V : ℝ) * (M : ℝ)) / N4) *
          ((N4 / ((V : ℝ) * (M : ℝ))) * (A2D + A3D)) := by
        field_simp [hVMpos.ne', hN4pos.ne']
      rw [hid]
      exact mul_le_mul hratio hT23 (by positivity) (by positivity)
    have hexp : B ^ (4 * η₁) * B ^ (2 * (10 : ℝ) ^ (-5 : ℤ)) *
        B ^ (-((5 : ℝ) / 10 ^ 5)) ≤ B ^ (-((5 : ℝ) / 10 ^ 7)) := by
      rw [← Real.rpow_add hBpos, ← Real.rpow_add hBpos]
      exact Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num [η₁])
    calc B ^ (4 * η₁) * (A2D + A3D)
        ≤ B ^ (4 * η₁) * ((32 * B ^ (2 * (10 : ℝ) ^ (-5 : ℤ))) *
            (2 * C_geom * B ^ (4 : ℕ) * B ^ (-((5 : ℝ) / 10 ^ 5)))) :=
          mul_le_mul_of_nonneg_left hA23 (by positivity)
      _ = 64 * C_geom * B ^ (4 : ℕ) *
            (B ^ (4 * η₁) * B ^ (2 * (10 : ℝ) ^ (-5 : ℤ)) * B ^ (-((5 : ℝ) / 10 ^ 5))) := by
          ring
      _ ≤ 64 * C_geom * B ^ (4 : ℕ) * B ^ (-((5 : ℝ) / 10 ^ 7)) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)

private lemma step1_subcase_1c
    {C_geom C_fib C_rho C_mult B A2D A3D Pi : ℝ} {V Q2' Q3' Q4' M : ℕ}
    (hC_geom : 0 < C_geom) (hC_fib : 0 < C_fib) (hC_rho : 0 < C_rho) (hC_mult : 0 < C_mult)
    (hB : 2 ≤ B) (hV1 : 1 ≤ V) (hM1 : 1 ≤ M)
    (hA2D_nn : 0 ≤ A2D) (hA3D_nn : 0 ≤ A3D)
    (hPi_rpow : Pi ^ (-(1 / 200 : ℝ)) ≤ B ^ (-((5 : ℝ) / 10 ^ 5)))
    (hgeom_T2 : (min ((V : ℝ) * (Q2' : ℝ) * (Q3' : ℝ) * (Q4' : ℝ)) ((V : ℝ) * (M : ℝ)) /
      ((V : ℝ) * (M : ℝ))) * A2D ≤ C_geom * B ^ 4 * Pi ^ (-(1 / 200 : ℝ)))
    (hgeom_T3 : (min ((V : ℝ) * (Q2' : ℝ) * (Q3' : ℝ) * (Q4' : ℝ)) ((V : ℝ) * (M : ℝ)) /
      ((V : ℝ) * (M : ℝ))) * A3D ≤ C_geom * B ^ 4 * Pi ^ (-(1 / 200 : ℝ)))
    (h1a_gt : B ^ ((4 : ℝ) - (10 : ℝ) ^ (-5 : ℤ)) < (V : ℝ) * (M : ℝ))
    (h1b_lt : (V : ℝ) * (Q2' : ℝ) * (Q3' : ℝ) * (Q4' : ℝ) <
      B ^ ((4 : ℝ) - 2 * (10 : ℝ) ^ (-5 : ℤ)))
    (S4 : Finset (ℤ × ℤ × ℤ × ℤ))
    (badFin : ℤ × ℤ × ℤ × ℤ → Finset (ℕ × BadPrimeSpec))
    (hS4_card8 : S4.card ≤ 8 * V * Q2' * Q3' * Q4')
    (hbadFin_card : ∀ q ∈ S4, ((badFin q).card : ℝ) ≤ C_mult * B ^ ((10 : ℝ) ^ (-8 : ℤ)))
    (hx_ok : ∀ q ∈ S4, ∀ x ∈ badFin q,
      1 ≤ x.1 ∧ x.2.IsValid ∧
      (x.2.A0 : ℝ) * (x.2.Mbad : ℝ) ≤ B ^ ((10 : ℝ) ^ (-6 : ℤ))) :
    C_fib * C_rho * B ^ ((10 : ℝ) ^ (-8 : ℤ)) *
      ((∑ q ∈ S4, ∑ x ∈ badFin q,
          (A2D / ((V : ℝ) * (M : ℝ))) * ((x.2.A0 : ℝ) * (x.2.Mbad : ℝ)) * (x.1 : ℝ)⁻¹ *
            (∏ p ∈ x.2.primes, (p : ℝ) ^ (-((x.2.tau p).s2 : ℤ)))) +
       (∑ q ∈ S4, ∑ x ∈ badFin q,
          (A3D / ((V : ℝ) * (M : ℝ))) * ((x.2.A0 : ℝ) * (x.2.Mbad : ℝ)) * (x.1 : ℝ)⁻¹ *
            (∏ p ∈ x.2.primes, (p : ℝ) ^ (-(x.2.tau p).s3)))) ≤
    16 * C_fib * C_rho * C_mult * C_geom * B ^ (4 : ℕ) * B ^ (-((5 : ℝ) / 10 ^ 7)) := by
  let η₁ : ℝ := (10 : ℝ) ^ (-8 : ℤ)
  have hBpos : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have hVpos : (0 : ℝ) < (V : ℝ) := Nat.cast_pos.mpr hV1
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  let N4 : ℝ := min ((V : ℝ) * (Q2' : ℝ) * (Q3' : ℝ) * (Q4' : ℝ)) ((V : ℝ) * (M : ℝ))
  have hpow_cmp : B ^ ((4 : ℝ) - 2 * (10 : ℝ) ^ (-5 : ℤ)) ≤
      B ^ ((4 : ℝ) - (10 : ℝ) ^ (-5 : ℤ)) :=
    Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)
  have hN4_eq : N4 = (V : ℝ) * (Q2' : ℝ) * (Q3' : ℝ) * (Q4' : ℝ) :=
    min_eq_left (le_trans h1b_lt.le (le_trans hpow_cmp h1a_gt.le))
  have hS4_8N4 : (S4.card : ℝ) ≤ 8 * N4 := by
    rw [hN4_eq]
    have hcast8 : (S4.card : ℝ) ≤ ((8 * V * Q2' * Q3' * Q4' : ℕ) : ℝ) :=
      Nat.cast_le.mpr hS4_card8
    push_cast at hcast8
    linarith
  let bound1 : ℝ := ((A2D + A3D) / ((V : ℝ) * (M : ℝ))) * B ^ ((10 : ℝ) ^ (-6 : ℤ))
  have hterm_le : ∀ q ∈ S4, ∀ x ∈ badFin q,
      (A2D / ((V : ℝ) * (M : ℝ))) * ((x.2.A0 : ℝ) * (x.2.Mbad : ℝ)) * (x.1 : ℝ)⁻¹ *
        (∏ p ∈ x.2.primes, (p : ℝ) ^ (-((x.2.tau p).s2 : ℤ))) +
      (A3D / ((V : ℝ) * (M : ℝ))) * ((x.2.A0 : ℝ) * (x.2.Mbad : ℝ)) * (x.1 : ℝ)⁻¹ *
        (∏ p ∈ x.2.primes, (p : ℝ) ^ (-(x.2.tau p).s3)) ≤ bound1 := by
    intro q hq x hx
    rcases hx_ok q hq x hx with ⟨hg0, hval, hAM⟩
    have hg0_inv : (x.1 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hg0)
    have hw2_nn : 0 ≤ ∏ p ∈ x.2.primes, (p : ℝ) ^ (-((x.2.tau p).s2 : ℤ)) :=
      Finset.prod_nonneg fun p _ => zpow_nonneg (Nat.cast_nonneg _) _
    have hw3_nn : 0 ≤ ∏ p ∈ x.2.primes, (p : ℝ) ^ (-(x.2.tau p).s3) :=
      Finset.prod_nonneg fun p _ => zpow_nonneg (Nat.cast_nonneg _) _
    have ht2 : (A2D / ((V : ℝ) * (M : ℝ))) * ((x.2.A0 : ℝ) * (x.2.Mbad : ℝ)) * (x.1 : ℝ)⁻¹ *
        (∏ p ∈ x.2.primes, (p : ℝ) ^ (-((x.2.tau p).s2 : ℤ))) ≤
        (A2D / ((V : ℝ) * (M : ℝ))) * B ^ ((10 : ℝ) ^ (-6 : ℤ)) := by
      calc _ ≤ (A2D / ((V : ℝ) * (M : ℝ))) * B ^ ((10 : ℝ) ^ (-6 : ℤ)) * 1 * 1 := by
            refine mul_le_mul ?_ (prod_s2_le_one x.2) hw2_nn (by positivity)
            refine mul_le_mul ?_ hg0_inv (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left hAM (by positivity)
        _ = (A2D / ((V : ℝ) * (M : ℝ))) * B ^ ((10 : ℝ) ^ (-6 : ℤ)) := by ring
    have ht3 : (A3D / ((V : ℝ) * (M : ℝ))) * ((x.2.A0 : ℝ) * (x.2.Mbad : ℝ)) * (x.1 : ℝ)⁻¹ *
        (∏ p ∈ x.2.primes, (p : ℝ) ^ (-(x.2.tau p).s3)) ≤
        (A3D / ((V : ℝ) * (M : ℝ))) * B ^ ((10 : ℝ) ^ (-6 : ℤ)) := by
      calc _ ≤ (A3D / ((V : ℝ) * (M : ℝ))) * B ^ ((10 : ℝ) ^ (-6 : ℤ)) * 1 * 1 := by
            refine mul_le_mul ?_ (prod_s3_le_one hval) hw3_nn (by positivity)
            refine mul_le_mul ?_ hg0_inv (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left hAM (by positivity)
        _ = (A3D / ((V : ℝ) * (M : ℝ))) * B ^ ((10 : ℝ) ^ (-6 : ℤ)) := by ring
    dsimp only [bound1]
    rw [add_div, add_mul]
    linarith
  have hsum23_le :
      (∑ q ∈ S4, ∑ x ∈ badFin q,
          (A2D / ((V : ℝ) * (M : ℝ))) * ((x.2.A0 : ℝ) * (x.2.Mbad : ℝ)) * (x.1 : ℝ)⁻¹ *
            (∏ p ∈ x.2.primes, (p : ℝ) ^ (-((x.2.tau p).s2 : ℤ)))) +
      (∑ q ∈ S4, ∑ x ∈ badFin q,
          (A3D / ((V : ℝ) * (M : ℝ))) * ((x.2.A0 : ℝ) * (x.2.Mbad : ℝ)) * (x.1 : ℝ)⁻¹ *
            (∏ p ∈ x.2.primes, (p : ℝ) ^ (-(x.2.tau p).s3))) ≤
      (8 * N4) * (C_mult * B ^ η₁) * bound1 := by
    rw [← Finset.sum_add_distrib]
    calc ∑ q ∈ S4, ((∑ x ∈ badFin q, _) + (∑ x ∈ badFin q, _))
        = ∑ q ∈ S4, ∑ x ∈ badFin q,
            ((A2D / ((V : ℝ) * (M : ℝ))) * ((x.2.A0 : ℝ) * (x.2.Mbad : ℝ)) * (x.1 : ℝ)⁻¹ *
              (∏ p ∈ x.2.primes, (p : ℝ) ^ (-((x.2.tau p).s2 : ℤ))) +
             (A3D / ((V : ℝ) * (M : ℝ))) * ((x.2.A0 : ℝ) * (x.2.Mbad : ℝ)) * (x.1 : ℝ)⁻¹ *
              (∏ p ∈ x.2.primes, (p : ℝ) ^ (-(x.2.tau p).s3))) :=
          Finset.sum_congr rfl fun q _ => (Finset.sum_add_distrib).symm
      _ ≤ ∑ q ∈ S4, ∑ _x ∈ badFin q, bound1 :=
          Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun x hx => hterm_le q hq x hx
      _ = ∑ q ∈ S4, ((badFin q).card : ℝ) * bound1 := by simp
      _ ≤ ∑ _q ∈ S4, (C_mult * B ^ η₁) * bound1 :=
          Finset.sum_le_sum fun q hq =>
            mul_le_mul_of_nonneg_right (hbadFin_card q hq) (by dsimp only [bound1]; positivity)
      _ = (S4.card : ℝ) * ((C_mult * B ^ η₁) * bound1) := by simp
      _ ≤ (8 * N4) * ((C_mult * B ^ η₁) * bound1) :=
          mul_le_mul_of_nonneg_right hS4_8N4 (by dsimp only [bound1]; positivity)
      _ = (8 * N4) * (C_mult * B ^ η₁) * bound1 := by ring
  have hT23 : (N4 / ((V : ℝ) * (M : ℝ))) * (A2D + A3D) ≤
      2 * C_geom * B ^ (4 : ℕ) * B ^ (-((5 : ℝ) / 10 ^ 5)) := by
    have h2 := le_trans hgeom_T2 (mul_le_mul_of_nonneg_left hPi_rpow (by positivity))
    have h3 := le_trans hgeom_T3 (mul_le_mul_of_nonneg_left hPi_rpow (by positivity))
    change (N4 / ((V : ℝ) * (M : ℝ))) * A2D ≤ _ at h2
    change (N4 / ((V : ℝ) * (M : ℝ))) * A3D ≤ _ at h3
    linarith
  have hexp : B ^ η₁ * B ^ η₁ * B ^ ((10 : ℝ) ^ (-6 : ℤ)) *
      B ^ (-((5 : ℝ) / 10 ^ 5)) ≤ B ^ (-((5 : ℝ) / 10 ^ 7)) := by
    rw [← Real.rpow_add hBpos, ← Real.rpow_add hBpos, ← Real.rpow_add hBpos]
    exact Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num [η₁])
  calc C_fib * C_rho * B ^ η₁ * _
      ≤ C_fib * C_rho * B ^ η₁ * ((8 * N4) * (C_mult * B ^ η₁) * bound1) :=
        mul_le_mul_of_nonneg_left hsum23_le (by positivity)
    _ = 8 * C_fib * C_rho * C_mult * (B ^ η₁ * B ^ η₁ * B ^ ((10 : ℝ) ^ (-6 : ℤ))) *
          ((N4 / ((V : ℝ) * (M : ℝ))) * (A2D + A3D)) := by
        dsimp only [bound1]
        ring
    _ ≤ 8 * C_fib * C_rho * C_mult * (B ^ η₁ * B ^ η₁ * B ^ ((10 : ℝ) ^ (-6 : ℤ))) *
          (2 * C_geom * B ^ (4 : ℕ) * B ^ (-((5 : ℝ) / 10 ^ 5))) :=
        mul_le_mul_of_nonneg_left hT23 (by positivity)
    _ = 16 * C_fib * C_rho * C_mult * C_geom * B ^ (4 : ℕ) *
          (B ^ η₁ * B ^ η₁ * B ^ ((10 : ℝ) ^ (-6 : ℤ)) * B ^ (-((5 : ℝ) / 10 ^ 5))) := by
        ring
    _ ≤ 16 * C_fib * C_rho * C_mult * C_geom * B ^ (4 : ℕ) * B ^ (-((5 : ℝ) / 10 ^ 7)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)

private lemma single_box_step1_bound
    (C_geom C_fib C_rho C_tup C_mult C_log C_eul : ℝ)
    (hC_geom : 0 < C_geom) (hC_fib : 0 < C_fib) (hC_rho : 0 < C_rho)
    (hC_tup : 0 < C_tup) (hC_mult : 0 < C_mult) (hC_log : 0 < C_log) (hC_eul : 0 < C_eul)
    (B : ℝ) (hB : 2 ≤ B)
    (hrho : ∀ (S : BadPrimeSpec) (M1 C0 : ℤ),
      M1 ≠ 0 → S.Mbad ∣ M1.natAbs → (M1.natAbs : ℝ) < 32 * B ^ (3 : ℕ) →
      (rho3Count (S.Mgood M1) C0 : ℝ) * (3 : ℝ) ^ (smallOmega S.Mbad) ≤
        C_rho * B ^ ((10 : ℝ) ^ (-8 : ℤ)))
    (htup : ∀ (V Q2' Q3' Q4' M : ℕ),
      1 ≤ V → 1 ≤ Q2' → 1 ≤ Q3' → 1 ≤ Q4' → 1 ≤ M →
      (V : ℝ) < 2 * B → (Q2' : ℝ) < 2 * B → (Q3' : ℝ) < 2 * B → (Q4' : ℝ) < 2 * B →
      (M : ℝ) < 16 * B ^ 3 →
      ∃ S : Finset (ℤ × ℤ × ℤ × ℤ),
        (∀ v1 q2 q3 q4 : ℤ,
          (v1, q2, q3, q4) ∈ S ↔
            (V : ℤ) ≤ v1 ∧ v1 < 2 * (V : ℤ) ∧
            (Q2' : ℤ) ≤ |q2| ∧ |q2| < 2 * (Q2' : ℤ) ∧
            (Q3' : ℤ) ≤ |q3| ∧ |q3| < 2 * (Q3' : ℤ) ∧
            (Q4' : ℤ) ≤ |q4| ∧ |q4| < 2 * (Q4' : ℤ) ∧
            (M : ℤ) ≤ |q2 * q3 * q4 - v1 ^ 3| ∧
            |q2 * q3 * q4 - v1 ^ 3| < 2 * (M : ℤ)) ∧
        S.card ≤ 8 * V * Q2' * Q3' * Q4' ∧
        (S.card : ℝ) ≤
          C_tup * ((min (V * Q2' * Q3' * Q4') (V * M) : ℕ) : ℝ) * B ^ ((10 : ℝ) ^ (-8 : ℤ)) ∧
        ∀ (A0 Mbad : ℕ), 1 ≤ A0 → 1 ≤ Mbad →
          ((S.filter (fun t : ℤ × ℤ × ℤ × ℤ =>
              (A0 : ℤ) ∣ t.1 ∧
              (Mbad : ℤ) ∣ (t.2.1 * t.2.2.1 * t.2.2.2 - t.1 ^ 3))).card : ℝ) ≤
            C_tup * B ^ ((10 : ℝ) ^ (-8 : ℤ)) *
              (((V : ℝ) * (M : ℝ)) / ((A0 : ℝ) * (Mbad : ℝ))))
    (hmult : ∀ (v1 q2 q3 q4 : ℤ),
      1 ≤ v1 → q2 * q3 * q4 ≠ 0 → q2 * q3 * q4 - v1 ^ 3 ≠ 0 →
      ((v1.natAbs * (q2 * q3 * q4).natAbs : ℕ) : ℝ) < 256 * B ^ 4 →
      ((q2 * q3 * q4 - v1 ^ 3).natAbs : ℝ) < 32 * B ^ 3 →
      (Set.ncard
        {x : ℕ × BadPrimeSpec |
          ∃ (pair : Rank2Pair) (d : Rank2Datum pair),
            d.Realizes x.1 x.2 v1 q2 q3 q4} : ℝ) ≤
        C_mult * B ^ ((10 : ℝ) ^ (-8 : ℤ)))
    (hlog : 1 + Real.log (2 * B ^ (2 : ℕ)) ≤ C_log * B ^ ((10 : ℝ) ^ (-8 : ℤ)))
    (heul : ∀ specs : Finset BadPrimeSpec,
      (∀ S ∈ specs,
        S.IsValid ∧ (S.Mbad : ℝ) < 16 * B ^ (3 : ℕ) ∧ (S.Eext : ℝ) < 2 * B ^ (2 : ℕ)) →
      (∑ S ∈ specs, ∏ p ∈ S.primes, (p : ℝ) ^ (-((S.tau p).s2 : ℤ))) ≤
        C_eul * B ^ ((10 : ℝ) ^ (-8 : ℤ)) ∧
      (∑ S ∈ specs, ∏ p ∈ S.primes, (p : ℝ) ^ (-(S.tau p).s3)) ≤
        C_eul * B ^ ((10 : ℝ) ^ (-8 : ℤ)))
    (V Q2' Q3' Q4' M : ℕ)
    (hV1 : 1 ≤ V) (hQ21 : 1 ≤ Q2') (hQ31 : 1 ≤ Q3') (hQ41 : 1 ≤ Q4') (hM1 : 1 ≤ M)
    (hVlt : (V : ℝ) < 2 * B) (hQ2lt : (Q2' : ℝ) < 2 * B)
    (hQ3lt : (Q3' : ℝ) < 2 * B) (hQ4lt : (Q4' : ℝ) < 2 * B)
    (hMlt : (M : ℝ) < 16 * B ^ 3)
    (A2D A3D Pi : ℝ)
    (hA2D_nn : 0 ≤ A2D) (hA3D_nn : 0 ≤ A3D)
    (hPi_gt : B ^ ((1 : ℝ) / 100) < Pi)
    (hgeom_A2 : A2D ≤ C_geom * B ^ 4 * (max (1 : ℝ) (B ^ 4 / ((V : ℝ) * (M : ℝ)))) ^ (-(1 / 2 : ℝ)))
    (hgeom_A3 : A3D ≤ C_geom * B ^ 4 * (max (1 : ℝ) (B ^ 4 / ((V : ℝ) * (M : ℝ)))) ^ (-(1 / 14 : ℝ)))
    (hgeom_T0 : min ((V : ℝ) * (Q2' : ℝ) * (Q3' : ℝ) * (Q4' : ℝ)) ((V : ℝ) * (M : ℝ)) ≤
      C_geom * B ^ 4 * Pi ^ (-(1 / 200 : ℝ)))
    (hgeom_T2 : (min ((V : ℝ) * (Q2' : ℝ) * (Q3' : ℝ) * (Q4' : ℝ)) ((V : ℝ) * (M : ℝ)) /
      ((V : ℝ) * (M : ℝ))) * A2D ≤ C_geom * B ^ 4 * Pi ^ (-(1 / 200 : ℝ)))
    (hgeom_T3 : (min ((V : ℝ) * (Q2' : ℝ) * (Q3' : ℝ) * (Q4' : ℝ)) ((V : ℝ) * (M : ℝ)) /
      ((V : ℝ) * (M : ℝ))) * A3D ≤ C_geom * B ^ 4 * Pi ^ (-(1 / 200 : ℝ)))
    (P : ∀ {p : Rank2Pair}, Rank2Datum p → Prop)
    (hP_box : ∀ {p : Rank2Pair} (d : Rank2Datum p), P d →
      B ^ 4 ≤ (p.D : ℝ) ∧ (p.D : ℝ) < 2 * B ^ 4 ∧ d.IsNondeg ∧
      (V : ℤ) ≤ d.v1 ∧ d.v1 < 2 * (V : ℤ) ∧
      Q2' ≤ d.q2.natAbs ∧ d.q2.natAbs < 2 * Q2' ∧
      Q3' ≤ d.q3.natAbs ∧ d.q3.natAbs < 2 * Q3' ∧
      Q4' ≤ d.q4.natAbs ∧ d.q4.natAbs < 2 * Q4' ∧
      M ≤ d.M1.natAbs ∧ d.M1.natAbs < 2 * M)
    (hfib : ∀ (v1 q2 q3 q4 : ℤ),
      (V : ℤ) ≤ v1 → v1 < 2 * (V : ℤ) →
      Q2' ≤ q2.natAbs → q2.natAbs < 2 * Q2' →
      Q3' ≤ q3.natAbs → q3.natAbs < 2 * Q3' →
      Q4' ≤ q4.natAbs → q4.natAbs < 2 * Q4' →
      M ≤ (q2 * q3 * q4 - v1 ^ 3).natAbs →
      (q2 * q3 * q4 - v1 ^ 3).natAbs < 2 * M →
      ∀ (g0 : ℕ), 1 ≤ g0 → ∀ (S : BadPrimeSpec),
        Set.Finite
          {n : ℤ × ℤ × ℤ | ∃ (p : Rank2Pair) (d : Rank2Datum p),
            P d ∧ d.Realizes g0 S v1 q2 q3 q4 ∧ d.nVec = n} ∧
        (Set.ncard
          {n : ℤ × ℤ × ℤ | ∃ (p : Rank2Pair) (d : Rank2Datum p),
            P d ∧ d.Realizes g0 S v1 q2 q3 q4 ∧ d.nVec = n} : ℝ) ≤
          C_fib * (rho3Count (S.Mgood (q2 * q3 * q4 - v1 ^ 3)) (q3 * q2 ^ 2) : ℝ) *
            (3 : ℝ) ^ (smallOmega S.Mbad) *
            ((1 : ℝ) +
              (A2D / ((V : ℝ) * (M : ℝ))) *
                ((S.Mbad : ℝ) /
                  ((g0 : ℝ) *
                    (∏ p ∈ S.primes,
                      (p : ℝ) ^ ((S.tau p).s2 - (S.tau p).a +
                        (if p ∣ S.Plin then (1 : ℕ) else 0))))) +
              (A3D / ((V : ℝ) * (M : ℝ))) *
                ((S.Mbad : ℝ) /
                  ((g0 : ℝ) ^ 3 *
                    (∏ p ∈ S.primes,
                      (p : ℝ) ^ ((S.tau p).s3 - ((S.tau p).a : ℤ) +
                        (if p ∣ S.Plin then (1 : ℤ) else 0))))))) :
    ∃ T : Finset (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ),
      (∀ t : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ, t ∈ T ↔
        ∃ (p : Rank2Pair) (d : Rank2Datum p),
          P d ∧
          (d.badPrimeSpec.A0 : ℝ) * (d.badPrimeSpec.Mbad : ℝ) ≤ B ^ ((10 : ℝ) ^ (-6 : ℤ)) ∧
          d.sevenTuple = t) ∧
      (T.card : ℝ) ≤
        (C_fib * C_rho * C_tup * C_mult * C_geom +
         64 * C_fib * C_rho * C_tup * C_log * C_eul * C_geom +
         16 * C_fib * C_rho * C_mult * C_geom) *
          B ^ (4 : ℕ) * B ^ (-((5 : ℝ) / 10 ^ 7)) := by
  classical
  let η₁ : ℝ := (10 : ℝ) ^ (-8 : ℤ)
  have hBpos : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have hVMpos : (0 : ℝ) < (V : ℝ) * (M : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hV1) (Nat.cast_pos.mpr hM1)
  obtain ⟨S4, hS4_mem, hS4_card8, hS4_cardN4, hS4_filter⟩ :=
    htup V Q2' Q3' Q4' M hV1 hQ21 hQ31 hQ41 hM1 hVlt hQ2lt hQ3lt hQ4lt hMlt
  have hq_props : ∀ q ∈ S4,
      (V : ℤ) ≤ q.1 ∧ q.1 < 2 * (V : ℤ) ∧
      Q2' ≤ q.2.1.natAbs ∧ q.2.1.natAbs < 2 * Q2' ∧
      Q3' ≤ q.2.2.1.natAbs ∧ q.2.2.1.natAbs < 2 * Q3' ∧
      Q4' ≤ q.2.2.2.natAbs ∧ q.2.2.2.natAbs < 2 * Q4' ∧
      M ≤ (q.2.1 * q.2.2.1 * q.2.2.2 - q.1 ^ 3).natAbs ∧
      (q.2.1 * q.2.2.1 * q.2.2.2 - q.1 ^ 3).natAbs < 2 * M ∧
      1 ≤ q.1 ∧ q.2.1 * q.2.2.1 * q.2.2.2 ≠ 0 ∧
      q.2.1 * q.2.2.1 * q.2.2.2 - q.1 ^ 3 ≠ 0 ∧
      ((q.1.natAbs * (q.2.1 * q.2.2.1 * q.2.2.2).natAbs : ℕ) : ℝ) < 256 * B ^ 4 ∧
      ((q.2.1 * q.2.2.1 * q.2.2.2 - q.1 ^ 3).natAbs : ℝ) < 32 * B ^ 3 := by
    rintro ⟨v1, q2, q3, q4⟩ hq
    have hm := (hS4_mem v1 q2 q3 q4).mp hq
    have hq2 := (int_abs_iff_natAbs Q2' q2).mp ⟨hm.2.2.1, hm.2.2.2.1⟩
    have hq3 := (int_abs_iff_natAbs Q3' q3).mp ⟨hm.2.2.2.2.1, hm.2.2.2.2.2.1⟩
    have hq4 := (int_abs_iff_natAbs Q4' q4).mp ⟨hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.1⟩
    have hM := (int_abs_iff_natAbs M (q2 * q3 * q4 - v1 ^ 3)).mp
      ⟨hm.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2⟩
    have hv1_pos : 1 ≤ v1 := by omega
    have hq2_ne : q2 ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
    have hq3_ne : q3 ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
    have hq4_ne : q4 ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
    have hqprod_ne : q2 * q3 * q4 ≠ 0 := mul_ne_zero (mul_ne_zero hq2_ne hq3_ne) hq4_ne
    have hM_ne : q2 * q3 * q4 - v1 ^ 3 ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
    have hv1_lt4 : (v1.natAbs : ℝ) < 4 * B := by
      have : (v1.natAbs : ℝ) < 2 * (V : ℝ) := by exact_mod_cast (by omega : v1.natAbs < 2 * V)
      linarith
    have hq2_lt4 : (q2.natAbs : ℝ) < 4 * B := by
      have : (q2.natAbs : ℝ) < 2 * (Q2' : ℝ) := by exact_mod_cast hq2.2
      linarith
    have hq3_lt4 : (q3.natAbs : ℝ) < 4 * B := by
      have : (q3.natAbs : ℝ) < 2 * (Q3' : ℝ) := by exact_mod_cast hq3.2
      linarith
    have hq4_lt4 : (q4.natAbs : ℝ) < 4 * B := by
      have : (q4.natAbs : ℝ) < 2 * (Q4' : ℝ) := by exact_mod_cast hq4.2
      linarith
    have hprod_lt : ((v1.natAbs * (q2 * q3 * q4).natAbs : ℕ) : ℝ) < 256 * B ^ 4 := by
      have heq : ((v1.natAbs * (q2 * q3 * q4).natAbs : ℕ) : ℝ) =
          (v1.natAbs : ℝ) * (q2.natAbs : ℝ) * (q3.natAbs : ℝ) * (q4.natAbs : ℝ) := by
        simp only [Int.natAbs_mul, Nat.cast_mul, mul_assoc]
      rw [heq]
      have h12 : (v1.natAbs : ℝ) * (q2.natAbs : ℝ) < (4 * B) * (4 * B) :=
        mul_lt_mul'' hv1_lt4 hq2_lt4 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have h123 : (v1.natAbs : ℝ) * (q2.natAbs : ℝ) * (q3.natAbs : ℝ) <
          ((4 * B) * (4 * B)) * (4 * B) :=
        mul_lt_mul'' h12 hq3_lt4 (by positivity) (Nat.cast_nonneg _)
      have h1234 : (v1.natAbs : ℝ) * (q2.natAbs : ℝ) * (q3.natAbs : ℝ) * (q4.natAbs : ℝ) <
          (((4 * B) * (4 * B)) * (4 * B)) * (4 * B) :=
        mul_lt_mul'' h123 hq4_lt4 (by positivity) (Nat.cast_nonneg _)
      linarith
    have hM_lt32 : ((q2 * q3 * q4 - v1 ^ 3).natAbs : ℝ) < 32 * B ^ 3 := by
      have : ((q2 * q3 * q4 - v1 ^ 3).natAbs : ℝ) < 2 * (M : ℝ) := by exact_mod_cast hM.2
      linarith
    exact ⟨hm.1, hm.2.1, hq2.1, hq2.2, hq3.1, hq3.2, hq4.1, hq4.2, hM.1, hM.2,
      hv1_pos, hqprod_ne, hM_ne, hprod_lt, hM_lt32⟩
  let badSet : ℤ × ℤ × ℤ × ℤ → Set (ℕ × BadPrimeSpec) := fun q =>
    {x : ℕ × BadPrimeSpec |
      (x.2.A0 : ℝ) * (x.2.Mbad : ℝ) ≤ B ^ ((10 : ℝ) ^ (-6 : ℤ)) ∧
      ∃ (p : Rank2Pair) (d : Rank2Datum p),
        P d ∧ d.Realizes x.1 x.2 q.1 q.2.1 q.2.2.1 q.2.2.2}
  have hbad_fin : ∀ q ∈ S4, (badSet q).Finite := by
    intro q hq
    have hp := hq_props q hq
    have hsup := (datum_divisibilities_and_mult.2.1 q.1 q.2.1 q.2.2.1 q.2.2.2
      hp.2.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.2.2.2.1).1
    exact hsup.subset fun x hx => by
      rcases hx.2 with ⟨p, d, _, hr⟩
      exact ⟨p, d, hr⟩
  let badFin : ℤ × ℤ × ℤ × ℤ → Finset (ℕ × BadPrimeSpec) := fun q =>
    if hq : q ∈ S4 then (hbad_fin q hq).toFinset else ∅
  have hmem_badFin : ∀ {q : ℤ × ℤ × ℤ × ℤ}, q ∈ S4 → ∀ x : ℕ × BadPrimeSpec,
      x ∈ badFin q ↔ x ∈ badSet q := by
    intro q hq x
    simp [badFin, hq]
  have hbadFin_card : ∀ q ∈ S4, ((badFin q).card : ℝ) ≤ C_mult * B ^ η₁ := by
    intro q hq
    have hp := hq_props q hq
    have hsup_fin := (datum_divisibilities_and_mult.2.1 q.1 q.2.1 q.2.2.1 q.2.2.2
      hp.2.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.2.2.2.1).1
    have hcard_eq : (badFin q).card = Set.ncard (badSet q) := by
      simp only [badFin, dif_pos hq]
      exact (Set.ncard_eq_toFinset_card (badSet q) (hbad_fin q hq)).symm
    have hsub : badSet q ⊆
        {x : ℕ × BadPrimeSpec | ∃ (p : Rank2Pair) (d : Rank2Datum p),
          d.Realizes x.1 x.2 q.1 q.2.1 q.2.2.1 q.2.2.2} := by
      intro x hx
      rcases hx.2 with ⟨p, d, _, hr⟩
      exact ⟨p, d, hr⟩
    have hle_nat : (badFin q).card ≤
        Set.ncard {x : ℕ × BadPrimeSpec | ∃ (p : Rank2Pair) (d : Rank2Datum p),
          d.Realizes x.1 x.2 q.1 q.2.1 q.2.2.1 q.2.2.2} := by
      rw [hcard_eq]
      exact Set.ncard_le_ncard hsub hsup_fin
    refine le_trans (Nat.cast_le.mpr hle_nat) ?_
    exact hmult q.1 q.2.1 q.2.2.1 q.2.2.2
      hp.2.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.2.2.2.1
      hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hx_props : ∀ q ∈ S4, ∀ x ∈ badFin q,
      1 ≤ x.1 ∧ (x.1 : ℝ) < 2 * B ^ (2 : ℕ) ∧
      x.2.IsValid ∧ (x.2.Mbad : ℝ) < 16 * B ^ (3 : ℕ) ∧ (x.2.Eext : ℝ) < 2 * B ^ (2 : ℕ) ∧
      (x.2.A0 : ℝ) * (x.2.Mbad : ℝ) ≤ B ^ ((10 : ℝ) ^ (-6 : ℤ)) ∧
      (x.2.A0 : ℤ) ∣ q.1 ∧
      x.2.Mbad ∣ (q.2.1 * q.2.2.1 * q.2.2.2 - q.1 ^ 3).natAbs ∧
      (x.2.Mbad : ℤ) ∣ (q.2.1 * q.2.2.1 * q.2.2.2 - q.1 ^ 3) := by
    intro q hq x hx
    rcases (hmem_badFin hq x).mp hx with ⟨hAM, p, d, hPd, hr⟩
    have hbox := hP_box d hPd
    have hdiv := datum_divisibilities_and_mult.1 B hB d hbox.1 hbox.2.1 hbox.2.2.1
    rcases hr with ⟨hnd, hg0eq, hSeq, hv1eq, hq2eq, hq3eq, hq4eq⟩
    have hM1eq : d.M1 = q.2.1 * q.2.2.1 * q.2.2.2 - q.1 ^ 3 := by
      simp [Rank2Datum.M1, hv1eq, hq2eq, hq3eq, hq4eq]
    have hg0_pos : 1 ≤ x.1 := hg0eq ▸ d.g0_pos
    have hD0_eq : d.D0 = d.g0 * d.Eext := hdiv.2.2.1
    have hD0_lt : (d.D0 : ℝ) < 2 * B ^ (2 : ℕ) := hdiv.2.2.2.1
    have hg0_lt : (x.1 : ℝ) < 2 * B ^ (2 : ℕ) := by
      rw [← hg0eq]
      exact lt_of_le_of_lt
        (Nat.cast_le.mpr (by rw [hD0_eq]; exact Nat.le_mul_of_pos_right d.g0 d.badPrimeSpec.Eext_pos))
        hD0_lt
    have hEext_lt : (x.2.Eext : ℝ) < 2 * B ^ (2 : ℕ) := by
      rw [← hSeq]
      exact lt_of_le_of_lt
        (Nat.cast_le.mpr (by rw [hD0_eq]; exact Nat.le_mul_of_pos_left d.Eext d.g0_pos))
        hD0_lt
    rcases hdiv.2.2.2.2.2.2.2.2.2 with ⟨v1', _, _, _, hv1d, _⟩
    have hA0_dvd : (x.2.A0 : ℤ) ∣ q.1 := by
      rw [← hSeq, ← hv1eq]
      exact ⟨v1', hv1d⟩
    have hMbad_dvd_nat : x.2.Mbad ∣ (q.2.1 * q.2.2.1 * q.2.2.2 - q.1 ^ 3).natAbs := by
      rw [← hSeq, ← hM1eq]
      exact datum_Mbad_dvd_M1 d hnd.2.1
    exact ⟨hg0_pos, hg0_lt, hSeq ▸ hdiv.1.isValid, hSeq ▸ hdiv.2.1, hEext_lt, hAM,
      hA0_dvd, hMbad_dvd_nat, Int.natCast_dvd.mpr hMbad_dvd_nat⟩
  let fiberSet : ℤ × ℤ × ℤ × ℤ → ℕ × BadPrimeSpec → Set (ℤ × ℤ × ℤ) := fun q x =>
    {n : ℤ × ℤ × ℤ | ∃ (p : Rank2Pair) (d : Rank2Datum p),
      P d ∧ d.Realizes x.1 x.2 q.1 q.2.1 q.2.2.1 q.2.2.2 ∧ d.nVec = n}
  have hfib_fin : ∀ q ∈ S4, ∀ x ∈ badFin q, (fiberSet q x).Finite := by
    intro q hq x hx
    have hp := hq_props q hq
    have hxp := hx_props q hq x hx
    exact (hfib q.1 q.2.1 q.2.2.1 q.2.2.2
      hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2.1
      hp.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.1
      x.1 hxp.1 x.2).1
  let fiberFin : ℤ × ℤ × ℤ × ℤ → ℕ × BadPrimeSpec → Finset (ℤ × ℤ × ℤ) := fun q x =>
    if h : q ∈ S4 ∧ x ∈ badFin q then (hfib_fin q h.1 x h.2).toFinset else ∅
  let T : Finset (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) :=
    S4.biUnion fun q =>
      (badFin q).biUnion fun x =>
        (fiberFin q x).image fun n => (q.1, q.2.1, q.2.2.1, q.2.2.2, n.1, n.2.1, n.2.2)
  refine ⟨T, ?_, ?_⟩
  · intro t
    simp only [T, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨q, hq, x, hx, n, hn, rfl⟩
      have hn' : n ∈ fiberSet q x := by
        simpa [fiberFin, hq, hx] using hn
      rcases hn' with ⟨p, d, hPd, hr, hnvec⟩
      have hAM : (x.2.A0 : ℝ) * (x.2.Mbad : ℝ) ≤ B ^ ((10 : ℝ) ^ (-6 : ℤ)) :=
        ((hmem_badFin hq x).mp hx).1
      rcases hr with ⟨_, _, hSeq, hv1eq, hq2eq, hq3eq, hq4eq⟩
      refine ⟨p, d, hPd, hSeq ▸ hAM, ?_⟩
      unfold Rank2Datum.sevenTuple
      unfold Rank2Datum.nVec at hnvec
      have h1 : d.n2 = n.1 := congrArg Prod.fst hnvec
      have h2 : d.n3 = n.2.1 := congrArg (fun z => z.2.1) hnvec
      have h3 : d.n4 = n.2.2 := congrArg (fun z => z.2.2) hnvec
      rw [hv1eq, hq2eq, hq3eq, hq4eq, h1, h2, h3]
    · rintro ⟨p, d, hPd, hAM, rfl⟩
      have hbox := hP_box d hPd
      let q : ℤ × ℤ × ℤ × ℤ := (d.v1, d.q2, d.q3, d.q4)
      let x : ℕ × BadPrimeSpec := (d.g0, d.badPrimeSpec)
      let n : ℤ × ℤ × ℤ := d.nVec
      have hq_mem : q ∈ S4 := by
        rw [hS4_mem]
        have hq2 := (int_abs_iff_natAbs Q2' d.q2).mpr ⟨hbox.2.2.2.2.2.1, hbox.2.2.2.2.2.2.1⟩
        have hq3 := (int_abs_iff_natAbs Q3' d.q3).mpr
          ⟨hbox.2.2.2.2.2.2.2.1, hbox.2.2.2.2.2.2.2.2.1⟩
        have hq4 := (int_abs_iff_natAbs Q4' d.q4).mpr
          ⟨hbox.2.2.2.2.2.2.2.2.2.1, hbox.2.2.2.2.2.2.2.2.2.2.1⟩
        have hM := (int_abs_iff_natAbs M d.M1).mpr
          ⟨hbox.2.2.2.2.2.2.2.2.2.2.2.1, hbox.2.2.2.2.2.2.2.2.2.2.2.2⟩
        exact ⟨hbox.2.2.2.1, hbox.2.2.2.2.1, hq2.1, hq2.2, hq3.1, hq3.2, hq4.1, hq4.2,
          hM.1, hM.2⟩
      have hr : d.Realizes x.1 x.2 q.1 q.2.1 q.2.2.1 q.2.2.2 := d.realizes_self hbox.2.2.1
      have hx_mem : x ∈ badFin q := (hmem_badFin hq_mem x).mpr ⟨hAM, p, d, hPd, hr⟩
      have hn_mem : n ∈ fiberFin q x := by
        simp only [fiberFin, dif_pos (And.intro hq_mem hx_mem), Set.Finite.mem_toFinset]
        exact ⟨p, d, hPd, hr, rfl⟩
      exact ⟨q, hq_mem, x, hx_mem, n, hn_mem, rfl⟩
  · let w2 : BadPrimeSpec → ℝ := fun S => ∏ p ∈ S.primes, (p : ℝ) ^ (-((S.tau p).s2 : ℤ))
    let w3 : BadPrimeSpec → ℝ := fun S => ∏ p ∈ S.primes, (p : ℝ) ^ (-(S.tau p).s3)
    let sum0D : ℝ := ∑ q ∈ S4, ∑ _x ∈ badFin q, (1 : ℝ)
    let sum2D : ℝ := ∑ q ∈ S4, ∑ x ∈ badFin q,
      (A2D / ((V : ℝ) * (M : ℝ))) * ((x.2.A0 : ℝ) * (x.2.Mbad : ℝ)) * (x.1 : ℝ)⁻¹ * w2 x.2
    let sum3D : ℝ := ∑ q ∈ S4, ∑ x ∈ badFin q,
      (A3D / ((V : ℝ) * (M : ℝ))) * ((x.2.A0 : ℝ) * (x.2.Mbad : ℝ)) * (x.1 : ℝ)⁻¹ * w3 x.2
    have hT_le_sums : (T.card : ℝ) ≤
        C_fib * C_rho * B ^ η₁ * (sum0D + sum2D + sum3D) := by
      have hcard_nat : T.card ≤ ∑ q ∈ S4, ∑ x ∈ badFin q, (fiberFin q x).card := by
        refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun q _ => ?_)
        exact le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun x _ => Finset.card_image_le)
      have hcard_real : (T.card : ℝ) ≤ ∑ q ∈ S4, ∑ x ∈ badFin q, ((fiberFin q x).card : ℝ) := by
        exact_mod_cast hcard_nat
      refine le_trans hcard_real ?_
      calc ∑ q ∈ S4, ∑ x ∈ badFin q, ((fiberFin q x).card : ℝ)
          ≤ ∑ q ∈ S4, ∑ x ∈ badFin q,
              C_fib * C_rho * B ^ η₁ *
                (1 +
                  (A2D / ((V : ℝ) * (M : ℝ))) * ((x.2.A0 : ℝ) * (x.2.Mbad : ℝ)) *
                    (x.1 : ℝ)⁻¹ * w2 x.2 +
                  (A3D / ((V : ℝ) * (M : ℝ))) * ((x.2.A0 : ℝ) * (x.2.Mbad : ℝ)) *
                    (x.1 : ℝ)⁻¹ * w3 x.2) := by
            refine Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun x hx => ?_
            have hp := hq_props q hq
            have hxp := hx_props q hq x hx
            have hcard_eq : (fiberFin q x).card = Set.ncard (fiberSet q x) := by
              simp only [fiberFin, dif_pos (And.intro hq hx)]
              exact (Set.ncard_eq_toFinset_card (fiberSet q x) (hfib_fin q hq x hx)).symm
            rw [hcard_eq]
            have hfb := (hfib q.1 q.2.1 q.2.2.1 q.2.2.2
              hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2.1
              hp.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.1
              x.1 hxp.1 x.2).2
            refine le_trans hfb ?_
            exact step1_fiber_pointwise_bound hC_fib hC_rho hBpos hVMpos hA2D_nn hA3D_nn hxp.1
              (hrho x.2 (q.2.1 * q.2.2.1 * q.2.2.2 - q.1 ^ 3) (q.2.2.1 * q.2.1 ^ 2)
                hp.2.2.2.2.2.2.2.2.2.2.2.2.1 hxp.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
        _ = C_fib * C_rho * B ^ η₁ * (sum0D + sum2D + sum3D) := by
            dsimp only [sum0D, sum2D, sum3D]
            simp only [← Finset.mul_sum, ← Finset.sum_add_distrib]
    have hPi_rpow : Pi ^ (-(1 / 200 : ℝ)) ≤ B ^ (-((5 : ℝ) / 10 ^ 5)) := by
      calc Pi ^ (-(1 / 200 : ℝ))
          ≤ (B ^ ((1 : ℝ) / 100)) ^ (-(1 / 200 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hBpos _) hPi_gt.le (by norm_num)
        _ = B ^ (-((5 : ℝ) / 10 ^ 5)) := by
            rw [← Real.rpow_mul hBpos.le]
            congr 1
            norm_num
    have h0D_bound : C_fib * C_rho * B ^ η₁ * sum0D ≤
        C_fib * C_rho * C_tup * C_mult * C_geom * B ^ (4 : ℕ) * B ^ (-((5 : ℝ) / 10 ^ 7)) := by
      let N4 : ℝ := min ((V : ℝ) * (Q2' : ℝ) * (Q3' : ℝ) * (Q4' : ℝ)) ((V : ℝ) * (M : ℝ))
      have hsum0 : sum0D ≤ (S4.card : ℝ) * (C_mult * B ^ η₁) := by
        dsimp only [sum0D]
        calc ∑ q ∈ S4, ∑ _x ∈ badFin q, (1 : ℝ)
            = ∑ q ∈ S4, ((badFin q).card : ℝ) := by simp
          _ ≤ ∑ _q ∈ S4, (C_mult * B ^ η₁) :=
              Finset.sum_le_sum fun q hq => hbadFin_card q hq
          _ = (S4.card : ℝ) * (C_mult * B ^ η₁) := by simp
      have hS4_N4 : (S4.card : ℝ) ≤ C_tup * N4 * B ^ η₁ := by
        have hmin_cast : ((min (V * Q2' * Q3' * Q4') (V * M) : ℕ) : ℝ) = N4 := by
          simp [N4, Nat.cast_min, Nat.cast_mul]
        rwa [hmin_cast] at hS4_cardN4
      have hN4_le : N4 ≤ C_geom * B ^ (4 : ℕ) * B ^ (-((5 : ℝ) / 10 ^ 5)) :=
        le_trans hgeom_T0 (mul_le_mul_of_nonneg_left hPi_rpow (by positivity))
      have hexp : B ^ η₁ * B ^ η₁ * B ^ η₁ * B ^ (-((5 : ℝ) / 10 ^ 5)) ≤
          B ^ (-((5 : ℝ) / 10 ^ 7)) := by
        rw [← Real.rpow_add hBpos, ← Real.rpow_add hBpos, ← Real.rpow_add hBpos]
        exact Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num [η₁])
      calc C_fib * C_rho * B ^ η₁ * sum0D
          ≤ C_fib * C_rho * B ^ η₁ * ((C_tup * N4 * B ^ η₁) * (C_mult * B ^ η₁)) :=
            mul_le_mul_of_nonneg_left
              (le_trans hsum0 (mul_le_mul_of_nonneg_right hS4_N4 (by positivity))) (by positivity)
        _ = C_fib * C_rho * C_tup * C_mult * N4 * (B ^ η₁ * B ^ η₁ * B ^ η₁) := by ring
        _ ≤ C_fib * C_rho * C_tup * C_mult *
              (C_geom * B ^ (4 : ℕ) * B ^ (-((5 : ℝ) / 10 ^ 5))) *
              (B ^ η₁ * B ^ η₁ * B ^ η₁) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hN4_le (by positivity)) (by positivity)
        _ = C_fib * C_rho * C_tup * C_mult * C_geom * B ^ (4 : ℕ) *
              (B ^ η₁ * B ^ η₁ * B ^ η₁ * B ^ (-((5 : ℝ) / 10 ^ 5))) := by ring
        _ ≤ C_fib * C_rho * C_tup * C_mult * C_geom * B ^ (4 : ℕ) *
              B ^ (-((5 : ℝ) / 10 ^ 7)) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
    have h23_bound : C_fib * C_rho * B ^ η₁ * (sum2D + sum3D) ≤
        (64 * C_fib * C_rho * C_tup * C_log * C_eul * C_geom +
         16 * C_fib * C_rho * C_mult * C_geom) *
          B ^ (4 : ℕ) * B ^ (-((5 : ℝ) / 10 ^ 7)) := by
      by_cases h1ab : (V : ℝ) * (M : ℝ) ≤ B ^ ((4 : ℝ) - (10 : ℝ) ^ (-5 : ℤ)) ∨
          (B ^ ((4 : ℝ) - (10 : ℝ) ^ (-5 : ℤ)) < (V : ℝ) * (M : ℝ) ∧
           B ^ ((4 : ℝ) - 2 * (10 : ℝ) ^ (-5 : ℤ)) ≤ (V : ℝ) * (Q2' : ℝ) * (Q3' : ℝ) * (Q4' : ℝ))
      · have hx_ok_swap : ∀ q ∈ S4, ∀ x ∈ badFin q,
            1 ≤ x.1 ∧ (x.1 : ℝ) < 2 * B ^ (2 : ℕ) ∧
            x.2.IsValid ∧ (x.2.Mbad : ℝ) < 16 * B ^ (3 : ℕ) ∧ (x.2.Eext : ℝ) < 2 * B ^ (2 : ℕ) ∧
            (x.2.A0 : ℤ) ∣ q.1 ∧
            (x.2.Mbad : ℤ) ∣ (q.2.1 * q.2.2.1 * q.2.2.2 - q.1 ^ 3) := by
          intro q hq x hx
          have hxp := hx_props q hq x hx
          exact ⟨hxp.1, hxp.2.1, hxp.2.2.1, hxp.2.2.2.1, hxp.2.2.2.2.1,
            hxp.2.2.2.2.2.2.1, hxp.2.2.2.2.2.2.2.2⟩
        have hsum2_le : sum2D ≤ C_tup * C_log * C_eul * B ^ (3 * η₁) * A2D :=
          step1_swap_single_sum hC_tup hC_log hB hV1 hM1 hA2D_nn S4 badFin w2
            (fun S => Finset.prod_nonneg fun p _ => zpow_nonneg (Nat.cast_nonneg _) _)
            hx_ok_swap hS4_filter hlog (fun specs hs => (heul specs hs).1)
        have hsum3_le : sum3D ≤ C_tup * C_log * C_eul * B ^ (3 * η₁) * A3D :=
          step1_swap_single_sum hC_tup hC_log hB hV1 hM1 hA3D_nn S4 badFin w3
            (fun S => Finset.prod_nonneg fun p _ => zpow_nonneg (Nat.cast_nonneg _) _)
            hx_ok_swap hS4_filter hlog (fun specs hs => (heul specs hs).2)
        have hsub1ab := step1_subcases_1ab hC_geom hB hV1 hQ21 hQ31 hQ41 hM1 hVlt hMlt
          hA2D_nn hA3D_nn hPi_rpow hgeom_A2 hgeom_A3 hgeom_T2 hgeom_T3 h1ab
        have hle64 : C_fib * C_rho * B ^ η₁ * (sum2D + sum3D) ≤
            64 * C_fib * C_rho * C_tup * C_log * C_eul * C_geom *
              B ^ (4 : ℕ) * B ^ (-((5 : ℝ) / 10 ^ 7)) := by
          calc C_fib * C_rho * B ^ η₁ * (sum2D + sum3D)
              ≤ C_fib * C_rho * B ^ η₁ *
                  (C_tup * C_log * C_eul * B ^ (3 * η₁) * A2D +
                   C_tup * C_log * C_eul * B ^ (3 * η₁) * A3D) :=
                mul_le_mul_of_nonneg_left (add_le_add hsum2_le hsum3_le) (by positivity)
            _ = C_fib * C_rho * C_tup * C_log * C_eul *
                  ((B ^ η₁ * B ^ (3 * η₁)) * (A2D + A3D)) := by ring
            _ = C_fib * C_rho * C_tup * C_log * C_eul * (B ^ (4 * η₁) * (A2D + A3D)) := by
                rw [← Real.rpow_add hBpos]
                congr 3
                ring
            _ ≤ C_fib * C_rho * C_tup * C_log * C_eul *
                  (64 * C_geom * B ^ (4 : ℕ) * B ^ (-((5 : ℝ) / 10 ^ 7))) :=
                mul_le_mul_of_nonneg_left hsub1ab (by positivity)
            _ = 64 * C_fib * C_rho * C_tup * C_log * C_eul * C_geom *
                  B ^ (4 : ℕ) * B ^ (-((5 : ℝ) / 10 ^ 7)) := by ring
        have hextra : 0 ≤ 16 * C_fib * C_rho * C_mult * C_geom *
            B ^ (4 : ℕ) * B ^ (-((5 : ℝ) / 10 ^ 7)) := by positivity
        linarith
      · push Not at h1ab
        have hsub1c := step1_subcase_1c hC_geom hC_fib hC_rho hC_mult hB hV1 hM1
          hA2D_nn hA3D_nn hPi_rpow hgeom_T2 hgeom_T3 h1ab.1 (h1ab.2 h1ab.1)
          S4 badFin hS4_card8 hbadFin_card (fun q hq x hx => by
            have hxp := hx_props q hq x hx
            exact ⟨hxp.1, hxp.2.2.1, hxp.2.2.2.2.2.1⟩)
        have hextra : 0 ≤ 64 * C_fib * C_rho * C_tup * C_log * C_eul * C_geom *
            B ^ (4 : ℕ) * B ^ (-((5 : ℝ) / 10 ^ 7)) := by positivity
        linarith
    calc (T.card : ℝ)
        ≤ C_fib * C_rho * B ^ η₁ * sum0D + C_fib * C_rho * B ^ η₁ * (sum2D + sum3D) := by
          linarith
      _ ≤ _ := by linarith

private lemma boxR1_scale_bounds {B : ℝ} (hB : 2 ≤ B) {b1 : BoxR1} (hne : NonemptyR1 B b1) :
    1 ≤ b1.V ∧ 1 ≤ b1.Q2' ∧ 1 ≤ b1.Q3' ∧ 1 ≤ b1.Q4' ∧ 1 ≤ b1.M ∧
    (b1.V : ℝ) < 2 * B ∧ (b1.Q2' : ℝ) < 2 * B ∧
    (b1.Q3' : ℝ) < 2 * B ∧ (b1.Q4' : ℝ) < 2 * B ∧
    (b1.M : ℝ) < 16 * B ^ 3 := by
  rcases hne with ⟨p, d, hDlo, hDhi, hnd, hbox, _⟩
  have hv1_pos : 1 ≤ d.v1 := hnd.1
  have hcb := datum_coord_upper_bounds hB d hDlo hDhi hnd
  have ht := (d.toBoxR1_eq_iff b1).mp hbox
  have hV := dyadExp_bounds (by omega : 1 ≤ d.v1.natAbs) ht.2.2.2.2.1
  have hQ2 := dyadExp_bounds (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hcb.2.2.2.2.2.1))
    ht.2.2.2.2.2.1
  have hQ3 := dyadExp_bounds (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hcb.2.2.2.2.2.2.1))
    ht.2.2.2.2.2.2.1
  have hQ4 := dyadExp_bounds (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hcb.2.2.2.2.2.2.2))
    ht.2.2.2.2.2.2.2.1
  have hM := dyadExp_bounds (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hnd.2.1))
    ht.2.2.2.2.2.2.2.2.1
  have hV_le : (b1.V : ℝ) ≤ (d.v1.natAbs : ℝ) := by exact_mod_cast hV.1
  have hQ2_le : (b1.Q2' : ℝ) ≤ (d.q2.natAbs : ℝ) := by exact_mod_cast hQ2.1
  have hQ3_le : (b1.Q3' : ℝ) ≤ (d.q3.natAbs : ℝ) := by exact_mod_cast hQ3.1
  have hQ4_le : (b1.Q4' : ℝ) ≤ (d.q4.natAbs : ℝ) := by exact_mod_cast hQ4.1
  have hM_le : (b1.M : ℝ) ≤ (d.M1.natAbs : ℝ) := by exact_mod_cast hM.1
  exact ⟨Nat.one_le_two_pow, Nat.one_le_two_pow, Nat.one_le_two_pow,
    Nat.one_le_two_pow, Nat.one_le_two_pow,
    lt_of_le_of_lt hV_le hcb.1,
    lt_of_le_of_lt hQ2_le hcb.2.1,
    lt_of_le_of_lt hQ3_le hcb.2.2.1,
    lt_of_le_of_lt hQ4_le hcb.2.2.2.1,
    lt_of_le_of_lt hM_le hcb.2.2.2.2.1⟩

private lemma boxR2_scale_bounds {B : ℝ} (hB : 2 ≤ B) {b2 : BoxR2} (hne : NonemptyR2 B b2) :
    1 ≤ b2.V ∧ 1 ≤ b2.Q2' ∧ 1 ≤ b2.Q3' ∧ 1 ≤ b2.Q4' ∧ 1 ≤ b2.M ∧
    (b2.V : ℝ) < 2 * B ∧ (b2.Q2' : ℝ) < 2 * B ∧
    (b2.Q3' : ℝ) < 2 * B ∧ (b2.Q4' : ℝ) < 2 * B ∧
    (b2.M : ℝ) < 16 * B ^ 3 := by
  rcases hne with ⟨p, d, hDlo, hDhi, hnd, hbox, _⟩
  have hv1_pos : 1 ≤ d.v1 := hnd.1
  have hcb := datum_coord_upper_bounds hB d hDlo hDhi hnd
  have ht := (d.toBoxR2_eq_iff b2).mp hbox
  have hV := dyadExp_bounds (by omega : 1 ≤ d.v1.natAbs) ht.2.2.2.2.1
  have hQ2 := dyadExp_bounds (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hcb.2.2.2.2.2.1))
    ht.2.2.2.2.2.1
  have hQ3 := dyadExp_bounds (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hcb.2.2.2.2.2.2.1))
    ht.2.2.2.2.2.2.1
  have hQ4 := dyadExp_bounds (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hcb.2.2.2.2.2.2.2))
    ht.2.2.2.2.2.2.2.1
  have hM := dyadExp_bounds (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hnd.2.1))
    ht.2.2.2.2.2.2.2.2.1
  have hV_le : (b2.V : ℝ) ≤ (d.v1.natAbs : ℝ) := by exact_mod_cast hV.1
  have hQ2_le : (b2.Q2' : ℝ) ≤ (d.q2.natAbs : ℝ) := by exact_mod_cast hQ2.1
  have hQ3_le : (b2.Q3' : ℝ) ≤ (d.q3.natAbs : ℝ) := by exact_mod_cast hQ3.1
  have hQ4_le : (b2.Q4' : ℝ) ≤ (d.q4.natAbs : ℝ) := by exact_mod_cast hQ4.1
  have hM_le : (b2.M : ℝ) ≤ (d.M1.natAbs : ℝ) := by exact_mod_cast hM.1
  exact ⟨Nat.one_le_two_pow, Nat.one_le_two_pow, Nat.one_le_two_pow,
    Nat.one_le_two_pow, Nat.one_le_two_pow,
    lt_of_le_of_lt hV_le hcb.1,
    lt_of_le_of_lt hQ2_le hcb.2.1,
    lt_of_le_of_lt hQ3_le hcb.2.2.1,
    lt_of_le_of_lt hQ4_le hcb.2.2.2.1,
    lt_of_le_of_lt hM_le hcb.2.2.2.2.1⟩

private lemma realizesBoxR1_coords {B : ℝ} (hB : 2 ≤ B) {b1 : BoxR1}
    {p : Rank2Pair} (d : Rank2Datum p) (hr : RealizesBoxR1 B b1 d) :
    B ^ 4 ≤ (p.D : ℝ) ∧ (p.D : ℝ) < 2 * B ^ 4 ∧ d.IsNondeg ∧
    (b1.V : ℤ) ≤ d.v1 ∧ d.v1 < 2 * (b1.V : ℤ) ∧
    b1.Q2' ≤ d.q2.natAbs ∧ d.q2.natAbs < 2 * b1.Q2' ∧
    b1.Q3' ≤ d.q3.natAbs ∧ d.q3.natAbs < 2 * b1.Q3' ∧
    b1.Q4' ≤ d.q4.natAbs ∧ d.q4.natAbs < 2 * b1.Q4' ∧
    b1.M ≤ d.M1.natAbs ∧ d.M1.natAbs < 2 * b1.M := by
  rcases hr with ⟨hDlo, hDhi, hnd, hbox, _⟩
  have hv1_pos : 1 ≤ d.v1 := hnd.1
  have hcb := datum_coord_upper_bounds hB d hDlo hDhi hnd
  have ht := (d.toBoxR1_eq_iff b1).mp hbox
  have hV := dyadExp_bounds (by omega : 1 ≤ d.v1.natAbs) ht.2.2.2.2.1
  have hQ2 := dyadExp_bounds (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hcb.2.2.2.2.2.1))
    ht.2.2.2.2.2.1
  have hQ3 := dyadExp_bounds (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hcb.2.2.2.2.2.2.1))
    ht.2.2.2.2.2.2.1
  have hQ4 := dyadExp_bounds (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hcb.2.2.2.2.2.2.2))
    ht.2.2.2.2.2.2.2.1
  have hM := dyadExp_bounds (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hnd.2.1))
    ht.2.2.2.2.2.2.2.2.1
  exact ⟨hDlo, hDhi, hnd,
    by unfold BoxR1.V; omega, by unfold BoxR1.V; omega,
    hQ2.1, hQ2.2, hQ3.1, hQ3.2, hQ4.1, hQ4.2, hM.1, hM.2⟩

private lemma realizesBoxR2_coords {B : ℝ} (hB : 2 ≤ B) {b2 : BoxR2}
    {p : Rank2Pair} (d : Rank2Datum p) (hr : RealizesBoxR2 B b2 d) :
    B ^ 4 ≤ (p.D : ℝ) ∧ (p.D : ℝ) < 2 * B ^ 4 ∧ d.IsNondeg ∧
    (b2.V : ℤ) ≤ d.v1 ∧ d.v1 < 2 * (b2.V : ℤ) ∧
    b2.Q2' ≤ d.q2.natAbs ∧ d.q2.natAbs < 2 * b2.Q2' ∧
    b2.Q3' ≤ d.q3.natAbs ∧ d.q3.natAbs < 2 * b2.Q3' ∧
    b2.Q4' ≤ d.q4.natAbs ∧ d.q4.natAbs < 2 * b2.Q4' ∧
    b2.M ≤ d.M1.natAbs ∧ d.M1.natAbs < 2 * b2.M := by
  rcases hr with ⟨hDlo, hDhi, hnd, hbox, _⟩
  have hv1_pos : 1 ≤ d.v1 := hnd.1
  have hcb := datum_coord_upper_bounds hB d hDlo hDhi hnd
  have ht := (d.toBoxR2_eq_iff b2).mp hbox
  have hV := dyadExp_bounds (by omega : 1 ≤ d.v1.natAbs) ht.2.2.2.2.1
  have hQ2 := dyadExp_bounds (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hcb.2.2.2.2.2.1))
    ht.2.2.2.2.2.1
  have hQ3 := dyadExp_bounds (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hcb.2.2.2.2.2.2.1))
    ht.2.2.2.2.2.2.1
  have hQ4 := dyadExp_bounds (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hcb.2.2.2.2.2.2.2))
    ht.2.2.2.2.2.2.2.1
  have hM := dyadExp_bounds (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hnd.2.1))
    ht.2.2.2.2.2.2.2.2.1
  exact ⟨hDlo, hDhi, hnd,
    by unfold BoxR1.V; omega, by unfold BoxR1.V; omega,
    hQ2.1, hQ2.2, hQ3.1, hQ3.2, hQ4.1, hQ4.2, hM.1, hM.2⟩

theorem nondeg_step1_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, thresholdB1 ≤ B →
      ∃ S : Finset (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ),
        (∀ t : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ, t ∈ S ↔
          ∃ (p : Rank2Pair) (d : Rank2Datum p),
            ((∃ b1 : BoxR1, RealizesBoxR1 B b1 d ∧ B ^ ((1 : ℝ) / 100) < b1.Pi1 B) ∨
             (∃ b2 : BoxR2, RealizesBoxR2 B b2 d ∧ B ^ ((1 : ℝ) / 100) < b2.Pi2 B)) ∧
            (d.badPrimeSpec.A0 : ℝ) * (d.badPrimeSpec.Mbad : ℝ) ≤ B ^ ((10 : ℝ) ^ (-6 : ℤ)) ∧
            d.sevenTuple = t) ∧
        (S.card : ℝ) ≤ C * B ^ (4 : ℕ) := by
  classical
  have hη₁ : (0 : ℝ) < (10 : ℝ) ^ (-8 : ℤ) := by norm_num
  obtain ⟨C_geom1, hC_geom1, hgeom1⟩ := geometric_decay_regime1
  obtain ⟨C_geom2, hC_geom2, hgeom2⟩ := geometric_decay_regime2
  let C_geom : ℝ := max C_geom1 C_geom2
  have hC_geom : 0 < C_geom := lt_max_of_lt_left hC_geom1
  obtain ⟨C_fib, hC_fib, hfib1, hfib2⟩ := master_fiber_bound
  obtain ⟨C_rho, hC_rho, hrho⟩ := rho3_mul_three_pow_omega_bound _ hη₁
  obtain ⟨C_tup, hC_tup, htup⟩ := box_four_tuple_counts _ hη₁
  obtain ⟨C_mult, hC_mult, hmult⟩ := datum_divisibilities_and_mult.2.2 _ hη₁
  obtain ⟨C_log, hC_log, hlog⟩ := one_add_log_two_mul_sq_le _ hη₁
  obtain ⟨C_eul, hC_eul, heul⟩ := crude_euler_spec_sum _ hη₁
  obtain ⟨C_boxes, hC_boxes, hboxes⟩ := dyadic_box_count_and_geom_sum
  obtain ⟨C_log12, hC_log12, hlog12⟩ := log_pow12_mul_rpow_le
  let C_box : ℝ :=
    C_fib * C_rho * C_tup * C_mult * C_geom +
    64 * C_fib * C_rho * C_tup * C_log * C_eul * C_geom +
    16 * C_fib * C_rho * C_mult * C_geom
  have hC_box : 0 < C_box := by positivity
  refine ⟨C_boxes * C_box * C_log12, by positivity, fun B hB_thr => ?_⟩
  have hB : 2 ≤ B := le_trans two_le_thresholdB1 hB_thr
  obtain ⟨S1, S2, hS1_mem, hS2_mem, hS12_card, _, _⟩ := hboxes B hB
  let S1' : Finset BoxR1 := S1.filter fun b1 => B ^ ((1 : ℝ) / 100) < b1.Pi1 B
  let S2' : Finset BoxR2 := S2.filter fun b2 => B ^ ((1 : ℝ) / 100) < b2.Pi2 B
  have hsmallOmega1 : smallOmega 1 = 0 := by simp [smallOmega]
  have hbox1_ex : ∀ b1 ∈ S1',
      ∃ T : Finset (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ),
        (∀ t : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ, t ∈ T ↔
          ∃ (p : Rank2Pair) (d : Rank2Datum p),
            RealizesBoxR1 B b1 d ∧
            (d.badPrimeSpec.A0 : ℝ) * (d.badPrimeSpec.Mbad : ℝ) ≤ B ^ ((10 : ℝ) ^ (-6 : ℤ)) ∧
            d.sevenTuple = t) ∧
        (T.card : ℝ) ≤ C_box * B ^ (4 : ℕ) * B ^ (-((5 : ℝ) / 10 ^ 7)) := by
    intro b1 hb1
    rcases Finset.mem_filter.mp hb1 with ⟨hb1_S1, hb1_Pi⟩
    have hne : NonemptyR1 B b1 := (hS1_mem b1).mp hb1_S1
    have hsc := boxR1_scale_bounds hB hne
    have hg := hgeom1 B hB b1 hne
    have hc1 : C_geom1 ≤ C_geom := le_max_left _ _
    have hD_nn : 0 ≤ b1.Delta B := le_trans (by norm_num) (le_max_left 1 _)
    have hP_nn : 0 ≤ b1.Pi1 B := le_trans (Real.rpow_nonneg (by linarith) _) hb1_Pi.le
    refine single_box_step1_bound C_geom C_fib C_rho C_tup C_mult C_log C_eul
      hC_geom hC_fib hC_rho hC_tup hC_mult hC_log hC_eul
      B hB (hrho B hB) (htup B hB) (hmult B hB) (hlog B hB) (heul B hB)
      b1.V b1.Q2' b1.Q3' b1.Q4' b1.M
      hsc.1 hsc.2.1 hsc.2.2.1 hsc.2.2.2.1 hsc.2.2.2.2.1
      hsc.2.2.2.2.2.1 hsc.2.2.2.2.2.2.1 hsc.2.2.2.2.2.2.2.1
      hsc.2.2.2.2.2.2.2.2.1 hsc.2.2.2.2.2.2.2.2.2
      b1.A1_2D b1.A1_3D (b1.Pi1 B)
      (boxR1_A1_2D_nonneg b1) (boxR1_A1_3D_nonneg b1) hb1_Pi
      (le_trans hg.1 (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc1 (by positivity)) (Real.rpow_nonneg hD_nn _)))
      (le_trans hg.2.1 (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc1 (by positivity)) (Real.rpow_nonneg hD_nn _)))
      (le_trans hg.2.2.1 (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc1 (by positivity)) (Real.rpow_nonneg hP_nn _)))
      (le_trans hg.2.2.2.1 (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc1 (by positivity)) (Real.rpow_nonneg hP_nn _)))
      (le_trans hg.2.2.2.2 (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc1 (by positivity)) (Real.rpow_nonneg hP_nn _)))
      (fun d => RealizesBoxR1 B b1 d)
      (fun d hr => realizesBoxR1_coords hB d hr)
      (fun v1 q2 q3 q4 hv1 hv2 hq21 hq22 hq31 hq32 hq41 hq42 hM1 hM2 g0 hg0 S => by
        have h := hfib1 B hB b1 hne v1 q2 q3 q4 hv1 hv2 hq21 hq22 hq31 hq32 hq41 hq42
          hM1 hM2 g0 hg0 S 1 (Or.inl rfl)
        simpa [hsmallOmega1] using h)
  have hbox2_ex : ∀ b2 ∈ S2',
      ∃ T : Finset (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ),
        (∀ t : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ, t ∈ T ↔
          ∃ (p : Rank2Pair) (d : Rank2Datum p),
            RealizesBoxR2 B b2 d ∧
            (d.badPrimeSpec.A0 : ℝ) * (d.badPrimeSpec.Mbad : ℝ) ≤ B ^ ((10 : ℝ) ^ (-6 : ℤ)) ∧
            d.sevenTuple = t) ∧
        (T.card : ℝ) ≤ C_box * B ^ (4 : ℕ) * B ^ (-((5 : ℝ) / 10 ^ 7)) := by
    intro b2 hb2
    rcases Finset.mem_filter.mp hb2 with ⟨hb2_S2, hb2_Pi⟩
    have hne : NonemptyR2 B b2 := (hS2_mem b2).mp hb2_S2
    have hsc := boxR2_scale_bounds hB hne
    have hg := hgeom2 B hB b2 hne
    have hc2 : C_geom2 ≤ C_geom := le_max_right _ _
    have hD_nn : 0 ≤ b2.Delta B := le_trans (by norm_num) (le_max_left 1 _)
    have hP_nn : 0 ≤ b2.Pi2 B := le_trans (Real.rpow_nonneg (by linarith) _) hb2_Pi.le
    refine single_box_step1_bound C_geom C_fib C_rho C_tup C_mult C_log C_eul
      hC_geom hC_fib hC_rho hC_tup hC_mult hC_log hC_eul
      B hB (hrho B hB) (htup B hB) (hmult B hB) (hlog B hB) (heul B hB)
      b2.V b2.Q2' b2.Q3' b2.Q4' b2.M
      hsc.1 hsc.2.1 hsc.2.2.1 hsc.2.2.2.1 hsc.2.2.2.2.1
      hsc.2.2.2.2.2.1 hsc.2.2.2.2.2.2.1 hsc.2.2.2.2.2.2.2.1
      hsc.2.2.2.2.2.2.2.2.1 hsc.2.2.2.2.2.2.2.2.2
      b2.A2_2D b2.A2_3D (b2.Pi2 B)
      (boxR2_A2_2D_nonneg b2) (boxR2_A2_3D_nonneg b2) hb2_Pi
      (le_trans hg.1 (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc2 (by positivity)) (Real.rpow_nonneg hD_nn _)))
      (le_trans hg.2.1 (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc2 (by positivity)) (Real.rpow_nonneg hD_nn _)))
      (le_trans hg.2.2.1 (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc2 (by positivity)) (Real.rpow_nonneg hP_nn _)))
      (le_trans hg.2.2.2.1 (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc2 (by positivity)) (Real.rpow_nonneg hP_nn _)))
      (le_trans hg.2.2.2.2 (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc2 (by positivity)) (Real.rpow_nonneg hP_nn _)))
      (fun d => RealizesBoxR2 B b2 d)
      (fun d hr => realizesBoxR2_coords hB d hr)
      (fun v1 q2 q3 q4 hv1 hv2 hq21 hq22 hq31 hq32 hq41 hq42 hM1 hM2 g0 hg0 S => by
        have h := hfib2 B hB b2 hne v1 q2 q3 q4 hv1 hv2 hq21 hq22 hq31 hq32 hq41 hq42
          hM1 hM2 g0 hg0 S 1 (Or.inl rfl)
        simpa [hsmallOmega1] using h)
  let T1 : BoxR1 → Finset (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) := fun b1 =>
    if h : b1 ∈ S1' then (hbox1_ex b1 h).choose else ∅
  let T2 : BoxR2 → Finset (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) := fun b2 =>
    if h : b2 ∈ S2' then (hbox2_ex b2 h).choose else ∅
  let S : Finset (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) := S1'.biUnion T1 ∪ S2'.biUnion T2
  refine ⟨S, ?_, ?_⟩
  · intro t
    simp only [S, Finset.mem_union, Finset.mem_biUnion]
    constructor
    · rintro (⟨b1, hb1, ht⟩ | ⟨b2, hb2, ht⟩)
      · have hspec := (hbox1_ex b1 hb1).choose_spec.1 t
        have ht' : t ∈ (hbox1_ex b1 hb1).choose := by simpa [T1, hb1] using ht
        rcases hspec.mp ht' with ⟨p, d, hr, hAM, h7⟩
        exact ⟨p, d, Or.inl ⟨b1, hr, (Finset.mem_filter.mp hb1).2⟩, hAM, h7⟩
      · have hspec := (hbox2_ex b2 hb2).choose_spec.1 t
        have ht' : t ∈ (hbox2_ex b2 hb2).choose := by simpa [T2, hb2] using ht
        rcases hspec.mp ht' with ⟨p, d, hr, hAM, h7⟩
        exact ⟨p, d, Or.inr ⟨b2, hr, (Finset.mem_filter.mp hb2).2⟩, hAM, h7⟩
    · rintro ⟨p, d, (⟨b1, hr, hPi⟩ | ⟨b2, hr, hPi⟩), hAM, h7⟩
      · left
        have hb1 : b1 ∈ S1' :=
          Finset.mem_filter.mpr ⟨(hS1_mem b1).mpr ⟨p, d, hr⟩, hPi⟩
        refine ⟨b1, hb1, ?_⟩
        simp only [T1, dif_pos hb1]
        exact ((hbox1_ex b1 hb1).choose_spec.1 t).mpr ⟨p, d, hr, hAM, h7⟩
      · right
        have hb2 : b2 ∈ S2' :=
          Finset.mem_filter.mpr ⟨(hS2_mem b2).mpr ⟨p, d, hr⟩, hPi⟩
        refine ⟨b2, hb2, ?_⟩
        simp only [T2, dif_pos hb2]
        exact ((hbox2_ex b2 hb2).choose_spec.1 t).mpr ⟨p, d, hr, hAM, h7⟩
  · have hcard_nat : S.card ≤ (∑ b1 ∈ S1', (T1 b1).card) + (∑ b2 ∈ S2', (T2 b2).card) :=
      le_trans (Finset.card_union_le _ _)
        (Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le)
    have hcard_real : (S.card : ℝ) ≤
        (∑ b1 ∈ S1', ((T1 b1).card : ℝ)) + (∑ b2 ∈ S2', ((T2 b2).card : ℝ)) := by
      exact_mod_cast hcard_nat
    have hsum1 : ∑ b1 ∈ S1', ((T1 b1).card : ℝ) ≤
        (S1'.card : ℝ) * (C_box * B ^ (4 : ℕ) * B ^ (-((5 : ℝ) / 10 ^ 7))) := by
      calc ∑ b1 ∈ S1', ((T1 b1).card : ℝ)
          ≤ ∑ _b1 ∈ S1', (C_box * B ^ (4 : ℕ) * B ^ (-((5 : ℝ) / 10 ^ 7))) := by
            refine Finset.sum_le_sum fun b1 hb1 => ?_
            simp only [T1, dif_pos hb1]
            exact (hbox1_ex b1 hb1).choose_spec.2
        _ = (S1'.card : ℝ) * (C_box * B ^ (4 : ℕ) * B ^ (-((5 : ℝ) / 10 ^ 7))) := by simp
    have hsum2 : ∑ b2 ∈ S2', ((T2 b2).card : ℝ) ≤
        (S2'.card : ℝ) * (C_box * B ^ (4 : ℕ) * B ^ (-((5 : ℝ) / 10 ^ 7))) := by
      calc ∑ b2 ∈ S2', ((T2 b2).card : ℝ)
          ≤ ∑ _b2 ∈ S2', (C_box * B ^ (4 : ℕ) * B ^ (-((5 : ℝ) / 10 ^ 7))) := by
            refine Finset.sum_le_sum fun b2 hb2 => ?_
            simp only [T2, dif_pos hb2]
            exact (hbox2_ex b2 hb2).choose_spec.2
        _ = (S2'.card : ℝ) * (C_box * B ^ (4 : ℕ) * B ^ (-((5 : ℝ) / 10 ^ 7))) := by simp
    have hS1'_le : (S1'.card : ℝ) ≤ (S1.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
    have hS2'_le : (S2'.card : ℝ) ≤ (S2.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
    have hS12'_le : (S1'.card : ℝ) + (S2'.card : ℝ) ≤ C_boxes * (Real.log B) ^ 12 :=
      le_trans (add_le_add hS1'_le hS2'_le) hS12_card
    calc (S.card : ℝ)
        ≤ ((S1'.card : ℝ) + (S2'.card : ℝ)) *
            (C_box * B ^ (4 : ℕ) * B ^ (-((5 : ℝ) / 10 ^ 7))) := by linarith
      _ ≤ (C_boxes * (Real.log B) ^ 12) *
            (C_box * B ^ (4 : ℕ) * B ^ (-((5 : ℝ) / 10 ^ 7))) :=
          mul_le_mul_of_nonneg_right hS12'_le (by positivity)
      _ = C_boxes * C_box * ((Real.log B) ^ (12 : ℕ) * B ^ (-((5 : ℝ) / 10 ^ 7))) *
            B ^ (4 : ℕ) := by ring
      _ ≤ C_boxes * C_box * C_log12 * B ^ (4 : ℕ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left (hlog12 B hB) (by positivity)

end Cl3SecondMoment
end
