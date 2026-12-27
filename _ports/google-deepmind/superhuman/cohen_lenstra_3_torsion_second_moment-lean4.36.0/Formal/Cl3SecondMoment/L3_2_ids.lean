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
import Formal.Cl3SecondMoment.D_neg_fund_disc
import Formal.Cl3SecondMoment.D_imag_quad
import Formal.Cl3SecondMoment.D_ideal_prim_conj
import Formal.Cl3SecondMoment.D_rank2_pair
import Formal.Cl3SecondMoment.D_rank2_datum
import Formal.Cl3SecondMoment.L1_ring_of_integers
import Formal.Cl3SecondMoment.L1_ideal_norm_conj
import Formal.Cl3SecondMoment.D_cl_torsion
import Formal.Cl3SecondMoment.D_minkowski_red_ideal

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma natCast_imagQuad {D : ℕ} (n : ℕ) :
    (n : ImagQuadField D) = ⟨(n : ℚ), 0⟩ := by
  induction n with
  | zero => ext <;> simp
  | succ n ih =>
    rw [Nat.cast_succ, Nat.cast_succ, ih]
    ext <;> simp <;> rfl

private lemma mul_conj_eq_natCast {D : ℕ} {z : ImagQuadField D} {m : ℕ}
    (h : ImagQuadField.quadNorm z = (m : ℚ)) :
    z * ImagQuadField.conj z = (m : ImagQuadField D) := by
  rw [natCast_imagQuad]
  simp only [ImagQuadField.quadNorm] at h
  ext
  · simp [ImagQuadField.conj]
    linear_combination h
  · simp [ImagQuadField.conj]
    ring

private lemma iq_div_natCast_mul_cancel {D : ℕ} (a : ImagQuadField D) {n : ℕ} (hn : n ≠ 0) :
    (a / (n : ImagQuadField D)) * (n : ImagQuadField D) = a := by
  rw [natCast_imagQuad]
  have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  ext
  · simp [HDiv.hDiv, instHDiv, Div.div, QuadraticAlgebra.instDiv, QuadraticAlgebra.norm]
    field_simp <;> ring
  · simp [HDiv.hDiv, instHDiv, Div.div, QuadraticAlgebra.instDiv, QuadraticAlgebra.norm]
    field_simp <;> ring

private lemma iq_eq_div_natCast_of_mul_eq {D : ℕ} [Fact (IsNegFundDisc D)]
    {x a : ImagQuadField D} {n : ℕ} (hn : n ≠ 0)
    (h : x * (n : ImagQuadField D) = a) :
    x = a / (n : ImagQuadField D) := by
  have hn_ne : (n : ImagQuadField D) ≠ 0 := Nat.cast_ne_zero.mpr hn
  apply mul_right_cancel₀ hn_ne
  rw [h, iq_div_natCast_mul_cancel a hn]

private lemma idealNorm_mul {D : ℕ} [Fact (IsNegFundDisc D)]
    (a b : Ideal (NumberField.RingOfIntegers (ImagQuadField D))) :
    idealNorm (a * b) = idealNorm a * idealNorm b :=
  map_mul Ideal.absNorm a b

private lemma idealNorm_pow {D : ℕ} [Fact (IsNegFundDisc D)]
    (a : Ideal (NumberField.RingOfIntegers (ImagQuadField D))) (n : ℕ) :
    idealNorm (a ^ n) = idealNorm a ^ n :=
  map_pow Ideal.absNorm a n

private lemma conj_mul {D : ℕ} (x y : ImagQuadField D) :
    ImagQuadField.conj (x * y) = ImagQuadField.conj x * ImagQuadField.conj y :=
  map_mul (ImagQuadField.conjRingEquiv D) x y

private lemma conj_natCast {D : ℕ} (n : ℕ) :
    ImagQuadField.conj (n : ImagQuadField D) = (n : ImagQuadField D) :=
  map_natCast (ImagQuadField.conjRingEquiv D) n

private lemma conj_conj {D : ℕ} (x : ImagQuadField D) :
    ImagQuadField.conj (ImagQuadField.conj x) = x :=
  star_star x

private lemma norm_and_mul_conj_of_span {D : ℕ} [Fact (IsNegFundDisc D)]
    {a : Ideal (NumberField.RingOfIntegers (ImagQuadField D))} (ha : a ≠ ⊥)
    {α : NumberField.RingOfIntegers (ImagQuadField D)} {x y : ℤ} {m : ℕ}
    (hα_eq : (α : ImagQuadField D) = ImagQuadField.mkHalf D (x : ℚ) (y : ℚ))
    (hnorm : idealNorm (Ideal.span {α}) = m) :
    x ^ 2 + (D : ℤ) * y ^ 2 = 4 * (m : ℤ) ∧
      (α : ImagQuadField D) * ImagQuadField.conj (α : ImagQuadField D) = (m : ImagQuadField D) := by
  have hqn : ImagQuadField.quadNorm (α : ImagQuadField D) = (m : ℚ) := by
    have h := (ideal_mul_conj_eq_norm ha).2.1 α
    rw [hnorm] at h
    exact h.symm
  refine ⟨?_, mul_conj_eq_natCast hqn⟩
  have hqn' := hqn
  rw [hα_eq] at hqn'
  simp only [ImagQuadField.quadNorm, ImagQuadField.mkHalf] at hqn'
  apply Int.cast_injective (α := ℚ)
  push_cast
  linear_combination 4 * hqn'

private lemma coords_of_mul_conj_div {D : ℕ} [Fact (IsNegFundDisc D)]
    {z a b : ImagQuadField D} {r n u v w q : ℤ} {y : ℕ}
    (hy : y ≠ 0)
    (hz : z = ImagQuadField.mkHalf D (r : ℚ) (n : ℚ))
    (ha : a = ImagQuadField.mkHalf D (u : ℚ) (v : ℚ))
    (hb : b = ImagQuadField.mkHalf D (w : ℚ) (q : ℚ))
    (hdef : z = a * ImagQuadField.conj b / (y : ImagQuadField D)) :
    2 * (y : ℤ) * r = u * w + (D : ℤ) * v * q ∧
      2 * (y : ℤ) * n = v * w - u * q := by
  have hmul : z * (y : ImagQuadField D) = a * ImagQuadField.conj b := by
    rw [hdef, iq_div_natCast_mul_cancel _ hy]
  rw [hz, ha, hb, natCast_imagQuad] at hmul
  have hre := congrArg QuadraticAlgebra.re hmul
  have him := congrArg QuadraticAlgebra.im hmul
  simp [ImagQuadField.conj, ImagQuadField.mkHalf] at hre him
  constructor
  · apply Int.cast_injective (α := ℚ)
    push_cast
    linear_combination 4 * hre
  · apply Int.cast_injective (α := ℚ)
    push_cast
    linear_combination 4 * him

private lemma gamma_norm_of_coords {D : ℕ} {r n u1 v1 w q : ℤ} {yj yk yl : ℕ}
    (hyj : yj ≠ 0)
    (hr : 2 * (yj : ℤ) * r = u1 * w + (D : ℤ) * v1 * q)
    (hn : 2 * (yj : ℤ) * n = v1 * w - u1 * q)
    (huv : u1 ^ 2 + (D : ℤ) * v1 ^ 2 = 4 * (yj : ℤ) * (yk : ℤ) * (yl : ℤ))
    (hwq : w ^ 2 + (D : ℤ) * q ^ 2 = 4 * (yj : ℤ) ^ 3) :
    r ^ 2 + (D : ℤ) * n ^ 2 = 4 * (yj : ℤ) ^ 2 * (yk : ℤ) * (yl : ℤ) := by
  have hyj_ne : (4 * (yj : ℤ) ^ 2 : ℤ) ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hyj))
  apply mul_left_cancel₀ hyj_ne
  calc
    4 * (yj : ℤ) ^ 2 * (r ^ 2 + (D : ℤ) * n ^ 2)
        = (2 * (yj : ℤ) * r) ^ 2 + (D : ℤ) * (2 * (yj : ℤ) * n) ^ 2 := by ring
    _ = (u1 * w + (D : ℤ) * v1 * q) ^ 2 + (D : ℤ) * (v1 * w - u1 * q) ^ 2 := by rw [hr, hn]
    _ = (u1 ^ 2 + (D : ℤ) * v1 ^ 2) * (w ^ 2 + (D : ℤ) * q ^ 2) := by ring
    _ = (4 * (yj : ℤ) * (yk : ℤ) * (yl : ℤ)) * (4 * (yj : ℤ) ^ 3) := by rw [huv, hwq]
    _ = 4 * (yj : ℤ) ^ 2 * (4 * (yj : ℤ) ^ 2 * (yk : ℤ) * (yl : ℤ)) := by ring

theorem datum_syzygy_and_norms {p : Rank2Pair} (d : Rank2Datum p) :
    (d.alpha2 * d.alpha3 * d.alpha4 = d.beta1 ^ 3) ∧
    ((d.u1 ^ 2 + (p.D : ℤ) * d.v1 ^ 2 = 4 * (d.y2 : ℤ) * (d.y3 : ℤ) * (d.y4 : ℤ) ∧
      d.u2 ^ 2 + (p.D : ℤ) * d.v2 ^ 2 = 4 * (d.y1 : ℤ) * (d.y3 : ℤ) * (d.y4 : ℤ) ∧
      d.u3 ^ 2 + (p.D : ℤ) * d.v3 ^ 2 = 4 * (d.y1 : ℤ) * (d.y2 : ℤ) * (d.y4 : ℤ) ∧
      d.u4 ^ 2 + (p.D : ℤ) * d.v4 ^ 2 = 4 * (d.y1 : ℤ) * (d.y2 : ℤ) * (d.y3 : ℤ)) ∧
     (d.w2 ^ 2 + (p.D : ℤ) * d.q2 ^ 2 = 4 * (d.y2 : ℤ) ^ 3 ∧
      d.w3 ^ 2 + (p.D : ℤ) * d.q3 ^ 2 = 4 * (d.y3 : ℤ) ^ 3 ∧
      d.w4 ^ 2 + (p.D : ℤ) * d.q4 ^ 2 = 4 * (d.y4 : ℤ) ^ 3) ∧
     (d.r2 ^ 2 + (p.D : ℤ) * d.n2 ^ 2 = 4 * (d.y2 : ℤ) ^ 2 * (d.y3 : ℤ) * (d.y4 : ℤ) ∧
      d.r3 ^ 2 + (p.D : ℤ) * d.n3 ^ 2 = 4 * (d.y3 : ℤ) ^ 2 * (d.y2 : ℤ) * (d.y4 : ℤ) ∧
      d.r4 ^ 2 + (p.D : ℤ) * d.n4 ^ 2 = 4 * (d.y4 : ℤ) ^ 2 * (d.y2 : ℤ) * (d.y3 : ℤ))) ∧
    ((2 * (d.y2 : ℤ) * d.r2 = d.u1 * d.w2 + (p.D : ℤ) * d.v1 * d.q2 ∧
      2 * (d.y3 : ℤ) * d.r3 = d.u1 * d.w3 + (p.D : ℤ) * d.v1 * d.q3 ∧
      2 * (d.y4 : ℤ) * d.r4 = d.u1 * d.w4 + (p.D : ℤ) * d.v1 * d.q4) ∧
     (2 * (d.y2 : ℤ) * d.n2 = d.v1 * d.w2 - d.u1 * d.q2 ∧
      2 * (d.y3 : ℤ) * d.n3 = d.v1 * d.w3 - d.u1 * d.q3 ∧
      2 * (d.y4 : ℤ) * d.n4 = d.v1 * d.w4 - d.u1 * d.q4) ∧
     (2 * (d.y1 : ℤ) * d.n2 = d.u3 * d.v4 - d.u4 * d.v3 ∧
      2 * (d.y1 : ℤ) * d.n3 = d.u4 * d.v2 - d.u2 * d.v4 ∧
      2 * (d.y1 : ℤ) * d.n4 = d.u2 * d.v3 - d.u3 * d.v2)) ∧
    ((d.gamma2 : ImagQuadField p.D) =
       (ImagQuadField.conj (d.beta3 : ImagQuadField p.D) * (d.beta4 : ImagQuadField p.D)) /
         (d.y1 : ImagQuadField p.D) ∧
     (d.gamma3 : ImagQuadField p.D) =
       ((d.beta2 : ImagQuadField p.D) * ImagQuadField.conj (d.beta4 : ImagQuadField p.D)) /
         (d.y1 : ImagQuadField p.D) ∧
     (d.gamma4 : ImagQuadField p.D) =
       (ImagQuadField.conj (d.beta2 : ImagQuadField p.D) * (d.beta3 : ImagQuadField p.D)) /
         (d.y1 : ImagQuadField p.D)) := by
  have hy1_ne_nat : d.y1 ≠ 0 := by have := d.hy1_gt; omega
  have hy2_ne_nat : d.y2 ≠ 0 := by have := d.hy2_gt; omega
  have hy3_ne_nat : d.y3 ≠ 0 := by have := d.hy3_gt; omega
  have hy4_ne_nat : d.y4 ≠ 0 := by have := d.hy4_gt; omega
  have hy1_ne : (d.y1 : ImagQuadField p.D) ≠ 0 := Nat.cast_ne_zero.mpr hy1_ne_nat
  have hy2_ne : (d.y2 : ImagQuadField p.D) ≠ 0 := Nat.cast_ne_zero.mpr hy2_ne_nat
  have hy3_ne : (d.y3 : ImagQuadField p.D) ≠ 0 := Nat.cast_ne_zero.mpr hy3_ne_nat
  have hy4_ne : (d.y4 : ImagQuadField p.D) ≠ 0 := Nat.cast_ne_zero.mpr hy4_ne_nat
  -- Ideal norms of a_r and conjIdeal a_r
  have hna1 : idealNorm d.a1 = d.y1 := d.hy1_def.symm
  have hna2 : idealNorm d.a2 = d.y2 := d.hy2_def.symm
  have hna3 : idealNorm d.a3 = d.y3 := d.hy3_def.symm
  have hna4 : idealNorm d.a4 = d.y4 := d.hy4_def.symm
  have hnca1 : idealNorm (conjIdeal d.a1) = d.y1 :=
    (ideal_mul_conj_eq_norm d.ha1_prim.1).1.1.trans hna1
  have hnca2 : idealNorm (conjIdeal d.a2) = d.y2 :=
    (ideal_mul_conj_eq_norm d.ha2_prim.1).1.1.trans hna2
  have hnca3 : idealNorm (conjIdeal d.a3) = d.y3 :=
    (ideal_mul_conj_eq_norm d.ha3_prim.1).1.1.trans hna3
  have hnca4 : idealNorm (conjIdeal d.a4) = d.y4 :=
    (ideal_mul_conj_eq_norm d.ha4_prim.1).1.1.trans hna4
  -- Ideal norms of (beta_r) and (alpha_j)
  have hnb1 : idealNorm (Ideal.span {d.beta1}) = d.y2 * d.y3 * d.y4 := by
    rw [d.hbeta1_span, idealNorm_mul, idealNorm_mul, hna2, hna3, hna4]
  have hnb2 : idealNorm (Ideal.span {d.beta2}) = d.y1 * d.y3 * d.y4 := by
    rw [d.hbeta2_span, idealNorm_mul, idealNorm_mul, hnca1, hnca3, hna4]
  have hnb3 : idealNorm (Ideal.span {d.beta3}) = d.y1 * d.y2 * d.y4 := by
    rw [d.hbeta3_span, idealNorm_mul, idealNorm_mul, hnca1, hna2, hnca4]
  have hnb4 : idealNorm (Ideal.span {d.beta4}) = d.y1 * d.y2 * d.y3 := by
    rw [d.hbeta4_span, idealNorm_mul, idealNorm_mul, hnca1, hnca2, hna3]
  have hnal2 : idealNorm (Ideal.span {d.alpha2}) = d.y2 ^ 3 := by
    rw [d.halpha2_span, idealNorm_pow, hna2]
  have hnal3 : idealNorm (Ideal.span {d.alpha3}) = d.y3 ^ 3 := by
    rw [d.halpha3_span, idealNorm_pow, hna3]
  have hnal4 : idealNorm (Ideal.span {d.alpha4}) = d.y4 ^ 3 := by
    rw [d.halpha4_span, idealNorm_pow, hna4]
  -- Norm equations and z * conj z formulas for beta_r and alpha_j
  have ⟨hnorm_b1_raw, hbb1⟩ := norm_and_mul_conj_of_span d.ha1_prim.1 d.hbeta1_eq hnb1
  have ⟨hnorm_b2_raw, hbb2⟩ := norm_and_mul_conj_of_span d.ha1_prim.1 d.hbeta2_eq hnb2
  have ⟨hnorm_b3_raw, hbb3⟩ := norm_and_mul_conj_of_span d.ha1_prim.1 d.hbeta3_eq hnb3
  have ⟨hnorm_b4_raw, hbb4⟩ := norm_and_mul_conj_of_span d.ha1_prim.1 d.hbeta4_eq hnb4
  have hnorm_a2_raw := (norm_and_mul_conj_of_span d.ha1_prim.1 d.halpha2_eq hnal2).1
  have hnorm_a3_raw := (norm_and_mul_conj_of_span d.ha1_prim.1 d.halpha3_eq hnal3).1
  have hnorm_a4_raw := (norm_and_mul_conj_of_span d.ha1_prim.1 d.halpha4_eq hnal4).1
  have hnorm_b1 : d.u1 ^ 2 + (p.D : ℤ) * d.v1 ^ 2 = 4 * (d.y2 : ℤ) * (d.y3 : ℤ) * (d.y4 : ℤ) := by
    push_cast at hnorm_b1_raw
    linear_combination hnorm_b1_raw
  have hnorm_b2 : d.u2 ^ 2 + (p.D : ℤ) * d.v2 ^ 2 = 4 * (d.y1 : ℤ) * (d.y3 : ℤ) * (d.y4 : ℤ) := by
    push_cast at hnorm_b2_raw
    linear_combination hnorm_b2_raw
  have hnorm_b3 : d.u3 ^ 2 + (p.D : ℤ) * d.v3 ^ 2 = 4 * (d.y1 : ℤ) * (d.y2 : ℤ) * (d.y4 : ℤ) := by
    push_cast at hnorm_b3_raw
    linear_combination hnorm_b3_raw
  have hnorm_b4 : d.u4 ^ 2 + (p.D : ℤ) * d.v4 ^ 2 = 4 * (d.y1 : ℤ) * (d.y2 : ℤ) * (d.y3 : ℤ) := by
    push_cast at hnorm_b4_raw
    linear_combination hnorm_b4_raw
  have hnorm_a2 : d.w2 ^ 2 + (p.D : ℤ) * d.q2 ^ 2 = 4 * (d.y2 : ℤ) ^ 3 := by
    push_cast at hnorm_a2_raw
    linear_combination hnorm_a2_raw
  have hnorm_a3 : d.w3 ^ 2 + (p.D : ℤ) * d.q3 ^ 2 = 4 * (d.y3 : ℤ) ^ 3 := by
    push_cast at hnorm_a3_raw
    linear_combination hnorm_a3_raw
  have hnorm_a4 : d.w4 ^ 2 + (p.D : ℤ) * d.q4 ^ 2 = 4 * (d.y4 : ℤ) ^ 3 := by
    push_cast at hnorm_a4_raw
    linear_combination hnorm_a4_raw
  have hbb1' : (d.beta1 : ImagQuadField p.D) * ImagQuadField.conj (d.beta1 : ImagQuadField p.D) =
      (d.y2 : ImagQuadField p.D) * (d.y3 : ImagQuadField p.D) * (d.y4 : ImagQuadField p.D) := by
    simpa [Nat.cast_mul] using hbb1
  have hbb2' : (d.beta2 : ImagQuadField p.D) * ImagQuadField.conj (d.beta2 : ImagQuadField p.D) =
      (d.y1 : ImagQuadField p.D) * (d.y3 : ImagQuadField p.D) * (d.y4 : ImagQuadField p.D) := by
    simpa [Nat.cast_mul] using hbb2
  have hbb3' : (d.beta3 : ImagQuadField p.D) * ImagQuadField.conj (d.beta3 : ImagQuadField p.D) =
      (d.y1 : ImagQuadField p.D) * (d.y2 : ImagQuadField p.D) * (d.y4 : ImagQuadField p.D) := by
    simpa [Nat.cast_mul] using hbb3
  have hbb4' : (d.beta4 : ImagQuadField p.D) * ImagQuadField.conj (d.beta4 : ImagQuadField p.D) =
      (d.y1 : ImagQuadField p.D) * (d.y2 : ImagQuadField p.D) * (d.y3 : ImagQuadField p.D) := by
    simpa [Nat.cast_mul] using hbb4
  -- Denominator-cleared defining relations for alpha_j and gamma_j
  have halpha2_mul :
      (d.alpha2 : ImagQuadField p.D) *
        ((d.y1 : ImagQuadField p.D) * (d.y3 : ImagQuadField p.D) * (d.y4 : ImagQuadField p.D)) =
      (d.beta1 : ImagQuadField p.D) * (d.beta3 : ImagQuadField p.D) *
        ImagQuadField.conj (d.beta4 : ImagQuadField p.D) := by
    rw [d.halpha2_def, ← Nat.cast_mul, ← Nat.cast_mul]
    exact iq_div_natCast_mul_cancel _ (mul_ne_zero (mul_ne_zero hy1_ne_nat hy3_ne_nat) hy4_ne_nat)
  have halpha3_mul :
      (d.alpha3 : ImagQuadField p.D) *
        ((d.y1 : ImagQuadField p.D) * (d.y2 : ImagQuadField p.D) * (d.y4 : ImagQuadField p.D)) =
      (d.beta1 : ImagQuadField p.D) * ImagQuadField.conj (d.beta2 : ImagQuadField p.D) *
        (d.beta4 : ImagQuadField p.D) := by
    rw [d.halpha3_def, ← Nat.cast_mul, ← Nat.cast_mul]
    exact iq_div_natCast_mul_cancel _ (mul_ne_zero (mul_ne_zero hy1_ne_nat hy2_ne_nat) hy4_ne_nat)
  have halpha4_mul :
      (d.alpha4 : ImagQuadField p.D) *
        ((d.y1 : ImagQuadField p.D) * (d.y2 : ImagQuadField p.D) * (d.y3 : ImagQuadField p.D)) =
      (d.beta1 : ImagQuadField p.D) * (d.beta2 : ImagQuadField p.D) *
        ImagQuadField.conj (d.beta3 : ImagQuadField p.D) := by
    rw [d.halpha4_def, ← Nat.cast_mul, ← Nat.cast_mul]
    exact iq_div_natCast_mul_cancel _ (mul_ne_zero (mul_ne_zero hy1_ne_nat hy2_ne_nat) hy3_ne_nat)
  have hgamma2_mul :
      (d.gamma2 : ImagQuadField p.D) * (d.y2 : ImagQuadField p.D) =
      (d.beta1 : ImagQuadField p.D) * ImagQuadField.conj (d.alpha2 : ImagQuadField p.D) := by
    rw [d.hgamma2_def]
    exact iq_div_natCast_mul_cancel _ hy2_ne_nat
  have hgamma3_mul :
      (d.gamma3 : ImagQuadField p.D) * (d.y3 : ImagQuadField p.D) =
      (d.beta1 : ImagQuadField p.D) * ImagQuadField.conj (d.alpha3 : ImagQuadField p.D) := by
    rw [d.hgamma3_def]
    exact iq_div_natCast_mul_cancel _ hy3_ne_nat
  have hgamma4_mul :
      (d.gamma4 : ImagQuadField p.D) * (d.y4 : ImagQuadField p.D) =
      (d.beta1 : ImagQuadField p.D) * ImagQuadField.conj (d.alpha4 : ImagQuadField p.D) := by
    rw [d.hgamma4_def]
    exact iq_div_natCast_mul_cancel _ hy4_ne_nat
  -- Part (1): Cubic syzygy alpha2 * alpha3 * alpha4 = beta1 ^ 3
  have hsyz : d.alpha2 * d.alpha3 * d.alpha4 = d.beta1 ^ 3 := by
    apply NumberField.RingOfIntegers.ext
    have hlhs : ((d.alpha2 * d.alpha3 * d.alpha4 :
        NumberField.RingOfIntegers (ImagQuadField p.D)) : ImagQuadField p.D) =
        (d.alpha2 : ImagQuadField p.D) * (d.alpha3 : ImagQuadField p.D) *
          (d.alpha4 : ImagQuadField p.D) := rfl
    have hrhs : ((d.beta1 ^ 3 :
        NumberField.RingOfIntegers (ImagQuadField p.D)) : ImagQuadField p.D) =
        (d.beta1 : ImagQuadField p.D) ^ 3 := by
      simp only [pow_succ, pow_zero, one_mul]
      rfl
    rw [hlhs, hrhs]
    have hden_ne :
        ((d.y1 : ImagQuadField p.D) * (d.y3 : ImagQuadField p.D) * (d.y4 : ImagQuadField p.D)) *
        ((d.y1 : ImagQuadField p.D) * (d.y2 : ImagQuadField p.D) * (d.y4 : ImagQuadField p.D)) *
        ((d.y1 : ImagQuadField p.D) * (d.y2 : ImagQuadField p.D) * (d.y3 : ImagQuadField p.D)) ≠
        0 :=
      mul_ne_zero
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hy1_ne hy3_ne) hy4_ne)
          (mul_ne_zero (mul_ne_zero hy1_ne hy2_ne) hy4_ne))
        (mul_ne_zero (mul_ne_zero hy1_ne hy2_ne) hy3_ne)
    apply mul_right_cancel₀ hden_ne
    calc
      (d.alpha2 : ImagQuadField p.D) * (d.alpha3 : ImagQuadField p.D) *
          (d.alpha4 : ImagQuadField p.D) *
          (((d.y1 : ImagQuadField p.D) * (d.y3 : ImagQuadField p.D) * (d.y4 : ImagQuadField p.D)) *
           ((d.y1 : ImagQuadField p.D) * (d.y2 : ImagQuadField p.D) * (d.y4 : ImagQuadField p.D)) *
           ((d.y1 : ImagQuadField p.D) * (d.y2 : ImagQuadField p.D) * (d.y3 : ImagQuadField p.D)))
          = ((d.alpha2 : ImagQuadField p.D) *
              ((d.y1 : ImagQuadField p.D) * (d.y3 : ImagQuadField p.D) *
                (d.y4 : ImagQuadField p.D))) *
            ((d.alpha3 : ImagQuadField p.D) *
              ((d.y1 : ImagQuadField p.D) * (d.y2 : ImagQuadField p.D) *
                (d.y4 : ImagQuadField p.D))) *
            ((d.alpha4 : ImagQuadField p.D) *
              ((d.y1 : ImagQuadField p.D) * (d.y2 : ImagQuadField p.D) *
                (d.y3 : ImagQuadField p.D))) := by ring
      _ = ((d.beta1 : ImagQuadField p.D) * (d.beta3 : ImagQuadField p.D) *
              ImagQuadField.conj (d.beta4 : ImagQuadField p.D)) *
          ((d.beta1 : ImagQuadField p.D) * ImagQuadField.conj (d.beta2 : ImagQuadField p.D) *
              (d.beta4 : ImagQuadField p.D)) *
          ((d.beta1 : ImagQuadField p.D) * (d.beta2 : ImagQuadField p.D) *
              ImagQuadField.conj (d.beta3 : ImagQuadField p.D)) := by
            rw [halpha2_mul, halpha3_mul, halpha4_mul]
      _ = (d.beta1 : ImagQuadField p.D) ^ 3 *
          ((d.beta2 : ImagQuadField p.D) * ImagQuadField.conj (d.beta2 : ImagQuadField p.D)) *
          ((d.beta3 : ImagQuadField p.D) * ImagQuadField.conj (d.beta3 : ImagQuadField p.D)) *
          ((d.beta4 : ImagQuadField p.D) * ImagQuadField.conj (d.beta4 : ImagQuadField p.D)) := by
            ring
      _ = (d.beta1 : ImagQuadField p.D) ^ 3 *
          ((d.y1 : ImagQuadField p.D) * (d.y3 : ImagQuadField p.D) * (d.y4 : ImagQuadField p.D)) *
          ((d.y1 : ImagQuadField p.D) * (d.y2 : ImagQuadField p.D) * (d.y4 : ImagQuadField p.D)) *
          ((d.y1 : ImagQuadField p.D) * (d.y2 : ImagQuadField p.D) * (d.y3 : ImagQuadField p.D)) := by
            rw [hbb2', hbb3', hbb4']
      _ = (d.beta1 : ImagQuadField p.D) ^ 3 *
          (((d.y1 : ImagQuadField p.D) * (d.y3 : ImagQuadField p.D) * (d.y4 : ImagQuadField p.D)) *
           ((d.y1 : ImagQuadField p.D) * (d.y2 : ImagQuadField p.D) * (d.y4 : ImagQuadField p.D)) *
           ((d.y1 : ImagQuadField p.D) * (d.y2 : ImagQuadField p.D) * (d.y3 : ImagQuadField p.D))) := by
            ring
  -- Part (3a)-(3b): Coordinate formulas for 2 y_j r_j and 2 y_j n_j
  have ⟨hr2, hn2⟩ :=
    coords_of_mul_conj_div hy2_ne_nat d.hgamma2_eq d.hbeta1_eq d.halpha2_eq d.hgamma2_def
  have ⟨hr3, hn3⟩ :=
    coords_of_mul_conj_div hy3_ne_nat d.hgamma3_eq d.hbeta1_eq d.halpha3_eq d.hgamma3_def
  have ⟨hr4, hn4⟩ :=
    coords_of_mul_conj_div hy4_ne_nat d.hgamma4_eq d.hbeta1_eq d.halpha4_eq d.hgamma4_def
  -- Part (2c): Norm equations for r_j^2 + D n_j^2
  have hnorm_g2 :
      d.r2 ^ 2 + (p.D : ℤ) * d.n2 ^ 2 = 4 * (d.y2 : ℤ) ^ 2 * (d.y3 : ℤ) * (d.y4 : ℤ) :=
    gamma_norm_of_coords hy2_ne_nat hr2 hn2 hnorm_b1 hnorm_a2
  have hnorm_g3 :
      d.r3 ^ 2 + (p.D : ℤ) * d.n3 ^ 2 = 4 * (d.y3 : ℤ) ^ 2 * (d.y2 : ℤ) * (d.y4 : ℤ) :=
    gamma_norm_of_coords hy3_ne_nat hr3 hn3 (by linear_combination hnorm_b1) hnorm_a3
  have hnorm_g4 :
      d.r4 ^ 2 + (p.D : ℤ) * d.n4 ^ 2 = 4 * (d.y4 : ℤ) ^ 2 * (d.y2 : ℤ) * (d.y3 : ℤ) :=
    gamma_norm_of_coords hy4_ne_nat hr4 hn4 (by linear_combination hnorm_b1) hnorm_a4
  -- Part (4): Cross-element formulas for gamma_2, gamma_3, gamma_4
  have hy234_ne : (d.y2 : ImagQuadField p.D) * (d.y3 : ImagQuadField p.D) *
      (d.y4 : ImagQuadField p.D) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hy2_ne hy3_ne) hy4_ne
  have hconj_a2_mul :
      ImagQuadField.conj (d.alpha2 : ImagQuadField p.D) *
        ((d.y1 : ImagQuadField p.D) * (d.y3 : ImagQuadField p.D) * (d.y4 : ImagQuadField p.D)) =
      ImagQuadField.conj (d.beta1 : ImagQuadField p.D) *
        ImagQuadField.conj (d.beta3 : ImagQuadField p.D) * (d.beta4 : ImagQuadField p.D) := by
    have h := congrArg ImagQuadField.conj halpha2_mul
    simpa only [conj_mul, conj_conj, conj_natCast] using h
  have hconj_a3_mul :
      ImagQuadField.conj (d.alpha3 : ImagQuadField p.D) *
        ((d.y1 : ImagQuadField p.D) * (d.y2 : ImagQuadField p.D) * (d.y4 : ImagQuadField p.D)) =
      ImagQuadField.conj (d.beta1 : ImagQuadField p.D) *
        (d.beta2 : ImagQuadField p.D) * ImagQuadField.conj (d.beta4 : ImagQuadField p.D) := by
    have h := congrArg ImagQuadField.conj halpha3_mul
    simpa only [conj_mul, conj_conj, conj_natCast] using h
  have hconj_a4_mul :
      ImagQuadField.conj (d.alpha4 : ImagQuadField p.D) *
        ((d.y1 : ImagQuadField p.D) * (d.y2 : ImagQuadField p.D) * (d.y3 : ImagQuadField p.D)) =
      ImagQuadField.conj (d.beta1 : ImagQuadField p.D) *
        ImagQuadField.conj (d.beta2 : ImagQuadField p.D) * (d.beta3 : ImagQuadField p.D) := by
    have h := congrArg ImagQuadField.conj halpha4_mul
    simpa only [conj_mul, conj_conj, conj_natCast] using h
  have hg2 : (d.gamma2 : ImagQuadField p.D) =
      (ImagQuadField.conj (d.beta3 : ImagQuadField p.D) * (d.beta4 : ImagQuadField p.D)) /
        (d.y1 : ImagQuadField p.D) := by
    apply iq_eq_div_natCast_of_mul_eq hy1_ne_nat
    apply mul_right_cancel₀ hy234_ne
    calc
      (d.gamma2 : ImagQuadField p.D) * (d.y1 : ImagQuadField p.D) *
          ((d.y2 : ImagQuadField p.D) * (d.y3 : ImagQuadField p.D) * (d.y4 : ImagQuadField p.D))
          = ((d.gamma2 : ImagQuadField p.D) * (d.y2 : ImagQuadField p.D)) *
            ((d.y1 : ImagQuadField p.D) * (d.y3 : ImagQuadField p.D) *
              (d.y4 : ImagQuadField p.D)) := by ring
      _ = (d.beta1 : ImagQuadField p.D) *
            (ImagQuadField.conj (d.alpha2 : ImagQuadField p.D) *
              ((d.y1 : ImagQuadField p.D) * (d.y3 : ImagQuadField p.D) *
                (d.y4 : ImagQuadField p.D))) := by
            rw [hgamma2_mul]; ring
      _ = (d.beta1 : ImagQuadField p.D) *
            (ImagQuadField.conj (d.beta1 : ImagQuadField p.D) *
              ImagQuadField.conj (d.beta3 : ImagQuadField p.D) *
              (d.beta4 : ImagQuadField p.D)) := by
            rw [hconj_a2_mul]
      _ = ((d.beta1 : ImagQuadField p.D) * ImagQuadField.conj (d.beta1 : ImagQuadField p.D)) *
            (ImagQuadField.conj (d.beta3 : ImagQuadField p.D) *
              (d.beta4 : ImagQuadField p.D)) := by ring
      _ = (ImagQuadField.conj (d.beta3 : ImagQuadField p.D) * (d.beta4 : ImagQuadField p.D)) *
            ((d.y2 : ImagQuadField p.D) * (d.y3 : ImagQuadField p.D) *
              (d.y4 : ImagQuadField p.D)) := by
            rw [hbb1']; ring
  have hg3 : (d.gamma3 : ImagQuadField p.D) =
      ((d.beta2 : ImagQuadField p.D) * ImagQuadField.conj (d.beta4 : ImagQuadField p.D)) /
        (d.y1 : ImagQuadField p.D) := by
    apply iq_eq_div_natCast_of_mul_eq hy1_ne_nat
    apply mul_right_cancel₀ hy234_ne
    calc
      (d.gamma3 : ImagQuadField p.D) * (d.y1 : ImagQuadField p.D) *
          ((d.y2 : ImagQuadField p.D) * (d.y3 : ImagQuadField p.D) * (d.y4 : ImagQuadField p.D))
          = ((d.gamma3 : ImagQuadField p.D) * (d.y3 : ImagQuadField p.D)) *
            ((d.y1 : ImagQuadField p.D) * (d.y2 : ImagQuadField p.D) *
              (d.y4 : ImagQuadField p.D)) := by ring
      _ = (d.beta1 : ImagQuadField p.D) *
            (ImagQuadField.conj (d.alpha3 : ImagQuadField p.D) *
              ((d.y1 : ImagQuadField p.D) * (d.y2 : ImagQuadField p.D) *
                (d.y4 : ImagQuadField p.D))) := by
            rw [hgamma3_mul]; ring
      _ = (d.beta1 : ImagQuadField p.D) *
            (ImagQuadField.conj (d.beta1 : ImagQuadField p.D) *
              (d.beta2 : ImagQuadField p.D) *
              ImagQuadField.conj (d.beta4 : ImagQuadField p.D)) := by
            rw [hconj_a3_mul]
      _ = ((d.beta1 : ImagQuadField p.D) * ImagQuadField.conj (d.beta1 : ImagQuadField p.D)) *
            ((d.beta2 : ImagQuadField p.D) *
              ImagQuadField.conj (d.beta4 : ImagQuadField p.D)) := by ring
      _ = ((d.beta2 : ImagQuadField p.D) * ImagQuadField.conj (d.beta4 : ImagQuadField p.D)) *
            ((d.y2 : ImagQuadField p.D) * (d.y3 : ImagQuadField p.D) *
              (d.y4 : ImagQuadField p.D)) := by
            rw [hbb1']; ring
  have hg4 : (d.gamma4 : ImagQuadField p.D) =
      (ImagQuadField.conj (d.beta2 : ImagQuadField p.D) * (d.beta3 : ImagQuadField p.D)) /
        (d.y1 : ImagQuadField p.D) := by
    apply iq_eq_div_natCast_of_mul_eq hy1_ne_nat
    apply mul_right_cancel₀ hy234_ne
    calc
      (d.gamma4 : ImagQuadField p.D) * (d.y1 : ImagQuadField p.D) *
          ((d.y2 : ImagQuadField p.D) * (d.y3 : ImagQuadField p.D) * (d.y4 : ImagQuadField p.D))
          = ((d.gamma4 : ImagQuadField p.D) * (d.y4 : ImagQuadField p.D)) *
            ((d.y1 : ImagQuadField p.D) * (d.y2 : ImagQuadField p.D) *
              (d.y3 : ImagQuadField p.D)) := by ring
      _ = (d.beta1 : ImagQuadField p.D) *
            (ImagQuadField.conj (d.alpha4 : ImagQuadField p.D) *
              ((d.y1 : ImagQuadField p.D) * (d.y2 : ImagQuadField p.D) *
                (d.y3 : ImagQuadField p.D))) := by
            rw [hgamma4_mul]; ring
      _ = (d.beta1 : ImagQuadField p.D) *
            (ImagQuadField.conj (d.beta1 : ImagQuadField p.D) *
              ImagQuadField.conj (d.beta2 : ImagQuadField p.D) *
              (d.beta3 : ImagQuadField p.D)) := by
            rw [hconj_a4_mul]
      _ = ((d.beta1 : ImagQuadField p.D) * ImagQuadField.conj (d.beta1 : ImagQuadField p.D)) *
            (ImagQuadField.conj (d.beta2 : ImagQuadField p.D) *
              (d.beta3 : ImagQuadField p.D)) := by ring
      _ = (ImagQuadField.conj (d.beta2 : ImagQuadField p.D) * (d.beta3 : ImagQuadField p.D)) *
            ((d.y2 : ImagQuadField p.D) * (d.y3 : ImagQuadField p.D) *
              (d.y4 : ImagQuadField p.D)) := by
            rw [hbb1']; ring
  -- Part (3c): Determinant formulas for 2 y_1 n_j
  have hyn2 : 2 * (d.y1 : ℤ) * d.n2 = d.u3 * d.v4 - d.u4 * d.v3 := by
    have hg2' : (d.gamma2 : ImagQuadField p.D) =
        ((d.beta4 : ImagQuadField p.D) * ImagQuadField.conj (d.beta3 : ImagQuadField p.D)) /
          (d.y1 : ImagQuadField p.D) := by
      rw [hg2, mul_comm (ImagQuadField.conj (d.beta3 : ImagQuadField p.D))]
    have h := (coords_of_mul_conj_div hy1_ne_nat d.hgamma2_eq d.hbeta4_eq d.hbeta3_eq hg2').2
    linear_combination h
  have hyn3 : 2 * (d.y1 : ℤ) * d.n3 = d.u4 * d.v2 - d.u2 * d.v4 := by
    have h := (coords_of_mul_conj_div hy1_ne_nat d.hgamma3_eq d.hbeta2_eq d.hbeta4_eq hg3).2
    linear_combination h
  have hyn4 : 2 * (d.y1 : ℤ) * d.n4 = d.u2 * d.v3 - d.u3 * d.v2 := by
    have hg4' : (d.gamma4 : ImagQuadField p.D) =
        ((d.beta3 : ImagQuadField p.D) * ImagQuadField.conj (d.beta2 : ImagQuadField p.D)) /
          (d.y1 : ImagQuadField p.D) := by
      rw [hg4, mul_comm (ImagQuadField.conj (d.beta2 : ImagQuadField p.D))]
    have h := (coords_of_mul_conj_div hy1_ne_nat d.hgamma4_eq d.hbeta3_eq d.hbeta2_eq hg4').2
    linear_combination h
  exact ⟨hsyz,
    ⟨⟨hnorm_b1, hnorm_b2, hnorm_b3, hnorm_b4⟩,
     ⟨hnorm_a2, hnorm_a3, hnorm_a4⟩,
     ⟨hnorm_g2, hnorm_g3, hnorm_g4⟩⟩,
    ⟨⟨hr2, hr3, hr4⟩,
     ⟨hn2, hn3, hn4⟩,
     ⟨hyn2, hyn3, hyn4⟩⟩,
    ⟨hg2, hg3, hg4⟩⟩

end Cl3SecondMoment
end
