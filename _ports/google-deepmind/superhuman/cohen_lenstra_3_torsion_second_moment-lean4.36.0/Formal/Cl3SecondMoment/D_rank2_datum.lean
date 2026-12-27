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
import Formal.Cl3SecondMoment.D_cl_torsion
import Formal.Cl3SecondMoment.D_ideal_prim_conj
import Formal.Cl3SecondMoment.D_minkowski_red_ideal
import Formal.Cl3SecondMoment.D_rank2_pair

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

/-- Every nonzero integral ideal of `𝓞_{K_{-D}}` lies in `nonZeroDivisors (Ideal 𝓞_{K_{-D}})`,
so it can be passed to `ClassGroup.mk0`. -/
theorem ideal_mem_nonZeroDivisors_of_ne_bot {D : ℕ} [Fact (IsNegFundDisc D)]
    {a : Ideal (NumberField.RingOfIntegers (ImagQuadField D))} (ha : a ≠ ⊥) :
    a ∈ nonZeroDivisors (Ideal (NumberField.RingOfIntegers (ImagQuadField D))) := by
  have hnz : ∀ {I : Ideal (NumberField.RingOfIntegers (ImagQuadField D))},
      I ≠ ⊥ → ∃ x ∈ I, x ≠ 0 := by
    intro I hI
    by_contra h
    apply hI
    ext x
    simp only [Submodule.mem_bot]
    exact ⟨fun hx => Classical.byContradiction fun hx0 => h ⟨x, hx, hx0⟩,
           fun hx0 => hx0 ▸ I.zero_mem⟩
  have : NoZeroDivisors (Ideal (NumberField.RingOfIntegers (ImagQuadField D))) := by
    refine ⟨fun {I J} hIJ => ?_⟩
    rw [Submodule.zero_eq_bot] at hIJ ⊢
    by_contra h
    rcases hnz (fun h0 => h (Or.inl h0)) with ⟨x, hxI, hx0⟩
    rcases hnz (fun h0 => h (Or.inr h0)) with ⟨y, hyJ, hy0⟩
    have hxy : x * y ∈ I * J := Ideal.mul_mem_mul hxI hyJ
    rw [hIJ, Submodule.mem_bot] at hxy
    exact (_root_.mul_eq_zero.mp hxy).elim hx0 hy0
  exact mem_nonZeroDivisors_of_ne_zero (by rwa [Submodule.zero_eq_bot])

/-- A rank-2 3-torsion datum attached to a rank-2 3-torsion pair `p = (D, H)` (Definition 3.1):
(i) generators `c₁, c₂ ∈ H` with `H = ⟨c₁, c₂⟩` and Minkowski-reduced primitive integral ideals
`𝔞₁ ∈ c₁`, `𝔞₂ ∈ c₂`, `𝔞₃ ∈ c₁ c₂`, `𝔞₄ ∈ c₁⁻¹ c₂` with norms `yᵣ = N(𝔞ᵣ)` satisfying `1 < yᵣ`,
`3 yᵣ² ≤ D` (equivalently `yᵣ² ≤ D / 3`), and `y₂, y₃, y₄ ≤ y₁`;
(ii) integral generators `βᵣ = (uᵣ + vᵣ √(-D)) / 2 ∈ 𝓞_{K_{-D}}` of
`(β₁) = 𝔞₂ 𝔞₃ 𝔞₄`, `(β₂) = 𝔞̄₁ 𝔞̄₃ 𝔞₄`, `(β₃) = 𝔞̄₁ 𝔞₂ 𝔞̄₄`, `(β₄) = 𝔞̄₁ 𝔞̄₂ 𝔞₃`,
with `v₁ > 0` or (`v₁ = 0` and `u₁ > 0`);
(iii) integral cube generators `α₂ = β₁ β₃ β̄₄ / (y₁ y₃ y₄)`, `α₃ = β₁ β̄₂ β₄ / (y₁ y₂ y₄)`,
`α₄ = β₁ β₂ β̄₃ / (y₁ y₂ y₃)` written `αⱼ = (wⱼ + qⱼ √(-D)) / 2 ∈ 𝓞_{K_{-D}}` with `(αⱼ) = 𝔞ⱼ³`;
(iv) integral cross-elements `γⱼ = β₁ ᾱⱼ / yⱼ = (rⱼ + nⱼ √(-D)) / 2 ∈ 𝓞_{K_{-D}}`
for `j = 2, 3, 4`. -/
structure Rank2Datum (p : Rank2Pair) where
  /-- First generator `c₁ ∈ H`. -/
  c1 : ClassGroup (NumberField.RingOfIntegers (ImagQuadField p.D))
  /-- Second generator `c₂ ∈ H`. -/
  c2 : ClassGroup (NumberField.RingOfIntegers (ImagQuadField p.D))
  /-- Membership `c₁ ∈ H`. -/
  hc1 : c1 ∈ p.H
  /-- Membership `c₂ ∈ H`. -/
  hc2 : c2 ∈ p.H
  /-- Generation `H = ⟨c₁, c₂⟩`. -/
  hH_gen : p.H = Subgroup.closure
    ({c1, c2} : Set (ClassGroup (NumberField.RingOfIntegers (ImagQuadField p.D))))
  /-- Minkowski-reduced primitive integral ideal `𝔞₁ ∈ c₁`. -/
  a1 : Ideal (NumberField.RingOfIntegers (ImagQuadField p.D))
  /-- Minkowski-reduced primitive integral ideal `𝔞₂ ∈ c₂`. -/
  a2 : Ideal (NumberField.RingOfIntegers (ImagQuadField p.D))
  /-- Minkowski-reduced primitive integral ideal `𝔞₃ ∈ c₁ c₂`. -/
  a3 : Ideal (NumberField.RingOfIntegers (ImagQuadField p.D))
  /-- Minkowski-reduced primitive integral ideal `𝔞₄ ∈ c₁⁻¹ c₂`. -/
  a4 : Ideal (NumberField.RingOfIntegers (ImagQuadField p.D))
  /-- `𝔞₁` is Minkowski-reduced. -/
  ha1_red : IsMinkowskiReducedIdeal a1
  /-- `𝔞₂` is Minkowski-reduced. -/
  ha2_red : IsMinkowskiReducedIdeal a2
  /-- `𝔞₃` is Minkowski-reduced. -/
  ha3_red : IsMinkowskiReducedIdeal a3
  /-- `𝔞₄` is Minkowski-reduced. -/
  ha4_red : IsMinkowskiReducedIdeal a4
  /-- `𝔞₁` is primitive. -/
  ha1_prim : IsPrimitiveIdeal a1
  /-- `𝔞₂` is primitive. -/
  ha2_prim : IsPrimitiveIdeal a2
  /-- `𝔞₃` is primitive. -/
  ha3_prim : IsPrimitiveIdeal a3
  /-- `𝔞₄` is primitive. -/
  ha4_prim : IsPrimitiveIdeal a4
  /-- Ideal class `[𝔞₁] = c₁`. -/
  ha1_class : ClassGroup.mk0 ⟨a1, ideal_mem_nonZeroDivisors_of_ne_bot ha1_prim.1⟩ = c1
  /-- Ideal class `[𝔞₂] = c₂`. -/
  ha2_class : ClassGroup.mk0 ⟨a2, ideal_mem_nonZeroDivisors_of_ne_bot ha2_prim.1⟩ = c2
  /-- Ideal class `[𝔞₃] = c₁ c₂`. -/
  ha3_class : ClassGroup.mk0 ⟨a3, ideal_mem_nonZeroDivisors_of_ne_bot ha3_prim.1⟩ = c1 * c2
  /-- Ideal class `[𝔞₄] = c₁⁻¹ c₂`. -/
  ha4_class : ClassGroup.mk0 ⟨a4, ideal_mem_nonZeroDivisors_of_ne_bot ha4_prim.1⟩ = c1⁻¹ * c2
  /-- Norm `y₁ = N(𝔞₁)`. -/
  y1 : ℕ
  /-- Norm `y₂ = N(𝔞₂)`. -/
  y2 : ℕ
  /-- Norm `y₃ = N(𝔞₃)`. -/
  y3 : ℕ
  /-- Norm `y₄ = N(𝔞₄)`. -/
  y4 : ℕ
  /-- Definition `y₁ = N(𝔞₁)`. -/
  hy1_def : y1 = idealNorm a1
  /-- Definition `y₂ = N(𝔞₂)`. -/
  hy2_def : y2 = idealNorm a2
  /-- Definition `y₃ = N(𝔞₃)`. -/
  hy3_def : y3 = idealNorm a3
  /-- Definition `y₄ = N(𝔞₄)`. -/
  hy4_def : y4 = idealNorm a4
  /-- Strict lower bound `1 < y₁`. -/
  hy1_gt : 1 < y1
  /-- Strict lower bound `1 < y₂`. -/
  hy2_gt : 1 < y2
  /-- Strict lower bound `1 < y₃`. -/
  hy3_gt : 1 < y3
  /-- Strict lower bound `1 < y₄`. -/
  hy4_gt : 1 < y4
  /-- Minkowski bound `y₁² ≤ D / 3`, written `3 y₁² ≤ D`. -/
  hy1_sq : 3 * y1 ^ 2 ≤ p.D
  /-- Minkowski bound `y₂² ≤ D / 3`, written `3 y₂² ≤ D`. -/
  hy2_sq : 3 * y2 ^ 2 ≤ p.D
  /-- Minkowski bound `y₃² ≤ D / 3`, written `3 y₃² ≤ D`. -/
  hy3_sq : 3 * y3 ^ 2 ≤ p.D
  /-- Minkowski bound `y₄² ≤ D / 3`, written `3 y₄² ≤ D`. -/
  hy4_sq : 3 * y4 ^ 2 ≤ p.D
  /-- Maximality `y₂ ≤ y₁`. -/
  hy2_le_y1 : y2 ≤ y1
  /-- Maximality `y₃ ≤ y₁`. -/
  hy3_le_y1 : y3 ≤ y1
  /-- Maximality `y₄ ≤ y₁`. -/
  hy4_le_y1 : y4 ≤ y1
  /-- Generator `β₁ ∈ 𝓞_{K_{-D}}` of `𝔞₂ 𝔞₃ 𝔞₄`. -/
  beta1 : NumberField.RingOfIntegers (ImagQuadField p.D)
  /-- Generator `β₂ ∈ 𝓞_{K_{-D}}` of `𝔞̄₁ 𝔞̄₃ 𝔞₄`. -/
  beta2 : NumberField.RingOfIntegers (ImagQuadField p.D)
  /-- Generator `β₃ ∈ 𝓞_{K_{-D}}` of `𝔞̄₁ 𝔞₂ 𝔞̄₄`. -/
  beta3 : NumberField.RingOfIntegers (ImagQuadField p.D)
  /-- Generator `β₄ ∈ 𝓞_{K_{-D}}` of `𝔞̄₁ 𝔞̄₂ 𝔞₃`. -/
  beta4 : NumberField.RingOfIntegers (ImagQuadField p.D)
  /-- Integer coordinate `u₁` of `β₁ = (u₁ + v₁ √(-D)) / 2`. -/
  u1 : ℤ
  /-- Integer coordinate `u₂` of `β₂ = (u₂ + v₂ √(-D)) / 2`. -/
  u2 : ℤ
  /-- Integer coordinate `u₃` of `β₃ = (u₃ + v₃ √(-D)) / 2`. -/
  u3 : ℤ
  /-- Integer coordinate `u₄` of `β₄ = (u₄ + v₄ √(-D)) / 2`. -/
  u4 : ℤ
  /-- Integer coordinate `v₁` of `β₁ = (u₁ + v₁ √(-D)) / 2`. -/
  v1 : ℤ
  /-- Integer coordinate `v₂` of `β₂ = (u₂ + v₂ √(-D)) / 2`. -/
  v2 : ℤ
  /-- Integer coordinate `v₃` of `β₃ = (u₃ + v₃ √(-D)) / 2`. -/
  v3 : ℤ
  /-- Integer coordinate `v₄` of `β₄ = (u₄ + v₄ √(-D)) / 2`. -/
  v4 : ℤ
  /-- Coordinate representation `β₁ = (u₁ + v₁ √(-D)) / 2`. -/
  hbeta1_eq : (beta1 : ImagQuadField p.D) = ImagQuadField.mkHalf p.D (u1 : ℚ) (v1 : ℚ)
  /-- Coordinate representation `β₂ = (u₂ + v₂ √(-D)) / 2`. -/
  hbeta2_eq : (beta2 : ImagQuadField p.D) = ImagQuadField.mkHalf p.D (u2 : ℚ) (v2 : ℚ)
  /-- Coordinate representation `β₃ = (u₃ + v₃ √(-D)) / 2`. -/
  hbeta3_eq : (beta3 : ImagQuadField p.D) = ImagQuadField.mkHalf p.D (u3 : ℚ) (v3 : ℚ)
  /-- Coordinate representation `β₄ = (u₄ + v₄ √(-D)) / 2`. -/
  hbeta4_eq : (beta4 : ImagQuadField p.D) = ImagQuadField.mkHalf p.D (u4 : ℚ) (v4 : ℚ)
  /-- Principal ideal relation `(β₁) = 𝔞₂ 𝔞₃ 𝔞₄`. -/
  hbeta1_span : Ideal.span {beta1} = a2 * a3 * a4
  /-- Principal ideal relation `(β₂) = 𝔞̄₁ 𝔞̄₃ 𝔞₄`. -/
  hbeta2_span : Ideal.span {beta2} = conjIdeal a1 * conjIdeal a3 * a4
  /-- Principal ideal relation `(β₃) = 𝔞̄₁ 𝔞₂ 𝔞̄₄`. -/
  hbeta3_span : Ideal.span {beta3} = conjIdeal a1 * a2 * conjIdeal a4
  /-- Principal ideal relation `(β₄) = 𝔞̄₁ 𝔞̄₂ 𝔞₃`. -/
  hbeta4_span : Ideal.span {beta4} = conjIdeal a1 * conjIdeal a2 * a3
  /-- Sign normalization of `β₁`: either `v₁ > 0`, or (`v₁ = 0` and `u₁ > 0`). -/
  hbeta1_sign : 0 < v1 ∨ (v1 = 0 ∧ 0 < u1)
  /-- Cube generator `α₂ ∈ 𝓞_{K_{-D}}`. -/
  alpha2 : NumberField.RingOfIntegers (ImagQuadField p.D)
  /-- Cube generator `α₃ ∈ 𝓞_{K_{-D}}`. -/
  alpha3 : NumberField.RingOfIntegers (ImagQuadField p.D)
  /-- Cube generator `α₄ ∈ 𝓞_{K_{-D}}`. -/
  alpha4 : NumberField.RingOfIntegers (ImagQuadField p.D)
  /-- Formula `α₂ = β₁ β₃ β̄₄ / (y₁ y₃ y₄)`. -/
  halpha2_def : (alpha2 : ImagQuadField p.D) =
    ((beta1 : ImagQuadField p.D) * (beta3 : ImagQuadField p.D) *
      ImagQuadField.conj (beta4 : ImagQuadField p.D)) /
    ((y1 : ImagQuadField p.D) * (y3 : ImagQuadField p.D) * (y4 : ImagQuadField p.D))
  /-- Formula `α₃ = β₁ β̄₂ β₄ / (y₁ y₂ y₄)`. -/
  halpha3_def : (alpha3 : ImagQuadField p.D) =
    ((beta1 : ImagQuadField p.D) * ImagQuadField.conj (beta2 : ImagQuadField p.D) *
      (beta4 : ImagQuadField p.D)) /
    ((y1 : ImagQuadField p.D) * (y2 : ImagQuadField p.D) * (y4 : ImagQuadField p.D))
  /-- Formula `α₄ = β₁ β₂ β̄₃ / (y₁ y₂ y₃)`. -/
  halpha4_def : (alpha4 : ImagQuadField p.D) =
    ((beta1 : ImagQuadField p.D) * (beta2 : ImagQuadField p.D) *
      ImagQuadField.conj (beta3 : ImagQuadField p.D)) /
    ((y1 : ImagQuadField p.D) * (y2 : ImagQuadField p.D) * (y3 : ImagQuadField p.D))
  /-- Integer coordinate `w₂` of `α₂ = (w₂ + q₂ √(-D)) / 2`. -/
  w2 : ℤ
  /-- Integer coordinate `w₃` of `α₃ = (w₃ + q₃ √(-D)) / 2`. -/
  w3 : ℤ
  /-- Integer coordinate `w₄` of `α₄ = (w₄ + q₄ √(-D)) / 2`. -/
  w4 : ℤ
  /-- Integer coordinate `q₂` of `α₂ = (w₂ + q₂ √(-D)) / 2`. -/
  q2 : ℤ
  /-- Integer coordinate `q₃` of `α₃ = (w₃ + q₃ √(-D)) / 2`. -/
  q3 : ℤ
  /-- Integer coordinate `q₄` of `α₄ = (w₄ + q₄ √(-D)) / 2`. -/
  q4 : ℤ
  /-- Coordinate representation `α₂ = (w₂ + q₂ √(-D)) / 2`. -/
  halpha2_eq : (alpha2 : ImagQuadField p.D) = ImagQuadField.mkHalf p.D (w2 : ℚ) (q2 : ℚ)
  /-- Coordinate representation `α₃ = (w₃ + q₃ √(-D)) / 2`. -/
  halpha3_eq : (alpha3 : ImagQuadField p.D) = ImagQuadField.mkHalf p.D (w3 : ℚ) (q3 : ℚ)
  /-- Coordinate representation `α₄ = (w₄ + q₄ √(-D)) / 2`. -/
  halpha4_eq : (alpha4 : ImagQuadField p.D) = ImagQuadField.mkHalf p.D (w4 : ℚ) (q4 : ℚ)
  /-- Principal ideal relation `(α₂) = 𝔞₂³`. -/
  halpha2_span : Ideal.span {alpha2} = a2 ^ 3
  /-- Principal ideal relation `(α₃) = 𝔞₃³`. -/
  halpha3_span : Ideal.span {alpha3} = a3 ^ 3
  /-- Principal ideal relation `(α₄) = 𝔞₄³`. -/
  halpha4_span : Ideal.span {alpha4} = a4 ^ 3
  /-- Cross-element `γ₂ ∈ 𝓞_{K_{-D}}`. -/
  gamma2 : NumberField.RingOfIntegers (ImagQuadField p.D)
  /-- Cross-element `γ₃ ∈ 𝓞_{K_{-D}}`. -/
  gamma3 : NumberField.RingOfIntegers (ImagQuadField p.D)
  /-- Cross-element `γ₄ ∈ 𝓞_{K_{-D}}`. -/
  gamma4 : NumberField.RingOfIntegers (ImagQuadField p.D)
  /-- Formula `γ₂ = β₁ ᾱ₂ / y₂`. -/
  hgamma2_def : (gamma2 : ImagQuadField p.D) =
    ((beta1 : ImagQuadField p.D) * ImagQuadField.conj (alpha2 : ImagQuadField p.D)) /
    (y2 : ImagQuadField p.D)
  /-- Formula `γ₃ = β₁ ᾱ₃ / y₃`. -/
  hgamma3_def : (gamma3 : ImagQuadField p.D) =
    ((beta1 : ImagQuadField p.D) * ImagQuadField.conj (alpha3 : ImagQuadField p.D)) /
    (y3 : ImagQuadField p.D)
  /-- Formula `γ₄ = β₁ ᾱ₄ / y₄`. -/
  hgamma4_def : (gamma4 : ImagQuadField p.D) =
    ((beta1 : ImagQuadField p.D) * ImagQuadField.conj (alpha4 : ImagQuadField p.D)) /
    (y4 : ImagQuadField p.D)
  /-- Integer coordinate `r₂` of `γ₂ = (r₂ + n₂ √(-D)) / 2`. -/
  r2 : ℤ
  /-- Integer coordinate `r₃` of `γ₃ = (r₃ + n₃ √(-D)) / 2`. -/
  r3 : ℤ
  /-- Integer coordinate `r₄` of `γ₄ = (r₄ + n₄ √(-D)) / 2`. -/
  r4 : ℤ
  /-- Integer coordinate `n₂` of `γ₂ = (r₂ + n₂ √(-D)) / 2`. -/
  n2 : ℤ
  /-- Integer coordinate `n₃` of `γ₃ = (r₃ + n₃ √(-D)) / 2`. -/
  n3 : ℤ
  /-- Integer coordinate `n₄` of `γ₄ = (r₄ + n₄ √(-D)) / 2`. -/
  n4 : ℤ
  /-- Coordinate representation `γ₂ = (r₂ + n₂ √(-D)) / 2`. -/
  hgamma2_eq : (gamma2 : ImagQuadField p.D) = ImagQuadField.mkHalf p.D (r2 : ℚ) (n2 : ℚ)
  /-- Coordinate representation `γ₃ = (r₃ + n₃ √(-D)) / 2`. -/
  hgamma3_eq : (gamma3 : ImagQuadField p.D) = ImagQuadField.mkHalf p.D (r3 : ℚ) (n3 : ℚ)
  /-- Coordinate representation `γ₄ = (r₄ + n₄ √(-D)) / 2`. -/
  hgamma4_eq : (gamma4 : ImagQuadField p.D) = ImagQuadField.mkHalf p.D (r4 : ℚ) (n4 : ℚ)

/-- The vector `n := (n₂, n₃, n₄) ∈ ℤ³` attached to a rank-2 3-torsion datum. -/
def Rank2Datum.nVec {p : Rank2Pair} (d : Rank2Datum p) : ℤ × ℤ × ℤ :=
  (d.n2, d.n3, d.n4)

/-- The invariant `M₁ := q₂ q₃ q₄ - v₁³` attached to a rank-2 3-torsion datum. -/
def Rank2Datum.M1 {p : Rank2Pair} (d : Rank2Datum p) : ℤ :=
  d.q2 * d.q3 * d.q4 - d.v1 ^ 3

/-- A rank-2 3-torsion datum is non-degenerate if `v₁ ≥ 1`, `M₁ ≠ 0`, and `n₂ n₃ n₄ ≠ 0`. -/
def Rank2Datum.IsNondeg {p : Rank2Pair} (d : Rank2Datum p) : Prop :=
  1 ≤ d.v1 ∧ d.M1 ≠ 0 ∧ d.n2 * d.n3 * d.n4 ≠ 0

/-- Unfolding characterization of `Rank2Datum.IsNondeg`. -/
theorem Rank2Datum.isNondeg_iff {p : Rank2Pair} (d : Rank2Datum p) :
    d.IsNondeg ↔
      1 ≤ d.v1 ∧ d.q2 * d.q3 * d.q4 - d.v1 ^ 3 ≠ 0 ∧ d.n2 * d.n3 * d.n4 ≠ 0 :=
  Iff.rfl

/-- The 7-tuple `(v₁, q₂, q₃, q₄, n₂, n₃, n₄) ∈ ℤ⁷` attached to a rank-2 3-torsion datum. -/
def Rank2Datum.sevenTuple {p : Rank2Pair} (d : Rank2Datum p) :
    ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ :=
  (d.v1, d.q2, d.q3, d.q4, d.n2, d.n3, d.n4)

/-- Maximality of `y₁` written in the form `y₁ = max(y₁, y₂, y₃, y₄)`. -/
theorem Rank2Datum.y1_eq_max {p : Rank2Pair} (d : Rank2Datum p) :
    d.y1 = max (max d.y1 d.y2) (max d.y3 d.y4) := by
  rw [_root_.max_eq_left d.hy2_le_y1, _root_.max_eq_left (_root_.max_le d.hy3_le_y1 d.hy4_le_y1)]

/-- `Fin 3`-indexed accessor for `(𝔞₂, 𝔞₃, 𝔞₄)` (`0 ↦ 𝔞₂`, `1 ↦ 𝔞₃`, `2 ↦ 𝔞₄`). -/
def Rank2Datum.aF {p : Rank2Pair} (d : Rank2Datum p) (i : Fin 3) :
    Ideal (NumberField.RingOfIntegers (ImagQuadField p.D)) :=
  match i.val with
  | 0 => d.a2
  | 1 => d.a3
  | _ => d.a4

/-- `Fin 3`-indexed accessor for `(y₂, y₃, y₄)` (`0 ↦ y₂`, `1 ↦ y₃`, `2 ↦ y₄`). -/
def Rank2Datum.yF {p : Rank2Pair} (d : Rank2Datum p) (i : Fin 3) : ℕ :=
  match i.val with
  | 0 => d.y2
  | 1 => d.y3
  | _ => d.y4

/-- `Fin 3`-indexed accessor for `(q₂, q₃, q₄)` (`0 ↦ q₂`, `1 ↦ q₃`, `2 ↦ q₄`). -/
def Rank2Datum.qF {p : Rank2Pair} (d : Rank2Datum p) (i : Fin 3) : ℤ :=
  match i.val with
  | 0 => d.q2
  | 1 => d.q3
  | _ => d.q4

/-- `Fin 3`-indexed accessor for `(w₂, w₃, w₄)` (`0 ↦ w₂`, `1 ↦ w₃`, `2 ↦ w₄`). -/
def Rank2Datum.wF {p : Rank2Pair} (d : Rank2Datum p) (i : Fin 3) : ℤ :=
  match i.val with
  | 0 => d.w2
  | 1 => d.w3
  | _ => d.w4

/-- `Fin 3`-indexed accessor for `(n₂, n₃, n₄)` (`0 ↦ n₂`, `1 ↦ n₃`, `2 ↦ n₄`). -/
def Rank2Datum.nF {p : Rank2Pair} (d : Rank2Datum p) (i : Fin 3) : ℤ :=
  match i.val with
  | 0 => d.n2
  | 1 => d.n3
  | _ => d.n4

/-- `Fin 3`-indexed accessor for `(r₂, r₃, r₄)` (`0 ↦ r₂`, `1 ↦ r₃`, `2 ↦ r₄`). -/
def Rank2Datum.rF {p : Rank2Pair} (d : Rank2Datum p) (i : Fin 3) : ℤ :=
  match i.val with
  | 0 => d.r2
  | 1 => d.r3
  | _ => d.r4

/-- `Fin 3`-indexed accessor for `(α₂, α₃, α₄)` (`0 ↦ α₂`, `1 ↦ α₃`, `2 ↦ α₄`). -/
def Rank2Datum.alphaF {p : Rank2Pair} (d : Rank2Datum p) (i : Fin 3) :
    NumberField.RingOfIntegers (ImagQuadField p.D) :=
  match i.val with
  | 0 => d.alpha2
  | 1 => d.alpha3
  | _ => d.alpha4

/-- `Fin 3`-indexed accessor for `(γ₂, γ₃, γ₄)` (`0 ↦ γ₂`, `1 ↦ γ₃`, `2 ↦ γ₄`). -/
def Rank2Datum.gammaF {p : Rank2Pair} (d : Rank2Datum p) (i : Fin 3) :
    NumberField.RingOfIntegers (ImagQuadField p.D) :=
  match i.val with
  | 0 => d.gamma2
  | 1 => d.gamma3
  | _ => d.gamma4

@[simp] theorem Rank2Datum.aF_zero {p : Rank2Pair} (d : Rank2Datum p) : d.aF 0 = d.a2 := rfl
@[simp] theorem Rank2Datum.aF_one {p : Rank2Pair} (d : Rank2Datum p) : d.aF 1 = d.a3 := rfl
@[simp] theorem Rank2Datum.aF_two {p : Rank2Pair} (d : Rank2Datum p) : d.aF 2 = d.a4 := rfl

@[simp] theorem Rank2Datum.yF_zero {p : Rank2Pair} (d : Rank2Datum p) : d.yF 0 = d.y2 := rfl
@[simp] theorem Rank2Datum.yF_one {p : Rank2Pair} (d : Rank2Datum p) : d.yF 1 = d.y3 := rfl
@[simp] theorem Rank2Datum.yF_two {p : Rank2Pair} (d : Rank2Datum p) : d.yF 2 = d.y4 := rfl

@[simp] theorem Rank2Datum.qF_zero {p : Rank2Pair} (d : Rank2Datum p) : d.qF 0 = d.q2 := rfl
@[simp] theorem Rank2Datum.qF_one {p : Rank2Pair} (d : Rank2Datum p) : d.qF 1 = d.q3 := rfl
@[simp] theorem Rank2Datum.qF_two {p : Rank2Pair} (d : Rank2Datum p) : d.qF 2 = d.q4 := rfl

@[simp] theorem Rank2Datum.wF_zero {p : Rank2Pair} (d : Rank2Datum p) : d.wF 0 = d.w2 := rfl
@[simp] theorem Rank2Datum.wF_one {p : Rank2Pair} (d : Rank2Datum p) : d.wF 1 = d.w3 := rfl
@[simp] theorem Rank2Datum.wF_two {p : Rank2Pair} (d : Rank2Datum p) : d.wF 2 = d.w4 := rfl

@[simp] theorem Rank2Datum.nF_zero {p : Rank2Pair} (d : Rank2Datum p) : d.nF 0 = d.n2 := rfl
@[simp] theorem Rank2Datum.nF_one {p : Rank2Pair} (d : Rank2Datum p) : d.nF 1 = d.n3 := rfl
@[simp] theorem Rank2Datum.nF_two {p : Rank2Pair} (d : Rank2Datum p) : d.nF 2 = d.n4 := rfl

@[simp] theorem Rank2Datum.rF_zero {p : Rank2Pair} (d : Rank2Datum p) : d.rF 0 = d.r2 := rfl
@[simp] theorem Rank2Datum.rF_one {p : Rank2Pair} (d : Rank2Datum p) : d.rF 1 = d.r3 := rfl
@[simp] theorem Rank2Datum.rF_two {p : Rank2Pair} (d : Rank2Datum p) : d.rF 2 = d.r4 := rfl

@[simp] theorem Rank2Datum.alphaF_zero {p : Rank2Pair} (d : Rank2Datum p) :
    d.alphaF 0 = d.alpha2 := rfl
@[simp] theorem Rank2Datum.alphaF_one {p : Rank2Pair} (d : Rank2Datum p) :
    d.alphaF 1 = d.alpha3 := rfl
@[simp] theorem Rank2Datum.alphaF_two {p : Rank2Pair} (d : Rank2Datum p) :
    d.alphaF 2 = d.alpha4 := rfl

@[simp] theorem Rank2Datum.gammaF_zero {p : Rank2Pair} (d : Rank2Datum p) :
    d.gammaF 0 = d.gamma2 := rfl
@[simp] theorem Rank2Datum.gammaF_one {p : Rank2Pair} (d : Rank2Datum p) :
    d.gammaF 1 = d.gamma3 := rfl
@[simp] theorem Rank2Datum.gammaF_two {p : Rank2Pair} (d : Rank2Datum p) :
    d.gammaF 2 = d.gamma4 := rfl

end Cl3SecondMoment
end
