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

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

/-- For a natural number `D` (used when `-D < 0` is a negative fundamental discriminant), the
imaginary quadratic field `K_{-D} := ℚ(√(-D))`, modeled as `QuadraticAlgebra ℚ (-D) 0` (so the
generator `⟨0, 1⟩` satisfies `⟨0, 1⟩^2 = -D`). -/
abbrev ImagQuadField (D : ℕ) :=
  QuadraticAlgebra ℚ (-(D : ℚ)) 0

/-- The distinguished generator `√(-D) = ⟨0, 1⟩` of `K_{-D}`. -/
def ImagQuadField.sqrtNeg (D : ℕ) : ImagQuadField D :=
  ⟨0, 1⟩

/-- Complex conjugation `z ↦ z̄` on `K_{-D}`, sending `√(-D) ↦ -√(-D)` and fixing `ℚ`. -/
def ImagQuadField.conj {D : ℕ} (z : ImagQuadField D) : ImagQuadField D :=
  star z

/-- Normalized imaginary part `im(z) := (z - z̄) / √(-D) = y` for `z = (x + y√(-D)) / 2`
(`x, y ∈ ℚ`). -/
def ImagQuadField.normIm {D : ℕ} (z : ImagQuadField D) : ℚ :=
  2 * z.im

/-- Rational trace-coordinate `x := z + z̄` for `z = (x + y√(-D)) / 2` (`x, y ∈ ℚ`). -/
def ImagQuadField.normRe {D : ℕ} (z : ImagQuadField D) : ℚ :=
  2 * z.re

/-- Field norm `N(z) := z * z̄ = (x² + D y²) / 4` for `z = (x + y√(-D)) / 2` (`x, y ∈ ℚ`). -/
def ImagQuadField.quadNorm {D : ℕ} (z : ImagQuadField D) : ℚ :=
  z.re ^ 2 + (D : ℚ) * z.im ^ 2

/-- Constructor `mkHalf D x y := (x + y√(-D)) / 2` for `x, y ∈ ℚ`. -/
def ImagQuadField.mkHalf (D : ℕ) (x y : ℚ) : ImagQuadField D :=
  ⟨x / 2, y / 2⟩

/-- Complex conjugation sends `√(-D)` to `-√(-D)`. -/
theorem ImagQuadField.conj_sqrtNeg (D : ℕ) :
    ImagQuadField.conj (ImagQuadField.sqrtNeg D) = -ImagQuadField.sqrtNeg D := by
  ext <;> simp [ImagQuadField.conj, ImagQuadField.sqrtNeg]

private lemma imagQuadNatCast_eq {D : ℕ} (n : ℕ) :
    (n : ImagQuadField D) = ⟨(n : ℚ), 0⟩ := by
  induction n with
  | zero => ext <;> simp
  | succ n ih =>
    rw [Nat.cast_succ, Nat.cast_succ, ih]
    ext <;> simp <;> rfl

private lemma imagQuadIntCast_eq {D : ℕ} (n : ℤ) :
    (n : ImagQuadField D) = ⟨(n : ℚ), 0⟩ := by
  cases n with
  | ofNat k =>
    have h : Int.ofNat k = (k : ℤ) := rfl
    rw [h, Int.cast_natCast, Int.cast_natCast]
    exact imagQuadNatCast_eq k
  | negSucc k =>
    have h : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := by omega
    rw [h, Int.cast_neg, Int.cast_neg, Int.cast_natCast, Int.cast_natCast,
      imagQuadNatCast_eq (k + 1)]
    ext <;> simp <;> rfl

private lemma imagQuadMulInvC {D : ℕ} (a b : ℚ) :
    (⟨a, 0⟩ : ImagQuadField D) *
      ⟨(⟨b, 0⟩ : ImagQuadField D).re / ImagQuadField.quadNorm (⟨b, 0⟩ : ImagQuadField D),
       -(⟨b, 0⟩ : ImagQuadField D).im / ImagQuadField.quadNorm (⟨b, 0⟩ : ImagQuadField D)⟩ =
      ⟨a / b, 0⟩ := by
  by_cases hb : b = 0
  · subst hb
    ext <;> simp [ImagQuadField.quadNorm]
  · ext
    · simp [ImagQuadField.quadNorm]
      rw [_root_.sq, ← _root_.div_div, _root_.div_self hb, _root_.one_div, _root_.div_eq_mul_inv]
    · simp [ImagQuadField.quadNorm]

/-- Field structure on `K_{-D}` when `-D` is a negative fundamental discriminant (with `CommRing`,
`ratCast`, `nnratCast`, `qsmul`, and `nnqsmul` definitionally matching `QuadraticAlgebra`). -/
instance ImagQuadField.instField (D : ℕ) [hD : Fact (IsNegFundDisc D)] :
    Field (ImagQuadField D) where
  __ := (inferInstance : CommRing (ImagQuadField D))
  inv z := ⟨z.re / ImagQuadField.quadNorm z, -z.im / ImagQuadField.quadNorm z⟩
  div a b := a * ⟨b.re / ImagQuadField.quadNorm b, -b.im / ImagQuadField.quadNorm b⟩
  div_eq_mul_inv _ _ := rfl
  inv_zero := by
    change (⟨(0 : ImagQuadField D).re / ImagQuadField.quadNorm (0 : ImagQuadField D),
      -(0 : ImagQuadField D).im / ImagQuadField.quadNorm (0 : ImagQuadField D)⟩ :
      ImagQuadField D) = 0
    ext <;> simp [ImagQuadField.quadNorm]
  mul_inv_cancel := by
    intro z hz
    have hDpos : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr hD.out.1
    have hne : ImagQuadField.quadNorm z ≠ 0 := by
      intro h0
      apply hz
      simp only [ImagQuadField.quadNorm] at h0
      have hre2 : 0 ≤ z.re ^ 2 := _root_.sq_nonneg z.re
      have him2 : 0 ≤ (D : ℚ) * z.im ^ 2 := _root_.mul_nonneg hDpos.le (_root_.sq_nonneg z.im)
      have hre0 : z.re ^ 2 = 0 := by linarith
      have him0 : (D : ℚ) * z.im ^ 2 = 0 := by linarith
      have hre : z.re = 0 := _root_.sq_eq_zero_iff.mp hre0
      have him : z.im = 0 :=
        _root_.sq_eq_zero_iff.mp ((_root_.mul_eq_zero.mp him0).resolve_left hDpos.ne')
      ext <;> simp [hre, him]
    change z * ⟨z.re / ImagQuadField.quadNorm z, -z.im / ImagQuadField.quadNorm z⟩ = 1
    ext
    · simp [_root_.div_eq_mul_inv]
      refine Eq.trans ?_ (_root_.div_self hne)
      rw [_root_.div_eq_mul_inv, ImagQuadField.quadNorm]
      ring
    · simp [_root_.div_eq_mul_inv]
      show _ = (0 : ℚ)
      ring
  exists_pair_ne :=
    ⟨0, 1, fun h => _root_.zero_ne_one ((congrArg QuadraticAlgebra.re h) : (0 : ℚ) = 1)⟩
  ratCast q := ⟨q, 0⟩
  ratCast_def := by
    intro q
    change (⟨q, 0⟩ : ImagQuadField D) =
      ((q.num : ℤ) : ImagQuadField D) *
        ⟨((q.den : ℕ) : ImagQuadField D).re /
            ImagQuadField.quadNorm ((q.den : ℕ) : ImagQuadField D),
         -((q.den : ℕ) : ImagQuadField D).im /
            ImagQuadField.quadNorm ((q.den : ℕ) : ImagQuadField D)⟩
    rw [imagQuadIntCast_eq q.num, imagQuadNatCast_eq q.den, imagQuadMulInvC]
    have hq : (Rat.cast q : ℚ) = (q.num : ℚ) / (q.den : ℚ) := Rat.cast_def q
    rw [Rat.cast_id] at hq
    rw [← hq]
  nnratCast q := ⟨(NNRat.cast q : ℚ), 0⟩
  nnratCast_def := by
    intro q
    change (⟨(NNRat.cast q : ℚ), 0⟩ : ImagQuadField D) =
      ((q.num : ℕ) : ImagQuadField D) *
        ⟨((q.den : ℕ) : ImagQuadField D).re /
            ImagQuadField.quadNorm ((q.den : ℕ) : ImagQuadField D),
         -((q.den : ℕ) : ImagQuadField D).im /
            ImagQuadField.quadNorm ((q.den : ℕ) : ImagQuadField D)⟩
    rw [imagQuadNatCast_eq q.num, imagQuadNatCast_eq q.den, imagQuadMulInvC]
    have hq : (NNRat.cast q : ℚ) = (q.num : ℚ) / (q.den : ℚ) := NNRat.cast_def q
    rw [← hq]
  qsmul := (· • ·)
  qsmul_def := by
    intro q z
    change q • z = (⟨q, 0⟩ : ImagQuadField D) * z
    ext <;> simp
  nnqsmul := (· • ·)
  nnqsmul_def := by
    intro q z
    change q • z = (⟨(NNRat.cast q : ℚ), 0⟩ : ImagQuadField D) * z
    ext <;> simp [NNRat.smul_def]

private def imagQuadEquivProd (D : ℕ) : (ℚ × ℚ) ≃ₗ[ℚ] ImagQuadField D where
  toFun p := ⟨p.1, p.2⟩
  invFun z := (z.re, z.im)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

/-- `K_{-D}` is a number field when `-D` is a negative fundamental discriminant. -/
instance ImagQuadField.instNumberField (D : ℕ) [Fact (IsNegFundDisc D)] :
    NumberField (ImagQuadField D) := by
  have : CharZero (ImagQuadField D) := ⟨fun m n h => by
    rw [imagQuadNatCast_eq m, imagQuadNatCast_eq n] at h
    exact Nat.cast_injective (congrArg QuadraticAlgebra.re h)⟩
  have : FiniteDimensional ℚ (ImagQuadField D) :=
    Module.Finite.equiv (imagQuadEquivProd D)
  exact ⟨⟩

/-- `K_{-D}` has degree `2` over `ℚ` when `-D` is a negative fundamental discriminant. -/
theorem ImagQuadField.finrank_eq_two (D : ℕ) [Fact (IsNegFundDisc D)] :
    Module.finrank ℚ (ImagQuadField D) = 2 := by
  rw [← (imagQuadEquivProd D).finrank_eq, Module.finrank_prod, Module.finrank_self ℚ]

end Cl3SecondMoment
end
