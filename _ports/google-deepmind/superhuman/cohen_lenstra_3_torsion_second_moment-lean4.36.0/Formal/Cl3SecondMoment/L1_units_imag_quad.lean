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
import Formal.Cl3SecondMoment.L1_ring_of_integers

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma quadNorm_mul {D : ℕ} (z w : ImagQuadField D) :
    ImagQuadField.quadNorm (z * w) =
      ImagQuadField.quadNorm z * ImagQuadField.quadNorm w := by
  simp only [ImagQuadField.quadNorm, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
  ring

private lemma quadNorm_one (D : ℕ) :
    ImagQuadField.quadNorm (1 : ImagQuadField D) = 1 := by
  change (1 : ℚ) ^ 2 + (D : ℚ) * (0 : ℚ) ^ 2 = 1
  ring

theorem units_eq_pm_one (D : ℕ) [Fact (IsNegFundDisc D)] (hD : 4 < D)
    (u : (NumberField.RingOfIntegers (ImagQuadField D))ˣ) :
    u = 1 ∨ u = -1 := by
  let u0 : NumberField.RingOfIntegers (ImagQuadField D) := u.val
  let v0 : NumberField.RingOfIntegers (ImagQuadField D) := u.inv
  let z : ImagQuadField D := u0.1
  let w : ImagQuadField D := v0.1
  have hz : z ∈ integralClosure ℤ (ImagQuadField D) := u0.2
  have hw : w ∈ integralClosure ℤ (ImagQuadField D) := v0.2
  have hzw : z * w = 1 := congrArg Subtype.val u.val_inv
  have hz_mk : z = ImagQuadField.mkHalf D (2 * z.re) (2 * z.im) := by
    ext
    · change z.re = (2 * z.re) / 2
      ring
    · change z.im = (2 * z.im) / 2
      ring
  have hw_mk : w = ImagQuadField.mkHalf D (2 * w.re) (2 * w.im) := by
    ext
    · change w.re = (2 * w.re) / 2
      ring
    · change w.im = (2 * w.im) / 2
      ring
  have hROI := mem_ringOfIntegers_iff (Fact.out : IsNegFundDisc D)
  rcases hROI.2.1 z (2 * z.re) (2 * z.im) hz_mk hz with ⟨_, _, _, hq_eq, ⟨n, hn⟩, _⟩
  rcases hROI.2.1 w (2 * w.re) (2 * w.im) hw_mk hw with ⟨_, _, _, _, ⟨m, hm⟩, _⟩
  have hnm_rat : (n : ℚ) * (m : ℚ) = 1 := by
    rw [← hn, ← hm, ← quadNorm_mul, hzw, quadNorm_one]
  have hnm : n * m = 1 := by
    have h : ((n * m : ℕ) : ℚ) = ((1 : ℕ) : ℚ) := by
      push_cast
      exact hnm_rat
    exact Nat.cast_injective h
  have hn1 : n = 1 := by
    rcases n with _ | _ | n
    · simp at hnm
    · rfl
    · rcases m with _ | m
      · simp at hnm
      · rw [Nat.add_mul, Nat.add_mul] at hnm
        omega
  have hqz : ImagQuadField.quadNorm z = 1 := by
    rw [hn, hn1]
    norm_num
  have hz_mem : ImagQuadField.mkHalf D (2 * z.re) (2 * z.im) ∈
      integralClosure ℤ (ImagQuadField D) := hz_mk ▸ hz
  rcases (hROI.1 (2 * z.re) (2 * z.im)).mp hz_mem with ⟨a, b, ha_eq, hb_eq, _⟩
  have hq_rat : ((a : ℚ) ^ 2 + (D : ℚ) * (b : ℚ) ^ 2) / 4 = 1 := by
    rw [← ha_eq, ← hb_eq, ← hq_eq, hqz]
  have hq_rat4 : (a : ℚ) ^ 2 + (D : ℚ) * (b : ℚ) ^ 2 = 4 := by linarith
  have hq_int : a ^ 2 + (D : ℤ) * b ^ 2 = 4 := by
    have h : ((a ^ 2 + (D : ℤ) * b ^ 2 : ℤ) : ℚ) = ((4 : ℤ) : ℚ) := by
      push_cast
      exact hq_rat4
    exact Int.cast_injective h
  have hb : b = 0 := by
    by_contra hne
    have hb1 : (1 : ℤ) ≤ b ^ 2 := by
      have h : 1 ≤ b ∨ b ≤ -1 := by omega
      rcases h with h | h <;> nlinarith
    have ha0 : (0 : ℤ) ≤ a ^ 2 := sq_nonneg a
    have hD5 : (5 : ℤ) ≤ (D : ℤ) := by omega
    nlinarith
  have ha : a = 2 ∨ a = -2 := by
    have ha2 : a ^ 2 = 4 := by
      rw [hb] at hq_int
      linarith
    have hfac : (a - 2) * (a + 2) = 0 := by
      calc
        (a - 2) * (a + 2) = a ^ 2 - 4 := by ring
        _ = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h | h <;> [left; right] <;> omega
  rcases ha with rfl | rfl
  · left
    apply Units.ext
    rw [Units.val_one]
    apply Subtype.ext
    have h1 : (1 : NumberField.RingOfIntegers (ImagQuadField D)).1 = (1 : ImagQuadField D) := rfl
    rw [h1]
    have hz1 : z = 1 := by
      rw [hb] at hb_eq
      push_cast at ha_eq hb_eq
      ext
      · change z.re = 1
        linarith
      · change z.im = 0
        linarith
    exact hz1
  · right
    apply Units.ext
    rw [Units.val_neg, Units.val_one]
    apply Subtype.ext
    have hneg1 :
        (-(1 : NumberField.RingOfIntegers (ImagQuadField D))).1 = (-1 : ImagQuadField D) := by
      have h0 : (1 : NumberField.RingOfIntegers (ImagQuadField D)) +
          -(1 : NumberField.RingOfIntegers (ImagQuadField D)) = 0 := by ring
      have h : (1 : ImagQuadField D) +
          (-(1 : NumberField.RingOfIntegers (ImagQuadField D))).1 = 0 :=
        congrArg Subtype.val h0
      calc
        (-(1 : NumberField.RingOfIntegers (ImagQuadField D))).1
            = -1 + (1 + (-(1 : NumberField.RingOfIntegers (ImagQuadField D))).1) := by ring
        _ = -1 + 0 := by rw [h]
        _ = -1 := by ring
    rw [hneg1]
    have hzneg1 : z = -1 := by
      rw [hb] at hb_eq
      push_cast at ha_eq hb_eq
      ext
      · change z.re = -(1 : ℚ)
        linarith
      · change z.im = -(0 : ℚ)
        linarith
    exact hzneg1

end Cl3SecondMoment
end
