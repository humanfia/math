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

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma one_sub_mul_exp_le (u : ℝ) (hu : 0 ≤ u) :
    (1 - u) * Real.exp u ≤ (1 + u) * Real.exp (-u) := by
  let g : ℝ → ℝ := fun x => (1 + x) * Real.exp (-x) - (1 - x) * Real.exp x
  have hg : ∀ x : ℝ, HasDerivAt g (x * (Real.exp x - Real.exp (-x))) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id' x).const_add 1
    have h2 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (Real.exp (-x) * (-1)) x :=
      ((hasDerivAt_id' x).neg).exp
    have h3 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := (hasDerivAt_id' x).const_sub 1
    have h4 : HasDerivAt Real.exp (Real.exp x) x := Real.hasDerivAt_exp x
    have h5 : HasDerivAt g _ x := (h1.mul h2).sub (h3.mul h4)
    convert h5 using 1
    ring
  have hmono : Monotone g := by
    apply monotone_of_deriv_nonneg (fun x => (hg x).differentiableAt)
    intro x
    rw [(hg x).deriv]
    rcases le_total 0 x with hx | hx
    · exact mul_nonneg hx (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))
    · exact mul_nonneg_of_nonpos_of_nonpos hx (sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith)))
  have h0 : g 0 ≤ g u := hmono hu
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at h0
  dsimp only [g] at h0
  linarith

private lemma exp_sq_mul_pow_le (n : ℕ) :
    (n : ℝ) ^ (2 * n + 1) * Real.exp 1 ^ 2 ≤ ((n : ℝ) + 1) ^ (2 * n + 1) := by
  let u : ℝ := 1 / (2 * (n : ℝ) + 1)
  have hu_pos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  have hne : (2 * (n : ℝ) + 1) ≠ 0 := hu_pos.ne'
  have hu_nonneg : 0 ≤ u := by positivity
  have h1 : (1 - u) * Real.exp u ≤ (1 + u) * Real.exp (-u) := one_sub_mul_exp_le u hu_nonneg
  have h2 : (1 - u) * Real.exp (2 * u) ≤ 1 + u := by
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos u).le
    have hL : (1 - u) * Real.exp u * Real.exp u = (1 - u) * Real.exp (2 * u) := by
      rw [mul_assoc, ← Real.exp_add, two_mul]
    have hR : (1 + u) * Real.exp (-u) * Real.exp u = 1 + u := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    linarith
  have h3 : (n : ℝ) * Real.exp (2 * u) ≤ (n : ℝ) + 1 := by
    have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (2 * (n : ℝ) + 1) / 2)
    have hL : (2 * (n : ℝ) + 1) / 2 * ((1 - u) * Real.exp (2 * u)) =
        (n : ℝ) * Real.exp (2 * u) := by
      dsimp only [u]
      field_simp [hne]
      ring
    have hR : (2 * (n : ℝ) + 1) / 2 * (1 + u) = (n : ℝ) + 1 := by
      dsimp only [u]
      field_simp [hne]
      ring
    linarith
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ (n : ℝ) * Real.exp (2 * u)) h3 (2 * n + 1)
  rw [mul_pow, ← Real.exp_nat_mul] at hpow
  have hexp : ((2 * n + 1 : ℕ) : ℝ) * (2 * u) = 2 := by
    dsimp only [u]
    push_cast
    field_simp [hne]
  rw [hexp] at hpow
  have hexp2 : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [sq, ← Real.exp_add]
    norm_num
  rw [hexp2] at hpow
  exact hpow

private lemma factorial_sq_mul_exp_le (n : ℕ) (hn : 1 ≤ n) :
    (Nat.factorial n : ℝ) ^ 2 * Real.exp 1 ^ (2 * n) ≤
      Real.exp 1 ^ 2 * (n : ℝ) ^ (2 * n + 1) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    have hstep := exp_sq_mul_pow_le m
    calc
      (Nat.factorial (m + 1) : ℝ) ^ 2 * Real.exp 1 ^ (2 * (m + 1))
          = ((m : ℝ) + 1) ^ 2 * Real.exp 1 ^ 2 *
              ((Nat.factorial m : ℝ) ^ 2 * Real.exp 1 ^ (2 * m)) := by
            rw [Nat.factorial_succ]
            push_cast
            rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]
            ring
      _ ≤ ((m : ℝ) + 1) ^ 2 * Real.exp 1 ^ 2 *
            (Real.exp 1 ^ 2 * (m : ℝ) ^ (2 * m + 1)) := by
            gcongr
      _ = Real.exp 1 ^ 2 * ((m : ℝ) + 1) ^ 2 *
            ((m : ℝ) ^ (2 * m + 1) * Real.exp 1 ^ 2) := by
            ring
      _ ≤ Real.exp 1 ^ 2 * ((m : ℝ) + 1) ^ 2 * ((m : ℝ) + 1) ^ (2 * m + 1) := by
            gcongr
      _ = Real.exp 1 ^ 2 * ((m + 1 : ℕ) : ℝ) ^ (2 * (m + 1) + 1) := by
            push_cast
            rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add]
            ring

theorem factorial_two_mul_le (k : ℕ) (hk : 1 ≤ k) :
    (Nat.factorial (2 * k) : ℝ) ≤
      4 * Real.sqrt (k : ℝ) * (2 * (k : ℝ) / Real.exp 1) ^ (2 * k) := by
  have hmain := factorial_sq_mul_exp_le (2 * k) (by omega)
  have he_sq : 2 * Real.exp 1 ^ 2 ≤ 16 := by
    have h1 := Real.exp_one_lt_d9
    have h2 := Real.exp_pos 1
    nlinarith
  have hpow_pos : (0 : ℝ) < Real.exp 1 ^ (2 * (2 * k)) := by positivity
  have hsq :
      (Nat.factorial (2 * k) : ℝ) ^ 2 ≤
        (4 * Real.sqrt (k : ℝ) * (2 * (k : ℝ) / Real.exp 1) ^ (2 * k)) ^ 2 := by
    apply le_of_mul_le_mul_right _ hpow_pos
    calc
      (Nat.factorial (2 * k) : ℝ) ^ 2 * Real.exp 1 ^ (2 * (2 * k))
          ≤ Real.exp 1 ^ 2 * ((2 * k : ℕ) : ℝ) ^ (2 * (2 * k) + 1) := hmain
      _ = (2 * Real.exp 1 ^ 2) * (k : ℝ) * (2 * (k : ℝ)) ^ (2 * (2 * k)) := by
            push_cast
            rw [pow_succ]
            ring
      _ ≤ 16 * (k : ℝ) * (2 * (k : ℝ)) ^ (2 * (2 * k)) := by
            gcongr
      _ = (4 * Real.sqrt (k : ℝ) * (2 * (k : ℝ) / Real.exp 1) ^ (2 * k)) ^ 2 *
            Real.exp 1 ^ (2 * (2 * k)) := by
            symm
            have hsqrt : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
            have hexp_ne : Real.exp 1 ^ (2 * (2 * k)) ≠ 0 := hpow_pos.ne'
            rw [mul_pow, mul_pow, hsqrt, ← pow_mul, mul_comm (2 * k) 2, div_pow, mul_assoc,
              div_mul_cancel₀ _ hexp_ne]
            ring
  exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hsq

end Cl3SecondMoment
end
