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
import Formal.Cl3SecondMoment.D_quartic_inv

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma cubicDisc_roots {R : Type*} [CommRing R] (a b c : R) :
    let s1 := a + b + c
    let s2 := a * b + a * c + b * c
    let s3 := a * b * c
    s1 ^ 2 * s2 ^ 2 - 4 * s2 ^ 3 - 4 * s1 ^ 3 * s3 - 27 * s3 ^ 2 + 18 * s1 * s2 * s3 =
      (a - b) ^ 2 * (a - c) ^ 2 * (b - c) ^ 2 := by
  intro s1 s2 s3
  dsimp only [s1, s2, s3]
  ring

private lemma quarticDisc_resolvent {R : Type*} [CommRing R] (e1 e2 e3 e4 : R) :
    let s1 := e2
    let s2 := e1 * e3 - 4 * e4
    let s3 := e1 ^ 2 * e4 + e3 ^ 2 - 4 * e2 * e4
    quarticDisc_c e4 (-e3) e2 (-e1) 1 =
      s1 ^ 2 * s2 ^ 2 - 4 * s2 ^ 3 - 4 * s1 ^ 3 * s3 - 27 * s3 ^ 2 + 18 * s1 * s2 * s3 := by
  intro s1 s2 s3
  dsimp only [s1, s2, s3, quarticDisc_c]
  ring

private lemma quarticDisc_c_scale {R : Type*} [CommRing R] (c c0 c1 c2 c3 c4 : R) :
    quarticDisc_c (c * c0) (c * c1) (c * c2) (c * c3) (c * c4) =
      c ^ 6 * quarticDisc_c c0 c1 c2 c3 c4 := by
  unfold quarticDisc_c
  ring

private lemma coeff_quartic_form {R : Type*} [CommRing R] {f : Polynomial R}
    {d0 d1 d2 d3 d4 : R}
    (hf : f = Polynomial.C d0 + Polynomial.C d1 * Polynomial.X + Polynomial.C d2 * Polynomial.X ^ 2 +
      Polynomial.C d3 * Polynomial.X ^ 3 + Polynomial.C d4 * Polynomial.X ^ 4) :
    f.coeff 0 = d0 ∧ f.coeff 1 = d1 ∧ f.coeff 2 = d2 ∧ f.coeff 3 = d3 ∧ f.coeff 4 = d4 := by
  subst hf
  have h1 : ∀ (a : R) (k n : ℕ),
      (Polynomial.C a * Polynomial.X ^ k).coeff n = if n = k then a else 0 := by
    intro a k n
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs <;> simp
  have hX : ∀ (a : R) (n : ℕ),
      (Polynomial.C a * Polynomial.X).coeff n = if n = 1 then a else 0 := by
    intro a n
    simpa only [pow_one] using h1 a 1 n
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [Polynomial.coeff_add, Polynomial.coeff_C, h1, hX]; simp)

theorem quarticDisc_mul_27 {R : Type*} [CommRing R] (f : Polynomial R) :
    27 * quarticDisc f = 4 * quarticI f ^ 3 - quarticJ f ^ 2 ∧
    (27 : R) ∣ 4 * quarticI f ^ 3 - quarticJ f ^ 2 ∧
    (∀ (c₄ : R) (α : Fin 4 → R),
      f = Polynomial.C c₄ * ∏ i : Fin 4, (Polynomial.X - Polynomial.C (α i)) →
      quarticDisc f = c₄ ^ 6 * ∏ i : Fin 4, ∏ j ∈ Finset.Ioi i, (α i - α j) ^ 2) ∧
    (f.coeff 4 = 0 →
      quarticDisc f = f.coeff 3 ^ 2 *
        (f.coeff 2 ^ 2 * f.coeff 1 ^ 2 - 4 * f.coeff 3 * f.coeff 1 ^ 3 -
          4 * f.coeff 2 ^ 3 * f.coeff 0 - 27 * f.coeff 3 ^ 2 * f.coeff 0 ^ 2 +
          18 * f.coeff 3 * f.coeff 2 * f.coeff 1 * f.coeff 0)) ∧
    (∀ (c₃ : R) (α : Fin 3 → R),
      f = Polynomial.C c₃ * ∏ i : Fin 3, (Polynomial.X - Polynomial.C (α i)) →
      quarticDisc f = c₃ ^ 6 * ∏ i : Fin 3, ∏ j ∈ Finset.Ioi i, (α i - α j) ^ 2) := by
  have hmul : 27 * quarticDisc f = 4 * quarticI f ^ 3 - quarticJ f ^ 2 := by
    unfold quarticDisc quarticI quarticJ quarticDisc_c quarticI_c quarticJ_c
    ring
  have hdvd : (27 : R) ∣ 4 * quarticI f ^ 3 - quarticJ f ^ 2 :=
    ⟨quarticDisc f, hmul.symm⟩
  have hcubic_coeff : f.coeff 4 = 0 →
      quarticDisc f = f.coeff 3 ^ 2 *
        (f.coeff 2 ^ 2 * f.coeff 1 ^ 2 - 4 * f.coeff 3 * f.coeff 1 ^ 3 -
          4 * f.coeff 2 ^ 3 * f.coeff 0 - 27 * f.coeff 3 ^ 2 * f.coeff 0 ^ 2 +
          18 * f.coeff 3 * f.coeff 2 * f.coeff 1 * f.coeff 0) := by
    intro h4
    unfold quarticDisc quarticDisc_c
    rw [h4]
    ring
  have hquartic_roots : ∀ (c₄ : R) (α : Fin 4 → R),
      f = Polynomial.C c₄ * ∏ i : Fin 4, (Polynomial.X - Polynomial.C (α i)) →
      quarticDisc f = c₄ ^ 6 * ∏ i : Fin 4, ∏ j ∈ Finset.Ioi i, (α i - α j) ^ 2 := by
    intro c₄ α hf
    let a := α 0
    let b := α 1
    let c := α 2
    let d := α 3
    let e1 := a + b + c + d
    let e2 := a * b + a * c + a * d + b * c + b * d + c * d
    let e3 := a * b * c + a * b * d + a * c * d + b * c * d
    let e4 := a * b * c * d
    let y1 := a * b + c * d
    let y2 := a * c + b * d
    let y3 := a * d + b * c
    have hf_eq : f =
        Polynomial.C (c₄ * e4) +
        Polynomial.C (c₄ * (-e3)) * Polynomial.X +
        Polynomial.C (c₄ * e2) * Polynomial.X ^ 2 +
        Polynomial.C (c₄ * (-e1)) * Polynomial.X ^ 3 +
        Polynomial.C (c₄ * 1) * Polynomial.X ^ 4 := by
      rw [hf, Fin.prod_univ_four]
      dsimp only [e1, e2, e3, e4, a, b, c, d]
      simp only [map_mul, map_add, map_neg, map_one]
      ring
    obtain ⟨hc0, hc1, hc2, hc3, hc4⟩ := coeff_quartic_form hf_eq
    have hy1 : y1 + y2 + y3 = e2 := by
      dsimp only [y1, y2, y3, e2]
      ring
    have hy2 : y1 * y2 + y1 * y3 + y2 * y3 = e1 * e3 - 4 * e4 := by
      dsimp only [y1, y2, y3, e1, e3, e4]
      ring
    have hy3 : y1 * y2 * y3 = e1 ^ 2 * e4 + e3 ^ 2 - 4 * e2 * e4 := by
      dsimp only [y1, y2, y3, e1, e2, e3, e4]
      ring
    have hd12 : y1 - y2 = (a - d) * (b - c) := by
      dsimp only [y1, y2]
      ring
    have hd13 : y1 - y3 = (a - c) * (b - d) := by
      dsimp only [y1, y3]
      ring
    have hd23 : y2 - y3 = (a - b) * (c - d) := by
      dsimp only [y2, y3]
      ring
    have hprod4 : (∏ i : Fin 4, ∏ j ∈ Finset.Ioi i, (α i - α j) ^ 2) =
        (a - b) ^ 2 * (a - c) ^ 2 * (a - d) ^ 2 *
        (b - c) ^ 2 * (b - d) ^ 2 * (c - d) ^ 2 := by
      have h0 : Finset.Ioi (0 : Fin 4) = {1, 2, 3} := by decide
      have h1 : Finset.Ioi (1 : Fin 4) = {2, 3} := by decide
      have h2 : Finset.Ioi (2 : Fin 4) = {3} := by decide
      have h3 : Finset.Ioi (3 : Fin 4) = ∅ := by decide
      rw [Fin.prod_univ_four, h0, h1, h2, h3]
      simp only [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty,
        Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true, mul_one]
      dsimp only [a, b, c, d]
      ring
    calc quarticDisc f
        = quarticDisc_c (c₄ * e4) (c₄ * (-e3)) (c₄ * e2) (c₄ * (-e1)) (c₄ * 1) := by
            simp only [quarticDisc, hc0, hc1, hc2, hc3, hc4]
      _ = c₄ ^ 6 * quarticDisc_c e4 (-e3) e2 (-e1) 1 :=
            quarticDisc_c_scale c₄ e4 (-e3) e2 (-e1) 1
      _ = c₄ ^ 6 * ((y1 + y2 + y3) ^ 2 * (y1 * y2 + y1 * y3 + y2 * y3) ^ 2 -
            4 * (y1 * y2 + y1 * y3 + y2 * y3) ^ 3 -
            4 * (y1 + y2 + y3) ^ 3 * (y1 * y2 * y3) -
            27 * (y1 * y2 * y3) ^ 2 +
            18 * (y1 + y2 + y3) * (y1 * y2 + y1 * y3 + y2 * y3) * (y1 * y2 * y3)) := by
            rw [hy1, hy2, hy3, quarticDisc_resolvent]
      _ = c₄ ^ 6 * ((y1 - y2) ^ 2 * (y1 - y3) ^ 2 * (y2 - y3) ^ 2) := by
            rw [cubicDisc_roots]
      _ = c₄ ^ 6 * ((a - b) ^ 2 * (a - c) ^ 2 * (a - d) ^ 2 *
            (b - c) ^ 2 * (b - d) ^ 2 * (c - d) ^ 2) := by
            rw [hd12, hd13, hd23]
            ring
      _ = c₄ ^ 6 * ∏ i : Fin 4, ∏ j ∈ Finset.Ioi i, (α i - α j) ^ 2 := by
            rw [hprod4]
  have hcubic_roots : ∀ (c₃ : R) (α : Fin 3 → R),
      f = Polynomial.C c₃ * ∏ i : Fin 3, (Polynomial.X - Polynomial.C (α i)) →
      quarticDisc f = c₃ ^ 6 * ∏ i : Fin 3, ∏ j ∈ Finset.Ioi i, (α i - α j) ^ 2 := by
    intro c₃ α hf
    let a := α 0
    let b := α 1
    let c := α 2
    let s1 := a + b + c
    let s2 := a * b + a * c + b * c
    let s3 := a * b * c
    have hf_eq : f =
        Polynomial.C (c₃ * (-s3)) +
        Polynomial.C (c₃ * s2) * Polynomial.X +
        Polynomial.C (c₃ * (-s1)) * Polynomial.X ^ 2 +
        Polynomial.C c₃ * Polynomial.X ^ 3 +
        Polynomial.C 0 * Polynomial.X ^ 4 := by
      rw [hf, Fin.prod_univ_three]
      dsimp only [s1, s2, s3, a, b, c]
      simp only [map_mul, map_add, map_neg, map_zero]
      ring
    obtain ⟨hc0, hc1, hc2, hc3, hc4⟩ := coeff_quartic_form hf_eq
    have hprod3 : (∏ i : Fin 3, ∏ j ∈ Finset.Ioi i, (α i - α j) ^ 2) =
        (a - b) ^ 2 * (a - c) ^ 2 * (b - c) ^ 2 := by
      have h0 : Finset.Ioi (0 : Fin 3) = {1, 2} := by decide
      have h1 : Finset.Ioi (1 : Fin 3) = {2} := by decide
      have h2 : Finset.Ioi (2 : Fin 3) = ∅ := by decide
      rw [Fin.prod_univ_three, h0, h1, h2]
      simp only [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty,
        Finset.mem_singleton, Fin.reduceEq, not_false_eq_true, mul_one]
      rfl
    calc quarticDisc f
        = f.coeff 3 ^ 2 *
            (f.coeff 2 ^ 2 * f.coeff 1 ^ 2 - 4 * f.coeff 3 * f.coeff 1 ^ 3 -
              4 * f.coeff 2 ^ 3 * f.coeff 0 - 27 * f.coeff 3 ^ 2 * f.coeff 0 ^ 2 +
              18 * f.coeff 3 * f.coeff 2 * f.coeff 1 * f.coeff 0) :=
            hcubic_coeff hc4
      _ = c₃ ^ 6 * (s1 ^ 2 * s2 ^ 2 - 4 * s2 ^ 3 - 4 * s1 ^ 3 * s3 -
            27 * s3 ^ 2 + 18 * s1 * s2 * s3) := by
            rw [hc0, hc1, hc2, hc3]
            ring
      _ = c₃ ^ 6 * ((a - b) ^ 2 * (a - c) ^ 2 * (b - c) ^ 2) := by
            rw [cubicDisc_roots]
      _ = c₃ ^ 6 * ∏ i : Fin 3, ∏ j ∈ Finset.Ioi i, (α i - α j) ^ 2 := by
            rw [hprod3]
  exact ⟨hmul, hdvd, hquartic_roots, hcubic_coeff, hcubic_roots⟩

end Cl3SecondMoment
end
