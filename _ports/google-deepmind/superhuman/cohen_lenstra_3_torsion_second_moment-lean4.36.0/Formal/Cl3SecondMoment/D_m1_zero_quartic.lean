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
import Formal.Cl3SecondMoment.D_arith_funcs

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

/-- The binary quadratic form $Q(x, y) := x^2 + x y + y^2$. -/
def quadFormQ (x y : ℤ) : ℤ :=
  x ^ 2 + x * y + y ^ 2

/-- The bilinear form
$B_Q((a_1, b_1), (a_2, b_2)) := Q(a_1 + a_2, b_1 + b_2) - Q(a_1, b_1) - Q(a_2, b_2)
= 2 a_1 a_2 + a_1 b_2 + a_2 b_1 + 2 b_1 b_2$. -/
def quadBilinQ (a1 b1 a2 b2 : ℤ) : ℤ :=
  2 * a1 * a2 + a1 * b2 + a2 * b1 + 2 * b1 * b2

/-- For $d_2 \in \mathbb{N}$ and $\lambda \in \mathbb{Z}$, the congruence lattice
$L_\lambda(d_2) := \{(x, y) \in \mathbb{Z}^2 : y \equiv \lambda x \pmod{d_2}\}$. -/
def m1ZeroLattice (d2 : ℕ) (lam : ℤ) : Submodule ℤ (Fin 2 → ℤ) where
  carrier := {v : Fin 2 → ℤ | Int.ModEq (d2 : ℤ) (v 1) (lam * v 0)}
  add_mem' {u v} hu hv := by
    simp only [Set.mem_setOf_eq, Pi.add_apply] at hu hv ⊢
    rw [mul_add]
    exact hu.add hv
  zero_mem' := by
    simp only [Set.mem_setOf_eq, Pi.zero_apply, mul_zero]
    rfl
  smul_mem' c {v} hv := by
    simp only [Set.mem_setOf_eq, Pi.smul_apply, smul_eq_mul] at hv ⊢
    rw [mul_left_comm]
    exact Int.ModEq.mul (by rfl : Int.ModEq (d2 : ℤ) c c) hv

/-- The standard inclusion $\mathbb{Z}^2 \hookrightarrow \mathbb{R}^2$ as a $\mathbb{Z}$-linear map. -/
def intVec2ToReal : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℝ) where
  toFun v i := (v i : ℝ)
  map_add' u v := by
    ext i
    simp
  map_smul' c v := by
    ext i
    simp [zsmul_eq_mul]

/-- The congruence lattice $L_\lambda(d_2)$ embedded in $\mathbb{R}^2$ via the standard inclusion
$\mathbb{Z}^2 \hookrightarrow \mathbb{R}^2$. -/
def m1ZeroLatticeReal (d2 : ℕ) (lam : ℤ) : Submodule ℤ (Fin 2 → ℝ) :=
  Submodule.map intVec2ToReal (m1ZeroLattice d2 lam)

/-- An $8$-tuple $t = (r_2, r_3, r_4, d', y_2, y_3, D, g) \in \mathbb{Z}^3 \times \mathbb{N}^5$. -/
@[ext]
structure M1ZeroTuple where
  r2 : ℤ
  r3 : ℤ
  r4 : ℤ
  d' : ℕ
  y2 : ℕ
  y3 : ℕ
  D : ℕ
  g : ℕ
  deriving DecidableEq

/-- Derived quantity $Z_2 := r_3^2 r_4^2 y_2$. -/
def M1ZeroTuple.Z2 (t : M1ZeroTuple) : ℤ :=
  t.r3 ^ 2 * t.r4 ^ 2 * (t.y2 : ℤ)

/-- Derived quantity $Z_3 := r_2^2 r_4^2 y_3$. -/
def M1ZeroTuple.Z3 (t : M1ZeroTuple) : ℤ :=
  t.r2 ^ 2 * t.r4 ^ 2 * (t.y3 : ℤ)

/-- Derived quantity $Z_4 := (d')^2 - Z_2 - Z_3$. -/
def M1ZeroTuple.Z4 (t : M1ZeroTuple) : ℤ :=
  (t.d' : ℤ) ^ 2 - t.Z2 - t.Z3

/-- Derived quantity $S_2 := Z_2 Z_3 + Z_2 Z_4 + Z_3 Z_4$. -/
def M1ZeroTuple.S2 (t : M1ZeroTuple) : ℤ :=
  t.Z2 * t.Z3 + t.Z2 * t.Z4 + t.Z3 * t.Z4

/-- Derived quantity $h := \gcd(y_2, y_3, d')$. -/
def M1ZeroTuple.h (t : M1ZeroTuple) : ℕ :=
  Nat.gcd (Nat.gcd t.y2 t.y3) t.d'

/-- Derived quantity $d_1 := d' / h$. -/
def M1ZeroTuple.d1 (t : M1ZeroTuple) : ℕ :=
  t.d' / t.h

/-- Derived quantity $g_h := \gcd(h, d_1)$. -/
def M1ZeroTuple.gh (t : M1ZeroTuple) : ℕ :=
  Nat.gcd t.h t.d1

/-- Derived quantity $h_1 := h / g_h$. -/
def M1ZeroTuple.h1 (t : M1ZeroTuple) : ℕ :=
  t.h / t.gh

/-- Derived quantity $d_2 := d_1 / g_h$. -/
def M1ZeroTuple.d2 (t : M1ZeroTuple) : ℕ :=
  t.d1 / t.gh

/-- Derived quantity $H_0 := (d')^2 / h$. -/
def M1ZeroTuple.H0 (t : M1ZeroTuple) : ℕ :=
  t.d' ^ 2 / t.h

/-- Derived quantity $y_2' := y_2 / h$. -/
def M1ZeroTuple.y2' (t : M1ZeroTuple) : ℕ :=
  t.y2 / t.h

/-- Derived quantity $y_3' := y_3 / h$. -/
def M1ZeroTuple.y3' (t : M1ZeroTuple) : ℕ :=
  t.y3 / t.h

/-- Derived quantity $Z_2' := Z_2 / h$. -/
def M1ZeroTuple.Z2' (t : M1ZeroTuple) : ℤ :=
  t.Z2 / (t.h : ℤ)

/-- Derived quantity $Z_3' := Z_3 / h$. -/
def M1ZeroTuple.Z3' (t : M1ZeroTuple) : ℤ :=
  t.Z3 / (t.h : ℤ)

/-- Predicate asserting that $t$ is a valid $M_1 = 0$ reduced $8$-tuple at parameter
$B \in \mathbb{R}$. -/
structure IsM1ZeroTuple (B : ℝ) (t : M1ZeroTuple) : Prop where
  r_prim : IsPrimVec ![t.r2, t.r3, t.r4]
  r_prod_pos : 0 < t.r2 * t.r3 * t.r4
  coprime_r2_r3 : Nat.Coprime t.r2.natAbs t.r3.natAbs
  coprime_r2_r4 : Nat.Coprime t.r2.natAbs t.r4.natAbs
  coprime_r3_r4 : Nat.Coprime t.r3.natAbs t.r4.natAbs
  r2_abs_ge_one : 1 ≤ |t.r2|
  r2_abs_lt : |(t.r2 : ℝ)| < (2 * B) ^ ((1 : ℝ) / 3)
  r3_abs_ge_one : 1 ≤ |t.r3|
  r3_abs_lt : |(t.r3 : ℝ)| < (2 * B) ^ ((1 : ℝ) / 3)
  r4_abs_ge_one : 1 ≤ |t.r4|
  r4_abs_lt : |(t.r4 : ℝ)| < (2 * B) ^ ((1 : ℝ) / 3)
  d'_pos : 1 ≤ t.d'
  coprime_d'_r : Nat.Coprime t.d' (t.r2 * t.r3 * t.r4).natAbs
  g_pos : 1 ≤ t.g
  g_lt : (t.g : ℝ) < 2 * B
  isNegFundDisc : IsNegFundDisc t.D
  D_ge : B ^ 4 ≤ (t.D : ℝ)
  D_lt : (t.D : ℝ) < 2 * B ^ 4
  y2_gt_one : 1 < t.y2
  y2_lt : (t.y2 : ℝ) < B ^ 2
  y3_gt_one : 1 < t.y3
  y3_lt : (t.y3 : ℝ) < B ^ 2
  coprime_y2_r2 : Nat.Coprime t.y2 t.r2.natAbs
  coprime_y3_r3 : Nat.Coprime t.y3 t.r3.natAbs
  exists_y4 : ∃ y4 : ℕ, 1 < y4 ∧ (y4 : ℝ) < B ^ 2 ∧
    t.Z4 = t.r2 ^ 2 * t.r3 ^ 2 * (y4 : ℤ) ∧ Nat.Coprime y4 t.r4.natAbs
  dvd_S2 : (t.d' : ℤ) * (t.r2 * t.r3 * t.r4) ^ 2 ∣ t.S2
  disc_eq : (t.D : ℤ) * (t.g : ℤ) ^ 2 * (t.r2 * t.r3 * t.r4) ^ 6 * (t.d' : ℤ) ^ 2 =
    4 * (t.d' : ℤ) ^ 2 * t.Z2 * t.Z3 * t.Z4 - t.S2 ^ 2

/-- Predicate asserting that $t$ is a valid sorted $M_1 = 0$ reduced $8$-tuple at parameter
$B \in \mathbb{R}$, i.e., valid with $|r_4| \le |r_3| \le |r_2|$. -/
def IsSortedM1ZeroTuple (B : ℝ) (t : M1ZeroTuple) : Prop :=
  IsM1ZeroTuple B t ∧ |t.r4| ≤ |t.r3| ∧ |t.r3| ≤ |t.r2|

/-- Predicate asserting that $t$ lies in Part 2 at parameter $B \in \mathbb{R}$: valid sorted with
$|r_2 r_3 r_4| \le B^{0.01}$, $d' > B^{0.98}$, and $h \le B^{0.01}$. -/
def IsM1ZeroPart2 (B : ℝ) (t : M1ZeroTuple) : Prop :=
  IsSortedM1ZeroTuple B t ∧
    |((t.r2 * t.r3 * t.r4 : ℤ) : ℝ)| ≤ B ^ ((1 : ℝ) / 100) ∧
    B ^ ((98 : ℝ) / 100) < (t.d' : ℝ) ∧
    (t.h : ℝ) ≤ B ^ ((1 : ℝ) / 100)

/-- Given $(d_2, h, g_h) \in \mathbb{N}^3$ (with $h_1 := h / g_h$, $d' := h g_h d_2$,
$H_0 := h g_h^2 d_2^2$), $e_1 = (a_1, b_1) \in \mathbb{Z}^2$, $e_2 = (a_2, b_2) \in \mathbb{Z}^2$,
and $k \in \mathbb{Z}$, the integral quartic polynomial
$F_k(s) := 4 h^3 x(s) y(s) z(s) - U(s)^2 \in \mathbb{Z}[s]$, where
$q_{11} := Q(e_1) / d_2$, $q_{12} := B_Q(e_1, e_2) / d_2$, $q_{22} := Q(e_2) / d_2$,
$x(s) := a_1 s + a_2 k$, $y(s) := b_1 s + b_2 k$, $z(s) := H_0 - x(s) - y(s)$, and
$U(s) := d' h (x(s) + y(s)) - h_1 (q_{11} s^2 + q_{12} k s + q_{22} k^2)$. -/
def m1ZeroQuartic (d2 h gh : ℕ) (a1 b1 a2 b2 k : ℤ) : Polynomial ℤ :=
  let h1 : ℤ := ((h / gh : ℕ) : ℤ)
  let d' : ℤ := (h : ℤ) * (gh : ℤ) * (d2 : ℤ)
  let H0 : ℤ := (h : ℤ) * (gh : ℤ) ^ 2 * (d2 : ℤ) ^ 2
  let q11 : ℤ := quadFormQ a1 b1 / (d2 : ℤ)
  let q12 : ℤ := quadBilinQ a1 b1 a2 b2 / (d2 : ℤ)
  let q22 : ℤ := quadFormQ a2 b2 / (d2 : ℤ)
  let x : Polynomial ℤ := Polynomial.C a1 * Polynomial.X + Polynomial.C (a2 * k)
  let y : Polynomial ℤ := Polynomial.C b1 * Polynomial.X + Polynomial.C (b2 * k)
  let z : Polynomial ℤ := Polynomial.C H0 - x - y
  let U : Polynomial ℤ :=
    Polynomial.C (d' * (h : ℤ)) * (x + y) -
      Polynomial.C h1 *
        (Polynomial.C q11 * Polynomial.X ^ 2 +
          Polynomial.C (q12 * k) * Polynomial.X +
          Polynomial.C (q22 * k ^ 2))
  Polynomial.C (4 * (h : ℤ) ^ 3) * x * y * z - U ^ 2

end Cl3SecondMoment
end
