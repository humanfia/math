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

/-- A reduced 9-tuple `(d_2, d_3, d_4, m_2', m_3', m_4', q_2', q_3', q_4') ∈ ℕ⁶ × ℤ³`
appearing in the `v_1 = 0` stratum (Proposition 4.1, eqs. (4.1)–(4.2)). -/
@[ext]
structure V1ZeroTuple where
  d2 : ℕ
  d3 : ℕ
  d4 : ℕ
  m2 : ℕ
  m3 : ℕ
  m4 : ℕ
  q2 : ℤ
  q3 : ℤ
  q4 : ℤ
  deriving DecidableEq

/-- Componentwise accessor for `(d_2, d_3, d_4)` indexed by `Fin 3` (`0 ↔ 2, 1 ↔ 3, 2 ↔ 4`). -/
def V1ZeroTuple.d (t : V1ZeroTuple) : Fin 3 → ℕ
  | 0 => t.d2
  | 1 => t.d3
  | 2 => t.d4

/-- Componentwise accessor for `(m_2', m_3', m_4')` indexed by `Fin 3` (`0 ↔ 2, 1 ↔ 3, 2 ↔ 4`). -/
def V1ZeroTuple.m (t : V1ZeroTuple) : Fin 3 → ℕ
  | 0 => t.m2
  | 1 => t.m3
  | 2 => t.m4

/-- Componentwise accessor for `(q_2', q_3', q_4')` indexed by `Fin 3` (`0 ↔ 2, 1 ↔ 3, 2 ↔ 4`). -/
def V1ZeroTuple.q (t : V1ZeroTuple) : Fin 3 → ℤ
  | 0 => t.q2
  | 1 => t.q3
  | 2 => t.q4

/-- The derived integer `X_2' := d_2 (m_2')^3 (q_2')^2 ∈ ℤ`. -/
def v1ZeroX2 (t : V1ZeroTuple) : ℤ :=
  (t.d2 : ℤ) * (t.m2 : ℤ) ^ 3 * t.q2 ^ 2

/-- The derived integer `X_3' := d_3 (m_3')^3 (q_3')^2 ∈ ℤ`. -/
def v1ZeroX3 (t : V1ZeroTuple) : ℤ :=
  (t.d3 : ℤ) * (t.m3 : ℤ) ^ 3 * t.q3 ^ 2

/-- The derived integer `X_4' := d_4 (m_4')^3 (q_4')^2 ∈ ℤ`. -/
def v1ZeroX4 (t : V1ZeroTuple) : ℤ :=
  (t.d4 : ℤ) * (t.m4 : ℤ) ^ 3 * t.q4 ^ 2

/-- Componentwise accessor for `(X_2', X_3', X_4')` indexed by `Fin 3` (`0 ↔ 2, 1 ↔ 3, 2 ↔ 4`). -/
def V1ZeroTuple.X (t : V1ZeroTuple) : Fin 3 → ℤ
  | 0 => v1ZeroX2 t
  | 1 => v1ZeroX3 t
  | 2 => v1ZeroX4 t

/-- Validity predicate for a reduced `v_1 = 0` 9-tuple at real parameter `B`
(Proposition 4.1, conditions (1)–(3)). -/
structure IsV1ZeroTuple (B : ℝ) (t : V1ZeroTuple) : Prop where
  d_pos : ∀ j : Fin 3, 1 ≤ t.d j
  m_pos : ∀ j : Fin 3, 1 ≤ t.m j
  q_ne_zero : ∀ j : Fin 3, t.q j ≠ 0
  d_squarefree : ∀ j : Fin 3, Squarefree (t.d j)
  d_coprime : ∀ j k : Fin 3, j ≠ k → Nat.Coprime (t.d j) (t.d k)
  d_m_coprime : ∀ j k : Fin 3, Nat.Coprime (t.d j) (t.m k)
  q_dm_coprime : ∀ j k l : Fin 3, j ≠ k → j ≠ l → k ≠ l →
    Nat.Coprime (t.q j).natAbs (t.d k * t.m k * t.d l * t.m l)
  ddmm_lt : ∀ j k l : Fin 3, j ≠ k → j ≠ l → k ≠ l →
    (t.d k : ℝ) * (t.d l : ℝ) * (t.m k : ℝ) * (t.m l : ℝ) < B ^ 2
  ddq_lt : ∀ j k l : Fin 3, j ≠ k → j ≠ l → k ≠ l →
    (t.d k : ℝ) * (t.d l : ℝ) * ((t.q j).natAbs : ℝ) < 2 * B
  qq_dvd : ∀ j k l : Fin 3, j ≠ k → j ≠ l → k ≠ l →
    t.q k * t.q l ∣ t.X j - t.X k - t.X l
  qprod_sq_dvd : ∀ j k l : Fin 3, j ≠ k → j ≠ l → k ≠ l →
    (t.q2 * t.q3 * t.q4) ^ 2 ∣ 4 * t.X k * t.X l - (t.X j - t.X k - t.X l) ^ 2

/-- Case 3 predicate for a valid `v_1 = 0` 9-tuple at real parameter `B`. -/
structure IsV1ZeroCase3 (B : ℝ) (t : V1ZeroTuple) : Prop where
  valid : IsV1ZeroTuple B t
  X_distinct : ∀ j k : Fin 3, j ≠ k → t.X j ≠ t.X k
  d_prod_le : (t.d2 : ℝ) * (t.d3 : ℝ) * (t.d4 : ℝ) ≤ B ^ (0.002 : ℝ)
  q_gcd_le : ∀ j k : Fin 3, j ≠ k →
    (Nat.gcd (t.q j).natAbs (t.q k).natAbs : ℝ) ≤ B ^ (0.002 : ℝ)
  m_gcd_le : ∀ j k : Fin 3, j ≠ k →
    (Nat.gcd (t.m j) (t.m k) : ℝ) ≤ B ^ (0.002 : ℝ)
  q_ge : ∀ j : Fin 3, B ^ (0.996 : ℝ) ≤ ((t.q j).natAbs : ℝ)
  mm_ge : ∀ j k : Fin 3, j ≠ k → B ^ (1.996 : ℝ) ≤ (t.m j : ℝ) * (t.m k : ℝ)

/-- Auxiliary prime-power product `∏_{p ∣ |a|, v_p(|a|) > 2 v_p(|b|)} p^{v_p(|a|) - 2 v_p(|b|)} ∈ ℕ`
(always `≥ 1` and dividing `a`). -/
def v1ZeroQssAux (a b : ℤ) : ℕ :=
  Finset.prod
    (a.natAbs.primeFactors.filter fun p : ℕ =>
      2 * b.natAbs.factorization p < a.natAbs.factorization p)
    (fun p : ℕ => p ^ (a.natAbs.factorization p - 2 * b.natAbs.factorization p))

/-- The derived modulus `q_2^{**}` for the cyclic permutation `(2, 3, 4)`. -/
def v1ZeroQss2 (t : V1ZeroTuple) : ℕ :=
  v1ZeroQssAux t.q2 t.q3

/-- The derived modulus `q_3^{**}` for the cyclic permutation `(3, 4, 2)`. -/
def v1ZeroQss3 (t : V1ZeroTuple) : ℕ :=
  v1ZeroQssAux t.q3 t.q4

/-- The derived modulus `q_4^{**}` for the cyclic permutation `(4, 2, 3)`. -/
def v1ZeroQss4 (t : V1ZeroTuple) : ℕ :=
  v1ZeroQssAux t.q4 t.q2

/-- Componentwise accessor for `(q_2^{**}, q_3^{**}, q_4^{**})` indexed by `Fin 3` (`0 ↔ 2, 1 ↔ 3, 2 ↔ 4`). -/
def V1ZeroTuple.qss (t : V1ZeroTuple) : Fin 3 → ℕ
  | 0 => v1ZeroQss2 t
  | 1 => v1ZeroQss3 t
  | 2 => v1ZeroQss4 t

/-- The exact integer quotient `c̃_2 := q_2' / q_2^{**} ∈ ℤ`. -/
def v1ZeroCTilde2 (t : V1ZeroTuple) : ℤ :=
  t.q2 / (v1ZeroQss2 t : ℤ)

/-- The exact integer quotient `c̃_3 := q_3' / q_3^{**} ∈ ℤ`. -/
def v1ZeroCTilde3 (t : V1ZeroTuple) : ℤ :=
  t.q3 / (v1ZeroQss3 t : ℤ)

/-- The exact integer quotient `c̃_4 := q_4' / q_4^{**} ∈ ℤ`. -/
def v1ZeroCTilde4 (t : V1ZeroTuple) : ℤ :=
  t.q4 / (v1ZeroQss4 t : ℤ)

/-- Componentwise accessor for `(c̃_2, c̃_3, c̃_4)` indexed by `Fin 3` (`0 ↔ 2, 1 ↔ 3, 2 ↔ 4`). -/
def V1ZeroTuple.cTilde (t : V1ZeroTuple) : Fin 3 → ℤ
  | 0 => v1ZeroCTilde2 t
  | 1 => v1ZeroCTilde3 t
  | 2 => v1ZeroCTilde4 t

/-- The product modulus `Q^{**} := q_2^{**} q_3^{**} q_4^{**} ∈ ℕ` (always `≥ 1`). -/
def v1ZeroQssProd (t : V1ZeroTuple) : ℕ :=
  v1ZeroQss2 t * v1ZeroQss3 t * v1ZeroQss4 t

/-- The triple greatest common divisor `g_0 := gcd(m_2', m_3', m_4') ∈ ℕ`. -/
def v1ZeroG0 (t : V1ZeroTuple) : ℕ :=
  Nat.gcd (Nat.gcd t.m2 t.m3) t.m4

/-- The congruence lattice
`Λ_m(λ) := {(x_2, x_3, x_4) ∈ ℤ³ : x_3 ≡ λ_2 x_4 [ZMOD q_2], x_4 ≡ λ_3 x_2 [ZMOD q_3], x_2 ≡ λ_4 x_3 [ZMOD q_4]}`
with coordinates indexed by `Fin 3` (`0 ↔ 2, 1 ↔ 3, 2 ↔ 4`). -/
def v1ZeroCongLattice (q2 q3 q4 : ℕ) (lam2 lam3 lam4 : ℤ) : Submodule ℤ (Fin 3 → ℤ) where
  carrier :=
    { x : Fin 3 → ℤ |
      Int.ModEq (q2 : ℤ) (x 1) (lam2 * x 2) ∧
      Int.ModEq (q3 : ℤ) (x 2) (lam3 * x 0) ∧
      Int.ModEq (q4 : ℤ) (x 0) (lam4 * x 1) }
  zero_mem' := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [Int.ModEq]
  add_mem' {x y} hx hy := by
    rcases hx with ⟨hx2, hx3, hx4⟩
    rcases hy with ⟨hy2, hy3, hy4⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [Pi.add_apply, Pi.add_apply, mul_add]
      exact hx2.add hy2
    · rw [Pi.add_apply, Pi.add_apply, mul_add]
      exact hx3.add hy3
    · rw [Pi.add_apply, Pi.add_apply, mul_add]
      exact hx4.add hy4
  smul_mem' c {x} hx := by
    rcases hx with ⟨hx2, hx3, hx4⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, zsmul_eq_mul, Int.cast_id]
      rw [mul_left_comm]
      exact Int.ModEq.mul (Int.ModEq.refl c) hx2
    · simp only [Pi.smul_apply, smul_eq_mul, zsmul_eq_mul, Int.cast_id]
      rw [mul_left_comm]
      exact Int.ModEq.mul (Int.ModEq.refl c) hx3
    · simp only [Pi.smul_apply, smul_eq_mul, zsmul_eq_mul, Int.cast_id]
      rw [mul_left_comm]
      exact Int.ModEq.mul (Int.ModEq.refl c) hx4

/-- The standard `ℤ`-linear inclusion `ℤ³ → ℝ³`. -/
def v1ZeroIntToReal : (Fin 3 → ℤ) →ₗ[ℤ] (Fin 3 → ℝ) where
  toFun x i := (x i : ℝ)
  map_add' x y := by
    ext i
    simp
  map_smul' c x := by
    ext i
    simp

/-- The congruence lattice `Λ_m(λ)` embedded into `ℝ³` via `v1ZeroIntToReal`. -/
def v1ZeroCongLatticeReal (q2 q3 q4 : ℕ) (lam2 lam3 lam4 : ℤ) : Submodule ℤ (Fin 3 → ℝ) :=
  Submodule.map v1ZeroIntToReal (v1ZeroCongLattice q2 q3 q4 lam2 lam3 lam4)

end Cl3SecondMoment
end
