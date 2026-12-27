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

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

/-- A local-type tuple $\tau = (e, a, (b_2, b_3, b_4), (f_2, f_3, f_4), \mathrm{extra}) \in \mathbb{N}^9$. -/
@[ext]
structure LocalType where
  e : ℕ
  a : ℕ
  b2 : ℕ
  b3 : ℕ
  b4 : ℕ
  f2 : ℕ
  f3 : ℕ
  f4 : ℕ
  extra : ℕ
  deriving DecidableEq

/-- The sum $bs(\tau) := b_2 + b_3 + b_4$. -/
def LocalType.bs (τ : LocalType) : ℕ :=
  τ.b2 + τ.b3 + τ.b4

/-- The minimum $m(\tau) := \min(3a, b_2 + b_3 + b_4)$. -/
def LocalType.m (τ : LocalType) : ℕ :=
  min (3 * τ.a) τ.bs

/-- Predicate asserting that $\tau$ is a valid local type at a prime $p$ (Definition 5.1).
Condition (2) is stated for the three unordered pairs $\{k, \ell\} \subset \{2, 3, 4\}$,
which is equivalent to quantifying over all six permutations $\{j, k, \ell\} = \{2, 3, 4\}$
by commutativity of addition. -/
structure LocalType.IsValid (τ : LocalType) (p : ℕ) : Prop where
  prime : p.Prime
  e_pos : 1 ≤ τ.e
  a_le : τ.a ≤ τ.e
  b2_le : τ.b2 ≤ τ.e
  b3_le : τ.b3 ≤ τ.e
  b4_le : τ.b4 ≤ τ.e
  f2_le : τ.f2 ≤ τ.e
  f3_le : τ.f3 ≤ τ.e
  f4_le : τ.f4 ≤ τ.e
  extra_imp : 0 < τ.extra → τ.f2 = τ.e ∧ τ.f3 = τ.e ∧ τ.f4 = τ.e
  m_le : τ.m ≤ τ.e
  eq_of_m_lt : τ.m < τ.e → 3 * τ.a = τ.bs
  cond2_2 :
    min (τ.b2 + τ.f3 + τ.f4) (τ.a + 2 * τ.f2) < τ.e →
      τ.b2 + τ.f3 + τ.f4 = τ.a + 2 * τ.f2
  cond2_3 :
    min (τ.b3 + τ.f2 + τ.f4) (τ.a + 2 * τ.f3) < τ.e →
      τ.b3 + τ.f2 + τ.f4 = τ.a + 2 * τ.f3
  cond2_4 :
    min (τ.b4 + τ.f2 + τ.f3) (τ.a + 2 * τ.f4) < τ.e →
      τ.b4 + τ.f2 + τ.f3 = τ.a + 2 * τ.f4
  odd_prime : 2 < p → (τ.e, τ.a, τ.bs) ≠ (1, 0, 0)

/-- Truncated local exponent $e_2(\tau) := \max(0, e - a - 2 f_2)$ in $\mathbb{N}$. -/
def LocalType.e2 (τ : LocalType) : ℕ :=
  τ.e - τ.a - 2 * τ.f2

/-- Truncated local exponent $e_3(\tau) := \max(0, e - a - 2 f_3)$ in $\mathbb{N}$. -/
def LocalType.e3 (τ : LocalType) : ℕ :=
  τ.e - τ.a - 2 * τ.f3

/-- Truncated local exponent $e_4(\tau) := \max(0, e - a - 2 f_4)$ in $\mathbb{N}$. -/
def LocalType.e4 (τ : LocalType) : ℕ :=
  τ.e - τ.a - 2 * τ.f4

/-- Median exponent $e_{\mathrm{mid}}(\tau) := \mathrm{median}(e_2(\tau), e_3(\tau), e_4(\tau))$. -/
def LocalType.eMid (τ : LocalType) : ℕ :=
  median3 τ.e2 τ.e3 τ.e4

/-- Median exponent $f_{\mathrm{mid}}(\tau) := \mathrm{median}(f_2, f_3, f_4)$. -/
def LocalType.fMid (τ : LocalType) : ℕ :=
  median3 τ.f2 τ.f3 τ.f4

/-- Local saving exponent $s_2(\tau) := a + f_{\mathrm{mid}}(\tau) + e_{\mathrm{mid}}(\tau) + \mathrm{extra} \in \mathbb{N}$. -/
def LocalType.s2 (τ : LocalType) : ℕ :=
  τ.a + τ.fMid + τ.eMid + τ.extra

/-- Local saving exponent
$s_3(\tau) := a + f_2 + f_3 + f_4 + 2 e_{\mathrm{mid}}(\tau) - e + 3\,\mathrm{extra} \in \mathbb{Z}$. -/
def LocalType.s3 (τ : LocalType) : ℤ :=
  (τ.a : ℤ) + (τ.f2 : ℤ) + (τ.f3 : ℤ) + (τ.f4 : ℤ) + 2 * (τ.eMid : ℤ) - (τ.e : ℤ) +
    3 * (τ.extra : ℤ)

end Cl3SecondMoment
end
