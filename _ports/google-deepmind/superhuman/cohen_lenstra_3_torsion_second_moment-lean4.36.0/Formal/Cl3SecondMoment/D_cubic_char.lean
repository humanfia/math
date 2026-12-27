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

open Classical in
/-- For each prime `p ≡ 1 (mod 3)`, a fixed primitive cubic Dirichlet character modulo `p`
(i.e., a nonprincipal Dirichlet character mod `p` satisfying `χ ^ 3 = 1`), defaulting to the
trivial Dirichlet character `1` for all other `p`. -/
def cubicChar (p : ℕ) : DirichletCharacter ℂ p :=
  if p.Prime ∧ p % 3 = 1 then
    if h : ∃ χ : DirichletCharacter ℂ p, χ.IsPrimitive ∧ χ ^ 3 = 1 ∧ χ ≠ 1 then
      h.choose
    else
      1
  else
    1

/-- The real trace `a_p(m) = Re(χ_p(m) + conj(χ_p(m)))` for `m ∈ ℤ`. -/
def cubicTrace (p : ℕ) (m : ℤ) : ℝ :=
  (cubicChar p (m : ZMod p) + star (cubicChar p (m : ZMod p))).re

/-- The cutoff `Z_1(B) = (log B)^10` separating small and large primes in `S_B(m)`. -/
def cubicCharCutoff (B : ℝ) : ℝ :=
  (Real.log B) ^ 10

/-- The full cubic-character partial sum
`S_B(m) = ∑_{7 ≤ p ≤ B^(1/10), p ≡ 1 (mod 3)} a_p(m) / p`. -/
def cubicCharSum (B : ℝ) (m : ℤ) : ℝ :=
  ∑ p ∈ (Finset.Icc 7 ⌊B ^ (1 / 10 : ℝ)⌋₊).filter (fun p : ℕ => p.Prime ∧ p % 3 = 1),
    cubicTrace p m / (p : ℝ)

/-- The small-prime cubic-character partial sum
`S_{1,B}(m) = ∑_{7 ≤ p ≤ Z_1(B), p ≡ 1 (mod 3)} a_p(m) / p`. -/
def cubicCharS1 (B : ℝ) (m : ℤ) : ℝ :=
  ∑ p ∈ (Finset.Icc 7 ⌊cubicCharCutoff B⌋₊).filter (fun p : ℕ => p.Prime ∧ p % 3 = 1),
    cubicTrace p m / (p : ℝ)

/-- The large-prime cubic-character partial sum
`S_{2,B}(m) = ∑_{Z_1(B) < p ≤ B^(1/10), p ≡ 1 (mod 3)} a_p(m) / p`. -/
def cubicCharS2 (B : ℝ) (m : ℤ) : ℝ :=
  ∑ p ∈ (Finset.Ioc ⌊cubicCharCutoff B⌋₊ ⌊B ^ (1 / 10 : ℝ)⌋₊).filter
      (fun p : ℕ => p.Prime ∧ p % 3 = 1),
    cubicTrace p m / (p : ℝ)

end Cl3SecondMoment
end
