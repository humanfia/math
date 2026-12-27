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
namespace Cl3DhN2Lattice

/-- Squarefree product `R_-(D, s, D₁)` of primes `q ≤ D₁` with `q ∤ 2s` and `q² ∣ D` (Lemma 6.2). -/
def sqFactorBelow (D s : ℕ) (D₁ : ℝ) : ℕ :=
  (D.primeFactors.filter (fun q : ℕ => (q : ℝ) ≤ D₁ ∧ ¬ q ∣ 2 * s ∧ q ^ 2 ∣ D)).prod id

/-- Squarefree product `R_+(D, s, D₁)` of primes `p > D₁` with `p ∤ 2s` and `p² ∣ D` (Lemma 6.2). -/
def sqFactorAbove (D s : ℕ) (D₁ : ℝ) : ℕ :=
  (D.primeFactors.filter (fun p : ℕ => D₁ < (p : ℝ) ∧ ¬ p ∣ 2 * s ∧ p ^ 2 ∣ D)).prod id

end Cl3DhN2Lattice
end
