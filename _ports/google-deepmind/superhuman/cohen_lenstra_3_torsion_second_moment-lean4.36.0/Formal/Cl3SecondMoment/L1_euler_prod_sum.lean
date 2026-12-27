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

theorem spec_sum_eq_euler_prod
    {α : ℕ → Type*}
    (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p)
    (T : (p : ℕ) → Finset (α p))
    (w : (p : ℕ) → α p → ℝ)
    (hw : ∀ p ∈ P, ∀ t ∈ T p, 0 ≤ w p t) :
    (∑ x ∈ P.powerset.sigma (fun Q : Finset ℕ => Q.pi T),
        ∏ p ∈ x.1.attach, w p.1 (x.2 p.1 p.2) =
      ∏ p ∈ P, (1 + ∑ t ∈ T p, w p t)) ∧
    ∏ p ∈ P, (1 + ∑ t ∈ T p, w p t) ≤ Real.exp (∑ p ∈ P, ∑ t ∈ T p, w p t) := by
  constructor
  · rw [Finset.sum_sigma, Finset.prod_one_add]
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [Finset.prod_sum]
  · have hS : ∀ p ∈ P, (0 : ℝ) ≤ ∑ t ∈ T p, w p t :=
      fun p hp => Finset.sum_nonneg fun t ht => hw p hp t ht
    have key : ∀ s : Finset ℕ, (∀ p ∈ s, (0 : ℝ) ≤ ∑ t ∈ T p, w p t) →
        ∏ p ∈ s, (1 + ∑ t ∈ T p, w p t) ≤
          Real.exp (∑ p ∈ s, ∑ t ∈ T p, w p t) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          intro _
          simp [Finset.prod_empty, Finset.sum_empty, Real.exp_zero]
      | insert a s ha ih =>
          intro hs
          have hs' : ∀ p ∈ s, (0 : ℝ) ≤ ∑ t ∈ T p, w p t :=
            fun p hp => hs p (Finset.mem_insert_of_mem hp)
          have h1 : 1 + ∑ t ∈ T a, w a t ≤ Real.exp (∑ t ∈ T a, w a t) := by
            have h := Real.add_one_le_exp (∑ t ∈ T a, w a t)
            linarith
          have h2 : (0 : ℝ) ≤ ∏ p ∈ s, (1 + ∑ t ∈ T p, w p t) :=
            Finset.prod_nonneg fun p hp => add_nonneg zero_le_one (hs' p hp)
          rw [Finset.prod_insert ha, Finset.sum_insert ha, Real.exp_add]
          exact mul_le_mul h1 (ih hs') h2 (Real.exp_pos _).le
    exact key P hS

end Cl3SecondMoment
end
