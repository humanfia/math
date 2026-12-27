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
import Formal.Cl3SecondMoment.D_local_type
import Formal.Cl3SecondMoment.L5_2a
import Formal.Cl3SecondMoment.D_arith_funcs

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

theorem s2_eq_one_iff {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (τ : LocalType) :
    (τ.IsValid p ∧ τ.s2 = 1) ↔
      τ = { e := 1, a := 1, b2 := 0, b3 := 0, b4 := 1, f2 := 0, f3 := 0, f4 := 1, extra := 0 } ∨
      τ = { e := 1, a := 1, b2 := 0, b3 := 1, b4 := 0, f2 := 0, f3 := 1, f4 := 0, extra := 0 } ∨
      τ = { e := 1, a := 1, b2 := 1, b3 := 0, b4 := 0, f2 := 1, f3 := 0, f4 := 0, extra := 0 } ∨
      τ = { e := 2, a := 0, b2 := 0, b3 := 0, b4 := 0, f2 := 1, f3 := 1, f4 := 1, extra := 0 } ∨
      τ = { e := 2, a := 0, b2 := 0, b3 := 0, b4 := 0, f2 := 1, f3 := 1, f4 := 2, extra := 0 } ∨
      τ = { e := 2, a := 0, b2 := 0, b3 := 0, b4 := 0, f2 := 1, f3 := 2, f4 := 1, extra := 0 } ∨
      τ = { e := 2, a := 0, b2 := 0, b3 := 0, b4 := 0, f2 := 2, f3 := 1, f4 := 1, extra := 0 } := by
  constructor
  · rintro ⟨hτ, hs2⟩
    have hlb := (s2_ge_ceil_half hτ).1
    rw [hs2] at hlb
    have he_pos := hτ.e_pos
    have ha_le := hτ.a_le
    rcases τ with ⟨e, a, b2, b3, b4, f2, f3, f4, extra⟩
    dsimp only at hlb he_pos ha_le
    obtain rfl : extra = 0 := by omega
    have hea : (e = 1 ∧ a = 0) ∨ (e = 1 ∧ a = 1) ∨ (e = 2 ∧ a = 0) := by omega
    rcases hea with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hbs : b2 + b3 + b4 = 0 := by
        have := hτ.eq_of_m_lt (by simp [LocalType.m])
        simpa [LocalType.bs] using this.symm
      exact absurd (by simp [LocalType.bs, hbs]) (hτ.odd_prime hp2)
    · have hm_le : min 3 (b2 + b3 + b4) ≤ 1 := by
        simpa [LocalType.m, LocalType.bs] using hτ.m_le
      have heq_m : min 3 (b2 + b3 + b4) < 1 → 3 = b2 + b3 + b4 := by
        simpa [LocalType.m, LocalType.bs] using hτ.eq_of_m_lt
      have hbs : b2 + b3 + b4 = 1 := by
        by_contra h
        have := heq_m (by omega)
        omega
      have h2 : 1 ≤ b2 + f3 + f4 := by
        by_contra h
        have := hτ.cond2_2 (by dsimp; omega)
        dsimp at this; omega
      have h3 : 1 ≤ b3 + f2 + f4 := by
        by_contra h
        have := hτ.cond2_3 (by dsimp; omega)
        dsimp at this; omega
      have h4 : 1 ≤ b4 + f2 + f3 := by
        by_contra h
        have := hτ.cond2_4 (by dsimp; omega)
        dsimp at this; omega
      have hf2_le : f2 ≤ 1 := hτ.f2_le
      have hf3_le : f3 ≤ 1 := hτ.f3_le
      have hf4_le : f4 ≤ 1 := hτ.f4_le
      have hf : (f2 = 0 ∧ f3 = 0 ∧ f4 = 1) ∨ (f2 = 0 ∧ f3 = 1 ∧ f4 = 0) ∨
          (f2 = 1 ∧ f3 = 0 ∧ f4 = 0) := by
        interval_cases f2 <;> interval_cases f3 <;> interval_cases f4 <;>
          first
          | omega
          | (simp only [LocalType.s2, LocalType.fMid, LocalType.eMid, LocalType.e2, LocalType.e3,
              LocalType.e4, median3] at hs2; exact absurd hs2 (by decide))
      rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · obtain ⟨rfl, rfl, rfl⟩ : b2 = 0 ∧ b3 = 0 ∧ b4 = 1 := by omega
        simp
      · obtain ⟨rfl, rfl, rfl⟩ : b2 = 0 ∧ b3 = 1 ∧ b4 = 0 := by omega
        simp
      · obtain ⟨rfl, rfl, rfl⟩ : b2 = 1 ∧ b3 = 0 ∧ b4 = 0 := by omega
        simp
    · have hbs : b2 + b3 + b4 = 0 := by
        have := hτ.eq_of_m_lt (by simp [LocalType.m])
        simpa [LocalType.bs] using this.symm
      obtain ⟨rfl, rfl, rfl⟩ : b2 = 0 ∧ b3 = 0 ∧ b4 = 0 := by omega
      have hf2_pos : 1 ≤ f2 := by
        by_contra h
        have hf20 : f2 = 0 := by omega
        have hsum := hτ.cond2_2 (by simp [hf20])
        simp only [hf20] at hsum
        have hf30 : f3 = 0 := by omega
        have hf40 : f4 = 0 := by omega
        rw [hf20, hf30, hf40] at hs2
        exact absurd hs2 (by decide)
      have hf3_pos : 1 ≤ f3 := by
        by_contra h
        have hf30 : f3 = 0 := by omega
        have hsum := hτ.cond2_3 (by simp [hf30])
        simp only [hf30] at hsum
        have hf20 : f2 = 0 := by omega
        have hf40 : f4 = 0 := by omega
        rw [hf20, hf30, hf40] at hs2
        exact absurd hs2 (by decide)
      have hf4_pos : 1 ≤ f4 := by
        by_contra h
        have hf40 : f4 = 0 := by omega
        have hsum := hτ.cond2_4 (by simp [hf40])
        simp only [hf40] at hsum
        have hf20 : f2 = 0 := by omega
        have hf30 : f3 = 0 := by omega
        rw [hf20, hf30, hf40] at hs2
        exact absurd hs2 (by decide)
      have hf2_le : f2 ≤ 2 := hτ.f2_le
      have hf3_le : f3 ≤ 2 := hτ.f3_le
      have hf4_le : f4 ≤ 2 := hτ.f4_le
      interval_cases f2 <;> interval_cases f3 <;> interval_cases f4 <;>
        first
        | (simp; done)
        | (exact absurd hs2 (by decide))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      refine ⟨{
        prime := hp
        e_pos := by decide
        a_le := by decide
        b2_le := by decide
        b3_le := by decide
        b4_le := by decide
        f2_le := by decide
        f3_le := by decide
        f4_le := by decide
        extra_imp := by decide
        m_le := by decide
        eq_of_m_lt := by decide
        cond2_2 := by decide
        cond2_3 := by decide
        cond2_4 := by decide
        odd_prime := fun _ => by decide
      }, by decide⟩

end Cl3SecondMoment
end
