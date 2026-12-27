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
import Formal.Cl3SecondMoment.D_arith_funcs

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private def swap23 (τ : LocalType) : LocalType :=
  { τ with b2 := τ.b3, b3 := τ.b2, f2 := τ.f3, f3 := τ.f2 }

private def swap34 (τ : LocalType) : LocalType :=
  { τ with b3 := τ.b4, b4 := τ.b3, f3 := τ.f4, f4 := τ.f3 }

private lemma swap23_bs (τ : LocalType) : (swap23 τ).bs = τ.bs := by
  simp only [LocalType.bs, swap23]
  omega

private lemma swap23_m (τ : LocalType) : (swap23 τ).m = τ.m := by
  rw [LocalType.m, LocalType.m, swap23_bs]
  rfl

private lemma swap23_eMid (τ : LocalType) : (swap23 τ).eMid = τ.eMid := by
  simp only [LocalType.eMid, LocalType.e2, LocalType.e3, LocalType.e4, swap23, median3]
  omega

private lemma swap23_isValid {p : ℕ} {τ : LocalType} (hτ : τ.IsValid p) :
    (swap23 τ).IsValid p :=
  { prime := hτ.prime
    e_pos := hτ.e_pos
    a_le := hτ.a_le
    b2_le := hτ.b3_le
    b3_le := hτ.b2_le
    b4_le := hτ.b4_le
    f2_le := hτ.f3_le
    f3_le := hτ.f2_le
    f4_le := hτ.f4_le
    extra_imp := fun h => by
      obtain ⟨h2, h3, h4⟩ := hτ.extra_imp h
      exact ⟨h3, h2, h4⟩
    m_le := by rw [swap23_m]; exact hτ.m_le
    eq_of_m_lt := by rw [swap23_m, swap23_bs]; exact hτ.eq_of_m_lt
    cond2_2 := hτ.cond2_3
    cond2_3 := hτ.cond2_2
    cond2_4 := by
      intro h
      have h' : min (τ.b4 + τ.f2 + τ.f3) (τ.a + 2 * τ.f4) < τ.e := by
        simp only [swap23] at h
        omega
      have heq := hτ.cond2_4 h'
      simp only [swap23]
      omega
    odd_prime := by rw [swap23_bs]; exact hτ.odd_prime }

private lemma swap34_bs (τ : LocalType) : (swap34 τ).bs = τ.bs := by
  simp only [LocalType.bs, swap34]
  omega

private lemma swap34_m (τ : LocalType) : (swap34 τ).m = τ.m := by
  rw [LocalType.m, LocalType.m, swap34_bs]
  rfl

private lemma swap34_eMid (τ : LocalType) : (swap34 τ).eMid = τ.eMid := by
  simp only [LocalType.eMid, LocalType.e2, LocalType.e3, LocalType.e4, swap34, median3]
  omega

private lemma swap34_isValid {p : ℕ} {τ : LocalType} (hτ : τ.IsValid p) :
    (swap34 τ).IsValid p :=
  { prime := hτ.prime
    e_pos := hτ.e_pos
    a_le := hτ.a_le
    b2_le := hτ.b2_le
    b3_le := hτ.b4_le
    b4_le := hτ.b3_le
    f2_le := hτ.f2_le
    f3_le := hτ.f4_le
    f4_le := hτ.f3_le
    extra_imp := fun h => by
      obtain ⟨h2, h3, h4⟩ := hτ.extra_imp h
      exact ⟨h2, h4, h3⟩
    m_le := by rw [swap34_m]; exact hτ.m_le
    eq_of_m_lt := by rw [swap34_m, swap34_bs]; exact hτ.eq_of_m_lt
    cond2_2 := by
      intro h
      have h' : min (τ.b2 + τ.f3 + τ.f4) (τ.a + 2 * τ.f2) < τ.e := by
        simp only [swap34] at h
        omega
      have heq := hτ.cond2_2 h'
      simp only [swap34]
      omega
    cond2_3 := hτ.cond2_4
    cond2_4 := hτ.cond2_3
    odd_prime := by rw [swap34_bs]; exact hτ.odd_prime }

private lemma exists_sorted_equiv {p : ℕ} {τ : LocalType} (hτ : τ.IsValid p) :
    ∃ τ' : LocalType, τ'.IsValid p ∧ τ'.f2 ≤ τ'.f3 ∧ τ'.f3 ≤ τ'.f4 ∧
      τ'.e = τ.e ∧ τ'.a = τ.a ∧ τ'.eMid = τ.eMid ∧
      τ'.f2 + τ'.f3 + τ'.f4 = τ.f2 + τ.f3 + τ.f4 := by
  have step1 : ∃ τ1 : LocalType, τ1.IsValid p ∧ τ1.f2 ≤ τ1.f3 ∧
      τ1.e = τ.e ∧ τ1.a = τ.a ∧ τ1.eMid = τ.eMid ∧
      τ1.f2 + τ1.f3 + τ1.f4 = τ.f2 + τ.f3 + τ.f4 := by
    rcases le_total τ.f2 τ.f3 with h | h
    · exact ⟨τ, hτ, h, rfl, rfl, rfl, rfl⟩
    · exact ⟨swap23 τ, swap23_isValid hτ, h, rfl, rfl, swap23_eMid τ, by simp [swap23]; omega⟩
  obtain ⟨τ1, hτ1, h1_23, h1e, h1a, h1m, h1f⟩ := step1
  have step2 : ∃ τ2 : LocalType, τ2.IsValid p ∧ τ2.f2 ≤ τ2.f4 ∧ τ2.f3 ≤ τ2.f4 ∧
      τ2.e = τ1.e ∧ τ2.a = τ1.a ∧ τ2.eMid = τ1.eMid ∧
      τ2.f2 + τ2.f3 + τ2.f4 = τ1.f2 + τ1.f3 + τ1.f4 := by
    rcases le_total τ1.f3 τ1.f4 with h | h
    · exact ⟨τ1, hτ1, le_trans h1_23 h, h, rfl, rfl, rfl, rfl⟩
    · exact ⟨swap34 τ1, swap34_isValid hτ1, h1_23, h, rfl, rfl, swap34_eMid τ1,
        by simp [swap34]; omega⟩
  obtain ⟨τ2, hτ2, h2_24, h2_34, h2e, h2a, h2m, h2f⟩ := step2
  rcases le_total τ2.f2 τ2.f3 with h | h
  · exact ⟨τ2, hτ2, h, h2_34, by omega, by omega, by omega, by omega⟩
  · exact ⟨swap23 τ2, swap23_isValid hτ2, h, h2_24,
      by simp [swap23]; omega, by simp [swap23]; omega,
      by rw [swap23_eMid]; omega, by simp [swap23]; omega⟩

private theorem s3_bound_case1_sorted {p : ℕ} {τ : LocalType} (hτ : τ.IsValid p)
    (heMid : 1 ≤ τ.eMid) (hf23 : τ.f2 ≤ τ.f3) (hf34 : τ.f3 ≤ τ.f4) :
    (τ.e : ℤ) ≤
        6 * ((τ.a : ℤ) + (τ.f2 : ℤ) + (τ.f3 : ℤ) + (τ.f4 : ℤ) + 2 * (τ.eMid : ℤ) - (τ.e : ℤ)) ∧
      1 ≤ (τ.a : ℤ) + (τ.f2 : ℤ) + (τ.f3 : ℤ) + (τ.f4 : ℤ) + 2 * (τ.eMid : ℤ) - (τ.e : ℤ) ∧
      (2 < p →
        (τ.a : ℤ) + (τ.f2 : ℤ) + (τ.f3 : ℤ) + (τ.f4 : ℤ) + 2 * (τ.eMid : ℤ) - (τ.e : ℤ) ≠ 1) := by
  have heMid_eq : τ.eMid = τ.e - τ.a - 2 * τ.f3 := by
    simp only [LocalType.eMid, LocalType.e2, LocalType.e3, LocalType.e4, median3]
    omega
  have he_eq : τ.e = τ.a + 2 * τ.f3 + τ.eMid := by omega
  have hcond2 : τ.b2 + τ.f3 + τ.f4 = τ.a + 2 * τ.f2 := by
    apply hτ.cond2_2
    omega
  have hcond3 : τ.b3 + τ.f2 + τ.f4 = τ.a + 2 * τ.f3 := by
    apply hτ.cond2_3
    omega
  have hs3_ge1 :
      1 ≤ (τ.a : ℤ) + (τ.f2 : ℤ) + (τ.f3 : ℤ) + (τ.f4 : ℤ) + 2 * (τ.eMid : ℤ) - (τ.e : ℤ) := by
    omega
  by_cases ha : 3 * τ.a ≤ τ.e
  · refine ⟨by omega, hs3_ge1, ?_⟩
    intro hp hs1
    have heMid1 : τ.eMid = 1 := by omega
    have hf20 : τ.f2 = 0 := by omega
    have hf43 : τ.f4 = τ.f3 := by omega
    have ha_le1 : τ.a ≤ 1 := by omega
    have hf30 : τ.f3 = 0 := by omega
    have ha0 : τ.a = 0 := by omega
    have he1 : τ.e = 1 := by omega
    have hbs0 : τ.bs = 0 := by
      have hm_lt : τ.m < τ.e := by
        simp only [LocalType.m]
        omega
      have heq := hτ.eq_of_m_lt hm_lt
      omega
    exact hτ.odd_prime hp (by simp [he1, ha0, hbs0])
  · have hm_le : τ.m ≤ τ.e := hτ.m_le
    have hbs_le : τ.b2 + τ.b3 + τ.b4 ≤ τ.e := by
      simp only [LocalType.m, LocalType.bs] at hm_le
      omega
    have hcond4_ge : τ.e ≤ τ.b4 + τ.f2 + τ.f3 := by
      by_contra hlt
      have hmin : min (τ.b4 + τ.f2 + τ.f3) (τ.a + 2 * τ.f4) < τ.e := by omega
      have hcond4 := hτ.cond2_4 hmin
      omega
    have he_pos : 1 ≤ τ.e := hτ.e_pos
    refine ⟨by omega, hs3_ge1, ?_⟩
    intro _ hs1
    omega

theorem s3_bound_case1 {p : ℕ} {τ : LocalType} (hτ : τ.IsValid p) (heMid : 1 ≤ τ.eMid) :
    (τ.e : ℤ) ≤
        6 * ((τ.a : ℤ) + (τ.f2 : ℤ) + (τ.f3 : ℤ) + (τ.f4 : ℤ) + 2 * (τ.eMid : ℤ) - (τ.e : ℤ)) ∧
      1 ≤ (τ.a : ℤ) + (τ.f2 : ℤ) + (τ.f3 : ℤ) + (τ.f4 : ℤ) + 2 * (τ.eMid : ℤ) - (τ.e : ℤ) ∧
      (2 < p →
        (τ.a : ℤ) + (τ.f2 : ℤ) + (τ.f3 : ℤ) + (τ.f4 : ℤ) + 2 * (τ.eMid : ℤ) - (τ.e : ℤ) ≠ 1) := by
  obtain ⟨τ', hτ', hf23, hf34, he, ha, heMid', hfsum⟩ := exists_sorted_equiv hτ
  obtain ⟨h1, h2, h3⟩ := s3_bound_case1_sorted hτ' (by omega) hf23 hf34
  refine ⟨by omega, by omega, fun hp => ?_⟩
  have hne := h3 hp
  omega

end Cl3SecondMoment
end
