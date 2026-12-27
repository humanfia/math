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
import Formal.Cl3SecondMoment.L5_3b
import Formal.Cl3SecondMoment.D_arith_funcs

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private def swap23 (τ : LocalType) : LocalType :=
  { τ with b2 := τ.b3, b3 := τ.b2, f2 := τ.f3, f3 := τ.f2 }

private def swap34 (τ : LocalType) : LocalType :=
  { τ with b3 := τ.b4, b4 := τ.b3, f3 := τ.f4, f4 := τ.f3 }

private lemma swap23_inv (τ : LocalType) : swap23 (swap23 τ) = τ := by
  cases τ; rfl

private lemma swap34_inv (τ : LocalType) : swap34 (swap34 τ) = τ := by
  cases τ; rfl

private lemma swap23_bs (τ : LocalType) : (swap23 τ).bs = τ.bs := by
  simp only [LocalType.bs, swap23]; omega

private lemma swap23_m (τ : LocalType) : (swap23 τ).m = τ.m := by
  unfold LocalType.m
  rw [swap23_bs]
  rfl

private lemma swap34_bs (τ : LocalType) : (swap34 τ).bs = τ.bs := by
  simp only [LocalType.bs, swap34]; omega

private lemma swap34_m (τ : LocalType) : (swap34 τ).m = τ.m := by
  unfold LocalType.m
  rw [swap34_bs]
  rfl

private lemma swap23_isValid {p : ℕ} {τ : LocalType} (h : τ.IsValid p) :
    (swap23 τ).IsValid p where
  prime := h.prime
  e_pos := h.e_pos
  a_le := h.a_le
  b2_le := h.b3_le
  b3_le := h.b2_le
  b4_le := h.b4_le
  f2_le := h.f3_le
  f3_le := h.f2_le
  f4_le := h.f4_le
  extra_imp := fun hx => by
    obtain ⟨h2, h3, h4⟩ := h.extra_imp hx
    exact ⟨h3, h2, h4⟩
  m_le := by
    rw [swap23_m]
    exact h.m_le
  eq_of_m_lt := fun hlt => by
    rw [swap23_m] at hlt
    rw [swap23_bs]
    exact h.eq_of_m_lt hlt
  cond2_2 := h.cond2_3
  cond2_3 := h.cond2_2
  cond2_4 := fun hlt => by
    simp only [swap23] at hlt ⊢
    rw [add_assoc, add_comm τ.f3 τ.f2, ← add_assoc] at hlt ⊢
    exact h.cond2_4 hlt
  odd_prime := fun hp2 => by
    change (τ.e, τ.a, (swap23 τ).bs) ≠ (1, 0, 0)
    rw [swap23_bs]
    exact h.odd_prime hp2

private lemma swap34_isValid {p : ℕ} {τ : LocalType} (h : τ.IsValid p) :
    (swap34 τ).IsValid p where
  prime := h.prime
  e_pos := h.e_pos
  a_le := h.a_le
  b2_le := h.b2_le
  b3_le := h.b4_le
  b4_le := h.b3_le
  f2_le := h.f2_le
  f3_le := h.f4_le
  f4_le := h.f3_le
  extra_imp := fun hx => by
    obtain ⟨h2, h3, h4⟩ := h.extra_imp hx
    exact ⟨h2, h4, h3⟩
  m_le := by
    rw [swap34_m]
    exact h.m_le
  eq_of_m_lt := fun hlt => by
    rw [swap34_m] at hlt
    rw [swap34_bs]
    exact h.eq_of_m_lt hlt
  cond2_2 := fun hlt => by
    simp only [swap34] at hlt ⊢
    rw [add_assoc, add_comm τ.f4 τ.f3, ← add_assoc] at hlt ⊢
    exact h.cond2_2 hlt
  cond2_3 := h.cond2_4
  cond2_4 := h.cond2_3
  odd_prime := fun hp2 => by
    change (τ.e, τ.a, (swap34 τ).bs) ≠ (1, 0, 0)
    rw [swap34_bs]
    exact h.odd_prime hp2

private lemma swap23_s3 (τ : LocalType) : (swap23 τ).s3 = τ.s3 := by
  have heMid : (swap23 τ).eMid = τ.eMid := by
    simp only [LocalType.eMid, LocalType.e2, LocalType.e3, LocalType.e4, swap23, median3]
    omega
  unfold LocalType.s3
  rw [heMid]
  simp only [swap23]
  omega

private lemma swap34_s3 (τ : LocalType) : (swap34 τ).s3 = τ.s3 := by
  have heMid : (swap34 τ).eMid = τ.eMid := by
    simp only [LocalType.eMid, LocalType.e2, LocalType.e3, LocalType.e4, swap34, median3]
    omega
  unfold LocalType.s3
  rw [heMid]
  simp only [swap34]
  omega

private lemma forall_of_sorted {P : LocalType → Prop}
    (h23 : ∀ τ, P (swap23 τ) → P τ)
    (h34 : ∀ τ, P (swap34 τ) → P τ)
    (hsort : ∀ τ, τ.f2 ≤ τ.f3 → τ.f3 ≤ τ.f4 → P τ) :
    ∀ τ, P τ := by
  intro τ
  by_cases h1 : τ.f2 ≤ τ.f3
  · by_cases h2 : τ.f3 ≤ τ.f4
    · exact hsort τ h1 h2
    · apply h34
      by_cases h3 : τ.f2 ≤ τ.f4
      · exact hsort _ (by simpa [swap34] using h3) (by simp [swap34]; omega)
      · apply h23
        exact hsort _ (by simp [swap23, swap34]; omega) (by simp [swap23, swap34]; omega)
  · apply h23
    have h1' : τ.f3 ≤ τ.f2 := by omega
    by_cases h2 : τ.f2 ≤ τ.f4
    · exact hsort _ (by simpa [swap23] using h1') (by simpa [swap23] using h2)
    · apply h34
      by_cases h3 : τ.f3 ≤ τ.f4
      · exact hsort _ (by simp [swap23, swap34]; omega) (by simp [swap23, swap34]; omega)
      · apply h23
        exact hsort _ (by simp [swap23, swap34]; omega) (by simp [swap23, swap34]; omega)

private def F1Set : Set LocalType :=
  {τ : LocalType | τ.extra = 0 ∧ τ.e = 1 ∧ τ.a = 1 ∧
    ((τ.b2 = 1 ∧ τ.f2 = 1 ∧ τ.b3 = 0 ∧ τ.f3 = 0 ∧ τ.b4 = 0 ∧ τ.f4 = 0) ∨
     (τ.b3 = 1 ∧ τ.f3 = 1 ∧ τ.b2 = 0 ∧ τ.f2 = 0 ∧ τ.b4 = 0 ∧ τ.f4 = 0) ∨
     (τ.b4 = 1 ∧ τ.f4 = 1 ∧ τ.b2 = 0 ∧ τ.f2 = 0 ∧ τ.b3 = 0 ∧ τ.f3 = 0))}

private def F2Set : Set LocalType :=
  {τ : LocalType | τ.extra = 0 ∧ τ.e = 2 ∧ τ.a = 0 ∧
    τ.b2 = 0 ∧ τ.b3 = 0 ∧ τ.b4 = 0 ∧
    τ.f2 = 1 ∧ τ.f3 = 1 ∧ τ.f4 = 1}

private def F3Set : Set LocalType :=
  {τ : LocalType | τ.extra = 0 ∧ τ.e = 3 ∧ τ.a = 1 ∧
    τ.b2 ∈ ({1, 2, 3} : Set ℕ) ∧ τ.b3 ∈ ({1, 2, 3} : Set ℕ) ∧
    τ.b4 ∈ ({1, 2, 3} : Set ℕ) ∧
    τ.f2 = 1 ∧ τ.f3 = 1 ∧ τ.f4 = 1}

private def F4Set : Set LocalType :=
  {τ : LocalType | τ.extra = 0 ∧ τ.e = 6 ∧ τ.a = 2 ∧
    ((τ.f2 = 1 ∧ τ.b2 = 0 ∧
      τ.f3 = 2 ∧ τ.b3 ∈ ({3, 4, 5, 6} : Set ℕ) ∧
      τ.f4 = 2 ∧ τ.b4 ∈ ({3, 4, 5, 6} : Set ℕ)) ∨
     (τ.f3 = 1 ∧ τ.b3 = 0 ∧
      τ.f2 = 2 ∧ τ.b2 ∈ ({3, 4, 5, 6} : Set ℕ) ∧
      τ.f4 = 2 ∧ τ.b4 ∈ ({3, 4, 5, 6} : Set ℕ)) ∨
     (τ.f4 = 1 ∧ τ.b4 = 0 ∧
      τ.f2 = 2 ∧ τ.b2 ∈ ({3, 4, 5, 6} : Set ℕ) ∧
      τ.f3 = 2 ∧ τ.b3 ∈ ({3, 4, 5, 6} : Set ℕ)))}

private lemma mem_families_of_swap23 {τ : LocalType}
    (h : swap23 τ ∈ F1Set ∨ swap23 τ ∈ F2Set ∨ swap23 τ ∈ F3Set ∨ swap23 τ ∈ F4Set) :
    τ ∈ F1Set ∨ τ ∈ F2Set ∨ τ ∈ F3Set ∨ τ ∈ F4Set := by
  rcases h with h | h | h | h
  · left
    rcases h with ⟨hex, he, ha, h1 | h2 | ⟨hb4, hf4, hb3, hf3, hb2, hf2⟩⟩
    · exact ⟨hex, he, ha, Or.inr (Or.inl h1)⟩
    · exact ⟨hex, he, ha, Or.inl h2⟩
    · exact ⟨hex, he, ha, Or.inr (Or.inr ⟨hb4, hf4, hb2, hf2, hb3, hf3⟩)⟩
  · right; left
    rcases h with ⟨hex, he, ha, hb3, hb2, hb4, hf3, hf2, hf4⟩
    exact ⟨hex, he, ha, hb2, hb3, hb4, hf2, hf3, hf4⟩
  · right; right; left
    rcases h with ⟨hex, he, ha, hb3, hb2, hb4, hf3, hf2, hf4⟩
    exact ⟨hex, he, ha, hb2, hb3, hb4, hf2, hf3, hf4⟩
  · right; right; right
    rcases h with ⟨hex, he, ha, h1 | h2 | ⟨hf4, hb4, hf3, hb3, hf2, hb2⟩⟩
    · exact ⟨hex, he, ha, Or.inr (Or.inl h1)⟩
    · exact ⟨hex, he, ha, Or.inl h2⟩
    · exact ⟨hex, he, ha, Or.inr (Or.inr ⟨hf4, hb4, hf2, hb2, hf3, hb3⟩)⟩

private lemma mem_families_of_swap34 {τ : LocalType}
    (h : swap34 τ ∈ F1Set ∨ swap34 τ ∈ F2Set ∨ swap34 τ ∈ F3Set ∨ swap34 τ ∈ F4Set) :
    τ ∈ F1Set ∨ τ ∈ F2Set ∨ τ ∈ F3Set ∨ τ ∈ F4Set := by
  rcases h with h | h | h | h
  · left
    rcases h with ⟨hex, he, ha, ⟨hb2, hf2, hb4, hf4, hb3, hf3⟩ | h2 | h3⟩
    · exact ⟨hex, he, ha, Or.inl ⟨hb2, hf2, hb3, hf3, hb4, hf4⟩⟩
    · exact ⟨hex, he, ha, Or.inr (Or.inr h2)⟩
    · exact ⟨hex, he, ha, Or.inr (Or.inl h3)⟩
  · right; left
    rcases h with ⟨hex, he, ha, hb2, hb4, hb3, hf2, hf4, hf3⟩
    exact ⟨hex, he, ha, hb2, hb3, hb4, hf2, hf3, hf4⟩
  · right; right; left
    rcases h with ⟨hex, he, ha, hb2, hb4, hb3, hf2, hf4, hf3⟩
    exact ⟨hex, he, ha, hb2, hb3, hb4, hf2, hf3, hf4⟩
  · right; right; right
    rcases h with ⟨hex, he, ha, ⟨hf2, hb2, hf4, hb4, hf3, hb3⟩ | h2 | h3⟩
    · exact ⟨hex, he, ha, Or.inl ⟨hf2, hb2, hf3, hb3, hf4, hb4⟩⟩
    · exact ⟨hex, he, ha, Or.inr (Or.inr h2)⟩
    · exact ⟨hex, he, ha, Or.inr (Or.inl h3)⟩

private lemma s3_eq_one_sorted {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (τ : LocalType) (h23 : τ.f2 ≤ τ.f3) (h34 : τ.f3 ≤ τ.f4)
    (hτ : τ.IsValid p) (hs3 : τ.s3 = 1) :
    τ ∈ F1Set ∨ τ ∈ F2Set ∨ τ ∈ F3Set ∨ τ ∈ F4Set := by
  have h53 := ((s3_ge_ceil_sixth hp).2 hp2).1 τ hτ hs3
  have hex : τ.extra = 0 := h53.1
  have hea := h53.2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hea
  have heMid : τ.eMid = τ.e3 := by
    unfold LocalType.eMid LocalType.e2 LocalType.e3 LocalType.e4 median3
    omega
  have hs3' : τ.a + τ.f2 + τ.f3 + τ.f4 + 2 * (τ.e - τ.a - 2 * τ.f3) = τ.e + 1 := by
    have h := hs3
    unfold LocalType.s3 at h
    rw [heMid, hex] at h
    unfold LocalType.e3 at h
    omega
  have hb2 := hτ.b2_le
  have hb3 := hτ.b3_le
  have hb4 := hτ.b4_le
  have hm_le : min (3 * τ.a) (τ.b2 + τ.b3 + τ.b4) ≤ τ.e := hτ.m_le
  have hm_eq : min (3 * τ.a) (τ.b2 + τ.b3 + τ.b4) < τ.e → 3 * τ.a = τ.b2 + τ.b3 + τ.b4 :=
    hτ.eq_of_m_lt
  have hc2 := hτ.cond2_2
  have hc3 := hτ.cond2_3
  have hc4 := hτ.cond2_4
  rcases hea with ⟨he, ha⟩ | ⟨he, ha⟩ | ⟨he, ha⟩ | ⟨he, ha⟩
  · -- Case (1, 1)
    have hf : τ.f2 = 0 ∧ τ.f3 = 0 ∧ τ.f4 = 1 := by omega
    have hbs : τ.b2 + τ.b3 + τ.b4 = 1 := by
      by_cases hlt : min (3 * τ.a) (τ.b2 + τ.b3 + τ.b4) < τ.e
      · have := hm_eq hlt; omega
      · omega
    have hb4_eq : τ.b4 = 1 := by
      by_cases hlt : min (τ.b4 + τ.f2 + τ.f3) (τ.a + 2 * τ.f4) < τ.e
      · have := hc4 hlt; omega
      · omega
    left
    exact ⟨hex, he, ha, Or.inr (Or.inr ⟨hb4_eq, hf.2.2, by omega, hf.1, by omega, hf.2.1⟩)⟩
  · -- Case (2, 0)
    have hbs : τ.b2 + τ.b3 + τ.b4 = 0 := by
      have := hm_eq (by omega)
      omega
    have hf_sum : τ.f2 + τ.f3 + τ.f4 = 3 := by omega
    have hf2_pos : 1 ≤ τ.f2 := by
      by_cases hlt : min (τ.b2 + τ.f3 + τ.f4) (τ.a + 2 * τ.f2) < τ.e
      · have := hc2 hlt; omega
      · omega
    right; left
    exact ⟨hex, he, ha, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · -- Case (3, 1)
    have hf_sum : τ.f2 + τ.f3 + τ.f4 = 3 := by omega
    have hf2_pos : 1 ≤ τ.f2 := by
      by_cases hlt : min (τ.b2 + τ.f3 + τ.f4) (τ.a + 2 * τ.f2) < τ.e
      · have := hc2 hlt; omega
      · omega
    have hf : τ.f2 = 1 ∧ τ.f3 = 1 ∧ τ.f4 = 1 := by omega
    have hb2_pos : 1 ≤ τ.b2 := by
      by_cases hlt : min (τ.b2 + τ.f3 + τ.f4) (τ.a + 2 * τ.f2) < τ.e
      · have := hc2 hlt; omega
      · omega
    have hb3_pos : 1 ≤ τ.b3 := by
      by_cases hlt : min (τ.b3 + τ.f2 + τ.f4) (τ.a + 2 * τ.f3) < τ.e
      · have := hc3 hlt; omega
      · omega
    have hb4_pos : 1 ≤ τ.b4 := by
      by_cases hlt : min (τ.b4 + τ.f2 + τ.f3) (τ.a + 2 * τ.f4) < τ.e
      · have := hc4 hlt; omega
      · omega
    right; right; left
    refine ⟨hex, he, ha, ?_, ?_, ?_, hf.1, hf.2.1, hf.2.2⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega
  · -- Case (6, 2)
    have hf_sum : τ.f2 + τ.f3 + τ.f4 = 5 := by omega
    have hf3_ge : 2 ≤ τ.f3 := by omega
    have hf2_b2 : τ.f2 = 1 ∧ τ.b2 = 0 := by
      by_cases hlt : min (τ.b2 + τ.f3 + τ.f4) (τ.a + 2 * τ.f2) < τ.e
      · have := hc2 hlt; omega
      · omega
    have hf34 : τ.f3 = 2 ∧ τ.f4 = 2 := by omega
    have hb3_ge : 3 ≤ τ.b3 := by
      by_cases hlt : min (τ.b3 + τ.f2 + τ.f4) (τ.a + 2 * τ.f3) < τ.e
      · have := hc3 hlt; omega
      · omega
    have hb4_ge : 3 ≤ τ.b4 := by
      by_cases hlt : min (τ.b4 + τ.f2 + τ.f3) (τ.a + 2 * τ.f4) < τ.e
      · have := hc4 hlt; omega
      · omega
    right; right; right
    refine ⟨hex, he, ha, Or.inl ⟨hf2_b2.1, hf2_b2.2, hf34.1, ?_, hf34.2, ?_⟩⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega

private lemma valid_F1_branch1 {p : ℕ} (hp : p.Prime) {τ : LocalType}
    (hex : τ.extra = 0) (he : τ.e = 1) (ha : τ.a = 1)
    (hb2 : τ.b2 = 1) (hf2 : τ.f2 = 1)
    (hb3 : τ.b3 = 0) (hf3 : τ.f3 = 0)
    (hb4 : τ.b4 = 0) (hf4 : τ.f4 = 0) :
    τ.IsValid p ∧ τ.s3 = 1 := by
  refine ⟨⟨hp, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    fun h => by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · unfold LocalType.m LocalType.bs; omega
  · intro hlt; simp only [LocalType.m, LocalType.bs] at hlt ⊢; omega
  · intro hlt; omega
  · intro hlt; omega
  · intro hlt; omega
  · intro _; simp [LocalType.bs, he, ha]
  · unfold LocalType.s3 LocalType.eMid LocalType.e2 LocalType.e3 LocalType.e4 median3; omega

private lemma valid_F4_branch1 {p : ℕ} (hp : p.Prime) {τ : LocalType}
    (hex : τ.extra = 0) (he : τ.e = 6) (ha : τ.a = 2)
    (hf2 : τ.f2 = 1) (hb2 : τ.b2 = 0)
    (hf3 : τ.f3 = 2) (hb3 : τ.b3 ∈ ({3, 4, 5, 6} : Set ℕ))
    (hf4 : τ.f4 = 2) (hb4 : τ.b4 ∈ ({3, 4, 5, 6} : Set ℕ)) :
    τ.IsValid p ∧ τ.s3 = 1 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb3 hb4
  refine ⟨⟨hp, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    fun h => by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · unfold LocalType.m LocalType.bs; omega
  · intro hlt; simp only [LocalType.m, LocalType.bs] at hlt ⊢; omega
  · intro hlt; omega
  · intro hlt; omega
  · intro hlt; omega
  · intro _; simp [LocalType.bs, he]
  · unfold LocalType.s3 LocalType.eMid LocalType.e2 LocalType.e3 LocalType.e4 median3; omega

private lemma valid_of_mem_families {p : ℕ} (hp : p.Prime) {τ : LocalType}
    (h : τ ∈ F1Set ∨ τ ∈ F2Set ∨ τ ∈ F3Set ∨ τ ∈ F4Set) :
    τ.IsValid p ∧ τ.s3 = 1 := by
  rcases h with h | h | h | h
  · -- F1Set
    rcases h with ⟨hex, he, ha, h1 | h2 | h3⟩
    · exact valid_F1_branch1 hp hex he ha h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2.1 h1.2.2.2.2.2
    · have h' := valid_F1_branch1 hp (τ := swap23 τ) hex he ha
        h2.1 h2.2.1 h2.2.2.1 h2.2.2.2.1 h2.2.2.2.2.1 h2.2.2.2.2.2
      rw [← swap23_inv τ]
      exact ⟨swap23_isValid h'.1, by rw [swap23_s3]; exact h'.2⟩
    · have h' := valid_F1_branch1 hp (τ := swap23 (swap34 τ)) hex he ha
        h3.1 h3.2.1 h3.2.2.1 h3.2.2.2.1 h3.2.2.2.2.1 h3.2.2.2.2.2
      have h'' : (swap34 τ).IsValid p ∧ (swap34 τ).s3 = 1 := by
        rw [← swap23_inv (swap34 τ)]
        exact ⟨swap23_isValid h'.1, by rw [swap23_s3]; exact h'.2⟩
      rw [← swap34_inv τ]
      exact ⟨swap34_isValid h''.1, by rw [swap34_s3]; exact h''.2⟩
  · -- F2Set
    rcases h with ⟨hex, he, ha, hb2, hb3, hb4, hf2, hf3, hf4⟩
    refine ⟨⟨hp, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      fun h => by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · unfold LocalType.m LocalType.bs; omega
    · intro hlt; simp only [LocalType.m, LocalType.bs] at hlt ⊢; omega
    · intro hlt; omega
    · intro hlt; omega
    · intro hlt; omega
    · intro _; simp [LocalType.bs, he]
    · unfold LocalType.s3 LocalType.eMid LocalType.e2 LocalType.e3 LocalType.e4 median3; omega
  · -- F3Set
    rcases h with ⟨hex, he, ha, hb2, hb3, hb4, hf2, hf3, hf4⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb2 hb3 hb4
    refine ⟨⟨hp, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      fun h => by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · unfold LocalType.m LocalType.bs; omega
    · intro hlt; simp only [LocalType.m, LocalType.bs] at hlt ⊢; omega
    · intro hlt; omega
    · intro hlt; omega
    · intro hlt; omega
    · intro _; simp [LocalType.bs, he]
    · unfold LocalType.s3 LocalType.eMid LocalType.e2 LocalType.e3 LocalType.e4 median3; omega
  · -- F4Set
    rcases h with ⟨hex, he, ha, h1 | h2 | h3⟩
    · exact valid_F4_branch1 hp hex he ha h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2.1 h1.2.2.2.2.2
    · have h' := valid_F4_branch1 hp (τ := swap23 τ) hex he ha
        h2.1 h2.2.1 h2.2.2.1 h2.2.2.2.1 h2.2.2.2.2.1 h2.2.2.2.2.2
      rw [← swap23_inv τ]
      exact ⟨swap23_isValid h'.1, by rw [swap23_s3]; exact h'.2⟩
    · have h' := valid_F4_branch1 hp (τ := swap23 (swap34 τ)) hex he ha
        h3.1 h3.2.1 h3.2.2.1 h3.2.2.2.1 h3.2.2.2.2.1 h3.2.2.2.2.2
      have h'' : (swap34 τ).IsValid p ∧ (swap34 τ).s3 = 1 := by
        rw [← swap23_inv (swap34 τ)]
        exact ⟨swap23_isValid h'.1, by rw [swap23_s3]; exact h'.2⟩
      rw [← swap34_inv τ]
      exact ⟨swap34_isValid h''.1, by rw [swap34_s3]; exact h''.2⟩

private def F1Finset : Finset LocalType :=
  {⟨1, 1, 1, 0, 0, 1, 0, 0, 0⟩,
   ⟨1, 1, 0, 1, 0, 0, 1, 0, 0⟩,
   ⟨1, 1, 0, 0, 1, 0, 0, 1, 0⟩}

private lemma coe_F1Finset : (F1Finset : Set LocalType) = F1Set := by
  ext ⟨e, a, b2, b3, b4, f2, f3, f4, extra⟩
  simp only [F1Finset, F1Set, Finset.coe_insert, Finset.coe_singleton,
    Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, LocalType.mk.injEq]
  tauto

private def F2Finset : Finset LocalType :=
  {⟨2, 0, 0, 0, 0, 1, 1, 1, 0⟩}

private lemma coe_F2Finset : (F2Finset : Set LocalType) = F2Set := by
  ext ⟨e, a, b2, b3, b4, f2, f3, f4, extra⟩
  simp only [F2Finset, F2Set, Finset.coe_singleton, Set.mem_singleton_iff,
    Set.mem_ofPred_eq, LocalType.mk.injEq]
  tauto

private def B3Finset : Finset ℕ := {1, 2, 3}

private def mkF3 (x : ℕ × ℕ × ℕ) : LocalType :=
  ⟨3, 1, x.1, x.2.1, x.2.2, 1, 1, 1, 0⟩

private def F3Finset : Finset LocalType :=
  (B3Finset ×ˢ (B3Finset ×ˢ B3Finset)).image mkF3

private lemma mkF3_injective : Function.Injective mkF3 := by
  rintro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ h
  simp only [mkF3, LocalType.mk.injEq, Prod.mk.injEq] at h ⊢
  tauto

private lemma card_F3Finset : F3Finset.card = 27 := by
  rw [F3Finset, Finset.card_image_of_injective _ mkF3_injective,
    Finset.card_product, Finset.card_product]
  have hB3 : B3Finset.card = 3 := by decide
  rw [hB3]

private lemma coe_F3Finset : (F3Finset : Set LocalType) = F3Set := by
  ext ⟨e, a, b2, b3, b4, f2, f3, f4, extra⟩
  simp only [F3Finset, F3Set, B3Finset, mkF3, Finset.coe_image, Set.mem_image,
    Finset.mem_coe, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
    Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, LocalType.mk.injEq]
  constructor
  · rintro ⟨⟨x1, x2, x3⟩, ⟨hx1, hx2, hx3⟩, h⟩
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, hx1, hx2, hx3, rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl, hb2, hb3, hb4, rfl, rfl, rfl⟩
    exact ⟨(b2, b3, b4), ⟨hb2, hb3, hb4⟩, by simp⟩

private def B4Finset : Finset ℕ := {3, 4, 5, 6}

private def mkF4_2 (x : ℕ × ℕ) : LocalType := ⟨6, 2, 0, x.1, x.2, 1, 2, 2, 0⟩
private def mkF4_3 (x : ℕ × ℕ) : LocalType := ⟨6, 2, x.1, 0, x.2, 2, 1, 2, 0⟩
private def mkF4_4 (x : ℕ × ℕ) : LocalType := ⟨6, 2, x.1, x.2, 0, 2, 2, 1, 0⟩

private def F4Finset2 : Finset LocalType := (B4Finset ×ˢ B4Finset).image mkF4_2
private def F4Finset3 : Finset LocalType := (B4Finset ×ˢ B4Finset).image mkF4_3
private def F4Finset4 : Finset LocalType := (B4Finset ×ˢ B4Finset).image mkF4_4
private def F4Finset : Finset LocalType := F4Finset2 ∪ F4Finset3 ∪ F4Finset4

private lemma mkF4_2_injective : Function.Injective mkF4_2 := by
  rintro ⟨a1, a2⟩ ⟨b1, b2⟩ h
  simp only [mkF4_2, LocalType.mk.injEq, Prod.mk.injEq] at h ⊢
  tauto

private lemma mkF4_3_injective : Function.Injective mkF4_3 := by
  rintro ⟨a1, a2⟩ ⟨b1, b2⟩ h
  simp only [mkF4_3, LocalType.mk.injEq, Prod.mk.injEq] at h ⊢
  tauto

private lemma mkF4_4_injective : Function.Injective mkF4_4 := by
  rintro ⟨a1, a2⟩ ⟨b1, b2⟩ h
  simp only [mkF4_4, LocalType.mk.injEq, Prod.mk.injEq] at h ⊢
  tauto

private lemma card_F4Finset : F4Finset.card = 48 := by
  have hB4 : B4Finset.card = 4 := by decide
  have hc2 : F4Finset2.card = 16 := by
    rw [F4Finset2, Finset.card_image_of_injective _ mkF4_2_injective, Finset.card_product, hB4]
  have hc3 : F4Finset3.card = 16 := by
    rw [F4Finset3, Finset.card_image_of_injective _ mkF4_3_injective, Finset.card_product, hB4]
  have hc4 : F4Finset4.card = 16 := by
    rw [F4Finset4, Finset.card_image_of_injective _ mkF4_4_injective, Finset.card_product, hB4]
  have hd23 : Disjoint F4Finset2 F4Finset3 := by
    rw [Finset.disjoint_left]
    intro τ h2 h3
    simp only [F4Finset2, F4Finset3, Finset.mem_image] at h2 h3
    rcases h2 with ⟨x, _, rfl⟩
    rcases h3 with ⟨y, _, hy⟩
    simp [mkF4_2, mkF4_3] at hy
  have hd23_4 : Disjoint (F4Finset2 ∪ F4Finset3) F4Finset4 := by
    rw [Finset.disjoint_left]
    intro τ h23 h4
    simp only [Finset.mem_union, F4Finset2, F4Finset3, F4Finset4, Finset.mem_image] at h23 h4
    rcases h4 with ⟨z, _, rfl⟩
    rcases h23 with ⟨x, _, hx⟩ | ⟨y, _, hy⟩
    · simp [mkF4_2, mkF4_4] at hx
    · simp [mkF4_3, mkF4_4] at hy
  rw [F4Finset, Finset.card_union_of_disjoint hd23_4, Finset.card_union_of_disjoint hd23,
    hc2, hc3, hc4]

private lemma coe_F4Finset : (F4Finset : Set LocalType) = F4Set := by
  ext ⟨e, a, b2, b3, b4, f2, f3, f4, extra⟩
  simp only [F4Finset, F4Finset2, F4Finset3, F4Finset4, F4Set, B4Finset,
    mkF4_2, mkF4_3, mkF4_4, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image,
    Finset.mem_coe, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
    Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, LocalType.mk.injEq]
  constructor
  · rintro ((⟨⟨x1, x2⟩, ⟨hx1, hx2⟩, h⟩ | ⟨⟨x1, x2⟩, ⟨hx1, hx2⟩, h⟩) | ⟨⟨x1, x2⟩, ⟨hx1, hx2⟩, h⟩)
    · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl, hx1, rfl, hx2⟩⟩
    · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl, hx1, rfl, hx2⟩)⟩
    · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, Or.inr (Or.inr ⟨rfl, rfl, rfl, hx1, rfl, hx2⟩)⟩
  · rintro ⟨rfl, rfl, rfl,
      ⟨rfl, rfl, rfl, hb3, rfl, hb4⟩ |
      ⟨rfl, rfl, rfl, hb2, rfl, hb4⟩ |
      ⟨rfl, rfl, rfl, hb2, rfl, hb3⟩⟩
    · exact Or.inl (Or.inl ⟨(b3, b4), ⟨hb3, hb4⟩, by simp⟩)
    · exact Or.inl (Or.inr ⟨(b2, b4), ⟨hb2, hb4⟩, by simp⟩)
    · exact Or.inr ⟨(b2, b3), ⟨hb2, hb3⟩, by simp⟩

theorem s3_eq_one_iff {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    ∃ F1 F2 F3 F4 : Set LocalType,
      F1 = {τ : LocalType | τ.extra = 0 ∧ τ.e = 1 ∧ τ.a = 1 ∧
        ((τ.b2 = 1 ∧ τ.f2 = 1 ∧ τ.b3 = 0 ∧ τ.f3 = 0 ∧ τ.b4 = 0 ∧ τ.f4 = 0) ∨
         (τ.b3 = 1 ∧ τ.f3 = 1 ∧ τ.b2 = 0 ∧ τ.f2 = 0 ∧ τ.b4 = 0 ∧ τ.f4 = 0) ∨
         (τ.b4 = 1 ∧ τ.f4 = 1 ∧ τ.b2 = 0 ∧ τ.f2 = 0 ∧ τ.b3 = 0 ∧ τ.f3 = 0))} ∧
      F2 = {τ : LocalType | τ.extra = 0 ∧ τ.e = 2 ∧ τ.a = 0 ∧
        τ.b2 = 0 ∧ τ.b3 = 0 ∧ τ.b4 = 0 ∧
        τ.f2 = 1 ∧ τ.f3 = 1 ∧ τ.f4 = 1} ∧
      F3 = {τ : LocalType | τ.extra = 0 ∧ τ.e = 3 ∧ τ.a = 1 ∧
        τ.b2 ∈ ({1, 2, 3} : Set ℕ) ∧ τ.b3 ∈ ({1, 2, 3} : Set ℕ) ∧
        τ.b4 ∈ ({1, 2, 3} : Set ℕ) ∧
        τ.f2 = 1 ∧ τ.f3 = 1 ∧ τ.f4 = 1} ∧
      F4 = {τ : LocalType | τ.extra = 0 ∧ τ.e = 6 ∧ τ.a = 2 ∧
        ((τ.f2 = 1 ∧ τ.b2 = 0 ∧
          τ.f3 = 2 ∧ τ.b3 ∈ ({3, 4, 5, 6} : Set ℕ) ∧
          τ.f4 = 2 ∧ τ.b4 ∈ ({3, 4, 5, 6} : Set ℕ)) ∨
         (τ.f3 = 1 ∧ τ.b3 = 0 ∧
          τ.f2 = 2 ∧ τ.b2 ∈ ({3, 4, 5, 6} : Set ℕ) ∧
          τ.f4 = 2 ∧ τ.b4 ∈ ({3, 4, 5, 6} : Set ℕ)) ∨
         (τ.f4 = 1 ∧ τ.b4 = 0 ∧
          τ.f2 = 2 ∧ τ.b2 ∈ ({3, 4, 5, 6} : Set ℕ) ∧
          τ.f3 = 2 ∧ τ.b3 ∈ ({3, 4, 5, 6} : Set ℕ)))} ∧
      (∀ τ : LocalType, (τ.IsValid p ∧ τ.s3 = 1) ↔
        τ.extra = 0 ∧ (τ ∈ F1 ∨ τ ∈ F2 ∨ τ ∈ F3 ∨ τ ∈ F4)) ∧
      (Disjoint F1 F2 ∧ Disjoint F1 F3 ∧ Disjoint F1 F4 ∧
        Disjoint F2 F3 ∧ Disjoint F2 F4 ∧ Disjoint F3 F4) ∧
      (F1.Finite ∧ F1.ncard = 3) ∧
      (F2.Finite ∧ F2.ncard = 1) ∧
      (F3.Finite ∧ F3.ncard = 27) ∧
      (F4.Finite ∧ F4.ncard = 48) ∧
      ({τ : LocalType | τ.IsValid p ∧ τ.s3 = 1} : Set LocalType).Finite ∧
      ({τ : LocalType | τ.IsValid p ∧ τ.s3 = 1} : Set LocalType).ncard = 79 := by
  refine ⟨F1Set, F2Set, F3Set, F4Set, rfl, rfl, rfl, rfl, ?_⟩
  have hfwd : ∀ τ : LocalType, τ.IsValid p → τ.s3 = 1 →
      τ ∈ F1Set ∨ τ ∈ F2Set ∨ τ ∈ F3Set ∨ τ ∈ F4Set :=
    forall_of_sorted
      (fun τ h hτ hs3 => mem_families_of_swap23 (h (swap23_isValid hτ) (by rw [swap23_s3]; exact hs3)))
      (fun τ h hτ hs3 => mem_families_of_swap34 (h (swap34_isValid hτ) (by rw [swap34_s3]; exact hs3)))
      (fun τ h23 h34 hτ hs3 => s3_eq_one_sorted hp hp2 τ h23 h34 hτ hs3)
  have hiff : ∀ τ : LocalType, (τ.IsValid p ∧ τ.s3 = 1) ↔
      τ.extra = 0 ∧ (τ ∈ F1Set ∨ τ ∈ F2Set ∨ τ ∈ F3Set ∨ τ ∈ F4Set) := by
    intro τ
    constructor
    · rintro ⟨hτ, hs3⟩
      exact ⟨(((s3_ge_ceil_sixth hp).2 hp2).1 τ hτ hs3).1, hfwd τ hτ hs3⟩
    · rintro ⟨_, h⟩
      exact valid_of_mem_families hp h
  have hd12 : Disjoint F1Set F2Set := Set.disjoint_left.2 fun τ h1 h2 => by
    have := h1.2.1; have := h2.2.1; omega
  have hd13 : Disjoint F1Set F3Set := Set.disjoint_left.2 fun τ h1 h3 => by
    have := h1.2.1; have := h3.2.1; omega
  have hd14 : Disjoint F1Set F4Set := Set.disjoint_left.2 fun τ h1 h4 => by
    have := h1.2.1; have := h4.2.1; omega
  have hd23 : Disjoint F2Set F3Set := Set.disjoint_left.2 fun τ h2 h3 => by
    have := h2.2.1; have := h3.2.1; omega
  have hd24 : Disjoint F2Set F4Set := Set.disjoint_left.2 fun τ h2 h4 => by
    have := h2.2.1; have := h4.2.1; omega
  have hd34 : Disjoint F3Set F4Set := Set.disjoint_left.2 fun τ h3 h4 => by
    have := h3.2.1; have := h4.2.1; omega
  have hF1_fin : F1Set.Finite := by
    rw [← coe_F1Finset]; exact F1Finset.finite_toSet
  have hF1_card : F1Set.ncard = 3 := by
    rw [← coe_F1Finset, Set.ncard_coe_finset]; decide
  have hF2_fin : F2Set.Finite := by
    rw [← coe_F2Finset]; exact F2Finset.finite_toSet
  have hF2_card : F2Set.ncard = 1 := by
    rw [← coe_F2Finset, Set.ncard_coe_finset]; decide
  have hF3_fin : F3Set.Finite := by
    rw [← coe_F3Finset]; exact F3Finset.finite_toSet
  have hF3_card : F3Set.ncard = 27 := by
    rw [← coe_F3Finset, Set.ncard_coe_finset, card_F3Finset]
  have hF4_fin : F4Set.Finite := by
    rw [← coe_F4Finset]; exact F4Finset.finite_toSet
  have hF4_card : F4Set.ncard = 48 := by
    rw [← coe_F4Finset, Set.ncard_coe_finset, card_F4Finset]
  have hS_eq : {τ : LocalType | τ.IsValid p ∧ τ.s3 = 1} = F1Set ∪ F2Set ∪ F3Set ∪ F4Set := by
    ext τ
    rw [Set.mem_ofPred_eq, hiff τ]
    simp only [Set.mem_union]
    constructor
    · rintro ⟨_, h⟩; tauto
    · intro h
      refine ⟨?_, by tauto⟩
      rcases h with ((h | h) | h) | h
      · exact h.1
      · exact h.1
      · exact h.1
      · exact h.1
  have hS_fin : ({τ : LocalType | τ.IsValid p ∧ τ.s3 = 1} : Set LocalType).Finite := by
    rw [hS_eq]
    exact ((hF1_fin.union hF2_fin).union hF3_fin).union hF4_fin
  have hS_card : ({τ : LocalType | τ.IsValid p ∧ τ.s3 = 1} : Set LocalType).ncard = 79 := by
    rw [hS_eq]
    have hd12_3 : Disjoint (F1Set ∪ F2Set) F3Set :=
      Set.disjoint_union_left.2 ⟨hd13, hd23⟩
    have hd123_4 : Disjoint (F1Set ∪ F2Set ∪ F3Set) F4Set :=
      Set.disjoint_union_left.2 ⟨Set.disjoint_union_left.2 ⟨hd14, hd24⟩, hd34⟩
    rw [Set.ncard_union_eq hd123_4 ((hF1_fin.union hF2_fin).union hF3_fin) hF4_fin,
      Set.ncard_union_eq hd12_3 (hF1_fin.union hF2_fin) hF3_fin,
      Set.ncard_union_eq hd12 hF1_fin hF2_fin,
      hF1_card, hF2_card, hF3_card, hF4_card]
  exact ⟨hiff, ⟨hd12, hd13, hd14, hd23, hd24, hd34⟩,
    ⟨hF1_fin, hF1_card⟩, ⟨hF2_fin, hF2_card⟩, ⟨hF3_fin, hF3_card⟩, ⟨hF4_fin, hF4_card⟩,
    hS_fin, hS_card⟩

end Cl3SecondMoment
end
