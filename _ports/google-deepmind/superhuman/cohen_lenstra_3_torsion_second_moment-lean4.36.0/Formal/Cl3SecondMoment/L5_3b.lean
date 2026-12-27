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
import Formal.Cl3SecondMoment.L5_3a
import Formal.Cl3SecondMoment.D_arith_funcs

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private def LocalType.swap23 (τ : LocalType) : LocalType :=
  ⟨τ.e, τ.a, τ.b3, τ.b2, τ.b4, τ.f3, τ.f2, τ.f4, τ.extra⟩

private def LocalType.swap34 (τ : LocalType) : LocalType :=
  ⟨τ.e, τ.a, τ.b2, τ.b4, τ.b3, τ.f2, τ.f4, τ.f3, τ.extra⟩

private lemma LocalType.bs_swap23 (τ : LocalType) : τ.swap23.bs = τ.bs := by
  simp only [LocalType.swap23, LocalType.bs]
  omega

private lemma LocalType.bs_swap34 (τ : LocalType) : τ.swap34.bs = τ.bs := by
  simp only [LocalType.swap34, LocalType.bs]
  omega

private lemma LocalType.eMid_swap23 (τ : LocalType) : τ.swap23.eMid = τ.eMid := by
  simp only [LocalType.swap23, LocalType.eMid, LocalType.e2, LocalType.e3, LocalType.e4, median3]
  omega

private lemma LocalType.eMid_swap34 (τ : LocalType) : τ.swap34.eMid = τ.eMid := by
  simp only [LocalType.swap34, LocalType.eMid, LocalType.e2, LocalType.e3, LocalType.e4, median3]
  omega

private lemma LocalType.s3_swap23 (τ : LocalType) : τ.swap23.s3 = τ.s3 := by
  unfold LocalType.s3
  rw [τ.eMid_swap23]
  simp only [LocalType.swap23]
  omega

private lemma LocalType.s3_swap34 (τ : LocalType) : τ.swap34.s3 = τ.s3 := by
  unfold LocalType.s3
  rw [τ.eMid_swap34]
  simp only [LocalType.swap34]
  omega

private lemma LocalType.IsValid.swap23 {p : ℕ} {τ : LocalType} (hτ : τ.IsValid p) :
    τ.swap23.IsValid p where
  prime := hτ.prime
  e_pos := hτ.e_pos
  a_le := hτ.a_le
  b2_le := hτ.b3_le
  b3_le := hτ.b2_le
  b4_le := hτ.b4_le
  f2_le := hτ.f3_le
  f3_le := hτ.f2_le
  f4_le := hτ.f4_le
  extra_imp h := by
    have ⟨hf2, hf3, hf4⟩ := hτ.extra_imp h
    exact ⟨hf3, hf2, hf4⟩
  m_le := by
    change min (3 * τ.swap23.a) τ.swap23.bs ≤ τ.swap23.e
    rw [τ.bs_swap23]
    exact hτ.m_le
  eq_of_m_lt h := by
    rw [τ.bs_swap23]
    exact hτ.eq_of_m_lt (by
      change min (3 * τ.swap23.a) τ.swap23.bs < τ.swap23.e at h
      rw [τ.bs_swap23] at h
      exact h)
  cond2_2 := hτ.cond2_3
  cond2_3 := hτ.cond2_2
  cond2_4 h := by
    have h' : min (τ.b4 + τ.f2 + τ.f3) (τ.a + 2 * τ.f4) < τ.e := by
      simpa only [LocalType.swap23, add_right_comm] using h
    simpa only [LocalType.swap23, add_right_comm] using hτ.cond2_4 h'
  odd_prime hp2 := by
    change (τ.e, τ.a, τ.swap23.bs) ≠ (1, 0, 0)
    rw [τ.bs_swap23]
    exact hτ.odd_prime hp2

private lemma LocalType.IsValid.swap34 {p : ℕ} {τ : LocalType} (hτ : τ.IsValid p) :
    τ.swap34.IsValid p where
  prime := hτ.prime
  e_pos := hτ.e_pos
  a_le := hτ.a_le
  b2_le := hτ.b2_le
  b3_le := hτ.b4_le
  b4_le := hτ.b3_le
  f2_le := hτ.f2_le
  f3_le := hτ.f4_le
  f4_le := hτ.f3_le
  extra_imp h := by
    have ⟨hf2, hf3, hf4⟩ := hτ.extra_imp h
    exact ⟨hf2, hf4, hf3⟩
  m_le := by
    change min (3 * τ.swap34.a) τ.swap34.bs ≤ τ.swap34.e
    rw [τ.bs_swap34]
    exact hτ.m_le
  eq_of_m_lt h := by
    rw [τ.bs_swap34]
    exact hτ.eq_of_m_lt (by
      change min (3 * τ.swap34.a) τ.swap34.bs < τ.swap34.e at h
      rw [τ.bs_swap34] at h
      exact h)
  cond2_2 h := by
    have h' : min (τ.b2 + τ.f3 + τ.f4) (τ.a + 2 * τ.f2) < τ.e := by
      simpa only [LocalType.swap34, add_right_comm] using h
    simpa only [LocalType.swap34, add_right_comm] using hτ.cond2_2 h'
  cond2_3 := hτ.cond2_4
  cond2_4 := hτ.cond2_3
  odd_prime hp2 := by
    change (τ.e, τ.a, τ.swap34.bs) ≠ (1, 0, 0)
    rw [τ.bs_swap34]
    exact hτ.odd_prime hp2

private lemma exists_sorted_perm {p : ℕ} {τ : LocalType} (hτ : τ.IsValid p) :
    ∃ τ' : LocalType, τ'.IsValid p ∧ τ'.e = τ.e ∧ τ'.a = τ.a ∧ τ'.extra = τ.extra ∧
      τ'.eMid = τ.eMid ∧ τ'.s3 = τ.s3 ∧ τ'.f2 ≤ τ'.f3 ∧ τ'.f3 ≤ τ'.f4 := by
  have h1 : ∃ τ1 : LocalType, τ1.IsValid p ∧ τ1.e = τ.e ∧ τ1.a = τ.a ∧ τ1.extra = τ.extra ∧
      τ1.eMid = τ.eMid ∧ τ1.s3 = τ.s3 ∧ τ1.f2 ≤ τ1.f3 := by
    by_cases h : τ.f2 ≤ τ.f3
    · exact ⟨τ, hτ, rfl, rfl, rfl, rfl, rfl, h⟩
    · exact ⟨τ.swap23, hτ.swap23, rfl, rfl, rfl, τ.eMid_swap23, τ.s3_swap23,
        by simp only [LocalType.swap23]; omega⟩
  rcases h1 with ⟨τ1, hτ1, he1, ha1, hex1, hmid1, hs31, hf1⟩
  have h2 : ∃ τ2 : LocalType, τ2.IsValid p ∧ τ2.e = τ.e ∧ τ2.a = τ.a ∧ τ2.extra = τ.extra ∧
      τ2.eMid = τ.eMid ∧ τ2.s3 = τ.s3 ∧ τ2.f2 ≤ τ2.f4 ∧ τ2.f3 ≤ τ2.f4 := by
    by_cases h : τ1.f3 ≤ τ1.f4
    · exact ⟨τ1, hτ1, he1, ha1, hex1, hmid1, hs31, le_trans hf1 h, h⟩
    · exact ⟨τ1.swap34, hτ1.swap34, he1, ha1, hex1, τ1.eMid_swap34.trans hmid1,
        τ1.s3_swap34.trans hs31, by simp only [LocalType.swap34]; omega,
        by simp only [LocalType.swap34]; omega⟩
  rcases h2 with ⟨τ2, hτ2, he2, ha2, hex2, hmid2, hs32, hf24, hf34⟩
  by_cases h : τ2.f2 ≤ τ2.f3
  · exact ⟨τ2, hτ2, he2, ha2, hex2, hmid2, hs32, h, hf34⟩
  · exact ⟨τ2.swap23, hτ2.swap23, he2, ha2, hex2, τ2.eMid_swap23.trans hmid2,
      τ2.s3_swap23.trans hs32, by simp only [LocalType.swap23]; omega,
      by simp only [LocalType.swap23]; omega⟩

private lemma s3_bound_case2_sorted {p : ℕ} {τ : LocalType} (hτ : τ.IsValid p)
    (heMid : τ.eMid = 0) (hf23 : τ.f2 ≤ τ.f3) (hf34 : τ.f3 ≤ τ.f4) :
    (τ.e : ℤ) ≤
        6 * ((τ.a : ℤ) + (τ.f2 : ℤ) + (τ.f3 : ℤ) + (τ.f4 : ℤ) + 2 * (τ.eMid : ℤ) - (τ.e : ℤ)) ∧
      ((τ.a : ℤ) + (τ.f2 : ℤ) + (τ.f3 : ℤ) + (τ.f4 : ℤ) + 2 * (τ.eMid : ℤ) - (τ.e : ℤ) = 1 →
        (τ.e, τ.a) ∈ ({(1, 1), (2, 0), (3, 1), (6, 2)} : Set (ℕ × ℕ))) := by
  have he_pos := hτ.e_pos
  have ha2f3 : τ.e ≤ τ.a + 2 * τ.f3 := by
    simp only [LocalType.eMid, LocalType.e2, LocalType.e3, LocalType.e4, median3] at heMid
    omega
  have hb3 : τ.e ≤ τ.b3 + τ.f2 + τ.f4 := by
    by_contra h
    have heq := hτ.cond2_3 (by omega)
    omega
  have hb4 : τ.e ≤ τ.b4 + τ.f2 + τ.f3 := by
    by_contra h
    have heq := hτ.cond2_4 (by omega)
    omega
  by_cases h3a : 3 * τ.a ≤ τ.e
  · by_cases h2f2 : τ.e ≤ τ.a + 2 * τ.f2
    · refine ⟨by omega, fun hs1 => ?_⟩
      have hcases : (τ.e = 2 ∧ τ.a = 0) ∨ (τ.e = 3 ∧ τ.a = 1) := by omega
      rcases hcases with ⟨he, ha⟩ | ⟨he, ha⟩ <;> simp [he, ha]
    · have hb2 : τ.b2 + τ.f3 + τ.f4 = τ.a + 2 * τ.f2 := hτ.cond2_2 (by omega)
      refine ⟨by omega, fun hs1 => ?_⟩
      have hf2 : τ.f2 = 1 := by omega
      have hf34_eq : τ.f3 = τ.f4 := by omega
      have he_eq : τ.e = τ.a + 2 * τ.f3 := by omega
      have h62 : τ.e = 6 ∧ τ.a = 2 := by omega
      simp [h62.1, h62.2]
  · have hbs : τ.b2 + τ.b3 + τ.b4 ≤ τ.e := by
      have hm := hτ.m_le
      simp only [LocalType.m, LocalType.bs] at hm
      omega
    by_cases h2f2 : τ.e ≤ τ.a + 2 * τ.f2
    · have hb2 : τ.e ≤ τ.b2 + τ.f3 + τ.f4 := by
        by_contra h
        have heq := hτ.cond2_2 (by omega)
        omega
      refine ⟨by omega, fun hs1 => ?_⟩
      have h11 : τ.e = 1 ∧ τ.a = 1 := by omega
      simp [h11.1, h11.2]
    · have hb2 : τ.b2 + τ.f3 + τ.f4 = τ.a + 2 * τ.f2 := hτ.cond2_2 (by omega)
      exact ⟨by omega, fun hs1 => by omega⟩

private lemma s3_bound_all {p : ℕ} {τ : LocalType} (hτ : τ.IsValid p) :
    (τ.e : ℤ) ≤
        6 * ((τ.a : ℤ) + (τ.f2 : ℤ) + (τ.f3 : ℤ) + (τ.f4 : ℤ) + 2 * (τ.eMid : ℤ) - (τ.e : ℤ)) ∧
      (2 < p →
        (τ.a : ℤ) + (τ.f2 : ℤ) + (τ.f3 : ℤ) + (τ.f4 : ℤ) + 2 * (τ.eMid : ℤ) - (τ.e : ℤ) = 1 →
        (τ.e, τ.a) ∈ ({(1, 1), (2, 0), (3, 1), (6, 2)} : Set (ℕ × ℕ))) := by
  by_cases heMid : 1 ≤ τ.eMid
  · have ⟨hle, _, hne⟩ := s3_bound_case1 hτ heMid
    exact ⟨hle, fun hp2 hs1 => absurd hs1 (hne hp2)⟩
  · have heMid0 : τ.eMid = 0 := by omega
    rcases exists_sorted_perm hτ with ⟨τ', hτ', he', ha', hex', hmid', hs3', hf23, hf34⟩
    have hmid0' : τ'.eMid = 0 := hmid'.trans heMid0
    have hs30_eq :
        (τ'.a : ℤ) + (τ'.f2 : ℤ) + (τ'.f3 : ℤ) + (τ'.f4 : ℤ) + 2 * (τ'.eMid : ℤ) - (τ'.e : ℤ) =
          (τ.a : ℤ) + (τ.f2 : ℤ) + (τ.f3 : ℤ) + (τ.f4 : ℤ) + 2 * (τ.eMid : ℤ) - (τ.e : ℤ) := by
      simp only [LocalType.s3] at hs3'
      omega
    have ⟨hle, hcls⟩ := s3_bound_case2_sorted hτ' hmid0' hf23 hf34
    rw [hs30_eq, he'] at hle
    refine ⟨hle, fun _ hs1 => ?_⟩
    rw [← he', ← ha']
    exact hcls (by rwa [hs30_eq])

theorem s3_ge_ceil_sixth {p : ℕ} (hp : p.Prime) :
    (∀ τ : LocalType, τ.IsValid p →
      Int.ceil ((τ.e : ℝ) / 6) + 3 * (τ.extra : ℤ) ≤ τ.s3 ∧
      1 ≤ Int.ceil ((τ.e : ℝ) / 6) + 3 * (τ.extra : ℤ)) ∧
    (2 < p →
      (∀ τ : LocalType, τ.IsValid p → τ.s3 = 1 →
        τ.extra = 0 ∧
        (τ.e, τ.a) ∈ ({(1, 1), (2, 0), (3, 1), (6, 2)} : Set (ℕ × ℕ))) ∧
      {τ : LocalType | τ.IsValid p ∧ τ.s3 = 1}.Finite ∧
      {τ : LocalType | τ.IsValid p ∧ τ.s3 = 1}.ncard ≤ 4 * 7 ^ 6) := by
  have _ := hp
  have hmain : ∀ τ : LocalType, τ.IsValid p →
      Int.ceil ((τ.e : ℝ) / 6) + 3 * (τ.extra : ℤ) ≤ τ.s3 ∧
      1 ≤ Int.ceil ((τ.e : ℝ) / 6) + 3 * (τ.extra : ℤ) := by
    intro τ hτ
    have ⟨hle, _⟩ := s3_bound_all hτ
    set s30 : ℤ :=
      (τ.a : ℤ) + (τ.f2 : ℤ) + (τ.f3 : ℤ) + (τ.f4 : ℤ) + 2 * (τ.eMid : ℤ) - (τ.e : ℤ)
    have hR : ((τ.e : ℤ) : ℝ) ≤ ((6 * s30 : ℤ) : ℝ) := by exact_mod_cast hle
    push_cast at hR
    have hceil : Int.ceil ((τ.e : ℝ) / 6) ≤ s30 := Int.ceil_le.mpr (by linarith)
    have hpos : (0 : ℤ) < Int.ceil ((τ.e : ℝ) / 6) := by
      rw [Int.lt_ceil]
      have : (1 : ℝ) ≤ (τ.e : ℝ) := by exact_mod_cast hτ.e_pos
      push_cast
      linarith
    have hs3 : τ.s3 = s30 + 3 * (τ.extra : ℤ) := rfl
    omega
  refine ⟨hmain, fun hp2 => ?_⟩
  have hcls : ∀ τ : LocalType, τ.IsValid p → τ.s3 = 1 →
      τ.extra = 0 ∧
      (τ.e, τ.a) ∈ ({(1, 1), (2, 0), (3, 1), (6, 2)} : Set (ℕ × ℕ)) := by
    intro τ hτ hs3
    have ⟨hle, hmem⟩ := s3_bound_all hτ
    have he_pos := hτ.e_pos
    have hs3' : (τ.a : ℤ) + (τ.f2 : ℤ) + (τ.f3 : ℤ) + (τ.f4 : ℤ) + 2 * (τ.eMid : ℤ) - (τ.e : ℤ) +
        3 * (τ.extra : ℤ) = 1 := hs3
    have hextra : τ.extra = 0 := by omega
    have hs30 : (τ.a : ℤ) + (τ.f2 : ℤ) + (τ.f3 : ℤ) + (τ.f4 : ℤ) + 2 * (τ.eMid : ℤ) - (τ.e : ℤ) =
        1 := by omega
    exact ⟨hextra, hmem hp2 hs30⟩
  let ea : Finset (ℕ × ℕ) := {(1, 1), (2, 0), (3, 1), (6, 2)}
  let R : Finset ℕ := Finset.range 7
  let T : Finset LocalType :=
    (ea ×ˢ R ×ˢ R ×ˢ R ×ˢ R ×ˢ R ×ˢ R).image
      (fun x => ⟨x.1.1, x.1.2, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1,
        x.2.2.2.2.2.2, 0⟩)
  have hsub : {τ : LocalType | τ.IsValid p ∧ τ.s3 = 1} ⊆ (T : Set LocalType) := by
    intro τ ⟨hτ, hs3⟩
    have ⟨hextra, hmem⟩ := hcls τ hτ hs3
    have hea : (τ.e, τ.a) ∈ ea := by
      simpa only [ea, Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] using hmem
    have he6 : τ.e ≤ 6 := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      rcases hmem with ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩ <;> omega
    have hb2 := hτ.b2_le
    have hb3 := hτ.b3_le
    have hb4 := hτ.b4_le
    have hf2 := hτ.f2_le
    have hf3 := hτ.f3_le
    have hf4 := hτ.f4_le
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨((τ.e, τ.a), τ.b2, τ.b3, τ.b4, τ.f2, τ.f3, τ.f4), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range, R]
      exact ⟨hea, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · ext <;> simp [hextra]
  have hcard : T.card ≤ 4 * 7 ^ 6 := by
    have hea_card : ea.card = 4 := by decide
    calc
      T.card ≤ (ea ×ˢ R ×ˢ R ×ˢ R ×ˢ R ×ˢ R ×ˢ R).card := Finset.card_image_le
      _ = 4 * 7 ^ 6 := by
        simp only [Finset.card_product, hea_card, R, Finset.card_range]
        norm_num
  refine ⟨hcls, T.finite_toSet.subset hsub, ?_⟩
  calc
    {τ : LocalType | τ.IsValid p ∧ τ.s3 = 1}.ncard ≤ (T : Set LocalType).ncard :=
      Set.ncard_le_ncard hsub T.finite_toSet
    _ = T.card := Set.ncard_coe_finset T
    _ ≤ 4 * 7 ^ 6 := hcard

end Cl3SecondMoment
end
