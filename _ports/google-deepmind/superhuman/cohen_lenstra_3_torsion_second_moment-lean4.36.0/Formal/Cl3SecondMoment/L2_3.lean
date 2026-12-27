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
import Formal.Cl3SecondMoment.D_shiu_split
import Formal.Cl3SecondMoment.L2_3d
import Formal.Cl3SecondMoment.L2_3e
import Formal.Cl3SecondMoment.L2_3f
import Formal.Cl3SecondMoment.L2_3g

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.constructorNameAsVariable false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) (A B : Finset α) :
    ∑ x ∈ A ∪ B, f x ≤ ∑ x ∈ A, f x + ∑ x ∈ B, f x := by
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)
  have hnn : 0 ≤ ∑ x ∈ A ∩ B, f x := Finset.sum_nonneg (fun x _ => hf x)
  linarith

private lemma sum_le_four_of_subset {α : Type*} [DecidableEq α] {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) {S S₁ S₂ S₃ S₄ : Finset α}
    (hsub : ∀ x ∈ S, x ∈ S₁ ∨ x ∈ S₂ ∨ x ∈ S₃ ∨ x ∈ S₄) :
    ∑ x ∈ S, f x ≤ ∑ x ∈ S₁, f x + ∑ x ∈ S₂, f x + ∑ x ∈ S₃, f x + ∑ x ∈ S₄, f x := by
  have hsub' : S ⊆ ((S₁ ∪ S₂) ∪ S₃) ∪ S₄ := by
    intro x hx
    simp only [Finset.mem_union]
    rcases hsub x hx with h | h | h | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub' (fun x _ _ => hf x)
  have u1 := sum_union_le_of_nonneg hf ((S₁ ∪ S₂) ∪ S₃) S₄
  have u2 := sum_union_le_of_nonneg hf (S₁ ∪ S₂) S₃
  have u3 := sum_union_le_of_nonneg hf S₁ S₂
  linarith

private lemma shiuSplitA_le_floor {z : ℝ} (hz : 1 ≤ z) (n : ℕ) :
    shiuSplitA z n ≤ Nat.floor z := by
  have hmem : shiuSplitCutoff z n ∈
      insert 0 (n.primeFactors.filter (fun p => shiuSmoothPart n p ≤ Nat.floor z)) :=
    Finset.max'_mem _ _
  simp only [Finset.mem_insert, Finset.mem_filter] at hmem
  unfold shiuSplitA
  rcases hmem with h0 | ⟨_, hle⟩
  · rw [h0]
    have hemp : n.primeFactors.filter (fun p => p ≤ 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hp
      have := (Nat.prime_of_mem_primeFactors hp).two_le
      omega
    rw [shiuSmoothPart, hemp, Finset.prod_empty]
    exact Nat.le_floor (by push_cast; exact hz)
  · exact hle

theorem shiu_upper_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : ℕ → ℝ), IsShiuMult f →
      ∀ (x y : ℝ), 2 ≤ y → y ≤ x → Real.exp ((2 : ℝ) ^ (95 : ℕ)) ≤ x → x ^ (1 / 2 : ℝ) ≤ y →
      ∀ (q : ℕ) (a : ℤ), 1 ≤ q → (q : ℝ) ≤ y ^ (3 / 4 : ℝ) → Int.gcd a (q : ℤ) = 1 →
        (∑ n ∈ (Finset.Ioc (Nat.floor (x - y)) (Nat.floor x)).filter
            (fun n : ℕ => (n : ℤ) ≡ a [ZMOD (q : ℤ)]), f n) ≤
          C * (y / ((Nat.totient q : ℝ) * Real.log x)) *
            shiuEulerExp f ((y / (q : ℝ)) ^ (1 / 10 : ℝ)) q := by
  obtain ⟨C₁, hC₁, h1⟩ := shiu_class_I
  obtain ⟨C₂, hC₂, h2⟩ := shiu_class_II
  obtain ⟨C₃, hC₃, h3⟩ := shiu_class_III
  obtain ⟨C₄, hC₄, h4⟩ := shiu_class_IV
  refine ⟨C₁ + C₂ + C₃ + C₄, by linarith, ?_⟩
  intro f hf x y hy2 hyx hx hxy q a hq1 hqy haq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hy_pos : (0 : ℝ) < y := by linarith
  have hx_ge2 : 2 ≤ x := hy2.trans hyx
  have hx_pos : (0 : ℝ) < x := by linarith
  have hratio : x ^ (1 / 8 : ℝ) ≤ y / (q : ℝ) := by
    have hpow1 : x ^ (1 / 8 : ℝ) ≤ y ^ (1 / 4 : ℝ) := by
      calc x ^ (1 / 8 : ℝ)
          = (x ^ (1 / 2 : ℝ)) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_mul hx_pos.le]; norm_num
        _ ≤ y ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hx_pos.le _) hxy (by norm_num)
    have hpow2 : y ^ (1 / 4 : ℝ) ≤ y / (q : ℝ) := by
      rw [le_div_iff₀ hq_pos]
      calc y ^ (1 / 4 : ℝ) * (q : ℝ)
          ≤ y ^ (1 / 4 : ℝ) * y ^ (3 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_left hqy (Real.rpow_nonneg hy_pos.le _)
        _ = y ^ ((1 / 4 : ℝ) + (3 / 4 : ℝ)) := (Real.rpow_add hy_pos _ _).symm
        _ = y := by
            rw [show (1 / 4 : ℝ) + (3 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]
    exact hpow1.trans hpow2
  have hqx_le_y : (q : ℝ) * x ^ ((1 : ℝ) / 8) ≤ y := by
    rw [mul_comm]
    exact (le_div_iff₀ hq_pos).mp hratio
  have hyq_ge1 : 1 ≤ y / (q : ℝ) :=
    le_trans (Real.one_le_rpow (by linarith) (by norm_num)) hratio
  have hyq_pos : 0 < y / (q : ℝ) := by linarith
  let z : ℝ := (y / (q : ℝ)) ^ (1 / 10 : ℝ)
  let z₁ : ℝ := z ^ (1 / 2 : ℝ)
  let z₂ : ℝ := z ^ (1 / ((2 : ℝ) ^ (66 : ℕ) * Real.log (Real.log x)))
  have hz_ge1 : 1 ≤ z := Real.one_le_rpow hyq_ge1 (by norm_num)
  have hz_pos : 0 < z := by linarith
  have hz_le : z ≤ y / (q : ℝ) := by
    calc z = (y / (q : ℝ)) ^ (1 / 10 : ℝ) := rfl
      _ ≤ (y / (q : ℝ)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hyq_ge1 (by norm_num)
      _ = y / (q : ℝ) := Real.rpow_one _
  have hz₁_eq : z₁ = (y / (q : ℝ)) ^ ((1 : ℝ) / 20) := by
    show ((y / (q : ℝ)) ^ (1 / 10 : ℝ)) ^ (1 / 2 : ℝ) = (y / (q : ℝ)) ^ ((1 : ℝ) / 20)
    rw [← Real.rpow_mul hyq_pos.le]
    norm_num
  have hz₁_nonneg : 0 ≤ z₁ := Real.rpow_nonneg hz_pos.le _
  have haq_coprime : Nat.Coprime a.natAbs q := by
    simpa [Nat.Coprime, Int.gcd] using haq
  have hlogx : (2 : ℝ) ^ (95 : ℕ) ≤ Real.log x :=
    (Real.le_log_iff_exp_le hx_pos).mpr hx
  have hlogx_gt1 : 1 < Real.log x := by
    have : (1 : ℝ) < (2 : ℝ) ^ (95 : ℕ) := by norm_num
    linarith
  have hloglogx_pos : 0 < Real.log (Real.log x) := Real.log_pos hlogx_gt1
  have hlogz : Real.log x / 80 ≤ Real.log z := by
    have hlogz_eq : Real.log z = (1 / 10 : ℝ) * Real.log (y / (q : ℝ)) := by
      show Real.log ((y / (q : ℝ)) ^ (1 / 10 : ℝ)) = _
      rw [Real.log_rpow hyq_pos]
    have hlog_yq : (1 / 8 : ℝ) * Real.log x ≤ Real.log (y / (q : ℝ)) := by
      calc (1 / 8 : ℝ) * Real.log x
          = Real.log (x ^ (1 / 8 : ℝ)) := (Real.log_rpow hx_pos _).symm
        _ ≤ Real.log (y / (q : ℝ)) :=
            Real.log_le_log (Real.rpow_pos_of_pos hx_pos _) hratio
    linarith
  have hloglogx_le : Real.log (Real.log x) ≤ 95 * (Real.log x / (2 : ℝ) ^ (95 : ℕ)) := by
    set L := Real.log x
    set c := (2 : ℝ) ^ (95 : ℕ)
    have hL_pos : 0 < L := by linarith
    have hc_pos : 0 < c := by positivity
    have hLc_ge1 : 1 ≤ L / c := (one_le_div hc_pos).mpr hlogx
    have hlog_eq : Real.log L = Real.log c + Real.log (L / c) := by
      rw [← Real.log_mul hc_pos.ne' (div_pos hL_pos hc_pos).ne',
        mul_div_cancel₀ _ hc_pos.ne']
    have hlogc : Real.log c ≤ 95 := by
      have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith
      change Real.log ((2 : ℝ) ^ (95 : ℕ)) ≤ 95
      rw [Real.log_pow]
      push_cast
      linarith
    have hlogLc : Real.log (L / c) ≤ L / c - 1 :=
      Real.log_le_sub_one_of_pos (by linarith)
    calc Real.log L = Real.log c + Real.log (L / c) := hlog_eq
      _ ≤ 95 + (L / c - 1) := add_le_add hlogc hlogLc
      _ = 94 * 1 + L / c := by ring
      _ ≤ 94 * (L / c) + L / c :=
          add_le_add (mul_le_mul_of_nonneg_left hLc_ge1 (by norm_num)) le_rfl
      _ = 95 * (L / c) := by ring
  have hlog_z₂ : 4 ≤ Real.log z₂ := by
    have hden_pos : 0 < (2 : ℝ) ^ (66 : ℕ) * Real.log (Real.log x) := by positivity
    have heq : Real.log z₂ = Real.log z / ((2 : ℝ) ^ (66 : ℕ) * Real.log (Real.log x)) := by
      show Real.log (z ^ (1 / ((2 : ℝ) ^ (66 : ℕ) * Real.log (Real.log x)))) = _
      rw [Real.log_rpow hz_pos]
      ring
    rw [heq, le_div_iff₀ hden_pos]
    have hconst : (4 : ℝ) * ((2 : ℝ) ^ (66 : ℕ) * 95) / (2 : ℝ) ^ (95 : ℕ) ≤ 1 / 80 := by
      norm_num
    have hstep1 : 4 * ((2 : ℝ) ^ (66 : ℕ) * Real.log (Real.log x)) ≤
        4 * ((2 : ℝ) ^ (66 : ℕ) * (95 * (Real.log x / (2 : ℝ) ^ (95 : ℕ)))) := by
      gcongr
    have hstep2 : 4 * ((2 : ℝ) ^ (66 : ℕ) * (95 * (Real.log x / (2 : ℝ) ^ (95 : ℕ)))) =
        (4 * ((2 : ℝ) ^ (66 : ℕ) * 95) / (2 : ℝ) ^ (95 : ℕ)) * Real.log x := by
      ring
    nlinarith
  have h1' := h1 x y q a z z₁ f hx hxy hyx hq1 hqy haq rfl rfl hf
  have h2' := h2 f hf x y q a z z₁ hx_ge2 hq1 haq hqx_le_y hyx rfl hz₁_eq
  have h3' := h3 f x y q a hf hx hyx hq1 haq hratio z z₁ ((2 : ℝ) ^ (66 : ℕ)) z₂ rfl rfl rfl rfl
  have h4' := h4 f x y z z₁ z₂ q a hf hx hyx hq1 haq_coprime hratio hz_pos hz_le rfl rfl hlog_z₂
  have hsum_rhs := add_le_add (add_le_add (add_le_add h1' h2') h3') h4'
  refine le_trans ?_ (hsum_rhs.trans_eq (by dsimp only [z]; ring))
  refine sum_le_four_of_subset hf.nonneg ?_
  intro n hn
  simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hn ⊢
  rcases hn with ⟨⟨hlo, hhi⟩, hmod⟩
  by_cases hB1 : (Nat.floor z₁ : WithTop ℕ) < minPrimeFac (shiuSplitB z n)
  · exact Or.inl ⟨⟨hlo, hhi⟩, hmod, hB1⟩
  · have hB1' : minPrimeFac (shiuSplitB z n) ≤ (Nat.floor z₁ : WithTop ℕ) := not_lt.mp hB1
    by_cases hA1 : shiuSplitA z n ≤ Nat.floor z₁
    · exact Or.inr (Or.inl ⟨⟨by omega, hhi⟩, Nat.lt_of_floor_lt hlo, hmod, hB1',
        (Nat.le_floor_iff hz₁_nonneg).mp hA1⟩)
    · have hA1' : Nat.floor z₁ < shiuSplitA z n := not_le.mp hA1
      have hAz : shiuSplitA z n ≤ Nat.floor z := shiuSplitA_le_floor hz_ge1 n
      by_cases hB2 : (Nat.floor z₂ : WithTop ℕ) < minPrimeFac (shiuSplitB z n)
      · exact Or.inr (Or.inr (Or.inl ⟨⟨hlo, hhi⟩, hmod, hB2, hB1', hA1', hAz⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨⟨hlo, hhi⟩, hmod, not_lt.mp hB2, hA1', hAz⟩))

end Cl3SecondMoment
end
