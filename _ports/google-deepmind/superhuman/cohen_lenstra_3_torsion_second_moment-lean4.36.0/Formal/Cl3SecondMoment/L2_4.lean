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
import Formal.Cl3SecondMoment.D_cubic_char
import Formal.Cl3SecondMoment.L2_4d
import Formal.Cl3SecondMoment.L2_4e
import Formal.Cl3SecondMoment.D_arith_funcs

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma cubicCharSum_eq_S1_add_S2 (B : ℝ) (hB : 0 < B) (hlogB : 10000 ≤ Real.log B)
    (m : ℤ) :
    cubicCharSum B m = cubicCharS1 B m + cubicCharS2 B m := by
  let y : ℝ := Real.log B / 10
  have hy : 1000 ≤ y := by
    dsimp only [y]
    linarith
  have h1 : y / 100 ≤ Real.exp (y / 40) := by
    have h_exp := Real.add_one_le_exp (y / 40)
    linarith
  have h2 : (y / 100) ^ 40 ≤ Real.exp y := by
    have hpow : (y / 100) ^ 40 ≤ (Real.exp (y / 40)) ^ 40 :=
      pow_le_pow_left₀ (by linarith) h1 40
    rw [← Real.exp_nat_mul] at hpow
    have hmul : ((40 : ℕ) : ℝ) * (y / 40) = y := by push_cast; ring
    rwa [hmul] at hpow
  have h3 : (10 * y) ^ 10 ≤ (y / 100) ^ 40 := by
    have h10 : (10 : ℝ) ≤ y / 100 := by linarith
    have h30 : (10 : ℝ) ^ 30 ≤ (y / 100) ^ 30 :=
      pow_le_pow_left₀ (by norm_num) h10 30
    calc (10 * y) ^ 10
        = (10 : ℝ) ^ 30 * (y / 100) ^ 10 := by ring
      _ ≤ (y / 100) ^ 30 * (y / 100) ^ 10 :=
          mul_le_mul_of_nonneg_right h30 (by positivity)
      _ = (y / 100) ^ 40 := by ring
  have h_cutoff_eq : cubicCharCutoff B = (10 * y) ^ 10 := by
    unfold cubicCharCutoff
    dsimp only [y]
    ring
  have h_rpow_eq : B ^ (1 / 10 : ℝ) = Real.exp y := by
    rw [Real.rpow_def_of_pos hB]
    congr 1
    dsimp only [y]
    ring
  have h_cutoff_le : cubicCharCutoff B ≤ B ^ (1 / 10 : ℝ) := by
    rw [h_cutoff_eq, h_rpow_eq]
    exact h3.trans h2
  have h7 : 7 ≤ ⌊cubicCharCutoff B⌋₊ := by
    apply Nat.le_floor
    unfold cubicCharCutoff
    have h_le : (10000 : ℝ) ^ 10 ≤ (Real.log B) ^ 10 :=
      pow_le_pow_left₀ (by norm_num) hlogB 10
    have h7_le : ((7 : ℕ) : ℝ) ≤ (10000 : ℝ) ^ 10 := by norm_num
    linarith
  have hMN : ⌊cubicCharCutoff B⌋₊ ≤ ⌊B ^ (1 / 10 : ℝ)⌋₊ :=
    Nat.floor_mono h_cutoff_le
  have h_union :
      Finset.Icc 7 ⌊B ^ (1 / 10 : ℝ)⌋₊ =
        Finset.Icc 7 ⌊cubicCharCutoff B⌋₊ ∪
          Finset.Ioc ⌊cubicCharCutoff B⌋₊ ⌊B ^ (1 / 10 : ℝ)⌋₊ := by
    ext p
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have h_disj :
      Disjoint
        ((Finset.Icc 7 ⌊cubicCharCutoff B⌋₊).filter (fun p : ℕ => p.Prime ∧ p % 3 = 1))
        ((Finset.Ioc ⌊cubicCharCutoff B⌋₊ ⌊B ^ (1 / 10 : ℝ)⌋₊).filter
          (fun p : ℕ => p.Prime ∧ p % 3 = 1)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp1 hp2
    omega
  unfold cubicCharSum cubicCharS1 cubicCharS2
  rw [h_union, Finset.filter_union, Finset.sum_union h_disj]

theorem cubic_exp_moment :
    ∃ C : ℝ, 0 < C ∧
      ∀ (B : ℝ), 0 < B → 10000 ≤ Real.log B →
      ∀ (A : ℤ), A ≠ 0 →
      ∀ (a₀ U : ℝ), B ^ (9 / 10 : ℝ) ≤ U →
      ∀ (I : Set ℝ), I ⊆ Set.Icc a₀ (a₀ + U) →
        (∑ m ∈ Finset.Icc ⌈a₀⌉ ⌊a₀ + U⌋,
          Set.indicator {k : ℤ | (k : ℝ) ∈ I}
            (fun k => Real.exp (cubicCharSum B (A * k))) m) ≤ C * U := by
  obtain ⟨C₁, hC₁_pos, hTail⟩ := cubic_exp_moment_tail
  obtain ⟨C₂, hC₂_pos, hMain⟩ := cubic_exp_moment_main
  refine ⟨C₁ + Real.exp C₁ * C₂, by positivity, ?_⟩
  intro B hB hlogB A hA a₀ U hU I _
  set S : Finset ℤ := Finset.Icc ⌈a₀⌉ ⌊a₀ + U⌋
  have h_ind_le :
      (∑ m ∈ S, Set.indicator {k : ℤ | (k : ℝ) ∈ I}
        (fun k => Real.exp (cubicCharSum B (A * k))) m) ≤
      ∑ m ∈ S, Real.exp (cubicCharSum B (A * m)) := by
    apply Finset.sum_le_sum
    intro m _
    by_cases hm : m ∈ ({k : ℤ | (k : ℝ) ∈ I} : Set ℤ)
    · rw [Set.indicator_of_mem hm]
    · rw [Set.indicator_of_notMem hm]
      exact (Real.exp_pos _).le
  obtain ⟨E, hE_sub, hE_sum, hE_compl⟩ := hTail B hB hlogB A hA a₀ U hU
  have h_split :
      (∑ m ∈ S \ E, Real.exp (cubicCharSum B (A * m))) +
      (∑ m ∈ E, Real.exp (cubicCharSum B (A * m))) =
      ∑ m ∈ S, Real.exp (cubicCharSum B (A * m)) :=
    Finset.sum_sdiff hE_sub
  have h_compl_le :
      (∑ m ∈ S \ E, Real.exp (cubicCharSum B (A * m))) ≤
      Real.exp C₁ * ∑ m ∈ S, Real.exp (cubicCharS1 B (A * m)) := by
    calc ∑ m ∈ S \ E, Real.exp (cubicCharSum B (A * m))
        ≤ ∑ m ∈ S \ E, Real.exp C₁ * Real.exp (cubicCharS1 B (A * m)) := by
          apply Finset.sum_le_sum
          intro m hm
          rw [cubicCharSum_eq_S1_add_S2 B hB hlogB (A * m), Real.exp_add, mul_comm]
          have hS2 : cubicCharS2 B (A * m) ≤ C₁ :=
            (le_abs_self _).trans (hE_compl m hm)
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hS2) (Real.exp_pos _).le
      _ = Real.exp C₁ * ∑ m ∈ S \ E, Real.exp (cubicCharS1 B (A * m)) := by
          rw [Finset.mul_sum]
      _ ≤ Real.exp C₁ * ∑ m ∈ S, Real.exp (cubicCharS1 B (A * m)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos C₁).le
          apply Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
          intro m _ _
          exact (Real.exp_pos _).le
  have hU' : B ^ (0.9 : ℝ) ≤ U := by
    have h9 : (0.9 : ℝ) = (9 / 10 : ℝ) := by norm_num
    rwa [h9]
  have h_main_bound :
      (∑ m ∈ S, Real.exp (cubicCharS1 B (A * m))) ≤ C₂ * U :=
    hMain B hB hlogB A hA a₀ U hU'
  have h_compl_bound :
      (∑ m ∈ S \ E, Real.exp (cubicCharSum B (A * m))) ≤ Real.exp C₁ * (C₂ * U) :=
    h_compl_le.trans (mul_le_mul_of_nonneg_left h_main_bound (Real.exp_pos C₁).le)
  calc (∑ m ∈ S, Set.indicator {k : ℤ | (k : ℝ) ∈ I}
          (fun k => Real.exp (cubicCharSum B (A * k))) m)
      ≤ ∑ m ∈ S, Real.exp (cubicCharSum B (A * m)) := h_ind_le
    _ = (∑ m ∈ S \ E, Real.exp (cubicCharSum B (A * m))) +
        (∑ m ∈ E, Real.exp (cubicCharSum B (A * m))) := h_split.symm
    _ ≤ Real.exp C₁ * (C₂ * U) + C₁ * U := add_le_add h_compl_bound hE_sum
    _ = (C₁ + Real.exp C₁ * C₂) * U := by ring

end Cl3SecondMoment
end
