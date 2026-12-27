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
import Formal.Cl3SecondMoment.D_strata
import Formal.Cl3SecondMoment.D_m1_zero_quartic
import Formal.Cl3SecondMoment.L3_datum_s3
import Formal.Cl3SecondMoment.L3_strata_union
import Formal.Cl3SecondMoment.L4_2_step1
import Formal.Cl3SecondMoment.L4_2_recovery_lat
import Formal.Cl3SecondMoment.L4_2_part1
import Formal.Cl3SecondMoment.L4_2_sub2a
import Formal.Cl3SecondMoment.L4_2_sub2b
import Formal.Cl3SecondMoment.D_arith_funcs
import Formal.Cl3SecondMoment.D_cl_torsion
import Formal.Cl3SecondMoment.D_ideal_prim_conj
import Formal.Cl3SecondMoment.D_imag_quad
import Formal.Cl3SecondMoment.D_lattice_geom
import Formal.Cl3SecondMoment.D_minkowski_red_ideal
import Formal.Cl3SecondMoment.D_neg_fund_disc
import Formal.Cl3SecondMoment.D_poly_content
import Formal.Cl3SecondMoment.D_quartic_inv
import Formal.Cl3SecondMoment.D_rank2_datum
import Formal.Cl3SecondMoment.D_rank2_pair

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma exists_perm_fin3_antitone (f : Fin 3 → ℤ) :
    ∃ σ : Equiv.Perm (Fin 3), f (σ 2) ≤ f (σ 1) ∧ f (σ 1) ≤ f (σ 0) := by
  have hs01_0 : (Equiv.swap (0 : Fin 3) 1) 0 = 1 := by decide
  have hs01_1 : (Equiv.swap (0 : Fin 3) 1) 1 = 0 := by decide
  have hs12_0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
  have hs12_1 : (Equiv.swap (1 : Fin 3) 2) 1 = 2 := by decide
  have hs12_2 : (Equiv.swap (1 : Fin 3) 2) 2 = 1 := by decide
  have hs02_0 : (Equiv.swap (0 : Fin 3) 2) 0 = 2 := by decide
  have hs02_1 : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := by decide
  have hs02_2 : (Equiv.swap (0 : Fin 3) 2) 2 = 0 := by decide
  obtain ⟨σ₁, h₁⟩ : ∃ σ₁ : Equiv.Perm (Fin 3), f (σ₁ 1) ≤ f (σ₁ 0) := by
    rcases le_total (f 1) (f 0) with h | h
    · exact ⟨Equiv.refl (Fin 3), h⟩
    · refine ⟨Equiv.swap 0 1, ?_⟩
      rw [hs01_1, hs01_0]
      exact h
  rcases le_total (f (σ₁ 2)) (f (σ₁ 1)) with h₂ | h₂
  · exact ⟨σ₁, h₂, h₁⟩
  · rcases le_total (f (σ₁ 2)) (f (σ₁ 0)) with h₃ | h₃
    · refine ⟨(Equiv.swap 1 2).trans σ₁, ?_, ?_⟩
      · simp only [Equiv.trans_apply, hs12_2, hs12_1]
        exact h₂
      · simp only [Equiv.trans_apply, hs12_1, hs12_0]
        exact h₃
    · refine ⟨((Equiv.swap 1 2).trans (Equiv.swap 0 2)).trans σ₁, ?_, ?_⟩
      · simp only [Equiv.trans_apply, hs12_2, hs12_1, hs02_1, hs02_2]
        exact h₁
      · simp only [Equiv.trans_apply, hs12_1, hs12_0, hs02_2, hs02_0]
        exact h₃

private lemma abs_le_of_mul_cube_abs_le {a b : ℤ} {g : ℕ} (hg : 1 ≤ g)
    (h : |(g : ℤ) * a ^ 3| ≤ |(g : ℤ) * b ^ 3|) : |a| ≤ |b| := by
  have ha3 : |(g : ℤ) * a ^ 3| = (g : ℤ) * (|a| * |a| * |a|) := by
    rw [show a ^ 3 = a * a * a by ring, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (by omega : (0 : ℤ) ≤ (g : ℤ))]
  have hb3 : |(g : ℤ) * b ^ 3| = (g : ℤ) * (|b| * |b| * |b|) := by
    rw [show b ^ 3 = b * b * b by ring, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (by omega : (0 : ℤ) ≤ (g : ℤ))]
  rw [ha3, hb3] at h
  rcases le_or_gt |a| |b| with hle | hlt
  · exact hle
  · have hb0 : 0 ≤ |b| := abs_nonneg b
    have ha_pos : 0 < |a| := lt_of_le_of_lt hb0 hlt
    have hsq : |b| * |b| ≤ |a| * |a| := mul_le_mul hlt.le hlt.le hb0 ha_pos.le
    have hcube : |b| * |b| * |b| < |a| * |a| * |a| :=
      calc |b| * |b| * |b|
          ≤ (|a| * |a|) * |b| := mul_le_mul_of_nonneg_right hsq hb0
        _ < (|a| * |a|) * |a| := mul_lt_mul_of_pos_left hlt (mul_pos ha_pos ha_pos)
    have hmul : (g : ℤ) * (|b| * |b| * |b|) < (g : ℤ) * (|a| * |a| * |a|) :=
      mul_lt_mul_of_pos_left hcube (by omega : (0 : ℤ) < (g : ℤ))
    linarith

private def m1ZeroFiber (B : ℝ) (t : M1ZeroTuple) : Set Rank2Pair :=
  {p : Rank2Pair |
    B ^ 4 ≤ (p.D : ℝ) ∧ (p.D : ℝ) < 2 * B ^ 4 ∧
    ∃ (dat : Rank2Datum p) (g : ℕ) (σ : ℤ),
      (σ = 1 ∨ σ = -1) ∧
      1 ≤ dat.v1 ∧ dat.M1 = 0 ∧ dat.y2 = t.y2 ∧ dat.y3 = t.y3 ∧
      IsM1ZeroTuple B (M1ZeroTuple.mk t.r2 t.r3 t.r4 t.d' t.y2 t.y3 p.D g) ∧
      dat.v1 = (g : ℤ) * t.r2 * t.r3 * t.r4 ∧
      dat.q2 = (g : ℤ) * t.r2 ^ 3 ∧ dat.q3 = (g : ℤ) * t.r3 ^ 3 ∧
      dat.q4 = (g : ℤ) * t.r4 ^ 3 ∧
      dat.n2 = σ * (t.d' : ℤ) * (g : ℤ) * t.r2 ∧
      dat.n3 = σ * (t.d' : ℤ) * (g : ℤ) * t.r3 ∧
      dat.n4 = σ * (t.d' : ℤ) * (g : ℤ) * t.r4}

private lemma exists_sorted_tuple_of_mem_dyadM1ZeroSet {B : ℝ} (hB : 2 ≤ B)
    {p : Rank2Pair} (hp : p ∈ dyadM1ZeroSet B) :
    ∃ t : M1ZeroTuple, IsSortedM1ZeroTuple B t ∧ p ∈ m1ZeroFiber B t := by
  rcases hp with ⟨hD_ge, hD_lt, d₀, hv1₀, hM1₀⟩
  obtain ⟨perm, hperm21, hperm10⟩ := exists_perm_fin3_antitone (fun i => |d₀.qF i|)
  obtain ⟨dat, -, -, hv1_eq, hM1_eq, -, -, hqF, -⟩ := datum_permute_s3 d₀ perm
  have hv1 : 1 ≤ dat.v1 := by omega
  have hM1 : dat.M1 = 0 := hM1_eq.trans hM1₀
  have hq43 : |dat.q4| ≤ |dat.q3| := by
    have h2 := hqF 2
    have h1 := hqF 1
    simp only [Rank2Datum.qF_two, Rank2Datum.qF_one] at h2 h1
    rw [h2, h1]
    exact hperm21
  have hq32 : |dat.q3| ≤ |dat.q2| := by
    have h1 := hqF 1
    have h0 := hqF 0
    simp only [Rank2Datum.qF_one, Rank2Datum.qF_zero] at h1 h0
    rw [h1, h0]
    exact hperm10
  obtain ⟨_, r2, r3, r4, g, d', σ, _, _Z2, _Z3, _Z4, _S2,
    -, -, -, -, hdom, htup, -, hrel, -⟩ :=
    (m1_zero_step1_reduction dat hB hD_ge hD_lt hv1 hM1).exists
  obtain ⟨-, -, hg, -, hσ⟩ := hdom
  obtain ⟨hv1_rel, hq2_rel, hq3_rel, hq4_rel, hn2_rel, hn3_rel, hn4_rel, -⟩ := hrel
  have hr43 : |r4| ≤ |r3| := by
    apply abs_le_of_mul_cube_abs_le hg
    rw [← hq4_rel, ← hq3_rel]
    exact hq43
  have hr32 : |r3| ≤ |r2| := by
    apply abs_le_of_mul_cube_abs_le hg
    rw [← hq3_rel, ← hq2_rel]
    exact hq32
  refine ⟨M1ZeroTuple.mk r2 r3 r4 d' dat.y2 dat.y3 p.D g, ⟨htup, hr43, hr32⟩, ?_⟩
  refine ⟨hD_ge, hD_lt, dat, g, σ, hσ, hv1, hM1, rfl, rfl, htup,
    hv1_rel, hq2_rel, hq3_rel, hq4_rel, ?_, ?_, ?_⟩
  · dsimp
    rw [hn2_rel]
    ring
  · dsimp
    rw [hn3_rel]
    ring
  · dsimp
    rw [hn4_rel]
    ring

private def m1ZeroSet1 (B : ℝ) : Set M1ZeroTuple :=
  {t : M1ZeroTuple |
    IsSortedM1ZeroTuple B t ∧
      (B ^ ((1 : ℝ) / 100) < |((t.r2 * t.r3 * t.r4 : ℤ) : ℝ)| ∨
        (t.d' : ℝ) ≤ B ^ ((98 : ℝ) / 100) ∨
        B ^ ((1 : ℝ) / 100) < (t.h : ℝ))}

private def m1ZeroSet2a (B : ℝ) : Set M1ZeroTuple :=
  {t : M1ZeroTuple | IsM1ZeroPart2 B t ∧ 1 ≤ t.g ∧ (t.g : ℝ) ≤ B ^ ((8 : ℝ) / 10)}

private def m1ZeroSet2b (B : ℝ) : Set M1ZeroTuple :=
  {t : M1ZeroTuple |
    IsM1ZeroPart2 B t ∧ B ^ ((8 : ℝ) / 10) < (t.g : ℝ) ∧ (t.g : ℝ) < 2 * B}

private lemma sorted_subset_union (B : ℝ) :
    {t : M1ZeroTuple | IsSortedM1ZeroTuple B t} ⊆
      m1ZeroSet1 B ∪ m1ZeroSet2a B ∪ m1ZeroSet2b B := by
  intro t ht
  by_cases h1 :
      B ^ ((1 : ℝ) / 100) < |((t.r2 * t.r3 * t.r4 : ℤ) : ℝ)| ∨
        (t.d' : ℝ) ≤ B ^ ((98 : ℝ) / 100) ∨
        B ^ ((1 : ℝ) / 100) < (t.h : ℝ)
  · exact Or.inl (Or.inl ⟨ht, h1⟩)
  · have hr_le : |((t.r2 * t.r3 * t.r4 : ℤ) : ℝ)| ≤ B ^ ((1 : ℝ) / 100) := by
      by_contra hc
      exact h1 (Or.inl (by linarith))
    have hd_gt : B ^ ((98 : ℝ) / 100) < (t.d' : ℝ) := by
      by_contra hc
      exact h1 (Or.inr (Or.inl (by linarith)))
    have hh_le : (t.h : ℝ) ≤ B ^ ((1 : ℝ) / 100) := by
      by_contra hc
      exact h1 (Or.inr (Or.inr (by linarith)))
    have hp2 : IsM1ZeroPart2 B t := ⟨ht, hr_le, hd_gt, hh_le⟩
    rcases le_or_gt (t.g : ℝ) (B ^ ((8 : ℝ) / 10)) with hg_le | hg_gt
    · exact Or.inl (Or.inr ⟨hp2, ht.1.g_pos, hg_le⟩)
    · exact Or.inr ⟨hp2, hg_gt, ht.1.g_lt⟩

private lemma ncard_le_ncard_of_subset_fin {α : Type*} {s t : Set α}
    (hs : s.Finite) (ht : t.Finite) (h : s ⊆ t) :
    s.ncard ≤ t.ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card s hs, Set.ncard_eq_toFinset_card t ht]
  exact Finset.card_le_card fun x hx =>
    (Set.Finite.mem_toFinset ht).mpr (h ((Set.Finite.mem_toFinset hs).mp hx))

private lemma ncard_le_add_three_of_subset {α : Type*} {s s₁ s₂ s₃ : Set α}
    (hs₁ : s₁.Finite) (hs₂ : s₂.Finite) (hs₃ : s₃.Finite)
    (hsub : s ⊆ s₁ ∪ s₂ ∪ s₃) :
    s.Finite ∧ s.ncard ≤ s₁.ncard + s₂.ncard + s₃.ncard := by
  classical
  have hs : s.Finite := ((hs₁.union hs₂).union hs₃).subset hsub
  refine ⟨hs, ?_⟩
  rw [Set.ncard_eq_toFinset_card s hs, Set.ncard_eq_toFinset_card s₁ hs₁,
    Set.ncard_eq_toFinset_card s₂ hs₂, Set.ncard_eq_toFinset_card s₃ hs₃]
  have hsub' : hs.toFinset ⊆ (hs₁.toFinset ∪ hs₂.toFinset) ∪ hs₃.toFinset := by
    intro x hx
    rw [Set.Finite.mem_toFinset] at hx
    rcases hsub hx with (hx₁ | hx₂) | hx₃
    · exact Finset.mem_union_left _
        (Finset.mem_union_left _ ((Set.Finite.mem_toFinset hs₁).mpr hx₁))
    · exact Finset.mem_union_left _
        (Finset.mem_union_right _ ((Set.Finite.mem_toFinset hs₂).mpr hx₂))
    · exact Finset.mem_union_right _ ((Set.Finite.mem_toFinset hs₃).mpr hx₃)
  calc hs.toFinset.card
      ≤ ((hs₁.toFinset ∪ hs₂.toFinset) ∪ hs₃.toFinset).card := Finset.card_le_card hsub'
    _ ≤ (hs₁.toFinset ∪ hs₂.toFinset).card + hs₃.toFinset.card := Finset.card_union_le _ _
    _ ≤ hs₁.toFinset.card + hs₂.toFinset.card + hs₃.toFinset.card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _

private lemma ncard_le_two_mul_ncard_of_subset_biUnion {α β : Type*}
    {A : Set α} {I : Set β} {F : β → Set α}
    (hA : A.Finite) (hI : I.Finite) (hF_fin : ∀ i, (F i).Finite)
    (hF_le : ∀ i, (F i).ncard ≤ 2)
    (hsub : A ⊆ ⋃ i ∈ I, F i) :
    A.ncard ≤ 2 * I.ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card A hA, Set.ncard_eq_toFinset_card I hI]
  have hsub' : hA.toFinset ⊆ hI.toFinset.biUnion (fun i => (hF_fin i).toFinset) := by
    intro x hx
    rw [Set.Finite.mem_toFinset] at hx
    rcases Set.mem_iUnion₂.mp (hsub hx) with ⟨i, hi, hxi⟩
    exact Finset.mem_biUnion.mpr ⟨i, (Set.Finite.mem_toFinset hI).mpr hi,
      (Set.Finite.mem_toFinset (hF_fin i)).mpr hxi⟩
  calc hA.toFinset.card
      ≤ (hI.toFinset.biUnion (fun i => (hF_fin i).toFinset)).card := Finset.card_le_card hsub'
    _ ≤ ∑ i ∈ hI.toFinset, (hF_fin i).toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ hI.toFinset, 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← Set.ncard_eq_toFinset_card (F i) (hF_fin i)]
        exact hF_le i
    _ = hI.toFinset.card * 2 := by simp
    _ = 2 * hI.toFinset.card := Nat.mul_comm _ _

theorem m1_zero_stratum_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 2 ≤ B →
      (dyadM1ZeroCount B : ℝ) ≤ C * B ^ ((3997 : ℝ) / 1000) := by
  obtain ⟨C1, hC1_pos, hpart1⟩ := m1_zero_part1
  obtain ⟨C2a, hC2a_pos, hsub2a⟩ := m1_zero_subcase2a
  obtain ⟨C2b, hC2b_pos, hsub2b⟩ := m1_zero_subcase2b
  let X0 : ℝ := 2 * ((10 : ℝ) ^ 10) ^ 4
  let N0 : ℕ := rank2Count X0
  refine ⟨(N0 : ℝ) + 2 * (C1 + C2a + C2b), by positivity, fun B hB => ?_⟩
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have hrpow_ge_one : (1 : ℝ) ≤ B ^ ((3997 : ℝ) / 1000) :=
    Real.one_le_rpow hB1 (by norm_num)
  have hrpow_nonneg : (0 : ℝ) ≤ B ^ ((3997 : ℝ) / 1000) := by linarith
  rcases lt_or_ge B ((10 : ℝ) ^ 10) with hB_lt | hB_ge
  · have hsub0 : dyadM1ZeroSet B ⊆ rank2Set X0 := by
      intro p hp
      simp only [mem_dyadM1ZeroSet_iff, mem_rank2Set_iff] at hp ⊢
      have hpow : B ^ 4 ≤ ((10 : ℝ) ^ 10) ^ 4 :=
        pow_le_pow_left₀ (by linarith) hB_lt.le 4
      dsimp only [X0]
      linarith [hp.2.1]
    have hcard_nat : dyadM1ZeroCount B ≤ N0 := by
      rw [dyadM1ZeroCount_eq_ncard, show N0 = (rank2Set X0).ncard from rank2Count_eq_ncard X0]
      exact ncard_le_ncard_of_subset_fin (dyadM1ZeroSet_finite B) (rank2Set_finite X0) hsub0
    have hcard_real : (dyadM1ZeroCount B : ℝ) ≤ (N0 : ℝ) := Nat.cast_le.mpr hcard_nat
    have hle_N0 : (dyadM1ZeroCount B : ℝ) ≤ (N0 : ℝ) * B ^ ((3997 : ℝ) / 1000) :=
      calc (dyadM1ZeroCount B : ℝ)
          ≤ (N0 : ℝ) * 1 := by linarith
        _ ≤ (N0 : ℝ) * B ^ ((3997 : ℝ) / 1000) :=
            mul_le_mul_of_nonneg_left hrpow_ge_one (Nat.cast_nonneg N0)
    have hC_le : (N0 : ℝ) ≤ (N0 : ℝ) + 2 * (C1 + C2a + C2b) := by linarith
    exact le_trans hle_N0 (mul_le_mul_of_nonneg_right hC_le hrpow_nonneg)
  · obtain ⟨hf1, hle1⟩ : (m1ZeroSet1 B).Finite ∧
        ((m1ZeroSet1 B).ncard : ℝ) ≤ C1 * B ^ ((3997 : ℝ) / 1000) := hpart1 B hB_ge
    obtain ⟨hf2a, hle2a⟩ : (m1ZeroSet2a B).Finite ∧
        ((m1ZeroSet2a B).ncard : ℝ) ≤ C2a * B ^ ((396 : ℝ) / 100) := hsub2a B hB_ge
    obtain ⟨hf2b, hle2b⟩ : (m1ZeroSet2b B).Finite ∧
        ((m1ZeroSet2b B).ncard : ℝ) ≤ C2b * B ^ ((39 : ℝ) / 10) := hsub2b B hB_ge
    obtain ⟨hfs, hsorted_card⟩ :=
      ncard_le_add_three_of_subset hf1 hf2a hf2b (sorted_subset_union B)
    have hsub_fib : dyadM1ZeroSet B ⊆
        ⋃ t ∈ {t : M1ZeroTuple | IsSortedM1ZeroTuple B t}, m1ZeroFiber B t := by
      intro p hp
      obtain ⟨t, ht, hp_mem⟩ := exists_sorted_tuple_of_mem_dyadM1ZeroSet hB hp
      exact Set.mem_iUnion₂.mpr ⟨t, ht, hp_mem⟩
    have hfib := fun t : M1ZeroTuple =>
      m1_zero_recovery_and_lattice.2.1.2.2 B hB t.r2 t.r3 t.r4 t.d' t.y2 t.y3
    have hdyad_le : (dyadM1ZeroSet B).ncard ≤
        2 * {t : M1ZeroTuple | IsSortedM1ZeroTuple B t}.ncard :=
      ncard_le_two_mul_ncard_of_subset_biUnion
        (dyadM1ZeroSet_finite B) hfs (fun t => (hfib t).1) (fun t => (hfib t).2) hsub_fib
    have hnat_bound : dyadM1ZeroCount B ≤
        2 * ((m1ZeroSet1 B).ncard + (m1ZeroSet2a B).ncard + (m1ZeroSet2b B).ncard) := by
      rw [dyadM1ZeroCount_eq_ncard]
      omega
    have hreal_bound : (dyadM1ZeroCount B : ℝ) ≤
        2 * (((m1ZeroSet1 B).ncard : ℝ) + ((m1ZeroSet2a B).ncard : ℝ) +
          ((m1ZeroSet2b B).ncard : ℝ)) := by
      have h := (Nat.cast_le (α := ℝ)).mpr hnat_bound
      push_cast at h
      exact h
    have hexp2a : B ^ ((396 : ℝ) / 100) ≤ B ^ ((3997 : ℝ) / 1000) :=
      Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)
    have hexp2b : B ^ ((39 : ℝ) / 10) ≤ B ^ ((3997 : ℝ) / 1000) :=
      Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)
    have hterm2a : C2a * B ^ ((396 : ℝ) / 100) ≤ C2a * B ^ ((3997 : ℝ) / 1000) :=
      mul_le_mul_of_nonneg_left hexp2a hC2a_pos.le
    have hterm2b : C2b * B ^ ((39 : ℝ) / 10) ≤ C2b * B ^ ((3997 : ℝ) / 1000) :=
      mul_le_mul_of_nonneg_left hexp2b hC2b_pos.le
    have hsum' : (dyadM1ZeroCount B : ℝ) ≤
        2 * (C1 * B ^ ((3997 : ℝ) / 1000) + C2a * B ^ ((3997 : ℝ) / 1000) +
          C2b * B ^ ((3997 : ℝ) / 1000)) := by
      linarith
    have hsum : (dyadM1ZeroCount B : ℝ) ≤
        2 * (C1 + C2a + C2b) * B ^ ((3997 : ℝ) / 1000) :=
      calc (dyadM1ZeroCount B : ℝ)
          ≤ 2 * (C1 * B ^ ((3997 : ℝ) / 1000) + C2a * B ^ ((3997 : ℝ) / 1000) +
              C2b * B ^ ((3997 : ℝ) / 1000)) := hsum'
        _ = 2 * (C1 + C2a + C2b) * B ^ ((3997 : ℝ) / 1000) := by ring
    have hC_le : 2 * (C1 + C2a + C2b) ≤ (N0 : ℝ) + 2 * (C1 + C2a + C2b) := by
      linarith [Nat.cast_nonneg (α := ℝ) N0]
    exact le_trans hsum (mul_le_mul_of_nonneg_right hC_le hrpow_nonneg)

end Cl3SecondMoment
end
