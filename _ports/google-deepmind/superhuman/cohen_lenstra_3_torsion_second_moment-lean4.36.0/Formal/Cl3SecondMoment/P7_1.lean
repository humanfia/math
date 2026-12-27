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
import Formal.Cl3SecondMoment.D_rank2_pair
import Formal.Cl3SecondMoment.D_rank2_datum
import Formal.Cl3SecondMoment.D_bad_data
import Formal.Cl3SecondMoment.D_strata
import Formal.Cl3SecondMoment.D_regimes
import Formal.Cl3SecondMoment.D_adm_spec
import Formal.Cl3SecondMoment.L3_datum_s3
import Formal.Cl3SecondMoment.L3_4
import Formal.Cl3SecondMoment.L3_strata_union
import Formal.Cl3SecondMoment.L7_step1
import Formal.Cl3SecondMoment.L7_step2
import Formal.Cl3SecondMoment.L7_step3a
import Formal.Cl3SecondMoment.L7_step3b
import Formal.Cl3SecondMoment.D_P12
import Formal.Cl3SecondMoment.D_arith_funcs
import Formal.Cl3SecondMoment.D_box_saving
import Formal.Cl3SecondMoment.D_cl_torsion
import Formal.Cl3SecondMoment.D_cubic_char
import Formal.Cl3SecondMoment.D_fourth_ideal
import Formal.Cl3SecondMoment.D_ideal_prim_conj
import Formal.Cl3SecondMoment.D_imag_quad
import Formal.Cl3SecondMoment.D_lattice_geom
import Formal.Cl3SecondMoment.D_local_type
import Formal.Cl3SecondMoment.D_minkowski_red_ideal
import Formal.Cl3SecondMoment.D_neg_fund_disc
import Formal.Cl3SecondMoment.D_parallelepiped_Kn
import Formal.Cl3SecondMoment.D_refined_lattice
import Formal.Cl3SecondMoment.D_shiu_split

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma median3_of_le {α : Type*} [LinearOrder α] {x y z : α}
    (hxy : x ≤ y) (hyz : y ≤ z) : median3 x y z = y := by
  unfold median3
  rw [_root_.min_eq_left hxy, _root_.max_eq_right hxy, _root_.min_eq_left hyz,
    _root_.max_eq_right hxy]

private lemma median3_of_le_ge {α : Type*} [LinearOrder α] {x y z : α}
    (hxz : x ≤ z) (hzy : z ≤ y) : median3 x y z = z := by
  have hxy : x ≤ y := _root_.le_trans hxz hzy
  unfold median3
  rw [_root_.min_eq_left hxy, _root_.max_eq_right hxy, _root_.min_eq_right hzy,
    _root_.max_eq_right hxz]

private lemma median3_of_ge_le {α : Type*} [LinearOrder α] {x y z : α}
    (hzx : z ≤ x) (hxy : x ≤ y) : median3 x y z = x := by
  have hzy : z ≤ y := _root_.le_trans hzx hxy
  unfold median3
  rw [_root_.min_eq_left hxy, _root_.max_eq_right hxy, _root_.min_eq_right hzy,
    _root_.max_eq_left hzx]

private lemma median3_comm_left {α : Type*} [LinearOrder α] (x y z : α) :
    median3 x y z = median3 y x z := by
  unfold median3
  rw [_root_.min_comm x y, _root_.max_comm x y]

private lemma median3_comm_right {α : Type*} [LinearOrder α] (x y z : α) :
    median3 x y z = median3 x z y := by
  rcases le_total x y with hxy | hyx
  · rcases le_total y z with hyz | hzy
    · rw [median3_of_le hxy hyz, median3_of_le_ge hxy hyz]
    · rcases le_total x z with hxz | hzx
      · rw [median3_of_le_ge hxz hzy, median3_of_le hxz hzy]
      · rw [median3_of_ge_le hzx hxy, median3_comm_left x z y, median3_of_le hzx hxy]
  · rcases le_total y z with hyz | hzy
    · rcases le_total x z with hxz | hzx
      · rw [median3_comm_left x y z, median3_of_le hyx hxz, median3_of_ge_le hyx hxz]
      · rw [median3_comm_left x y z, median3_of_le_ge hyz hzx,
          median3_comm_left x z y, median3_of_ge_le hyz hzx]
    · rw [median3_comm_left x y z, median3_of_ge_le hzy hyx,
        median3_comm_left x z y, median3_of_le_ge hzy hyx]

private lemma median3_perm {α : Type*} [LinearOrder α] (f : Fin 3 → α)
    (σ : Equiv.Perm (Fin 3)) :
    median3 (f (σ 0)) (f (σ 1)) (f (σ 2)) = median3 (f 0) (f 1) (f 2) := by
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  generalize σ 0 = i at h01 h02 ⊢
  generalize σ 1 = j at h01 h12 ⊢
  generalize σ 2 = k at h02 h12 ⊢
  fin_cases i <;> fin_cases j <;> fin_cases k <;> try contradiction
  · rfl
  · exact median3_comm_right _ _ _
  · exact median3_comm_left _ _ _
  · rw [median3_comm_right, median3_comm_left]; rfl
  · rw [median3_comm_left, median3_comm_right]; rfl
  · rw [median3_comm_left, median3_comm_right, median3_comm_left]; rfl

private lemma exists_perm_mono {α : Type*} [LinearOrder α] (f : Fin 3 → α) :
    ∃ σ : Equiv.Perm (Fin 3), f (σ 0) ≤ f (σ 1) ∧ f (σ 1) ≤ f (σ 2) := by
  rcases le_total (f 0) (f 1) with h01 | h10
  · rcases le_total (f 1) (f 2) with h12 | h21
    · exact ⟨1, h01, h12⟩
    · rcases le_total (f 0) (f 2) with h02 | h20
      · refine ⟨Equiv.swap (1 : Fin 3) 2, ?_⟩
        rw [show (Equiv.swap (1 : Fin 3) 2) 0 = 0 by decide,
            show (Equiv.swap (1 : Fin 3) 2) 1 = 2 by decide,
            show (Equiv.swap (1 : Fin 3) 2) 2 = 1 by decide]
        exact ⟨h02, h21⟩
      · let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
        refine ⟨σ, ?_⟩
        rw [show σ 0 = 2 by decide, show σ 1 = 0 by decide, show σ 2 = 1 by decide]
        exact ⟨h20, h01⟩
  · rcases le_total (f 0) (f 2) with h02 | h20
    · refine ⟨Equiv.swap (0 : Fin 3) 1, ?_⟩
      rw [show (Equiv.swap (0 : Fin 3) 1) 0 = 1 by decide,
          show (Equiv.swap (0 : Fin 3) 1) 1 = 0 by decide,
          show (Equiv.swap (0 : Fin 3) 1) 2 = 2 by decide]
      exact ⟨h10, h02⟩
    · rcases le_total (f 1) (f 2) with h12 | h21
      · let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
        refine ⟨σ, ?_⟩
        rw [show σ 0 = 1 by decide, show σ 1 = 2 by decide, show σ 2 = 0 by decide]
        exact ⟨h12, h20⟩
      · refine ⟨Equiv.swap (0 : Fin 3) 2, ?_⟩
        rw [show (Equiv.swap (0 : Fin 3) 2) 0 = 2 by decide,
            show (Equiv.swap (0 : Fin 3) 2) 1 = 1 by decide,
            show (Equiv.swap (0 : Fin 3) 2) 2 = 0 by decide]
        exact ⟨h21, h10⟩

private lemma exists_perm_anti {α : Type*} [LinearOrder α] (f : Fin 3 → α) :
    ∃ σ : Equiv.Perm (Fin 3), f (σ 1) ≤ f (σ 0) ∧ f (σ 2) ≤ f (σ 1) := by
  obtain ⟨σ, h01, h12⟩ := exists_perm_mono f
  refine ⟨σ * Equiv.swap (0 : Fin 3) 2, ?_, ?_⟩
  · simp only [Equiv.Perm.mul_apply]
    rw [show (Equiv.swap (0 : Fin 3) 2) 1 = 1 by decide,
        show (Equiv.swap (0 : Fin 3) 2) 0 = 2 by decide]
    exact h12
  · simp only [Equiv.Perm.mul_apply]
    rw [show (Equiv.swap (0 : Fin 3) 2) 2 = 0 by decide,
        show (Equiv.swap (0 : Fin 3) 2) 1 = 1 by decide]
    exact h01

private lemma exists_sorted_witness {B : ℝ} {p : Rank2Pair} (hp : p ∈ dyadNondegSet B) :
    ∃ d' : Rank2Datum p,
      (∃ b1 : BoxR1, RealizesBoxR1 B b1 d') ∨ (∃ b2 : BoxR2, RealizesBoxR2 B b2 d') := by
  rcases hp with ⟨hD_lo, hD_hi, d, hd⟩
  let δ : Fin 3 → ℝ := fun i =>
    boxDelta (dyadPow (d.yF i) : ℝ) (dyadPow d.v1.natAbs : ℝ)
      (dyadPow d.M1.natAbs : ℝ) (dyadPow (d.nF i).natAbs : ℝ)
  by_cases hmed : (1 : ℝ) / 1000 ≤ median3 (δ 0) (δ 1) (δ 2)
  · obtain ⟨σ, hn10, hn21⟩ := exists_perm_anti (fun i : Fin 3 => (d.nF i).natAbs)
    obtain ⟨d', -, -, hv1, hM1, hyF, -, -, -, hnF, hnd, -, -, -⟩ := datum_permute_s3 d σ
    refine ⟨d', Or.inl ⟨d'.toBoxR1, hD_lo, hD_hi, hnd.mpr hd, rfl, ?_, ?_, ?_⟩⟩
    · change (d'.nF 1).natAbs ≤ (d'.nF 0).natAbs
      rw [hnF 1, hnF 0]
      exact hn10
    · change (d'.nF 2).natAbs ≤ (d'.nF 1).natAbs
      rw [hnF 2, hnF 1]
      exact hn21
    · have hdelta_eq :
          boxDeltaMid (d'.toBoxR1.Y2 : ℝ) (d'.toBoxR1.Y3 : ℝ) (d'.toBoxR1.Y4 : ℝ)
            (d'.toBoxR1.V : ℝ) (d'.toBoxR1.M : ℝ) (d'.toBoxR1.H2 : ℝ) (d'.toBoxR1.H3 : ℝ)
            (dyadPow d'.n4.natAbs : ℝ) =
          median3 (δ (σ 0)) (δ (σ 1)) (δ (σ 2)) := by
        change median3
          (boxDelta (dyadPow (d'.yF 0) : ℝ) (dyadPow d'.v1.natAbs : ℝ)
            (dyadPow d'.M1.natAbs : ℝ) (dyadPow (d'.nF 0).natAbs : ℝ))
          (boxDelta (dyadPow (d'.yF 1) : ℝ) (dyadPow d'.v1.natAbs : ℝ)
            (dyadPow d'.M1.natAbs : ℝ) (dyadPow (d'.nF 1).natAbs : ℝ))
          (boxDelta (dyadPow (d'.yF 2) : ℝ) (dyadPow d'.v1.natAbs : ℝ)
            (dyadPow d'.M1.natAbs : ℝ) (dyadPow (d'.nF 2).natAbs : ℝ)) = _
        rw [hv1, hM1, hyF 0, hyF 1, hyF 2, hnF 0, hnF 1, hnF 2]
      rw [hdelta_eq, median3_perm δ σ]
      exact hmed
  · have hmed_lt : median3 (δ 0) (δ 1) (δ 2) < (1 : ℝ) / 1000 := not_le.mp hmed
    obtain ⟨σ, hδ01, hδ12⟩ := exists_perm_mono δ
    obtain ⟨d', -, -, hv1, hM1, hyF, -, -, -, hnF, hnd, -, -, -⟩ := datum_permute_s3 d σ
    have hd2 : d'.toBoxR2.delta2 = δ (σ 0) := by
      change boxDelta (dyadPow (d'.yF 0) : ℝ) (dyadPow d'.v1.natAbs : ℝ)
        (dyadPow d'.M1.natAbs : ℝ) (dyadPow (d'.nF 0).natAbs : ℝ) = _
      rw [hv1, hM1, hyF 0, hnF 0]
    have hd3 : d'.toBoxR2.delta3 = δ (σ 1) := by
      change boxDelta (dyadPow (d'.yF 1) : ℝ) (dyadPow d'.v1.natAbs : ℝ)
        (dyadPow d'.M1.natAbs : ℝ) (dyadPow (d'.nF 1).natAbs : ℝ) = _
      rw [hv1, hM1, hyF 1, hnF 1]
    have hd4 : d'.toBoxR2.delta4 = δ (σ 2) := by
      change boxDelta (dyadPow (d'.yF 2) : ℝ) (dyadPow d'.v1.natAbs : ℝ)
        (dyadPow d'.M1.natAbs : ℝ) (dyadPow (d'.nF 2).natAbs : ℝ) = _
      rw [hv1, hM1, hyF 2, hnF 2]
    refine ⟨d', Or.inr ⟨d'.toBoxR2, hD_lo, hD_hi, hnd.mpr hd, rfl, ?_, ?_, ?_⟩⟩
    · rw [hd2, hd3]; exact hδ01
    · rw [hd3, hd4]; exact hδ12
    · rw [hd3, ← median3_of_le hδ01 hδ12, median3_perm δ σ]
      exact hmed_lt

private lemma isNondeg_nVec_ne_zero {p : Rank2Pair} {d : Rank2Datum p} (hd : d.IsNondeg) :
    d.nVec ≠ (0, 0, 0) := by
  intro h0
  have hn2 : d.n2 = 0 := congrArg Prod.fst h0
  exact hd.2.2 (by simp [hn2])

theorem nondeg_stratum_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 2 ≤ B → (dyadNondegCount B : ℝ) ≤ C * B ^ 4 := by
  obtain ⟨C1, hC1_pos, hstep1⟩ := nondeg_step1_bound
  obtain ⟨C2, hC2_pos, hstep2⟩ := nondeg_step2_bound
  obtain ⟨C3a, hC3a_pos, hstep3a⟩ := nondeg_step3a_bound
  obtain ⟨C3b, hC3b_pos, hstep3b⟩ := nondeg_step3b_bound
  let C0 : ℝ := (rank2Count (2 * thresholdB1 ^ 4) : ℝ)
  have hC0_nonneg : 0 ≤ C0 := Nat.cast_nonneg _
  refine ⟨C0 + C1 + C2 + C3a + C3b, by linarith, fun B hB => ?_⟩
  have hB_nonneg : 0 ≤ B := by linarith
  have hB4_ge_one : (1 : ℝ) ≤ B ^ 4 := one_le_pow₀ (by linarith : (1 : ℝ) ≤ B)
  have hB4_nonneg : 0 ≤ B ^ 4 := by linarith
  by_cases hB_small : B < thresholdB1
  · have hsub : dyadNondegSet B ⊆ rank2Set (2 * thresholdB1 ^ 4) := by
      intro p hp
      have hpow : B ^ 4 ≤ thresholdB1 ^ 4 := pow_le_pow_left₀ hB_nonneg hB_small.le 4
      show (p.D : ℝ) ≤ 2 * thresholdB1 ^ 4
      linarith [hp.2.1]
    have hcard_le : dyadNondegCount B ≤ rank2Count (2 * thresholdB1 ^ 4) := by
      rw [dyadNondegCount_eq_ncard, rank2Count_eq_ncard]
      exact Set.ncard_le_ncard hsub (rank2Set_finite (2 * thresholdB1 ^ 4))
    have hcast : (dyadNondegCount B : ℝ) ≤ C0 := Nat.cast_le.mpr hcard_le
    nlinarith
  · have hB_ge : thresholdB1 ≤ B := not_lt.mp hB_small
    obtain ⟨S1, hS1_mem, hS1_card⟩ := hstep1 B hB_ge
    obtain ⟨hT2_fin, hT2_card⟩ := hstep2 B hB_ge
    obtain ⟨hT3a_fin, hT3a_card⟩ := hstep3a B hB_ge
    let T1 : Set (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) := (S1 : Set _)
    let T2 : Set (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) :=
      {t | ∃ (p : Rank2Pair) (d : Rank2Datum p),
        ((∃ b1 : BoxR1, RealizesBoxR1 B b1 d) ∨
          (∃ b2 : BoxR2, RealizesBoxR2 B b2 d)) ∧
        B ^ ((10 : ℝ) ^ (-6 : ℤ)) <
          (d.badPrimeSpec.A0 : ℝ) * (d.badPrimeSpec.Mbad : ℝ) ∧
        d.sevenTuple = t}
    let T3a : Set (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) :=
      {t | ∃ (p : Rank2Pair) (d : Rank2Datum p),
        ((∃ b1 : BoxR1, RealizesBoxR1 B b1 d ∧ b1.Pi1 B ≤ B ^ (1 / 100 : ℝ)) ∨
          (∃ b2 : BoxR2, RealizesBoxR2 B b2 d ∧ b2.Pi2 B ≤ B ^ (1 / 100 : ℝ))) ∧
        (d.A0 : ℝ) * (d.Mbad : ℝ) ≤ B ^ (1 / 1000000 : ℝ) ∧
        B ^ (1 / 100 : ℝ) < (d.D0 : ℝ) ∧
        d.sevenTuple = t}
    let T3b : Set (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) :=
      {t | ∃ (p : Rank2Pair) (d : Rank2Datum p),
        ((∃ b1 : BoxR1, RealizesBoxR1 B b1 d ∧ b1.Pi1 B ≤ B ^ ((1 : ℝ) / 100)) ∨
          (∃ b2 : BoxR2, RealizesBoxR2 B b2 d ∧ b2.Pi2 B ≤ B ^ ((1 : ℝ) / 100))) ∧
        (d.A0 : ℝ) * (d.Mbad : ℝ) ≤ B ^ ((1 : ℝ) / (10 : ℝ) ^ (6 : ℕ)) ∧
        (d.D0 : ℝ) ≤ B ^ ((1 : ℝ) / 100) ∧
        d.sevenTuple = t}
    obtain ⟨hT3b_fin, hT3b_card⟩ := hstep3b B hB_ge T3b rfl
    let U : Set (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) := (T1 ∪ T2) ∪ (T3a ∪ T3b)
    have hU_fin : U.Finite := (S1.finite_toSet.union hT2_fin).union (hT3a_fin.union hT3b_fin)
    have : _root_.Finite U := hU_fin.to_subtype
    let w : ∀ p : dyadNondegSet B, Rank2Datum p.1 :=
      fun p => Classical.choose (exists_sorted_witness p.2)
    have hw : ∀ p : dyadNondegSet B,
        (∃ b1 : BoxR1, RealizesBoxR1 B b1 (w p)) ∨
        (∃ b2 : BoxR2, RealizesBoxR2 B b2 (w p)) :=
      fun p => Classical.choose_spec (exists_sorted_witness p.2)
    have hw_nd : ∀ p : dyadNondegSet B, (w p).IsNondeg := fun p => by
      rcases hw p with ⟨b1, hb1⟩ | ⟨b2, hb2⟩
      · exact hb1.2.2.1
      · exact hb2.2.2.1
    have hmem_U : ∀ p : dyadNondegSet B, (w p).sevenTuple ∈ U := fun p => by
      have hexp1 : ((10 : ℝ) ^ (-6 : ℤ)) = (1 / 1000000 : ℝ) := by norm_num
      have hexp2 : ((10 : ℝ) ^ (-6 : ℤ)) = (1 : ℝ) / (10 : ℝ) ^ (6 : ℕ) := by norm_num
      by_cases hbad :
          B ^ ((10 : ℝ) ^ (-6 : ℤ)) <
            ((w p).badPrimeSpec.A0 : ℝ) * ((w p).badPrimeSpec.Mbad : ℝ)
      · exact Or.inl (Or.inr ⟨p.1, w p, hw p, hbad, rfl⟩)
      · have hbad_le :
            ((w p).badPrimeSpec.A0 : ℝ) * ((w p).badPrimeSpec.Mbad : ℝ) ≤
              B ^ ((10 : ℝ) ^ (-6 : ℤ)) :=
          not_lt.mp hbad
        have hbad1 : ((w p).A0 : ℝ) * ((w p).Mbad : ℝ) ≤ B ^ (1 / 1000000 : ℝ) := by
          rw [← hexp1]; exact hbad_le
        have hbad2 :
            ((w p).A0 : ℝ) * ((w p).Mbad : ℝ) ≤ B ^ ((1 : ℝ) / (10 : ℝ) ^ (6 : ℕ)) := by
          rw [← hexp2]; exact hbad_le
        rcases hw p with ⟨b1, hb1⟩ | ⟨b2, hb2⟩
        · by_cases hpi : B ^ ((1 : ℝ) / 100) < b1.Pi1 B
          · exact Or.inl (Or.inl ((hS1_mem _).mpr
              ⟨p.1, w p, Or.inl ⟨b1, hb1, hpi⟩, hbad_le, rfl⟩))
          · have hpi_le : b1.Pi1 B ≤ B ^ ((1 : ℝ) / 100) := not_lt.mp hpi
            by_cases hD0 : B ^ (1 / 100 : ℝ) < ((w p).D0 : ℝ)
            · exact Or.inr (Or.inl ⟨p.1, w p, Or.inl ⟨b1, hb1, hpi_le⟩, hbad1, hD0, rfl⟩)
            · exact Or.inr (Or.inr
                ⟨p.1, w p, Or.inl ⟨b1, hb1, hpi_le⟩, hbad2, not_lt.mp hD0, rfl⟩)
        · by_cases hpi : B ^ ((1 : ℝ) / 100) < b2.Pi2 B
          · exact Or.inl (Or.inl ((hS1_mem _).mpr
              ⟨p.1, w p, Or.inr ⟨b2, hb2, hpi⟩, hbad_le, rfl⟩))
          · have hpi_le : b2.Pi2 B ≤ B ^ ((1 : ℝ) / 100) := not_lt.mp hpi
            by_cases hD0 : B ^ (1 / 100 : ℝ) < ((w p).D0 : ℝ)
            · exact Or.inr (Or.inl ⟨p.1, w p, Or.inr ⟨b2, hb2, hpi_le⟩, hbad1, hD0, rfl⟩)
            · exact Or.inr (Or.inr
                ⟨p.1, w p, Or.inr ⟨b2, hb2, hpi_le⟩, hbad2, not_lt.mp hD0, rfl⟩)
    let g : dyadNondegSet B → U := fun p => ⟨(w p).sevenTuple, hmem_U p⟩
    have hg_inj : Function.Injective g := by
      intro p₁ p₂ hgp
      have ht : (w p₁).sevenTuple = (w p₂).sevenTuple := congrArg Subtype.val hgp
      have hd₁ := hw_nd p₁
      have hd₂ := hw_nd p₂
      exact Subtype.ext (datum_unique_recovery (w p₁) (w p₂)
        hd₁.1 hd₁.2.1 (isNondeg_nVec_ne_zero hd₁)
        hd₂.1 hd₂.2.1 (isNondeg_nVec_ne_zero hd₂) ht)
    have hcount_le : dyadNondegCount B ≤ U.ncard := by
      rw [dyadNondegCount, Set.ncard_def]
      exact Nat.card_le_card_of_injective g hg_inj
    have hT1_ncard : T1.ncard = S1.card := Set.ncard_coe_finset S1
    have hU_ncard : U.ncard ≤ S1.card + T2.ncard + T3a.ncard + T3b.ncard := by
      have h1 : U.ncard ≤ (T1 ∪ T2).ncard + (T3a ∪ T3b).ncard := Set.ncard_union_le _ _
      have h2 : (T1 ∪ T2).ncard ≤ T1.ncard + T2.ncard := Set.ncard_union_le _ _
      have h3 : (T3a ∪ T3b).ncard ≤ T3a.ncard + T3b.ncard := Set.ncard_union_le _ _
      omega
    have hnat : dyadNondegCount B ≤ S1.card + T2.ncard + T3a.ncard + T3b.ncard :=
      _root_.le_trans hcount_le hU_ncard
    have hreal :
        (dyadNondegCount B : ℝ) ≤
          (S1.card : ℝ) + (T2.ncard : ℝ) + (T3a.ncard : ℝ) + (T3b.ncard : ℝ) := by
      exact_mod_cast hnat
    nlinarith

end Cl3SecondMoment
end
