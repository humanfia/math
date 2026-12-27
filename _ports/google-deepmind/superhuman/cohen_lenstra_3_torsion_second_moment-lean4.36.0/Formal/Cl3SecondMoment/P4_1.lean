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
import Formal.Cl3SecondMoment.D_v1_zero_tuple
import Formal.Cl3SecondMoment.L3_strata_union
import Formal.Cl3SecondMoment.L4_1_red
import Formal.Cl3SecondMoment.L4_1_case1
import Formal.Cl3SecondMoment.L4_1_case2
import Formal.Cl3SecondMoment.L4_1_case3_cnt
import Formal.Cl3SecondMoment.D_arith_funcs
import Formal.Cl3SecondMoment.D_cl_torsion
import Formal.Cl3SecondMoment.D_ideal_prim_conj
import Formal.Cl3SecondMoment.D_imag_quad
import Formal.Cl3SecondMoment.D_lattice_geom
import Formal.Cl3SecondMoment.D_minkowski_red_ideal
import Formal.Cl3SecondMoment.D_neg_fund_disc
import Formal.Cl3SecondMoment.D_rank2_datum
import Formal.Cl3SecondMoment.D_rank2_pair

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

theorem v1_zero_stratum_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 2 ≤ B → (dyadV1ZeroCount B : ℝ) ≤ C * B ^ (3.999 : ℝ) := by
  obtain ⟨C1, hC1_pos, hC1⟩ := v1_zero_case1
  obtain ⟨C2, hC2_pos, hC2⟩ := v1_zero_case2
  obtain ⟨C3, hC3_pos, hC3⟩ := v1_zero_case3
  let C0 : ℝ := (rank2Count (2 * 100 ^ 4) : ℝ) + 1
  have hC0_pos : 0 < C0 := by
    dsimp only [C0]
    positivity
  let C : ℝ := C0 + C1 + C2 + C3
  refine ⟨C, by dsimp only [C]; linarith, fun B hB => ?_⟩
  have hpow_nonneg : (0 : ℝ) ≤ B ^ (3.999 : ℝ) :=
    Real.rpow_nonneg (by linarith) _
  by_cases hB100 : B ≤ 100
  · have hsub : dyadV1ZeroSet B ⊆ rank2Set (2 * 100 ^ 4) := by
      intro p hp
      rw [mem_rank2Set_iff]
      have hB4 : B ^ 4 ≤ (100 : ℝ) ^ 4 := pow_le_pow_left₀ (by linarith) hB100 4
      linarith [hp.2.1]
    have hcard : dyadV1ZeroCount B ≤ rank2Count (2 * 100 ^ 4) := by
      rw [dyadV1ZeroCount_eq_ncard, rank2Count_eq_ncard]
      exact Set.ncard_le_ncard hsub (rank2Set_finite (2 * 100 ^ 4))
    have hcard_real : (dyadV1ZeroCount B : ℝ) ≤ C0 := by
      have h1 : (dyadV1ZeroCount B : ℝ) ≤ (rank2Count (2 * 100 ^ 4) : ℝ) := by
        exact_mod_cast hcard
      dsimp only [C0]
      linarith
    have hpow : (1 : ℝ) ≤ B ^ (3.999 : ℝ) :=
      Real.one_le_rpow (by linarith) (by norm_num)
    calc (dyadV1ZeroCount B : ℝ)
        ≤ C0 := hcard_real
      _ = C0 * 1 := (mul_one C0).symm
      _ ≤ C0 * B ^ (3.999 : ℝ) := mul_le_mul_of_nonneg_left hpow hC0_pos.le
      _ ≤ C * B ^ (3.999 : ℝ) :=
          mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) hpow_nonneg
  · have hBgt : 100 < B := not_le.mp hB100
    let S1 : Set V1ZeroTuple :=
      {t : V1ZeroTuple | IsV1ZeroTuple B t ∧ ∃ j k : Fin 3, j ≠ k ∧ t.X j = t.X k}
    let S2 : Set V1ZeroTuple :=
      {t : V1ZeroTuple | IsV1ZeroTuple B t ∧
        (∀ j k : Fin 3, j ≠ k → t.X j ≠ t.X k) ∧
        (B ^ (0.002 : ℝ) < (t.d2 : ℝ) * (t.d3 : ℝ) * (t.d4 : ℝ) ∨
          (∃ j k : Fin 3, j ≠ k ∧
            B ^ (0.002 : ℝ) < (Nat.gcd (t.q j).natAbs (t.q k).natAbs : ℝ)) ∨
          (∃ j k : Fin 3, j ≠ k ∧
            B ^ (0.002 : ℝ) < (Nat.gcd (t.m j) (t.m k) : ℝ)) ∨
          (∃ j : Fin 3, ((t.q j).natAbs : ℝ) < B ^ (0.996 : ℝ)) ∨
          (∃ j k : Fin 3, j ≠ k ∧ (t.m j : ℝ) * (t.m k : ℝ) < B ^ (1.996 : ℝ)))}
    let S3 : Set V1ZeroTuple := {t : V1ZeroTuple | IsV1ZeroCase3 B t}
    obtain ⟨hS1_fin, hS1_card⟩ := hC1 B hBgt
    obtain ⟨hS2_fin, hS2_card⟩ := hC2 B hBgt S2 rfl
    obtain ⟨hS3_fin, hS3_card⟩ := hC3 B hBgt
    have hfin_union : (S1 ∪ S2 ∪ S3).Finite := (hS1_fin.union hS2_fin).union hS3_fin
    have hcover : ∀ t : V1ZeroTuple, IsV1ZeroTuple B t → t ∈ S1 ∪ S2 ∪ S3 := by
      intro t hvalid
      by_cases hX : ∃ j k : Fin 3, j ≠ k ∧ t.X j = t.X k
      · exact Or.inl (Or.inl ⟨hvalid, hX⟩)
      · have hX_dist : ∀ j k : Fin 3, j ≠ k → t.X j ≠ t.X k :=
          fun j k hjk heq => hX ⟨j, k, hjk, heq⟩
        by_cases htrig :
            B ^ (0.002 : ℝ) < (t.d2 : ℝ) * (t.d3 : ℝ) * (t.d4 : ℝ) ∨
              (∃ j k : Fin 3, j ≠ k ∧
                B ^ (0.002 : ℝ) < (Nat.gcd (t.q j).natAbs (t.q k).natAbs : ℝ)) ∨
              (∃ j k : Fin 3, j ≠ k ∧
                B ^ (0.002 : ℝ) < (Nat.gcd (t.m j) (t.m k) : ℝ)) ∨
              (∃ j : Fin 3, ((t.q j).natAbs : ℝ) < B ^ (0.996 : ℝ)) ∨
              (∃ j k : Fin 3, j ≠ k ∧ (t.m j : ℝ) * (t.m k : ℝ) < B ^ (1.996 : ℝ))
        · exact Or.inl (Or.inr ⟨hvalid, hX_dist, htrig⟩)
        · refine Or.inr
            { valid := hvalid
              X_distinct := hX_dist
              d_prod_le := not_lt.mp fun h => htrig (Or.inl h)
              q_gcd_le := fun j k hjk =>
                not_lt.mp fun h => htrig (Or.inr (Or.inl ⟨j, k, hjk, h⟩))
              m_gcd_le := fun j k hjk =>
                not_lt.mp fun h => htrig (Or.inr (Or.inr (Or.inl ⟨j, k, hjk, h⟩)))
              q_ge := fun j =>
                not_lt.mp fun h => htrig (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, h⟩))))
              mm_ge := fun j k hjk =>
                not_lt.mp fun h => htrig (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, k, hjk, h⟩)))) }
    have hred := v1_zero_reduction hB
    have hex : ∀ p : dyadV1ZeroSet B,
        ∃ (t : V1ZeroTuple) (d : Rank2Datum p.1) (w' : Fin 3 → ℤ),
          d.v1 = 0 ∧ IsV1ZeroTuple B t ∧
          (∀ j k l : Fin 3, j ≠ k → j ≠ l → k ≠ l →
            d.yF j = t.d k * t.d l * t.m k * t.m l ∧
            (d.yF j : ℝ) < B ^ 2 ∧
            d.qF j = (t.d k : ℤ) * (t.d l : ℤ) * t.q j ∧
            |(d.qF j : ℝ)| < 2 * B ∧
            t.q k * t.q l * w' j = t.X j - t.X k - t.X l ∧
            t.q j ∣ t.X k - t.X l ∧
            (p.1.D : ℤ) * (t.q2 * t.q3 * t.q4) ^ 2 =
              4 * t.X k * t.X l - (t.X j - t.X k - t.X l) ^ 2) := by
      intro p
      obtain ⟨hp1, hp2, d, hdv1⟩ := p.2
      obtain ⟨t, w', hvalid, hcond⟩ := hred.1 p.1 d hp1 hp2 hdv1
      exact ⟨t, d, w', hdv1, hvalid, hcond⟩
    let f : dyadV1ZeroSet B → (S1 ∪ S2 ∪ S3 : Set V1ZeroTuple) := fun p =>
      ⟨(hex p).choose, by
        obtain ⟨_, _, _, hvalid, _⟩ := (hex p).choose_spec
        exact hcover _ hvalid⟩
    have hf_inj : Function.Injective f := by
      intro p₁ p₂ hfeq
      have hteq : (hex p₁).choose = (hex p₂).choose := congrArg Subtype.val hfeq
      obtain ⟨d₁, w₁', hd₁, hvalid₁, hcond₁⟩ := (hex p₁).choose_spec
      obtain ⟨d₂, w₂', hd₂, _, hcond₂⟩ := (hex p₂).choose_spec
      rw [← hteq] at hcond₂
      exact Subtype.ext (hred.2 p₁.1 p₂.1 d₁ d₂ (hex p₁).choose w₁' w₂'
        p₁.2.1 p₁.2.2.1 hd₁ p₂.2.1 p₂.2.2.1 hd₂ hvalid₁ hcond₁ hcond₂)
    have : _root_.Finite (S1 ∪ S2 ∪ S3 : Set V1ZeroTuple) := hfin_union.to_subtype
    let : Fintype (dyadV1ZeroSet B) := Fintype.ofFinite (dyadV1ZeroSet B)
    let : Fintype (S1 ∪ S2 ∪ S3 : Set V1ZeroTuple) :=
      Fintype.ofFinite (S1 ∪ S2 ∪ S3 : Set V1ZeroTuple)
    have hc1 : dyadV1ZeroCount B = Fintype.card (dyadV1ZeroSet B) := by
      change Nat.card (dyadV1ZeroSet B) = Fintype.card (dyadV1ZeroSet B)
      exact Nat.card_eq_fintype_card
    have hc2_nat : Nat.card (S1 ∪ S2 ∪ S3 : Set V1ZeroTuple) = (S1 ∪ S2 ∪ S3).ncard :=
      (Set.ncard_def (S1 ∪ S2 ∪ S3)).symm
    have hc2 : (S1 ∪ S2 ∪ S3).ncard = Fintype.card (S1 ∪ S2 ∪ S3 : Set V1ZeroTuple) :=
      hc2_nat.symm.trans Nat.card_eq_fintype_card
    have hcard_le : dyadV1ZeroCount B ≤ (S1 ∪ S2 ∪ S3).ncard := by
      rw [hc1, hc2]
      exact Fintype.card_le_of_injective f hf_inj
    have hunion_le : (S1 ∪ S2 ∪ S3).ncard ≤ S1.ncard + S2.ncard + S3.ncard :=
      Nat.le_trans (Set.ncard_union_le (S1 ∪ S2) S3)
        (Nat.add_le_add_right (Set.ncard_union_le S1 S2) _)
    have hcount_real :
        (dyadV1ZeroCount B : ℝ) ≤ (S1.ncard : ℝ) + (S2.ncard : ℝ) + (S3.ncard : ℝ) := by
      have hnat : dyadV1ZeroCount B ≤ S1.ncard + S2.ncard + S3.ncard :=
        Nat.le_trans hcard_le hunion_le
      exact_mod_cast hnat
    have hpow1 : B ^ (3.1 : ℝ) ≤ B ^ (3.999 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hpow3 : B ^ (3.95 : ℝ) ≤ B ^ (3.999 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    calc (dyadV1ZeroCount B : ℝ)
        ≤ (S1.ncard : ℝ) + (S2.ncard : ℝ) + (S3.ncard : ℝ) := hcount_real
      _ ≤ C1 * B ^ (3.1 : ℝ) + C2 * B ^ (3.999 : ℝ) + C3 * B ^ (3.95 : ℝ) :=
          add_le_add (add_le_add hS1_card hS2_card) hS3_card
      _ ≤ C1 * B ^ (3.999 : ℝ) + C2 * B ^ (3.999 : ℝ) + C3 * B ^ (3.999 : ℝ) :=
          add_le_add
            (add_le_add (mul_le_mul_of_nonneg_left hpow1 hC1_pos.le) le_rfl)
            (mul_le_mul_of_nonneg_left hpow3 hC3_pos.le)
      _ = (C1 + C2 + C3) * B ^ (3.999 : ℝ) := by ring
      _ ≤ C * B ^ (3.999 : ℝ) :=
          mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) hpow_nonneg

end Cl3SecondMoment
end
