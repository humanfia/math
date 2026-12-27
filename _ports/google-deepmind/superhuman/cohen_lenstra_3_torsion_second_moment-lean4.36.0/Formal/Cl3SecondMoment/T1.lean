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
import Formal.Cl3SecondMoment.D_neg_fund_disc_finset
import Formal.Cl3SecondMoment.D_cl_torsion
import Formal.Cl3SecondMoment.D_rank2_pair
import Formal.Cl3SecondMoment.D_strata
import Formal.Cl3SecondMoment.L1_small_disc_class_num
import Formal.Cl3SecondMoment.L3_strata_union
import Formal.Cl3SecondMoment.P4_1
import Formal.Cl3SecondMoment.P4_2
import Formal.Cl3SecondMoment.P4_3
import Formal.Cl3SecondMoment.P7_1
import Formal.Cl3SecondMoment.L7_elem_ab3
import Formal.Cl3SecondMoment.A_davenport_heilbronn_upper
import Formal.Cl3SecondMoment.D_P12
import Formal.Cl3SecondMoment.D_adm_spec
import Formal.Cl3SecondMoment.D_arith_funcs
import Formal.Cl3SecondMoment.D_bad_data
import Formal.Cl3SecondMoment.D_box_saving
import Formal.Cl3SecondMoment.D_cubic_char
import Formal.Cl3SecondMoment.D_fourth_ideal
import Formal.Cl3SecondMoment.D_ideal_prim_conj
import Formal.Cl3SecondMoment.D_imag_quad
import Formal.Cl3SecondMoment.D_lattice_geom
import Formal.Cl3SecondMoment.D_local_type
import Formal.Cl3SecondMoment.D_m1_zero_quartic
import Formal.Cl3SecondMoment.D_minkowski_red_ideal
import Formal.Cl3SecondMoment.D_neg_fund_disc
import Formal.Cl3SecondMoment.D_parallelepiped_Kn
import Formal.Cl3SecondMoment.D_poly_content
import Formal.Cl3SecondMoment.D_quartic_inv
import Formal.Cl3SecondMoment.D_rank2_datum
import Formal.Cl3SecondMoment.D_refined_lattice
import Formal.Cl3SecondMoment.D_regimes
import Formal.Cl3SecondMoment.D_shiu_split
import Formal.Cl3SecondMoment.D_v1_zero_tuple

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

/-- Number of rank-2 elementary abelian `3`-subgroups of `Cl(K_{-D})[3]` when `-D` is a negative
fundamental discriminant, and `0` otherwise. -/
private def clRank2SubgroupCount (D : ℕ) : ℕ :=
  open scoped Classical in
  if h : IsNegFundDisc D then
    Nat.card {H : Subgroup (@clTorsion D ⟨h⟩ 3) //
      Nonempty (↥H ≃* Multiplicative (ZMod 3 × ZMod 3))}
  else
    0

private lemma clTorsionCard_sq_le (D : ℕ) (hD : IsNegFundDisc D) :
    (clTorsionCard D 3) ^ 2 ≤ 4 * clTorsionCard D 3 + 48 * clRank2SubgroupCount D := by
  let : Fact (IsNegFundDisc D) := ⟨hD⟩
  rw [clTorsionCard_eq_natCard D 3]
  have hcnt : clRank2SubgroupCount D =
      Nat.card {H : Subgroup (clTorsion D 3) //
        Nonempty (↥H ≃* Multiplicative (ZMod 3 × ZMod 3))} := by
    unfold clRank2SubgroupCount
    rw [_root_.dif_pos hD]
  rw [hcnt]
  have hpow : ∀ g : clTorsion D 3, g ^ 3 = 1 := fun g =>
    Subtype.ext (by simpa using mem_clTorsion_iff.mp g.2)
  have hid := card_sq_elem_ab3 (G := clTorsion D 3) hpow
  omega

private lemma sum_clRank2SubgroupCount_le_rank2Count (X : ℝ) (hX : 0 ≤ X) :
    ∑ D ∈ (negFundDiscFinset X).filter (fun D => 4 < D), clRank2SubgroupCount D ≤
      rank2Count X := by
  classical
  let S : Finset ℕ := (negFundDiscFinset X).filter (fun D => 4 < D)
  have hD_mem : ∀ d : S, d.1 ∈ negFundDiscFinset X := fun d =>
    (Finset.mem_filter.mp d.2).1
  have hD_neg : ∀ d : S, IsNegFundDisc d.1 := fun d =>
    (Finset.mem_filter.mp (hD_mem d)).2
  have hD_gt : ∀ d : S, 4 < d.1 := fun d =>
    (Finset.mem_filter.mp d.2).2
  have hD_le : ∀ d : S, (d.1 : ℝ) ≤ X := fun d => by
    have hfl : d.1 ≤ ⌊X⌋₊ := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hD_mem d)).1).2
    exact _root_.le_trans (Nat.cast_le.mpr hfl) (Nat.floor_le hX)
  let Fiber : S → Type _ := fun d =>
    {H : Subgroup (@clTorsion d.1 ⟨hD_neg d⟩ 3) //
      Nonempty (↥H ≃* Multiplicative (ZMod 3 × ZMod 3))}
  have hfin_fiber : ∀ d : S, _root_.Finite (Fiber d) := fun d => by
    let : Fact (IsNegFundDisc d.1) := ⟨hD_neg d⟩
    have : _root_.Finite (Subgroup (clTorsion d.1 3)) :=
      _root_.Finite.of_injective _ SetLike.coe_injective
    exact Subtype.finite
  let f : (Σ d : S, Fiber d) → rank2Set X := fun ⟨d, ⟨H, hH⟩⟩ =>
    letI : Fact (IsNegFundDisc d.1) := ⟨hD_neg d⟩
    let K : Subgroup (ClassGroup (NumberField.RingOfIntegers (ImagQuadField d.1))) :=
      H.map (clTorsion d.1 3).subtype
    have hK : IsRank2Subgroup d.1 K := by
      refine ⟨fun c hc => ?_, ?_⟩
      · rcases Subgroup.mem_map.mp hc with ⟨y, _, rfl⟩
        exact y.2
      · rcases hH with ⟨e⟩
        exact ⟨(Subgroup.equivMapOfInjective H (clTorsion d.1 3).subtype
          (Subgroup.subtype_injective _)).symm.trans e⟩
    ⟨@Rank2Pair.mk d.1 (hD_gt d) ⟨hD_neg d⟩ K hK, hD_le d⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨⟨D₁, h1⟩, ⟨H₁, hH₁⟩⟩ ⟨⟨D₂, h2⟩, ⟨H₂, hH₂⟩⟩ heq
    have hp : (f ⟨⟨D₁, h1⟩, ⟨H₁, hH₁⟩⟩).1 = (f ⟨⟨D₂, h2⟩, ⟨H₂, hH₂⟩⟩).1 :=
      congrArg Subtype.val heq
    have hDeq : D₁ = D₂ := congrArg Rank2Pair.D hp
    subst hDeq
    let : Fact (IsNegFundDisc D₁) := ⟨hD_neg ⟨D₁, h1⟩⟩
    have hKeq :
        H₁.map (clTorsion D₁ 3).subtype =
        H₂.map (clTorsion D₁ 3).subtype :=
      Rank2Pair.mk_eq_mk_iff.mp hp
    have hHeq : H₁ = H₂ := by
      ext y
      constructor <;> intro hy
      · have hy' : (y : ClassGroup (NumberField.RingOfIntegers (ImagQuadField D₁))) ∈
            H₂.map (clTorsion D₁ 3).subtype :=
          hKeq ▸ Subgroup.mem_map_of_mem _ hy
        rcases Subgroup.mem_map.mp hy' with ⟨z, hz, hzy⟩
        exact Subtype.ext hzy ▸ hz
      · have hy' : (y : ClassGroup (NumberField.RingOfIntegers (ImagQuadField D₁))) ∈
            H₁.map (clTorsion D₁ 3).subtype :=
          hKeq.symm ▸ Subgroup.mem_map_of_mem _ hy
        rcases Subgroup.mem_map.mp hy' with ⟨z, hz, hzy⟩
        exact Subtype.ext hzy ▸ hz
    subst hHeq
    rfl
  let : ∀ d : S, Fintype (Fiber d) := fun d => Fintype.ofFinite (Fiber d)
  let : Fintype (rank2Set X) := Fintype.ofFinite (rank2Set X)
  calc ∑ D ∈ S, clRank2SubgroupCount D
      = ∑ d : S, clRank2SubgroupCount d.1 :=
        (Finset.sum_coe_sort S clRank2SubgroupCount).symm
    _ = ∑ d : S, Fintype.card (Fiber d) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        unfold clRank2SubgroupCount
        rw [_root_.dif_pos (hD_neg d), Nat.card_eq_fintype_card]
    _ = Fintype.card (Σ d : S, Fiber d) := Fintype.card_sigma.symm
    _ ≤ Fintype.card (rank2Set X) := Fintype.card_le_of_injective f hf_inj
    _ = rank2Count X := by
        unfold rank2Count
        rw [Nat.card_eq_fintype_card]

private lemma second_moment_le_linear_plus_rank2 (X : ℝ) (hX : 0 ≤ X) :
    ∑ D ∈ negFundDiscFinset X, ((clTorsionCard D 3 : ℝ) ^ 2) ≤
      2 + 4 * ∑ D ∈ negFundDiscFinset X, (clTorsionCard D 3 : ℝ) +
        48 * (rank2Count X : ℝ) := by
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not (negFundDiscFinset X) (fun D => D ≤ 4)
    (fun D => (clTorsionCard D 3 : ℝ) ^ 2)
  have hfilt : (negFundDiscFinset X).filter (fun D => ¬ D ≤ 4) =
      (negFundDiscFinset X).filter (fun D => 4 < D) := by
    ext D
    simp only [Finset.mem_filter, not_le]
  rw [← hsplit, hfilt]
  have hsub_small : (negFundDiscFinset X).filter (fun D => D ≤ 4) ⊆ ({3, 4} : Finset ℕ) := by
    intro D hD
    rcases Finset.mem_filter.mp hD with ⟨hmem, hle4⟩
    have hD_neg : IsNegFundDisc D := (Finset.mem_filter.mp hmem).2
    have hD_pos : 1 ≤ D := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).1
    have hmem4 : D ∈ negFundDiscFinset 4 := by
      unfold negFundDiscFinset
      rw [Finset.mem_filter, Finset.mem_Icc]
      have hfl : ⌊(4 : ℝ)⌋₊ = 4 := by norm_num
      exact ⟨⟨hD_pos, hfl ▸ hle4⟩, hD_neg⟩
    exact clTorsionCard_three_four.2 4 (by norm_num) hmem4
  have hsmall_le :
      ∑ D ∈ (negFundDiscFinset X).filter (fun D => D ≤ 4), ((clTorsionCard D 3 : ℝ) ^ 2) ≤ 2 := by
    calc ∑ D ∈ (negFundDiscFinset X).filter (fun D => D ≤ 4), ((clTorsionCard D 3 : ℝ) ^ 2)
        ≤ ∑ D ∈ ({3, 4} : Finset ℕ), ((clTorsionCard D 3 : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_small fun _ _ _ => _root_.sq_nonneg _
      _ = ((clTorsionCard 3 3 : ℝ) ^ 2) + ((clTorsionCard 4 3 : ℝ) ^ 2) :=
          Finset.sum_pair (by decide : (3 : ℕ) ≠ 4)
      _ = 2 := by
          have h3 : clTorsionCard 3 3 = 1 := (clTorsionCard_three_four.1 3 (by decide)).2.2
          have h4 : clTorsionCard 4 3 = 1 := (clTorsionCard_three_four.1 4 (by decide)).2.2
          rw [h3, h4]
          norm_num
  have hlarge_le :
      ∑ D ∈ (negFundDiscFinset X).filter (fun D => 4 < D), ((clTorsionCard D 3 : ℝ) ^ 2) ≤
        4 * ∑ D ∈ negFundDiscFinset X, (clTorsionCard D 3 : ℝ) +
          48 * (rank2Count X : ℝ) := by
    have hpoint : ∀ D ∈ (negFundDiscFinset X).filter (fun D => 4 < D),
        ((clTorsionCard D 3 : ℝ) ^ 2) ≤
          4 * (clTorsionCard D 3 : ℝ) + 48 * (clRank2SubgroupCount D : ℝ) := by
      intro D hD
      have hD_neg : IsNegFundDisc D :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hD).1).2
      have hnat := clTorsionCard_sq_le D hD_neg
      exact_mod_cast hnat
    have hsum1 :
        ∑ D ∈ (negFundDiscFinset X).filter (fun D => 4 < D), (clTorsionCard D 3 : ℝ) ≤
          ∑ D ∈ negFundDiscFinset X, (clTorsionCard D 3 : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
        Nat.cast_nonneg _
    have hsum2 :
        ∑ D ∈ (negFundDiscFinset X).filter (fun D => 4 < D), (clRank2SubgroupCount D : ℝ) ≤
          (rank2Count X : ℝ) := by
      exact_mod_cast sum_clRank2SubgroupCount_le_rank2Count X hX
    calc ∑ D ∈ (negFundDiscFinset X).filter (fun D => 4 < D), ((clTorsionCard D 3 : ℝ) ^ 2)
        ≤ ∑ D ∈ (negFundDiscFinset X).filter (fun D => 4 < D),
            (4 * (clTorsionCard D 3 : ℝ) + 48 * (clRank2SubgroupCount D : ℝ)) :=
          Finset.sum_le_sum hpoint
      _ = 4 * ∑ D ∈ (negFundDiscFinset X).filter (fun D => 4 < D), (clTorsionCard D 3 : ℝ) +
            48 * ∑ D ∈ (negFundDiscFinset X).filter (fun D => 4 < D),
              (clRank2SubgroupCount D : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 4 * ∑ D ∈ negFundDiscFinset X, (clTorsionCard D 3 : ℝ) +
            48 * (rank2Count X : ℝ) := by
          linarith
  linarith

private lemma dyadRank2Count_linear_bound :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ B : ℝ, 2 ≤ B → (dyadRank2Count B : ℝ) ≤ C₂ * B ^ 4 := by
  rcases v1_zero_stratum_bound with ⟨C41, hC41, hb41⟩
  rcases m1_zero_stratum_bound with ⟨C42, hC42, hb42⟩
  rcases n_zero_stratum_bound with ⟨C43, hC43, hb43⟩
  rcases nondeg_stratum_bound with ⟨C71, hC71, hb71⟩
  refine ⟨C41 + C42 + C43 + C71, by linarith, fun B hB => ?_⟩
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have hpow41 : B ^ (3.999 : ℝ) ≤ B ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast B 4]
    exact Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)
  have hpow42 : B ^ ((3997 : ℝ) / 1000) ≤ B ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast B 4]
    exact Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)
  have hpow43 : B ^ (7 / 2 : ℝ) ≤ B ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast B 4]
    exact Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)
  have hunion : (dyadRank2Count B : ℝ) ≤
      (dyadV1ZeroCount B : ℝ) + (dyadM1ZeroCount B : ℝ) +
        (dyadNZeroCount B : ℝ) + (dyadNondegCount B : ℝ) := by
    exact_mod_cast (dyadRank2Count_le_sum_strata B hB).2.2.2.2.2
  have h1 : (dyadV1ZeroCount B : ℝ) ≤ C41 * B ^ 4 :=
    _root_.le_trans (hb41 B hB) (mul_le_mul_of_nonneg_left hpow41 hC41.le)
  have h2 : (dyadM1ZeroCount B : ℝ) ≤ C42 * B ^ 4 :=
    _root_.le_trans (hb42 B hB) (mul_le_mul_of_nonneg_left hpow42 hC42.le)
  have h3 : (dyadNZeroCount B : ℝ) ≤ C43 * B ^ 4 :=
    _root_.le_trans (hb43 B hB) (mul_le_mul_of_nonneg_left hpow43 hC43.le)
  have h4 : (dyadNondegCount B : ℝ) ≤ C71 * B ^ 4 := hb71 B hB
  linarith

private lemma ncard_biUnion_le {α ι : Type*} (s : Finset ι) (f : ι → Set α) :
    (⋃ i ∈ s, f i).ncard ≤ ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact _root_.le_trans (Set.ncard_union_le _ _) (Nat.add_le_add_left ih _)

private lemma sum_two_pow_range (n : ℕ) :
    ∑ j ∈ Finset.range n, (2 : ℝ) ^ j = (2 : ℝ) ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma rank2Count_le_small_plus_dyadic {C₂ : ℝ} (hC₂ : 0 < C₂)
    (hdyad : ∀ B : ℝ, 2 ≤ B → (dyadRank2Count B : ℝ) ≤ C₂ * B ^ 4)
    (X : ℝ) (hX : 1 ≤ X) :
    (rank2Count X : ℝ) ≤ (rank2Count 15 : ℝ) + 2 * C₂ * X := by
  by_cases hX16 : X < 16
  · have hsub : rank2Set X ⊆ rank2Set 15 := by
      intro p hp
      have hp_lt : (p.D : ℝ) < 16 := lt_of_le_of_lt hp hX16
      have hp_nat : p.D < 16 := by exact_mod_cast hp_lt
      have hp_le15 : p.D ≤ 15 := by omega
      exact mem_rank2Set_iff.mpr (by exact_mod_cast hp_le15)
    have hle : rank2Count X ≤ rank2Count 15 := by
      rw [rank2Count_eq_ncard, rank2Count_eq_ncard]
      exact Set.ncard_le_ncard hsub (rank2Set_finite 15)
    have hle' : (rank2Count X : ℝ) ≤ (rank2Count 15 : ℝ) := Nat.cast_le.mpr hle
    nlinarith
  · push Not at hX16
    let J : ℕ := Nat.log 2 ⌊X⌋₊
    let B : ℕ → ℝ := fun j => (2 : ℝ) ^ ((j : ℝ) / 4)
    have hB_ge : ∀ j : ℕ, 4 ≤ j → 2 ≤ B j := fun j hj => by
      have hj1 : (1 : ℝ) ≤ (j : ℝ) / 4 := by
        have : (4 : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
        linarith
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ (2 : ℝ) ^ ((j : ℝ) / 4) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hj1
    have hB_pow4 : ∀ j : ℕ, (B j) ^ 4 = (2 : ℝ) ^ j := fun j => by
      calc (B j) ^ (4 : ℕ)
          = ((2 : ℝ) ^ ((j : ℝ) / 4)) ^ (4 : ℝ) := (Real.rpow_natCast _ 4).symm
        _ = (2 : ℝ) ^ (((j : ℝ) / 4) * 4) :=
          (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) _ _).symm
        _ = (2 : ℝ) ^ (j : ℝ) := congrArg (fun t => (2 : ℝ) ^ t) (by ring)
        _ = (2 : ℝ) ^ j := Real.rpow_natCast 2 j
    have hcover : rank2Set X ⊆ rank2Set 15 ∪ ⋃ j ∈ Finset.Icc 4 J, dyadRank2Set (B j) := by
      intro p hp
      by_cases hp15 : p.D ≤ 15
      · exact Or.inl (mem_rank2Set_iff.mpr (by exact_mod_cast hp15))
      · right
        have hp16 : 16 ≤ p.D := by omega
        have hp_fl : p.D ≤ ⌊X⌋₊ := Nat.le_floor hp
        let j : ℕ := Nat.log 2 p.D
        have hj4 : 4 ≤ j :=
          Nat.le_log_of_pow_le (by norm_num : 1 < 2) (by omega : 2 ^ 4 ≤ p.D)
        have hjJ : j ≤ J := Nat.log_mono_right hp_fl
        have hlo : (2 : ℝ) ^ j ≤ (p.D : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 (by omega : p.D ≠ 0)
        have hhi : (p.D : ℝ) < 2 * (2 : ℝ) ^ j := by
          have hlt : p.D < 2 ^ (j + 1) :=
            Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p.D
          have hlt' : (p.D : ℝ) < (2 : ℝ) ^ (j + 1) := by exact_mod_cast hlt
          linarith [show (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j by ring]
        refine Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hj4, hjJ⟩) ?_
        rw [mem_dyadRank2Set_iff, hB_pow4 j]
        exact ⟨hlo, hhi⟩
    have hfin : (rank2Set 15 ∪ ⋃ j ∈ Finset.Icc 4 J, dyadRank2Set (B j)).Finite :=
      (rank2Set_finite 15).union
        ((Finset.Icc 4 J).finite_toSet.biUnion fun j _ => dyadRank2Set_finite (B j))
    have hcard_nat : rank2Count X ≤
        rank2Count 15 + ∑ j ∈ Finset.Icc 4 J, dyadRank2Count (B j) := by
      rw [rank2Count_eq_ncard X, rank2Count_eq_ncard 15]
      simp_rw [dyadRank2Count_eq_ncard]
      calc (rank2Set X).ncard
          ≤ (rank2Set 15 ∪ ⋃ j ∈ Finset.Icc 4 J, dyadRank2Set (B j)).ncard :=
            Set.ncard_le_ncard hcover hfin
        _ ≤ (rank2Set 15).ncard + (⋃ j ∈ Finset.Icc 4 J, dyadRank2Set (B j)).ncard :=
            Set.ncard_union_le _ _
        _ ≤ (rank2Set 15).ncard + ∑ j ∈ Finset.Icc 4 J, (dyadRank2Set (B j)).ncard :=
            Nat.add_le_add_left (ncard_biUnion_le _ _) _
    have hcard_real : (rank2Count X : ℝ) ≤
        (rank2Count 15 : ℝ) + ∑ j ∈ Finset.Icc 4 J, (dyadRank2Count (B j) : ℝ) := by
      exact_mod_cast hcard_nat
    have hsum_dyad : ∑ j ∈ Finset.Icc 4 J, (dyadRank2Count (B j) : ℝ) ≤
        C₂ * ∑ j ∈ Finset.Icc 4 J, (2 : ℝ) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      rw [← hB_pow4 j]
      exact hdyad (B j) (hB_ge j (Finset.mem_Icc.mp hj).1)
    have hsum_geom : ∑ j ∈ Finset.Icc 4 J, (2 : ℝ) ^ j ≤ 2 * X := by
      have hsub_rng : Finset.Icc 4 J ⊆ Finset.range (J + 1) := by
        intro j hj
        rw [Finset.mem_range]
        have := (Finset.mem_Icc.mp hj).2
        omega
      have h16_fl : 16 ≤ ⌊X⌋₊ := Nat.le_floor (by norm_num; linarith)
      have h2J_le_fl : 2 ^ J ≤ ⌊X⌋₊ := Nat.pow_log_le_self 2 (by omega : ⌊X⌋₊ ≠ 0)
      have h2J_le_X : (2 : ℝ) ^ J ≤ X :=
        _root_.le_trans (by exact_mod_cast h2J_le_fl : (2 : ℝ) ^ J ≤ (⌊X⌋₊ : ℝ))
          (Nat.floor_le (by linarith))
      calc ∑ j ∈ Finset.Icc 4 J, (2 : ℝ) ^ j
          ≤ ∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ j :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_rng fun _ _ _ => by positivity
        _ = (2 : ℝ) ^ (J + 1) - 1 := sum_two_pow_range (J + 1)
        _ ≤ 2 * (2 : ℝ) ^ J := by
            have : (2 : ℝ) ^ (J + 1) = 2 * (2 : ℝ) ^ J := by ring
            linarith
        _ ≤ 2 * X := by linarith
    have hmul : C₂ * ∑ j ∈ Finset.Icc 4 J, (2 : ℝ) ^ j ≤ 2 * C₂ * X := by
      have := mul_le_mul_of_nonneg_left hsum_geom hC₂.le
      linarith
    linarith

theorem cl3_second_moment_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      ∑ D ∈ negFundDiscFinset X, ((clTorsionCard D 3 : ℝ) ^ 2) ≤ C * X := by
  rcases davenport_heilbronn_upper with ⟨C₁, hC₁, hdh⟩
  rcases dyadRank2Count_linear_bound with ⟨C₂, hC₂, hdyad⟩
  let Csmall : ℝ := (rank2Count 15 : ℝ)
  have hCsmall : 0 ≤ Csmall := Nat.cast_nonneg _
  refine ⟨2 + 4 * C₁ + 48 * Csmall + 96 * C₂, by linarith, fun X hX => ?_⟩
  have hbase := second_moment_le_linear_plus_rank2 X (by linarith)
  have hfirst := hdh X hX
  have hrank2 : (rank2Count X : ℝ) ≤ Csmall + 2 * C₂ * X :=
    rank2Count_le_small_plus_dyadic hC₂ hdyad X hX
  nlinarith

end Cl3SecondMoment
end
