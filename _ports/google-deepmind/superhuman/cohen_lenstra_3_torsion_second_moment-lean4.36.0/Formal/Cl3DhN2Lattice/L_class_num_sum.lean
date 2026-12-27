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
import Formal.Cl3DhN2Lattice.D_disc
import Formal.Cl3DhN2Lattice.D_quad_field
import Formal.Cl3DhN2Lattice.D_quad_order
import Formal.Cl3DhN2Lattice.D_reduced_form
import Formal.Cl3DhN2Lattice.L_quad_field_basis
import Formal.Cl3DhN2Lattice.L_cox_ext_contr
import Formal.Cl3DhN2Lattice.L_reduced_form_exists
import Formal.Cl3DhN2Lattice.L_reduced_form_unique
import Formal.Cl3DhN2Lattice.D_Dp
import Formal.Cl3DhN2Lattice.D_eisenstein
import Formal.Cl3DhN2Lattice.D_psi

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma isNegDisc_of_isNegFundDisc {D : ℕ} (h : IsNegFundDisc D) : IsNegDisc D := by
  rcases h with ⟨hmod, _⟩ | ⟨m, rfl, hm, _⟩
  · exact ⟨by omega, Or.inr hmod⟩
  · exact ⟨by omega, Or.inl (by omega)⟩

private lemma exists_reducedForm_max {D : ℕ} (hD : IsNegFundDisc D) (c : ClassGroup (quadInt D)) :
    ∃ t : ℕ × ℤ × ℕ,
      IsReducedForm D (t.1 : ℤ) t.2.1 (t.2.2 : ℤ) ∧
      RepresentsMaxClass D (formMaxIdeal D (t.1 : ℤ) t.2.1) c := by
  have hdisc : IsNegDisc D := isNegDisc_of_isNegFundDisc hD
  obtain ⟨_, _, _, ⟨a₀, b₀, c₀, hred, hrep⟩, _⟩ :=
    ((reducedForm_unique D hdisc).2.2 hD).2.2.2.1 c⁻¹
  rw [inv_inv] at hrep
  have ha₀ : 0 ≤ a₀ := le_of_lt hred.1
  have hc₀ : 0 ≤ c₀ := le_trans ha₀ hred.2.2.2.2.1
  refine ⟨(a₀.toNat, b₀, c₀.toNat), ?_, ?_⟩
  · simpa [Int.toNat_of_nonneg ha₀, Int.toNat_of_nonneg hc₀] using hred
  · simpa [Int.toNat_of_nonneg ha₀] using hrep

private lemma representsMaxClass_unique {D : ℕ} {I : Ideal (quadInt D)}
    {c₁ c₂ : ClassGroup (quadInt D)}
    (h₁ : RepresentsMaxClass D I c₁) (h₂ : RepresentsMaxClass D I c₂) :
    c₁ = c₂ := by
  rcases h₁ with ⟨u₁, hu₁, rfl⟩
  rcases h₂ with ⟨u₂, hu₂, rfl⟩
  congr 1
  exact Units.ext (hu₁.trans hu₂.symm)

private def chosenReducedTriple {D : ℕ} (hD : IsNegFundDisc D)
    (c : ClassGroup (quadInt D)) : ℕ × ℤ × ℕ :=
  (exists_reducedForm_max hD c).choose

private lemma chosenReducedTriple_spec {D : ℕ} (hD : IsNegFundDisc D)
    (c : ClassGroup (quadInt D)) :
    IsReducedForm D ((chosenReducedTriple hD c).1 : ℤ) (chosenReducedTriple hD c).2.1
      ((chosenReducedTriple hD c).2.2 : ℤ) ∧
    RepresentsMaxClass D
      (formMaxIdeal D ((chosenReducedTriple hD c).1 : ℤ) (chosenReducedTriple hD c).2.1) c :=
  (exists_reducedForm_max hD c).choose_spec

private lemma chosenReducedTriple_injective {D : ℕ} (hD : IsNegFundDisc D) :
    Function.Injective (chosenReducedTriple hD) := by
  intro c₁ c₂ h
  have h₁ := (chosenReducedTriple_spec hD c₁).2
  have h₂ := (chosenReducedTriple_spec hD c₂).2
  rw [h] at h₁
  exact representsMaxClass_unique h₁ h₂

private def reducedBox (Z : ℝ) : Finset (ℕ × ℤ × ℕ) :=
  (Finset.Icc 1 ⌊Real.sqrt (Z / 3)⌋₊).biUnion fun a =>
    {a} ×ˢ (Finset.Icc (-(a : ℤ)) (a : ℤ) ×ˢ Finset.Icc 1 (⌊Z⌋₊ / (3 * a)))

private lemma reducedTriple_mem_reducedBox {Z : ℝ} (hZ : 0 ≤ Z) {D : ℕ} (hDZ : D ≤ ⌊Z⌋₊)
    {t : ℕ × ℤ × ℕ} (hred : IsReducedForm D (t.1 : ℤ) t.2.1 (t.2.2 : ℤ)) :
    t ∈ reducedBox Z := by
  rcases hred with ⟨ha_pos, hdisc, -, hb_abs, hac, -⟩
  have ha1 : 1 ≤ t.1 := by omega
  have hc1 : 1 ≤ t.2.2 := by omega
  obtain ⟨hb1, hb2⟩ := abs_le.mp hb_abs
  have hb_sq : t.2.1 ^ 2 ≤ (t.1 : ℤ) ^ 2 := by nlinarith
  have hac_mul : (t.1 : ℤ) ^ 2 ≤ (t.1 : ℤ) * (t.2.2 : ℤ) := by nlinarith
  have h3a2_int : 3 * (t.1 : ℤ) ^ 2 ≤ (D : ℤ) := by linarith
  have h3ac_int : 3 * (t.1 : ℤ) * (t.2.2 : ℤ) ≤ (D : ℤ) := by linarith
  have hDZ_real : (D : ℝ) ≤ Z :=
    le_trans (Nat.cast_le.mpr hDZ) (Nat.floor_le hZ)
  have h3a2_real : 3 * (t.1 : ℝ) ^ 2 ≤ (D : ℝ) := by exact_mod_cast h3a2_int
  have ha_sqrt : (t.1 : ℝ) ≤ Real.sqrt (Z / 3) := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg t.1)]
    exact Real.sqrt_le_sqrt (by linarith)
  have ha_top : t.1 ≤ ⌊Real.sqrt (Z / 3)⌋₊ := Nat.le_floor ha_sqrt
  have hcmul : t.2.2 * (3 * t.1) ≤ D := by
    have h3ac_nat : 3 * t.1 * t.2.2 ≤ D := by exact_mod_cast h3ac_int
    calc
      t.2.2 * (3 * t.1) = 3 * t.1 * t.2.2 := by ring
      _ ≤ D := h3ac_nat
  have hc_top : t.2.2 ≤ ⌊Z⌋₊ / (3 * t.1) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (le_trans hcmul hDZ)
  rw [reducedBox, Finset.mem_biUnion]
  refine ⟨t.1, Finset.mem_Icc.mpr ⟨ha1, ha_top⟩, ?_⟩
  exact Finset.mem_product.mpr ⟨Finset.mem_singleton_self _,
    Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hb1, hb2⟩, Finset.mem_Icc.mpr ⟨hc1, hc_top⟩⟩⟩

private lemma card_reducedBox_le (Z : ℝ) :
    (reducedBox Z).card ≤ ⌊Real.sqrt (Z / 3)⌋₊ * ⌊Z⌋₊ := by
  calc
    (reducedBox Z).card
      ≤ ∑ a ∈ Finset.Icc 1 ⌊Real.sqrt (Z / 3)⌋₊,
          ({a} ×ˢ (Finset.Icc (-(a : ℤ)) (a : ℤ) ×ˢ Finset.Icc 1 (⌊Z⌋₊ / (3 * a)))).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ Finset.Icc 1 ⌊Real.sqrt (Z / 3)⌋₊, ⌊Z⌋₊ := by
      refine Finset.sum_le_sum fun a ha => ?_
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
      rw [Finset.card_product, Finset.card_singleton, one_mul, Finset.card_product,
        Int.card_Icc, Nat.card_Icc, Nat.add_sub_cancel]
      have hb_card : ((a : ℤ) + 1 - -(a : ℤ)).toNat ≤ 3 * a := by omega
      calc
        ((a : ℤ) + 1 - -(a : ℤ)).toNat * (⌊Z⌋₊ / (3 * a))
          ≤ (3 * a) * (⌊Z⌋₊ / (3 * a)) := Nat.mul_le_mul_right _ hb_card
        _ = (⌊Z⌋₊ / (3 * a)) * (3 * a) := mul_comm _ _
        _ ≤ ⌊Z⌋₊ := Nat.div_mul_le_self ⌊Z⌋₊ (3 * a)
    _ = ⌊Real.sqrt (Z / 3)⌋₊ * ⌊Z⌋₊ := by
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]

private lemma finite_classGroup_of_isNegFundDisc {D : ℕ} (hD : IsNegFundDisc D) :
    Finite (ClassGroup (quadInt D)) := by
  refine Finite.of_injective
    (fun c => (⟨chosenReducedTriple hD c,
      reducedTriple_mem_reducedBox (Nat.cast_nonneg D) (by simp)
        (chosenReducedTriple_spec hD c).1⟩ : {t // t ∈ reducedBox (D : ℝ)})) ?_
  intro c₁ c₂ h
  exact chosenReducedTriple_injective hD (Subtype.ext_iff.mp h)

open Classical in
private def classTripleFinset (D : ℕ) : Finset (ℕ × ℤ × ℕ) :=
  if hD : IsNegFundDisc D then
    letI : Finite (ClassGroup (quadInt D)) := finite_classGroup_of_isNegFundDisc hD
    letI : Fintype (ClassGroup (quadInt D)) := Fintype.ofFinite _
    Finset.univ.image (chosenReducedTriple hD)
  else
    ∅

private lemma card_classTripleFinset {D : ℕ} (hD : IsNegFundDisc D) :
    (classTripleFinset D).card = Nat.card (ClassGroup (quadInt D)) := by
  unfold classTripleFinset
  rw [dif_pos hD]
  let : Finite (ClassGroup (quadInt D)) := finite_classGroup_of_isNegFundDisc hD
  let : Fintype (ClassGroup (quadInt D)) := Fintype.ofFinite _
  rw [Finset.card_image_of_injective _ (chosenReducedTriple_injective hD),
    Finset.card_univ, Nat.card_eq_fintype_card]

private lemma disc_of_mem_classTripleFinset {D : ℕ} {t : ℕ × ℤ × ℕ}
    (ht : t ∈ classTripleFinset D) :
    4 * (t.1 : ℤ) * (t.2.2 : ℤ) - t.2.1 ^ 2 = (D : ℤ) := by
  unfold classTripleFinset at ht
  split_ifs at ht with hD
  · obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp ht
    have hdisc := (chosenReducedTriple_spec hD c).1.2.1
    linarith
  · simp at ht

private lemma classTripleFinset_subset_reducedBox {Z : ℝ} (hZ : 0 ≤ Z) {D : ℕ}
    (hD : IsNegFundDisc D) (hDZ : D ≤ ⌊Z⌋₊) :
    classTripleFinset D ⊆ reducedBox Z := by
  intro t ht
  unfold classTripleFinset at ht
  rw [dif_pos hD] at ht
  obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp ht
  exact reducedTriple_mem_reducedBox hZ hDZ (chosenReducedTriple_spec hD c).1

open Classical in
private def fundDiscFinset (X : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊X⌋₊).filter IsNegFundDisc

open Classical in
private lemma mem_fundDiscFinset {X : ℝ} {D : ℕ} :
    D ∈ fundDiscFinset X ↔ (1 ≤ D ∧ D ≤ ⌊X⌋₊) ∧ IsNegFundDisc D := by
  rw [fundDiscFinset, Finset.mem_filter, Finset.mem_Icc]

open Classical in
private lemma mem_coeM_finset (s : Finset ℕ) (x : ℤ) :
    x ∈ (do let a ← s; pure (a : ℤ)) ↔ ∃ a ∈ s, (a : ℤ) = x := by
  simp

open Classical in
private lemma FMinus_eq (X : ℝ) :
    FMinus X = Finset.image (fun D : ℕ => -(D : ℤ)) (fundDiscFinset X) := by
  ext d
  rw [FMinus, fundDiscFinset, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_coeM_finset] at hx
    obtain ⟨D, hD, rfl⟩ := hx
    refine ⟨D, ?_, rfl⟩
    simpa only [Finset.mem_filter] using hD
  · rintro ⟨D, hD, rfl⟩
    refine ⟨(D : ℤ), ?_, rfl⟩
    rw [mem_coeM_finset]
    refine ⟨D, ?_, rfl⟩
    simpa only [Finset.mem_filter] using hD

theorem sum_classNumber_le :
    (∀ Z : ℝ, 0 ≤ Z →
      ∑ d ∈ FMinus Z, (Nat.card (ClassGroup (quadInt d.natAbs)) : ℝ) ≤ Z ^ (3 / 2 : ℝ)) ∧
    (∀ Y : ℝ, 16 ≤ Y →
      ∑ d ∈ FMinus (Y ^ (5 / 8 : ℝ)), (Nat.card (cl3Subgroup d.natAbs) : ℝ) ≤
        Y ^ (15 / 16 : ℝ)) := by
  have hpart1 : ∀ Z : ℝ, 0 ≤ Z →
      ∑ d ∈ FMinus Z, (Nat.card (ClassGroup (quadInt d.natAbs)) : ℝ) ≤ Z ^ (3 / 2 : ℝ) := by
    intro Z hZ
    rw [FMinus_eq, Finset.sum_image (fun D₁ _ D₂ _ h => by omega)]
    have hsum_eq :
        ∑ D ∈ fundDiscFinset Z, (Nat.card (ClassGroup (quadInt (-(D : ℤ)).natAbs)) : ℝ) =
          ((∑ D ∈ fundDiscFinset Z, Nat.card (ClassGroup (quadInt D)) : ℕ) : ℝ) := by
      rw [← Nat.cast_sum]
      congr 1
      refine Finset.sum_congr rfl fun D _ => ?_
      have hnat : (-(D : ℤ)).natAbs = D := by simp
      rw [hnat]
    have hdisj : (fundDiscFinset Z : Set ℕ).PairwiseDisjoint classTripleFinset := by
      intro D₁ _ D₂ _ hne
      exact Finset.disjoint_left.mpr fun t ht₁ ht₂ => hne <| by
        have h₁ := disc_of_mem_classTripleFinset ht₁
        have h₂ := disc_of_mem_classTripleFinset ht₂
        omega
    have hsub : (fundDiscFinset Z).biUnion classTripleFinset ⊆ reducedBox Z := by
      refine Finset.biUnion_subset.mpr fun D hD_mem => ?_
      obtain ⟨⟨_, hDZ⟩, hD⟩ := mem_fundDiscFinset.mp hD_mem
      exact classTripleFinset_subset_reducedBox hZ hD hDZ
    have hnat_bound :
        ∑ D ∈ fundDiscFinset Z, Nat.card (ClassGroup (quadInt D)) ≤
          ⌊Real.sqrt (Z / 3)⌋₊ * ⌊Z⌋₊ := by
      calc
        ∑ D ∈ fundDiscFinset Z, Nat.card (ClassGroup (quadInt D))
          = ∑ D ∈ fundDiscFinset Z, (classTripleFinset D).card := by
            refine Finset.sum_congr rfl fun D hD_mem => ?_
            exact (card_classTripleFinset (mem_fundDiscFinset.mp hD_mem).2).symm
        _ = ((fundDiscFinset Z).biUnion classTripleFinset).card :=
            (Finset.card_biUnion hdisj).symm
        _ ≤ (reducedBox Z).card := Finset.card_le_card hsub
        _ ≤ ⌊Real.sqrt (Z / 3)⌋₊ * ⌊Z⌋₊ := card_reducedBox_le Z
    rw [hsum_eq]
    calc
      ((∑ D ∈ fundDiscFinset Z, Nat.card (ClassGroup (quadInt D)) : ℕ) : ℝ)
        ≤ ((⌊Real.sqrt (Z / 3)⌋₊ * ⌊Z⌋₊ : ℕ) : ℝ) := Nat.cast_le.mpr hnat_bound
      _ = (⌊Real.sqrt (Z / 3)⌋₊ : ℝ) * (⌊Z⌋₊ : ℝ) := by push_cast; ring
      _ ≤ Real.sqrt Z * Z := by
        have h1 : (⌊Real.sqrt (Z / 3)⌋₊ : ℝ) ≤ Real.sqrt Z :=
          le_trans (Nat.floor_le (Real.sqrt_nonneg _)) (Real.sqrt_le_sqrt (by linarith))
        have h2 : (⌊Z⌋₊ : ℝ) ≤ Z := Nat.floor_le hZ
        exact mul_le_mul h1 h2 (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
      _ = Z ^ (3 / 2 : ℝ) := by
        rcases eq_or_lt_of_le hZ with rfl | hZ_pos
        · rw [Real.sqrt_zero, zero_mul, Real.zero_rpow (by norm_num)]
        · calc
            Real.sqrt Z * Z = Z ^ (1 / 2 : ℝ) * Z ^ (1 : ℝ) := by
              rw [Real.sqrt_eq_rpow, Real.rpow_one]
            _ = Z ^ ((1 / 2 : ℝ) + 1) := (Real.rpow_add hZ_pos _ _).symm
            _ = Z ^ (3 / 2 : ℝ) := by norm_num
  refine ⟨hpart1, fun Y hY => ?_⟩
  have hY0 : 0 ≤ Y := by linarith
  have hZ0 : 0 ≤ Y ^ (5 / 8 : ℝ) := Real.rpow_nonneg hY0 _
  calc
    ∑ d ∈ FMinus (Y ^ (5 / 8 : ℝ)), (Nat.card (cl3Subgroup d.natAbs) : ℝ)
      ≤ ∑ d ∈ FMinus (Y ^ (5 / 8 : ℝ)),
          (Nat.card (ClassGroup (quadInt d.natAbs)) : ℝ) := by
        refine Finset.sum_le_sum fun d hd => ?_
        rw [FMinus_eq] at hd
        obtain ⟨D, hD_mem, rfl⟩ := Finset.mem_image.mp hd
        have hD : IsNegFundDisc D := (mem_fundDiscFinset.mp hD_mem).2
        have hnat : (-(D : ℤ)).natAbs = D := by simp
        rw [hnat]
        refine Nat.cast_le.mpr ?_
        let : Finite (ClassGroup (quadInt D)) := finite_classGroup_of_isNegFundDisc hD
        let : Fintype (ClassGroup (quadInt D)) := Fintype.ofFinite _
        let : Fintype (cl3Subgroup D) := Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    _ ≤ (Y ^ (5 / 8 : ℝ)) ^ (3 / 2 : ℝ) := hpart1 _ hZ0
    _ = Y ^ (15 / 16 : ℝ) := by
      rw [← Real.rpow_mul hY0]
      norm_num

end Cl3DhN2Lattice
end
