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
import Formal.Cl3DhN2Lattice.D_syzygy
import Formal.Cl3DhN2Lattice.D_valid
import Formal.Cl3DhN2Lattice.D_psi
import Formal.Cl3DhN2Lattice.D_eisenstein
import Formal.Cl3DhN2Lattice.D_reduced_form
import Formal.Cl3DhN2Lattice.D_W_Sfund
import Formal.Cl3DhN2Lattice.L_quad_field_basis
import Formal.Cl3DhN2Lattice.L_ideals_of_norm_le_tau
import Formal.Cl3DhN2Lattice.L_cox_ext_contr
import Formal.Cl3DhN2Lattice.P_bijection_1
import Formal.Cl3DhN2Lattice.L_psi_props
import Formal.Cl3DhN2Lattice.L_eisenstein_inv
import Formal.Cl3DhN2Lattice.L_eisenstein_a
import Formal.Cl3DhN2Lattice.L_eisenstein_c
import Formal.Cl3DhN2Lattice.L_reduced_form_ideal
import Formal.Cl3DhN2Lattice.L_reduced_form_unique
import Formal.Cl3DhN2Lattice.L_unfolding_single
import Formal.Cl3DhN2Lattice.L_degen_unique
import Formal.Cl3DhN2Lattice.D_Dp

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma isNegFundDisc_isNegDisc {D : ℕ} (hD : IsNegFundDisc D) : IsNegDisc D := by
  rcases hD with ⟨hmod, _⟩ | ⟨m, rfl, hm, _⟩
  · exact ⟨by omega, Or.inr hmod⟩
  · exact ⟨by omega, Or.inl (by omega)⟩

private lemma cl3_sq_eq_inv {D : ℕ} {c : ClassGroup (quadInt D)} (hc : c ∈ cl3Subgroup D) :
    c ^ 2 = c⁻¹ := by
  have h3 : c ^ 3 = 1 := hc
  apply eq_inv_of_mul_eq_one_left
  simpa [pow_succ] using h3

private lemma representsMaxClass_unique {D : ℕ} {I : Ideal (quadInt D)}
    {c₁ c₂ : ClassGroup (quadInt D)}
    (h1 : RepresentsMaxClass D I c₁) (h2 : RepresentsMaxClass D I c₂) :
    c₁ = c₂ := by
  rcases h1 with ⟨u₁, hu₁, rfl⟩
  rcases h2 with ⟨u₂, hu₂, rfl⟩
  exact congrArg (ClassGroup.mk (FractionRing (quadInt D))) (Units.ext (hu₁.trans hu₂.symm))

private lemma ne_bot_of_isPrimitiveMaxIdeal {D : ℕ} {I : Ideal (quadInt D)}
    (hI : IsPrimitiveMaxIdeal D I) : I ≠ ⊥ := by
  intro h
  exact hI 2 (by norm_num) (h ▸ bot_le)

private lemma ideal_mul_ne_bot {D : ℕ} {I J : Ideal (quadInt D)}
    (hI : I ≠ ⊥) (hJ : J ≠ ⊥) : I * J ≠ ⊥ := by
  rw [Submodule.ne_bot_iff] at hI hJ ⊢
  rcases hI with ⟨a, ha, ha0⟩
  rcases hJ with ⟨b, hb, hb0⟩
  exact ⟨a * b, Ideal.mul_mem_mul ha hb, mul_ne_zero ha0 hb0⟩

private lemma ideal_map_conj_ne_bot {D : ℕ} {I : Ideal (quadInt D)}
    (hI : I ≠ ⊥) : Ideal.map (maxOrderConj D).toRingHom I ≠ ⊥ := by
  rw [Submodule.ne_bot_iff] at hI ⊢
  rcases hI with ⟨a, ha, ha0⟩
  refine ⟨maxOrderConj D a, Ideal.mem_map_of_mem _ ha, ?_⟩
  intro h0
  exact ha0 ((maxOrderConj D).injective (by simpa using h0))

private lemma exists_pos_nat_of_span_int {D : ℕ} {I : Ideal (quadInt D)}
    (hI : I ≠ ⊥) (hm : ∃ m : ℤ, I = Ideal.span {(m : quadInt D)}) :
    ∃ m : ℕ, 0 < m ∧ I = Ideal.span {(m : quadInt D)} := by
  rcases hm with ⟨m, rfl⟩
  have hspan : Ideal.span {(m : quadInt D)} = Ideal.span {(m.natAbs : quadInt D)} := by
    rcases Int.natAbs_eq m with h | h
    · conv_lhs => rw [h]
      simp
    · conv_lhs => rw [h]
      simp [Ideal.span_singleton_neg]
  refine ⟨m.natAbs, ?_, hspan⟩
  by_contra h0
  have hm0 : m.natAbs = 0 := by omega
  rw [hspan, hm0] at hI
  simp at hI

private def idealWt (T : ℝ) (D : ℕ) (I : Ideal (quadInt D)) : ℝ :=
  psiT T (Real.sqrt (D : ℝ) / (2 * (maxIdealNorm D I : ℝ)))

private lemma idealWt_finite_support {T : ℝ} (hT : 0 < T) {D : ℕ} (hD : IsNegFundDisc D) :
    (Function.support (idealWt T D)).Finite := by
  have hsupp_sub : Function.support (idealWt T D) ⊆
      ⋃ M ∈ (Finset.Icc 1 ⌊T * Real.sqrt (D : ℝ)⌋₊ : Set ℕ),
        {I : Ideal (quadInt D) | maxIdealNorm D I = M} := by
    intro I hI
    have hmem : Real.sqrt (D : ℝ) / (2 * (maxIdealNorm D I : ℝ)) ∈
        Set.Ioo (1 / (2 * T)) (2 / T) := by
      by_contra hnot
      exact hI ((psi_integral_eq.2.2.2.2.2 T hT).2 _ hnot)
    have hlo : 1 / (2 * T) < Real.sqrt (D : ℝ) / (2 * (maxIdealNorm D I : ℝ)) := hmem.1
    have hpos_rhs : (0 : ℝ) < Real.sqrt (D : ℝ) / (2 * (maxIdealNorm D I : ℝ)) :=
      lt_trans (by positivity) hlo
    have hN_ne : maxIdealNorm D I ≠ 0 := by
      intro h0
      simp [h0] at hpos_rhs
    have hN_pos : (0 : ℝ) < (maxIdealNorm D I : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN_ne)
    have hN_lt : (maxIdealNorm D I : ℝ) < T * Real.sqrt (D : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hlo
      linarith
    simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_Icc, Set.mem_ofPred_eq]
    exact ⟨maxIdealNorm D I, ⟨Nat.pos_of_ne_zero hN_ne, Nat.le_floor hN_lt.le⟩, rfl⟩
  refine Set.Finite.subset ?_ hsupp_sub
  refine (Finset.finite_toSet _).biUnion fun M hM => ?_
  simp only [Finset.mem_coe, Finset.mem_Icc] at hM
  exact Set.finite_coe_iff.mp (quadInt_card_norm_le_six_tau D hD M hM.1).1.1

open Classical in
private lemma sum_idealWt_eq_eisenstein {T : ℝ} (hT : 0 < T) {D : ℕ}
    (hD : IsNegFundDisc D) (hD4 : 4 < D) (c : ClassGroup (quadInt D)) :
    (∑ I ∈ (idealWt_finite_support hT hD).toFinset,
      if RepresentsMaxClass D I c ∧ IsPrimitiveMaxIdeal D I then idealWt T D I else 0) =
      eisenstein T (cmPointMax D c) ∧
    eisenstein T (cmPointMax D c⁻¹) = eisenstein T (cmPointMax D c) := by
  have hu := ((unfolding_single_le D 1 D (isNegFundDisc_isNegDisc hD) hD4 (by ring) hD
    le_rfl odd_one 1 T hT).2.2.1 rfl).2 c
  rcases hu with ⟨_, heq, hinv1, hinv2⟩
  refine ⟨?_, hinv1.trans hinv2⟩
  rw [← heq]
  let Pset : Set (Ideal (quadInt D)) :=
    {I | RepresentsMaxClass D I c ∧ IsPrimitiveMaxIdeal D I}
  have htsum : (∑' I : {I : Ideal (quadInt D) //
        RepresentsMaxClass D I c ∧ IsPrimitiveMaxIdeal D I}, idealWt T D I.1) =
      ∑' I : Ideal (quadInt D),
        if RepresentsMaxClass D I c ∧ IsPrimitiveMaxIdeal D I then idealWt T D I else 0 := by
    refine (tsum_subtype Pset (idealWt T D)).trans ?_
    congr 1
    ext I
    simp only [Set.indicator, Set.mem_ofPred_eq, Pset]
    by_cases h : RepresentsMaxClass D I c ∧ IsPrimitiveMaxIdeal D I
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
  change _ = ∑' I : {I : Ideal (quadInt D) //
    RepresentsMaxClass D I c ∧ IsPrimitiveMaxIdeal D I}, idealWt T D I.1
  rw [htsum, tsum_eq_sum]
  intro I hI
  rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hI
  simp [hI]

open Classical in
private lemma Edeg_eq_sum {T : ℝ} (hT : 0 < T) {D : ℕ} (hD : IsNegFundDisc D)
    (c : ClassGroup (quadInt D)) :
    Edeg T D c =
      ∑ a ∈ (idealWt_finite_support hT hD).toFinset ×ˢ (idealWt_finite_support hT hD).toFinset,
        if RepresentsMaxClass D a.1 c ∧ RepresentsMaxClass D a.2 (c ^ 2) ∧
            IsPrimitiveMaxIdeal D a.1 ∧ IsPrimitiveMaxIdeal D a.2 ∧
            IsDegeneratePair D a.1 a.2 then
          idealWt T D a.1 * idealWt T D a.2
        else 0 := by
  unfold Edeg
  rw [tsum_eq_sum]
  · rfl
  · intro a ha
    rw [Finset.mem_product, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset,
      Function.mem_support, Function.mem_support, not_and_or, not_not, not_not] at ha
    rcases ha with h1 | h2
    · simp only [idealWt] at h1
      simp [h1]
    · simp only [idealWt] at h2
      simp [h2]

private lemma syzygyY_rat_cast (x : Fin 4 → ℤ) (s : ℤ) :
    (↑(syzygyY (F := ℚ) (fun i => (x i : ℚ)) (s : ℚ)) : ℝ) =
      syzygyY (fun i => (x i : ℝ)) (s : ℝ) := by
  simp only [syzygyY]
  push_cast
  rfl

private lemma syzygyZ_rat_cast (x : Fin 4 → ℤ) (s : ℤ) :
    (↑(syzygyZ (F := ℚ) (fun i => (x i : ℚ)) (s : ℚ)) : ℝ) =
      syzygyZ (fun i => (x i : ℝ)) (s : ℝ) := by
  simp only [syzygyZ]
  push_cast
  rfl

private lemma syzygyD_rat_cast (x : Fin 4 → ℤ) (s : ℤ) :
    (↑(syzygyD (F := ℚ) (fun i => (x i : ℚ)) (s : ℚ)) : ℝ) =
      syzygyD (fun i => (x i : ℝ)) (s : ℝ) := by
  simp only [syzygyD, syzygyY, syzygyZ, syzygyR]
  push_cast
  rfl

private lemma s_lt_two_mul_T {T : ℝ} (hT : 0 < T) {x : Fin 4 → ℤ} {s : ℤ}
    (hv : IsOrderValid x s)
    (hy_ne : psiT T (Real.sqrt (syzygyD (fun i => (x i : ℝ)) (s : ℝ)) /
      (2 * syzygyY (fun i => (x i : ℝ)) (s : ℝ))) ≠ 0)
    (hz_ne : psiT T (Real.sqrt (syzygyD (fun i => (x i : ℝ)) (s : ℝ)) /
      (2 * syzygyZ (fun i => (x i : ℝ)) (s : ℝ))) ≠ 0) :
    (s : ℝ) < 2 * T := by
  rcases hv with ⟨hs1, _, y, z, r, D, _, _, _, _, hy, hz, _, hD, _, _, _, _,
    hy_pos, hz_pos, hD4, _⟩
  set yr : ℝ := syzygyY (fun i => (x i : ℝ)) (s : ℝ)
  set zr : ℝ := syzygyZ (fun i => (x i : ℝ)) (s : ℝ)
  set rr : ℝ := syzygyR (fun i => (x i : ℝ)) (s : ℝ)
  set Dr : ℝ := syzygyD (fun i => (x i : ℝ)) (s : ℝ)
  have hyr : 0 < yr := by
    change 0 < syzygyY (fun i => (x i : ℝ)) (s : ℝ)
    rw [← syzygyY_rat_cast x s, ← hy, Rat.cast_intCast]
    exact Int.cast_pos.mpr hy_pos
  have hzr : 0 < zr := by
    change 0 < syzygyZ (fun i => (x i : ℝ)) (s : ℝ)
    rw [← syzygyZ_rat_cast x s, ← hz, Rat.cast_intCast]
    exact Int.cast_pos.mpr hz_pos
  have hDr : 0 < Dr := by
    change 0 < syzygyD (fun i => (x i : ℝ)) (s : ℝ)
    rw [← syzygyD_rat_cast x s, ← hD, Rat.cast_intCast]
    exact Int.cast_pos.mpr (by omega)
  have hsr : (0 : ℝ) < (s : ℝ) := Int.cast_pos.mpr (by omega)
  have hlo_y : 1 / (2 * T) < Real.sqrt Dr / (2 * yr) := by
    by_contra h
    exact hy_ne ((psi_integral_eq.2.2.2.2.2 T hT).2 _ fun hm => h hm.1)
  have hlo_z : 1 / (2 * T) < Real.sqrt Dr / (2 * zr) := by
    by_contra h
    exact hz_ne ((psi_integral_eq.2.2.2.2.2 T hT).2 _ fun hm => h hm.1)
  have hmul : (1 / (2 * T)) * (1 / (2 * T)) <
      (Real.sqrt Dr / (2 * yr)) * (Real.sqrt Dr / (2 * zr)) :=
    mul_lt_mul'' hlo_y hlo_z (by positivity) (by positivity)
  have hprod : (Real.sqrt Dr / (2 * yr)) * (Real.sqrt Dr / (2 * zr)) = Dr / (4 * yr * zr) := by
    rw [div_mul_div_comm, Real.mul_self_sqrt hDr.le]
    ring
  have hDr_eq : Dr = (4 * yr * zr - rr ^ 2) / (s : ℝ) ^ 2 := rfl
  have hle : Dr / (4 * yr * zr) ≤ 1 / (s : ℝ) ^ 2 := by
    rw [hDr_eq, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg rr, mul_pos hyr hzr, sq_pos_of_pos hsr]
  have hlt : 1 / (4 * T ^ 2) < 1 / (s : ℝ) ^ 2 := by
    calc 1 / (4 * T ^ 2) = (1 / (2 * T)) * (1 / (2 * T)) := by ring
      _ < Dr / (4 * yr * zr) := hprod ▸ hmul
      _ ≤ 1 / (s : ℝ) ^ 2 := hle
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hlt
  nlinarith

open Classical in
private lemma global_unfolding_part2 (T : ℝ) (hT : 0 < T)
    (D : ℕ) (hD : IsNegFundDisc D) (hD4 : 4 < D)
    (c : ClassGroup (quadInt D)) (hc : c ∈ cl3Subgroup D) :
    0 ≤ Edeg T D c ∧
    Edeg T D c ≤ eisenstein T (cmPointMax D c) ^ 2 ∧
    ∀ (Cψ : ℝ), (∀ z : UpperHalfPlane, eisenstein T z ≤ Cψ) →
      Edeg T D c ≤ 3 * sSup (Set.range psi) * Cψ / T := by
  set M := sSup (Set.range psi)
  have hM_pos : 0 < M := psi_integral_eq.2.2.2.1
  have hpsi_nn : ∀ u, 0 ≤ psiT T u := fun u => ((psi_integral_eq.2.2.2.2.2 T hT).1 u).1
  have hpsi_le : ∀ u, psiT T u ≤ M / T := fun u => ((psi_integral_eq.2.2.2.2.2 T hT).1 u).2
  have hc_sq : c ^ 2 = c⁻¹ := cl3_sq_eq_inv hc
  set s := (idealWt_finite_support hT hD).toFinset
  have ⟨hs1, hinv⟩ := sum_idealWt_eq_eisenstein hT hD hD4 c
  have hs2 : (∑ I ∈ s, if RepresentsMaxClass D I (c ^ 2) ∧ IsPrimitiveMaxIdeal D I
      then idealWt T D I else 0) = eisenstein T (cmPointMax D c) := by
    rw [hc_sq, (sum_idealWt_eq_eisenstein hT hD hD4 c⁻¹).1, hinv]
  let P : Ideal (quadInt D) × Ideal (quadInt D) → Prop := fun a =>
    RepresentsMaxClass D a.1 c ∧ RepresentsMaxClass D a.2 (c ^ 2) ∧
    IsPrimitiveMaxIdeal D a.1 ∧ IsPrimitiveMaxIdeal D a.2
  have hEdeg : Edeg T D c = ∑ a ∈ s ×ˢ s,
      if P a ∧ IsDegeneratePair D a.1 a.2 then idealWt T D a.1 * idealWt T D a.2 else 0 := by
    rw [Edeg_eq_sum hT hD c]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [P, and_assoc]
  refine ⟨?_, ?_, ?_⟩
  · rw [hEdeg]
    refine Finset.sum_nonneg fun a _ => ?_
    split_ifs
    · exact mul_nonneg (hpsi_nn _) (hpsi_nn _)
    · exact le_rfl
  · rw [hEdeg]
    have hprod : (∑ a ∈ s ×ˢ s,
        (if RepresentsMaxClass D a.1 c ∧ IsPrimitiveMaxIdeal D a.1 then idealWt T D a.1 else 0) *
        (if RepresentsMaxClass D a.2 (c ^ 2) ∧ IsPrimitiveMaxIdeal D a.2
          then idealWt T D a.2 else 0)) = eisenstein T (cmPointMax D c) ^ 2 := by
      rw [Finset.sum_product]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      rw [hs1, hs2, sq]
    rw [← hprod]
    refine Finset.sum_le_sum fun a _ => ?_
    split_ifs with h1 h2 h3
    · exact le_rfl
    · exact absurd ⟨h1.1.2.1, h1.1.2.2.2⟩ h3
    · exact absurd ⟨h1.1.1, h1.1.2.2.1⟩ h2
    · exact absurd ⟨h1.1.1, h1.1.2.2.1⟩ h2
    · exact mul_nonneg (hpsi_nn _) (hpsi_nn _)
    · simp
    · simp
    · simp
  · intro Cψ hCψ
    let D1 : Ideal (quadInt D) × Ideal (quadInt D) → Prop := fun a =>
      ∃ m : ℤ, a.1 ^ 2 * Ideal.map (maxOrderConj D).toRingHom a.2 = Ideal.span {(m : quadInt D)}
    let D2 : Ideal (quadInt D) × Ideal (quadInt D) → Prop := fun a =>
      ∃ m : ℤ, Ideal.map (maxOrderConj D).toRingHom a.1 * a.2 ^ 2 = Ideal.span {(m : quadInt D)}
    let D3 : Ideal (quadInt D) × Ideal (quadInt D) → Prop := fun a =>
      ∃ m : ℤ, a.1 * a.2 = Ideal.span {(m : quadInt D)}
    have hunion : Edeg T D c ≤
        (∑ a ∈ s ×ˢ s, if P a ∧ D1 a then idealWt T D a.1 * idealWt T D a.2 else 0) +
        (∑ a ∈ s ×ˢ s, if P a ∧ D2 a then idealWt T D a.1 * idealWt T D a.2 else 0) +
        (∑ a ∈ s ×ˢ s, if P a ∧ D3 a then idealWt T D a.1 * idealWt T D a.2 else 0) := by
      rw [hEdeg, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a _ => ?_
      have hw : 0 ≤ idealWt T D a.1 * idealWt T D a.2 := mul_nonneg (hpsi_nn _) (hpsi_nn _)
      by_cases hP : P a
      · have hiff : IsDegeneratePair D a.1 a.2 ↔ D1 a ∨ D2 a ∨ D3 a := Iff.rfl
        rw [hiff]
        by_cases h1 : D1 a <;> by_cases h2 : D2 a <;> by_cases h3 : D3 a <;>
          simp only [hP, h1, h2, h3, and_true, and_false, or_true, or_false, ↓reduceIte] <;>
          linarith
      · simp only [hP, false_and, ↓reduceIte, add_zero, le_rfl]
    have hsum1 : (∑ a ∈ s ×ˢ s, if P a ∧ D1 a then idealWt T D a.1 * idealWt T D a.2 else 0) ≤
        (M / T) * eisenstein T (cmPointMax D c) := by
      rw [Finset.sum_product, ← hs1, Finset.mul_sum]
      refine Finset.sum_le_sum fun a₁ _ => ?_
      by_cases hex : ∃ a₂ ∈ s, P (a₁, a₂) ∧ D1 (a₁, a₂)
      · rcases hex with ⟨a₂, ha₂s, hPa, hD1a⟩
        have huniq : ∀ b ∈ s, b ≠ a₂ →
            (if P (a₁, b) ∧ D1 (a₁, b) then idealWt T D a₁ * idealWt T D b else 0) = 0 := by
          intro b _ hne
          rw [if_neg]
          rintro ⟨hPb, hD1b⟩
          apply hne
          have ha₁_ne := ne_bot_of_isPrimitiveMaxIdeal hPa.2.2.1
          have ha₂_ne := ne_bot_of_isPrimitiveMaxIdeal hPa.2.2.2
          have hb_ne := ne_bot_of_isPrimitiveMaxIdeal hPb.2.2.2
          have hpos_a := exists_pos_nat_of_span_int
            (ideal_mul_ne_bot (by rw [sq]; exact ideal_mul_ne_bot ha₁_ne ha₁_ne)
              (ideal_map_conj_ne_bot ha₂_ne)) hD1a
          have hpos_b := exists_pos_nat_of_span_int
            (ideal_mul_ne_bot (by rw [sq]; exact ideal_mul_ne_bot ha₁_ne ha₁_ne)
              (ideal_map_conj_ne_bot hb_ne)) hD1b
          exact ((degenerate_pair_unique_partner D hD a₁ a₂ hPa.2.2.1 ha₁_ne
            hPa.2.2.2 ha₂_ne).2.1 hpos_a).1 b hPb.2.2.2 hb_ne hpos_b
        rw [Finset.sum_eq_single a₂ huniq (fun h => absurd ha₂s h),
          if_pos ⟨hPa, hD1a⟩, if_pos ⟨hPa.1, hPa.2.2.1⟩, mul_comm (M / T)]
        exact mul_le_mul_of_nonneg_left (hpsi_le _) (hpsi_nn _)
      · have hzero : (∑ b ∈ s, if P (a₁, b) ∧ D1 (a₁, b) then
            idealWt T D a₁ * idealWt T D b else 0) = 0 :=
          Finset.sum_eq_zero fun b hb => if_neg (fun h => hex ⟨b, hb, h⟩)
        rw [hzero]
        exact mul_nonneg (div_nonneg hM_pos.le hT.le)
          (by split_ifs <;> [exact hpsi_nn _; exact le_rfl])
    have hsum2 : (∑ a ∈ s ×ˢ s, if P a ∧ D2 a then idealWt T D a.1 * idealWt T D a.2 else 0) ≤
        (M / T) * eisenstein T (cmPointMax D c) := by
      rw [Finset.sum_product_right, ← hs2, Finset.mul_sum]
      refine Finset.sum_le_sum fun a₂ _ => ?_
      by_cases hex : ∃ a₁ ∈ s, P (a₁, a₂) ∧ D2 (a₁, a₂)
      · rcases hex with ⟨a₁, ha₁s, hPa, hD2a⟩
        have huniq : ∀ b ∈ s, b ≠ a₁ →
            (if P (b, a₂) ∧ D2 (b, a₂) then idealWt T D b * idealWt T D a₂ else 0) = 0 := by
          intro b _ hne
          rw [if_neg]
          rintro ⟨hPb, hD2b⟩
          apply hne
          have ha₁_ne := ne_bot_of_isPrimitiveMaxIdeal hPa.2.2.1
          have ha₂_ne := ne_bot_of_isPrimitiveMaxIdeal hPa.2.2.2
          have hb_ne := ne_bot_of_isPrimitiveMaxIdeal hPb.2.2.1
          have hpos_a := exists_pos_nat_of_span_int
            (ideal_mul_ne_bot (ideal_map_conj_ne_bot ha₁_ne)
              (by rw [sq]; exact ideal_mul_ne_bot ha₂_ne ha₂_ne)) hD2a
          have hpos_b := exists_pos_nat_of_span_int
            (ideal_mul_ne_bot (ideal_map_conj_ne_bot hb_ne)
              (by rw [sq]; exact ideal_mul_ne_bot ha₂_ne ha₂_ne)) hD2b
          exact (degenerate_pair_unique_partner D hD a₁ a₂ hPa.2.2.1 ha₁_ne
            hPa.2.2.2 ha₂_ne).2.2 hpos_a b hPb.2.2.1 hb_ne hpos_b
        rw [Finset.sum_eq_single a₁ huniq (fun h => absurd ha₁s h),
          if_pos ⟨hPa, hD2a⟩, if_pos ⟨hPa.2.1, hPa.2.2.2⟩]
        exact mul_le_mul_of_nonneg_right (hpsi_le _) (hpsi_nn _)
      · have hzero : (∑ b ∈ s, if P (b, a₂) ∧ D2 (b, a₂) then
            idealWt T D b * idealWt T D a₂ else 0) = 0 :=
          Finset.sum_eq_zero fun b hb => if_neg (fun h => hex ⟨b, hb, h⟩)
        rw [hzero]
        exact mul_nonneg (div_nonneg hM_pos.le hT.le)
          (by split_ifs <;> [exact hpsi_nn _; exact le_rfl])
    have hsum3 : (∑ a ∈ s ×ˢ s, if P a ∧ D3 a then idealWt T D a.1 * idealWt T D a.2 else 0) ≤
        (M / T) * eisenstein T (cmPointMax D c) := by
      rw [Finset.sum_product, ← hs1, Finset.mul_sum]
      refine Finset.sum_le_sum fun a₁ _ => ?_
      by_cases hex : ∃ a₂ ∈ s, P (a₁, a₂) ∧ D3 (a₁, a₂)
      · rcases hex with ⟨a₂, ha₂s, hPa, hD3a⟩
        have huniq : ∀ b ∈ s, b ≠ a₂ →
            (if P (a₁, b) ∧ D3 (a₁, b) then idealWt T D a₁ * idealWt T D b else 0) = 0 := by
          intro b _ hne
          rw [if_neg]
          rintro ⟨hPb, hD3b⟩
          apply hne
          have ha₁_ne := ne_bot_of_isPrimitiveMaxIdeal hPa.2.2.1
          have ha₂_ne := ne_bot_of_isPrimitiveMaxIdeal hPa.2.2.2
          have hb_ne := ne_bot_of_isPrimitiveMaxIdeal hPb.2.2.2
          have hpos_a := exists_pos_nat_of_span_int (ideal_mul_ne_bot ha₁_ne ha₂_ne) hD3a
          have hpos_b := exists_pos_nat_of_span_int (ideal_mul_ne_bot ha₁_ne hb_ne) hD3b
          have heq_a := (degenerate_pair_unique_partner D hD a₁ a₂ hPa.2.2.1 ha₁_ne
            hPa.2.2.2 ha₂_ne).1 hpos_a
          have heq_b := (degenerate_pair_unique_partner D hD a₁ b hPb.2.2.1 ha₁_ne
            hPb.2.2.2 hb_ne).1 hpos_b
          exact heq_b.trans heq_a.symm
        rw [Finset.sum_eq_single a₂ huniq (fun h => absurd ha₂s h),
          if_pos ⟨hPa, hD3a⟩, if_pos ⟨hPa.1, hPa.2.2.1⟩, mul_comm (M / T)]
        exact mul_le_mul_of_nonneg_left (hpsi_le _) (hpsi_nn _)
      · have hzero : (∑ b ∈ s, if P (a₁, b) ∧ D3 (a₁, b) then
            idealWt T D a₁ * idealWt T D b else 0) = 0 :=
          Finset.sum_eq_zero fun b hb => if_neg (fun h => hex ⟨b, hb, h⟩)
        rw [hzero]
        exact mul_nonneg (div_nonneg hM_pos.le hT.le)
          (by split_ifs <;> [exact hpsi_nn _; exact le_rfl])
    calc Edeg T D c
        ≤ (M / T) * eisenstein T (cmPointMax D c) +
          (M / T) * eisenstein T (cmPointMax D c) +
          (M / T) * eisenstein T (cmPointMax D c) :=
          hunion.trans (add_le_add (add_le_add hsum1 hsum2) hsum3)
      _ = (3 * M / T) * eisenstein T (cmPointMax D c) := by ring
      _ ≤ (3 * M / T) * Cψ := mul_le_mul_of_nonneg_left (hCψ _) (by positivity)
      _ = 3 * M * Cψ / T := by ring

open Classical in
private lemma global_unfolding_part1 (X T c₁ c₂ : ℝ) (η : ℝ → ℝ)
    (hX : 0 < X) (hT : 4 ≤ T) (_hc₁ : 0 < c₁) (_hc₁₂ : c₁ ≤ c₂)
    (hmax : max (4 : ℝ) (16 * T ^ 2) < c₁ * X)
    (_hη_nn : ∀ u : ℝ, 0 ≤ η u)
    (hη_supp : ∀ u : ℝ, u ∉ Set.Icc c₁ c₂ → η u = 0) :
    Sfund X T η =
      ∑ d ∈ FMinus (c₂ * X),
        η ((d.natAbs : ℝ) / X) *
          (∑' c : {x : ClassGroup (quadInt d.natAbs) // x ∈ cl3Subgroup d.natAbs ∧ x ≠ 1},
            (eisenstein T (cmPointMax d.natAbs c.1) ^ 2 - Edeg T d.natAbs c.1)) := by
  have hT_pos : 0 < T := by linarith
  have h4_lt : (4 : ℝ) < c₁ * X := lt_of_le_of_lt (le_max_left _ _) hmax
  have h16_lt : 16 * T ^ 2 < c₁ * X := lt_of_le_of_lt (le_max_right _ _) hmax
  let 𝒟 : Finset ℕ := (Finset.Icc 1 ⌊c₂ * X⌋₊).filter IsNegFundDisc
  let 𝒟' : Finset ℕ := 𝒟.filter (fun D => 4 < D)
  rcases fundValid_two_to_one_surjection with ⟨Φ, _, hnorms, hfib⟩
  let Dom := {p : (Fin 4 → ℤ) × ℤ // IsFundValid p.1 p.2}
  let Cod := {t : Σ D : ℕ, Ideal (quadInt D) × Ideal (quadInt D) //
    4 < t.1 ∧ IsNegFundDisc t.1 ∧
    IsPrimitiveMaxIdeal t.1 t.2.1 ∧ IsPrimitiveMaxIdeal t.1 t.2.2 ∧
    ¬ IsDegeneratePair t.1 t.2.1 t.2.2 ∧
    ∃ c : ClassGroup (quadInt t.1), c ∈ cl3Subgroup t.1 ∧
      RepresentsMaxClass t.1 t.2.1 c ∧ RepresentsMaxClass t.1 t.2.2 c⁻¹}
  let pairWt : Cod → ℝ := fun t =>
    η ((t.1.1 : ℝ) / X) * idealWt T t.1.1 t.1.2.1 * idealWt T t.1.1 t.1.2.2
  have harch_eq : ∀ (x : Fin 4 → ℤ) (s : ℕ) (hv : IsFundValid x (s : ℤ)),
      archWeight X T s η (fun i => (x i : ℝ)) = pairWt (Φ ⟨(x, (s : ℤ)), hv⟩) := by
    intro x s hv
    rcases hv.1 with ⟨_, _, y, z, _, D, _, _, _, _, hy, hz, _, hD, _, _, _, _,
      hy_pos, hz_pos, hD4, _⟩
    have hny : (maxIdealNorm (Φ ⟨(x, (s : ℤ)), hv⟩).1.1 (Φ ⟨(x, (s : ℤ)), hv⟩).1.2.1 : ℚ) =
        syzygyY (fun i => (x i : ℚ)) ((s : ℤ) : ℚ) := (hnorms ⟨(x, (s : ℤ)), hv⟩).2.1
    have hnz : (maxIdealNorm (Φ ⟨(x, (s : ℤ)), hv⟩).1.1 (Φ ⟨(x, (s : ℤ)), hv⟩).1.2.2 : ℚ) =
        syzygyZ (fun i => (x i : ℚ)) ((s : ℤ) : ℚ) := (hnorms ⟨(x, (s : ℤ)), hv⟩).2.2
    have hnD : ((Φ ⟨(x, (s : ℤ)), hv⟩).1.1 : ℚ) =
        syzygyD (fun i => (x i : ℚ)) ((s : ℤ) : ℚ) := (hnorms ⟨(x, (s : ℤ)), hv⟩).1
    have hsy : syzygyY (fun i => (x i : ℝ)) (s : ℝ) =
        (maxIdealNorm (Φ ⟨(x, (s : ℤ)), hv⟩).1.1 (Φ ⟨(x, (s : ℤ)), hv⟩).1.2.1 : ℝ) := by
      rw [← Int.cast_natCast (R := ℝ) s, ← syzygyY_rat_cast x (s : ℤ), ← hny, Rat.cast_natCast]
    have hsz : syzygyZ (fun i => (x i : ℝ)) (s : ℝ) =
        (maxIdealNorm (Φ ⟨(x, (s : ℤ)), hv⟩).1.1 (Φ ⟨(x, (s : ℤ)), hv⟩).1.2.2 : ℝ) := by
      rw [← Int.cast_natCast (R := ℝ) s, ← syzygyZ_rat_cast x (s : ℤ), ← hnz, Rat.cast_natCast]
    have hsD : syzygyD (fun i => (x i : ℝ)) (s : ℝ) =
        ((Φ ⟨(x, (s : ℤ)), hv⟩).1.1 : ℝ) := by
      rw [← Int.cast_natCast (R := ℝ) s, ← syzygyD_rat_cast x (s : ℤ), ← hnD, Rat.cast_natCast]
    have hyr : 0 < syzygyY (fun i => (x i : ℝ)) (s : ℝ) := by
      rw [← Int.cast_natCast (R := ℝ) s, ← syzygyY_rat_cast x (s : ℤ), ← hy, Rat.cast_intCast]
      exact Int.cast_pos.mpr hy_pos
    have hzr : 0 < syzygyZ (fun i => (x i : ℝ)) (s : ℝ) := by
      rw [← Int.cast_natCast (R := ℝ) s, ← syzygyZ_rat_cast x (s : ℤ), ← hz, Rat.cast_intCast]
      exact Int.cast_pos.mpr hz_pos
    have hDr : 0 < syzygyD (fun i => (x i : ℝ)) (s : ℝ) := by
      rw [← Int.cast_natCast (R := ℝ) s, ← syzygyD_rat_cast x (s : ℤ), ← hD, Rat.cast_intCast]
      exact Int.cast_pos.mpr (by omega)
    unfold archWeight
    simp only [hsy, hsz, hsD] at hyr hzr hDr ⊢
    rw [if_pos ⟨hyr, hzr, hDr⟩]
    rfl
  have hfin_cod : (Function.support pairWt).Finite := by
    have hsub : Function.support pairWt ⊆
        ⋃ D ∈ (𝒟' : Set ℕ), {t : Cod | t.1.1 = D ∧
          t.1.2.1 ∈ Function.support (idealWt T t.1.1) ∧
          t.1.2.2 ∈ Function.support (idealWt T t.1.1)} := by
      intro t ht
      simp only [Function.mem_support, pairWt] at ht
      have hη_ne : η ((t.1.1 : ℝ) / X) ≠ 0 := fun h => ht (by simp [h])
      have hw1_ne : idealWt T t.1.1 t.1.2.1 ≠ 0 := fun h => ht (by simp [h])
      have hw2_ne : idealWt T t.1.1 t.1.2.2 ≠ 0 := fun h => ht (by simp [h])
      have hmem_Icc : (t.1.1 : ℝ) / X ∈ Set.Icc c₁ c₂ := by
        by_contra hnot; exact hη_ne (hη_supp _ hnot)
      have hle_c2 : (t.1.1 : ℝ) ≤ c₂ * X := (div_le_iff₀ hX).mp hmem_Icc.2
      have hD_mem : t.1.1 ∈ 𝒟' := by
        simp only [𝒟', 𝒟, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨⟨by have := t.2.1; omega, Nat.le_floor hle_c2⟩, t.2.2.1⟩, t.2.1⟩
      simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_ofPred_eq, Function.mem_support]
      exact ⟨t.1.1, hD_mem, rfl, hw1_ne, hw2_ne⟩
    refine Set.Finite.subset ?_ hsub
    refine (Finset.finite_toSet 𝒟').biUnion fun D hD => ?_
    simp only [Finset.mem_coe, 𝒟', 𝒟, Finset.mem_filter, Finset.mem_Icc] at hD
    have hfinP : (Function.support (idealWt T D) ×ˢ Function.support (idealWt T D)).Finite :=
      (idealWt_finite_support hT_pos hD.1.2).prod (idealWt_finite_support hT_pos hD.1.2)
    let proj : Cod → Ideal (quadInt D) × Ideal (quadInt D) := fun t =>
      if h : t.1.1 = D then h ▸ t.1.2 else (⊥, ⊥)
    refine Set.Finite.of_finite_image (f := proj) ?_ ?_
    · refine hfinP.subset ?_
      rintro _ ⟨⟨⟨D', a⟩, ht⟩, ⟨hD', h1, h2⟩, rfl⟩
      dsimp at hD' h1 h2
      subst hD'
      simpa [proj] using And.intro h1 h2
    · rintro ⟨⟨D₁, a₁⟩, ht₁⟩ ⟨hD₁, _, _⟩ ⟨⟨D₂, a₂⟩, ht₂⟩ ⟨hD₂, _, _⟩ heq
      dsimp at hD₁ hD₂
      subst hD₁
      subst hD₂
      simp only [proj, ↓reduceDIte] at heq
      subst heq
      rfl
  let S_cod : Finset Cod := hfin_cod.toFinset
  have hfin_dom : ({p : Dom | Φ p ∈ S_cod}).Finite := by
    have hsub : {p : Dom | Φ p ∈ S_cod} = ⋃ t ∈ (S_cod : Set Cod), {p : Dom | Φ p = t} := by
      ext p; simp
    rw [hsub]
    refine (Finset.finite_toSet S_cod).biUnion fun t _ => ?_
    rcases hfib t with ⟨x, s, hx, hnx, _, hiff⟩
    refine (({⟨(x, s), hx⟩, ⟨(-x, s), hnx⟩} : Set Dom).toFinite).subset ?_
    intro q hq
    rcases (hiff q).mp hq with h1 | h2
    · exact Or.inl (Subtype.ext h1)
    · exact Or.inr (Subtype.ext h2)
  let S_dom : Finset Dom := hfin_dom.toFinset
  have hs_mem : ∀ p ∈ S_dom, p.1.2.toNat ∈ Finset.Ico 1 ⌈2 * T⌉₊ := by
    intro p hp
    have hne : pairWt (Φ p) ≠ 0 :=
      hfin_cod.mem_toFinset.mp (hfin_dom.mem_toFinset.mp hp)
    have hw1 : idealWt T (Φ p).1.1 (Φ p).1.2.1 ≠ 0 := fun h => hne (by simp [pairWt, h])
    have hw2 : idealWt T (Φ p).1.1 (Φ p).1.2.2 ≠ 0 := fun h => hne (by simp [pairWt, h])
    have hnD : syzygyD (fun i => (p.1.1 i : ℝ)) (p.1.2 : ℝ) = ((Φ p).1.1 : ℝ) := by
      rw [← syzygyD_rat_cast p.1.1 p.1.2, ← (hnorms p).1, Rat.cast_natCast]
    have hny : syzygyY (fun i => (p.1.1 i : ℝ)) (p.1.2 : ℝ) =
        (maxIdealNorm (Φ p).1.1 (Φ p).1.2.1 : ℝ) := by
      rw [← syzygyY_rat_cast p.1.1 p.1.2, ← (hnorms p).2.1, Rat.cast_natCast]
    have hnz : syzygyZ (fun i => (p.1.1 i : ℝ)) (p.1.2 : ℝ) =
        (maxIdealNorm (Φ p).1.1 (Φ p).1.2.2 : ℝ) := by
      rw [← syzygyZ_rat_cast p.1.1 p.1.2, ← (hnorms p).2.2, Rat.cast_natCast]
    have hs_lt : (p.1.2 : ℝ) < 2 * T :=
      s_lt_two_mul_T hT_pos p.2.1 (by simpa [idealWt, hnD, hny] using hw1)
        (by simpa [idealWt, hnD, hnz] using hw2)
    have hs1 : 1 ≤ p.1.2 := p.2.1.1
    rw [Finset.mem_Ico]
    refine ⟨by omega, Nat.lt_ceil.mpr ?_⟩
    have hcast : ((p.1.2.toNat : ℕ) : ℝ) = (p.1.2 : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    linarith
  have hSfund_eq_dom : Sfund X T η = (1 / 2 : ℝ) * ∑ p ∈ S_dom, pairWt (Φ p) := by
    unfold Sfund
    congr 1
    have hinner : ∀ s ∈ Finset.Ico 1 ⌈2 * T⌉₊,
        (∑' x : Fin 4 → ℤ,
          if IsFundValid x (s : ℤ) then archWeight X T s η (fun i => (x i : ℝ)) else 0) =
        ∑ p ∈ S_dom.filter (fun p => p.1.2.toNat = s), pairWt (Φ p) := by
      intro s _
      let Sx : Finset (Fin 4 → ℤ) :=
        (S_dom.filter (fun p => p.1.2.toNat = s)).image (fun p => p.1.1)
      rw [tsum_eq_sum (s := Sx)]
      · rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun p hp => ?_
          rw [Finset.mem_filter] at hp
          have hps : p.1.2 = (s : ℤ) := by
            have := p.2.1.1
            omega
          have hv : IsFundValid p.1.1 (s : ℤ) := hps ▸ p.2
          rw [if_pos hv, harch_eq p.1.1 s hv]
          congr 2
          exact Subtype.ext (Prod.ext rfl hps.symm)
        · intro p₁ hp₁ p₂ hp₂ heq
          rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
          have h1 : p₁.1.2 = (s : ℤ) := by have := p₁.2.1.1; omega
          have h2 : p₂.1.2 = (s : ℤ) := by have := p₂.2.1.1; omega
          exact Subtype.ext (Prod.ext heq (h1.trans h2.symm))
      · intro x hx
        split_ifs with hv
        · rw [harch_eq x s hv]
          by_contra hne
          apply hx
          rw [Finset.mem_image]
          refine ⟨⟨(x, (s : ℤ)), hv⟩, ?_, rfl⟩
          rw [Finset.mem_filter]
          exact ⟨hfin_dom.mem_toFinset.mpr (hfin_cod.mem_toFinset.mpr hne), by simp⟩
        · rfl
    rw [Finset.sum_congr rfl hinner]
    exact Finset.sum_fiberwise_of_maps_to hs_mem (fun p => pairWt (Φ p))
  have hSfund_eq_cod : Sfund X T η = ∑ t ∈ S_cod, pairWt t := by
    rw [hSfund_eq_dom]
    have hmaps : ∀ p ∈ S_dom, Φ p ∈ S_cod := fun p hp => hfin_dom.mem_toFinset.mp hp
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun p => pairWt (Φ p))]
    have hfib_sum : ∀ t ∈ S_cod,
        (∑ p ∈ S_dom.filter (fun p => Φ p = t), pairWt (Φ p)) = 2 * pairWt t := by
      intro t ht
      rcases hfib t with ⟨x, s, hx, hnx, hne, hiff⟩
      let p₁ : Dom := ⟨(x, s), hx⟩
      let p₂ : Dom := ⟨(-x, s), hnx⟩
      have hp_ne : p₁ ≠ p₂ := fun heq => hne (congrArg (fun q : Dom => q.1.1) heq)
      have hfilt : S_dom.filter (fun p => Φ p = t) = {p₁, p₂} := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro ⟨_, hq⟩
          rcases (hiff q).mp hq with h1 | h2
          · exact Or.inl (Subtype.ext h1)
          · exact Or.inr (Subtype.ext h2)
        · intro hq
          have hΦq : Φ q = t := (hiff q).mpr (by
            rcases hq with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl)
          exact ⟨hfin_dom.mem_toFinset.mpr (by change Φ q ∈ S_cod; rwa [hΦq]), hΦq⟩
      calc (∑ p ∈ S_dom.filter (fun p => Φ p = t), pairWt (Φ p))
          = ∑ p ∈ S_dom.filter (fun p => Φ p = t), pairWt t :=
            Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
        _ = ((S_dom.filter (fun p => Φ p = t)).card : ℝ) * pairWt t := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = 2 * pairWt t := by rw [hfilt, Finset.card_pair hp_ne]; norm_num
    rw [Finset.sum_congr rfl hfib_sum, ← Finset.mul_sum]
    ring
  have hmaps_D : ∀ t ∈ S_cod, t.1.1 ∈ 𝒟' := by
    intro t ht
    have hne : pairWt t ≠ 0 := hfin_cod.mem_toFinset.mp ht
    have hη_ne : η ((t.1.1 : ℝ) / X) ≠ 0 := fun h => hne (by simp [pairWt, h])
    have hmem_Icc : (t.1.1 : ℝ) / X ∈ Set.Icc c₁ c₂ := by
      by_contra hnot; exact hη_ne (hη_supp _ hnot)
    have hle_c2 : (t.1.1 : ℝ) ≤ c₂ * X := (div_le_iff₀ hX).mp hmem_Icc.2
    simp only [𝒟', 𝒟, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨⟨by have := t.2.1; omega, Nat.le_floor hle_c2⟩, t.2.2.1⟩, t.2.1⟩
  let rhsTerm : ℕ → ℝ := fun D =>
    η ((D : ℝ) / X) *
      (∑' c : {x : ClassGroup (quadInt D) // x ∈ cl3Subgroup D ∧ x ≠ 1},
        (eisenstein T (cmPointMax D c.1) ^ 2 - Edeg T D c.1))
  have hD_fiber : ∀ D ∈ 𝒟',
      (∑ t ∈ S_cod.filter (fun t => t.1.1 = D), pairWt t) = rhsTerm D := by
    intro D hDmem
    simp only [𝒟', 𝒟, Finset.mem_filter, Finset.mem_Icc] at hDmem
    rcases hDmem with ⟨⟨_, hDfund⟩, hD4⟩
    by_cases hη0 : η ((D : ℝ) / X) = 0
    · have hzero : (∑ t ∈ S_cod.filter (fun t => t.1.1 = D), pairWt t) = 0 :=
        Finset.sum_eq_zero fun t ht => by
          have hDt : t.1.1 = D := (Finset.mem_filter.mp ht).2
          simp [pairWt, hDt, hη0]
      simp [rhsTerm, hzero, hη0]
    · have hmem_Icc : (D : ℝ) / X ∈ Set.Icc c₁ c₂ := by
        by_contra hnot; exact hη0 (hη_supp _ hnot)
      have hc1_le : c₁ * X ≤ (D : ℝ) := (le_div_iff₀ hX).mp hmem_Icc.1
      have h16_D : 16 * T ^ 2 < (D : ℝ) := lt_of_lt_of_le h16_lt hc1_le
      have h2T_le : 2 * T ≤ Real.sqrt (D : ℝ) / 2 := by
        have h4T : 4 * T ≤ Real.sqrt (D : ℝ) := by
          rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ 4 * T)]
          exact Real.sqrt_le_sqrt (by linarith)
        linarith
      have hred := (reducedForm_unique D (isNegFundDisc_isNegDisc hDfund)).2.2 hDfund
      have hE1_zero : eisenstein T (cmPointMax D 1) = 0 :=
        (eisenstein_eq_zero_of_ge hT (hred.2.2.2.1 1).2.1).1
          (by rw [hred.2.2.2.2 hD4]; exact h2T_le)
      let I_D := (idealWt_finite_support hT_pos hDfund).toFinset
      have hpsi_nn : ∀ u, 0 ≤ psiT T u := fun u => ((psi_integral_eq.2.2.2.2.2 T hT_pos).1 u).1
      have htriv_zero : ∀ I : Ideal (quadInt D),
          RepresentsMaxClass D I 1 → IsPrimitiveMaxIdeal D I → idealWt T D I = 0 := by
        intro I hrep hprim
        by_cases hI : I ∈ I_D
        · have hsum0 : (∑ J ∈ I_D,
              if RepresentsMaxClass D J 1 ∧ IsPrimitiveMaxIdeal D J
              then idealWt T D J else 0) = 0 := by
            rw [(sum_idealWt_eq_eisenstein hT_pos hDfund hD4 1).1, hE1_zero]
          have hnn : ∀ J ∈ I_D, 0 ≤ (if RepresentsMaxClass D J 1 ∧ IsPrimitiveMaxIdeal D J
              then idealWt T D J else 0) := fun J _ => by
            split_ifs
            · exact hpsi_nn _
            · exact le_rfl
          have hJ := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 I hI
          simpa [hrep, hprim] using hJ
        · rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hI
          exact hI
      let A_D : Finset (Ideal (quadInt D) × Ideal (quadInt D)) :=
        (I_D ×ˢ I_D).filter fun a =>
          IsPrimitiveMaxIdeal D a.1 ∧ IsPrimitiveMaxIdeal D a.2 ∧
          ¬ IsDegeneratePair D a.1 a.2 ∧
          ∃ c : ClassGroup (quadInt D), c ∈ cl3Subgroup D ∧
            RepresentsMaxClass D a.1 c ∧ RepresentsMaxClass D a.2 c⁻¹
      have hbij : (∑ t ∈ S_cod.filter (fun t => t.1.1 = D), pairWt t) =
          ∑ a ∈ A_D, η ((D : ℝ) / X) * (idealWt T D a.1 * idealWt T D a.2) := by
        symm
        refine Finset.sum_bij
          (fun a (ha : a ∈ A_D) =>
            (⟨⟨D, a⟩, ⟨hD4, hDfund, (Finset.mem_filter.mp ha).2⟩⟩ : Cod))
          ?_ ?_ ?_ ?_
        · intro a ha
          rw [Finset.mem_filter]
          refine ⟨hfin_cod.mem_toFinset.mpr ?_, rfl⟩
          have hprod := Finset.mem_product.mp (Finset.mem_filter.mp ha).1
          have hw1 : idealWt T D a.1 ≠ 0 :=
            (idealWt_finite_support hT_pos hDfund).mem_toFinset.mp hprod.1
          have hw2 : idealWt T D a.2 ≠ 0 :=
            (idealWt_finite_support hT_pos hDfund).mem_toFinset.mp hprod.2
          exact mul_ne_zero (mul_ne_zero hη0 hw1) hw2
        · intro a₁ _ a₂ _ heq
          have hs : (⟨D, a₁⟩ : Σ n : ℕ, Ideal (quadInt n) × Ideal (quadInt n)) = ⟨D, a₂⟩ :=
            congrArg Subtype.val heq
          exact eq_of_heq (Sigma.mk.inj hs).2
        · rintro ⟨⟨D', a⟩, ht⟩ hmem
          rw [Finset.mem_filter] at hmem
          rcases hmem with ⟨htS, hDt⟩
          dsimp at hDt
          subst D'
          have hne : pairWt ⟨⟨D, a⟩, ht⟩ ≠ 0 := hfin_cod.mem_toFinset.mp htS
          have hw1 : idealWt T D a.1 ≠ 0 := fun h => hne (by simp [pairWt, h])
          have hw2 : idealWt T D a.2 ≠ 0 := fun h => hne (by simp [pairWt, h])
          refine ⟨a, ?_, rfl⟩
          rw [Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨(idealWt_finite_support hT_pos hDfund).mem_toFinset.mpr hw1,
            (idealWt_finite_support hT_pos hDfund).mem_toFinset.mpr hw2⟩,
            ht.2.2⟩
        · intro a _
          simp only [pairWt, mul_assoc]
      rw [hbij, ← Finset.mul_sum]
      change η ((D : ℝ) / X) * _ = η ((D : ℝ) / X) * _
      congr 1
      let C_D : Finset (ClassGroup (quadInt D)) :=
        Finset.univ.filter fun x => x ∈ cl3Subgroup D ∧ x ≠ 1
      let classOf : Ideal (quadInt D) → ClassGroup (quadInt D) := fun I =>
        if h : ∃ c, RepresentsMaxClass D I c then h.choose else 1
      have hclassOf : ∀ I c, RepresentsMaxClass D I c → classOf I = c := by
        intro I c hc
        have hex : ∃ c', RepresentsMaxClass D I c' := ⟨c, hc⟩
        simp only [classOf, dif_pos hex]
        exact representsMaxClass_unique hex.choose_spec hc
      have hmaps_c : ∀ a ∈ A_D, classOf a.1 ∈ C_D := by
        intro a ha
        rw [Finset.mem_filter] at ha
        rcases ha with ⟨hprod, hprim1, _, _, c, hc3, hrep1, _⟩
        have hne1 : c ≠ 1 := by
          intro h1
          subst h1
          have hw1 : idealWt T D a.1 ≠ 0 :=
            (idealWt_finite_support hT_pos hDfund).mem_toFinset.mp (Finset.mem_product.mp hprod).1
          exact hw1 (htriv_zero a.1 hrep1 hprim1)
        rw [hclassOf a.1 c hrep1]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc3, hne1⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps_c (fun a => idealWt T D a.1 * idealWt T D a.2)]
      have hinner_c : ∀ c ∈ C_D,
          (∑ a ∈ A_D.filter (fun a => classOf a.1 = c), idealWt T D a.1 * idealWt T D a.2) =
            eisenstein T (cmPointMax D c) ^ 2 - Edeg T D c := by
        intro c hc
        have hc3 : c ∈ cl3Subgroup D := (Finset.mem_filter.mp hc).2.1
        have hc_sq : c ^ 2 = c⁻¹ := cl3_sq_eq_inv hc3
        have hfilt_eq : A_D.filter (fun a => classOf a.1 = c) =
            (I_D ×ˢ I_D).filter fun a =>
              RepresentsMaxClass D a.1 c ∧ RepresentsMaxClass D a.2 (c ^ 2) ∧
              IsPrimitiveMaxIdeal D a.1 ∧ IsPrimitiveMaxIdeal D a.2 ∧
              ¬ IsDegeneratePair D a.1 a.2 := by
          ext a
          simp only [A_D, Finset.mem_filter]
          constructor
          · rintro ⟨⟨hprod, hp1, hp2, hndeg, c', _, hr1, hr2⟩, hcl⟩
            have hcc : c' = c := (hclassOf a.1 c' hr1).symm.trans hcl
            subst hcc
            exact ⟨hprod, hr1, hc_sq.symm ▸ hr2, hp1, hp2, hndeg⟩
          · rintro ⟨hprod, hr1, hr2, hp1, hp2, hndeg⟩
            exact ⟨⟨hprod, hp1, hp2, hndeg, c, hc3, hr1, hc_sq ▸ hr2⟩, hclassOf a.1 c hr1⟩
        rw [hfilt_eq, Finset.sum_filter]
        have hadd : (∑ a ∈ I_D ×ˢ I_D,
            if RepresentsMaxClass D a.1 c ∧ RepresentsMaxClass D a.2 (c ^ 2) ∧
                IsPrimitiveMaxIdeal D a.1 ∧ IsPrimitiveMaxIdeal D a.2 ∧
                ¬ IsDegeneratePair D a.1 a.2
            then idealWt T D a.1 * idealWt T D a.2 else 0) + Edeg T D c =
            eisenstein T (cmPointMax D c) ^ 2 := by
          rw [Edeg_eq_sum hT_pos hDfund c, ← Finset.sum_add_distrib]
          have hmerge : ∀ a ∈ I_D ×ˢ I_D,
              (if RepresentsMaxClass D a.1 c ∧ RepresentsMaxClass D a.2 (c ^ 2) ∧
                  IsPrimitiveMaxIdeal D a.1 ∧ IsPrimitiveMaxIdeal D a.2 ∧
                  ¬ IsDegeneratePair D a.1 a.2
                then idealWt T D a.1 * idealWt T D a.2 else 0) +
              (if RepresentsMaxClass D a.1 c ∧ RepresentsMaxClass D a.2 (c ^ 2) ∧
                  IsPrimitiveMaxIdeal D a.1 ∧ IsPrimitiveMaxIdeal D a.2 ∧
                  IsDegeneratePair D a.1 a.2
                then idealWt T D a.1 * idealWt T D a.2 else 0) =
              (if RepresentsMaxClass D a.1 c ∧ IsPrimitiveMaxIdeal D a.1
                then idealWt T D a.1 else 0) *
              (if RepresentsMaxClass D a.2 (c ^ 2) ∧ IsPrimitiveMaxIdeal D a.2
                then idealWt T D a.2 else 0) := by
            intro a _
            by_cases hdeg : IsDegeneratePair D a.1 a.2 <;>
              by_cases h1 : RepresentsMaxClass D a.1 c <;>
              by_cases h2 : RepresentsMaxClass D a.2 (c ^ 2) <;>
              by_cases hp1 : IsPrimitiveMaxIdeal D a.1 <;>
              by_cases hp2 : IsPrimitiveMaxIdeal D a.2 <;>
              simp [hdeg, h1, h2, hp1, hp2]
          rw [Finset.sum_congr rfl hmerge, Finset.sum_product]
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          have ⟨hs1, hinv⟩ := sum_idealWt_eq_eisenstein hT_pos hDfund hD4 c
          have hs2 : (∑ J ∈ I_D,
              if RepresentsMaxClass D J (c ^ 2) ∧ IsPrimitiveMaxIdeal D J
              then idealWt T D J else 0) = eisenstein T (cmPointMax D c) := by
            rw [hc_sq, (sum_idealWt_eq_eisenstein hT_pos hDfund hD4 c⁻¹).1, hinv]
          rw [hs1, hs2, sq]
        linarith
      rw [Finset.sum_congr rfl hinner_c, tsum_fintype]
      exact Finset.sum_subtype C_D (fun x => by simp [C_D])
        (fun x => eisenstein T (cmPointMax D x) ^ 2 - Edeg T D x)
  calc Sfund X T η
      = ∑ t ∈ S_cod, pairWt t := hSfund_eq_cod
    _ = ∑ D ∈ 𝒟', ∑ t ∈ S_cod.filter (fun t => t.1.1 = D), pairWt t :=
        (Finset.sum_fiberwise_of_maps_to hmaps_D pairWt).symm
    _ = ∑ D ∈ 𝒟', rhsTerm D := Finset.sum_congr rfl hD_fiber
    _ = ∑ D ∈ 𝒟, rhsTerm D := by
        refine Finset.sum_subset (Finset.filter_subset _ _) fun D hD hnot => ?_
        have hle4 : D ≤ 4 := by
          by_contra hgt
          exact hnot (Finset.mem_filter.mpr ⟨hD, by omega⟩)
        have hlt_c1 : (D : ℝ) / X < c₁ := by
          rw [div_lt_iff₀ hX]
          have : (D : ℝ) ≤ 4 := by exact_mod_cast hle4
          linarith
        have hη0 : η ((D : ℝ) / X) = 0 := hη_supp _ (fun hm => not_lt.mpr hm.1 hlt_c1)
        simp [rhsTerm, hη0]
    _ = ∑ d ∈ FMinus (c₂ * X), rhsTerm d.natAbs := by
        refine Finset.sum_bij (fun D _ => -(D : ℤ)) ?_ ?_ ?_ ?_
        · intro D hD
          have hD' : 1 ≤ D ∧ D ≤ ⌊c₂ * X⌋₊ ∧ IsNegFundDisc D := by
            simpa [𝒟, and_assoc] using hD
          rw [FMinus, Finset.mem_image]
          refine ⟨(D : ℤ), ?_, rfl⟩
          simp [bind, pure, hD'.1, hD'.2.1, hD'.2.2]
        · intro a _ b _ h
          omega
        · intro d hd
          rw [FMinus, Finset.mem_image] at hd
          rcases hd with ⟨x, hx, rfl⟩
          have hD_ex : ∃ D : ℕ, 1 ≤ D ∧ D ≤ ⌊c₂ * X⌋₊ ∧ IsNegFundDisc D ∧ (D : ℤ) = x := by
            simp [bind, pure, and_assoc] at hx
            rcases hx with ⟨D, h1, h2, hf, heq⟩
            exact ⟨D, h1, h2, hf, by omega⟩
          rcases hD_ex with ⟨D, h1, h2, hf, rfl⟩
          exact ⟨D, by simp [𝒟, h1, h2, hf], rfl⟩
        · intro D _
          rw [Int.natAbs_neg, Int.natAbs_natCast]

theorem global_unfolding :
    (∀ (X T c₁ c₂ : ℝ) (η : ℝ → ℝ),
      0 < X → 4 ≤ T → 0 < c₁ → c₁ ≤ c₂ →
      max (4 : ℝ) (16 * T ^ 2) < c₁ * X →
      (∀ u : ℝ, 0 ≤ η u) →
      (∀ u : ℝ, u ∉ Set.Icc c₁ c₂ → η u = 0) →
      Sfund X T η =
        ∑ d ∈ FMinus (c₂ * X),
          η ((d.natAbs : ℝ) / X) *
            (∑' c : {x : ClassGroup (quadInt d.natAbs) // x ∈ cl3Subgroup d.natAbs ∧ x ≠ 1},
              (eisenstein T (cmPointMax d.natAbs c.1) ^ 2 - Edeg T d.natAbs c.1))) ∧
    (∀ (T : ℝ), 0 < T →
      ∀ (D : ℕ), IsNegFundDisc D → 4 < D →
        ∀ (c : ClassGroup (quadInt D)), c ∈ cl3Subgroup D → c ≠ 1 →
          0 ≤ Edeg T D c ∧
          Edeg T D c ≤ eisenstein T (cmPointMax D c) ^ 2 ∧
          ∀ (Cψ : ℝ), (∀ z : UpperHalfPlane, eisenstein T z ≤ Cψ) →
            Edeg T D c ≤ 3 * sSup (Set.range psi) * Cψ / T) ∧
    (∃ Cdeg : ℝ, 0 < Cdeg ∧
      ∀ (T : ℝ), 4 ≤ T →
        ∀ (D : ℕ), IsNegFundDisc D → 4 < D →
          ∀ (c : ClassGroup (quadInt D)), c ∈ cl3Subgroup D → c ≠ 1 →
            Edeg T D c ≤ Cdeg / T) := by
  refine ⟨global_unfolding_part1, ?_, ?_⟩
  · intro T hT D hD hD4 c hc _
    exact global_unfolding_part2 T hT D hD hD4 c hc
  · rcases eisenstein_uniform_bound with ⟨Cψ, hCψ_pos, hCψ⟩
    have hM_pos : 0 < sSup (Set.range psi) := psi_integral_eq.2.2.2.1
    refine ⟨3 * sSup (Set.range psi) * Cψ, by positivity, ?_⟩
    intro T hT D hD hD4 c hc _
    exact (global_unfolding_part2 T (by linarith) D hD hD4 c hc).2.2 Cψ
      (fun z => (hCψ T hT z).2)

end Cl3DhN2Lattice
end
