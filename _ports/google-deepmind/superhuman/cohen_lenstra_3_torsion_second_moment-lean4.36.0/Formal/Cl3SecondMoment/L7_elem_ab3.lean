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

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma elem_ab3_pow_mod_three {G : Type*} [CommGroup G]
    (hG : ∀ g : G, g ^ 3 = 1) (g : G) (n : ℕ) :
    g ^ (n % 3) = g ^ n := by
  have h : n = 3 * (n / 3) + n % 3 := (Nat.div_add_mod n 3).symm
  conv_rhs => rw [h, pow_add, pow_mul, hG g, one_pow, one_mul]

private lemma elem_ab3_pow_zmod_add {G : Type*} [CommGroup G]
    (hG : ∀ g : G, g ^ 3 = 1) (g : G) (a b : ZMod 3) :
    g ^ (a + b).val = g ^ a.val * g ^ b.val := by
  rw [ZMod.val_add, elem_ab3_pow_mod_three hG, pow_add]

private lemma elem_ab3_sq_eq_inv {G : Type*} [CommGroup G]
    (hG : ∀ g : G, g ^ 3 = 1) (g : G) :
    g ^ 2 = g⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  calc
    g ^ 2 * g = g ^ 3 := (pow_succ g 2).symm
    _ = 1 := hG g

private lemma elem_ab3_mem_zpowers_iff {G : Type*} [CommGroup G]
    (hG : ∀ g : G, g ^ 3 = 1) (g x : G) :
    x ∈ Subgroup.zpowers g ↔ x = 1 ∨ x = g ∨ x = g ^ 2 := by
  constructor
  · rintro ⟨k, rfl⟩
    have hdiv : k = 3 * (k / 3) + k % 3 := by omega
    have hrem0 : 0 ≤ k % 3 := Int.emod_nonneg k (by norm_num)
    have hrem3 : k % 3 < 3 := Int.emod_lt_of_pos k (by norm_num)
    set m : ℕ := (k % 3).toNat
    have hm_eq : (m : ℤ) = k % 3 := Int.toNat_of_nonneg hrem0
    have hm_lt : m < 3 := by omega
    have hpow : g ^ k = g ^ m := by
      calc
        g ^ k = g ^ (3 * (k / 3) + k % 3) := by rw [← hdiv]
        _ = g ^ (3 * (k / 3)) * g ^ (k % 3) := zpow_add g _ _
        _ = (g ^ (3 : ℤ)) ^ (k / 3) * g ^ (m : ℤ) := by rw [zpow_mul, hm_eq]
        _ = (g ^ (3 : ℕ)) ^ (k / 3) * g ^ m := by simp
        _ = g ^ m := by rw [hG g, one_zpow, one_mul]
    dsimp only
    rw [hpow]
    have hcases : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases hcases with hm | hm | hm
    · left; rw [hm, pow_zero]
    · right; left; rw [hm, pow_one]
    · right; right; rw [hm]
  · rintro (hx | hx | hx)
    · rw [hx]; exact Subgroup.one_mem _
    · rw [hx]; exact Subgroup.mem_zpowers g
    · rw [hx]; exact pow_mem (Subgroup.mem_zpowers g) 2

private lemma elem_ab3_card_zpowers {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (hG : ∀ g : G, g ^ 3 = 1) (g : G) (hg : g ≠ 1) :
    (Finset.univ.filter (fun x : G => x ∈ Subgroup.zpowers g)).card = 3 := by
  have hset : Finset.univ.filter (fun x : G => x ∈ Subgroup.zpowers g) = {1, g, g ^ 2} := by
    ext x
    simp [elem_ab3_mem_zpowers_iff hG]
  rw [hset]
  have h1g : (1 : G) ≠ g := hg.symm
  have h1g2 : (1 : G) ≠ g ^ 2 := by
    intro h
    have : g = 1 := by
      calc
        g = 1 * g := (one_mul g).symm
        _ = g ^ 2 * g := by rw [h]
        _ = g ^ 3 := (pow_succ g 2).symm
        _ = 1 := hG g
    exact hg this
  have hgg2 : g ≠ g ^ 2 := by
    intro h
    have : g * 1 = g * g := by
      simpa [pow_two] using h
    exact hg (mul_left_cancel this).symm
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [hgg2]
  · simp [h1g, h1g2]

private def elem_ab3_pairHom {G : Type*} [CommGroup G]
    (hG : ∀ g : G, g ^ 3 = 1) (c₁ c₂ : G) :
    Multiplicative (ZMod 3 × ZMod 3) →* G where
  toFun x := c₁ ^ (Multiplicative.toAdd x).1.val * c₂ ^ (Multiplicative.toAdd x).2.val
  map_one' := by simp
  map_mul' x y := by
    change c₁ ^ ((Multiplicative.toAdd x).1 + (Multiplicative.toAdd y).1).val *
        c₂ ^ ((Multiplicative.toAdd x).2 + (Multiplicative.toAdd y).2).val =
      (c₁ ^ (Multiplicative.toAdd x).1.val * c₂ ^ (Multiplicative.toAdd x).2.val) *
        (c₁ ^ (Multiplicative.toAdd y).1.val * c₂ ^ (Multiplicative.toAdd y).2.val)
    rw [elem_ab3_pow_zmod_add hG, elem_ab3_pow_zmod_add hG]
    exact mul_mul_mul_comm _ _ _ _

private lemma elem_ab3_pairHom_range {G : Type*} [CommGroup G]
    (hG : ∀ g : G, g ^ 3 = 1) (c₁ c₂ : G) :
    (elem_ab3_pairHom hG c₁ c₂).range = Subgroup.closure ({c₁, c₂} : Set G) := by
  apply le_antisymm
  · rintro y ⟨x, rfl⟩
    apply Subgroup.mul_mem
    · exact Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _
    · exact Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _
  · rw [Subgroup.closure_le]
    have hv1 : (1 : ZMod 3).val = 1 := by decide
    rintro y (rfl | rfl)
    · refine ⟨Multiplicative.ofAdd (1, 0), ?_⟩
      simp [elem_ab3_pairHom, hv1]
    · refine ⟨Multiplicative.ofAdd (0, 1), ?_⟩
      simp [elem_ab3_pairHom, hv1]

private lemma elem_ab3_pairHom_injective {G : Type*} [CommGroup G]
    (hG : ∀ g : G, g ^ 3 = 1) {c₁ c₂ : G}
    (hc₁ : c₁ ≠ 1) (hc₂ : c₂ ∉ Subgroup.zpowers c₁) :
    Function.Injective (elem_ab3_pairHom hG c₁ c₂) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  have hab_zero : ∀ a b : ZMod 3, c₁ ^ a.val * c₂ ^ b.val = 1 → a = 0 ∧ b = 0 := by
    intro a b h1
    have hmem : c₂ ^ b.val ∈ Subgroup.zpowers c₁ := by
      have heq : c₂ ^ b.val = (c₁ ^ a.val)⁻¹ := eq_inv_of_mul_eq_one_right h1
      rw [heq]
      exact Subgroup.inv_mem _ (pow_mem (Subgroup.mem_zpowers c₁) _)
    have hblt : b.val < 3 := ZMod.val_lt b
    have halt : a.val < 3 := ZMod.val_lt a
    have hbc : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 := by omega
    rcases hbc with hb0 | hb1 | hb2
    · rw [hb0, pow_zero, mul_one] at h1
      have hac : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 := by omega
      rcases hac with ha0 | ha1 | ha2
      · exact ⟨by simpa [ZMod.val_eq_zero] using ha0,
          by simpa [ZMod.val_eq_zero] using hb0⟩
      · rw [ha1, pow_one] at h1
        exact (hc₁ h1).elim
      · rw [ha2] at h1
        have : c₁ = 1 := by
          calc
            c₁ = 1 * c₁ := (one_mul c₁).symm
            _ = c₁ ^ 2 * c₁ := by rw [h1]
            _ = c₁ ^ 3 := (pow_succ c₁ 2).symm
            _ = 1 := hG c₁
        exact (hc₁ this).elim
    · rw [hb1, pow_one] at hmem
      exact (hc₂ hmem).elim
    · rw [hb2, elem_ab3_sq_eq_inv hG] at hmem
      have : c₂ ∈ Subgroup.zpowers c₁ := by
        simpa using Subgroup.inv_mem _ hmem
      exact (hc₂ this).elim
  have hab := hab_zero (Multiplicative.toAdd x).1 (Multiplicative.toAdd x).2 hx
  apply Multiplicative.toAdd.injective
  rw [toAdd_one]
  exact Prod.ext hab.1 hab.2

private lemma elem_ab3_closure_iso {G : Type*} [CommGroup G]
    (hG : ∀ g : G, g ^ 3 = 1) {c₁ c₂ : G}
    (hc₁ : c₁ ≠ 1) (hc₂ : c₂ ∉ Subgroup.zpowers c₁) :
    Nonempty (↥(Subgroup.closure ({c₁, c₂} : Set G)) ≃* Multiplicative (ZMod 3 × ZMod 3)) := by
  let φ := elem_ab3_pairHom hG c₁ c₂
  have hrange : φ.range = Subgroup.closure ({c₁, c₂} : Set G) :=
    elem_ab3_pairHom_range hG c₁ c₂
  let ψ : Multiplicative (ZMod 3 × ZMod 3) →* ↥(Subgroup.closure ({c₁, c₂} : Set G)) :=
    φ.codRestrict (Subgroup.closure ({c₁, c₂} : Set G)) (fun x => by
      rw [← hrange]
      exact ⟨x, rfl⟩)
  have hinj : Function.Injective ψ := by
    intro x y hxy
    exact elem_ab3_pairHom_injective hG hc₁ hc₂ (congrArg Subtype.val hxy)
  have hsurj : Function.Surjective ψ := by
    rintro ⟨y, hy⟩
    rw [← hrange] at hy
    rcases hy with ⟨x, rfl⟩
    exact ⟨x, rfl⟩
  exact ⟨(MulEquiv.ofBijective ψ ⟨hinj, hsurj⟩).symm⟩

private lemma elem_ab3_card_mult_zmod3_sq :
    Fintype.card (Multiplicative (ZMod 3 × ZMod 3)) = 9 := by
  have e : Multiplicative (ZMod 3 × ZMod 3) ≃ ZMod 3 × ZMod 3 :=
    Multiplicative.toAdd
  rw [Fintype.card_congr e, Fintype.card_prod, ZMod.card]

private lemma elem_ab3_card_filter_add_not {α : Type*} [DecidableEq α]
    (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬p x)).card = s.card := by
  have hdisj : Disjoint (s.filter p) (s.filter (fun x => ¬p x)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext x
  simp only [Finset.mem_union, Finset.mem_filter]
  tauto

theorem card_sq_elem_ab3 {G : Type*} [CommGroup G] [Finite G]
    (hG : ∀ g : G, g ^ 3 = 1) :
    (Nat.card G) ^ 2 = (4 * Nat.card G - 3) +
      48 * Nat.card {H : Subgroup G //
        Nonempty (↥H ≃* Multiplicative (ZMod 3 × ZMod 3))} := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have : Finite (Subgroup G) := Finite.of_injective SetLike.coe SetLike.coe_injective
  have : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
  let P : Subgroup G → Prop :=
    fun H => Nonempty (↥H ≃* Multiplicative (ZMod 3 × ZMod 3))
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  change (Fintype.card G) ^ 2 =
    (4 * Fintype.card G - 3) + 48 * Fintype.card {H : Subgroup G // P H}
  rw [Fintype.card_subtype P]
  let A : Finset (G × G) :=
    Finset.univ.filter (fun p => p.1 = 1 ∨ p.2 ∈ Subgroup.zpowers p.1)
  let B : Finset (G × G) :=
    Finset.univ.filter (fun p => ¬(p.1 = 1 ∨ p.2 ∈ Subgroup.zpowers p.1))
  have hAB : A.card + B.card = (Fintype.card G) ^ 2 := by
    have hpart :=
      elem_ab3_card_filter_add_not
        (Finset.univ : Finset (G × G))
        (fun p => p.1 = 1 ∨ p.2 ∈ Subgroup.zpowers p.1)
    rw [Finset.card_univ, Fintype.card_prod, ← sq] at hpart
    exact hpart
  have hA : A.card = 4 * Fintype.card G - 3 := by
    have hsum :
        A.card =
          ∑ c₁ : G,
            (Finset.univ.filter (fun c₂ : G => c₁ = 1 ∨ c₂ ∈ Subgroup.zpowers c₁)).card := by
      simp only [A, Finset.card_filter, Fintype.sum_prod_type]
    rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : G))]
    have h1 :
        (Finset.univ.filter (fun c₂ : G => (1 : G) = 1 ∨ c₂ ∈ Subgroup.zpowers (1 : G))).card =
          Fintype.card G := by
      simp
    have hrest :
        ∑ c₁ ∈ Finset.univ.erase (1 : G),
            (Finset.univ.filter (fun c₂ : G => c₁ = 1 ∨ c₂ ∈ Subgroup.zpowers c₁)).card =
          3 * (Fintype.card G - 1) := by
      have hterm :
          ∀ c₁ ∈ Finset.univ.erase (1 : G),
            (Finset.univ.filter (fun c₂ : G => c₁ = 1 ∨ c₂ ∈ Subgroup.zpowers c₁)).card = 3 := by
        intro c₁ hc₁
        have hne : c₁ ≠ 1 := (Finset.mem_erase.mp hc₁).1
        have hfilt :
            Finset.univ.filter (fun c₂ : G => c₁ = 1 ∨ c₂ ∈ Subgroup.zpowers c₁) =
              Finset.univ.filter (fun c₂ : G => c₂ ∈ Subgroup.zpowers c₁) := by
          ext c₂
          simp [hne]
        rw [hfilt]
        exact elem_ab3_card_zpowers hG c₁ hne
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      ring
    rw [h1, hrest]
    have hpos : 1 ≤ Fintype.card G := Fintype.card_pos
    omega
  have hB : B.card = 48 * (Finset.univ.filter P).card := by
    let f : G × G → Subgroup G := fun p => Subgroup.closure ({p.1, p.2} : Set G)
    have hmaps : ∀ p ∈ B, f p ∈ Finset.univ.filter P := by
      intro p hp
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact elem_ab3_closure_iso hG hp.1 hp.2
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfiber :
        ∀ H ∈ Finset.univ.filter P,
          (B.filter (fun p => f p = H)).card = 48 := by
      intro H hH
      have hPH : P H := (Finset.mem_filter.mp hH).2
      rcases hPH with ⟨eH⟩
      let Hfin : Finset G := Finset.univ.filter (fun x : G => x ∈ H)
      have hHcard : Hfin.card = 9 := by
        have h1 : Hfin.card = Fintype.card ↥H := by
          simpa [Hfin] using (Fintype.card_subtype (fun x : G => x ∈ H)).symm
        rw [h1, Fintype.card_congr eH.toEquiv, elem_ab3_card_mult_zmod3_sq]
      have hfilt_eq :
          B.filter (fun p => f p = H) =
            Finset.univ.filter
              (fun p : G × G => p.1 ∈ H ∧ p.2 ∈ H ∧ p.1 ≠ 1 ∧ p.2 ∉ Subgroup.zpowers p.1) := by
        ext p
        simp only [B, f, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
        constructor
        · rintro ⟨⟨hp1, hp2⟩, hclos⟩
          refine ⟨?_, ?_, hp1, hp2⟩
          · rw [← hclos]
            exact Subgroup.subset_closure (by simp)
          · rw [← hclos]
            exact Subgroup.subset_closure (by simp)
        · rintro ⟨h1, h2, hp1, hp2⟩
          refine ⟨⟨hp1, hp2⟩, ?_⟩
          let K : Subgroup G := Subgroup.closure ({p.1, p.2} : Set G)
          have hKH : K ≤ H := by
            rw [Subgroup.closure_le]
            rintro x (rfl | rfl)
            · exact h1
            · exact h2
          rcases elem_ab3_closure_iso hG hp1 hp2 with ⟨eK⟩
          let Kfin : Finset G := Finset.univ.filter (fun x : G => x ∈ K)
          have hKcard : Kfin.card = 9 := by
            have hk1 : Kfin.card = Fintype.card ↥K := by
              simpa [Kfin] using (Fintype.card_subtype (fun x : G => x ∈ K)).symm
            rw [hk1, Fintype.card_congr eK.toEquiv, elem_ab3_card_mult_zmod3_sq]
          have hsub : Kfin ⊆ Hfin := by
            intro x hx
            simp only [Kfin, Hfin, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            exact hKH hx
          have hfin_eq : Kfin = Hfin :=
            Finset.eq_of_subset_of_card_le hsub (by omega)
          ext x
          have := Finset.ext_iff.mp hfin_eq x
          simpa [Kfin, Hfin] using this
      rw [hfilt_eq]
      have hsum :
          (Finset.univ.filter
            (fun p : G × G => p.1 ∈ H ∧ p.2 ∈ H ∧ p.1 ≠ 1 ∧ p.2 ∉ Subgroup.zpowers p.1)).card =
            ∑ c₁ : G,
              (Finset.univ.filter
                (fun c₂ : G => c₁ ∈ H ∧ c₂ ∈ H ∧ c₁ ≠ 1 ∧ c₂ ∉ Subgroup.zpowers c₁)).card := by
        simp only [Finset.card_filter, Fintype.sum_prod_type]
      rw [hsum]
      have hsum_restrict :
          ∑ c₁ : G,
              (Finset.univ.filter
                (fun c₂ : G => c₁ ∈ H ∧ c₂ ∈ H ∧ c₁ ≠ 1 ∧ c₂ ∉ Subgroup.zpowers c₁)).card =
            ∑ c₁ ∈ Hfin.erase 1,
              (Finset.univ.filter
                (fun c₂ : G => c₁ ∈ H ∧ c₂ ∈ H ∧ c₁ ≠ 1 ∧ c₂ ∉ Subgroup.zpowers c₁)).card := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro c₁ _ hc₁
        have hnot : ¬(c₁ ∈ H ∧ c₁ ≠ 1) := by
          intro ⟨hmem, hne⟩
          exact hc₁ (Finset.mem_erase.mpr ⟨hne, by simp [Hfin, hmem]⟩)
        have hempty :
            Finset.univ.filter
              (fun c₂ : G => c₁ ∈ H ∧ c₂ ∈ H ∧ c₁ ≠ 1 ∧ c₂ ∉ Subgroup.zpowers c₁) = ∅ := by
          ext c₂
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro h
          exact hnot ⟨h.1, h.2.2.1⟩
        rw [hempty, Finset.card_empty]
      rw [hsum_restrict]
      have hinner :
          ∀ c₁ ∈ Hfin.erase 1,
            (Finset.univ.filter
              (fun c₂ : G => c₁ ∈ H ∧ c₂ ∈ H ∧ c₁ ≠ 1 ∧ c₂ ∉ Subgroup.zpowers c₁)).card = 6 := by
        intro c₁ hc₁
        have hne : c₁ ≠ 1 := (Finset.mem_erase.mp hc₁).1
        have hc₁H : c₁ ∈ H := by
          have := (Finset.mem_erase.mp hc₁).2
          simpa [Hfin] using this
        have hfeq :
            Finset.univ.filter
              (fun c₂ : G => c₁ ∈ H ∧ c₂ ∈ H ∧ c₁ ≠ 1 ∧ c₂ ∉ Subgroup.zpowers c₁) =
              Hfin.filter (fun c₂ : G => c₂ ∉ Subgroup.zpowers c₁) := by
          ext c₂
          simp [Hfin, hc₁H, hne]
        rw [hfeq]
        have hsplit :=
          elem_ab3_card_filter_add_not Hfin (fun c₂ : G => c₂ ∈ Subgroup.zpowers c₁)
        have hzp_eq :
            Hfin.filter (fun c₂ : G => c₂ ∈ Subgroup.zpowers c₁) =
              Finset.univ.filter (fun c₂ : G => c₂ ∈ Subgroup.zpowers c₁) := by
          ext c₂
          simp only [Hfin, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
          intro hzp
          exact (Subgroup.zpowers_le.mpr hc₁H) hzp
        rw [hzp_eq, elem_ab3_card_zpowers hG c₁ hne, hHcard] at hsplit
        omega
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
      have h1mem : (1 : G) ∈ Hfin := by simp [Hfin, H.one_mem]
      rw [Finset.card_erase_of_mem h1mem, hHcard]
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
    ring
  rw [← hAB, hA, hB]

end Cl3SecondMoment
end
