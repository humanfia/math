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
import Formal.Cl3DhN2Lattice.L_quad_field_basis
import Formal.Cl3DhN2Lattice.D_Dp
import Formal.Cl3DhN2Lattice.D_quad_order

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private theorem two_mul_card_subgroups_of_exp_three
    {A : Type*} [Group A] [Finite A] (hA : ∀ a : A, a ^ 3 = 1) :
    2 * Nat.card {G : Subgroup A // Nat.card G = 3} = Nat.card A - 1 := by
  classical
  let : Fintype A := Fintype.ofFinite A
  have : Finite (Subgroup A) :=
    Finite.of_injective (SetLike.coe : Subgroup A → Set A) SetLike.coe_injective
  let T := {G : Subgroup A // Nat.card G = 3}
  let : Fintype T := Fintype.ofFinite T
  have hcardG : ∀ G : Subgroup A, Nat.card G = (Finset.univ.filter (· ∈ G)).card := by
    intro G
    let s : Finset A := Finset.univ.filter (· ∈ G)
    let e : G ≃ s :=
      { toFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        invFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card]
    exact (Fintype.card_congr (Equiv.refl _)).trans (Fintype.card_coe s)
  have hzpow_filter : ∀ a : A, Finset.univ.filter (· ∈ Subgroup.zpowers a) = {1, a, a ^ 2} := by
    intro a
    have ha3 : a ^ (3 : ℤ) = 1 := by
      rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by norm_num, zpow_natCast]
      exact hA a
    have ha2 : a ^ (2 : ℤ) = a ^ 2 := by
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by norm_num, zpow_natCast]
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Subgroup.mem_zpowers_iff]
    constructor
    · rintro ⟨k, rfl⟩
      have hk : k = 3 * (k / 3) + k % 3 := by omega
      have hpow : a ^ k = a ^ (k % 3) := by
        conv_lhs => rw [hk]
        rw [zpow_add, zpow_mul, ha3, one_zpow, one_mul]
      rw [hpow]
      rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h0 | h1 | h2
      · left; rw [h0, zpow_zero]
      · right; left; rw [h1, zpow_one]
      · right; right; rw [h2, ha2]
    · rintro (hx | hx | hx)
      · exact ⟨0, by rw [hx, zpow_zero]⟩
      · exact ⟨1, by rw [hx, zpow_one]⟩
      · exact ⟨2, by rw [hx, ha2]⟩
  have hzpow_card : ∀ a : A, a ≠ 1 → Nat.card (Subgroup.zpowers a) = 3 := by
    intro a ha
    rw [hcardG, hzpow_filter]
    have h1a : (1 : A) ≠ a := ha.symm
    have h1a2 : (1 : A) ≠ a ^ 2 := by
      intro h
      apply ha
      calc a = 1 * a := (one_mul a).symm
        _ = a ^ 2 * a := congrArg (· * a) h
        _ = a ^ 3 := (pow_succ a 2).symm
        _ = 1 := hA a
    have ha_a2 : a ≠ a ^ 2 := by
      intro h
      apply ha
      have hmul : a * a = a * 1 := by
        calc a * a = a ^ 2 := (sq a).symm
          _ = a := h.symm
          _ = a * 1 := (mul_one a).symm
      exact mul_left_cancel hmul
    exact Finset.card_eq_three.mpr ⟨1, a, a ^ 2, h1a, h1a2, ha_a2, rfl⟩
  have hzpow_eq : ∀ (G : Subgroup A), Nat.card G = 3 → ∀ a ∈ G, a ≠ 1 →
      Subgroup.zpowers a = G := by
    intro G hG a haG ha1
    have hsub : Finset.univ.filter (· ∈ Subgroup.zpowers a) ⊆ Finset.univ.filter (· ∈ G) := by
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, Subgroup.zpowers_le.mpr haG hx.2⟩
    have hle : (Finset.univ.filter (· ∈ G)).card ≤
        (Finset.univ.filter (· ∈ Subgroup.zpowers a)).card := by
      rw [← hcardG G, ← hcardG (Subgroup.zpowers a), hG, hzpow_card a ha1]
    have heq := Finset.eq_of_subset_of_card_le hsub hle
    ext x
    have hx := Finset.ext_iff.mp heq x
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hx
  let U : Finset A := (Finset.univ : Finset A).erase 1
  let t : Finset T := Finset.univ
  let fiber : T → Finset A := fun g => (Finset.univ.filter (· ∈ g.1)).erase 1
  have hU_eq : U = t.biUnion fiber := by
    ext a
    simp only [U, t, fiber, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_erase,
      Finset.mem_filter, true_and, and_true]
    constructor
    · intro ha1
      exact ⟨⟨Subgroup.zpowers a, hzpow_card a ha1⟩, ha1, Subgroup.mem_zpowers a⟩
    · rintro ⟨_, ha1, _⟩
      exact ha1
  have hdisj : (t : Set T).PairwiseDisjoint fiber := by
    intro g₁ _ g₂ _ hg
    change Disjoint (fiber g₁) (fiber g₂)
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    dsimp only [fiber] at ha₁ ha₂
    rw [Finset.mem_erase, Finset.mem_filter] at ha₁ ha₂
    have heq₁ := hzpow_eq g₁.1 g₁.2 a ha₁.2.2 ha₁.1
    have heq₂ := hzpow_eq g₂.1 g₂.2 a ha₂.2.2 ha₂.1
    exact hg (Subtype.ext (heq₁.symm.trans heq₂))
  have hfiber_card : ∀ g : T, (fiber g).card = 2 := by
    intro g
    have h1 : (1 : A) ∈ Finset.univ.filter (· ∈ g.1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, one_mem g.1⟩
    rw [Finset.card_erase_of_mem h1, ← hcardG g.1, g.2]
  have hU_card : U.card = Nat.card A - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (1 : A)), Finset.card_univ,
      Nat.card_eq_fintype_card]
  have ht_card : t.card = Nat.card T := by
    rw [Finset.card_univ, Nat.card_eq_fintype_card]
  calc 2 * Nat.card T
      = 2 * t.card := by rw [ht_card]
    _ = ∑ _g ∈ t, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ = ∑ g ∈ t, (fiber g).card := Finset.sum_congr rfl (fun g _ => (hfiber_card g).symm)
    _ = (t.biUnion fiber).card := (Finset.card_biUnion hdisj).symm
    _ = U.card := by rw [hU_eq]
    _ = Nat.card A - 1 := hU_card

theorem N3Tot_eq_half_sum :
    (∀ D : ℕ, IsNegFundDisc D →
      Finite (ClassGroup (quadInt D)) ∧
      Finite (cl3Subgroup D) ∧
      1 ≤ Nat.card (cl3Subgroup D)) ∧
    (∀ X : ℝ,
      (N3Tot X : ℝ) =
        (1 / 2 : ℝ) * (∑ d ∈ FMinus X, ((Nat.card (cl3Subgroup d.natAbs) : ℝ) - 1))) ∧
    (∀ X : ℝ,
      2 * N3Tot X =
        ∑ d ∈ FMinus X, (Nat.card (cl3Subgroup d.natAbs) - 1)) := by
  have h1_all : ∀ D : ℕ, 1 ≤ Nat.card (cl3Subgroup D) := by
    intro D
    have : Nonempty (cl3Subgroup D) := ⟨1⟩
    exact Nat.card_pos
  have hD_eq : ∀ D : ℕ,
      2 * Nat.card {G : Subgroup (cl3Subgroup D) // Nat.card G = 3} =
        Nat.card (cl3Subgroup D) - 1 := by
    intro D
    refine two_mul_card_subgroups_of_exp_three (fun a => Subtype.ext ?_)
    rw [Subgroup.coe_pow, Subgroup.coe_one]
    exact a.2
  have h3 : ∀ X : ℝ,
      2 * N3Tot X =
        ∑ d ∈ FMinus X, (Nat.card (cl3Subgroup d.natAbs) - 1) := by
    intro X
    rw [N3Tot, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun d _ => hD_eq d.natAbs)
  refine ⟨?_, ?_, h3⟩
  · intro D _
    exact ⟨inferInstance, inferInstance, h1_all D⟩
  · intro X
    have hreal : (2 : ℝ) * (N3Tot X : ℝ) =
        ∑ d ∈ FMinus X, ((Nat.card (cl3Subgroup d.natAbs) : ℝ) - 1) := by
      calc (2 : ℝ) * (N3Tot X : ℝ)
          = ((2 * N3Tot X : ℕ) : ℝ) := by push_cast; rfl
        _ = ((∑ d ∈ FMinus X, (Nat.card (cl3Subgroup d.natAbs) - 1) : ℕ) : ℝ) := by rw [h3 X]
        _ = ∑ d ∈ FMinus X, ((Nat.card (cl3Subgroup d.natAbs) - 1 : ℕ) : ℝ) := by push_cast; rfl
        _ = ∑ d ∈ FMinus X, ((Nat.card (cl3Subgroup d.natAbs) : ℝ) - 1) := by
              refine Finset.sum_congr rfl (fun d _ => ?_)
              rw [Nat.cast_sub (h1_all d.natAbs), Nat.cast_one]
    linarith

end Cl3DhN2Lattice
end
