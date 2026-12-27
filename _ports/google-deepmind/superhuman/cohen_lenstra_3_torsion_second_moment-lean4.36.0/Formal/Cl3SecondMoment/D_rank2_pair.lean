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
import Formal.Cl3SecondMoment.D_neg_fund_disc
import Formal.Cl3SecondMoment.D_imag_quad
import Formal.Cl3SecondMoment.D_cl_torsion

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

/-- For a natural number `D` with `-D` a negative fundamental discriminant, a subgroup
`H ≤ Cl(K_{-D})` is a rank-2 3-torsion subgroup if `H ≤ Cl(K_{-D})[3]` and
`H ≃* Multiplicative (ZMod 3 × ZMod 3)`. -/
def IsRank2Subgroup (D : ℕ) [Fact (IsNegFundDisc D)]
    (H : Subgroup (ClassGroup (NumberField.RingOfIntegers (ImagQuadField D)))) : Prop :=
  H ≤ clTorsion D 3 ∧ Nonempty (H ≃* Multiplicative (ZMod 3 × ZMod 3))

/-- Characterization of `IsRank2Subgroup` in terms of `c ^ 3 = 1` for all `c ∈ H` and
isomorphism with `Multiplicative (ZMod 3 × ZMod 3)`. -/
theorem isRank2Subgroup_iff {D : ℕ} [Fact (IsNegFundDisc D)]
    {H : Subgroup (ClassGroup (NumberField.RingOfIntegers (ImagQuadField D)))} :
    IsRank2Subgroup D H ↔
      (∀ c ∈ H, c ^ 3 = 1) ∧ Nonempty (H ≃* Multiplicative (ZMod 3 × ZMod 3)) :=
  ⟨fun ⟨h1, h2⟩ => ⟨fun _ hc => mem_clTorsion_iff.mp (h1 hc), h2⟩,
   fun ⟨h1, h2⟩ => ⟨fun c hc => mem_clTorsion_iff.mpr (h1 c hc), h2⟩⟩

/-- Every rank-2 3-torsion subgroup of `Cl(K_{-D})` is contained in `Cl(K_{-D})[3]`. -/
theorem IsRank2Subgroup.le_clTorsion {D : ℕ} [Fact (IsNegFundDisc D)]
    {H : Subgroup (ClassGroup (NumberField.RingOfIntegers (ImagQuadField D)))}
    (hH : IsRank2Subgroup D H) : H ≤ clTorsion D 3 :=
  hH.1

/-- Every element of a rank-2 3-torsion subgroup satisfies `c ^ 3 = 1`. -/
theorem IsRank2Subgroup.pow_three_eq_one {D : ℕ} [Fact (IsNegFundDisc D)]
    {H : Subgroup (ClassGroup (NumberField.RingOfIntegers (ImagQuadField D)))}
    (hH : IsRank2Subgroup D H)
    {c : ClassGroup (NumberField.RingOfIntegers (ImagQuadField D))} (hc : c ∈ H) :
    c ^ 3 = 1 :=
  mem_clTorsion_iff.mp (hH.1 hc)

/-- A rank-2 3-torsion subgroup has cardinality `9`. -/
theorem IsRank2Subgroup.natCard_eq_nine {D : ℕ} [Fact (IsNegFundDisc D)]
    {H : Subgroup (ClassGroup (NumberField.RingOfIntegers (ImagQuadField D)))}
    (hH : IsRank2Subgroup D H) : Nat.card H = 9 := by
  rcases hH.2 with ⟨e⟩
  rw [Nat.card_congr (e.toEquiv.trans Multiplicative.toAdd), Nat.card_eq_fintype_card,
    Fintype.card_prod, ZMod.card]

private lemma pow_mod_three_eq {G : Type*} [Monoid G] {x : G} (hx : x ^ 3 = 1) (n : ℕ) :
    x ^ (n % 3) = x ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 3]
  rw [_root_.pow_add, _root_.pow_mul, hx, _root_.one_pow, _root_.one_mul]

private lemma pow_zmod_add {G : Type*} [Monoid G] {x : G} (hx : x ^ 3 = 1) (i j : ZMod 3) :
    x ^ (i + j).val = x ^ i.val * x ^ j.val := by
  rw [ZMod.val_add, pow_mod_three_eq hx, _root_.pow_add]

/-- Equivalently, a subgroup `H ≤ Cl(K_{-D})` is a rank-2 3-torsion subgroup if and only if
`H ≤ Cl(K_{-D})[3]` and `Nat.card H = 9`. -/
theorem isRank2Subgroup_iff_natCard_eq_nine {D : ℕ} [Fact (IsNegFundDisc D)]
    {H : Subgroup (ClassGroup (NumberField.RingOfIntegers (ImagQuadField D)))} :
    IsRank2Subgroup D H ↔ H ≤ clTorsion D 3 ∧ Nat.card H = 9 := by
  classical
  refine ⟨fun hH => ⟨hH.1, hH.natCard_eq_nine⟩, fun ⟨hle, hcard⟩ => ⟨hle, ?_⟩⟩
  have hfin : _root_.Finite H :=
    inferInstanceAs
      (_root_.Finite {c : ClassGroup (NumberField.RingOfIntegers (ImagQuadField D)) // c ∈ H})
  let : Fintype H := Fintype.ofFinite H
  have hfc : Fintype.card H = 9 := by
    rw [← Nat.card_eq_fintype_card]
    exact hcard
  have hpow3 : ∀ x : H, x ^ 3 = 1 := fun x =>
    Subtype.ext (by simpa using mem_clTorsion_iff.mp (hle x.2))
  have ha_ex : ∃ a : H, a ≠ 1 := by
    by_contra h
    have hsub : (Finset.univ : Finset H) ⊆ {1} := fun x _ =>
      Finset.mem_singleton.mpr (Classical.byContradiction fun hx => h ⟨x, hx⟩)
    have hle' := Finset.card_le_card hsub
    rw [Finset.card_univ, Finset.card_singleton] at hle'
    omega
  rcases ha_ex with ⟨a, ha1⟩
  have hb_ex : ∃ b : H, b ∉ ({1, a, a ^ 2} : Finset H) := by
    by_contra h
    have hsub : (Finset.univ : Finset H) ⊆ {1, a, a ^ 2} := fun x _ =>
      Classical.byContradiction fun hx => h ⟨x, hx⟩
    have hle' := Finset.card_le_card hsub
    have h1 := Finset.card_insert_le (1 : H) {a, a ^ 2}
    have h2 := Finset.card_insert_le a {a ^ 2}
    have h3 := Finset.card_singleton (a ^ 2)
    rw [Finset.card_univ] at hle'
    omega
  rcases hb_ex with ⟨b, hb_not⟩
  have hb1 : b ≠ 1 := by
    rintro rfl
    exact hb_not (Finset.mem_insert_self 1 {a, a ^ 2})
  have hba : b ≠ a := by
    rintro rfl
    exact hb_not (Finset.mem_insert_of_mem (Finset.mem_insert_self b {b ^ 2}))
  have hba2 : b ≠ a ^ 2 := by
    rintro rfl
    exact hb_not (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self (a ^ 2))))
  have ha3 : a ^ 3 = 1 := hpow3 a
  have hb3 : b ^ 3 = 1 := hpow3 b
  let f : Multiplicative (ZMod 3 × ZMod 3) →* H :=
    { toFun := fun p => a ^ (Multiplicative.toAdd p).1.val * b ^ (Multiplicative.toAdd p).2.val
      map_one' := by
        change a ^ (0 : ZMod 3).val * b ^ (0 : ZMod 3).val = 1
        rw [ZMod.val_zero, _root_.pow_zero, _root_.pow_zero, _root_.one_mul]
      map_mul' := fun p q => by
        change a ^ ((Multiplicative.toAdd p).1 + (Multiplicative.toAdd q).1).val *
          b ^ ((Multiplicative.toAdd p).2 + (Multiplicative.toAdd q).2).val =
          (a ^ (Multiplicative.toAdd p).1.val * b ^ (Multiplicative.toAdd p).2.val) *
          (a ^ (Multiplicative.toAdd q).1.val * b ^ (Multiplicative.toAdd q).2.val)
        rw [pow_zmod_add ha3, pow_zmod_add hb3, _root_.mul_mul_mul_comm] }
  have hf_ker : ∀ p : Multiplicative (ZMod 3 × ZMod 3), f p = 1 → p = 1 := by
    intro p hp
    have hp' : a ^ (Multiplicative.toAdd p).1.val * b ^ (Multiplicative.toAdd p).2.val = 1 := hp
    have hi_lt : (Multiplicative.toAdd p).1.val < 3 := ZMod.val_lt _
    have hj_lt : (Multiplicative.toAdd p).2.val < 3 := ZMod.val_lt _
    have hij : (Multiplicative.toAdd p).1.val = 0 ∧ (Multiplicative.toAdd p).2.val = 0 := by
      have ha2 : a ^ 2 ≠ 1 := by
        intro h2
        apply ha1
        calc a = a ^ 2 * a := by rw [h2, _root_.one_mul]
          _ = a ^ 3 := by rw [← _root_.pow_succ]
          _ = 1 := ha3
      rcases (by omega : (Multiplicative.toAdd p).2.val = 0 ∨
          (Multiplicative.toAdd p).2.val = 1 ∨ (Multiplicative.toAdd p).2.val = 2) with
        hj0 | hj1 | hj2
      · rw [hj0, _root_.pow_zero, _root_.mul_one] at hp'
        rcases (by omega : (Multiplicative.toAdd p).1.val = 0 ∨
            (Multiplicative.toAdd p).1.val = 1 ∨ (Multiplicative.toAdd p).1.val = 2) with
          hi0 | hi1 | hi2
        · exact ⟨hi0, hj0⟩
        · rw [hi1, _root_.pow_one] at hp'
          exact absurd hp' ha1
        · rw [hi2] at hp'
          exact absurd hp' ha2
      · rw [hj1, _root_.pow_one] at hp'
        rcases (by omega : (Multiplicative.toAdd p).1.val = 0 ∨
            (Multiplicative.toAdd p).1.val = 1 ∨ (Multiplicative.toAdd p).1.val = 2) with
          hi0 | hi1 | hi2
        · rw [hi0, _root_.pow_zero, _root_.one_mul] at hp'
          exact absurd hp' hb1
        · rw [hi1, _root_.pow_one] at hp'
          exfalso
          apply hba2
          calc b = 1 * b := (_root_.one_mul b).symm
            _ = a ^ 3 * b := by rw [ha3]
            _ = a ^ 2 * (a * b) := by rw [_root_.pow_succ, _root_.mul_assoc]
            _ = a ^ 2 := by rw [hp', _root_.mul_one]
        · rw [hi2] at hp'
          exfalso
          apply hba
          calc b = 1 * b := (_root_.one_mul b).symm
            _ = a ^ 3 * b := by rw [ha3]
            _ = a * (a ^ 2 * b) := by rw [_root_.pow_succ', _root_.mul_assoc]
            _ = a := by rw [hp', _root_.mul_one]
      · rw [hj2] at hp'
        have hbeq : b = a ^ (Multiplicative.toAdd p).1.val := by
          calc b = 1 * b := (_root_.one_mul b).symm
            _ = (a ^ (Multiplicative.toAdd p).1.val * b ^ 2) * b := by rw [hp']
            _ = a ^ (Multiplicative.toAdd p).1.val * (b ^ 2 * b) := _root_.mul_assoc _ _ _
            _ = a ^ (Multiplicative.toAdd p).1.val * b ^ 3 := by rw [← _root_.pow_succ]
            _ = a ^ (Multiplicative.toAdd p).1.val := by rw [hb3, _root_.mul_one]
        rcases (by omega : (Multiplicative.toAdd p).1.val = 0 ∨
            (Multiplicative.toAdd p).1.val = 1 ∨ (Multiplicative.toAdd p).1.val = 2) with
          hi0 | hi1 | hi2
        · rw [hi0, _root_.pow_zero] at hbeq
          exact absurd hbeq hb1
        · rw [hi1, _root_.pow_one] at hbeq
          exact absurd hbeq hba
        · rw [hi2] at hbeq
          exact absurd hbeq hba2
    apply Multiplicative.toAdd.injective
    change Multiplicative.toAdd p = (0, 0)
    exact Prod.ext ((ZMod.val_eq_zero _).mp hij.1) ((ZMod.val_eq_zero _).mp hij.2)
  have hf_inj : Function.Injective f := by
    intro p q hpq
    have h1 : f (p * q⁻¹) = 1 := by
      rw [_root_.map_mul, _root_.map_inv, hpq, _root_.mul_inv_cancel]
    exact _root_.mul_inv_eq_one.mp (hf_ker _ h1)
  let : Fintype (Multiplicative (ZMod 3 × ZMod 3)) :=
    Fintype.ofEquiv (ZMod 3 × ZMod 3) Multiplicative.ofAdd
  have hf_bij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hf_inj, ?_⟩
    rw [Fintype.card_congr Multiplicative.toAdd, Fintype.card_prod, ZMod.card, hfc]
  exact ⟨(MulEquiv.ofBijective f hf_bij).symm⟩

/-- A rank-2 3-torsion pair `(D, H)`, consisting of a natural number `D > 4` such that `-D` is a
negative fundamental discriminant together with a rank-2 3-torsion subgroup `H ≤ Cl(K_{-D})[3]`. -/
structure Rank2Pair where
  /-- The natural number `D` defining the negative fundamental discriminant `-D`. -/
  D : ℕ
  /-- The condition `D > 4`. -/
  hD_gt : 4 < D
  /-- Fact instance witnessing that `-D` is a negative fundamental discriminant. -/
  [hD_fact : Fact (IsNegFundDisc D)]
  /-- The rank-2 3-torsion subgroup `H ≤ Cl(K_{-D})[3]`. -/
  H : Subgroup (ClassGroup (NumberField.RingOfIntegers (ImagQuadField D)))
  /-- Proof that `H` is a rank-2 3-torsion subgroup of `Cl(K_{-D})`. -/
  hH : IsRank2Subgroup D H

attribute [instance] Rank2Pair.hD_fact

/-- For a rank-2 3-torsion pair `p`, `-p.D` is a negative fundamental discriminant. -/
theorem Rank2Pair.hD (p : Rank2Pair) : IsNegFundDisc p.D :=
  p.hD_fact.out

/-- For a rank-2 3-torsion pair `p`, the subgroup `p.H` is contained in `Cl(K_{-p.D})[3]`. -/
theorem Rank2Pair.le_clTorsion (p : Rank2Pair) : p.H ≤ clTorsion p.D 3 :=
  p.hH.1

/-- For a rank-2 3-torsion pair `p`, every element of `p.H` satisfies `c ^ 3 = 1`. -/
theorem Rank2Pair.pow_three_eq_one (p : Rank2Pair)
    {c : ClassGroup (NumberField.RingOfIntegers (ImagQuadField p.D))} (hc : c ∈ p.H) :
    c ^ 3 = 1 :=
  p.hH.pow_three_eq_one hc

/-- For a rank-2 3-torsion pair `p`, the subgroup `p.H` has cardinality `9`. -/
theorem Rank2Pair.natCard_eq_nine (p : Rank2Pair) : Nat.card p.H = 9 :=
  p.hH.natCard_eq_nine

/-- Extensionality for `Rank2Pair`: two rank-2 3-torsion pairs are equal if they have the same
discriminant parameter `D` and heterogeneously equal subgroups `H`. -/
@[ext]
theorem Rank2Pair.ext {p₁ p₂ : Rank2Pair} (hD : p₁.D = p₂.D) (hH : HEq p₁.H p₂.H) :
    p₁ = p₂ := by
  cases p₁
  cases p₂
  dsimp only at hD hH
  subst hD
  have hHeq := eq_of_heq hH
  subst hHeq
  rfl

/-- Two `Rank2Pair` values with the same discriminant parameter `D` are equal if and only if their
subgroups are equal. -/
theorem Rank2Pair.mk_eq_mk_iff {D : ℕ} [Fact (IsNegFundDisc D)]
    {hgt₁ hgt₂ : 4 < D}
    {H₁ H₂ : Subgroup (ClassGroup (NumberField.RingOfIntegers (ImagQuadField D)))}
    {hH₁ : IsRank2Subgroup D H₁} {hH₂ : IsRank2Subgroup D H₂} :
    Rank2Pair.mk D hgt₁ H₁ hH₁ = Rank2Pair.mk D hgt₂ H₂ hH₂ ↔ H₁ = H₂ :=
  ⟨fun h => eq_of_heq (Rank2Pair.ext_iff.mp h).2, fun h => by subst h; rfl⟩

end Cl3SecondMoment
end
