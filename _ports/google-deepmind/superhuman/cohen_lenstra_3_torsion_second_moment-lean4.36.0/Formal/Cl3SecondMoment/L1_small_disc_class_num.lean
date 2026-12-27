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
import Formal.Cl3SecondMoment.D_neg_fund_disc_finset
import Formal.Cl3SecondMoment.D_imag_quad
import Formal.Cl3SecondMoment.D_cl_torsion
import Formal.Cl3SecondMoment.D_ideal_prim_conj
import Formal.Cl3SecondMoment.D_minkowski_red_ideal
import Formal.Cl3SecondMoment.L1_minkowski_red_exists

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma classGroup_eq_one_of_le_four {D : ℕ} [Fact (IsNegFundDisc D)] (hD : D ≤ 4)
    (c : ClassGroup (NumberField.RingOfIntegers (ImagQuadField D))) : c = 1 := by
  rcases exists_minkowski_reduced_ideal c with
    ⟨a, ha₀, y, b, c', ω, hc, _, _, _, hy1, hdisc, hbl, hbu, hyc, _, _, ha_set, _⟩
  have hD_int : (D : ℤ) ≤ 4 := by omega
  have hb2 : b ^ 2 ≤ y ^ 2 := by nlinarith
  have hyc' : y ^ 2 ≤ y * c' := by nlinarith
  have h3y2 : 3 * y ^ 2 ≤ (D : ℤ) := by nlinarith
  have hy_eq : y = 1 := by
    by_contra hy_ne
    have hy2 : 2 ≤ y := by omega
    nlinarith
  have h1_mem : (1 : NumberField.RingOfIntegers (ImagQuadField D)) ∈ a := by
    change (1 : NumberField.RingOfIntegers (ImagQuadField D)) ∈
      (a : Set (NumberField.RingOfIntegers (ImagQuadField D)))
    rw [ha_set]
    refine ⟨1, 0, ?_⟩
    simp [hy_eq]
  have ha_top : a = ⊤ :=
    le_antisymm le_top fun x _ => by simpa using a.mul_mem_left x h1_mem
  have ha_one :
      (⟨a, ha₀⟩ :
        nonZeroDivisors (Ideal (NumberField.RingOfIntegers (ImagQuadField D)))) = 1 := by
    ext
    simp [ha_top, Ideal.one_eq_top]
  rw [← hc, ha_one, map_one]

theorem clTorsionCard_three_four :
    (∀ D ∈ ({3, 4} : Finset ℕ),
      IsNegFundDisc D ∧
        (∀ [Fact (IsNegFundDisc D)],
          Nat.card (ClassGroup (NumberField.RingOfIntegers (ImagQuadField D))) = 1) ∧
        clTorsionCard D 3 = 1) ∧
    (∀ X : ℝ, X < 5 → negFundDiscFinset X ⊆ ({3, 4} : Finset ℕ)) := by
  constructor
  · intro D hDmem
    have hD34 : D = 3 ∨ D = 4 := by
      simpa using hDmem
    have hDfund : IsNegFundDisc D := by
      rcases hD34 with rfl | rfl
      · exact ⟨by omega, Or.inl ⟨Nat.prime_three.squarefree, by omega⟩⟩
      · exact ⟨by omega, Or.inr ⟨dvd_refl 4, by norm_num, Or.inl (by omega)⟩⟩
    have hDle4 : D ≤ 4 := by omega
    refine ⟨hDfund, ?_, ?_⟩
    · intro _
      have : Unique (ClassGroup (NumberField.RingOfIntegers (ImagQuadField D))) :=
        { default := 1
          uniq := classGroup_eq_one_of_le_four hDle4 }
      exact Nat.card_unique
    · have : Fact (IsNegFundDisc D) := ⟨hDfund⟩
      have : Unique (clTorsion D 3) :=
        { default := 1
          uniq := fun x => Subtype.ext (classGroup_eq_one_of_le_four hDle4 x.1) }
      rw [clTorsionCard_eq_natCard D 3]
      exact Nat.card_unique
  · intro X hX D hD
    simp only [negFundDiscFinset, Finset.mem_filter, Finset.mem_Icc] at hD
    rcases hD with ⟨⟨hD1, hDfloor⟩, hDfund⟩
    have hDle4 : D ≤ 4 := by
      by_cases hX0 : 0 ≤ X
      · have hlt : ⌊X⌋₊ < 5 := (Nat.floor_lt hX0).2 (by push_cast; linarith)
        omega
      · have hfl : ⌊X⌋₊ = 0 := Nat.floor_of_nonpos (le_of_not_ge hX0)
        omega
    have hcases : D = 1 ∨ D = 2 ∨ D = 3 ∨ D = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exfalso
      rcases hDfund with ⟨_, ⟨_, hmod⟩ | ⟨hdvd, _⟩⟩ <;> omega
    · exfalso
      rcases hDfund with ⟨_, ⟨_, hmod⟩ | ⟨hdvd, _⟩⟩ <;> omega
    · simp
    · simp

end Cl3SecondMoment
end
