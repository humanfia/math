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
import Formal.Cl3DhN2Lattice.L_N3_tot_eq
import Formal.Cl3DhN2Lattice.L_apriori_dyadic
import Formal.Cl3DhN2Lattice.D_Dp
import Formal.Cl3DhN2Lattice.D_W_Sfund
import Formal.Cl3DhN2Lattice.D_eisenstein
import Formal.Cl3DhN2Lattice.D_eta_up
import Formal.Cl3DhN2Lattice.D_local_Ip
import Formal.Cl3DhN2Lattice.D_local_U
import Formal.Cl3DhN2Lattice.D_local_quad
import Formal.Cl3DhN2Lattice.D_padic_meas
import Formal.Cl3DhN2Lattice.D_psi
import Formal.Cl3DhN2Lattice.D_quad_order
import Formal.Cl3DhN2Lattice.D_reduced_form
import Formal.Cl3DhN2Lattice.D_rescaled
import Formal.Cl3DhN2Lattice.D_syzygy
import Formal.Cl3DhN2Lattice.D_valid

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

theorem apriori_linear_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y →
      ∑ d ∈ FMinus Y, (Nat.card (cl3Subgroup d.natAbs) : ℝ) ≤ C * Y := by
  obtain ⟨Y₀, C₂, hY₀, hC₂, hdyadic⟩ := apriori_dyadic_bound
  let f : ℤ → ℝ := fun d => (Nat.card (cl3Subgroup d.natAbs) : ℝ) - 1
  have hmem_FMinus : ∀ {X : ℝ} {d : ℤ}, d ∈ FMinus X ↔
      ∃ D : ℕ, 1 ≤ D ∧ D ≤ ⌊X⌋₊ ∧ IsNegFundDisc D ∧ -(D : ℤ) = d := by
    intro X d
    simp [FMinus] <;> aesop
  have hF_mono : ∀ {X₁ X₂ : ℝ}, X₁ ≤ X₂ → FMinus X₁ ⊆ FMinus X₂ := by
    intro X₁ X₂ hle d hd
    obtain ⟨D, h1, h2, hfund, rfl⟩ := hmem_FMinus.mp hd
    exact hmem_FMinus.mpr ⟨D, h1, h2.trans (Nat.floor_mono hle), hfund, rfl⟩
  have hf_nonneg : ∀ {X : ℝ} {d : ℤ}, d ∈ FMinus X → 0 ≤ f d := by
    intro X d hd
    obtain ⟨D, _, _, hfund, rfl⟩ := hmem_FMinus.mp hd
    have h1 : 1 ≤ Nat.card (cl3Subgroup D) := (N3Tot_eq_half_sum.1 D hfund).2.2
    have hnat : (-(D : ℤ)).natAbs = D := by simp
    change 0 ≤ (Nat.card (cl3Subgroup (-(D : ℤ)).natAbs) : ℝ) - 1
    rw [hnat]
    have h1r : (1 : ℝ) ≤ (Nat.card (cl3Subgroup D) : ℝ) := by exact_mod_cast h1
    linarith
  have hS_mono : ∀ {X₁ X₂ : ℝ}, X₁ ≤ X₂ →
      ∑ d ∈ FMinus X₁, f d ≤ ∑ d ∈ FMinus X₂, f d := fun hle =>
    Finset.sum_le_sum_of_subset_of_nonneg (hF_mono hle) (fun d hd _ => hf_nonneg hd)
  let C₃ : ℝ := ∑ d ∈ FMinus Y₀, f d
  have hC₃ : 0 ≤ C₃ := Finset.sum_nonneg (fun d hd => hf_nonneg hd)
  have hS_bound : ∀ n : ℕ, ∀ Y : ℝ, 0 ≤ Y → Y < (2 : ℝ) ^ n * Y₀ →
      ∑ d ∈ FMinus Y, f d ≤ C₃ + 2 * C₂ * Y := by
    intro n
    induction n with
    | zero =>
      intro Y hY hlt
      simp only [pow_zero, one_mul] at hlt
      have hle : ∑ d ∈ FMinus Y, f d ≤ C₃ := hS_mono hlt.le
      nlinarith
    | succ n ih =>
      intro Y hY hlt
      by_cases hcase : Y < Y₀
      · have hle : ∑ d ∈ FMinus Y, f d ≤ C₃ := hS_mono hcase.le
        nlinarith
      · have hge : Y₀ ≤ Y := le_of_not_gt hcase
        have hlt_half : Y / 2 < (2 : ℝ) ^ n * Y₀ := by
          rw [pow_succ', mul_assoc] at hlt
          linarith
        have hih : ∑ d ∈ FMinus (Y / 2), f d ≤ C₃ + 2 * C₂ * (Y / 2) :=
          ih (Y / 2) (by linarith) hlt_half
        have hsub : FMinus (Y / 2) ⊆ FMinus Y := hF_mono (by linarith)
        have hsplit :
            (∑ d ∈ FMinus Y \ FMinus (Y / 2), f d) + ∑ d ∈ FMinus (Y / 2), f d =
              ∑ d ∈ FMinus Y, f d :=
          Finset.sum_sdiff hsub
        have hdy : ∑ d ∈ FMinus Y \ FMinus (Y / 2), f d ≤ C₂ * Y := hdyadic Y hge
        have h2 : 2 * C₂ * (Y / 2) = C₂ * Y := by ring
        linarith
  refine ⟨C₃ + 2 * C₂ + 1, by linarith, ?_⟩
  intro Y hY
  obtain ⟨n, hn⟩ := exists_nat_gt Y
  have hpow : (n : ℝ) < (2 : ℝ) ^ n := by
    exact_mod_cast (Nat.lt_two_pow_self : n < 2 ^ n)
  have hYlt : Y < (2 : ℝ) ^ n * Y₀ := by
    have hpow_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
    nlinarith
  have hSY : ∑ d ∈ FMinus Y, f d ≤ C₃ + 2 * C₂ * Y :=
    hS_bound n Y (by linarith) hYlt
  have hsum_eq :
      ∑ d ∈ FMinus Y, f d =
        (∑ d ∈ FMinus Y, (Nat.card (cl3Subgroup d.natAbs) : ℝ)) - ((FMinus Y).card : ℝ) := by
    simp [f, Finset.sum_sub_distrib]
  have hcard_nat : (FMinus Y).card ≤ ⌊Y⌋₊ := by
    have hsub : FMinus Y ⊆ (Finset.Icc 1 ⌊Y⌋₊).image (fun D : ℕ => -(D : ℤ)) := by
      intro d hd
      obtain ⟨D, h1, h2, _, rfl⟩ := hmem_FMinus.mp hd
      exact Finset.mem_image.mpr ⟨D, Finset.mem_Icc.mpr ⟨h1, h2⟩, rfl⟩
    calc (FMinus Y).card
        ≤ ((Finset.Icc 1 ⌊Y⌋₊).image (fun D : ℕ => -(D : ℤ))).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.Icc 1 ⌊Y⌋₊).card := Finset.card_image_le
      _ = ⌊Y⌋₊ := by simp
  have hcard : ((FMinus Y).card : ℝ) ≤ Y :=
    le_trans (Nat.cast_le.mpr hcard_nat) (Nat.floor_le (by linarith))
  nlinarith

end Cl3DhN2Lattice
end
