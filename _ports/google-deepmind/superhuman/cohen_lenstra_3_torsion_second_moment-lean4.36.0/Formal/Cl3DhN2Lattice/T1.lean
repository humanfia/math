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
import Formal.Cl3DhN2Lattice.L_dyadic_sum
import Formal.Cl3DhN2Lattice.L_count_fund_disc
import Formal.Cl3DhN2Lattice.D_Dp
import Formal.Cl3DhN2Lattice.D_W_Sfund
import Formal.Cl3DhN2Lattice.D_eisenstein
import Formal.Cl3DhN2Lattice.D_eta_up
import Formal.Cl3DhN2Lattice.D_local_Ip
import Formal.Cl3DhN2Lattice.D_local_U
import Formal.Cl3DhN2Lattice.D_local_quad
import Formal.Cl3DhN2Lattice.D_mobius_R
import Formal.Cl3DhN2Lattice.D_mollifier
import Formal.Cl3DhN2Lattice.D_padic_meas
import Formal.Cl3DhN2Lattice.D_psi
import Formal.Cl3DhN2Lattice.D_quad_order
import Formal.Cl3DhN2Lattice.D_reduced_form
import Formal.Cl3DhN2Lattice.D_rescaled
import Formal.Cl3DhN2Lattice.D_sieve
import Formal.Cl3DhN2Lattice.D_syzygy
import Formal.Cl3DhN2Lattice.D_valid

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

open Classical in
private lemma FMinus_subset_of_le {X Y : ℝ} (hXY : X ≤ Y) : FMinus X ⊆ FMinus Y := by
  have hrew : ∀ Z : ℝ, FMinus Z =
      ((Finset.Icc 1 ⌊Z⌋₊).filter IsNegFundDisc).image (fun D : ℕ => -(D : ℤ)) := by
    intro Z
    ext z
    simp [FMinus, bind, pure]
  rw [hrew X, hrew Y]
  exact Finset.image_subset_image
    (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (Nat.floor_mono hXY)))

theorem davenport_heilbronn_main :
    ∃ C₁ C₂ C₃ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧
      (∀ X : ℝ, 2 ≤ X →
        |(∑ d ∈ FMinus X, ((Nat.card (cl3Subgroup d.natAbs) : ℝ) - 1)) -
          (3 / Real.pi ^ 2) * X| ≤
          C₁ * X ^ (1 - 1 / 1600 : ℝ) * Real.log X) ∧
      (∀ X : ℝ, 2 ≤ X →
        |(N3Tot X : ℝ) - (3 / (2 * Real.pi ^ 2)) * X| ≤
          C₂ * X ^ (1 - 1 / 1600 : ℝ) * Real.log X) ∧
      (∀ X : ℝ, 3 ≤ X →
        |(1 / ((FMinus X).card : ℝ)) *
          (∑ d ∈ FMinus X, (Nat.card (cl3Subgroup d.natAbs) : ℝ)) - 2| ≤
          C₃ * X ^ (-(1 / 1600 : ℝ)) * Real.log X) ∧
      Filter.Tendsto
        (fun X : ℝ =>
          (1 / ((FMinus X).card : ℝ)) *
            (∑ d ∈ FMinus X, (Nat.card (cl3Subgroup d.natAbs) : ℝ)))
        Filter.atTop (nhds (2 : ℝ)) := by
  obtain ⟨C, hC_pos, hC⟩ := sum_three_torsion_asymp
  obtain ⟨_, hcard_asymp, hcard_pos⟩ := card_FMinus_asymp
  let X₂ : ℝ := (3 * Real.pi ^ 2) ^ 2
  let M₂ : ℝ := (∑ d ∈ FMinus X₂, (Nat.card (cl3Subgroup d.natAbs) : ℝ)) + 2
  let C₃ : ℝ := max ((Real.pi ^ 2 / 2) * (C + 3 / Real.log 3))
    (M₂ / (X₂ ^ (-(1 / 1600 : ℝ)) * Real.log 3))
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hX₂_pos : 0 < X₂ := by positivity
  have hA_pos : 0 < (Real.pi ^ 2 / 2) * (C + 3 / Real.log 3) := by positivity
  have hC₃_pos : 0 < C₃ := lt_of_lt_of_le hA_pos (le_max_left _ _)
  have hpart3 : ∀ X : ℝ, 3 ≤ X →
      |(1 / ((FMinus X).card : ℝ)) *
        (∑ d ∈ FMinus X, (Nat.card (cl3Subgroup d.natAbs) : ℝ)) - 2| ≤
        C₃ * X ^ (-(1 / 1600 : ℝ)) * Real.log X := by
    intro X hX
    have hX_pos : 0 < X := by linarith
    have hX_ge_one : 1 ≤ X := by linarith
    have hX_ge_two : 2 ≤ X := by linarith
    have hlog3_le : Real.log 3 ≤ Real.log X := Real.log_le_log (by norm_num) hX
    have hlogX_pos : 0 < Real.log X := lt_of_lt_of_le hlog3_pos hlog3_le
    have hcard_ge_one : (1 : ℝ) ≤ ((FMinus X).card : ℝ) := by
      exact_mod_cast hcard_pos X hX
    have hcard_gt_zero : (0 : ℝ) < ((FMinus X).card : ℝ) := by linarith
    by_cases hX2 : X₂ ≤ X
    · have hsqrt : 3 * Real.pi ^ 2 ≤ Real.sqrt X := by
        rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 3 * Real.pi ^ 2 by positivity)]
        exact Real.sqrt_le_sqrt hX2
      have h3sqrt : 3 * Real.sqrt X ≤ (1 / Real.pi ^ 2) * X := by
        have hmul : 3 * Real.pi ^ 2 * Real.sqrt X ≤ Real.sqrt X * Real.sqrt X :=
          mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg X)
        rw [Real.mul_self_sqrt hX_pos.le] at hmul
        rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
        linarith
      have hcard_lb : (2 / Real.pi ^ 2) * X ≤ ((FMinus X).card : ℝ) := by
        have h1 : (3 / Real.pi ^ 2) * X - ((FMinus X).card : ℝ) ≤ 3 * Real.sqrt X :=
          (abs_sub_le_iff.mp (hcard_asymp X hX_ge_one)).2
        have h2 : (3 / Real.pi ^ 2) * X - (1 / Real.pi ^ 2) * X = (2 / Real.pi ^ 2) * X := by
          ring
        linarith
      have hsum_sub :
          (∑ d ∈ FMinus X, ((Nat.card (cl3Subgroup d.natAbs) : ℝ) - 1)) =
            (∑ d ∈ FMinus X, (Nat.card (cl3Subgroup d.natAbs) : ℝ)) - ((FMinus X).card : ℝ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hid :
          (1 / ((FMinus X).card : ℝ)) *
              (∑ d ∈ FMinus X, (Nat.card (cl3Subgroup d.natAbs) : ℝ)) - 2 =
            (1 / ((FMinus X).card : ℝ)) *
              (((∑ d ∈ FMinus X, ((Nat.card (cl3Subgroup d.natAbs) : ℝ) - 1)) -
                  (3 / Real.pi ^ 2) * X) -
                (((FMinus X).card : ℝ) - (3 / Real.pi ^ 2) * X)) := by
        rw [hsum_sub]
        have hne : ((FMinus X).card : ℝ) ≠ 0 := hcard_gt_zero.ne'
        field_simp [hne]
        ring
      have hinv_le : 1 / ((FMinus X).card : ℝ) ≤ Real.pi ^ 2 / (2 * X) := by
        have h := one_div_le_one_div_of_le (show (0 : ℝ) < (2 / Real.pi ^ 2) * X by positivity)
          hcard_lb
        calc
          1 / ((FMinus X).card : ℝ) ≤ 1 / ((2 / Real.pi ^ 2) * X) := h
          _ = Real.pi ^ 2 / (2 * X) := by field_simp [hpi_pos.ne', hX_pos.ne']
      have hnum_le :
          |((∑ d ∈ FMinus X, ((Nat.card (cl3Subgroup d.natAbs) : ℝ) - 1)) -
              (3 / Real.pi ^ 2) * X) -
            (((FMinus X).card : ℝ) - (3 / Real.pi ^ 2) * X)| ≤
            C * X ^ (1 - 1 / 1600 : ℝ) * Real.log X + 3 * Real.sqrt X :=
        (abs_sub _ _).trans (add_le_add (hC X hX_ge_two).1 (hcard_asymp X hX_ge_one))
      have hrpow1 : X ^ (1 - 1 / 1600 : ℝ) = X * X ^ (-(1 / 1600 : ℝ)) := by
        have heq : (1 - 1 / 1600 : ℝ) = (1 : ℝ) + -(1 / 1600 : ℝ) := by ring
        rw [heq, Real.rpow_add hX_pos, Real.rpow_one]
      have hsqrt_le_rpow : Real.sqrt X ≤ X ^ (1 - 1 / 1600 : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hX_ge_one (by norm_num)
      have h3_le : (3 : ℝ) ≤ (3 / Real.log 3) * Real.log X := by
        have h := mul_le_mul_of_nonneg_left hlog3_le (show (0 : ℝ) ≤ 3 / Real.log 3 by positivity)
        rwa [div_mul_cancel₀ _ hlog3_pos.ne'] at h
      have h3sqrt_le :
          3 * Real.sqrt X ≤ (3 / Real.log 3) * X ^ (1 - 1 / 1600 : ℝ) * Real.log X := by
        calc
          3 * Real.sqrt X ≤ ((3 / Real.log 3) * Real.log X) * X ^ (1 - 1 / 1600 : ℝ) :=
            mul_le_mul h3_le hsqrt_le_rpow (Real.sqrt_nonneg X) (by positivity)
          _ = (3 / Real.log 3) * X ^ (1 - 1 / 1600 : ℝ) * Real.log X := by ring
      have hcomb :
          C * X ^ (1 - 1 / 1600 : ℝ) * Real.log X + 3 * Real.sqrt X ≤
            X * ((C + 3 / Real.log 3) * X ^ (-(1 / 1600 : ℝ)) * Real.log X) := by
        calc
          C * X ^ (1 - 1 / 1600 : ℝ) * Real.log X + 3 * Real.sqrt X
              ≤ C * X ^ (1 - 1 / 1600 : ℝ) * Real.log X +
                  (3 / Real.log 3) * X ^ (1 - 1 / 1600 : ℝ) * Real.log X := by linarith
          _ = (C + 3 / Real.log 3) * X ^ (1 - 1 / 1600 : ℝ) * Real.log X := by ring
          _ = X * ((C + 3 / Real.log 3) * X ^ (-(1 / 1600 : ℝ)) * Real.log X) := by
            rw [hrpow1]; ring
      calc
        |(1 / ((FMinus X).card : ℝ)) *
            (∑ d ∈ FMinus X, (Nat.card (cl3Subgroup d.natAbs) : ℝ)) - 2|
            = |(1 / ((FMinus X).card : ℝ)) *
                (((∑ d ∈ FMinus X, ((Nat.card (cl3Subgroup d.natAbs) : ℝ) - 1)) -
                    (3 / Real.pi ^ 2) * X) -
                  (((FMinus X).card : ℝ) - (3 / Real.pi ^ 2) * X))| := by rw [hid]
        _ = (1 / ((FMinus X).card : ℝ)) *
              |((∑ d ∈ FMinus X, ((Nat.card (cl3Subgroup d.natAbs) : ℝ) - 1)) -
                  (3 / Real.pi ^ 2) * X) -
                (((FMinus X).card : ℝ) - (3 / Real.pi ^ 2) * X)| := by
              rw [abs_mul, abs_of_pos (by positivity)]
        _ ≤ (Real.pi ^ 2 / (2 * X)) *
              (C * X ^ (1 - 1 / 1600 : ℝ) * Real.log X + 3 * Real.sqrt X) :=
              mul_le_mul hinv_le hnum_le (abs_nonneg _) (by positivity)
        _ ≤ (Real.pi ^ 2 / (2 * X)) *
              (X * ((C + 3 / Real.log 3) * X ^ (-(1 / 1600 : ℝ)) * Real.log X)) :=
              mul_le_mul_of_nonneg_left hcomb (by positivity)
        _ = ((Real.pi ^ 2 / 2) * (C + 3 / Real.log 3)) *
              X ^ (-(1 / 1600 : ℝ)) * Real.log X := by
              field_simp [hX_pos.ne']
        _ ≤ C₃ * X ^ (-(1 / 1600 : ℝ)) * Real.log X := by
              simpa [mul_assoc] using
                mul_le_mul_of_nonneg_right
                  (show (Real.pi ^ 2 / 2) * (C + 3 / Real.log 3) ≤ C₃ from le_max_left _ _)
                  (show 0 ≤ X ^ (-(1 / 1600 : ℝ)) * Real.log X by positivity)
    · have hX_le : X ≤ X₂ := le_of_not_ge hX2
      have hsum_nn : 0 ≤ ∑ d ∈ FMinus X, (Nat.card (cl3Subgroup d.natAbs) : ℝ) :=
        Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
      have hsum_le :
          (∑ d ∈ FMinus X, (Nat.card (cl3Subgroup d.natAbs) : ℝ)) ≤
            ∑ d ∈ FMinus X₂, (Nat.card (cl3Subgroup d.natAbs) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (FMinus_subset_of_le hX_le)
          (fun _ _ _ => Nat.cast_nonneg _)
      have hinv_le_one : 1 / ((FMinus X).card : ℝ) ≤ 1 :=
        (div_le_one hcard_gt_zero).mpr hcard_ge_one
      have hterm_nn :
          0 ≤ (1 / ((FMinus X).card : ℝ)) *
            (∑ d ∈ FMinus X, (Nat.card (cl3Subgroup d.natAbs) : ℝ)) :=
        mul_nonneg (by positivity) hsum_nn
      have hterm_le :
          (1 / ((FMinus X).card : ℝ)) *
              (∑ d ∈ FMinus X, (Nat.card (cl3Subgroup d.natAbs) : ℝ)) ≤
            ∑ d ∈ FMinus X, (Nat.card (cl3Subgroup d.natAbs) : ℝ) := by
        simpa using mul_le_mul_of_nonneg_right hinv_le_one hsum_nn
      have hlhs_le_M₂ :
          |(1 / ((FMinus X).card : ℝ)) *
            (∑ d ∈ FMinus X, (Nat.card (cl3Subgroup d.natAbs) : ℝ)) - 2| ≤ M₂ := by
        have h1 :
            |(1 / ((FMinus X).card : ℝ)) *
              (∑ d ∈ FMinus X, (Nat.card (cl3Subgroup d.natAbs) : ℝ)) - 2| ≤
            |(1 / ((FMinus X).card : ℝ)) *
              (∑ d ∈ FMinus X, (Nat.card (cl3Subgroup d.natAbs) : ℝ))| + |(2 : ℝ)| :=
          abs_sub _ _
        rw [abs_of_nonneg hterm_nn, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
        change _ ≤ (∑ d ∈ FMinus X₂, (Nat.card (cl3Subgroup d.natAbs) : ℝ)) + 2
        linarith
      have hden_pos : 0 < X₂ ^ (-(1 / 1600 : ℝ)) * Real.log 3 := by positivity
      have hrpow_le : X₂ ^ (-(1 / 1600 : ℝ)) ≤ X ^ (-(1 / 1600 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hX_pos hX_le (by norm_num)
      have hden_le : X₂ ^ (-(1 / 1600 : ℝ)) * Real.log 3 ≤ X ^ (-(1 / 1600 : ℝ)) * Real.log X :=
        mul_le_mul hrpow_le hlog3_le hlog3_pos.le (by positivity)
      have hC₃_ge : M₂ / (X₂ ^ (-(1 / 1600 : ℝ)) * Real.log 3) ≤ C₃ := le_max_right _ _
      calc
        |(1 / ((FMinus X).card : ℝ)) *
            (∑ d ∈ FMinus X, (Nat.card (cl3Subgroup d.natAbs) : ℝ)) - 2|
            ≤ M₂ := hlhs_le_M₂
        _ = (M₂ / (X₂ ^ (-(1 / 1600 : ℝ)) * Real.log 3)) *
              (X₂ ^ (-(1 / 1600 : ℝ)) * Real.log 3) := (div_mul_cancel₀ M₂ hden_pos.ne').symm
        _ ≤ C₃ * (X₂ ^ (-(1 / 1600 : ℝ)) * Real.log 3) :=
              mul_le_mul_of_nonneg_right hC₃_ge hden_pos.le
        _ ≤ C₃ * (X ^ (-(1 / 1600 : ℝ)) * Real.log X) :=
              mul_le_mul_of_nonneg_left hden_le hC₃_pos.le
        _ = C₃ * X ^ (-(1 / 1600 : ℝ)) * Real.log X := by ring
  refine ⟨C, C / 2, C₃, hC_pos, by linarith, hC₃_pos,
    fun X hX => (hC X hX).1, fun X hX => (hC X hX).2, hpart3, ?_⟩
  have hlog_div :
      Filter.Tendsto (fun X : ℝ => Real.log X / X ^ (1 / 1600 : ℝ))
        Filter.atTop (nhds (0 : ℝ)) :=
    (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 1600 by norm_num)).tendsto_div_nhds_zero
  have hscaled :
      Filter.Tendsto (fun X : ℝ => C₃ * (Real.log X / X ^ (1 / 1600 : ℝ)))
        Filter.atTop (nhds (0 : ℝ)) := by
    simpa using hlog_div.const_mul C₃
  have herr_tendsto :
      Filter.Tendsto (fun X : ℝ => C₃ * X ^ (-(1 / 1600 : ℝ)) * Real.log X)
        Filter.atTop (nhds (0 : ℝ)) := by
    refine hscaled.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with X hX
    rw [Real.rpow_neg hX, div_eq_mul_inv]
    ring
  have hsub_zero :
      Filter.Tendsto
        (fun X : ℝ =>
          (1 / ((FMinus X).card : ℝ)) *
            (∑ d ∈ FMinus X, (Nat.card (cl3Subgroup d.natAbs) : ℝ)) - 2)
        Filter.atTop (nhds (0 : ℝ)) := by
    refine squeeze_zero_norm' ?_ herr_tendsto
    filter_upwards [Filter.eventually_ge_atTop (3 : ℝ)] with X hX
    rw [Real.norm_eq_abs]
    exact hpart3 X hX
  simpa [sub_add_cancel, zero_add] using hsub_zero.add_const (2 : ℝ)

end Cl3DhN2Lattice
end
