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
import Formal.Cl3DhN2Lattice.D_sieve
import Formal.Cl3DhN2Lattice.L_N3_tot_eq
import Formal.Cl3DhN2Lattice.P_apriori
import Formal.Cl3DhN2Lattice.L_dyadic_asymp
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
import Formal.Cl3DhN2Lattice.D_syzygy
import Formal.Cl3DhN2Lattice.D_valid

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma mem_FMinus {X : ℝ} {d : ℤ} :
    d ∈ FMinus X ↔ ∃ D : ℕ, 1 ≤ D ∧ D ≤ ⌊X⌋₊ ∧ IsNegFundDisc D ∧ -(D : ℤ) = d := by
  classical
  simp [FMinus, Bind.bind, Pure.pure, and_assoc]

private lemma FMinus_mono {X Y : ℝ} (hXY : X ≤ Y) : FMinus X ⊆ FMinus Y := by
  intro d hd
  rw [mem_FMinus] at hd ⊢
  rcases hd with ⟨D, hD1, hDX, hDfund, rfl⟩
  exact ⟨D, hD1, le_trans hDX (Nat.floor_mono hXY), hDfund, rfl⟩

private lemma FMinus_isNegFundDisc {X : ℝ} {d : ℤ} (hd : d ∈ FMinus X) :
    IsNegFundDisc d.natAbs := by
  rcases mem_FMinus.mp hd with ⟨D, _, _, hDfund, rfl⟩
  simpa using hDfund

private lemma FMinus_sdiff_half {Y : ℝ} (hY : 0 ≤ Y)
    [DecidablePred (fun d : ℤ => Y / 2 < (d.natAbs : ℝ) ∧ (d.natAbs : ℝ) ≤ Y)] :
    FMinus Y \ FMinus (Y / 2) =
      (FMinus Y).filter (fun d : ℤ => Y / 2 < (d.natAbs : ℝ) ∧ (d.natAbs : ℝ) ≤ Y) := by
  ext d
  simp only [Finset.mem_sdiff, Finset.mem_filter, mem_FMinus]
  constructor
  · rintro ⟨⟨D, hD1, hDY, hDfund, rfl⟩, hnot⟩
    have hDY' : (D : ℝ) ≤ Y := (Nat.le_floor_iff hY).mp hDY
    have hDgt : Y / 2 < (D : ℝ) := by
      by_contra hle
      have hle' : (D : ℝ) ≤ Y / 2 := not_lt.mp hle
      exact hnot ⟨D, hD1, (Nat.le_floor_iff (by linarith)).mpr hle', hDfund, rfl⟩
    refine ⟨⟨D, hD1, hDY, hDfund, rfl⟩, ?_⟩
    simpa using ⟨hDgt, hDY'⟩
  · rintro ⟨⟨D, hD1, hDY, hDfund, rfl⟩, hgt, _⟩
    refine ⟨⟨D, hD1, hDY, hDfund, rfl⟩, ?_⟩
    rintro ⟨D', _, hD'Y, _, hEq⟩
    have hDD' : D' = D := by omega
    subst hDD'
    have hle : (D' : ℝ) ≤ Y / 2 := (Nat.le_floor_iff (by linarith)).mp hD'Y
    have hgt' : Y / 2 < (D' : ℝ) := by simpa using hgt
    linarith

private lemma sum_three_torsion_nonneg (Y : ℝ) :
    0 ≤ ∑ d ∈ FMinus Y, ((Nat.card (cl3Subgroup d.natAbs) : ℝ) - 1) := by
  refine Finset.sum_nonneg fun d hd => ?_
  have h1 : 1 ≤ Nat.card (cl3Subgroup d.natAbs) :=
    (N3Tot_eq_half_sum.1 d.natAbs (FMinus_isNegFundDisc hd)).2.2
  have h1' : (1 : ℝ) ≤ (Nat.card (cl3Subgroup d.natAbs) : ℝ) := by exact_mod_cast h1
  linarith

private lemma sum_three_torsion_le_card_sum (Y : ℝ) :
    ∑ d ∈ FMinus Y, ((Nat.card (cl3Subgroup d.natAbs) : ℝ) - 1) ≤
      ∑ d ∈ FMinus Y, (Nat.card (cl3Subgroup d.natAbs) : ℝ) := by
  refine Finset.sum_le_sum fun d _ => ?_
  linarith

private lemma sum_range_telescope (g : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, (g j - g (j + 1)) = g 0 - g n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma geom_sum_le_inv_one_sub {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, r ^ j ≤ 1 / (1 - r) := by
  rw [geom_sum_eq (ne_of_lt hr1)]
  have h1 : (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) := by
    have hne1 : r - 1 ≠ 0 := by linarith
    have hne2 : 1 - r ≠ 0 := by linarith
    field_simp
    ring
  rw [h1]
  have hrn : 0 ≤ r ^ n := pow_nonneg (le_of_lt hr0) n
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem sum_three_torsion_asymp :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X →
      |(∑ d ∈ FMinus X, ((Nat.card (cl3Subgroup d.natAbs) : ℝ) - 1)) -
          (3 / Real.pi ^ 2) * X| ≤
        C * X ^ (1 - 1 / 1600 : ℝ) * Real.log X ∧
      |(N3Tot X : ℝ) - (3 / (2 * Real.pi ^ 2)) * X| ≤
        (C / 2) * X ^ (1 - 1 / 1600 : ℝ) * Real.log X := by
  obtain ⟨C_dy, hC_dy_pos, hC_dy⟩ := dyadic_three_torsion_asymp
  obtain ⟨C_ap, hC_ap_pos, hC_ap⟩ := apriori_linear_bound
  set θ : ℝ := 1 - 1 / 1600
  have hθ_pos : 0 < θ := by norm_num [θ]
  have hθ_ge_half : (1 / 2 : ℝ) ≤ θ := by norm_num [θ]
  set r : ℝ := ((2 : ℝ) ^ θ)⁻¹
  have h2θ_gt_one : 1 < (2 : ℝ) ^ θ := Real.one_lt_rpow (by norm_num) hθ_pos
  have hr_pos : 0 < r := inv_pos.mpr (by linarith)
  have hr_lt_one : r < 1 := inv_lt_one_of_one_lt₀ h2θ_gt_one
  have h1mr_pos : 0 < 1 - r := by linarith
  have hpi2_pos : 0 < Real.pi ^ 2 := pow_pos Real.pi_pos 2
  have h3pi2_pos : 0 < 3 / Real.pi ^ 2 := div_pos (by norm_num) hpi2_pos
  have hX1_ge_8 : (8 : ℝ) ≤ X1 := by
    change (8 : ℝ) ≤ (8 : ℝ) ^ 400
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 8) (by norm_num : 1 ≤ 400)
  have hX1_pos : 0 < X1 := by linarith
  let C_big : ℝ := C_ap + 3 / Real.pi ^ 2 + C_dy / (1 - r)
  have hC_big_pos : 0 < C_big := by
    have : 0 < C_dy / (1 - r) := div_pos hC_dy_pos h1mr_pos
    linarith
  let M0 : ℝ :=
    (∑ d ∈ FMinus (X1 ^ 2), (Nat.card (cl3Subgroup d.natAbs) : ℝ)) +
      (3 / Real.pi ^ 2) * X1 ^ 2
  have hM0_nonneg : 0 ≤ M0 := by
    have hsum : 0 ≤ ∑ d ∈ FMinus (X1 ^ 2), (Nat.card (cl3Subgroup d.natAbs) : ℝ) :=
      Finset.sum_nonneg fun d _ => Nat.cast_nonneg _
    have hterm : 0 ≤ (3 / Real.pi ^ 2) * X1 ^ 2 := by positivity
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbase_pos : 0 < (2 : ℝ) ^ θ * Real.log 2 :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) θ) hlog2_pos
  let C : ℝ := max C_big (M0 / ((2 : ℝ) ^ θ * Real.log 2))
  have hC_pos : 0 < C := lt_of_lt_of_le hC_big_pos (le_max_left _ _)
  refine ⟨C, hC_pos, fun X hX => ?_⟩
  have hX_pos : 0 < X := by linarith
  have hlogX_ge : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX
  have hlogX_pos : 0 < Real.log X := lt_of_lt_of_le hlog2_pos hlogX_ge
  have hXθ_ge : (2 : ℝ) ^ θ ≤ X ^ θ := Real.rpow_le_rpow (by norm_num) hX (le_of_lt hθ_pos)
  have hXθ_pos : 0 < X ^ θ := Real.rpow_pos_of_pos hX_pos θ
  have hXθlog_pos : 0 < X ^ θ * Real.log X := mul_pos hXθ_pos hlogX_pos
  have hmain :
      |(∑ d ∈ FMinus X, ((Nat.card (cl3Subgroup d.natAbs) : ℝ) - 1)) -
          (3 / Real.pi ^ 2) * X| ≤
        C * X ^ θ * Real.log X := by
    by_cases hX_large : X1 ^ 2 ≤ X
    · -- Large range: X ≥ X₁²
      let J : ℕ := ⌊Real.log X / (2 * Real.log 2)⌋₊
      have hJ_nonneg : 0 ≤ Real.log X / (2 * Real.log 2) := by positivity
      have hJ_le : (J : ℝ) ≤ Real.log X / (2 * Real.log 2) := Nat.floor_le hJ_nonneg
      have hJ_lt : Real.log X / (2 * Real.log 2) < (J : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2J_le_sqrt : (2 : ℝ) ^ J ≤ Real.sqrt X := by
        have hmul : (J : ℝ) * Real.log 2 ≤ Real.log X / 2 := by
          have h1 := mul_le_mul_of_nonneg_right hJ_le (le_of_lt hlog2_pos)
          have h2 : Real.log X / (2 * Real.log 2) * Real.log 2 = Real.log X / 2 := by
            have hne : Real.log 2 ≠ 0 := ne_of_gt hlog2_pos
            field_simp
          linarith
        have hexp := Real.exp_le_exp.mpr hmul
        have hlhs : Real.exp ((J : ℝ) * Real.log 2) = (2 : ℝ) ^ J := by
          rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
        have hrhs : Real.exp (Real.log X / 2) = Real.sqrt X := by
          rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hX_pos]
          ring_nf
        linarith
      have hsqrt_lt_2J1 : Real.sqrt X < (2 : ℝ) ^ (J + 1) := by
        have hmul : Real.log X / 2 < ((J + 1 : ℕ) : ℝ) * Real.log 2 := by
          have h1 := mul_lt_mul_of_pos_right hJ_lt hlog2_pos
          have h2 : Real.log X / (2 * Real.log 2) * Real.log 2 = Real.log X / 2 := by
            have hne : Real.log 2 ≠ 0 := ne_of_gt hlog2_pos
            field_simp
          push_cast
          linarith
        have hexp := Real.exp_lt_exp.mpr hmul
        have hlhs : Real.exp (Real.log X / 2) = Real.sqrt X := by
          rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hX_pos]
          ring_nf
        have hrhs : Real.exp (((J + 1 : ℕ) : ℝ) * Real.log 2) = (2 : ℝ) ^ (J + 1) := by
          rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
        linarith
      have hX1_le_sqrt : X1 ≤ Real.sqrt X := by
        calc
          X1 = Real.sqrt (X1 ^ 2) := (Real.sqrt_sq (le_of_lt hX1_pos)).symm
          _ ≤ Real.sqrt X := Real.sqrt_le_sqrt hX_large
      have hsqrt_pos : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX_pos
      have hsq : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt (le_of_lt hX_pos)
      -- Define S(Y) and g(j) for dyadic telescoping
      let S : ℝ → ℝ := fun Y => ∑ d ∈ FMinus Y, ((Nat.card (cl3Subgroup d.natAbs) : ℝ) - 1)
      let g : ℕ → ℝ := fun j => S (X / (2 : ℝ) ^ j) - (3 / Real.pi ^ 2) * (X / (2 : ℝ) ^ j)
      have htele : g 0 = g (J + 1) + ∑ j ∈ Finset.range (J + 1), (g j - g (j + 1)) := by
        have h := sum_range_telescope g (J + 1)
        linarith
      have hg0 : g 0 = S X - (3 / Real.pi ^ 2) * X := by
        simp [g]
      let Y : ℝ := X / (2 : ℝ) ^ (J + 1)
      have hY_pos : 0 < Y := div_pos hX_pos (pow_pos (by norm_num) _)
      have hY_ge_one : 1 ≤ Y := by
        have hXJ : X1 ≤ X / (2 : ℝ) ^ J := by
          rw [le_div_iff₀ (pow_pos (by norm_num) J)]
          calc
            X1 * (2 : ℝ) ^ J ≤ Real.sqrt X * Real.sqrt X :=
              mul_le_mul hX1_le_sqrt h2J_le_sqrt (pow_nonneg (by norm_num) J) (le_of_lt hsqrt_pos)
            _ = X := hsq
        have hYeq : Y = (X / (2 : ℝ) ^ J) / 2 := by
          simp only [Y, pow_succ]
          ring
        linarith
      have hY_le_sqrt : Y ≤ Real.sqrt X := by
        have hlt : Y < Real.sqrt X := by
          simp only [Y]
          rw [div_lt_iff₀ (pow_pos (by norm_num) _)]
          calc
            X = Real.sqrt X * Real.sqrt X := hsq.symm
            _ < Real.sqrt X * (2 : ℝ) ^ (J + 1) := mul_lt_mul_of_pos_left hsqrt_lt_2J1 hsqrt_pos
        exact le_of_lt hlt
      -- Bound the tail |g (J + 1)| using P_apriori
      have htail : |g (J + 1)| ≤ (C_ap + 3 / Real.pi ^ 2) * Real.sqrt X := by
        have hgJ1 : g (J + 1) = S Y - (3 / Real.pi ^ 2) * Y := rfl
        rw [hgJ1]
        have hSY_nonneg : 0 ≤ S Y := sum_three_torsion_nonneg Y
        have hSY_le : S Y ≤ C_ap * Y :=
          le_trans (sum_three_torsion_le_card_sum Y) (hC_ap Y hY_ge_one)
        have hterm_nonneg : 0 ≤ (3 / Real.pi ^ 2) * Y := by positivity
        calc
          |S Y - (3 / Real.pi ^ 2) * Y|
              ≤ |S Y| + |(3 / Real.pi ^ 2) * Y| := abs_sub _ _
          _ = S Y + (3 / Real.pi ^ 2) * Y := by
                rw [abs_of_nonneg hSY_nonneg, abs_of_nonneg hterm_nonneg]
          _ ≤ C_ap * Y + (3 / Real.pi ^ 2) * Y := by linarith
          _ = (C_ap + 3 / Real.pi ^ 2) * Y := by ring
          _ ≤ (C_ap + 3 / Real.pi ^ 2) * Real.sqrt X :=
                mul_le_mul_of_nonneg_left hY_le_sqrt (by linarith)
      -- Bound each dyadic block |g j - g (j + 1)| using L_dyadic_asymp
      have hdy_term : ∀ j ∈ Finset.range (J + 1),
          |g j - g (j + 1)| ≤ (C_dy * X ^ θ * Real.log X) * r ^ j := by
        intro j hj
        have hj_le : j ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        let Xj : ℝ := X / (2 : ℝ) ^ j
        have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := pow_pos (by norm_num) j
        have h2j_ge_one : (1 : ℝ) ≤ (2 : ℝ) ^ j := by
          simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.zero_le j)
        have h2j_le_2J : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ J :=
          pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj_le
        have hXj_ge_X1 : X1 ≤ Xj := by
          simp only [Xj]
          rw [le_div_iff₀ h2j_pos]
          calc
            X1 * (2 : ℝ) ^ j ≤ Real.sqrt X * Real.sqrt X :=
              mul_le_mul hX1_le_sqrt (le_trans h2j_le_2J h2J_le_sqrt) (le_of_lt h2j_pos)
                (le_of_lt hsqrt_pos)
            _ = X := hsq
        have hXj_pos : 0 < Xj := lt_of_lt_of_le hX1_pos hXj_ge_X1
        have hXj_half : X / (2 : ℝ) ^ (j + 1) = Xj / 2 := by
          simp only [Xj, pow_succ]
          ring
        have hS_diff : S Xj - S (Xj / 2) =
            ∑ d ∈ (FMinus Xj).filter (fun d : ℤ => Xj / 2 < (d.natAbs : ℝ) ∧ (d.natAbs : ℝ) ≤ Xj),
              ((Nat.card (cl3Subgroup d.natAbs) : ℝ) - 1) := by
          have hsub : FMinus (Xj / 2) ⊆ FMinus Xj := FMinus_mono (by linarith)
          have hsdiff := Finset.sum_sdiff hsub
            (f := fun d : ℤ => (Nat.card (cl3Subgroup d.natAbs) : ℝ) - 1)
          have hcongr :
              ∑ d ∈ FMinus Xj \ FMinus (Xj / 2), ((Nat.card (cl3Subgroup d.natAbs) : ℝ) - 1) =
                ∑ d ∈ (FMinus Xj).filter (fun d : ℤ => Xj / 2 < (d.natAbs : ℝ) ∧ (d.natAbs : ℝ) ≤ Xj),
                  ((Nat.card (cl3Subgroup d.natAbs) : ℝ) - 1) :=
            Finset.sum_congr (FMinus_sdiff_half (le_of_lt hXj_pos)) (fun _ _ => rfl)
          linarith
        have hmain_diff :
            (3 / Real.pi ^ 2) * Xj - (3 / Real.pi ^ 2) * (Xj / 2) =
              3 / (2 * Real.pi ^ 2) * Xj := by
          ring
        have hgj_eq :
            g j - g (j + 1) =
              (∑ d ∈ (FMinus Xj).filter (fun d : ℤ => Xj / 2 < (d.natAbs : ℝ) ∧ (d.natAbs : ℝ) ≤ Xj),
                ((Nat.card (cl3Subgroup d.natAbs) : ℝ) - 1)) -
              3 / (2 * Real.pi ^ 2) * Xj := by
          have : g j - g (j + 1) =
              (S Xj - S (Xj / 2)) - ((3 / Real.pi ^ 2) * Xj - (3 / Real.pi ^ 2) * (Xj / 2)) := by
            simp only [g, Xj, hXj_half]
            ring
          rw [this, hS_diff, hmain_diff]
        rw [hgj_eq]
        have hdy_j := hC_dy Xj hXj_ge_X1
        have hXj_rpow : Xj ^ θ = X ^ θ * r ^ j := by
          simp only [Xj, r]
          rw [Real.div_rpow (le_of_lt hX_pos) (le_of_lt h2j_pos) θ]
          have hpow : ((2 : ℝ) ^ j) ^ θ = ((2 : ℝ) ^ θ) ^ j := by
            rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                mul_comm (j : ℝ) θ, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                Real.rpow_natCast]
          rw [hpow, div_eq_mul_inv, inv_pow]
        have hXj_le_X : Xj ≤ X := div_le_self (le_of_lt hX_pos) h2j_ge_one
        have hlogXj_le : Real.log Xj ≤ Real.log X := Real.log_le_log hXj_pos hXj_le_X
        have hcoeff_nonneg : 0 ≤ C_dy * Xj ^ θ := by
          have : 0 ≤ Xj ^ θ := Real.rpow_nonneg (le_of_lt hXj_pos) θ
          positivity
        calc
          |(∑ d ∈ (FMinus Xj).filter (fun d : ℤ => Xj / 2 < (d.natAbs : ℝ) ∧ (d.natAbs : ℝ) ≤ Xj),
              ((Nat.card (cl3Subgroup d.natAbs) : ℝ) - 1)) -
            3 / (2 * Real.pi ^ 2) * Xj|
              ≤ C_dy * Xj ^ θ * Real.log Xj := hdy_j
          _ ≤ C_dy * Xj ^ θ * Real.log X :=
                mul_le_mul_of_nonneg_left hlogXj_le hcoeff_nonneg
          _ = (C_dy * X ^ θ * Real.log X) * r ^ j := by
                rw [hXj_rpow]
                ring
      -- Sum dyadic bounds using the geometric series bound
      have hdy_sum :
          ∑ j ∈ Finset.range (J + 1), |g j - g (j + 1)| ≤
            (C_dy / (1 - r)) * X ^ θ * Real.log X := by
        calc
          ∑ j ∈ Finset.range (J + 1), |g j - g (j + 1)|
              ≤ ∑ j ∈ Finset.range (J + 1), (C_dy * X ^ θ * Real.log X) * r ^ j :=
                Finset.sum_le_sum hdy_term
          _ = (C_dy * X ^ θ * Real.log X) * ∑ j ∈ Finset.range (J + 1), r ^ j := by
                rw [← Finset.mul_sum]
          _ ≤ (C_dy * X ^ θ * Real.log X) * (1 / (1 - r)) :=
                mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub hr_pos hr_lt_one (J + 1))
                  (by positivity)
          _ = (C_dy / (1 - r)) * X ^ θ * Real.log X := by ring
      -- Bound √X ≤ X^θ log X using X ≥ X₁² ≥ 64 > e
      have hsqrt_le : Real.sqrt X ≤ X ^ θ * Real.log X := by
        have hsqrt_le_Xθ : Real.sqrt X ≤ X ^ θ := by
          rw [Real.sqrt_eq_rpow]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) hθ_ge_half
        have hexp_le_X : Real.exp 1 ≤ X := by
          have hexp_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
          have h64 : (64 : ℝ) ≤ X1 ^ 2 := by nlinarith
          linarith
        have h1_le_logX : 1 ≤ Real.log X := by
          calc
            (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
            _ ≤ Real.log X := Real.log_le_log (Real.exp_pos 1) hexp_le_X
        calc
          Real.sqrt X ≤ X ^ θ := hsqrt_le_Xθ
          _ = X ^ θ * 1 := (mul_one _).symm
          _ ≤ X ^ θ * Real.log X := mul_le_mul_of_nonneg_left h1_le_logX (le_of_lt hXθ_pos)
      -- Combine all bounds for X ≥ X₁²
      calc
        |S X - (3 / Real.pi ^ 2) * X|
            = |g 0| := by rw [hg0]
        _ = |g (J + 1) + ∑ j ∈ Finset.range (J + 1), (g j - g (j + 1))| := by rw [htele]
        _ ≤ |g (J + 1)| + |∑ j ∈ Finset.range (J + 1), (g j - g (j + 1))| := abs_add_le _ _
        _ ≤ |g (J + 1)| + ∑ j ∈ Finset.range (J + 1), |g j - g (j + 1)| := by
              gcongr
              exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ (C_ap + 3 / Real.pi ^ 2) * Real.sqrt X +
              (C_dy / (1 - r)) * X ^ θ * Real.log X := add_le_add htail hdy_sum
        _ ≤ (C_ap + 3 / Real.pi ^ 2) * (X ^ θ * Real.log X) +
              (C_dy / (1 - r)) * X ^ θ * Real.log X := by
              gcongr
        _ = C_big * (X ^ θ * Real.log X) := by
              simp only [C_big]
              ring
        _ ≤ C * (X ^ θ * Real.log X) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt hXθlog_pos)
        _ = C * X ^ θ * Real.log X := by ring
    · -- Small range: 2 ≤ X < X₁²
      have hX_le : X ≤ X1 ^ 2 := le_of_not_ge hX_large
      have hS_nonneg : 0 ≤ ∑ d ∈ FMinus X, ((Nat.card (cl3Subgroup d.natAbs) : ℝ) - 1) :=
        sum_three_torsion_nonneg X
      have hS_le :
          ∑ d ∈ FMinus X, ((Nat.card (cl3Subgroup d.natAbs) : ℝ) - 1) ≤
            ∑ d ∈ FMinus (X1 ^ 2), (Nat.card (cl3Subgroup d.natAbs) : ℝ) := by
        refine le_trans (sum_three_torsion_le_card_sum X) ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg (FMinus_mono hX_le)
          fun _ _ _ => Nat.cast_nonneg _
      have hterm_nonneg : 0 ≤ (3 / Real.pi ^ 2) * X := by positivity
      have hterm_le : (3 / Real.pi ^ 2) * X ≤ (3 / Real.pi ^ 2) * X1 ^ 2 :=
        mul_le_mul_of_nonneg_left hX_le (le_of_lt h3pi2_pos)
      have habs_le_M0 :
          |(∑ d ∈ FMinus X, ((Nat.card (cl3Subgroup d.natAbs) : ℝ) - 1)) -
              (3 / Real.pi ^ 2) * X| ≤ M0 := by
        calc
          |(∑ d ∈ FMinus X, ((Nat.card (cl3Subgroup d.natAbs) : ℝ) - 1)) -
              (3 / Real.pi ^ 2) * X|
              ≤ |∑ d ∈ FMinus X, ((Nat.card (cl3Subgroup d.natAbs) : ℝ) - 1)| +
                  |(3 / Real.pi ^ 2) * X| := abs_sub _ _
          _ = (∑ d ∈ FMinus X, ((Nat.card (cl3Subgroup d.natAbs) : ℝ) - 1)) +
                (3 / Real.pi ^ 2) * X := by
                rw [abs_of_nonneg hS_nonneg, abs_of_nonneg hterm_nonneg]
          _ ≤ M0 := add_le_add hS_le hterm_le
      have hbase_le : (2 : ℝ) ^ θ * Real.log 2 ≤ X ^ θ * Real.log X :=
        mul_le_mul hXθ_ge hlogX_ge (le_of_lt hlog2_pos) (le_of_lt hXθ_pos)
      calc
        |(∑ d ∈ FMinus X, ((Nat.card (cl3Subgroup d.natAbs) : ℝ) - 1)) -
            (3 / Real.pi ^ 2) * X|
            ≤ M0 := habs_le_M0
        _ = (M0 / ((2 : ℝ) ^ θ * Real.log 2)) * ((2 : ℝ) ^ θ * Real.log 2) := by
              have hne : (2 : ℝ) ^ θ * Real.log 2 ≠ 0 := ne_of_gt hbase_pos
              field_simp
        _ ≤ (M0 / ((2 : ℝ) ^ θ * Real.log 2)) * (X ^ θ * Real.log X) :=
              mul_le_mul_of_nonneg_left hbase_le (div_nonneg hM0_nonneg (le_of_lt hbase_pos))
        _ ≤ C * (X ^ θ * Real.log X) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (le_of_lt hXθlog_pos)
        _ = C * X ^ θ * Real.log X := by ring
  refine ⟨hmain, ?_⟩
  have hN3_eq :
      (N3Tot X : ℝ) - (3 / (2 * Real.pi ^ 2)) * X =
        (1 / 2 : ℝ) *
          ((∑ d ∈ FMinus X, ((Nat.card (cl3Subgroup d.natAbs) : ℝ) - 1)) -
            (3 / Real.pi ^ 2) * X) := by
    rw [N3Tot_eq_half_sum.2.1 X]
    ring
  rw [hN3_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

end Cl3DhN2Lattice
end
