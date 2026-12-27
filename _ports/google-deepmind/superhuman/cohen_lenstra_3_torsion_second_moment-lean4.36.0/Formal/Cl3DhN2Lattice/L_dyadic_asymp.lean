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
import Formal.Cl3DhN2Lattice.D_psi
import Formal.Cl3DhN2Lattice.D_eisenstein
import Formal.Cl3DhN2Lattice.D_reduced_form
import Formal.Cl3DhN2Lattice.D_W_Sfund
import Formal.Cl3DhN2Lattice.D_sieve
import Formal.Cl3DhN2Lattice.D_mollifier
import Formal.Cl3DhN2Lattice.L_N3_tot_eq
import Formal.Cl3DhN2Lattice.L_psi_props
import Formal.Cl3DhN2Lattice.L_eisenstein_inv
import Formal.Cl3DhN2Lattice.L_eisenstein_b
import Formal.Cl3DhN2Lattice.L_eisenstein_c
import Formal.Cl3DhN2Lattice.L_reduced_form_unique
import Formal.Cl3DhN2Lattice.L_global_unfolding
import Formal.Cl3DhN2Lattice.L_cuspidal
import Formal.Cl3DhN2Lattice.P_apriori
import Formal.Cl3DhN2Lattice.L_sieve_params
import Formal.Cl3DhN2Lattice.P_sieve_1
import Formal.Cl3DhN2Lattice.P_sieve_2
import Formal.Cl3DhN2Lattice.L_mollifier_props
import Formal.Cl3DhN2Lattice.D_Dp
import Formal.Cl3DhN2Lattice.D_eta_up
import Formal.Cl3DhN2Lattice.D_local_Ip
import Formal.Cl3DhN2Lattice.D_local_U
import Formal.Cl3DhN2Lattice.D_local_quad
import Formal.Cl3DhN2Lattice.D_mobius_R
import Formal.Cl3DhN2Lattice.D_padic_meas
import Formal.Cl3DhN2Lattice.D_quad_order
import Formal.Cl3DhN2Lattice.D_rescaled
import Formal.Cl3DhN2Lattice.D_syzygy
import Formal.Cl3DhN2Lattice.D_valid

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma mem_FMinus_iff {Y : ℝ} {d : ℤ} :
    d ∈ FMinus Y ↔ ∃ D : ℕ, 1 ≤ D ∧ D ≤ ⌊Y⌋₊ ∧ IsNegFundDisc D ∧ -(D : ℤ) = d := by
  simp [FMinus]
  aesop

private lemma isNegFundDisc_and_isNegDisc_of_mem_FMinus {Y : ℝ} {d : ℤ} (hd : d ∈ FMinus Y) :
    IsNegFundDisc d.natAbs ∧ IsNegDisc d.natAbs ∧ 1 ≤ d.natAbs := by
  obtain ⟨D, hD1, _, hDfund, rfl⟩ := mem_FMinus_iff.mp hd
  have hnat : (-(D : ℤ)).natAbs = D := by simp
  rw [hnat]
  refine ⟨hDfund, ⟨by omega, ?_⟩, hD1⟩
  rcases hDfund with ⟨h3, _⟩ | ⟨m, rfl, _, _⟩
  · right; exact h3
  · left; omega

open Classical in
private lemma card_cl3_ne_one_eq (D : ℕ) (hD : IsNegFundDisc D) :
    (Nat.card {x : ClassGroup (quadInt D) // x ∈ cl3Subgroup D ∧ x ≠ 1} : ℝ) =
      (Nat.card (cl3Subgroup D) : ℝ) - 1 := by
  have hfin := N3Tot_eq_half_sum.1 D hD
  have : Finite (ClassGroup (quadInt D)) := hfin.1
  have : Finite (cl3Subgroup D) := hfin.2.1
  let S := {x : ClassGroup (quadInt D) // x ∈ cl3Subgroup D ∧ x ≠ 1}
  have : Fintype S := Fintype.ofFinite S
  have : Fintype (cl3Subgroup D) := Fintype.ofFinite (cl3Subgroup D)
  let e : Option S ≃ cl3Subgroup D :=
    { toFun := fun o => o.elim 1 (fun c => ⟨c.1, c.2.1⟩)
      invFun := fun y =>
        if h : (y : ClassGroup (quadInt D)) = 1 then none else some ⟨y.1, y.2, h⟩
      left_inv := fun o => by
        cases o with
        | none => simp
        | some c => simp [c.2.2]
      right_inv := fun y => by
        by_cases h : (y : ClassGroup (quadInt D)) = 1
        · simp only [h, ↓reduceDIte, Option.elim_none]
          exact Subtype.ext h.symm
        · simp [h] }
  have hcard : Nat.card S + 1 = Nat.card (cl3Subgroup D) := by
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_option]
  have hcardR : (Nat.card S : ℝ) + 1 = (Nat.card (cl3Subgroup D) : ℝ) := by
    exact_mod_cast hcard
  linarith

open Classical in
private lemma sum_cuspidal_indicator_eq (D : ℕ) (T : ℝ)
    [Fintype {x : ClassGroup (quadInt D) // x ∈ cl3Subgroup D ∧ x ≠ 1}] :
    ∑ c : {x : ClassGroup (quadInt D) // x ∈ cl3Subgroup D ∧ x ≠ 1},
      (if T ^ (1 / 2 : ℝ) < (cmPointMax D c.1).im then (1 : ℝ) else 0) =
      (Nat.card {c : ClassGroup (quadInt D) //
        c ∈ cl3Subgroup D ∧ c ≠ 1 ∧ T ^ (1 / 2 : ℝ) < (cmPointMax D c).im} : ℝ) := by
  let S := {x : ClassGroup (quadInt D) // x ∈ cl3Subgroup D ∧ x ≠ 1}
  let P : S → Prop := fun c => T ^ (1 / 2 : ℝ) < (cmPointMax D c.1).im
  let Q := {c : ClassGroup (quadInt D) //
    c ∈ cl3Subgroup D ∧ c ≠ 1 ∧ T ^ (1 / 2 : ℝ) < (cmPointMax D c).im}
  let e : {c : S // P c} ≃ Q :=
    { toFun := fun c => ⟨c.1.1, c.1.2.1, c.1.2.2, c.2⟩
      invFun := fun c => ⟨⟨c.1, c.2.1, c.2.2.1⟩, c.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hboole : ∑ c : S, (if P c then (1 : ℝ) else 0) = ((Finset.univ.filter P).card : ℝ) := by
    rw [Finset.sum_boole]
  rw [hboole]
  congr 1
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card]
  convert (Fintype.card_subtype P).symm

private lemma dyadic_filter_eq_indicator_sum {X : ℝ} (hX : 0 < X) (f : ℤ → ℝ) :
    ∑ d ∈ (FMinus X).filter (fun d : ℤ => X / 2 < (d.natAbs : ℝ) ∧ (d.natAbs : ℝ) ≤ X), f d =
      ∑ d ∈ FMinus (2 * X),
        Set.indicator (Set.Ioc (1 / 2 : ℝ) 1) (1 : ℝ → ℝ) ((d.natAbs : ℝ) / X) * f d := by
  have hset :
      (FMinus X).filter (fun d : ℤ => X / 2 < (d.natAbs : ℝ) ∧ (d.natAbs : ℝ) ≤ X) =
        (FMinus (2 * X)).filter
          (fun d : ℤ => (d.natAbs : ℝ) / X ∈ Set.Ioc (1 / 2 : ℝ) 1) := by
    ext d
    simp only [Finset.mem_filter, Set.mem_Ioc, mem_FMinus_iff]
    constructor
    · rintro ⟨⟨D, hD1, hD2, hDfund, rfl⟩, hlo, hhi⟩
      refine ⟨⟨D, hD1, hD2.trans (Nat.floor_mono (by linarith)), hDfund, rfl⟩, ?_, ?_⟩
      · rw [lt_div_iff₀ hX]; linarith
      · rw [div_le_iff₀ hX]; linarith
    · rintro ⟨⟨D, hD1, _, hDfund, rfl⟩, hlo, hhi⟩
      have hlo' : X / 2 < ((-(D : ℤ)).natAbs : ℝ) := by
        rw [lt_div_iff₀ hX] at hlo; linarith
      have hhi' : ((-(D : ℤ)).natAbs : ℝ) ≤ X := by
        rw [div_le_iff₀ hX] at hhi; linarith
      have hD_le : (D : ℝ) ≤ X := by simpa using hhi'
      exact ⟨⟨D, hD1, Nat.le_floor hD_le, hDfund, rfl⟩, hlo', hhi'⟩
  rw [hset, Finset.sum_filter]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases h : (d.natAbs : ℝ) / X ∈ Set.Ioc (1 / 2 : ℝ) 1
  · rw [if_pos h, Set.indicator_of_mem h, Pi.one_apply, one_mul]
  · rw [if_neg h, Set.indicator_of_notMem h, zero_mul]

private lemma log_le_1600_rpow {X : ℝ} (hX : 0 < X) :
    Real.log X ≤ 1600 * X ^ (1 / 1600 : ℝ) := by
  have h1 : Real.log (X ^ (1 / 1600 : ℝ)) ≤ X ^ (1 / 1600 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX (1 / 1600 : ℝ))
  rw [Real.log_rpow hX] at h1
  linarith

private lemma sqrt_im_div_T_le {X T y : ℝ} (hX : 0 < X) (hT : T = X ^ (1 / 400 : ℝ))
    (hy : y ≤ T ^ (1 / 2 : ℝ)) :
    Real.sqrt (y / T) ≤ X ^ (-(1 / 1600 : ℝ)) := by
  have hT_pos : 0 < T := hT ▸ Real.rpow_pos_of_pos hX _
  rw [Real.sqrt_le_iff]
  refine ⟨Real.rpow_nonneg hX.le _, ?_⟩
  have h1 : y / T ≤ T ^ (1 / 2 : ℝ) / T := div_le_div_of_nonneg_right hy hT_pos.le
  have h2 : T ^ (1 / 2 : ℝ) / T = X ^ (-(1 / 800 : ℝ)) := by
    rw [hT, ← Real.rpow_mul hX.le, ← Real.rpow_sub hX]
    congr 1; norm_num
  have h3 : (X ^ (-(1 / 1600 : ℝ))) ^ 2 = X ^ (-(1 / 800 : ℝ)) := by
    rw [sq, ← Real.rpow_add hX]
    congr 1; norm_num
  linarith

private lemma log_two_add_T_div_im_le {X T y : ℝ} (hX : 0 < X) (hlogX : 0 ≤ Real.log X)
    (hT : T = X ^ (1 / 400 : ℝ)) (hT8 : 8 ≤ T) (hy : Real.sqrt 3 / 2 ≤ y) :
    Real.log (2 + T / y) ≤ 2 * Real.log X := by
  have hT_pos : 0 < T := by linarith
  have hsqrt3 : (1 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hy_half : (1 / 2 : ℝ) < y := by linarith
  have hy_pos : 0 < y := by linarith
  have hdiv : T / y ≤ 2 * T := by
    calc T / y ≤ T / (1 / 2) := div_le_div_of_nonneg_left hT_pos.le (by norm_num) hy_half.le
      _ = 2 * T := by ring
  have harg : 2 + T / y ≤ T ^ 2 := by nlinarith
  have hlog1 : Real.log (2 + T / y) ≤ Real.log (T ^ 2) :=
    Real.log_le_log (by positivity) harg
  have hlog2 : Real.log (T ^ 2) = 2 * Real.log T := by
    rw [Real.log_pow]; norm_num
  have hlogT : Real.log T = (1 / 400 : ℝ) * Real.log X := by
    rw [hT, Real.log_rpow hX]
  linarith

private lemma cuspidal_rhs_le {X T : ℝ} (hX8 : 8 ≤ X) (hT : T = X ^ (1 / 400 : ℝ)) :
    (2 * X) * (Real.log (2 * X)) ^ 2 / T ^ (1 / 2 : ℝ) +
      (2 * X) ^ (15 / 16 : ℝ) * Real.log (2 * X) ≤
      12804 * X ^ ((1 : ℝ) - 1 / 1600) * Real.log X := by
  have hX_pos : 0 < X := by linarith
  have hX_ge1 : 1 ≤ X := by linarith
  have hlogX_nonneg : 0 ≤ Real.log X := Real.log_nonneg hX_ge1
  have hlog2X_nonneg : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
  have hlog2X_le : Real.log (2 * X) ≤ 2 * Real.log X := by
    rw [Real.log_mul (by norm_num) hX_pos.ne']
    have hlog2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hlog2X_sq : (Real.log (2 * X)) ^ 2 ≤ 6400 * X ^ (1 / 1600 : ℝ) * Real.log X := by
    have hsq : (Real.log (2 * X)) ^ 2 ≤ (2 * Real.log X) ^ 2 :=
      pow_le_pow_left₀ hlog2X_nonneg hlog2X_le 2
    have hlog_bd : Real.log X ≤ 1600 * X ^ (1 / 1600 : ℝ) := log_le_1600_rpow hX_pos
    calc (Real.log (2 * X)) ^ 2 ≤ 4 * Real.log X * Real.log X := by linarith
      _ ≤ 4 * (1600 * X ^ (1 / 1600 : ℝ)) * Real.log X := by gcongr
      _ = 6400 * X ^ (1 / 1600 : ℝ) * Real.log X := by ring
  have hT_half : T ^ (1 / 2 : ℝ) = X ^ (1 / 800 : ℝ) := by
    rw [hT, ← Real.rpow_mul hX_pos.le]
    congr 1; norm_num
  have hterm1 :
      (2 * X) * (Real.log (2 * X)) ^ 2 / T ^ (1 / 2 : ℝ) ≤
        12800 * X ^ ((1 : ℝ) - 1 / 1600) * Real.log X := by
    rw [hT_half]
    have hpow_pos : 0 < X ^ (1 / 800 : ℝ) := Real.rpow_pos_of_pos hX_pos _
    have hstep :
        (2 * X) * (Real.log (2 * X)) ^ 2 / X ^ (1 / 800 : ℝ) ≤
          (2 * X) * (6400 * X ^ (1 / 1600 : ℝ) * Real.log X) / X ^ (1 / 800 : ℝ) := by
      gcongr
    have hexp :
        X * X ^ (1 / 1600 : ℝ) / X ^ (1 / 800 : ℝ) = X ^ ((1 : ℝ) - 1 / 1600) := by
      have h1 : X * X ^ (1 / 1600 : ℝ) = X ^ (1 + 1 / 1600 : ℝ) := by
        rw [Real.rpow_add hX_pos, Real.rpow_one]
      rw [h1, ← Real.rpow_sub hX_pos]
      congr 1; norm_num
    calc (2 * X) * (Real.log (2 * X)) ^ 2 / X ^ (1 / 800 : ℝ)
        ≤ (2 * X) * (6400 * X ^ (1 / 1600 : ℝ) * Real.log X) / X ^ (1 / 800 : ℝ) := hstep
      _ = 12800 * (X * X ^ (1 / 1600 : ℝ) / X ^ (1 / 800 : ℝ)) * Real.log X := by ring
      _ = 12800 * X ^ ((1 : ℝ) - 1 / 1600) * Real.log X := by rw [hexp]
  have hterm2 :
      (2 * X) ^ (15 / 16 : ℝ) * Real.log (2 * X) ≤
        4 * X ^ ((1 : ℝ) - 1 / 1600) * Real.log X := by
    have h2X_pow : (2 * X) ^ (15 / 16 : ℝ) ≤ 2 * X ^ ((1 : ℝ) - 1 / 1600) := by
      rw [Real.mul_rpow (by norm_num) hX_pos.le]
      have h2p : (2 : ℝ) ^ (15 / 16 : ℝ) ≤ 2 := by
        calc (2 : ℝ) ^ (15 / 16 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      have hXp : X ^ (15 / 16 : ℝ) ≤ X ^ ((1 : ℝ) - 1 / 1600) :=
        Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
      gcongr
    calc (2 * X) ^ (15 / 16 : ℝ) * Real.log (2 * X)
        ≤ (2 * X ^ ((1 : ℝ) - 1 / 1600)) * (2 * Real.log X) := by gcongr
      _ = 4 * X ^ ((1 : ℝ) - 1 / 1600) * Real.log X := by ring
  linarith

open scoped MeasureTheory in
private lemma step1_Sfund_asymp
    {C₁ C₂ X T D₁ ε₀ : ℝ} {η : ℝ → ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hX_pos : 0 < X) (hX_ge1 : 1 ≤ X) (hlogX_ge1 : 1 ≤ Real.log X)
    (hε₀ : ε₀ = X ^ (-(1 / 400 : ℝ)))
    (hSMob_bd :
      |SMob X T D₁ η - (∫ u in Set.Ioi (0 : ℝ), η u) * (3 / Real.pi ^ 2) * X| ≤
        C₁ * X ^ (1 - 1 / 800 : ℝ) * Real.log X)
    (hSfund_bd : |SMob X T D₁ η - Sfund X T η| ≤ C₂ * X ^ (97 / 100 : ℝ))
    (hη_int : |(∫ u in Set.Ioi (0 : ℝ), η u) - 1 / 2| ≤ ε₀) :
    |Sfund X T η - 3 / (2 * Real.pi ^ 2) * X| ≤
      (C₂ + C₁ + 3 / Real.pi ^ 2) * X ^ ((1 : ℝ) - 1 / 1600) * Real.log X := by
  have hlogX_nonneg : 0 ≤ Real.log X := by linarith
  have hpow_nn : 0 ≤ X ^ ((1 : ℝ) - 1 / 1600) := Real.rpow_nonneg hX_pos.le _
  have hpow_97 : X ^ (97 / 100 : ℝ) ≤ X ^ ((1 : ℝ) - 1 / 1600) * Real.log X := by
    have hp : X ^ (97 / 100 : ℝ) ≤ X ^ ((1 : ℝ) - 1 / 1600) :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
    nlinarith
  have hpow_800 :
      X ^ (1 - 1 / 800 : ℝ) * Real.log X ≤ X ^ ((1 : ℝ) - 1 / 1600) * Real.log X := by
    have hp : X ^ (1 - 1 / 800 : ℝ) ≤ X ^ ((1 : ℝ) - 1 / 1600) :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
    exact mul_le_mul_of_nonneg_right hp hlogX_nonneg
  have hmain_diff :
      |(∫ u in Set.Ioi (0 : ℝ), η u) * (3 / Real.pi ^ 2) * X - 3 / (2 * Real.pi ^ 2) * X| ≤
        (3 / Real.pi ^ 2) * X ^ ((1 : ℝ) - 1 / 1600) * Real.log X := by
    have hfactor :
        (∫ u in Set.Ioi (0 : ℝ), η u) * (3 / Real.pi ^ 2) * X - 3 / (2 * Real.pi ^ 2) * X =
          ((∫ u in Set.Ioi (0 : ℝ), η u) - 1 / 2) * ((3 / Real.pi ^ 2) * X) := by ring
    have hcoef_nn : 0 ≤ (3 / Real.pi ^ 2) * X := by positivity
    rw [hfactor, abs_mul, abs_of_nonneg hcoef_nn]
    have hεX : ε₀ * X ≤ X ^ ((1 : ℝ) - 1 / 1600) * Real.log X := by
      have hmul : ε₀ * X = X ^ ((1 : ℝ) - 1 / 400) := by
        rw [hε₀, show (1 : ℝ) - 1 / 400 = -(1 / 400 : ℝ) + 1 by ring,
          Real.rpow_add hX_pos, Real.rpow_one]
      have hp : X ^ ((1 : ℝ) - 1 / 400) ≤ X ^ ((1 : ℝ) - 1 / 1600) :=
        Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
      rw [hmul]
      nlinarith
    have h1 := mul_le_mul_of_nonneg_right hη_int hcoef_nn
    have hpi : 0 ≤ 3 / Real.pi ^ 2 := by positivity
    nlinarith
  have htri1 := abs_sub_le (Sfund X T η) (SMob X T D₁ η) (3 / (2 * Real.pi ^ 2) * X)
  have htri2 := abs_sub_le (SMob X T D₁ η)
    ((∫ u in Set.Ioi (0 : ℝ), η u) * (3 / Real.pi ^ 2) * X) (3 / (2 * Real.pi ^ 2) * X)
  rw [abs_sub_comm (Sfund X T η) (SMob X T D₁ η)] at htri1
  have hA : |SMob X T D₁ η - Sfund X T η| ≤ C₂ * (X ^ ((1 : ℝ) - 1 / 1600) * Real.log X) :=
    le_trans hSfund_bd (mul_le_mul_of_nonneg_left hpow_97 hC₂.le)
  have hB :
      |SMob X T D₁ η - (∫ u in Set.Ioi (0 : ℝ), η u) * (3 / Real.pi ^ 2) * X| ≤
        C₁ * (X ^ ((1 : ℝ) - 1 / 1600) * Real.log X) :=
    le_trans (by linarith [hSMob_bd]) (mul_le_mul_of_nonneg_left hpow_800 hC₁.le)
  linarith

private lemma pointwise_cm_bound
    {C₀ Cψ Cdeg X T : ℝ} {D : ℕ}
    (hC₀ : 0 < C₀) (hCψ : 0 < Cψ) (hCdeg : 0 < Cdeg)
    (hX_pos : 0 < X) (hX_ge1 : 1 ≤ X) (hlogX_ge1 : 1 ≤ Real.log X)
    (hT : T = X ^ (1 / 400 : ℝ)) (hT8 : 8 ≤ T)
    (hDfund : IsNegFundDisc D) (hDneg : IsNegDisc D) (hD_gt4 : 4 < D)
    (hEis_sub : ∀ z : UpperHalfPlane, z ∈ fundDom → z.im < 2 * T →
      |eisenstein T z - 1| ≤ C₀ * Real.sqrt (z.im / T) * Real.log (2 + T / z.im))
    (hEis_unif : ∀ z : UpperHalfPlane, 0 ≤ eisenstein T z ∧ eisenstein T z ≤ Cψ)
    (hEdeg_le : ∀ c : ClassGroup (quadInt D), c ∈ cl3Subgroup D → c ≠ 1 →
      Edeg T D c ≤ Cdeg / T)
    (c : ClassGroup (quadInt D)) (hc_mem : c ∈ cl3Subgroup D) (hc_ne : c ≠ 1) :
    |eisenstein T (cmPointMax D c) ^ 2 - Edeg T D c - 1| ≤
      (2 * (Cψ + 1) * C₀ + Cdeg) * X ^ (-(1 / 1600 : ℝ)) * Real.log X +
        (Cψ ^ 2 + 1) * (if T ^ (1 / 2 : ℝ) < (cmPointMax D c).im then (1 : ℝ) else 0) := by
  have hT_pos : 0 < T := by linarith
  have hlogX_nonneg : 0 ≤ Real.log X := by linarith
  set z : UpperHalfPlane := cmPointMax D c
  have hE_unif := hEis_unif z
  have hEd_props := global_unfolding.2.1 T hT_pos D hDfund hD_gt4 c hc_mem hc_ne
  by_cases him : T ^ (1 / 2 : ℝ) < z.im
  · rw [if_pos him, mul_one]
    have hE_sq : eisenstein T z ^ 2 ≤ Cψ ^ 2 :=
      pow_le_pow_left₀ hE_unif.1 hE_unif.2 2
    have habs : |eisenstein T z ^ 2 - Edeg T D c - 1| ≤ Cψ ^ 2 + 1 := by
      rw [abs_le]
      constructor <;> linarith [sq_nonneg Cψ, hEd_props.1, hEd_props.2.1, hE_sq]
    have hnonneg :
        0 ≤ (2 * (Cψ + 1) * C₀ + Cdeg) * X ^ (-(1 / 1600 : ℝ)) * Real.log X := by
      positivity
    linarith
  · rw [if_neg him, mul_zero, add_zero]
    push_neg at him
    have hz_fund : z ∈ fundDom :=
      (((reducedForm_unique D hDneg).2.2 hDfund).2.2.2.1 c).2.1
    have hz_im_ge : Real.sqrt 3 / 2 ≤ z.im :=
      (eisenstein_sl2_invariant T hT_pos z).2.2.2.2 hz_fund
    have hz_im_lt : z.im < 2 * T := by
      have hThalf_le : T ^ (1 / 2 : ℝ) ≤ T := by
        calc T ^ (1 / 2 : ℝ) ≤ T ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = T := Real.rpow_one T
      linarith
    have hsub := hEis_sub z hz_fund hz_im_lt
    have hsqrt_le : Real.sqrt (z.im / T) ≤ X ^ (-(1 / 1600 : ℝ)) :=
      sqrt_im_div_T_le hX_pos hT him
    have hlog_le : Real.log (2 + T / z.im) ≤ 2 * Real.log X :=
      log_two_add_T_div_im_le hX_pos hlogX_nonneg hT hT8 hz_im_ge
    have hlog_pos : 0 ≤ Real.log (2 + T / z.im) := by
      apply Real.log_nonneg
      have : 0 ≤ T / z.im := div_nonneg hT_pos.le z.im_pos.le
      linarith
    have hsub_le :
        |eisenstein T z - 1| ≤ C₀ * X ^ (-(1 / 1600 : ℝ)) * (2 * Real.log X) := by
      calc |eisenstein T z - 1|
          ≤ C₀ * Real.sqrt (z.im / T) * Real.log (2 + T / z.im) := hsub
        _ ≤ C₀ * X ^ (-(1 / 1600 : ℝ)) * (2 * Real.log X) := by gcongr
    have hsq_sub :
        |eisenstein T z ^ 2 - 1| ≤
          (2 * (Cψ + 1) * C₀) * X ^ (-(1 / 1600 : ℝ)) * Real.log X := by
      have hfac : eisenstein T z ^ 2 - 1 = (eisenstein T z + 1) * (eisenstein T z - 1) := by
        ring
      have hEp1_nn : 0 ≤ eisenstein T z + 1 := by linarith [hE_unif.1]
      rw [hfac, abs_mul, abs_of_nonneg hEp1_nn]
      calc (eisenstein T z + 1) * |eisenstein T z - 1|
          ≤ (Cψ + 1) * (C₀ * X ^ (-(1 / 1600 : ℝ)) * (2 * Real.log X)) := by
            gcongr; linarith [hE_unif.2]
        _ = (2 * (Cψ + 1) * C₀) * X ^ (-(1 / 1600 : ℝ)) * Real.log X := by ring
    have hdeg_le :
        |Edeg T D c| ≤ Cdeg * X ^ (-(1 / 1600 : ℝ)) * Real.log X := by
      rw [abs_of_nonneg hEd_props.1]
      have h1 := hEdeg_le c hc_mem hc_ne
      have hinvT : T⁻¹ ≤ X ^ (-(1 / 1600 : ℝ)) * Real.log X := by
        have hinv_eq : T⁻¹ = X ^ (-(1 / 400 : ℝ)) := by
          rw [hT, Real.rpow_neg hX_pos.le]
        rw [hinv_eq]
        have hp : X ^ (-(1 / 400 : ℝ)) ≤ X ^ (-(1 / 1600 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
        have hnn : 0 ≤ X ^ (-(1 / 1600 : ℝ)) := Real.rpow_nonneg hX_pos.le _
        nlinarith
      calc Edeg T D c ≤ Cdeg / T := h1
        _ = Cdeg * T⁻¹ := div_eq_mul_inv _ _
        _ ≤ Cdeg * (X ^ (-(1 / 1600 : ℝ)) * Real.log X) := by gcongr
        _ = Cdeg * X ^ (-(1 / 1600 : ℝ)) * Real.log X := by ring
    have htri_pt :
        |eisenstein T z ^ 2 - Edeg T D c - 1| ≤
          |eisenstein T z ^ 2 - 1| + |Edeg T D c| := by
      rw [show eisenstein T z ^ 2 - Edeg T D c - 1 = (eisenstein T z ^ 2 - 1) - Edeg T D c by ring]
      exact abs_sub _ _
    linarith

open Classical in
private lemma single_disc_unfolding_bound
    {C₀ Cψ Cdeg X T : ℝ} {η : ℝ → ℝ} {d : ℤ}
    (hC₀ : 0 < C₀) (hCψ : 0 < Cψ) (hCdeg : 0 < Cdeg)
    (hX_pos : 0 < X) (hX_ge1 : 1 ≤ X) (hlogX_ge1 : 1 ≤ Real.log X)
    (hT : T = X ^ (1 / 400 : ℝ)) (hT8 : 8 ≤ T)
    (h4lt : (4 : ℝ) < (1 / 4 : ℝ) * X)
    (hη_bounds : ∀ u : ℝ, 0 ≤ η u ∧ η u ≤ 1)
    (hη_zero : ∀ u : ℝ, u ∉ Set.Icc (1 / 4 : ℝ) 2 → η u = 0)
    (hEis_sub : ∀ z : UpperHalfPlane, z ∈ fundDom → z.im < 2 * T →
      |eisenstein T z - 1| ≤ C₀ * Real.sqrt (z.im / T) * Real.log (2 + T / z.im))
    (hEis_unif : ∀ z : UpperHalfPlane, 0 ≤ eisenstein T z ∧ eisenstein T z ≤ Cψ)
    (hEdeg_le : ∀ (D : ℕ), IsNegFundDisc D → 4 < D →
      ∀ c : ClassGroup (quadInt D), c ∈ cl3Subgroup D → c ≠ 1 → Edeg T D c ≤ Cdeg / T)
    (hd : d ∈ FMinus (2 * X)) :
    |η ((d.natAbs : ℝ) / X) *
        ((∑' c : {x : ClassGroup (quadInt d.natAbs) // x ∈ cl3Subgroup d.natAbs ∧ x ≠ 1},
            (eisenstein T (cmPointMax d.natAbs c.1) ^ 2 - Edeg T d.natAbs c.1)) -
          ((Nat.card (cl3Subgroup d.natAbs) : ℝ) - 1))| ≤
      (Nat.card (cl3Subgroup d.natAbs) : ℝ) *
        ((2 * (Cψ + 1) * C₀ + Cdeg) * X ^ (-(1 / 1600 : ℝ)) * Real.log X) +
      (Cψ ^ 2 + 1) * (Nat.card {c : ClassGroup (quadInt d.natAbs) //
        c ∈ cl3Subgroup d.natAbs ∧ c ≠ 1 ∧
        T ^ (1 / 2 : ℝ) < (cmPointMax d.natAbs c).im} : ℝ) := by
  by_cases hη0 : η ((d.natAbs : ℝ) / X) = 0
  · rw [hη0, zero_mul, abs_zero]
    have hlogX_nn : 0 ≤ Real.log X := by linarith
    positivity
  · obtain ⟨hDfund, hDneg, _⟩ := isNegFundDisc_and_isNegDisc_of_mem_FMinus hd
    have hmem_Icc : (d.natAbs : ℝ) / X ∈ Set.Icc (1 / 4 : ℝ) 2 := by
      by_contra hnot
      exact hη0 (hη_zero _ hnot)
    have hD_gt4_real : (4 : ℝ) < (d.natAbs : ℝ) := by
      have hlo : (1 / 4 : ℝ) * X ≤ (d.natAbs : ℝ) := by
        have := hmem_Icc.1
        rw [le_div_iff₀ hX_pos] at this
        linarith
      linarith
    have hD_gt4 : 4 < d.natAbs := by exact_mod_cast hD_gt4_real
    have : Finite (ClassGroup (quadInt d.natAbs)) := (N3Tot_eq_half_sum.1 _ hDfund).1
    let S := {x : ClassGroup (quadInt d.natAbs) // x ∈ cl3Subgroup d.natAbs ∧ x ≠ 1}
    have : Fintype S := Fintype.ofFinite S
    rw [tsum_fintype, ← card_cl3_ne_one_eq d.natAbs hDfund]
    have hcard_sum : (Nat.card S : ℝ) = ∑ _c : S, (1 : ℝ) := by
      simp [Nat.card_eq_fintype_card]
    rw [hcard_sum, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (hη_bounds _).1]
    have hle1 :
        η ((d.natAbs : ℝ) / X) *
          |∑ c : S, (eisenstein T (cmPointMax d.natAbs c.1) ^ 2 -
              Edeg T d.natAbs c.1 - 1)| ≤
          |∑ c : S, (eisenstein T (cmPointMax d.natAbs c.1) ^ 2 -
              Edeg T d.natAbs c.1 - 1)| :=
      mul_le_of_le_one_left (abs_nonneg _) (hη_bounds _).2
    let K₁ : ℝ := 2 * (Cψ + 1) * C₀ + Cdeg
    let K₂ : ℝ := Cψ ^ 2 + 1
    have hpt :
        ∀ c : S,
          |eisenstein T (cmPointMax d.natAbs c.1) ^ 2 - Edeg T d.natAbs c.1 - 1| ≤
            K₁ * X ^ (-(1 / 1600 : ℝ)) * Real.log X +
              K₂ * (if T ^ (1 / 2 : ℝ) < (cmPointMax d.natAbs c.1).im then (1 : ℝ) else 0) :=
      fun c => pointwise_cm_bound hC₀ hCψ hCdeg hX_pos hX_ge1 hlogX_ge1 hT hT8
        hDfund hDneg hD_gt4 hEis_sub hEis_unif (hEdeg_le d.natAbs hDfund hD_gt4)
        c.1 c.2.1 c.2.2
    have hlogX_nn : 0 ≤ Real.log X := by linarith
    have hK₁_nn : 0 ≤ K₁ * X ^ (-(1 / 1600 : ℝ)) * Real.log X := by positivity
    have hcard_le :
        ((Nat.card (cl3Subgroup d.natAbs) : ℝ) - 1) ≤ (Nat.card (cl3Subgroup d.natAbs) : ℝ) := by
      linarith
    have hsum_le :
        ∑ c : S, |eisenstein T (cmPointMax d.natAbs c.1) ^ 2 - Edeg T d.natAbs c.1 - 1| ≤
          (Nat.card (cl3Subgroup d.natAbs) : ℝ) *
            (K₁ * X ^ (-(1 / 1600 : ℝ)) * Real.log X) +
          K₂ * (Nat.card {c : ClassGroup (quadInt d.natAbs) //
            c ∈ cl3Subgroup d.natAbs ∧ c ≠ 1 ∧
            T ^ (1 / 2 : ℝ) < (cmPointMax d.natAbs c).im} : ℝ) := by
      calc ∑ c : S, |eisenstein T (cmPointMax d.natAbs c.1) ^ 2 - Edeg T d.natAbs c.1 - 1|
          ≤ ∑ c : S, (K₁ * X ^ (-(1 / 1600 : ℝ)) * Real.log X +
              K₂ * (if T ^ (1 / 2 : ℝ) < (cmPointMax d.natAbs c.1).im then (1 : ℝ) else 0)) :=
            Finset.sum_le_sum (fun c _ => hpt c)
        _ = (Nat.card S : ℝ) * (K₁ * X ^ (-(1 / 1600 : ℝ)) * Real.log X) +
              K₂ * ∑ c : S,
                (if T ^ (1 / 2 : ℝ) < (cmPointMax d.natAbs c.1).im then (1 : ℝ) else 0) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              ← Nat.card_eq_fintype_card, ← Finset.mul_sum]
        _ = ((Nat.card (cl3Subgroup d.natAbs) : ℝ) - 1) *
              (K₁ * X ^ (-(1 / 1600 : ℝ)) * Real.log X) +
            K₂ * (Nat.card {c : ClassGroup (quadInt d.natAbs) //
              c ∈ cl3Subgroup d.natAbs ∧ c ≠ 1 ∧
              T ^ (1 / 2 : ℝ) < (cmPointMax d.natAbs c).im} : ℝ) := by
            rw [card_cl3_ne_one_eq d.natAbs hDfund, sum_cuspidal_indicator_eq d.natAbs T]
        _ ≤ (Nat.card (cl3Subgroup d.natAbs) : ℝ) *
              (K₁ * X ^ (-(1 / 1600 : ℝ)) * Real.log X) +
            K₂ * (Nat.card {c : ClassGroup (quadInt d.natAbs) //
              c ∈ cl3Subgroup d.natAbs ∧ c ≠ 1 ∧
              T ^ (1 / 2 : ℝ) < (cmPointMax d.natAbs c).im} : ℝ) := by
            gcongr
    exact le_trans hle1 (le_trans (Finset.abs_sum_le_sum_abs _ _) hsum_le)

open Classical in
private lemma step2_unfolding_diff_bound
    {C₀ Cψ Cdeg Cap Ccusp X T : ℝ} {η : ℝ → ℝ}
    (hC₀ : 0 < C₀) (hCψ : 0 < Cψ) (hCdeg : 0 < Cdeg)
    (hCap : 0 < Cap) (hCcusp : 0 < Ccusp)
    (hX8 : (8 : ℝ) ≤ X) (hlogX_ge1 : 1 ≤ Real.log X)
    (hT : T = X ^ (1 / 400 : ℝ)) (hT8 : 8 ≤ T)
    (hmax_lt : max (4 : ℝ) (16 * T ^ 2) < (1 / 4 : ℝ) * X)
    (hη_bounds : ∀ u : ℝ, 0 ≤ η u ∧ η u ≤ 1)
    (hη_zero : ∀ u : ℝ, u ∉ Set.Icc (1 / 4 : ℝ) 2 → η u = 0)
    (hEis_sub : ∀ z : UpperHalfPlane, z ∈ fundDom → z.im < 2 * T →
      |eisenstein T z - 1| ≤ C₀ * Real.sqrt (z.im / T) * Real.log (2 + T / z.im))
    (hEis_unif : ∀ z : UpperHalfPlane, 0 ≤ eisenstein T z ∧ eisenstein T z ≤ Cψ)
    (hEdeg_le : ∀ (D : ℕ), IsNegFundDisc D → 4 < D →
      ∀ c : ClassGroup (quadInt D), c ∈ cl3Subgroup D → c ≠ 1 → Edeg T D c ≤ Cdeg / T)
    (hAp : ∑ d ∈ FMinus (2 * X), (Nat.card (cl3Subgroup d.natAbs) : ℝ) ≤ Cap * (2 * X))
    (hCu :
      ∑ d ∈ FMinus (2 * X),
        (Nat.card {c : ClassGroup (quadInt d.natAbs) //
          c ∈ cl3Subgroup d.natAbs ∧ c ≠ 1 ∧
          T ^ (1 / 2 : ℝ) < (cmPointMax d.natAbs c).im} : ℝ) ≤
        Ccusp * ((2 * X) * (Real.log (2 * X)) ^ 2 / T ^ (1 / 2 : ℝ) +
          (2 * X) ^ (15 / 16 : ℝ) * Real.log (2 * X))) :
    |Sfund X T η -
      ∑ d ∈ FMinus (2 * X),
        η ((d.natAbs : ℝ) / X) * ((Nat.card (cl3Subgroup d.natAbs) : ℝ) - 1)| ≤
      (2 * Cap * (2 * (Cψ + 1) * C₀ + Cdeg) + 12804 * (Cψ ^ 2 + 1) * Ccusp) *
        X ^ ((1 : ℝ) - 1 / 1600) * Real.log X := by
  have hX_pos : 0 < X := by linarith
  have hX_ge1 : 1 ≤ X := by linarith
  have hT4 : 4 ≤ T := by linarith
  have hlogX_nn : 0 ≤ Real.log X := by linarith
  have h4lt : (4 : ℝ) < (1 / 4 : ℝ) * X := lt_of_le_of_lt (le_max_left _ _) hmax_lt
  have hUnf :
      Sfund X T η =
        ∑ d ∈ FMinus (2 * X),
          η ((d.natAbs : ℝ) / X) *
            (∑' c : {x : ClassGroup (quadInt d.natAbs) // x ∈ cl3Subgroup d.natAbs ∧ x ≠ 1},
              (eisenstein T (cmPointMax d.natAbs c.1) ^ 2 - Edeg T d.natAbs c.1)) :=
    global_unfolding.1 X T (1 / 4) 2 η hX_pos hT4 (by norm_num) (by norm_num) hmax_lt
      (fun u => (hη_bounds u).1) hη_zero
  rw [hUnf, ← Finset.sum_sub_distrib]
  have hrew :
      ∑ d ∈ FMinus (2 * X),
        (η ((d.natAbs : ℝ) / X) *
            (∑' c : {x : ClassGroup (quadInt d.natAbs) // x ∈ cl3Subgroup d.natAbs ∧ x ≠ 1},
              (eisenstein T (cmPointMax d.natAbs c.1) ^ 2 - Edeg T d.natAbs c.1)) -
          η ((d.natAbs : ℝ) / X) * ((Nat.card (cl3Subgroup d.natAbs) : ℝ) - 1)) =
        ∑ d ∈ FMinus (2 * X),
          η ((d.natAbs : ℝ) / X) *
            ((∑' c : {x : ClassGroup (quadInt d.natAbs) // x ∈ cl3Subgroup d.natAbs ∧ x ≠ 1},
                (eisenstein T (cmPointMax d.natAbs c.1) ^ 2 - Edeg T d.natAbs c.1)) -
              ((Nat.card (cl3Subgroup d.natAbs) : ℝ) - 1)) :=
    Finset.sum_congr rfl fun d _ => (mul_sub _ _ _).symm
  rw [hrew]
  let K₁ : ℝ := 2 * (Cψ + 1) * C₀ + Cdeg
  let K₂ : ℝ := Cψ ^ 2 + 1
  have h1 :
      |∑ d ∈ FMinus (2 * X),
        η ((d.natAbs : ℝ) / X) *
          ((∑' c : {x : ClassGroup (quadInt d.natAbs) // x ∈ cl3Subgroup d.natAbs ∧ x ≠ 1},
              (eisenstein T (cmPointMax d.natAbs c.1) ^ 2 - Edeg T d.natAbs c.1)) -
            ((Nat.card (cl3Subgroup d.natAbs) : ℝ) - 1))| ≤
      (∑ d ∈ FMinus (2 * X), (Nat.card (cl3Subgroup d.natAbs) : ℝ)) *
        (K₁ * X ^ (-(1 / 1600 : ℝ)) * Real.log X) +
      K₂ * ∑ d ∈ FMinus (2 * X),
        (Nat.card {c : ClassGroup (quadInt d.natAbs) //
          c ∈ cl3Subgroup d.natAbs ∧ c ≠ 1 ∧
          T ^ (1 / 2 : ℝ) < (cmPointMax d.natAbs c).im} : ℝ) := by
    calc _ ≤ ∑ d ∈ FMinus (2 * X),
            |η ((d.natAbs : ℝ) / X) *
              ((∑' c : {x : ClassGroup (quadInt d.natAbs) // x ∈ cl3Subgroup d.natAbs ∧ x ≠ 1},
                  (eisenstein T (cmPointMax d.natAbs c.1) ^ 2 - Edeg T d.natAbs c.1)) -
                ((Nat.card (cl3Subgroup d.natAbs) : ℝ) - 1))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ FMinus (2 * X),
            ((Nat.card (cl3Subgroup d.natAbs) : ℝ) *
              (K₁ * X ^ (-(1 / 1600 : ℝ)) * Real.log X) +
            K₂ * (Nat.card {c : ClassGroup (quadInt d.natAbs) //
              c ∈ cl3Subgroup d.natAbs ∧ c ≠ 1 ∧
              T ^ (1 / 2 : ℝ) < (cmPointMax d.natAbs c).im} : ℝ)) :=
          Finset.sum_le_sum fun d hd =>
            single_disc_unfolding_bound hC₀ hCψ hCdeg hX_pos hX_ge1 hlogX_ge1 hT hT8 h4lt
              hη_bounds hη_zero hEis_sub hEis_unif hEdeg_le hd
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  have hap :
      (∑ d ∈ FMinus (2 * X), (Nat.card (cl3Subgroup d.natAbs) : ℝ)) *
        (K₁ * X ^ (-(1 / 1600 : ℝ)) * Real.log X) ≤
        (2 * Cap * K₁) * X ^ ((1 : ℝ) - 1 / 1600) * Real.log X := by
    have hexp : X * X ^ (-(1 / 1600 : ℝ)) = X ^ ((1 : ℝ) - 1 / 1600) := by
      rw [show (1 : ℝ) - 1 / 1600 = 1 + -(1 / 1600 : ℝ) by ring,
        Real.rpow_add hX_pos, Real.rpow_one]
    have hK₁_nn : 0 ≤ K₁ * X ^ (-(1 / 1600 : ℝ)) * Real.log X := by positivity
    calc (∑ d ∈ FMinus (2 * X), (Nat.card (cl3Subgroup d.natAbs) : ℝ)) *
          (K₁ * X ^ (-(1 / 1600 : ℝ)) * Real.log X)
        ≤ (Cap * (2 * X)) * (K₁ * X ^ (-(1 / 1600 : ℝ)) * Real.log X) :=
          mul_le_mul_of_nonneg_right hAp hK₁_nn
      _ = (2 * Cap * K₁) * (X * X ^ (-(1 / 1600 : ℝ))) * Real.log X := by ring
      _ = (2 * Cap * K₁) * X ^ ((1 : ℝ) - 1 / 1600) * Real.log X := by rw [hexp]
  have hcu :
      K₂ * ∑ d ∈ FMinus (2 * X),
        (Nat.card {c : ClassGroup (quadInt d.natAbs) //
          c ∈ cl3Subgroup d.natAbs ∧ c ≠ 1 ∧
          T ^ (1 / 2 : ℝ) < (cmPointMax d.natAbs c).im} : ℝ) ≤
        (12804 * K₂ * Ccusp) * X ^ ((1 : ℝ) - 1 / 1600) * Real.log X := by
    have hcr := cuspidal_rhs_le hX8 hT
    have hK₂_nn : 0 ≤ K₂ := by positivity
    calc K₂ * ∑ d ∈ FMinus (2 * X),
          (Nat.card {c : ClassGroup (quadInt d.natAbs) //
            c ∈ cl3Subgroup d.natAbs ∧ c ≠ 1 ∧
            T ^ (1 / 2 : ℝ) < (cmPointMax d.natAbs c).im} : ℝ)
        ≤ K₂ * (Ccusp * ((2 * X) * (Real.log (2 * X)) ^ 2 / T ^ (1 / 2 : ℝ) +
            (2 * X) ^ (15 / 16 : ℝ) * Real.log (2 * X))) :=
          mul_le_mul_of_nonneg_left hCu hK₂_nn
      _ ≤ K₂ * (Ccusp * (12804 * X ^ ((1 : ℝ) - 1 / 1600) * Real.log X)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcr hCcusp.le) hK₂_nn
      _ = (12804 * K₂ * Ccusp) * X ^ ((1 : ℝ) - 1 / 1600) * Real.log X := by ring
  linarith

open scoped MeasureTheory in
theorem dyadic_three_torsion_asymp :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, X1 ≤ X →
      |(∑ d ∈ (FMinus X).filter (fun d : ℤ => X / 2 < (d.natAbs : ℝ) ∧ (d.natAbs : ℝ) ≤ X),
          ((Nat.card (cl3Subgroup d.natAbs) : ℝ) - 1)) -
        3 / (2 * Real.pi ^ 2) * X| ≤
        C * X ^ ((1 : ℝ) - 1 / 1600) * Real.log X := by
  have hB : ∀ j : ℕ, 0 ≤ mollifierBound j := fun j =>
    ((dyadicMollifier_props (1 / 8) (by norm_num) le_rfl).1.2.2.2.2.2 j).1
  obtain ⟨C₁, hC₁_pos, hSMob⟩ := SMob_asymp mollifierBound hB
  obtain ⟨C₂, hC₂_pos, hSfund_diff⟩ := SMob_sub_Sfund_bound mollifierBound hB
  obtain ⟨C₀, hC₀_pos, hEis_sub⟩ := eisenstein_sub_one_bound
  obtain ⟨Cψ, hCψ_pos, hEis_unif⟩ := eisenstein_uniform_bound
  obtain ⟨Cdeg, hCdeg_pos, hEdeg_le⟩ := global_unfolding.2.2
  obtain ⟨Cap, hCap_pos, hApriori⟩ := apriori_linear_bound
  obtain ⟨Ccusp, hCcusp_pos, hCusp⟩ := cuspidal_three_torsion_bound
  let C : ℝ :=
    C₂ + C₁ + 3 / Real.pi ^ 2 +
      2 * Cap * (2 * (Cψ + 1) * C₀ + Cdeg) + 12804 * (Cψ ^ 2 + 1) * Ccusp
  refine ⟨C, by positivity, ?_⟩
  intro X hX
  have hX8 : (8 : ℝ) ≤ X :=
    le_trans (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 8) (by norm_num : 400 ≠ 0)) hX
  have hX_pos : 0 < X := by linarith
  have hX_ge1 : 1 ≤ X := by linarith
  have hlogX_ge1 : 1 ≤ Real.log X := by
    have hexp_le : Real.exp 1 ≤ X := le_trans (le_of_lt Real.exp_one_lt_d9) (by linarith)
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp_le
  let T : ℝ := X ^ (1 / 400 : ℝ)
  let D₁ : ℝ := X ^ (1 / 32 : ℝ)
  let B : ℝ := 3 * T ^ (3 / 2 : ℝ) * X ^ (1 / 4 : ℝ)
  let ε₀ : ℝ := X ^ (-(1 / 400 : ℝ))
  have hparams := (sieve_param_bounds X T D₁ B hX rfl rfl rfl).1
  have hT8 : 8 ≤ T := hparams.1
  have hT4 : 4 ≤ T := by linarith
  have hmax_lt : max (4 : ℝ) (16 * T ^ 2) < (1 / 4 : ℝ) * X :=
    max_lt (by linarith [hparams.2.2.2.2.1, hparams.2.2.2.2.2.1]) hparams.2.2.2.2.2.1
  have hε₀_pos : 0 < ε₀ := Real.rpow_pos_of_pos hX_pos _
  have hε₀_le8 : ε₀ ≤ 1 / 8 := by
    have hε₀_eq : ε₀ = T⁻¹ := Real.rpow_neg hX_pos.le (1 / 400 : ℝ)
    rw [hε₀_eq, one_div]
    exact inv_anti₀ (by norm_num) hT8
  have hε₀_le4 : ε₀ ≤ 1 / 4 := by linarith
  have hSmooth :
      ∀ η : ℝ → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) η →
        (∀ u : ℝ, 0 ≤ η u ∧ η u ≤ 1) →
        tsupport η ⊆ Set.Icc (1 / 4 : ℝ) 2 →
        |(∫ u in Set.Ioi (0 : ℝ), η u) - 1 / 2| ≤ ε₀ →
        (∀ (j : ℕ) (u : ℝ), |iteratedDeriv j η u| ≤ mollifierBound j * (ε₀ ^ j)⁻¹) →
        |(∑ d ∈ FMinus (2 * X),
            η ((d.natAbs : ℝ) / X) * ((Nat.card (cl3Subgroup d.natAbs) : ℝ) - 1)) -
          3 / (2 * Real.pi ^ 2) * X| ≤
          C * X ^ ((1 : ℝ) - 1 / 1600) * Real.log X := by
    intro η hη_smooth hη_bounds hη_supp hη_int hη_deriv
    have hη_deriv' :
        ∀ (j : ℕ) (u : ℝ), |iteratedDeriv j η u| ≤ mollifierBound j * ε₀ ^ (-(j : ℤ)) :=
      fun j u => by simpa [zpow_neg, zpow_natCast] using hη_deriv j u
    have hStep1 := step1_Sfund_asymp hC₁_pos hC₂_pos hX_pos hX_ge1 hlogX_ge1 rfl
      (hSMob X T D₁ hX rfl rfl ε₀ le_rfl hε₀_le4 η hη_smooth
        (fun u => (hη_bounds u).1) (fun u => (hη_bounds u).2) hη_supp hη_deriv')
      (hSfund_diff X T D₁ ε₀ hX rfl rfl (le_of_eq (by congr 1; norm_num)) hε₀_le4 η hη_smooth
        hη_bounds hη_supp (fun j u => by simpa [Real.norm_eq_abs] using hη_deriv' j u))
      hη_int
    have hη_zero : ∀ u : ℝ, u ∉ Set.Icc (1 / 4 : ℝ) 2 → η u = 0 := fun u hu => by
      by_contra hne
      exact hu (hη_supp (subset_tsupport η hne))
    have hStep2 := step2_unfolding_diff_bound hC₀_pos hCψ_pos hCdeg_pos hCap_pos hCcusp_pos
      hX8 hlogX_ge1 rfl hT8 hmax_lt hη_bounds hη_zero
      (hEis_sub T hT4) (hEis_unif T hT4) (hEdeg_le T hT4)
      (hApriori (2 * X) (by linarith)) (hCusp (2 * X) T (by linarith) hT4)
    have htri := abs_sub_le
      (∑ d ∈ FMinus (2 * X),
        η ((d.natAbs : ℝ) / X) * ((Nat.card (cl3Subgroup d.natAbs) : ℝ) - 1))
      (Sfund X T η) (3 / (2 * Real.pi ^ 2) * X)
    rw [abs_sub_comm _ (Sfund X T η)] at htri
    dsimp [C]
    linarith
  have hmoll := dyadicMollifier_props ε₀ hε₀_pos hε₀_le8
  have hminus_asymp :=
    hSmooth (etaMinus ε₀) hmoll.2.1.1
      (fun u => ⟨(hmoll.2.1.2.2 u).1,
        le_trans (hmoll.2.1.2.2 u).2.1
          (le_trans (hmoll.2.1.2.2 u).2.2.1 (hmoll.2.1.2.2 u).2.2.2)⟩)
      hmoll.2.2.1.2.1
      (by rw [hmoll.2.2.2.1.1, show (1 / 2 - ε₀) - 1 / 2 = -ε₀ by ring,
            abs_neg, abs_of_pos hε₀_pos])
      (fun j u => (hmoll.2.2.2.2 j u).1)
  have hplus_asymp :=
    hSmooth (etaPlus ε₀) hmoll.2.1.2.1
      (fun u => ⟨le_trans (hmoll.2.1.2.2 u).1
          (le_trans (hmoll.2.1.2.2 u).2.1 (hmoll.2.1.2.2 u).2.2.1),
        (hmoll.2.1.2.2 u).2.2.2⟩)
      hmoll.2.2.1.2.2.2.2
      (by rw [hmoll.2.2.2.1.2, show (1 / 2 + ε₀) - 1 / 2 = ε₀ by ring,
            abs_of_pos hε₀_pos])
      (fun j u => (hmoll.2.2.2.2 j u).2)
  have hterm_nonneg : ∀ d ∈ FMinus (2 * X), 0 ≤ (Nat.card (cl3Subgroup d.natAbs) : ℝ) - 1 := by
    intro d hd
    have hDfund := (isNegFundDisc_and_isNegDisc_of_mem_FMinus hd).1
    have h1 : 1 ≤ Nat.card (cl3Subgroup d.natAbs) := (N3Tot_eq_half_sum.1 _ hDfund).2.2
    have h1R : (1 : ℝ) ≤ (Nat.card (cl3Subgroup d.natAbs) : ℝ) := by exact_mod_cast h1
    linarith
  rw [dyadic_filter_eq_indicator_sum hX_pos (fun d => (Nat.card (cl3Subgroup d.natAbs) : ℝ) - 1)]
  have hle_left :
      ∑ d ∈ FMinus (2 * X),
        etaMinus ε₀ ((d.natAbs : ℝ) / X) * ((Nat.card (cl3Subgroup d.natAbs) : ℝ) - 1) ≤
      ∑ d ∈ FMinus (2 * X),
        Set.indicator (Set.Ioc (1 / 2 : ℝ) 1) (1 : ℝ → ℝ) ((d.natAbs : ℝ) / X) *
          ((Nat.card (cl3Subgroup d.natAbs) : ℝ) - 1) :=
    Finset.sum_le_sum fun d hd =>
      mul_le_mul_of_nonneg_right (hmoll.2.1.2.2 _).2.1 (hterm_nonneg d hd)
  have hle_right :
      ∑ d ∈ FMinus (2 * X),
        Set.indicator (Set.Ioc (1 / 2 : ℝ) 1) (1 : ℝ → ℝ) ((d.natAbs : ℝ) / X) *
          ((Nat.card (cl3Subgroup d.natAbs) : ℝ) - 1) ≤
      ∑ d ∈ FMinus (2 * X),
        etaPlus ε₀ ((d.natAbs : ℝ) / X) * ((Nat.card (cl3Subgroup d.natAbs) : ℝ) - 1) :=
    Finset.sum_le_sum fun d hd =>
      mul_le_mul_of_nonneg_right (hmoll.2.1.2.2 _).2.2.1 (hterm_nonneg d hd)
  rw [abs_le] at hminus_asymp hplus_asymp ⊢
  constructor <;> linarith

end Cl3DhN2Lattice
end
