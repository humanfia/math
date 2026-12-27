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
import Formal.Cl3DhN2Lattice.D_syzygy
import Formal.Cl3DhN2Lattice.D_psi
import Formal.Cl3DhN2Lattice.D_W_Sfund
import Formal.Cl3DhN2Lattice.D_mobius_R
import Formal.Cl3DhN2Lattice.D_sieve
import Formal.Cl3DhN2Lattice.L_disc_factor
import Formal.Cl3DhN2Lattice.L_local_struct_2
import Formal.Cl3DhN2Lattice.L_sieve_params
import Formal.Cl3DhN2Lattice.L_sieve_Emid
import Formal.Cl3DhN2Lattice.L_sieve_caseB
import Formal.Cl3DhN2Lattice.L_sieve_caseC1
import Formal.Cl3DhN2Lattice.L_sieve_caseC2
import Formal.Cl3DhN2Lattice.L_sieve_caseD
import Formal.Cl3DhN2Lattice.D_Dp
import Formal.Cl3DhN2Lattice.D_eisenstein
import Formal.Cl3DhN2Lattice.D_eta_up
import Formal.Cl3DhN2Lattice.D_local_Ip
import Formal.Cl3DhN2Lattice.D_local_U
import Formal.Cl3DhN2Lattice.D_local_quad
import Formal.Cl3DhN2Lattice.D_padic_meas
import Formal.Cl3DhN2Lattice.D_quad_field
import Formal.Cl3DhN2Lattice.D_quad_order
import Formal.Cl3DhN2Lattice.D_reduced_form
import Formal.Cl3DhN2Lattice.D_rescaled
import Formal.Cl3DhN2Lattice.D_valid

set_option maxRecDepth 4000
set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma archWeight_nonneg_of_nonneg (X T : ℝ) (s : ℕ) (η : ℝ → ℝ)
    (hη : ∀ u : ℝ, 0 ≤ η u ∧ η u ≤ 1) (v : Fin 4 → ℝ) :
    0 ≤ archWeight X T s η v := by
  dsimp only [archWeight]
  split_ifs with h
  · dsimp only [psiT, psi]
    have hη_nn : 0 ≤ η (syzygyD v (s : ℝ) / X) := (hη _).1
    have hb1 : 0 ≤ psiBump (T * (Real.sqrt (syzygyD v (s : ℝ)) / (2 * syzygyY v (s : ℝ)))) :=
      psiBump.nonneg
    have hb2 : 0 ≤ psiBump (T * (Real.sqrt (syzygyD v (s : ℝ)) / (2 * syzygyZ v (s : ℝ)))) :=
      psiBump.nonneg
    have hsq : 0 ≤ (T⁻¹ * (Real.pi / (3 * psiNormConst))) ^ 2 := sq_nonneg _
    have hprod : 0 ≤ η (syzygyD v (s : ℝ) / X) *
        ((T⁻¹ * (Real.pi / (3 * psiNormConst))) ^ 2 *
          (psiBump (T * (Real.sqrt (syzygyD v (s : ℝ)) / (2 * syzygyY v (s : ℝ)))) *
           psiBump (T * (Real.sqrt (syzygyD v (s : ℝ)) / (2 * syzygyZ v (s : ℝ)))))) :=
      mul_nonneg hη_nn (mul_nonneg hsq (mul_nonneg hb1 hb2))
    have heq : η (syzygyD v (s : ℝ) / X) *
        (T⁻¹ * (Real.pi / (3 * psiNormConst) *
          psiBump (T * (Real.sqrt (syzygyD v (s : ℝ)) / (2 * syzygyY v (s : ℝ)))))) *
        (T⁻¹ * (Real.pi / (3 * psiNormConst) *
          psiBump (T * (Real.sqrt (syzygyD v (s : ℝ)) / (2 * syzygyZ v (s : ℝ)))))) =
      η (syzygyD v (s : ℝ) / X) *
        ((T⁻¹ * (Real.pi / (3 * psiNormConst))) ^ 2 *
          (psiBump (T * (Real.sqrt (syzygyD v (s : ℝ)) / (2 * syzygyY v (s : ℝ)))) *
           psiBump (T * (Real.sqrt (syzygyD v (s : ℝ)) / (2 * syzygyZ v (s : ℝ)))))) := by ring
    rw [heq]
    exact hprod
  · exact le_rfl

private lemma mem_localFundDisc_two_of_mod {D : ℤ} {D_nat : ℕ}
    (hD_eq : (D_nat : ℤ) = D)
    (hmod : D % 4 = 3 ∨ D % 16 = 4 ∨ D % 16 = 8) :
    (D_nat : PadicInt 2) ∈ localFundDisc 2 := by
  unfold localFundDisc
  rw [if_pos rfl]
  change (∃ k : PadicInt 2, (D_nat : PadicInt 2) = 3 + 4 * k) ∨
    (∃ k : PadicInt 2, (D_nat : PadicInt 2) = 4 + 16 * k) ∨
    (∃ k : PadicInt 2, (D_nat : PadicInt 2) = 8 + 16 * k)
  rcases hmod with h3 | h4 | h8
  · left
    have hk : (D_nat : ℤ) = 3 + 4 * (D / 4) := by omega
    refine ⟨((D / 4 : ℤ) : PadicInt 2), ?_⟩
    have hcast := congrArg (Int.cast : ℤ → PadicInt 2) hk
    push_cast at hcast
    exact hcast
  · right; left
    have hk : (D_nat : ℤ) = 4 + 16 * (D / 16) := by omega
    refine ⟨((D / 16 : ℤ) : PadicInt 2), ?_⟩
    have hcast := congrArg (Int.cast : ℤ → PadicInt 2) hk
    push_cast at hcast
    exact hcast
  · right; right
    have hk : (D_nat : ℤ) = 8 + 16 * (D / 16) := by omega
    refine ⟨((D / 16 : ℤ) : PadicInt 2), ?_⟩
    have hcast := congrArg (Int.cast : ℤ → PadicInt 2) hk
    push_cast at hcast
    exact hcast

private lemma lt_rpow_half_of_three_mul_sq_le {f X D : ℝ}
    (hX : 0 < X) (h1 : 3 * f ^ 2 ≤ D) (h2 : D ≤ 2 * X) :
    f < X ^ (1 / 2 : ℝ) := by
  have hf2_lt : f * f < X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) := by
    have hsq : X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) = X := by
      rw [← Real.rpow_add hX]
      norm_num
    rw [hsq, ← sq]
    linarith
  refine lt_of_not_ge fun hge => ?_
  have hle : X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) ≤ f * f :=
    mul_self_le_mul_self (Real.rpow_nonneg hX.le _) hge
  linarith

private lemma le_sum5_0 {a b c1 c2 d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hd : 0 ≤ d) :
    0 ≤ a + b + c1 + c2 + d := by linarith

private lemma le_sum5_1 {w a b c1 c2 d : ℝ} (hw : w ≤ a)
    (hb : 0 ≤ b) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hd : 0 ≤ d) :
    w ≤ a + b + c1 + c2 + d := by linarith

private lemma le_sum5_2 {w a b c1 c2 d : ℝ} (hw : w ≤ b)
    (ha : 0 ≤ a) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hd : 0 ≤ d) :
    w ≤ a + b + c1 + c2 + d := by linarith

private lemma le_sum5_3 {w a b c1 c2 d : ℝ} (hw : w ≤ c1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc2 : 0 ≤ c2) (hd : 0 ≤ d) :
    w ≤ a + b + c1 + c2 + d := by linarith

private lemma le_sum5_4 {w a b c1 c2 d : ℝ} (hw : w ≤ c2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc1 : 0 ≤ c1) (hd : 0 ≤ d) :
    w ≤ a + b + c1 + c2 + d := by linarith

private lemma le_sum5_5 {w a b c1 c2 d : ℝ} (hw : w ≤ d)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) :
    w ≤ a + b + c1 + c2 + d := by linarith

open Classical in
private def elargeSummand (X T D₁ : ℝ) (η : ℝ → ℝ) (s : ℕ) (x : Fin 4 → ℤ) : ℝ :=
  let D : ℕ := Int.toNat (Dnum x / (s : ℤ) ^ 6)
  if x ∈ Ubase s ∧ x 0 * x 1 ≠ 0 ∧
      sqFactorBelow D s D₁ = 1 ∧ 1 < sqFactorAbove D s D₁ then
    archWeight X T s η (fun i => (x i : ℝ))
  else
    0

open Classical in
private def emidSummand (X T D₁ : ℝ) (η : ℝ → ℝ) (s : ℕ) (x : Fin 4 → ℤ) : ℝ :=
  ∑ d ∈ (Finset.Ioc ⌊D₁⌋₊ ⌊D₁ ^ 2⌋₊).filter (fun d : ℕ => Nat.Coprime d (2 * s)),
    (ArithmeticFunction.moebius d : ℝ) ^ 2 *
      (if x ∈ Ubase s ∧ (d : ℤ) ^ 2 ∣ Dnum x then
        archWeight X T s η (fun i => (x i : ℝ))
      else
        0)

private def caseBSet (X T : ℝ) (η : ℝ → ℝ) (s : ℕ) : Set (Fin 4 → ℤ) :=
  {x : Fin 4 → ℤ |
    x ∈ Ubase s ∧ x 0 * x 1 ≠ 0 ∧
      0 < archWeight X T s η (fun i => (x i : ℝ)) ∧
      ∃ p : ℕ, Nat.Prime p ∧
        X ^ (1 / 16 : ℝ) < (p : ℝ) ∧ (p : ℝ) < X ^ (1 / 2 : ℝ) ∧
        ¬ p ∣ 2 * s ∧
        (p : ℤ) ^ 2 ∣ Dnum x / (s : ℤ) ^ 6 ∧
        (((p : ℤ) ∣ (x 0 ^ 2 + x 1 * x 2) / (s : ℤ) ^ 2 ∧
            ¬ (p : ℤ) ∣ (x 1 ^ 2 + x 0 * x 3) / (s : ℤ) ^ 2) ∨
         ((p : ℤ) ∣ (x 1 ^ 2 + x 0 * x 3) / (s : ℤ) ^ 2 ∧
            ¬ (p : ℤ) ∣ (x 0 ^ 2 + x 1 * x 2) / (s : ℤ) ^ 2))}

private def caseC1Set (X T : ℝ) (η : ℝ → ℝ) (s : ℕ) : Set (Fin 4 → ℤ) :=
  {v : Fin 4 → ℤ |
    v ∈ Ubase s ∧ v 0 * v 1 ≠ 0 ∧
      0 < archWeight X T s η (fun i => (v i : ℝ)) ∧
      ∃ y z : ℤ,
        (s : ℤ) ^ 2 * y = v 0 ^ 2 + v 1 * v 2 ∧
        (s : ℤ) ^ 2 * z = v 1 ^ 2 + v 0 * v 3 ∧
        ∃ p : ℕ, Nat.Prime p ∧
          X ^ (1 / 16 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ X ^ (1 / 3 : ℝ) ∧
          (p : ℤ) ∣ y ∧ (p : ℤ) ∣ z}

open Classical in
private def caseC2Summand (X T : ℝ) (η : ℝ → ℝ) (s : ℕ) (x : Fin 4 → ℤ) : ℝ :=
  if x ∈ Ubase s ∧ x 0 * x 1 ≠ 0 ∧
      0 < archWeight X T s η (fun i => (x i : ℝ)) ∧
      (∃ p : ℕ, p.Prime ∧
        X ^ (1 / 3 : ℝ) < (p : ℝ) ∧ (p : ℝ) < X ^ (1 / 2 : ℝ) ∧
        (p : ℤ) ^ 2 ∣ (Dnum x / (s : ℤ) ^ 6) ∧
        (p : ℤ) ∣ ((x 0 ^ 2 + x 1 * x 2) / (s : ℤ) ^ 2) ∧
        (p : ℤ) ∣ ((x 1 ^ 2 + x 0 * x 3) / (s : ℤ) ^ 2)) then
    archWeight X T s η (fun i => (x i : ℝ))
  else
    0

private def caseDSet (X T : ℝ) (η : ℝ → ℝ) (s : ℕ) : Set (Fin 4 → ℤ) :=
  {x : Fin 4 → ℤ |
    x ∈ Ubase s ∧
    x 0 * x 1 ≠ 0 ∧
    0 < archWeight X T s η (fun i => (x i : ℝ)) ∧
    ∃ y z D : ℤ,
      y * (s : ℤ) ^ 2 = x 0 ^ 2 + x 1 * x 2 ∧
      z * (s : ℤ) ^ 2 = x 1 ^ 2 + x 0 * x 3 ∧
      D * (s : ℤ) ^ 6 = Dnum x ∧
      ∃ D₀ f : ℕ,
        IsNegFundDisc D₀ ∧
        Odd f ∧
        1 < f ∧
        D = (f : ℤ) ^ 2 * (D₀ : ℤ) ∧
        ∀ p : ℕ, Nat.Prime p → p ∣ f →
          X ^ (1 / 16 : ℝ) < (p : ℝ) ∧
          ¬ ((p : ℤ) ∣ 2 * (s : ℤ) * y * z)}

private lemma emidSummand_nonneg (X T D₁ : ℝ) (η : ℝ → ℝ)
    (hη01 : ∀ u : ℝ, 0 ≤ η u ∧ η u ≤ 1) (s : ℕ) (x : Fin 4 → ℤ) :
    0 ≤ emidSummand X T D₁ η s x := by
  unfold emidSummand
  refine Finset.sum_nonneg fun d _ => mul_nonneg (sq_nonneg _) ?_
  split_ifs
  · exact archWeight_nonneg_of_nonneg X T s η hη01 _
  · exact le_rfl

private lemma caseC2Summand_nonneg (X T : ℝ) (η : ℝ → ℝ)
    (hη01 : ∀ u : ℝ, 0 ≤ η u ∧ η u ≤ 1) (s : ℕ) (x : Fin 4 → ℤ) :
    0 ≤ caseC2Summand X T η s x := by
  unfold caseC2Summand
  split_ifs
  · exact archWeight_nonneg_of_nonneg X T s η hη01 _
  · exact le_rfl

open Classical in
private lemma elargeSummand_le (X T D₁ : ℝ) (hX : X1 ≤ X)
    (hT : T = X ^ (1 / 400 : ℝ)) (hD₁ : D₁ = X ^ (1 / 32 : ℝ))
    (η : ℝ → ℝ) (hη01 : ∀ u : ℝ, 0 ≤ η u ∧ η u ≤ 1)
    (hη_out : ∀ u : ℝ, u ∉ Set.Icc (1 / 4 : ℝ) 2 → η u = 0)
    (s : ℕ) (hs1 : 1 ≤ s) (hs2T : (s : ℝ) < 2 * T) (x : Fin 4 → ℤ) :
    elargeSummand X T D₁ η s x ≤
      emidSummand X T D₁ η s x +
      Set.indicator (caseBSet X T η s) (fun v => archWeight X T s η (fun i => (v i : ℝ))) x +
      Set.indicator (caseC1Set X T η s) (fun v => archWeight X T s η (fun i => (v i : ℝ))) x +
      caseC2Summand X T η s x +
      Set.indicator (caseDSet X T η s) (fun v => archWeight X T s η (fun i => (v i : ℝ))) x := by
  have hA_nn : 0 ≤ emidSummand X T D₁ η s x := emidSummand_nonneg X T D₁ η hη01 s x
  have hB_nn : 0 ≤ Set.indicator (caseBSet X T η s)
      (fun v => archWeight X T s η (fun i => (v i : ℝ))) x :=
    Set.indicator_nonneg (fun _ _ => archWeight_nonneg_of_nonneg X T s η hη01 _) x
  have hC1_nn : 0 ≤ Set.indicator (caseC1Set X T η s)
      (fun v => archWeight X T s η (fun i => (v i : ℝ))) x :=
    Set.indicator_nonneg (fun _ _ => archWeight_nonneg_of_nonneg X T s η hη01 _) x
  have hC2_nn : 0 ≤ caseC2Summand X T η s x := caseC2Summand_nonneg X T η hη01 s x
  have hD_nn : 0 ≤ Set.indicator (caseDSet X T η s)
      (fun v => archWeight X T s η (fun i => (v i : ℝ))) x :=
    Set.indicator_nonneg (fun _ _ => archWeight_nonneg_of_nonneg X T s η hη01 _) x
  dsimp only [elargeSummand]
  split_ifs with hlarge
  · by_cases hW_pos : 0 < archWeight X T s η (fun i => (x i : ℝ))
    · obtain ⟨hx_ubase, hx_v1v2, hR_below, hR_above⟩ := hlarge
      have hX1_pos : (0 : ℝ) < X1 := by unfold X1; positivity
      have hX_pos : (0 : ℝ) < X := lt_of_lt_of_le hX1_pos hX
      have hparams := sieve_param_bounds X T D₁ (3 * T ^ (3 / 2 : ℝ) * X ^ (1 / 4 : ℝ))
        hX hT hD₁ rfl
      have hD₁_gt5 : 5 < D₁ := hparams.1.2.2.1
      have hD₁_nonneg : 0 ≤ D₁ := le_of_lt (lt_trans (by norm_num : (0 : ℝ) < 5) hD₁_gt5)
      have hD₁_sq : D₁ ^ 2 = X ^ (1 / 16 : ℝ) := by
        rw [sq, hD₁, ← Real.rpow_add hX_pos]
        norm_num
      obtain ⟨y, z, _, D, _, _, _, _,
        hyQ, hzQ, _, _, _, _, _, _, hDQ_num,
        _, hD_le_2X, hD_gt4, hD_mod, hD_negdisc,
        hD_odd_s, hDnum_dvd, _⟩ :=
        hparams.2 η s x hη01 hη_out hs1 hs2T hx_ubase hW_pos
      have hsQ_ne0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsZ2_ne0 : (s : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
      have hsZ6_ne0 : (s : ℤ) ^ 6 ≠ 0 := pow_ne_zero 6 (Nat.cast_ne_zero.mpr (by omega))
      have hy_mul : y * (s : ℤ) ^ 2 = x 0 ^ 2 + x 1 * x 2 := by
        unfold syzygyY at hyQ
        dsimp only at hyQ
        have h : (y : ℚ) * (s : ℚ) ^ 2 = (x 0 : ℚ) ^ 2 + (x 1 : ℚ) * (x 2 : ℚ) :=
          (eq_div_iff (pow_ne_zero 2 hsQ_ne0)).mp hyQ
        have h' : ((y * (s : ℤ) ^ 2 : ℤ) : ℚ) = ((x 0 ^ 2 + x 1 * x 2 : ℤ) : ℚ) := by
          push_cast
          exact h
        exact Int.cast_injective h'
      have hy_div : (x 0 ^ 2 + x 1 * x 2) / (s : ℤ) ^ 2 = y := by
        rw [← hy_mul, Int.mul_ediv_cancel _ hsZ2_ne0]
      have hz_mul : z * (s : ℤ) ^ 2 = x 1 ^ 2 + x 0 * x 3 := by
        unfold syzygyZ at hzQ
        dsimp only at hzQ
        have h : (z : ℚ) * (s : ℚ) ^ 2 = (x 1 : ℚ) ^ 2 + (x 0 : ℚ) * (x 3 : ℚ) :=
          (eq_div_iff (pow_ne_zero 2 hsQ_ne0)).mp hzQ
        have h' : ((z * (s : ℤ) ^ 2 : ℤ) : ℚ) = ((x 1 ^ 2 + x 0 * x 3 : ℤ) : ℚ) := by
          push_cast
          exact h
        exact Int.cast_injective h'
      have hz_div : (x 1 ^ 2 + x 0 * x 3) / (s : ℤ) ^ 2 = z := by
        rw [← hz_mul, Int.mul_ediv_cancel _ hsZ2_ne0]
      have hD_mul : D * (s : ℤ) ^ 6 = Dnum x := by
        have h : (D : ℚ) * (s : ℚ) ^ 6 = ((Dnum x : ℤ) : ℚ) :=
          (eq_div_iff (pow_ne_zero 6 hsQ_ne0)).mp hDQ_num
        have h' : ((D * (s : ℤ) ^ 6 : ℤ) : ℚ) = ((Dnum x : ℤ) : ℚ) := by
          push_cast
          exact h
        exact Int.cast_injective h'
      have hD_div : Dnum x / (s : ℤ) ^ 6 = D := by
        rw [← hD_mul, Int.mul_ediv_cancel _ hsZ6_ne0]
      set D_nat : ℕ := Int.toNat (Dnum x / (s : ℤ) ^ 6) with hD_nat_def
      have hD_nat_eq : D_nat = D.toNat := by rw [hD_nat_def, hD_div]
      have hD_cast : (D_nat : ℤ) = D := by
        rw [hD_nat_eq, Int.toNat_of_nonneg (by omega)]
      have hD_nat_ge1 : 1 ≤ D_nat := by omega
      have hD_neg : IsNegDisc D_nat := by
        rw [hD_nat_eq]
        exact hD_negdisc
      have hD_loc2 : (D_nat : PadicInt 2) ∈ localFundDisc 2 :=
        mem_localFundDisc_two_of_mod hD_cast hD_mod
      have hdisc := disc_unique_factorization D_nat hD_nat_ge1
      obtain ⟨⟨f, D₀⟩, ⟨hf_ge1, hD₀_fund, hD_fact⟩, _⟩ := hdisc.2.1 hD_neg
      have hf_odd : Odd f := (hdisc.2.2 f D₀ hf_ge1 hD₀_fund hD_fact).mp hD_loc2
      have hD₀_ge1 : 1 ≤ D₀ := by
        by_contra h
        have h0 : D₀ = 0 := by omega
        rw [h0, mul_zero] at hD_fact
        omega
      have hdisc₀ := disc_unique_factorization D₀ hD₀_ge1
      have hD₀_ge3 : 3 ≤ D₀ := hdisc₀.1.2 hD₀_fund
      have hD₀_sqfree_odd : ∀ p : ℕ, p.Prime → Odd p → ¬ (p ^ 2 ∣ D₀) :=
        (hdisc₀.1.1.mp hD₀_fund).2
      have h3f2_nat : 3 * f ^ 2 ≤ D_nat := by
        calc
          3 * f ^ 2 = f ^ 2 * 3 := mul_comm _ _
          _ ≤ f ^ 2 * D₀ := Nat.mul_le_mul_left (f ^ 2) hD₀_ge3
          _ = D_nat := hD_fact.symm
      have hf_lt_half : (f : ℝ) < X ^ (1 / 2 : ℝ) := by
        have h1 : ((3 * f ^ 2 : ℕ) : ℝ) ≤ (D_nat : ℝ) := Nat.cast_le.mpr h3f2_nat
        push_cast at h1
        have h2 : (D_nat : ℝ) = (D : ℝ) := by exact_mod_cast hD_cast
        rw [h2] at h1
        exact lt_rpow_half_of_three_mul_sq_le hX_pos h1 hD_le_2X
      have hprime_f_props : ∀ p : ℕ, p.Prime → p ∣ f →
          ¬ (p ∣ 2 * s) ∧ Nat.Coprime p (2 * s) ∧
            (p : ℤ) ^ 2 ∣ D ∧ (p : ℤ) ^ 2 ∣ Dnum x ∧
            D₁ < (p : ℝ) ∧ (p : ℝ) < X ^ (1 / 2 : ℝ) := by
        intro p hp hp_dvd
        have hp_ne2 : p ≠ 2 := by
          rintro rfl
          obtain ⟨k1, hk1⟩ := hf_odd
          obtain ⟨k2, hk2⟩ := hp_dvd
          omega
        have hp2_Dnat : p ^ 2 ∣ D_nat := by
          rw [hD_fact]
          exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hp_dvd 2) D₀
        have hp2_D : (p : ℤ) ^ 2 ∣ D := by
          obtain ⟨m, hm⟩ := hp2_Dnat
          refine ⟨(m : ℤ), ?_⟩
          rw [← hD_cast, hm]
          push_cast
          rfl
        have hp_not_2s : ¬ (p ∣ 2 * s) := by
          intro h2s
          rcases hp.dvd_mul.mp h2s with hp2 | hps
          · have hle2 : p ≤ 2 := Nat.le_of_dvd (by omega) hp2
            have hge2 : 2 ≤ p := hp.two_le
            omega
          · exact hD_odd_s p hp hp_ne2 hps hp2_D
        have hp_cop : Nat.Coprime p (2 * s) := hp.coprime_iff_not_dvd.mpr hp_not_2s
        have hgcd_int : Int.gcd (p : ℤ) (2 * (s : ℤ)) = 1 := by
          have heq2s : (2 : ℤ) * (s : ℤ) = ((2 * s : ℕ) : ℤ) := by push_cast; rfl
          rw [heq2s]
          change Nat.gcd (p : ℤ).natAbs ((2 * s : ℕ) : ℤ).natAbs = 1
          simpa only [Int.natAbs_natCast] using hp_cop
        have hp2_Dnum : (p : ℤ) ^ 2 ∣ Dnum x := (hDnum_dvd (p : ℤ) hgcd_int).mpr hp2_D
        have hp_gt_D1 : D₁ < (p : ℝ) := by
          refine lt_of_not_ge fun hle => ?_
          have hp_mem_pf : p ∈ D_nat.primeFactors := by
            refine Nat.mem_primeFactors.mpr ⟨hp, ?_, by omega⟩
            rw [hD_fact]
            exact dvd_mul_of_dvd_left (dvd_trans hp_dvd (dvd_pow_self f (by omega))) D₀
          have hp_mem_filt :
              p ∈ D_nat.primeFactors.filter
                (fun q : ℕ => (q : ℝ) ≤ D₁ ∧ ¬ q ∣ 2 * s ∧ q ^ 2 ∣ D_nat) :=
            Finset.mem_filter.mpr ⟨hp_mem_pf, hle, hp_not_2s, hp2_Dnat⟩
          have hdvd_prod : p ∣ sqFactorBelow D_nat s D₁ :=
            Finset.dvd_prod_of_mem id hp_mem_filt
          rw [hR_below] at hdvd_prod
          exact hp.not_dvd_one hdvd_prod
        have hp_lt_half : (p : ℝ) < X ^ (1 / 2 : ℝ) :=
          lt_of_le_of_lt (Nat.cast_le.mpr (Nat.le_of_dvd hf_ge1 hp_dvd)) hf_lt_half
        exact ⟨hp_not_2s, hp_cop, hp2_D, hp2_Dnum, hp_gt_D1, hp_lt_half⟩
      have hf_gt1 : 1 < f := by
        have hnonempty :
            (D_nat.primeFactors.filter
              (fun p : ℕ => D₁ < (p : ℝ) ∧ ¬ p ∣ 2 * s ∧ p ^ 2 ∣ D_nat)).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          unfold sqFactorAbove at hR_above
          rw [hemp, Finset.prod_empty] at hR_above
          omega
        obtain ⟨p₀, hp₀_mem⟩ := hnonempty
        obtain ⟨hp₀_pf, _, hp₀_not_2s, hp₀_sq⟩ := Finset.mem_filter.mp hp₀_mem
        obtain ⟨hp₀, _, _⟩ := Nat.mem_primeFactors.mp hp₀_pf
        have hp₀_ne2 : p₀ ≠ 2 := by
          rintro rfl
          exact hp₀_not_2s (dvd_mul_right 2 s)
        have hp₀_odd : Odd p₀ := by
          rcases Nat.even_or_odd p₀ with ⟨k, hk⟩ | hodd
          · exfalso
            have h2 : 2 ∣ p₀ := ⟨k, by omega⟩
            rcases (Nat.dvd_prime hp₀).mp h2 with h21 | h2p
            · omega
            · exact hp₀_ne2 h2p.symm
          · exact hodd
        have hp₀_dvd_f : p₀ ∣ f := by
          by_contra hnot
          have hcop : Nat.Coprime (p₀ ^ 2) (f ^ 2) :=
            (hp₀.coprime_iff_not_dvd.mpr hnot).pow 2 2
          rw [hD_fact] at hp₀_sq
          exact hD₀_sqfree_odd p₀ hp₀ hp₀_odd (hcop.dvd_of_dvd_mul_left hp₀_sq)
        have h2le : 2 ≤ p₀ := hp₀.two_le
        have hp₀_le_f : p₀ ≤ f := Nat.le_of_dvd hf_ge1 hp₀_dvd_f
        omega
      by_cases hCaseA_cond : ∃ p : ℕ, p.Prime ∧ p ∣ f ∧ (p : ℝ) ≤ X ^ (1 / 16 : ℝ)
      · obtain ⟨p, hp, hp_dvd, hp_le16⟩ := hCaseA_cond
        obtain ⟨_, hp_cop, _, hp2_Dnum, hp_gt_D1, _⟩ := hprime_f_props p hp hp_dvd
        have hp_Ioc : p ∈ Finset.Ioc ⌊D₁⌋₊ ⌊D₁ ^ 2⌋₊ :=
          Finset.mem_Ioc.mpr ⟨(Nat.floor_lt hD₁_nonneg).mpr hp_gt_D1,
            Nat.le_floor (hD₁_sq.symm ▸ hp_le16)⟩
        have hp_Dmid : p ∈ (Finset.Ioc ⌊D₁⌋₊ ⌊D₁ ^ 2⌋₊).filter
            (fun d : ℕ => Nat.Coprime d (2 * s)) :=
          Finset.mem_filter.mpr ⟨hp_Ioc, hp_cop⟩
        have hsingle : archWeight X T s η (fun i => (x i : ℝ)) ≤ emidSummand X T D₁ η s x := by
          unfold emidSummand
          let g : ℕ → ℝ := fun d =>
            (ArithmeticFunction.moebius d : ℝ) ^ 2 *
              (if x ∈ Ubase s ∧ (d : ℤ) ^ 2 ∣ Dnum x then
                archWeight X T s η (fun i => (x i : ℝ))
              else 0)
          have hterm : archWeight X T s η (fun i => (x i : ℝ)) = g p := by
            dsimp only [g]
            rw [ArithmeticFunction.moebius_apply_prime hp, if_pos ⟨hx_ubase, hp2_Dnum⟩]
            ring
          have hle : g p ≤ ∑ d ∈ (Finset.Ioc ⌊D₁⌋₊ ⌊D₁ ^ 2⌋₊).filter
              (fun d : ℕ => Nat.Coprime d (2 * s)), g d := by
            refine Finset.single_le_sum (fun d _ => ?_) hp_Dmid
            dsimp only [g]
            refine mul_nonneg (sq_nonneg _) ?_
            split_ifs
            · exact archWeight_nonneg_of_nonneg X T s η hη01 _
            · exact le_rfl
          exact hterm.trans_le hle
        exact le_sum5_1 hsingle hB_nn hC1_nn hC2_nn hD_nn
      · have hall_gt16 : ∀ p : ℕ, p.Prime → p ∣ f → X ^ (1 / 16 : ℝ) < (p : ℝ) := by
          intro p hp hp_dvd
          exact lt_of_not_ge fun hle => hCaseA_cond ⟨p, hp, hp_dvd, hle⟩
        by_cases hdiv_yz : ∃ p : ℕ, p.Prime ∧ p ∣ f ∧ ((p : ℤ) ∣ y ∨ (p : ℤ) ∣ z)
        · obtain ⟨p, hp, hp_dvd, hyz⟩ := hdiv_yz
          have hp_gt16 : X ^ (1 / 16 : ℝ) < (p : ℝ) := hall_gt16 p hp hp_dvd
          obtain ⟨hp_not_2s, _, hp2_D, _, _, hp_lt_half⟩ := hprime_f_props p hp hp_dvd
          by_cases hboth : (p : ℤ) ∣ y ∧ (p : ℤ) ∣ z
          · by_cases hp_le3 : (p : ℝ) ≤ X ^ (1 / 3 : ℝ)
            · have hx_C1 : x ∈ caseC1Set X T η s := by
                refine ⟨hx_ubase, hx_v1v2, hW_pos, y, z, ?_, ?_,
                  p, hp, hp_gt16, hp_le3, hboth.1, hboth.2⟩
                · rw [mul_comm]
                  exact hy_mul
                · rw [mul_comm]
                  exact hz_mul
              have hval := Set.indicator_of_mem hx_C1
                (fun v => archWeight X T s η (fun i => (v i : ℝ)))
              exact le_sum5_3 (le_of_eq hval.symm) hA_nn hB_nn hC2_nn hD_nn
            · have hp_gt3 : X ^ (1 / 3 : ℝ) < (p : ℝ) := lt_of_not_ge hp_le3
              have hval : caseC2Summand X T η s x =
                  archWeight X T s η (fun i => (x i : ℝ)) := by
                unfold caseC2Summand
                rw [if_pos]
                refine ⟨hx_ubase, hx_v1v2, hW_pos, p, hp, hp_gt3, hp_lt_half, ?_, ?_, ?_⟩
                · rw [hD_div]
                  exact hp2_D
                · rw [hy_div]
                  exact hboth.1
                · rw [hz_div]
                  exact hboth.2
              exact le_sum5_4 (le_of_eq hval.symm) hA_nn hB_nn hC1_nn hD_nn
          · have hexact1 :
                ((p : ℤ) ∣ (x 0 ^ 2 + x 1 * x 2) / (s : ℤ) ^ 2 ∧
                  ¬ (p : ℤ) ∣ (x 1 ^ 2 + x 0 * x 3) / (s : ℤ) ^ 2) ∨
                ((p : ℤ) ∣ (x 1 ^ 2 + x 0 * x 3) / (s : ℤ) ^ 2 ∧
                  ¬ (p : ℤ) ∣ (x 0 ^ 2 + x 1 * x 2) / (s : ℤ) ^ 2) := by
              rw [hy_div, hz_div]
              rcases hyz with hy_dvd | hz_dvd
              · exact Or.inl ⟨hy_dvd, fun hz_dvd => hboth ⟨hy_dvd, hz_dvd⟩⟩
              · exact Or.inr ⟨hz_dvd, fun hy_dvd => hboth ⟨hy_dvd, hz_dvd⟩⟩
            have hx_B : x ∈ caseBSet X T η s := by
              refine ⟨hx_ubase, hx_v1v2, hW_pos, p, hp, hp_gt16, hp_lt_half, hp_not_2s, ?_,
                hexact1⟩
              rw [hD_div]
              exact hp2_D
            have hval := Set.indicator_of_mem hx_B
              (fun v => archWeight X T s η (fun i => (v i : ℝ)))
            exact le_sum5_2 (le_of_eq hval.symm) hA_nn hC1_nn hC2_nn hD_nn
        · have hx_D : x ∈ caseDSet X T η s := by
            refine ⟨hx_ubase, hx_v1v2, hW_pos, y, z, D, hy_mul, hz_mul, hD_mul,
              D₀, f, hD₀_fund, hf_odd, hf_gt1, ?_, ?_⟩
            · rw [← hD_cast, hD_fact]
              push_cast
              rfl
            · intro p hp hp_dvd
              refine ⟨hall_gt16 p hp hp_dvd, ?_⟩
              intro hdvd_prod
              obtain ⟨hp_not_2s, _, _, _, _, _⟩ := hprime_f_props p hp hp_dvd
              have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
              rcases hp_int.dvd_or_dvd hdvd_prod with hdvd_2sy | hdvd_z
              · rcases hp_int.dvd_or_dvd hdvd_2sy with hdvd_2s | hdvd_y
                · have h2s_nat : ((p : ℕ) : ℤ) ∣ ((2 * s : ℕ) : ℤ) := by
                    push_cast
                    exact hdvd_2s
                  exact hp_not_2s (Int.ofNat_dvd.mp h2s_nat)
                · exact hdiv_yz ⟨p, hp, hp_dvd, Or.inl hdvd_y⟩
              · exact hdiv_yz ⟨p, hp, hp_dvd, Or.inr hdvd_z⟩
          have hval := Set.indicator_of_mem hx_D
            (fun v => archWeight X T s η (fun i => (v i : ℝ)))
          exact le_sum5_5 (le_of_eq hval.symm) hA_nn hB_nn hC1_nn hC2_nn
    · have hW0 : archWeight X T s η (fun i => (x i : ℝ)) = 0 :=
        le_antisymm (le_of_not_gt hW_pos) (archWeight_nonneg_of_nonneg X T s η hη01 _)
      rw [hW0]
      exact le_sum5_0 hA_nn hB_nn hC1_nn hC2_nn hD_nn
  · exact le_sum5_0 hA_nn hB_nn hC1_nn hC2_nn hD_nn

private def boxFinset (B_box : ℝ) : Finset (Fin 4 → ℤ) :=
  Fintype.piFinset (fun _ : Fin 4 => Finset.Icc (-(⌈B_box⌉₊ : ℤ)) (⌈B_box⌉₊ : ℤ))

private lemma mem_boxFinset_of_norm_lt {B_box : ℝ} {x : Fin 4 → ℤ}
    (hnorm : ‖(fun i : Fin 4 => (x i : ℝ))‖ < B_box) :
    x ∈ boxFinset B_box := by
  rw [boxFinset, Fintype.mem_piFinset]
  intro i
  have hi : |(x i : ℝ)| ≤ ‖(fun j : Fin 4 => (x j : ℝ))‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm (fun j : Fin 4 => (x j : ℝ)) i
  have hceil : B_box ≤ ((⌈B_box⌉₊ : ℤ) : ℝ) := by
    exact_mod_cast Nat.le_ceil B_box
  have habs : |(x i : ℝ)| ≤ ((⌈B_box⌉₊ : ℤ) : ℝ) := le_trans hi (le_trans hnorm.le hceil)
  obtain ⟨hl, hu⟩ := abs_le.mp habs
  have hl' : ((-(⌈B_box⌉₊ : ℤ) : ℤ) : ℝ) ≤ (x i : ℝ) := by
    rw [Int.cast_neg]
    exact hl
  exact Finset.mem_Icc.mpr ⟨Int.cast_le.mp hl', Int.cast_le.mp hu⟩

private lemma mem_boxFinset_of_ubase_pos (X T D₁ B_box : ℝ) (hX : X1 ≤ X)
    (hT : T = X ^ (1 / 400 : ℝ)) (hD₁ : D₁ = X ^ (1 / 32 : ℝ))
    (hB_box : B_box = 3 * T ^ (3 / 2 : ℝ) * X ^ (1 / 4 : ℝ))
    (η : ℝ → ℝ) (hη01 : ∀ u : ℝ, 0 ≤ η u ∧ η u ≤ 1)
    (hη_out : ∀ u : ℝ, u ∉ Set.Icc (1 / 4 : ℝ) 2 → η u = 0)
    {s : ℕ} (hs : s ∈ Finset.Ico 1 ⌈2 * T⌉₊) {x : Fin 4 → ℤ}
    (hx_ubase : x ∈ Ubase s)
    (hx_pos : 0 < archWeight X T s η (fun i => (x i : ℝ))) :
    x ∈ boxFinset B_box := by
  obtain ⟨hs1, hs_ceil⟩ := Finset.mem_Ico.mp hs
  have hs2T : (s : ℝ) < 2 * T := Nat.lt_ceil.mp hs_ceil
  have hparams := (sieve_param_bounds X T D₁ B_box hX hT hD₁ hB_box).2
    η s x hη01 hη_out hs1 hs2T hx_ubase hx_pos
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hnorm, _⟩ :=
    hparams
  exact mem_boxFinset_of_norm_lt hnorm

open Classical in
private lemma Elarge_le_parts (X T D₁ : ℝ) (hX : X1 ≤ X)
    (hT : T = X ^ (1 / 400 : ℝ)) (hD₁ : D₁ = X ^ (1 / 32 : ℝ))
    (η : ℝ → ℝ) (hη01 : ∀ u : ℝ, 0 ≤ η u ∧ η u ≤ 1)
    (hη_supp : tsupport η ⊆ Set.Icc (1 / 4 : ℝ) 2)
    (S_C2 : ℕ → ℝ)
    (hSC2 : ∀ s ∈ Finset.Ico 1 ⌈2 * T⌉₊,
      HasSum (caseC2Summand X T η s) (S_C2 s)) :
    Elarge X T D₁ η ≤
      (1 / 2 : ℝ) * Emid X T D₁ η +
      (1 / 2 : ℝ) * (∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊,
        ∑' x : Fin 4 → ℤ,
          Set.indicator (caseBSet X T η s)
            (fun v => archWeight X T s η (fun i => (v i : ℝ))) x) +
      (1 / 2 : ℝ) * (∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊,
        ∑' x : Fin 4 → ℤ,
          Set.indicator (caseC1Set X T η s)
            (fun v => archWeight X T s η (fun i => (v i : ℝ))) x) +
      (1 / 2 : ℝ) * (∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊, S_C2 s) +
      (1 / 2 : ℝ) * (∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊,
        ∑' x : caseDSet X T η s,
          archWeight X T s η (fun i => (x.1 i : ℝ))) := by
  have hη_out : ∀ u : ℝ, u ∉ Set.Icc (1 / 4 : ℝ) 2 → η u = 0 := by
    intro u hu
    by_contra hne
    exact hu (hη_supp (subset_tsupport η (Function.mem_support.mpr hne)))
  set B_box : ℝ := 3 * T ^ (3 / 2 : ℝ) * X ^ (1 / 4 : ℝ) with hB_box
  have hElarge_eq : Elarge X T D₁ η =
      (1 / 2 : ℝ) * ∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊,
        ∑ x ∈ boxFinset B_box, elargeSummand X T D₁ η s x := by
    unfold Elarge
    congr 1
    refine Finset.sum_congr rfl fun s hs => ?_
    refine tsum_eq_sum fun x hx_not => ?_
    dsimp only
    split_ifs with hcond
    · by_contra hne
      have hpos : 0 < archWeight X T s η (fun i => (x i : ℝ)) :=
        lt_of_le_of_ne (archWeight_nonneg_of_nonneg X T s η hη01 _) (Ne.symm hne)
      exact hx_not (mem_boxFinset_of_ubase_pos X T D₁ B_box hX hT hD₁ hB_box
        η hη01 hη_out hs hcond.1 hpos)
    · rfl
  have hEmid_eq :
      (∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊, ∑ x ∈ boxFinset B_box, emidSummand X T D₁ η s x) =
        Emid X T D₁ η := by
    unfold Emid
    refine Finset.sum_congr rfl fun s hs => ?_
    unfold emidSummand
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    refine (tsum_eq_sum fun x hx_not => ?_).symm
    split_ifs with hcond
    · by_contra hne
      have hpos : 0 < archWeight X T s η (fun i => (x i : ℝ)) :=
        lt_of_le_of_ne (archWeight_nonneg_of_nonneg X T s η hη01 _) (Ne.symm hne)
      exact hx_not (mem_boxFinset_of_ubase_pos X T D₁ B_box hX hT hD₁ hB_box
        η hη01 hη_out hs hcond.1 hpos)
    · rfl
  have hB_eq :
      (∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊, ∑ x ∈ boxFinset B_box,
        Set.indicator (caseBSet X T η s)
          (fun v => archWeight X T s η (fun i => (v i : ℝ))) x) =
      ∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊, ∑' x : Fin 4 → ℤ,
        Set.indicator (caseBSet X T η s)
          (fun v => archWeight X T s η (fun i => (v i : ℝ))) x := by
    refine Finset.sum_congr rfl fun s hs => (tsum_eq_sum fun x hx_not => ?_).symm
    exact Set.indicator_of_notMem (fun (hx : x ∈ caseBSet X T η s) =>
      hx_not (mem_boxFinset_of_ubase_pos X T D₁ B_box hX hT hD₁ hB_box
        η hη01 hη_out hs hx.1 hx.2.2.1)) _
  have hC1_eq :
      (∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊, ∑ x ∈ boxFinset B_box,
        Set.indicator (caseC1Set X T η s)
          (fun v => archWeight X T s η (fun i => (v i : ℝ))) x) =
      ∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊, ∑' x : Fin 4 → ℤ,
        Set.indicator (caseC1Set X T η s)
          (fun v => archWeight X T s η (fun i => (v i : ℝ))) x := by
    refine Finset.sum_congr rfl fun s hs => (tsum_eq_sum fun x hx_not => ?_).symm
    exact Set.indicator_of_notMem (fun (hx : x ∈ caseC1Set X T η s) =>
      hx_not (mem_boxFinset_of_ubase_pos X T D₁ B_box hX hT hD₁ hB_box
        η hη01 hη_out hs hx.1 hx.2.2.1)) _
  have hC2_eq :
      (∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊, ∑ x ∈ boxFinset B_box, caseC2Summand X T η s x) =
      ∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊, S_C2 s := by
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [← (hSC2 s hs).tsum_eq]
    refine (tsum_eq_sum fun x hx_not => ?_).symm
    unfold caseC2Summand
    split_ifs with hx
    · exfalso
      exact hx_not (mem_boxFinset_of_ubase_pos X T D₁ B_box hX hT hD₁ hB_box
        η hη01 hη_out hs hx.1 hx.2.2.1)
    · rfl
  have hD_eq :
      (∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊, ∑ x ∈ boxFinset B_box,
        Set.indicator (caseDSet X T η s)
          (fun v => archWeight X T s η (fun i => (v i : ℝ))) x) =
      ∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊, ∑' x : caseDSet X T η s,
        archWeight X T s η (fun i => (x.1 i : ℝ)) := by
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [tsum_subtype (caseDSet X T η s) (fun v => archWeight X T s η (fun i => (v i : ℝ)))]
    refine (tsum_eq_sum fun x hx_not => ?_).symm
    exact Set.indicator_of_notMem (fun (hx : x ∈ caseDSet X T η s) =>
      hx_not (mem_boxFinset_of_ubase_pos X T D₁ B_box hX hT hD₁ hB_box
        η hη01 hη_out hs hx.1 hx.2.2.1)) _
  have hsum_le :
      (∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊, ∑ x ∈ boxFinset B_box, elargeSummand X T D₁ η s x) ≤
      (∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊, ∑ x ∈ boxFinset B_box, emidSummand X T D₁ η s x) +
      (∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊, ∑ x ∈ boxFinset B_box,
        Set.indicator (caseBSet X T η s)
          (fun v => archWeight X T s η (fun i => (v i : ℝ))) x) +
      (∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊, ∑ x ∈ boxFinset B_box,
        Set.indicator (caseC1Set X T η s)
          (fun v => archWeight X T s η (fun i => (v i : ℝ))) x) +
      (∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊, ∑ x ∈ boxFinset B_box, caseC2Summand X T η s x) +
      (∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊, ∑ x ∈ boxFinset B_box,
        Set.indicator (caseDSet X T η s)
          (fun v => archWeight X T s η (fun i => (v i : ℝ))) x) := by
    calc
      (∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊, ∑ x ∈ boxFinset B_box, elargeSummand X T D₁ η s x)
        ≤ ∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊, ∑ x ∈ boxFinset B_box,
            (emidSummand X T D₁ η s x +
              Set.indicator (caseBSet X T η s)
                (fun v => archWeight X T s η (fun i => (v i : ℝ))) x +
              Set.indicator (caseC1Set X T η s)
                (fun v => archWeight X T s η (fun i => (v i : ℝ))) x +
              caseC2Summand X T η s x +
              Set.indicator (caseDSet X T η s)
                (fun v => archWeight X T s η (fun i => (v i : ℝ))) x) := by
          refine Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun x _ => ?_
          obtain ⟨hs1, hs_ceil⟩ := Finset.mem_Ico.mp hs
          exact elargeSummand_le X T D₁ hX hT hD₁ η hη01 hη_out s hs1 (Nat.lt_ceil.mp hs_ceil) x
      _ = _ := by
          simp only [Finset.sum_add_distrib]
  rw [hEmid_eq, hB_eq, hC1_eq, hC2_eq, hD_eq] at hsum_le
  rw [hElarge_eq]
  have hmul := mul_le_mul_of_nonneg_left hsum_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
  simpa only [mul_add] using hmul

private lemma Emid_nonneg (X T D₁ : ℝ) (η : ℝ → ℝ) (hη01 : ∀ u : ℝ, 0 ≤ η u ∧ η u ≤ 1) :
    0 ≤ Emid X T D₁ η := by
  unfold Emid
  refine Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun d _ => ?_
  refine mul_nonneg (sq_nonneg _) (tsum_nonneg fun x => ?_)
  split_ifs
  · exact archWeight_nonneg_of_nonneg X T s η hη01 _
  · exact le_rfl

theorem sieve_Elarge_bound (B : ℕ → ℝ) (hB : ∀ j : ℕ, 0 ≤ B j) :
    ∃ C : ℝ, 0 < C ∧
      ∀ X : ℝ, X1 ≤ X →
        ∀ ε₀ : ℝ, X ^ (-(1 / 400 : ℝ)) ≤ ε₀ → ε₀ ≤ (1 / 4 : ℝ) →
          ∀ η : ℝ → ℝ,
            ContDiff ℝ (⊤ : ENat) η →
            (∀ u : ℝ, 0 ≤ η u ∧ η u ≤ 1) →
            tsupport η ⊆ Set.Icc (1 / 4 : ℝ) 2 →
            (∀ (j : ℕ) (u : ℝ), |iteratedDeriv j η u| ≤ B j * ε₀ ^ (-(j : ℤ))) →
            Elarge X (X ^ (1 / 400 : ℝ)) (X ^ (1 / 32 : ℝ)) η ≤ C * X ^ (97 / 100 : ℝ) := by
  obtain ⟨_, C'_A, _, hC'_A, hEmid⟩ := sieve_Emid_bound B hB
  obtain ⟨C_B, hC_B, hCaseB⟩ := sieve_caseB_bound
  obtain ⟨C_C1, hC_C1, hCaseC1⟩ := sieve_caseC1_bound
  obtain ⟨C_C2, hC_C2, hCaseC2⟩ := sieve_caseC2_bound
  obtain ⟨C_D, hC_D, hCaseD⟩ := sieve_caseD_bound
  refine ⟨(1 / 2 : ℝ) * (C'_A + C_B + C_C1 + C_C2) + C_D, by positivity, ?_⟩
  intro X hX ε₀ hε₀_lo hε₀_hi η hη_smooth hη01 hη_supp hη_deriv
  have hX1_ge1 : (1 : ℝ) ≤ X1 := by
    unfold X1
    calc
      (1 : ℝ) = (1 : ℝ) ^ 400 := (one_pow 400).symm
      _ ≤ (8 : ℝ) ^ 400 := by gcongr; norm_num
  have hX_ge1 : (1 : ℝ) ≤ X := le_trans hX1_ge1 hX
  have hη_meas : Measurable η := hη_smooth.continuous.measurable
  obtain ⟨S_C2, hSC2_hasSum, hSC2_bound⟩ :=
    hCaseC2 X (X ^ (1 / 400 : ℝ)) hX rfl η hη_meas hη01 hη_supp
  have hparts := Elarge_le_parts X (X ^ (1 / 400 : ℝ)) (X ^ (1 / 32 : ℝ))
    hX rfl rfl η hη01 hη_supp S_C2 hSC2_hasSum
  have hEmid_le : Emid X (X ^ (1 / 400 : ℝ)) (X ^ (1 / 32 : ℝ)) η ≤
      C'_A * X ^ (97 / 100 : ℝ) := by
    have hnn := Emid_nonneg X (X ^ (1 / 400 : ℝ)) (X ^ (1 / 32 : ℝ)) η hη01
    have hX1000 : 1 ≤ X ^ (1 / 1000 : ℝ) := Real.one_le_rpow hX_ge1 (by norm_num)
    exact le_trans (le_mul_of_one_le_left hnn hX1000)
      (hEmid X (X ^ (1 / 400 : ℝ)) (X ^ (1 / 32 : ℝ))
        hX rfl rfl ε₀ hε₀_lo hε₀_hi η hη_smooth hη01 hη_supp hη_deriv).2
  have hB_le :
      (∑ s ∈ Finset.Ico 1 ⌈2 * X ^ (1 / 400 : ℝ)⌉₊,
        ∑' x : Fin 4 → ℤ,
          Set.indicator (caseBSet X (X ^ (1 / 400 : ℝ)) η s)
            (fun v => archWeight X (X ^ (1 / 400 : ℝ)) s η (fun i => (v i : ℝ))) x) ≤
      C_B * X ^ (97 / 100 : ℝ) :=
    le_trans (hCaseB X hX η hη_meas hη01 hη_supp)
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)) hC_B.le)
  have hC1_le :
      (∑ s ∈ Finset.Ico 1 ⌈2 * X ^ (1 / 400 : ℝ)⌉₊,
        ∑' x : Fin 4 → ℤ,
          Set.indicator (caseC1Set X (X ^ (1 / 400 : ℝ)) η s)
            (fun v => archWeight X (X ^ (1 / 400 : ℝ)) s η (fun i => (v i : ℝ))) x) ≤
      C_C1 * X ^ (97 / 100 : ℝ) :=
    le_trans (hCaseC1 X hX (X ^ (1 / 400 : ℝ)) rfl η hη_meas hη01 hη_supp)
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)) hC_C1.le)
  have hC2_le :
      (∑ s ∈ Finset.Ico 1 ⌈2 * X ^ (1 / 400 : ℝ)⌉₊, S_C2 s) ≤
      C_C2 * X ^ (97 / 100 : ℝ) :=
    le_trans hSC2_bound
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)) hC_C2.le)
  have hD_le :
      (1 / 2 : ℝ) * (∑ s ∈ Finset.Ico 1 ⌈2 * X ^ (1 / 400 : ℝ)⌉₊,
        ∑' x : caseDSet X (X ^ (1 / 400 : ℝ)) η s,
          archWeight X (X ^ (1 / 400 : ℝ)) s η (fun i => (x.1 i : ℝ))) ≤
      C_D * X ^ (97 / 100 : ℝ) :=
    le_trans (hCaseD X (X ^ (1 / 400 : ℝ)) hX rfl η hη_meas hη01 hη_supp)
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)) hC_D.le)
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hcomb :=
    add_le_add
      (add_le_add
        (add_le_add
          (add_le_add
            (mul_le_mul_of_nonneg_left hEmid_le hhalf)
            (mul_le_mul_of_nonneg_left hB_le hhalf))
          (mul_le_mul_of_nonneg_left hC1_le hhalf))
        (mul_le_mul_of_nonneg_left hC2_le hhalf))
      hD_le
  have hrhs :
      (1 / 2 : ℝ) * (C'_A * X ^ (97 / 100 : ℝ)) +
        (1 / 2 : ℝ) * (C_B * X ^ (97 / 100 : ℝ)) +
        (1 / 2 : ℝ) * (C_C1 * X ^ (97 / 100 : ℝ)) +
        (1 / 2 : ℝ) * (C_C2 * X ^ (97 / 100 : ℝ)) +
        C_D * X ^ (97 / 100 : ℝ) =
      ((1 / 2 : ℝ) * (C'_A + C_B + C_C1 + C_C2) + C_D) * X ^ (97 / 100 : ℝ) := by ring
  exact le_trans hparts (hrhs ▸ hcomb)

end Cl3DhN2Lattice
end
