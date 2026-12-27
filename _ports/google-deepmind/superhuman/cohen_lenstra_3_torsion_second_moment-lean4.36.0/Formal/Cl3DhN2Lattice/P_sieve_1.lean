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
import Formal.Cl3DhN2Lattice.D_psi
import Formal.Cl3DhN2Lattice.D_local_U
import Formal.Cl3DhN2Lattice.D_W_Sfund
import Formal.Cl3DhN2Lattice.D_rescaled
import Formal.Cl3DhN2Lattice.D_sieve
import Formal.Cl3DhN2Lattice.L_main_term_integral
import Formal.Cl3DhN2Lattice.L_sieve_params
import Formal.Cl3DhN2Lattice.L_sieve_poisson
import Formal.Cl3DhN2Lattice.L_sieve_euler_tail
import Formal.Cl3DhN2Lattice.D_Dp
import Formal.Cl3DhN2Lattice.D_disc
import Formal.Cl3DhN2Lattice.D_local_Ip
import Formal.Cl3DhN2Lattice.D_local_quad
import Formal.Cl3DhN2Lattice.D_mobius_R
import Formal.Cl3DhN2Lattice.D_padic_meas
import Formal.Cl3DhN2Lattice.D_quad_field
import Formal.Cl3DhN2Lattice.D_quad_order
import Formal.Cl3DhN2Lattice.D_syzygy
import Formal.Cl3DhN2Lattice.D_valid

set_option autoImplicit false
set_option maxRecDepth 10000
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma fiberIntegral_nonneg {X T : ℝ} (hT : 0 < T) (s : ℕ) {η : ℝ → ℝ}
    (hη : ∀ u : ℝ, 0 ≤ η u) : 0 ≤ fiberIntegral X T s η := by
  have hnorm : 0 ≤ psiNormConst := by
    unfold psiNormConst
    exact MeasureTheory.integral_nonneg fun u =>
      div_nonneg psiBump.nonneg (sq_nonneg u)
  have hpsi : ∀ v : ℝ, 0 ≤ psi v := fun v => by
    unfold psi
    exact mul_nonneg (div_nonneg Real.pi_nonneg (mul_nonneg (by norm_num) hnorm))
      psiBump.nonneg
  have hpsiT : ∀ u : ℝ, 0 ≤ psiT T u := fun u => by
    unfold psiT
    exact mul_nonneg (inv_nonneg.mpr hT.le) (hpsi _)
  unfold fiberIntegral
  refine MeasureTheory.integral_nonneg fun x => ?_
  unfold archWeight
  dsimp only
  split_ifs
  · exact mul_nonneg (mul_nonneg (hη _) (hpsiT _)) (hpsiT _)
  · exact le_rfl

theorem SMob_asymp (B : ℕ → ℝ) (hB : ∀ j : ℕ, 0 ≤ B j) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (X T D₁ : ℝ), X1 ≤ X → T = X ^ (1 / 400 : ℝ) → D₁ = X ^ (1 / 32 : ℝ) →
        ∀ ε₀ : ℝ, X ^ (-(1 / 400 : ℝ)) ≤ ε₀ → ε₀ ≤ 1 / 4 →
          ∀ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η →
            (∀ u : ℝ, 0 ≤ η u) → (∀ u : ℝ, η u ≤ 1) →
            tsupport η ⊆ Set.Icc (1 / 4 : ℝ) 2 →
            (∀ (j : ℕ) (u : ℝ), |iteratedDeriv j η u| ≤ B j * ε₀ ^ (-(j : ℤ))) →
              |SMob X T D₁ η - (∫ u in Set.Ioi (0 : ℝ), η u) * (3 / Real.pi ^ 2) * X| ≤
                C * X ^ (1 - 1 / 800 : ℝ) * Real.log X := by
  obtain ⟨CP, hCP_pos, hCP⟩ := sieve_poisson_asymp B hB
  obtain ⟨CM, hCM_pos, hCM⟩ := main_term_sum_asymp
  refine ⟨CP + (Real.pi ^ 4 / 144) * (6 / Real.pi ^ 2 + 4 * CM) + CM / 200,
    by positivity, ?_⟩
  intro X T D₁ hX hT hD₁ ε₀ hε₀_lo hε₀_hi η hη_smooth hη_nonneg hη_le_one hη_supp hη_deriv
  have hX1_gt_one : (1 : ℝ) < X1 := by
    unfold X1
    exact one_lt_pow₀ (by norm_num : (1 : ℝ) < 8) (by norm_num)
  have hX_ge_one : 1 ≤ X := hX1_gt_one.le.trans hX
  have hX_pos : 0 < X := lt_of_lt_of_le (by norm_num) hX_ge_one
  have hparams := (sieve_param_bounds X T D₁
    (3 * T ^ (3 / 2 : ℝ) * X ^ (1 / 4 : ℝ)) hX hT hD₁ rfl).1
  have hT_ge8 : 8 ≤ T := hparams.1
  have hT_pos : 0 < T := by linarith
  have hD1_gt5 : 5 < D₁ := hparams.2.2.1
  have hD1_pos : 0 < D₁ := by linarith
  have hlogD1_ge_one : 1 ≤ Real.log D₁ := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hlogD1_nn : 0 ≤ Real.log D₁ := by linarith
  have hlogD1_eq : Real.log D₁ = (1 / 32 : ℝ) * Real.log X := by
    rw [hD₁, Real.log_rpow hX_pos]
  have hlogX_ge_one : 1 ≤ Real.log X := by linarith
  have hlogX_nn : 0 ≤ Real.log X := by linarith
  -- Support and integral bounds for η
  have hη_zero_Ioc : ∀ u : ℝ, u ∉ Set.Ioc (0 : ℝ) 2 → η u = 0 := by
    intro u hu
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hcc := hη_supp hmem
    exact hu ⟨by linarith [hcc.1], hcc.2⟩
  let Iη : ℝ := ∫ u in Set.Ioi (0 : ℝ), η u
  have hIη_nn : 0 ≤ Iη := MeasureTheory.integral_nonneg hη_nonneg
  have hIη_le : Iη ≤ 2 := by
    have hη_int : MeasureTheory.Integrable η MeasureTheory.volume :=
      hη_smooth.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact isCompact_Icc
          ((subset_tsupport η).trans hη_supp))
    have hIη_eq : Iη = ∫ u in Set.Ioc (0 : ℝ) 2, η u := by
      dsimp only [Iη]
      rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
        ← MeasureTheory.integral_indicator measurableSet_Ioc]
      congr 1
      ext u
      by_cases hu : u ∈ Set.Ioc (0 : ℝ) 2
      · have hu' : u ∈ Set.Ioi (0 : ℝ) := hu.1
        simp [Set.indicator_of_mem, hu, hu']
      · rw [Set.indicator_of_notMem hu]
        by_cases hu' : u ∈ Set.Ioi (0 : ℝ)
        · rw [Set.indicator_of_mem hu', hη_zero_Ioc u hu]
        · rw [Set.indicator_of_notMem hu']
    have h1_int : MeasureTheory.IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioc (0 : ℝ) 2)
        MeasureTheory.volume :=
      continuousOn_const.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    calc
      Iη = ∫ u in Set.Ioc (0 : ℝ) 2, η u := hIη_eq
      _ ≤ ∫ _ in Set.Ioc (0 : ℝ) 2, (1 : ℝ) :=
        MeasureTheory.integral_mono hη_int.integrableOn h1_int hη_le_one
      _ = 2 := by simp
  -- Local abbreviations matching SMob, sieve_poisson_asymp, and sieve_euler_product_tail
  let S_s : Finset ℕ := Finset.Ico 1 ⌈2 * T⌉₊
  let D_s : ℕ → Finset ℕ := fun s =>
    (Finset.Icc 1 ⌊D₁⌋₊).filter (fun d : ℕ => Nat.Coprime d (2 * s))
  let g : ℕ → ℝ := fun d =>
    ∏ p ∈ d.primeFactors, if hp : p.Prime then 1 - @sigmaLocal p 0 ⟨hp⟩ else 1
  let δ : ℕ → ℕ → ℝ := fun s d => sigmaBase s * g d
  let L : ℕ → ℕ → ℝ := fun s d =>
    ∑' x : Fin 4 → ℤ,
      Set.indicator {x : Fin 4 → ℤ | x ∈ Ubase s ∧ (d : ℤ) ^ 2 ∣ Dnum x}
        (fun x => archWeight X T s η (fun i => (x i : ℝ))) x
  let I_s : ℕ → ℝ := fun s => fiberIntegral X T s η
  let M₁ : ℝ := (1 / 2 : ℝ) * ∑ s ∈ S_s, ∑ d ∈ D_s s,
    (ArithmeticFunction.moebius d : ℝ) * (δ s d * I_s s)
  let M₂ : ℝ := (1 / 2 : ℝ) * ∑ s ∈ S_s, sigmaGlobal s * I_s s
  let M₃ : ℝ := Iη * (3 / Real.pi ^ 2) * X
  -- Step 1: Bound the Poisson remainder |SMob - M₁|
  have hε₀_lo' : X ^ (-1 / 400 : ℝ) ≤ ε₀ := by
    rwa [show (-1 / 400 : ℝ) = -(1 / 400 : ℝ) by norm_num]
  have hpoisson := hCP X T D₁ hX hT hD₁ ε₀ hε₀_lo' hε₀_hi η hη_smooth
    (fun u => ⟨hη_nonneg u, hη_le_one u⟩) hη_supp hη_deriv
  have hSMob_sub_M1 : SMob X T D₁ η - M₁ =
      (1 / 2 : ℝ) * ∑ s ∈ S_s, ∑ d ∈ D_s s,
        (ArithmeticFunction.moebius d : ℝ) * (L s d - δ s d * I_s s) := by
    have hSMob_eq : SMob X T D₁ η = (1 / 2 : ℝ) * ∑ s ∈ S_s, ∑ d ∈ D_s s,
        (ArithmeticFunction.moebius d : ℝ) * L s d := by
      unfold SMob
      congr 1
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun d _ => ?_
      congr 1
      refine tsum_congr fun x => ?_
      have hmem : x ∈ {y : Fin 4 → ℤ | y ∈ Ubase s ∧ (d : ℤ) ^ 2 ∣ Dnum y} ↔
          x ∈ Ubase s ∧ (d : ℤ) ^ 2 ∣ Dnum x := Iff.rfl
      by_cases hx : x ∈ Ubase s ∧ (d : ℤ) ^ 2 ∣ Dnum x
      · rw [if_pos hx, Set.indicator_of_mem (hmem.mpr hx)]
      · rw [if_neg hx, Set.indicator_of_notMem (mt hmem.mp hx)]
    rw [hSMob_eq]
    simp only [M₁, ← mul_sub, ← Finset.sum_sub_distrib]
  have hinner : ∀ s ∈ S_s,
      |∑ d ∈ D_s s, (ArithmeticFunction.moebius d : ℝ) * (L s d - δ s d * I_s s)| ≤
        D₁ * (CP * X⁻¹) := by
    intro s hs
    have hs_ico := Finset.mem_Ico.mp hs
    have hs1 : 1 ≤ s := hs_ico.1
    have hs_lt : (s : ℝ) < 2 * T := Nat.lt_ceil.mp hs_ico.2
    have hterm : ∀ d ∈ D_s s,
        |(ArithmeticFunction.moebius d : ℝ) * (L s d - δ s d * I_s s)| ≤ CP * X⁻¹ := by
      intro d hd
      by_cases hμ : ArithmeticFunction.moebius d = 0
      · rw [hμ]
        simp only [Int.cast_zero, zero_mul, abs_zero]
        positivity
      · have hd_sq : Squarefree d :=
          ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hμ
        have hμ_abs : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
          rw [ArithmeticFunction.moebius_apply_of_squarefree hd_sq]
          push_cast
          rw [abs_pow, abs_neg, abs_one, one_pow]
        have hd_mem := Finset.mem_filter.mp hd
        have hd_icc := Finset.mem_Icc.mp hd_mem.1
        have hd1 : 1 ≤ d := hd_icc.1
        have hd_cop : Nat.Coprime d (2 * s) := hd_mem.2
        have hd_le_D1 : (d : ℝ) ≤ D₁ := (Nat.le_floor_iff hD1_pos.le).mp hd_icc.2
        have hd_le_sq : (d : ℝ) ≤ D₁ ^ 2 := by nlinarith
        have hpo : |L s d - δ s d * I_s s| ≤ CP * X⁻¹ :=
          (hpoisson s hs1 hs_lt d hd_sq hd1 hd_le_sq hd_cop (δ s d) rfl).1
        rw [abs_mul]
        calc
          |(ArithmeticFunction.moebius d : ℝ)| * |L s d - δ s d * I_s s|
              ≤ 1 * (CP * X⁻¹) := mul_le_mul hμ_abs hpo (abs_nonneg _) (by norm_num)
          _ = CP * X⁻¹ := one_mul _
    have hcard_D : ((D_s s).card : ℝ) ≤ D₁ := by
      have h1 : (D_s s).card ≤ ⌊D₁⌋₊ := by
        calc (D_s s).card
            ≤ (Finset.Icc 1 ⌊D₁⌋₊).card := Finset.card_filter_le _ _
          _ = ⌊D₁⌋₊ := by simp
      exact (Nat.cast_le.mpr h1).trans (Nat.floor_le hD1_pos.le)
    calc
      |∑ d ∈ D_s s, (ArithmeticFunction.moebius d : ℝ) * (L s d - δ s d * I_s s)|
          ≤ ∑ d ∈ D_s s, |(ArithmeticFunction.moebius d : ℝ) * (L s d - δ s d * I_s s)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ D_s s, (CP * X⁻¹) := Finset.sum_le_sum hterm
      _ = ((D_s s).card : ℝ) * (CP * X⁻¹) := by simp
      _ ≤ D₁ * (CP * X⁻¹) := by gcongr
  have hcard_S : (S_s.card : ℝ) ≤ 2 * T := by
    have hceil_pos : 0 < ⌈2 * T⌉₊ := Nat.ceil_pos.mpr (by linarith)
    have h1 : S_s.card = ⌈2 * T⌉₊ - 1 := by simp [S_s]
    rw [h1]
    exact (Nat.lt_ceil.mp (Nat.sub_lt hceil_pos Nat.one_pos)).le
  have hP1 : |SMob X T D₁ η - M₁| ≤ CP * X ^ (1 - 1 / 800 : ℝ) * Real.log X := by
    rw [hSMob_sub_M1, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hsum : |∑ s ∈ S_s, ∑ d ∈ D_s s,
        (ArithmeticFunction.moebius d : ℝ) * (L s d - δ s d * I_s s)| ≤
        (2 * T) * (D₁ * (CP * X⁻¹)) := by
      calc
        |∑ s ∈ S_s, ∑ d ∈ D_s s,
            (ArithmeticFunction.moebius d : ℝ) * (L s d - δ s d * I_s s)|
            ≤ ∑ s ∈ S_s, |∑ d ∈ D_s s,
                (ArithmeticFunction.moebius d : ℝ) * (L s d - δ s d * I_s s)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _s ∈ S_s, (D₁ * (CP * X⁻¹)) := Finset.sum_le_sum hinner
        _ = (S_s.card : ℝ) * (D₁ * (CP * X⁻¹)) := by simp
        _ ≤ (2 * T) * (D₁ * (CP * X⁻¹)) := by gcongr
    have hTDX : T * D₁ * X⁻¹ ≤ X ^ (1 - 1 / 800 : ℝ) := by
      rw [hT, hD₁, ← Real.rpow_neg_one X, ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
      exact Real.rpow_le_rpow_of_exponent_le hX_ge_one (by norm_num)
    calc
      (1 / 2 : ℝ) * |∑ s ∈ S_s, ∑ d ∈ D_s s,
          (ArithmeticFunction.moebius d : ℝ) * (L s d - δ s d * I_s s)|
          ≤ (1 / 2 : ℝ) * ((2 * T) * (D₁ * (CP * X⁻¹))) := by gcongr
      _ = CP * (T * D₁ * X⁻¹) := by ring
      _ ≤ CP * X ^ (1 - 1 / 800 : ℝ) := by gcongr
      _ ≤ CP * X ^ (1 - 1 / 800 : ℝ) * Real.log X :=
        le_mul_of_one_le_right (by positivity) hlogX_ge_one
  -- Step 2: Main term asymptotic |M₂ - M₃| and upper bound on M₂
  have hmain : |M₂ - M₃| ≤ CM * Iη * (X * Real.log T / Real.sqrt T) :=
    hCM X T hX_pos (by linarith) η hη_smooth.continuous.measurable hη_nonneg
      ⟨1, hη_le_one⟩ hη_zero_Ioc
  have hXT_eq : X * Real.log T / Real.sqrt T =
      (1 / 400 : ℝ) * X ^ (1 - 1 / 800 : ℝ) * Real.log X := by
    have hlogT : Real.log T = (1 / 400 : ℝ) * Real.log X := by
      rw [hT, Real.log_rpow hX_pos]
    have hsqrtT : Real.sqrt T = X ^ (1 / 800 : ℝ) := by
      rw [Real.sqrt_eq_rpow, hT, ← Real.rpow_mul hX_pos.le]
      norm_num
    have hXdiv : X / X ^ (1 / 800 : ℝ) = X ^ (1 - 1 / 800 : ℝ) := by
      rw [Real.rpow_sub hX_pos, Real.rpow_one]
    rw [hlogT, hsqrtT]
    calc
      X * ((1 / 400 : ℝ) * Real.log X) / X ^ (1 / 800 : ℝ)
          = (1 / 400 : ℝ) * (X / X ^ (1 / 800 : ℝ)) * Real.log X := by ring
      _ = (1 / 400 : ℝ) * X ^ (1 - 1 / 800 : ℝ) * Real.log X := by rw [hXdiv]
  have hP3 : |M₂ - M₃| ≤ (CM / 200) * X ^ (1 - 1 / 800 : ℝ) * Real.log X := by
    calc
      |M₂ - M₃| ≤ CM * Iη * (X * Real.log T / Real.sqrt T) := hmain
      _ = CM * Iη * ((1 / 400 : ℝ) * X ^ (1 - 1 / 800 : ℝ) * Real.log X) := by rw [hXT_eq]
      _ ≤ CM * 2 * ((1 / 400 : ℝ) * X ^ (1 - 1 / 800 : ℝ) * Real.log X) := by gcongr
      _ = (CM / 200) * X ^ (1 - 1 / 800 : ℝ) * Real.log X := by ring
  have hlogT_div_sqrt : Real.log T / Real.sqrt T ≤ 2 := by
    have hs_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
    have h1 : Real.log (Real.sqrt T) ≤ Real.sqrt T - 1 :=
      Real.log_le_sub_one_of_pos hs_pos
    have h2 : Real.log T = 2 * Real.log (Real.sqrt T) := by
      conv_lhs => rw [← Real.sq_sqrt hT_pos.le]
      rw [Real.log_pow]
      norm_num
    rw [div_le_iff₀ hs_pos]
    linarith
  have hM2_le : M₂ ≤ (6 / Real.pi ^ 2 + 4 * CM) * X := by
    have hsub : M₂ - M₃ ≤ CM * Iη * (X * Real.log T / Real.sqrt T) :=
      (le_abs_self _).trans hmain
    have hM3_le : M₃ ≤ (6 / Real.pi ^ 2) * X := by
      calc M₃ = Iη * (3 / Real.pi ^ 2) * X := rfl
        _ ≤ 2 * (3 / Real.pi ^ 2) * X := by gcongr
        _ = (6 / Real.pi ^ 2) * X := by ring
    have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
    have herr_le : CM * Iη * (X * Real.log T / Real.sqrt T) ≤ 4 * CM * X := by
      calc
        CM * Iη * (X * Real.log T / Real.sqrt T)
            = CM * Iη * (X * (Real.log T / Real.sqrt T)) := by ring
        _ ≤ CM * 2 * (X * 2) := by gcongr
        _ = 4 * CM * X := by ring
    linarith
  -- Step 3: Euler product tail bound |M₁ - M₂|
  have hM1_sub_M2 : M₁ - M₂ =
      (1 / 2 : ℝ) * ∑ s ∈ S_s,
        (sigmaBase s * (∑ d ∈ D_s s, (ArithmeticFunction.moebius d : ℝ) * g d) -
          sigmaGlobal s) * I_s s := by
    have hM1_eq : M₁ = (1 / 2 : ℝ) * ∑ s ∈ S_s,
        (sigmaBase s * (∑ d ∈ D_s s, (ArithmeticFunction.moebius d : ℝ) * g d)) * I_s s := by
      simp only [M₁, δ]
      congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      ring
    rw [hM1_eq]
    simp only [M₂, ← mul_sub, ← Finset.sum_sub_distrib, ← sub_mul]
  have htail_sum : |M₁ - M₂| ≤
      (Real.pi ^ 4 / 36) * ((6 + 2 * Real.log D₁) / D₁) * M₂ := by
    rw [hM1_sub_M2, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc
      (1 / 2 : ℝ) * |∑ s ∈ S_s,
          (sigmaBase s * (∑ d ∈ D_s s, (ArithmeticFunction.moebius d : ℝ) * g d) -
            sigmaGlobal s) * I_s s|
          ≤ (1 / 2 : ℝ) * ∑ s ∈ S_s,
              |(sigmaBase s * (∑ d ∈ D_s s, (ArithmeticFunction.moebius d : ℝ) * g d) -
                sigmaGlobal s) * I_s s| := by
            gcongr
            exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ (1 / 2 : ℝ) * ∑ s ∈ S_s,
            ((Real.pi ^ 4 / 36) * sigmaGlobal s * ((6 + 2 * Real.log D₁) / D₁)) * I_s s := by
            gcongr with s hs
            have hs1 : 1 ≤ s := (Finset.mem_Ico.mp hs).1
            have hIs_nn : 0 ≤ I_s s := fiberIntegral_nonneg hT_pos s hη_nonneg
            rw [abs_mul, abs_of_nonneg hIs_nn]
            exact mul_le_mul_of_nonneg_right
              (sieve_euler_product_tail s hs1 D₁ (by linarith)).2 hIs_nn
      _ = (Real.pi ^ 4 / 36) * ((6 + 2 * Real.log D₁) / D₁) * M₂ := by
            simp only [M₂]
            rw [mul_left_comm ((Real.pi ^ 4 / 36) * ((6 + 2 * Real.log D₁) / D₁)) (1 / 2 : ℝ)]
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => ?_
            ring
  have hfrac_D1 : (6 + 2 * Real.log D₁) / D₁ ≤
      (1 / 4 : ℝ) * Real.log X / X ^ (1 / 32 : ℝ) := by
    rw [← hD₁]
    gcongr
    linarith
  have hX_div_D1 : X / X ^ (1 / 32 : ℝ) ≤ X ^ (1 - 1 / 800 : ℝ) := by
    rw [show X / X ^ (1 / 32 : ℝ) = X ^ (1 - 1 / 32 : ℝ) by
      rw [Real.rpow_sub hX_pos, Real.rpow_one]]
    exact Real.rpow_le_rpow_of_exponent_le hX_ge_one (by norm_num)
  have hP2 : |M₁ - M₂| ≤
      ((Real.pi ^ 4 / 144) * (6 / Real.pi ^ 2 + 4 * CM)) *
        X ^ (1 - 1 / 800 : ℝ) * Real.log X := by
    have hcoeff_nn : 0 ≤ (Real.pi ^ 4 / 36) * ((6 + 2 * Real.log D₁) / D₁) := by positivity
    calc
      |M₁ - M₂|
          ≤ (Real.pi ^ 4 / 36) * ((6 + 2 * Real.log D₁) / D₁) * M₂ := htail_sum
      _ ≤ (Real.pi ^ 4 / 36) * ((6 + 2 * Real.log D₁) / D₁) *
            ((6 / Real.pi ^ 2 + 4 * CM) * X) :=
          mul_le_mul_of_nonneg_left hM2_le hcoeff_nn
      _ ≤ (Real.pi ^ 4 / 36) * ((1 / 4 : ℝ) * Real.log X / X ^ (1 / 32 : ℝ)) *
            ((6 / Real.pi ^ 2 + 4 * CM) * X) := by gcongr
      _ = ((Real.pi ^ 4 / 144) * (6 / Real.pi ^ 2 + 4 * CM)) *
            (X / X ^ (1 / 32 : ℝ)) * Real.log X := by ring
      _ ≤ ((Real.pi ^ 4 / 144) * (6 / Real.pi ^ 2 + 4 * CM)) *
            X ^ (1 - 1 / 800 : ℝ) * Real.log X := by gcongr
  -- Combine all three bounds
  have htri : |SMob X T D₁ η - M₃| ≤
      |SMob X T D₁ η - M₁| + |M₁ - M₂| + |M₂ - M₃| := by
    calc
      |SMob X T D₁ η - M₃|
          = |(SMob X T D₁ η - M₁) + (M₁ - M₂) + (M₂ - M₃)| := by ring_nf
      _ ≤ |(SMob X T D₁ η - M₁) + (M₁ - M₂)| + |M₂ - M₃| := abs_add_le _ _
      _ ≤ |SMob X T D₁ η - M₁| + |M₁ - M₂| + |M₂ - M₃| := by
          gcongr
          exact abs_add_le _ _
  change |SMob X T D₁ η - M₃| ≤ _
  linarith

end Cl3DhN2Lattice
end
