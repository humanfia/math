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
import Formal.Cl3DhN2Lattice.L_divisor_3
import Formal.Cl3DhN2Lattice.L_main_term_integral
import Formal.Cl3DhN2Lattice.L_sieve_params
import Formal.Cl3DhN2Lattice.L_sieve_poisson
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
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma archWeight_nonneg {X T : ℝ} {s : ℕ} {η : ℝ → ℝ}
    (hη : ∀ u : ℝ, 0 ≤ η u) (x : Fin 4 → ℝ) :
    0 ≤ archWeight X T s η x := by
  unfold archWeight
  dsimp only
  split_ifs with h
  · unfold psiT psi
    have h1 : 0 ≤ η (syzygyD x (s : ℝ) / X) := hη _
    have h2 : 0 ≤ psiBump (T * (Real.sqrt (syzygyD x (s : ℝ)) / (2 * syzygyY x (s : ℝ)))) := by
      apply ContDiffBump.nonneg
    have h3 : 0 ≤ psiBump (T * (Real.sqrt (syzygyD x (s : ℝ)) / (2 * syzygyZ x (s : ℝ)))) := by
      apply ContDiffBump.nonneg
    have h4 : 0 ≤ (T⁻¹ * (Real.pi / (3 * psiNormConst))) ^ 2 := sq_nonneg _
    have heq :
        η (syzygyD x (s : ℝ) / X) *
          (T⁻¹ * (Real.pi / (3 * psiNormConst) *
            psiBump (T * (Real.sqrt (syzygyD x (s : ℝ)) / (2 * syzygyY x (s : ℝ)))))) *
          (T⁻¹ * (Real.pi / (3 * psiNormConst) *
            psiBump (T * (Real.sqrt (syzygyD x (s : ℝ)) / (2 * syzygyZ x (s : ℝ)))))) =
        η (syzygyD x (s : ℝ) / X) *
          (T⁻¹ * (Real.pi / (3 * psiNormConst))) ^ 2 *
          psiBump (T * (Real.sqrt (syzygyD x (s : ℝ)) / (2 * syzygyY x (s : ℝ)))) *
          psiBump (T * (Real.sqrt (syzygyD x (s : ℝ)) / (2 * syzygyZ x (s : ℝ)))) := by
      ring
    rw [heq]
    positivity
  · exact le_rfl

private lemma fiberIntegral_nonneg {X T : ℝ} {s : ℕ} {η : ℝ → ℝ}
    (hη : ∀ u : ℝ, 0 ≤ η u) :
    0 ≤ fiberIntegral X T s η := by
  unfold fiberIntegral
  exact MeasureTheory.integral_nonneg (fun x => archWeight_nonneg hη x)

private lemma one_le_log_of_eight_le {X : ℝ} (hX : 8 ≤ X) : 1 ≤ Real.log X := by
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have h2 : Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2 : ℝ) = 1 := by
      rw [← Real.exp_add]
      norm_num [Real.exp_zero]
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    nlinarith
  have hexp1 : Real.exp 1 ≤ 8 := by
    have h3 : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
      rw [← Real.exp_add]
      norm_num
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    nlinarith
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log X := Real.log_le_log (Real.exp_pos 1) (le_trans hexp1 hX)

private lemma log_le_self_of_pos {u : ℝ} (hu : 0 < u) : Real.log u ≤ u := by
  have h1 : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  calc Real.log u ≤ Real.log (Real.exp u) := Real.log_le_log hu h1
    _ = u := Real.log_exp u

private lemma log_div_sqrt_le_two {T : ℝ} (hT : 0 < T) :
    Real.log T / Real.sqrt T ≤ 2 := by
  have hsq : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  have hlog : Real.log T = 2 * Real.log (Real.sqrt T) := by
    conv_lhs => rw [← Real.sq_sqrt hT.le]
    rw [Real.log_pow]
    push_cast
    ring
  have hle : Real.log (Real.sqrt T) ≤ Real.sqrt T := log_le_self_of_pos hsq
  rw [div_le_iff₀ hsq]
  linarith

private lemma log_le_4000_rpow {X : ℝ} (hX : 0 < X) :
    Real.log X ≤ 4000 * X ^ (1 / 4000 : ℝ) := by
  have hrpow_pos : 0 < X ^ (1 / 4000 : ℝ) := Real.rpow_pos_of_pos hX _
  have h1 : Real.log (X ^ (1 / 4000 : ℝ)) ≤ X ^ (1 / 4000 : ℝ) :=
    log_le_self_of_pos hrpow_pos
  rw [Real.log_rpow hX] at h1
  linarith

private lemma eta_vanish_outside_Ioc {η : ℝ → ℝ}
    (hη_supp : tsupport η ⊆ Set.Icc (1 / 4 : ℝ) 2) :
    ∀ u : ℝ, u ∉ Set.Ioc (0 : ℝ) 2 → η u = 0 := by
  intro u hu
  by_contra hne
  have hmem : u ∈ Set.Icc (1 / 4 : ℝ) 2 :=
    hη_supp (subset_tsupport η (Function.mem_support.mpr hne))
  exact hu ⟨by linarith [hmem.1], hmem.2⟩

private lemma eta_integral_le_two {η : ℝ → ℝ}
    (hη_cont : Continuous η)
    (hη_bounds : ∀ u : ℝ, 0 ≤ η u ∧ η u ≤ 1)
    (hη_vanish : ∀ u : ℝ, u ∉ Set.Ioc (0 : ℝ) 2 → η u = 0) :
    MeasureTheory.integral
      (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ))) η ≤ 2 := by
  have hind : (Set.Ioi (0 : ℝ)).indicator η = (Set.Ioc (0 : ℝ) 2).indicator η := by
    ext u
    by_cases hu : u ∈ Set.Ioc (0 : ℝ) 2
    · have hu' : u ∈ Set.Ioi (0 : ℝ) := hu.1
      simp [hu, hu']
    · simp [Set.indicator_apply, hu, hη_vanish u hu]
  rw [← MeasureTheory.integral_indicator measurableSet_Ioi, hind,
    MeasureTheory.integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
  calc intervalIntegral η 0 2 MeasureTheory.volume
      ≤ intervalIntegral (fun _ => (1 : ℝ)) 0 2 MeasureTheory.volume :=
        intervalIntegral.integral_mono_on (by norm_num)
          (hη_cont.intervalIntegrable 0 2) intervalIntegrable_const
          (fun u _ => (hη_bounds u).2)
    _ = 2 := by simp

open Classical in
private lemma Emid_eq_indicator (X T D₁ : ℝ) (η : ℝ → ℝ) :
    Emid X T D₁ η =
      ∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊,
        ∑ d ∈ (Finset.Ioc ⌊D₁⌋₊ ⌊D₁ ^ 2⌋₊).filter (fun d : ℕ => Nat.Coprime d (2 * s)),
          (ArithmeticFunction.moebius d : ℝ) ^ 2 *
            (∑' x : Fin 4 → ℤ,
              Set.indicator {x : Fin 4 → ℤ | x ∈ Ubase s ∧ (d : ℤ) ^ 2 ∣ Dnum x}
                (fun x => archWeight X T s η (fun i => (x i : ℝ))) x) := by
  rw [Emid]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun d _ => ?_
  congr 1
  refine tsum_congr fun x => ?_
  rw [Set.indicator_apply]
  apply ite_congr
  · rfl
  · intro _
    rfl
  · intro _
    rfl

theorem sieve_Emid_bound (B : ℕ → ℝ) (hB : ∀ j : ℕ, 0 ≤ B j) :
    ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧
      ∀ (X T D₁ : ℝ), X1 ≤ X →
        T = X ^ (1 / 400 : ℝ) →
        D₁ = X ^ (1 / 32 : ℝ) →
        ∀ (ε₀ : ℝ), X ^ (-(1 / 400 : ℝ)) ≤ ε₀ → ε₀ ≤ (1 / 4 : ℝ) →
        ∀ (η : ℝ → ℝ),
          ContDiff ℝ (⊤ : ℕ∞) η →
          (∀ u : ℝ, 0 ≤ η u ∧ η u ≤ 1) →
          tsupport η ⊆ Set.Icc (1 / 4 : ℝ) 2 →
          (∀ (j : ℕ) (u : ℝ), |iteratedDeriv j η u| ≤ B j * ε₀ ^ (-(j : ℤ))) →
          Emid X T D₁ η ≤ C * X ^ (31 / 32 : ℝ) * Real.log X ∧
            X ^ (1 / 1000 : ℝ) * Emid X T D₁ η ≤ C' * X ^ (97 / 100 : ℝ) := by
  obtain ⟨C_P, hCP_pos, hCP⟩ := sieve_poisson_asymp B hB
  obtain ⟨C_M, hCM_pos, hCM⟩ := main_term_sum_asymp
  let C : ℝ := (Real.pi ^ 4 / 36) * (12 / Real.pi ^ 2 + 8 * C_M) * 7 + 2 * C_P
  let C' : ℝ := 4000 * C
  have hC_pos : 0 < C := by positivity
  have hC'_pos : 0 < C' := by positivity
  refine ⟨C, C', hC_pos, hC'_pos, ?_⟩
  intro X T D₁ hX hT hD₁ ε₀ hε₀_lo hε₀_hi η hη_smooth hη_bounds hη_supp hη_deriv
  have hparams :=
    (sieve_param_bounds X T D₁ (3 * T ^ (3 / 2 : ℝ) * X ^ (1 / 4 : ℝ)) hX hT hD₁ rfl).1
  rcases hparams with ⟨hT_ge_8, _, hD1_gt_5, _, h16T2_gt_4, h16T2_lt_X4, _, _⟩
  have hX_ge_8 : 8 ≤ X := by linarith
  have hX_pos : 0 < X := by linarith
  have hX_ge_1 : 1 ≤ X := by linarith
  have hlogX_ge_1 : 1 ≤ Real.log X := one_le_log_of_eight_le hX_ge_8
  have hlogX_nonneg : 0 ≤ Real.log X := by linarith
  have hT_ge_4 : 4 ≤ T := by linarith
  have hT_pos : 0 < T := by linarith
  have hD1_ge_1 : 1 ≤ D₁ := by linarith
  have hD1_pos : 0 < D₁ := by linarith
  have hlogD1_nonneg : 0 ≤ Real.log D₁ := Real.log_nonneg hD1_ge_1
  have hε₀_lo' : X ^ (-1 / 400 : ℝ) ≤ ε₀ := by
    convert hε₀_lo using 2
    norm_num
  have hCP_η := hCP X T D₁ hX hT hD₁ ε₀ hε₀_lo' hε₀_hi η hη_smooth hη_bounds hη_supp hη_deriv
  have hsigma_nonneg : ∀ s : ℕ, 1 ≤ s → (s : ℝ) < 2 * T → 0 ≤ sigmaGlobal s := by
    intro s hs1 hsT
    have hD1_sq_ge_1 : ((1 : ℕ) : ℝ) ≤ D₁ ^ 2 := by
      have h2 : (1 : ℝ) * 1 ≤ D₁ * D₁ :=
        mul_le_mul hD1_ge_1 hD1_ge_1 zero_le_one hD1_pos.le
      simpa [sq] using h2
    obtain ⟨_, hδ_pos, hδ_le⟩ :=
      hCP_η s hs1 hsT 1 (by simp) le_rfl hD1_sq_ge_1 (Nat.coprime_one_left _) _ rfl
    have h1_div : ((Nat.divisors 1).card : ℝ) / ((1 : ℕ) : ℝ) ^ 2 = 1 := by simp
    rw [h1_div, mul_one] at hδ_le
    have hpi_pos : 0 < Real.pi ^ 4 / 36 := by positivity
    have hmul_pos : 0 < Real.pi ^ 4 / 36 * sigmaGlobal s := lt_of_lt_of_le hδ_pos hδ_le
    exact le_of_lt ((mul_pos_iff_of_pos_left hpi_pos).mp hmul_pos)
  let f_tail : ℕ → ℝ := fun d =>
    if D₁ < (d : ℝ) then ((Nat.divisors d).card : ℝ) / (d : ℝ) ^ 2 else 0
  obtain ⟨hf_summable, hf_tsum_le⟩ := sum_tau_div_sq_tail.2 D₁ hD1_ge_1
  have hf_nonneg : ∀ d : ℕ, 0 ≤ f_tail d := by
    intro d
    dsimp [f_tail]
    split_ifs <;> positivity
  have h_inner : ∀ s ∈ Finset.Ico 1 ⌈2 * T⌉₊,
      (∑ d ∈ (Finset.Ioc ⌊D₁⌋₊ ⌊D₁ ^ 2⌋₊).filter (fun d : ℕ => Nat.Coprime d (2 * s)),
        (ArithmeticFunction.moebius d : ℝ) ^ 2 *
          (∑' x : Fin 4 → ℤ,
            Set.indicator {x : Fin 4 → ℤ | x ∈ Ubase s ∧ (d : ℤ) ^ 2 ∣ Dnum x}
              (fun x => archWeight X T s η (fun i => (x i : ℝ))) x)) ≤
      ((Real.pi ^ 4 / 36) * ((6 + 2 * Real.log D₁) / D₁)) *
        (sigmaGlobal s * fiberIntegral X T s η) +
        D₁ ^ 2 * (C_P * X⁻¹) := by
    intro s hs
    have hs_mem := Finset.mem_Ico.mp hs
    have hs1 : 1 ≤ s := hs_mem.1
    have hsT : (s : ℝ) < 2 * T := Nat.lt_ceil.mp hs_mem.2
    have hfib_nonneg : 0 ≤ fiberIntegral X T s η :=
      fiberIntegral_nonneg (fun u => (hη_bounds u).1)
    have hsig_nonneg : 0 ≤ sigmaGlobal s := hsigma_nonneg s hs1 hsT
    let D_set : Finset ℕ :=
      (Finset.Ioc ⌊D₁⌋₊ ⌊D₁ ^ 2⌋₊).filter (fun d : ℕ => Nat.Coprime d (2 * s))
    have h_term : ∀ d ∈ D_set,
        (ArithmeticFunction.moebius d : ℝ) ^ 2 *
          (∑' x : Fin 4 → ℤ,
            Set.indicator {x : Fin 4 → ℤ | x ∈ Ubase s ∧ (d : ℤ) ^ 2 ∣ Dnum x}
              (fun x => archWeight X T s η (fun i => (x i : ℝ))) x) ≤
        (Real.pi ^ 4 / 36 * sigmaGlobal s * fiberIntegral X T s η) * f_tail d +
          C_P * X⁻¹ := by
      intro d hd
      have hd_mem := Finset.mem_filter.mp hd
      have hd_Ioc := Finset.mem_Ioc.mp hd_mem.1
      have hd_cop : Nat.Coprime d (2 * s) := hd_mem.2
      have hd1 : 1 ≤ d := by omega
      have hd_gt : D₁ < (d : ℝ) := by
        by_contra hle
        exact absurd (Nat.le_floor (not_lt.mp hle)) (not_le_of_gt hd_Ioc.1)
      have hd_le : (d : ℝ) ≤ D₁ ^ 2 :=
        le_trans (by exact_mod_cast hd_Ioc.2) (Nat.floor_le (sq_nonneg D₁))
      by_cases hsq : Squarefree d
      · have hmu : (ArithmeticFunction.moebius d : ℝ) ^ 2 = 1 := by
          rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
          push_cast
          rw [pow_right_comm, neg_one_sq, one_pow]
        rw [hmu, one_mul]
        obtain ⟨h_abs, _, hδ_le⟩ := hCP_η s hs1 hsT d hsq hd1 hd_le hd_cop _ rfl
        have h_le1 :
            (∑' x : Fin 4 → ℤ,
              Set.indicator {x : Fin 4 → ℤ | x ∈ Ubase s ∧ (d : ℤ) ^ 2 ∣ Dnum x}
                (fun x => archWeight X T s η (fun i => (x i : ℝ))) x) -
              (sigmaBase s *
                ∏ p ∈ d.primeFactors, if hp : p.Prime then 1 - @sigmaLocal p 0 ⟨hp⟩ else 1) *
              fiberIntegral X T s η ≤ C_P * X⁻¹ :=
          le_trans (le_abs_self _) h_abs
        have h_le2 := mul_le_mul_of_nonneg_right hδ_le hfib_nonneg
        have hf_eq : f_tail d = ((d.divisors.card : ℝ) / (d : ℝ) ^ 2) := by
          dsimp [f_tail]
          rw [if_pos hd_gt]
        rw [hf_eq]
        have h_rearr :
            Real.pi ^ 4 / 36 * sigmaGlobal s * ((d.divisors.card : ℝ) / (d : ℝ) ^ 2) *
              fiberIntegral X T s η =
            (Real.pi ^ 4 / 36 * sigmaGlobal s * fiberIntegral X T s η) *
              ((d.divisors.card : ℝ) / (d : ℝ) ^ 2) := by ring
        linarith
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
        have hfd : 0 ≤ f_tail d := hf_nonneg d
        have hrhs : 0 ≤ (Real.pi ^ 4 / 36 * sigmaGlobal s * fiberIntegral X T s η) * f_tail d +
            C_P * X⁻¹ := by positivity
        simpa using hrhs
    have h_f_sum_le : ∑ d ∈ D_set, f_tail d ≤ (6 + 2 * Real.log D₁) / D₁ := by
      refine le_trans ?_ hf_tsum_le
      exact ge_of_tendsto hf_summable.hasSum (Filter.eventually_atTop.mpr
        ⟨D_set, fun t ht =>
          Finset.sum_le_sum_of_subset_of_nonneg ht (fun i _ _ => hf_nonneg i)⟩)
    have h_card_d : (D_set.card : ℝ) ≤ D₁ ^ 2 := by
      have hsub : D_set.card ≤ ⌊D₁ ^ 2⌋₊ := by
        calc D_set.card
            ≤ (Finset.Ioc ⌊D₁⌋₊ ⌊D₁ ^ 2⌋₊).card :=
              Finset.card_le_card (Finset.filter_subset _ _)
          _ = ⌊D₁ ^ 2⌋₊ - ⌊D₁⌋₊ := by simp
          _ ≤ ⌊D₁ ^ 2⌋₊ := Nat.sub_le _ _
      exact le_trans (by exact_mod_cast hsub) (Nat.floor_le (sq_nonneg D₁))
    have h_coef_nonneg : 0 ≤ Real.pi ^ 4 / 36 * sigmaGlobal s * fiberIntegral X T s η := by
      positivity
    have h_err_nonneg : 0 ≤ C_P * X⁻¹ := by positivity
    calc ∑ d ∈ D_set,
          (ArithmeticFunction.moebius d : ℝ) ^ 2 *
            (∑' x : Fin 4 → ℤ,
              Set.indicator {x : Fin 4 → ℤ | x ∈ Ubase s ∧ (d : ℤ) ^ 2 ∣ Dnum x}
                (fun x => archWeight X T s η (fun i => (x i : ℝ))) x)
        ≤ ∑ d ∈ D_set,
            ((Real.pi ^ 4 / 36 * sigmaGlobal s * fiberIntegral X T s η) * f_tail d +
              C_P * X⁻¹) := Finset.sum_le_sum h_term
      _ = (Real.pi ^ 4 / 36 * sigmaGlobal s * fiberIntegral X T s η) *
            (∑ d ∈ D_set, f_tail d) +
            (D_set.card : ℝ) * (C_P * X⁻¹) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Real.pi ^ 4 / 36 * sigmaGlobal s * fiberIntegral X T s η) *
            ((6 + 2 * Real.log D₁) / D₁) +
            D₁ ^ 2 * (C_P * X⁻¹) := by
          gcongr
      _ = ((Real.pi ^ 4 / 36) * ((6 + 2 * Real.log D₁) / D₁)) *
            (sigmaGlobal s * fiberIntegral X T s η) +
            D₁ ^ 2 * (C_P * X⁻¹) := by ring
  have h_card_s : ((Finset.Ico 1 ⌈2 * T⌉₊).card : ℝ) ≤ 2 * T := by
    have hceil_pos : 1 ≤ ⌈2 * T⌉₊ := Nat.ceil_pos.mpr (by linarith)
    have hceil_lt : (⌈2 * T⌉₊ : ℝ) < 2 * T + 1 := Nat.ceil_lt_add_one (by linarith)
    rw [Nat.card_Ico, Nat.cast_sub hceil_pos, Nat.cast_one]
    linarith
  have h_Emid_step1 :
      Emid X T D₁ η ≤
        ((Real.pi ^ 4 / 36) * ((6 + 2 * Real.log D₁) / D₁)) *
          (∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊, sigmaGlobal s * fiberIntegral X T s η) +
          (2 * T) * (D₁ ^ 2 * (C_P * X⁻¹)) := by
    rw [Emid_eq_indicator]
    calc ∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊,
          ∑ d ∈ (Finset.Ioc ⌊D₁⌋₊ ⌊D₁ ^ 2⌋₊).filter (fun d : ℕ => Nat.Coprime d (2 * s)),
            (ArithmeticFunction.moebius d : ℝ) ^ 2 *
              (∑' x : Fin 4 → ℤ,
                Set.indicator {x : Fin 4 → ℤ | x ∈ Ubase s ∧ (d : ℤ) ^ 2 ∣ Dnum x}
                  (fun x => archWeight X T s η (fun i => (x i : ℝ))) x)
        ≤ ∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊,
            (((Real.pi ^ 4 / 36) * ((6 + 2 * Real.log D₁) / D₁)) *
              (sigmaGlobal s * fiberIntegral X T s η) +
              D₁ ^ 2 * (C_P * X⁻¹)) := Finset.sum_le_sum h_inner
      _ = ((Real.pi ^ 4 / 36) * ((6 + 2 * Real.log D₁) / D₁)) *
            (∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊, sigmaGlobal s * fiberIntegral X T s η) +
            ((Finset.Ico 1 ⌈2 * T⌉₊).card : ℝ) * (D₁ ^ 2 * (C_P * X⁻¹)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((Real.pi ^ 4 / 36) * ((6 + 2 * Real.log D₁) / D₁)) *
            (∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊, sigmaGlobal s * fiberIntegral X T s η) +
            (2 * T) * (D₁ ^ 2 * (C_P * X⁻¹)) := by
          gcongr
  have hη_cont : Continuous η := hη_smooth.continuous
  have hη_vanish : ∀ u : ℝ, u ∉ Set.Ioc (0 : ℝ) 2 → η u = 0 := eta_vanish_outside_Ioc hη_supp
  have hM_bound :=
    hCM X T hX_pos hT_ge_4 η hη_cont.measurable (fun u => (hη_bounds u).1)
      ⟨1, fun u => (hη_bounds u).2⟩ hη_vanish
  let I_η : ℝ := MeasureTheory.integral
    (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ))) η
  have hI_nonneg : 0 ≤ I_η := MeasureTheory.integral_nonneg (fun u => (hη_bounds u).1)
  have hI_le_2 : I_η ≤ 2 := eta_integral_le_two hη_cont hη_bounds hη_vanish
  have hlogT_nonneg : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have h_logT_sqrtT : X * Real.log T / Real.sqrt T ≤ 2 * X := by
    have h1 : Real.log T / Real.sqrt T ≤ 2 := log_div_sqrt_le_two hT_pos
    calc X * Real.log T / Real.sqrt T
        = X * (Real.log T / Real.sqrt T) := mul_div_assoc X _ _
      _ ≤ X * 2 := mul_le_mul_of_nonneg_left h1 hX_pos.le
      _ = 2 * X := mul_comm _ _
  have h_Smain_le :
      (∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊, sigmaGlobal s * fiberIntegral X T s η) ≤
        (12 / Real.pi ^ 2 + 8 * C_M) * X := by
    have h1 :
        (1 / 2 : ℝ) * (∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊, sigmaGlobal s * fiberIntegral X T s η) -
          I_η * (3 / Real.pi ^ 2) * X ≤
          C_M * I_η * (X * Real.log T / Real.sqrt T) :=
      le_trans (le_abs_self _) hM_bound
    have h2 : I_η * (3 / Real.pi ^ 2) * X ≤ 2 * (3 / Real.pi ^ 2) * X := by gcongr
    have h3 : C_M * I_η * (X * Real.log T / Real.sqrt T) ≤ C_M * 2 * (2 * X) := by
      have hnonneg : 0 ≤ X * Real.log T / Real.sqrt T := by positivity
      gcongr
    have h4 :
        2 * (2 * (3 / Real.pi ^ 2) * X + C_M * 2 * (2 * X)) =
          (12 / Real.pi ^ 2 + 8 * C_M) * X := by ring
    linarith
  have hX_div_D1 : X / D₁ = X ^ (31 / 32 : ℝ) := by
    have hD1_ne : D₁ ≠ 0 := hD1_pos.ne'
    rw [div_eq_iff hD1_ne, hD₁, ← Real.rpow_add hX_pos]
    norm_num [Real.rpow_one]
  have h_logD1_bound : 6 + 2 * Real.log D₁ ≤ 7 * Real.log X := by
    rw [hD₁, Real.log_rpow hX_pos]
    linarith
  have h_main_part :
      ((Real.pi ^ 4 / 36) * ((6 + 2 * Real.log D₁) / D₁)) *
        (∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊, sigmaGlobal s * fiberIntegral X T s η) ≤
      (Real.pi ^ 4 / 36) * (12 / Real.pi ^ 2 + 8 * C_M) * 7 *
        X ^ (31 / 32 : ℝ) * Real.log X := by
    have h1 :
        ((Real.pi ^ 4 / 36) * ((6 + 2 * Real.log D₁) / D₁)) *
          (∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊, sigmaGlobal s * fiberIntegral X T s η) ≤
        ((Real.pi ^ 4 / 36) * ((6 + 2 * Real.log D₁) / D₁)) *
          ((12 / Real.pi ^ 2 + 8 * C_M) * X) := by
      gcongr
    have h2 :
        X * ((6 + 2 * Real.log D₁) / D₁) ≤ 7 * (X ^ (31 / 32 : ℝ) * Real.log X) := by
      calc X * ((6 + 2 * Real.log D₁) / D₁)
          = (X / D₁) * (6 + 2 * Real.log D₁) := by ring
        _ = X ^ (31 / 32 : ℝ) * (6 + 2 * Real.log D₁) := by rw [hX_div_D1]
        _ ≤ X ^ (31 / 32 : ℝ) * (7 * Real.log X) := by gcongr
        _ = 7 * (X ^ (31 / 32 : ℝ) * Real.log X) := by ring
    calc ((Real.pi ^ 4 / 36) * ((6 + 2 * Real.log D₁) / D₁)) *
          (∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊, sigmaGlobal s * fiberIntegral X T s η)
        ≤ ((Real.pi ^ 4 / 36) * ((6 + 2 * Real.log D₁) / D₁)) *
            ((12 / Real.pi ^ 2 + 8 * C_M) * X) := h1
      _ = ((Real.pi ^ 4 / 36) * (12 / Real.pi ^ 2 + 8 * C_M)) *
            (X * ((6 + 2 * Real.log D₁) / D₁)) := by ring
      _ ≤ ((Real.pi ^ 4 / 36) * (12 / Real.pi ^ 2 + 8 * C_M)) *
            (7 * (X ^ (31 / 32 : ℝ) * Real.log X)) := by gcongr
      _ = (Real.pi ^ 4 / 36) * (12 / Real.pi ^ 2 + 8 * C_M) * 7 *
            X ^ (31 / 32 : ℝ) * Real.log X := by ring
  have hD1_sq : D₁ ^ 2 = X ^ (1 / 16 : ℝ) := by
    rw [hD₁, sq, ← Real.rpow_add hX_pos]
    congr 1
    norm_num
  have hTD1X_eq : T * D₁ ^ 2 * X⁻¹ = X ^ (-374 / 400 : ℝ) := by
    rw [hT, hD1_sq, ← Real.rpow_neg_one X, ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
    congr 1
    norm_num
  have h_err_part :
      (2 * T) * (D₁ ^ 2 * (C_P * X⁻¹)) ≤ 2 * C_P * X ^ (31 / 32 : ℝ) * Real.log X := by
    have h1 : T * D₁ ^ 2 * X⁻¹ ≤ X ^ (31 / 32 : ℝ) := by
      rw [hTD1X_eq]
      exact Real.rpow_le_rpow_of_exponent_le hX_ge_1 (by norm_num)
    have h2 : X ^ (31 / 32 : ℝ) ≤ X ^ (31 / 32 : ℝ) * Real.log X :=
      le_mul_of_one_le_right (by positivity) hlogX_ge_1
    have h3 : T * D₁ ^ 2 * X⁻¹ ≤ X ^ (31 / 32 : ℝ) * Real.log X := le_trans h1 h2
    calc (2 * T) * (D₁ ^ 2 * (C_P * X⁻¹))
        = (2 * C_P) * (T * D₁ ^ 2 * X⁻¹) := by ring
      _ ≤ (2 * C_P) * (X ^ (31 / 32 : ℝ) * Real.log X) := by gcongr
      _ = 2 * C_P * X ^ (31 / 32 : ℝ) * Real.log X := by ring
  have hEmid_bound1 : Emid X T D₁ η ≤ C * X ^ (31 / 32 : ℝ) * Real.log X := by
    have hsum :
        (Real.pi ^ 4 / 36) * (12 / Real.pi ^ 2 + 8 * C_M) * 7 *
          X ^ (31 / 32 : ℝ) * Real.log X +
          2 * C_P * X ^ (31 / 32 : ℝ) * Real.log X =
        C * X ^ (31 / 32 : ℝ) * Real.log X := by
      dsimp [C]
      ring
    linarith [h_Emid_step1, h_main_part, h_err_part, hsum]
  have hEmid_bound2 : X ^ (1 / 1000 : ℝ) * Emid X T D₁ η ≤ C' * X ^ (97 / 100 : ℝ) := by
    have hlog_bound : Real.log X ≤ 4000 * X ^ (1 / 4000 : ℝ) := log_le_4000_rpow hX_pos
    have hrpow_combine :
        X ^ (1 / 1000 : ℝ) * X ^ (31 / 32 : ℝ) * X ^ (1 / 4000 : ℝ) = X ^ (97 / 100 : ℝ) := by
      rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
      congr 1
      norm_num
    calc X ^ (1 / 1000 : ℝ) * Emid X T D₁ η
        ≤ X ^ (1 / 1000 : ℝ) * (C * X ^ (31 / 32 : ℝ) * Real.log X) := by gcongr
      _ ≤ X ^ (1 / 1000 : ℝ) * (C * X ^ (31 / 32 : ℝ) * (4000 * X ^ (1 / 4000 : ℝ))) := by
          gcongr
      _ = C' * (X ^ (1 / 1000 : ℝ) * X ^ (31 / 32 : ℝ) * X ^ (1 / 4000 : ℝ)) := by
          dsimp [C']
          ring
      _ = C' * X ^ (97 / 100 : ℝ) := by rw [hrpow_combine]
  exact ⟨hEmid_bound1, hEmid_bound2⟩

end Cl3DhN2Lattice
end
