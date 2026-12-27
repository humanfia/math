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
import Formal.Cl3DhN2Lattice.D_Dp
import Formal.Cl3DhN2Lattice.D_quad_field
import Formal.Cl3DhN2Lattice.D_syzygy
import Formal.Cl3DhN2Lattice.D_valid
import Formal.Cl3DhN2Lattice.D_psi
import Formal.Cl3DhN2Lattice.D_eisenstein
import Formal.Cl3DhN2Lattice.D_reduced_form
import Formal.Cl3DhN2Lattice.D_W_Sfund
import Formal.Cl3DhN2Lattice.D_local_U
import Formal.Cl3DhN2Lattice.D_rescaled
import Formal.Cl3DhN2Lattice.D_eta_up
import Formal.Cl3DhN2Lattice.L_psi_props
import Formal.Cl3DhN2Lattice.L_eisenstein_inv
import Formal.Cl3DhN2Lattice.L_eisenstein_b
import Formal.Cl3DhN2Lattice.L_eisenstein_c
import Formal.Cl3DhN2Lattice.L_reduced_form_unique
import Formal.Cl3DhN2Lattice.L_global_unfolding
import Formal.Cl3DhN2Lattice.L_cuspidal
import Formal.Cl3DhN2Lattice.L_local_struct_1
import Formal.Cl3DhN2Lattice.L_local_struct_2
import Formal.Cl3DhN2Lattice.L_local_struct_4
import Formal.Cl3DhN2Lattice.P_densities
import Formal.Cl3DhN2Lattice.L_main_term_integral
import Formal.Cl3DhN2Lattice.L_poisson
import Formal.Cl3DhN2Lattice.L_crt_congruence_density
import Formal.Cl3DhN2Lattice.D_local_Ip
import Formal.Cl3DhN2Lattice.D_local_quad
import Formal.Cl3DhN2Lattice.D_padic_meas
import Formal.Cl3DhN2Lattice.D_quad_order

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma etaUp_props :
    ContDiff ℝ (⊤ : ℕ∞) etaUp ∧
    (∀ u : ℝ, 0 ≤ etaUp u) ∧
    (∀ u : ℝ, etaUp u ≤ 1) ∧
    tsupport etaUp = Set.Icc (1 / 4 : ℝ) (5 / 4) ∧
    (∀ u : ℝ, u ∈ Set.Icc (1 / 2 : ℝ) 1 → etaUp u = 1) ∧
    (∀ u : ℝ, u ∉ Set.Icc (1 / 4 : ℝ) (5 / 4) → etaUp u = 0) := by
  have htsupp : tsupport etaUp = Set.Icc (1 / 4 : ℝ) (5 / 4) := by
    change tsupport ⇑etaUpBump = _
    rw [etaUpBump.tsupport_eq, Real.closedBall_eq_Icc]
    norm_num [etaUpBump]
  refine ⟨etaUpBump.contDiff, fun _ => etaUpBump.nonneg, fun _ => etaUpBump.le_one, htsupp, ?_, ?_⟩
  · intro u hu
    apply etaUpBump.one_of_mem_closedBall
    rw [Real.closedBall_eq_Icc]
    have hIcc : Set.Icc ((3 / 4 : ℝ) - etaUpBump.rIn) (3 / 4 + etaUpBump.rIn) =
        Set.Icc (1 / 2 : ℝ) 1 := by
      norm_num [etaUpBump]
    rwa [hIcc]
  · intro u hu
    by_contra hne
    exact hu (htsupp ▸ subset_tsupport etaUp (Function.mem_support.mpr hne))

private lemma exists_etaUp_deriv_bound :
    ∃ B : ℕ → ℝ, (∀ j : ℕ, 0 ≤ B j) ∧
      ∀ j : ℕ, ∀ u : ℝ, |iteratedDeriv j etaUp u| ≤ B j * (1 / 4 : ℝ) ^ (-(j : ℤ)) := by
  have hM : ∀ j : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ, |iteratedDeriv j etaUp u| ≤ M := by
    intro j
    have hj_le : ((j : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
      WithTop.coe_le_coe.mpr le_top
    have hcont : Continuous (iteratedDeriv j etaUp) :=
      etaUp_props.1.continuous_iteratedDeriv j hj_le
    obtain ⟨C, hC⟩ :=
      isCompact_Icc.exists_bound_of_continuousOn
        (s := Set.Icc (1 / 4 : ℝ) (5 / 4)) hcont.continuousOn
    refine ⟨max C 0, le_max_right _ _, fun u => ?_⟩
    by_cases hu : u ∈ Set.Icc (1 / 4 : ℝ) (5 / 4)
    · have h1 := hC u hu
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (le_max_left _ _)
    · have hev : etaUp =ᶠ[nhds u] (fun _ : ℝ => (0 : ℝ)) :=
        Filter.eventuallyEq_of_mem (isClosed_Icc.isOpen_compl.mem_nhds hu)
          (fun y hy => etaUp_props.2.2.2.2.2 y hy)
      have hz : iteratedDeriv j etaUp u = 0 := by
        rw [hev.iteratedDeriv_eq]
        rcases j with _ | j <;> simp
      rw [hz, abs_zero]
      exact le_max_right _ _
  choose M hM_nonneg hM_bound using hM
  refine ⟨fun j => (1 / 4 : ℝ) ^ j * M j,
    fun j => mul_nonneg (by positivity) (hM_nonneg j), fun j u => ?_⟩
  have hpow : (1 / 4 : ℝ) ^ j * (1 / 4 : ℝ) ^ (-(j : ℤ)) = 1 := by
    rw [← zpow_natCast (1 / 4 : ℝ) j, ← zpow_add₀ (by norm_num : (1 / 4 : ℝ) ≠ 0),
      add_neg_cancel, zpow_zero]
  calc |iteratedDeriv j etaUp u|
      ≤ M j := hM_bound j u
    _ = M j * ((1 / 4 : ℝ) ^ j * (1 / 4 : ℝ) ^ (-(j : ℤ))) := by rw [hpow, mul_one]
    _ = (1 / 4 : ℝ) ^ j * M j * (1 / 4 : ℝ) ^ (-(j : ℤ)) := by ring

private lemma archWeight_nonneg_etaUp (X T : ℝ) (hT : 0 < T) (s : ℕ) (x : Fin 4 → ℝ) :
    0 ≤ archWeight X T s etaUp x := by
  change 0 ≤ if 0 < syzygyY x (s : ℝ) ∧ 0 < syzygyZ x (s : ℝ) ∧ 0 < syzygyD x (s : ℝ) then
    etaUp (syzygyD x (s : ℝ) / X) *
      psiT T (Real.sqrt (syzygyD x (s : ℝ)) / (2 * syzygyY x (s : ℝ))) *
      psiT T (Real.sqrt (syzygyD x (s : ℝ)) / (2 * syzygyZ x (s : ℝ)))
  else 0
  split_ifs with h
  · have hpsi1 : 0 ≤ psiT T (Real.sqrt (syzygyD x (s : ℝ)) / (2 * syzygyY x (s : ℝ))) :=
      ((psi_integral_eq.2.2.2.2.2 T hT).1 _).1
    have hpsi2 : 0 ≤ psiT T (Real.sqrt (syzygyD x (s : ℝ)) / (2 * syzygyZ x (s : ℝ))) :=
      ((psi_integral_eq.2.2.2.2.2 T hT).1 _).1
    have heta : 0 ≤ etaUp (syzygyD x (s : ℝ) / X) := etaUp_props.2.1 _
    positivity
  · exact le_rfl

private lemma syzygy_int_coords_bound (x : Fin 4 → ℤ) (K : ℤ)
    (hY_ge : 1 ≤ x 0 ^ 2 + x 1 * x 2) (hY_le : x 0 ^ 2 + x 1 * x 2 ≤ K)
    (hZ_ge : 1 ≤ x 1 ^ 2 + x 0 * x 3) (hZ_le : x 1 ^ 2 + x 0 * x 3 ≤ K)
    (hD_ge : 1 ≤ 4 * (x 0 ^ 2 + x 1 * x 2) * (x 1 ^ 2 + x 0 * x 3) -
      (x 2 * x 3 - x 0 * x 1) ^ 2) :
    ∀ i : Fin 4, |x i| ≤ 8 * K ^ 3 + 2 := by
  obtain ⟨Y₁, hY₁⟩ : ∃ Y₁ : ℤ, Y₁ = x 0 ^ 2 + x 1 * x 2 := ⟨_, rfl⟩
  obtain ⟨Z₁, hZ₁⟩ : ∃ Z₁ : ℤ, Z₁ = x 1 ^ 2 + x 0 * x 3 := ⟨_, rfl⟩
  obtain ⟨R₁, hR₁⟩ : ∃ R₁ : ℤ, R₁ = x 2 * x 3 - x 0 * x 1 := ⟨_, rfl⟩
  rw [← hY₁] at hY_ge hY_le hD_ge
  rw [← hZ₁] at hZ_ge hZ_le hD_ge
  rw [← hR₁] at hD_ge
  have hK_ge : 1 ≤ K := hY_ge.trans hY_le
  have hK2 : K ≤ K ^ 2 := by nlinarith
  have hK3 : K ^ 2 ≤ K ^ 3 := by nlinarith
  have hid1 : (2 * Z₁ * x 0 + R₁ * x 1) ^ 2 + (4 * Y₁ * Z₁ - R₁ ^ 2) * x 1 ^ 2 =
      4 * Y₁ * Z₁ ^ 2 := by
    rw [hY₁, hZ₁, hR₁]; ring
  have hid0 : (2 * Y₁ * x 1 + R₁ * x 0) ^ 2 + (4 * Y₁ * Z₁ - R₁ ^ 2) * x 0 ^ 2 =
      4 * Z₁ * Y₁ ^ 2 := by
    rw [hY₁, hZ₁, hR₁]; ring
  have hx1_sq : x 1 ^ 2 ≤ 4 * K ^ 3 := by
    have h1 : x 1 ^ 2 ≤ (4 * Y₁ * Z₁ - R₁ ^ 2) * x 1 ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) hD_ge
    have h2 : (4 * Y₁ * Z₁ - R₁ ^ 2) * x 1 ^ 2 ≤ 4 * Y₁ * Z₁ ^ 2 := by
      linarith [hid1, sq_nonneg (2 * Z₁ * x 0 + R₁ * x 1)]
    have hZ2 : Z₁ ^ 2 ≤ K ^ 2 := by nlinarith
    have h3 : 4 * Y₁ * Z₁ ^ 2 ≤ 4 * K ^ 3 := by nlinarith
    linarith
  have hx0_sq : x 0 ^ 2 ≤ 4 * K ^ 3 := by
    have h1 : x 0 ^ 2 ≤ (4 * Y₁ * Z₁ - R₁ ^ 2) * x 0 ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) hD_ge
    have h2 : (4 * Y₁ * Z₁ - R₁ ^ 2) * x 0 ^ 2 ≤ 4 * Z₁ * Y₁ ^ 2 := by
      linarith [hid0, sq_nonneg (2 * Y₁ * x 1 + R₁ * x 0)]
    have hY2 : Y₁ ^ 2 ≤ K ^ 2 := by nlinarith
    have h3 : 4 * Z₁ * Y₁ ^ 2 ≤ 4 * K ^ 3 := by nlinarith
    linarith
  have hR1_sq : R₁ ^ 2 ≤ 4 * K ^ 2 := by
    have hYZ : Y₁ * Z₁ ≤ K ^ 2 := by nlinarith
    linarith
  have habs_le_sq : ∀ a : ℤ, |a| ≤ a ^ 2 + 1 := fun a => by
    have h1 : 0 ≤ (|a| - 1) ^ 2 := sq_nonneg (|a| - 1)
    have h2 : |a| ^ 2 = a ^ 2 := sq_abs a
    have h3 : 0 ≤ |a| := abs_nonneg a
    linarith [show (|a| - 1) ^ 2 = |a| ^ 2 - 2 * |a| + 1 by ring]
  have hR_abs : |R₁| ≤ 4 * K ^ 3 + 1 := by
    have := habs_le_sq R₁
    linarith
  have hx0_abs : |x 0| ≤ 8 * K ^ 3 + 2 := by
    have := habs_le_sq (x 0)
    linarith
  have hx1_abs : |x 1| ≤ 8 * K ^ 3 + 2 := by
    have := habs_le_sq (x 1)
    linarith
  have hx2_abs : |x 2| ≤ 8 * K ^ 3 + 2 := by
    by_cases hx10 : x 1 = 0
    · have hZ0 : x 0 * x 3 = Z₁ := by rw [hZ₁, hx10]; ring
      have hx30 : x 3 ≠ 0 := by intro h0; rw [h0, mul_zero] at hZ0; omega
      have hx3_ge : 1 ≤ |x 3| := Int.one_le_abs hx30
      have hR0 : x 2 * x 3 = R₁ := by rw [hR₁, hx10]; ring
      have hle : |x 2| ≤ |R₁| := by
        calc |x 2| ≤ |x 2| * |x 3| := le_mul_of_one_le_right (abs_nonneg _) hx3_ge
          _ = |x 2 * x 3| := (abs_mul _ _).symm
          _ = |R₁| := by rw [hR0]
      linarith
    · have hx1_ge : 1 ≤ |x 1| := Int.one_le_abs hx10
      have hprod : x 1 * x 2 = Y₁ + -(x 0 ^ 2) := by rw [hY₁]; ring
      have hle : |x 2| ≤ Y₁ + x 0 ^ 2 := by
        calc |x 2| ≤ |x 1| * |x 2| := le_mul_of_one_le_left (abs_nonneg _) hx1_ge
          _ = |x 1 * x 2| := (abs_mul _ _).symm
          _ = |Y₁ + -(x 0 ^ 2)| := by rw [hprod]
          _ ≤ |Y₁| + |-(x 0 ^ 2)| := abs_add_le _ _
          _ = Y₁ + x 0 ^ 2 := by
              rw [abs_of_nonneg (by linarith : 0 ≤ Y₁), abs_neg, abs_of_nonneg (sq_nonneg (x 0))]
      linarith
  have hx3_abs : |x 3| ≤ 8 * K ^ 3 + 2 := by
    by_cases hx00 : x 0 = 0
    · have hY0 : x 1 * x 2 = Y₁ := by rw [hY₁, hx00]; ring
      have hx20 : x 2 ≠ 0 := by intro h0; rw [h0, mul_zero] at hY0; omega
      have hx2_ge : 1 ≤ |x 2| := Int.one_le_abs hx20
      have hR0 : x 2 * x 3 = R₁ := by rw [hR₁, hx00]; ring
      have hle : |x 3| ≤ |R₁| := by
        calc |x 3| ≤ |x 2| * |x 3| := le_mul_of_one_le_left (abs_nonneg _) hx2_ge
          _ = |x 2 * x 3| := (abs_mul _ _).symm
          _ = |R₁| := by rw [hR0]
      linarith
    · have hx0_ge : 1 ≤ |x 0| := Int.one_le_abs hx00
      have hprod : x 0 * x 3 = Z₁ + -(x 1 ^ 2) := by rw [hZ₁]; ring
      have hle : |x 3| ≤ Z₁ + x 1 ^ 2 := by
        calc |x 3| ≤ |x 0| * |x 3| := le_mul_of_one_le_left (abs_nonneg _) hx0_ge
          _ = |x 0 * x 3| := (abs_mul _ _).symm
          _ = |Z₁ + -(x 1 ^ 2)| := by rw [hprod]
          _ ≤ |Z₁| + |-(x 1 ^ 2)| := abs_add_le _ _
          _ = Z₁ + x 1 ^ 2 := by
              rw [abs_of_nonneg (by linarith : 0 ≤ Z₁), abs_neg, abs_of_nonneg (sq_nonneg (x 1))]
      linarith
  intro i
  fin_cases i
  · exact hx0_abs
  · exact hx1_abs
  · exact hx2_abs
  · exact hx3_abs

private lemma archWeight_etaUp_finite_support (X T : ℝ) (hX : 0 < X) (hT : 0 < T)
    (s : ℕ) (hs : 1 ≤ s) :
    ∃ S : Finset (Fin 4 → ℤ),
      ∀ x : Fin 4 → ℤ, x ∉ S → archWeight X T s etaUp (fun i => (x i : ℝ)) = 0 := by
  obtain ⟨K, hK_def⟩ : ∃ K : ℤ, K = (⌈(s : ℝ) ^ 2 * (T * Real.sqrt (2 * X))⌉₊ : ℤ) + 1 :=
    ⟨_, rfl⟩
  let Bnd : ℤ := 8 * K ^ 3 + 2
  refine ⟨Fintype.piFinset (fun _ : Fin 4 => Finset.Icc (-Bnd) Bnd), fun x hx => ?_⟩
  by_contra hne
  apply hx
  let xR : Fin 4 → ℝ := fun i => (x i : ℝ)
  let y : ℝ := syzygyY xR (s : ℝ)
  let z : ℝ := syzygyZ xR (s : ℝ)
  let D : ℝ := syzygyD xR (s : ℝ)
  have hcond : 0 < y ∧ 0 < z ∧ 0 < D ∧
      etaUp (D / X) * psiT T (Real.sqrt D / (2 * y)) * psiT T (Real.sqrt D / (2 * z)) ≠ 0 := by
    have hne' : (if 0 < y ∧ 0 < z ∧ 0 < D then
        etaUp (D / X) * psiT T (Real.sqrt D / (2 * y)) * psiT T (Real.sqrt D / (2 * z))
      else 0) ≠ 0 := hne
    by_cases hc : 0 < y ∧ 0 < z ∧ 0 < D
    · rw [if_pos hc] at hne'
      exact ⟨hc.1, hc.2.1, hc.2.2, hne'⟩
    · rw [if_neg hc] at hne'
      exact (hne' rfl).elim
  obtain ⟨hy_pos, hz_pos, hD_pos, hprod_ne⟩ := hcond
  have heta_ne : etaUp (D / X) ≠ 0 := fun h0 => hprod_ne (by simp [h0])
  have hpsi1_ne : psiT T (Real.sqrt D / (2 * y)) ≠ 0 := fun h0 => hprod_ne (by simp [h0])
  have hpsi2_ne : psiT T (Real.sqrt D / (2 * z)) ≠ 0 := fun h0 => hprod_ne (by simp [h0])
  have hD_le : D ≤ 2 * X := by
    have hmem : D / X ∈ Set.Icc (1 / 4 : ℝ) (5 / 4) := by
      by_contra hnm
      exact heta_ne (etaUp_props.2.2.2.2.2 _ hnm)
    have h1 := (div_le_iff₀ hX).mp hmem.2
    linarith
  have hy_lt : y ≤ T * Real.sqrt (2 * X) := by
    have hmem : Real.sqrt D / (2 * y) ∈ Set.Ioo (1 / (2 * T)) (2 / T) := by
      by_contra hnm
      exact hpsi1_ne ((psi_integral_eq.2.2.2.2.2 T hT).2 _ hnm)
    have h1 : 2 * y < 2 * T * Real.sqrt D := by
      have := (div_lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * T)
        (by positivity : (0 : ℝ) < 2 * y)).mp hmem.1
      linarith
    have hsqrt : Real.sqrt D ≤ Real.sqrt (2 * X) := Real.sqrt_le_sqrt hD_le
    nlinarith
  have hz_lt : z ≤ T * Real.sqrt (2 * X) := by
    have hmem : Real.sqrt D / (2 * z) ∈ Set.Ioo (1 / (2 * T)) (2 / T) := by
      by_contra hnm
      exact hpsi2_ne ((psi_integral_eq.2.2.2.2.2 T hT).2 _ hnm)
    have h1 : 2 * z < 2 * T * Real.sqrt D := by
      have := (div_lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * T)
        (by positivity : (0 : ℝ) < 2 * z)).mp hmem.1
      linarith
    have hsqrt : Real.sqrt D ≤ Real.sqrt (2 * X) := Real.sqrt_le_sqrt hD_le
    nlinarith
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_ne : (s : ℝ) ≠ 0 := hs_pos.ne'
  have hs2_pos : (0 : ℝ) < (s : ℝ) ^ 2 := pow_pos hs_pos 2
  have hs6_pos : (0 : ℝ) < (s : ℝ) ^ 6 := pow_pos hs_pos 6
  have hY1_eq : ((x 0 ^ 2 + x 1 * x 2 : ℤ) : ℝ) = (s : ℝ) ^ 2 * y := by
    dsimp [y, syzygyY, xR]
    field_simp
    push_cast
    ring
  have hZ1_eq : ((x 1 ^ 2 + x 0 * x 3 : ℤ) : ℝ) = (s : ℝ) ^ 2 * z := by
    dsimp [z, syzygyZ, xR]
    field_simp
    push_cast
    ring
  have hD1_eq : ((4 * (x 0 ^ 2 + x 1 * x 2) * (x 1 ^ 2 + x 0 * x 3) -
      (x 2 * x 3 - x 0 * x 1) ^ 2 : ℤ) : ℝ) = (s : ℝ) ^ 6 * D := by
    dsimp [D, syzygyD, syzygyY, syzygyZ, syzygyR, xR]
    field_simp
    push_cast
    ring
  have hY1_ge : 1 ≤ x 0 ^ 2 + x 1 * x 2 := by
    have hpos : ((0 : ℤ) : ℝ) < ((x 0 ^ 2 + x 1 * x 2 : ℤ) : ℝ) := by
      rw [Int.cast_zero, hY1_eq]
      exact mul_pos hs2_pos hy_pos
    have hposZ : (0 : ℤ) < x 0 ^ 2 + x 1 * x 2 := Int.cast_lt.mp hpos
    omega
  have hZ1_ge : 1 ≤ x 1 ^ 2 + x 0 * x 3 := by
    have hpos : ((0 : ℤ) : ℝ) < ((x 1 ^ 2 + x 0 * x 3 : ℤ) : ℝ) := by
      rw [Int.cast_zero, hZ1_eq]
      exact mul_pos hs2_pos hz_pos
    have hposZ : (0 : ℤ) < x 1 ^ 2 + x 0 * x 3 := Int.cast_lt.mp hpos
    omega
  have hD1_ge : 1 ≤ 4 * (x 0 ^ 2 + x 1 * x 2) * (x 1 ^ 2 + x 0 * x 3) -
      (x 2 * x 3 - x 0 * x 1) ^ 2 := by
    have hpos : ((0 : ℤ) : ℝ) < ((4 * (x 0 ^ 2 + x 1 * x 2) * (x 1 ^ 2 + x 0 * x 3) -
        (x 2 * x 3 - x 0 * x 1) ^ 2 : ℤ) : ℝ) := by
      rw [Int.cast_zero, hD1_eq]
      exact mul_pos hs6_pos hD_pos
    have hposZ : (0 : ℤ) < 4 * (x 0 ^ 2 + x 1 * x 2) * (x 1 ^ 2 + x 0 * x 3) -
        (x 2 * x 3 - x 0 * x 1) ^ 2 := Int.cast_lt.mp hpos
    omega
  have hY1_le : x 0 ^ 2 + x 1 * x 2 ≤ K := by
    have hceil : ((x 0 ^ 2 + x 1 * x 2 : ℤ) : ℝ) ≤ (K : ℝ) := by
      calc ((x 0 ^ 2 + x 1 * x 2 : ℤ) : ℝ) = (s : ℝ) ^ 2 * y := hY1_eq
        _ ≤ (s : ℝ) ^ 2 * (T * Real.sqrt (2 * X)) := by gcongr
        _ ≤ (⌈(s : ℝ) ^ 2 * (T * Real.sqrt (2 * X))⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ (K : ℝ) := by rw [hK_def]; push_cast; linarith
    exact Int.cast_le.mp hceil
  have hZ1_le : x 1 ^ 2 + x 0 * x 3 ≤ K := by
    have hceil : ((x 1 ^ 2 + x 0 * x 3 : ℤ) : ℝ) ≤ (K : ℝ) := by
      calc ((x 1 ^ 2 + x 0 * x 3 : ℤ) : ℝ) = (s : ℝ) ^ 2 * z := hZ1_eq
        _ ≤ (s : ℝ) ^ 2 * (T * Real.sqrt (2 * X)) := by gcongr
        _ ≤ (⌈(s : ℝ) ^ 2 * (T * Real.sqrt (2 * X))⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ (K : ℝ) := by rw [hK_def]; push_cast; linarith
    exact Int.cast_le.mp hceil
  have hcoords := syzygy_int_coords_bound x K hY1_ge hY1_le hZ1_ge hZ1_le hD1_ge
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc, ← abs_le]
  exact hcoords i

open Classical in
private lemma mem_FMinus_iff (X : ℝ) (d : ℤ) :
    d ∈ FMinus X ↔ ∃ D : ℕ, 1 ≤ D ∧ D ≤ ⌊X⌋₊ ∧ IsNegFundDisc D ∧ -(D : ℤ) = d := by
  unfold FMinus
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp [Bind.bind, Pure.pure] at hx
    obtain ⟨D, hD⟩ := hx
    refine ⟨D, ?_⟩
    aesop
  · rintro ⟨D, h1, h2, h3, rfl⟩
    refine ⟨(D : ℤ), ?_, rfl⟩
    simp [Bind.bind, Pure.pure]
    aesop

private lemma FMinus_mono {X₁ X₂ : ℝ} (h : X₁ ≤ X₂) : FMinus X₁ ⊆ FMinus X₂ := by
  intro d hd
  rw [mem_FMinus_iff] at hd ⊢
  obtain ⟨D, h1, h2, hfund, rfl⟩ := hd
  exact ⟨D, h1, h2.trans (Nat.floor_mono h), hfund, rfl⟩

private lemma mem_FMinus_sdiff_props {Y : ℝ} (hY : 16 ≤ Y) {d : ℤ}
    (hd : d ∈ FMinus Y \ FMinus (Y / 2)) :
    IsNegFundDisc d.natAbs ∧ IsNegDisc d.natAbs ∧ 4 < d.natAbs ∧
      Y / 2 < (d.natAbs : ℝ) ∧ (d.natAbs : ℝ) ≤ Y := by
  rw [Finset.mem_sdiff, mem_FMinus_iff, mem_FMinus_iff] at hd
  obtain ⟨⟨D, hD1, hD_le, hD_fund, rfl⟩, hdY2⟩ := hd
  have habs : (-(D : ℤ)).natAbs = D := (Int.natAbs_neg (D : ℤ)).trans (Int.natAbs_natCast D)
  rw [habs]
  have hDY : (D : ℝ) ≤ Y := (Nat.cast_le.mpr hD_le).trans (Nat.floor_le (by linarith))
  have hY2D : Y / 2 < (D : ℝ) := by
    by_contra hnot
    exact hdY2 ⟨D, hD1, Nat.le_floor (not_lt.mp hnot), hD_fund, rfl⟩
  have hD_gt4 : 4 < D := by
    have : (4 : ℝ) < (D : ℝ) := by linarith
    exact_mod_cast this
  have hD_disc : IsNegDisc D := by
    refine ⟨by omega, ?_⟩
    rcases hD_fund with ⟨h3, _⟩ | ⟨m, rfl, _, _⟩
    · exact Or.inr h3
    · exact Or.inl (by omega)
  exact ⟨hD_fund, hD_disc, hD_gt4, hY2D, hDY⟩

private lemma totient_prod_primeFactors_pow :
    ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime) → ∀ (f : ℕ → ℕ),
      Nat.totient (∏ p ∈ P, p ^ f p) = ∏ p ∈ P, Nat.totient (p ^ f p) := by
  intro P
  induction P using Finset.cons_induction with
  | empty =>
    intro _ _
    simp
  | cons q P hq ih =>
    intro hP f
    rw [Finset.prod_cons, Finset.prod_cons]
    have hq_prime : q.Prime := hP q (Finset.mem_cons_self q P)
    have hP_prime : ∀ p ∈ P, p.Prime := fun p hp => hP p (Finset.mem_cons_of_mem hp)
    have hcop : Nat.Coprime (q ^ f q) (∏ p ∈ P, p ^ f p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hne : q ≠ p := fun h => hq (h ▸ hp)
      exact ((Nat.coprime_primes hq_prime (hP_prime p hp)).mpr hne).pow _ _
    rw [Nat.totient_mul hcop, ih hP_prime f]

private lemma s_eq_prod_primeFactors {s : ℕ} (hs : 1 ≤ s) :
    ∏ p ∈ s.primeFactors, p ^ padicValNat p s = s := (by
  have h1 : s.factorization.prod (· ^ ·) = s := Nat.prod_factorization_pow_eq_self (by omega)
  rw [Finsupp.prod, Nat.support_factorization] at h1
  refine (Finset.prod_congr rfl fun p hp => ?_).trans h1
  have hp' := Nat.prime_of_mem_primeFactors hp
  rw [Nat.factorization_def s hp']
  simp [padicValNat, hp'.ne_one, show s ≠ 0 by omega]
  )

open Classical in
private lemma sfund_etaUp_single_s_bound
    (B : ℕ → ℝ) (hB_deriv : ∀ j : ℕ, ∀ u : ℝ, |iteratedDeriv j etaUp u| ≤ B j * (1 / 4 : ℝ) ^ (-(j : ℤ)))
    (Cpois : ℝ)
    (hCpois : ∀ (ε₀ : ℝ) (η : ℝ → ℝ) (X T : ℝ) (s Q : ℕ) (A : Finset (Fin 4 → ZMod Q)),
      X ^ (-(1 / 400 : ℝ)) ≤ ε₀ → ε₀ ≤ 1 / 4 → (∀ u : ℝ, 0 ≤ η u) →
      ContDiff ℝ (⊤ : ℕ∞) η → tsupport η ⊆ Set.Icc (1 / 4 : ℝ) 2 →
      (∀ j : ℕ, ∀ u : ℝ, |iteratedDeriv j η u| ≤ B j * ε₀ ^ (-(j : ℤ))) →
      1 ≤ X → T = X ^ (1 / 400 : ℝ) → 4 ≤ T → 1 ≤ s → (s : ℝ) < 2 * T →
      1 ≤ Q → (Q : ℝ) ≤ X ^ (1 / 6 : ℝ) →
      |(∑' x : Fin 4 → ℤ,
          if (fun i : Fin 4 => (x i : ZMod Q)) ∈ A then
            archWeight X T s η (fun i => (x i : ℝ))
          else 0) -
        ((A.card : ℝ) / (Q : ℝ) ^ 4) * fiberIntegral X T s η| ≤ Cpois * X⁻¹)
    (Y T : ℝ) (hY16 : 16 ≤ Y) (hT_eq : T = Y ^ (1 / 400 : ℝ)) (hT4 : 4 ≤ T)
    (hQ_pow : 1024 * Y ^ (1 / 50 : ℝ) ≤ Y ^ (1 / 6 : ℝ))
    (s : ℕ) (hs1 : 1 ≤ s) (hs_lt : (s : ℝ) < 2 * T) :
    (∑' x : Fin 4 → ℤ,
        if IsFundValid x (s : ℤ) then archWeight Y T s etaUp (fun i => (x i : ℝ)) else 0) ≤
      (Real.pi ^ 4 / 36) * (sigmaGlobal s * fiberIntegral Y T s etaUp) + Cpois * Y⁻¹ := (by
  let M : ℕ → ℕ := fun p => 6 * padicValNat p s + localExp p
  have hM_ge1 : ∀ p : ℕ, 1 ≤ M p := by
    intro p
    dsimp [M, localExp]
    split_ifs <;> omega
  let S_mod : (p : ℕ) → p.Prime → Set (Fin 4 → ZMod (p ^ M p)) := fun p hp =>
    letI : Fact p.Prime := ⟨hp⟩
    (fun (y : Fin 4 → PadicInt p) (i : Fin 4) => PadicInt.toZModPow (M p) (y i)) ''
      localValidSet p s
  let A : (p : ℕ) → Finset (Fin 4 → ZMod (p ^ M p)) := fun p =>
    if hp : p.Prime then
      letI : NeZero (p ^ M p) := ⟨pow_ne_zero _ hp.ne_zero⟩
      (Set.toFinite (S_mod p hp)).toFinset
    else ∅
  let Q_s : ℕ := ∏ p ∈ s.primeFactors, p ^ M p
  obtain ⟨hQ_ge1, 𝒜_s, h𝒜_mem, h𝒜_dens⟩ :=
    crt_congruence_density.1 s.primeFactors M A Q_s
      (fun p hp => Nat.prime_of_mem_primeFactors hp)
      (fun p _ => hM_ge1 p) rfl
  have hvalid_mem : ∀ x : Fin 4 → ℤ, IsFundValid x (s : ℤ) →
      (fun i : Fin 4 => (x i : ZMod Q_s)) ∈ 𝒜_s := by
    intro x hval
    rcases hval.1 with ⟨_, hx01, y, z, r, D, u₁, u₂, w₁, w₂, hy, hz, _, hD, _, _, _, _,
      hy_pos, hz_pos, hD_gt4, _⟩
    rw [Int.cast_natCast] at hy hz hD
    have hyQ : 0 < syzygyY (fun i => (x i : ℚ)) (s : ℚ) := by
      rw [← hy]; exact_mod_cast hy_pos
    have hzQ : 0 < syzygyZ (fun i => (x i : ℚ)) (s : ℚ) := by
      rw [← hz]; exact_mod_cast hz_pos
    have hDQ : 4 < syzygyD (fun i => (x i : ℚ)) (s : ℚ) := by
      rw [← hD]; exact_mod_cast hD_gt4
    have hloc := ((isValid_iff_forall_localValidSet s hs1 x).1 hx01 hyQ hzQ hDQ).2.mp hval
    rw [h𝒜_mem]
    intro p hp_mem
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    let : Fact p.Prime := ⟨hp⟩
    let : NeZero (p ^ M p) := ⟨pow_ne_zero _ hp.ne_zero⟩
    have hx_mod : (fun i : Fin 4 => (x i : ZMod (p ^ M p))) ∈ S_mod p hp :=
      ((localValidSet_mod_pow p s hs1).2.2.2.2.1 x).mp (hloc p)
    dsimp [A]
    rw [dif_pos hp, Set.Finite.mem_toFinset]
    exact hx_mod
  have hY_pos : 0 < Y := by linarith
  have hT_pos : 0 < T := by linarith
  obtain ⟨S_fin, hS_fin⟩ := archWeight_etaUp_finite_support Y T hY_pos hT_pos s hs1
  have htsum_le :
      (∑' x : Fin 4 → ℤ,
          if IsFundValid x (s : ℤ) then archWeight Y T s etaUp (fun i => (x i : ℝ)) else 0) ≤
        ∑' x : Fin 4 → ℤ,
          if (fun i : Fin 4 => (x i : ZMod Q_s)) ∈ 𝒜_s then
            archWeight Y T s etaUp (fun i => (x i : ℝ))
          else 0 := by
    rw [tsum_eq_sum (s := S_fin) (fun x hx => by simp [hS_fin x hx]),
      tsum_eq_sum (s := S_fin) (fun x hx => by simp [hS_fin x hx])]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hv : IsFundValid x (s : ℤ)
    · rw [if_pos hv, if_pos (hvalid_mem x hv)]
    · rw [if_neg hv]
      split_ifs
      · exact archWeight_nonneg_etaUp Y T hT_pos s _
      · exact le_rfl
  have hQ_le : (Q_s : ℝ) ≤ Y ^ (1 / 6 : ℝ) := by
    have hQ_nat : Q_s ≤ 4 * s ^ 8 := (crt_congruence_density.2 s hs1).1
    have hQ_real : (Q_s : ℝ) ≤ 4 * (s : ℝ) ^ 8 := by exact_mod_cast hQ_nat
    have hT8 : T ^ (8 : ℕ) = Y ^ (1 / 50 : ℝ) := by
      rw [hT_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    calc (Q_s : ℝ) ≤ 4 * (s : ℝ) ^ 8 := hQ_real
      _ ≤ 4 * (2 * T) ^ 8 := by gcongr
      _ = 1024 * T ^ (8 : ℕ) := by ring
      _ = 1024 * Y ^ (1 / 50 : ℝ) := by rw [hT8]
      _ ≤ Y ^ (1 / 6 : ℝ) := hQ_pow
  have heps : Y ^ (-(1 / 400 : ℝ)) ≤ 1 / 4 := by
    have h1 : Y ^ (-(1 / 400 : ℝ)) = T⁻¹ := by
      rw [hT_eq, Real.rpow_neg (by positivity)]
    rw [h1]
    have h2 : T⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num : (0 : ℝ) < 4) hT4
    linarith
  have htsupp_sub : tsupport etaUp ⊆ Set.Icc (1 / 4 : ℝ) 2 := by
    rw [etaUp_props.2.2.2.1]
    exact Set.Icc_subset_Icc_right (by norm_num)
  have hpois := hCpois (1 / 4) etaUp Y T s Q_s 𝒜_s heps le_rfl etaUp_props.2.1
    etaUp_props.1 htsupp_sub hB_deriv (by linarith) hT_eq hT4 hs1 hs_lt hQ_ge1 hQ_le
  have hpois_upper :
      (∑' x : Fin 4 → ℤ,
          if (fun i : Fin 4 => (x i : ZMod Q_s)) ∈ 𝒜_s then
            archWeight Y T s etaUp (fun i => (x i : ℝ))
          else 0) ≤
        ((𝒜_s.card : ℝ) / (Q_s : ℝ) ^ 4) * fiberIntegral Y T s etaUp + Cpois * Y⁻¹ := by
    linarith only [(abs_le.mp hpois).2]
  have hdens_le : ((𝒜_s.card : ℝ) / (Q_s : ℝ) ^ 4) ≤ (Real.pi ^ 4 / 36) * sigmaGlobal s := by
    rw [h𝒜_dens]
    have hloc_le : ∀ p ∈ s.primeFactors,
        ((A p).card : ℝ) / (p : ℝ) ^ (4 * M p) ≤
          (Nat.totient (p ^ padicValNat p s) : ℝ) / (p : ℝ) ^ (6 * padicValNat p s) := by
      intro p hp_mem
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      let : Fact p.Prime := ⟨hp⟩
      let : NeZero (p ^ M p) := ⟨pow_ne_zero _ hp.ne_zero⟩
      have hcard : (A p).card = (S_mod p hp).ncard := by
        dsimp [A]
        rw [dif_pos hp, Set.ncard_eq_toFinset_card (S_mod p hp) (Set.toFinite (S_mod p hp))]
      have hmeas_eq := (localValidSet_mod_pow p s hs1).2.2.2.2.2
      have htoReal : (padicMeasPi p 4 (localValidSet p s)).toReal =
          ((A p).card : ℝ) / (p : ℝ) ^ (4 * M p) := by
        rw [hmeas_eq, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow,
          ENNReal.toReal_natCast, ENNReal.toReal_natCast, ← hcard]
        dsimp [M]
        ring
      have hsig_eq : ((A p).card : ℝ) / (p : ℝ) ^ (4 * M p) = sigmaLocal p (padicValNat p s) := by
        rw [← htoReal, (localValidSet_measure_eq_sigmaLocal p s hs1).2.2]
      rw [hsig_eq, sigmaLocal_eq.1 p (padicValNat p s)]
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      have hp_sq : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith only [hp2]
      have hfac_pos : 0 ≤ 1 - 1 / (p : ℝ) ^ 2 := by
        have : 1 / (p : ℝ) ^ 2 ≤ 1 := div_le_one_of_le₀ (by linarith only [hp_sq]) (by positivity)
        exact sub_nonneg.mpr this
      have hfac_le1 : (1 - 1 / (p : ℝ) ^ 2) ^ 2 ≤ 1 := by
        have hle : 1 - 1 / (p : ℝ) ^ 2 ≤ 1 := sub_le_self _ (by positivity)
        simpa using pow_le_pow_left₀ hfac_pos hle 2
      exact mul_le_of_le_one_left (by positivity) hfac_le1
    have hprod_le :
        (∏ p ∈ s.primeFactors, ((A p).card : ℝ) / (p : ℝ) ^ (4 * M p)) ≤
          ∏ p ∈ s.primeFactors,
            (Nat.totient (p ^ padicValNat p s) : ℝ) / (p : ℝ) ^ (6 * padicValNat p s) :=
      Finset.prod_le_prod₀ (fun p _ => by positivity) hloc_le
    have hprod_eval :
        (∏ p ∈ s.primeFactors,
            (Nat.totient (p ^ padicValNat p s) : ℝ) / (p : ℝ) ^ (6 * padicValNat p s)) =
          (Nat.totient s : ℝ) / (s : ℝ) ^ 6 := by
      rw [Finset.prod_div_distrib]
      have hnum : (∏ p ∈ s.primeFactors, (Nat.totient (p ^ padicValNat p s) : ℝ)) =
          (Nat.totient s : ℝ) := by
        rw [← Nat.cast_prod, ← totient_prod_primeFactors_pow s.primeFactors
          (fun p hp => Nat.prime_of_mem_primeFactors hp) (fun p => padicValNat p s),
          s_eq_prod_primeFactors hs1]
      have hden : (∏ p ∈ s.primeFactors, (p : ℝ) ^ (6 * padicValNat p s)) = (s : ℝ) ^ 6 := by
        calc (∏ p ∈ s.primeFactors, (p : ℝ) ^ (6 * padicValNat p s))
            = ∏ p ∈ s.primeFactors, (((p ^ padicValNat p s : ℕ) : ℝ) ^ 6) := by
              refine Finset.prod_congr rfl fun p _ => ?_
              rw [Nat.cast_pow, ← pow_mul, mul_comm]
          _ = ((∏ p ∈ s.primeFactors, p ^ padicValNat p s : ℕ) : ℝ) ^ 6 := by
              rw [Nat.cast_prod, ← Finset.prod_pow]
          _ = (s : ℝ) ^ 6 := by rw [s_eq_prod_primeFactors hs1]
      rw [hnum, hden]
    have hsig_glob : (Nat.totient s : ℝ) / (s : ℝ) ^ 6 = (Real.pi ^ 4 / 36) * sigmaGlobal s := by
      rw [sigmaLocal_eq.2.2.2.2 s hs1]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hs_ne : (s : ℝ) ≠ 0 := by positivity
      field_simp
    exact hprod_le.trans_eq (hprod_eval.trans hsig_glob)
  have hfib_nonneg : 0 ≤ fiberIntegral Y T s etaUp := by
    unfold fiberIntegral
    exact MeasureTheory.integral_nonneg (archWeight_nonneg_etaUp Y T hT_pos s)
  calc (∑' x : Fin 4 → ℤ,
        if IsFundValid x (s : ℤ) then archWeight Y T s etaUp (fun i => (x i : ℝ)) else 0)
      ≤ ((𝒜_s.card : ℝ) / (Q_s : ℝ) ^ 4) * fiberIntegral Y T s etaUp + Cpois * Y⁻¹ :=
        htsum_le.trans hpois_upper
    _ ≤ (Real.pi ^ 4 / 36) * sigmaGlobal s * fiberIntegral Y T s etaUp + Cpois * Y⁻¹ :=
        add_le_add (mul_le_mul_of_nonneg_right hdens_le hfib_nonneg) le_rfl
    _ = (Real.pi ^ 4 / 36) * (sigmaGlobal s * fiberIntegral Y T s etaUp) + Cpois * Y⁻¹ := by
        rw [mul_assoc]
  )

private lemma noncuspidal_term_lower_bound
    (C₀ : ℝ) (hC₀_pos : 0 < C₀)
    (hC₀ : ∀ T : ℝ, 4 ≤ T → ∀ z : UpperHalfPlane, z ∈ fundDom → z.im < 2 * T →
      |eisenstein T z - 1| ≤ C₀ * Real.sqrt (z.im / T) * Real.log (2 + T / z.im))
    (Cdeg : ℝ)
    (hCdeg : ∀ (T : ℝ), 4 ≤ T → ∀ (D : ℕ), IsNegFundDisc D → 4 < D →
      ∀ (c : ClassGroup (quadInt D)), c ∈ cl3Subgroup D → c ≠ 1 → Edeg T D c ≤ Cdeg / T)
    (T : ℝ) (hT4 : 4 ≤ T) (hdeg_le : Cdeg / T ≤ 1 / 16)
    (hu_ge : 64 * C₀ ≤ Real.sqrt (Real.sqrt (Real.sqrt T)))
    (D : ℕ) (hFund : IsNegFundDisc D) (hDisc : IsNegDisc D) (hD4 : 4 < D)
    (c : ClassGroup (quadInt D)) (hc3 : c ∈ cl3Subgroup D) (hc1 : c ≠ 1)
    (him_le : (cmPointMax D c).im ≤ T ^ (1 / 2 : ℝ)) :
    1 / 2 ≤ eisenstein T (cmPointMax D c) ^ 2 - Edeg T D c := by
  let z : UpperHalfPlane := cmPointMax D c
  have hz_pos : 0 < z.im := z.im_pos
  have hcm := ((reducedForm_unique D hDisc).2.2 hFund).2.2.2.1 c
  have hz_fund : z ∈ fundDom := hcm.2.1
  have hT_pos : 0 < T := by linarith
  have hz_ge : Real.sqrt 3 / 2 ≤ z.im :=
    (eisenstein_sl2_invariant T hT_pos z).2.2.2.2 hz_fund
  have hz_gt_half : 1 / 2 < z.im := by
    have hsq3 : (1 : ℝ) < Real.sqrt 3 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
    linarith
  have him_sqrt : z.im ≤ Real.sqrt T := by
    rwa [← Real.sqrt_eq_rpow] at him_le
  have hz_lt_2T : z.im < 2 * T := by
    have hsqT : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT_pos.le
    nlinarith [Real.sqrt_nonneg T]
  let u : ℝ := Real.sqrt (Real.sqrt (Real.sqrt T))
  have hu_pos : 0 < u := by positivity
  have hu_ne : u ≠ 0 := hu_pos.ne'
  have hu2 : u ^ 2 = Real.sqrt (Real.sqrt T) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hu4 : u ^ 4 = Real.sqrt T := by
    calc u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = Real.sqrt (Real.sqrt T) ^ 2 := by rw [hu2]
      _ = Real.sqrt T := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hu8 : u ^ 8 = T := by
    calc u ^ 8 = (u ^ 4) ^ 2 := by ring
      _ = Real.sqrt T ^ 2 := by rw [hu4]
      _ = T := Real.sq_sqrt hT_pos.le
  have hsqrt_div : Real.sqrt (z.im / T) ≤ 1 / u ^ 2 := by
    have hdiv : z.im / T ≤ (1 / u ^ 2) ^ 2 := by
      have h1 : z.im / T ≤ u ^ 4 / u ^ 8 := by
        rw [← hu8]
        exact div_le_div_of_nonneg_right (him_sqrt.trans_eq hu4.symm) (pow_nonneg hu_pos.le 8)
      have h2 : u ^ 4 / u ^ 8 = (1 / u ^ 2) ^ 2 := by field_simp
      exact h1.trans_eq h2
    exact (Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_sq (by positivity))
  have hlog_le : Real.log (2 + T / z.im) ≤ 16 * u := by
    have hTz : T / z.im ≤ 2 * T :=
      (div_le_iff₀ hz_pos).mpr (by nlinarith)
    have h2T_u16 : 2 + T / z.im ≤ u ^ (16 : ℕ) := by
      have hT_sq : 2 + 2 * T ≤ T ^ 2 := by nlinarith
      have hT_u16 : T ^ 2 = u ^ (16 : ℕ) := by rw [← hu8]; ring
      linarith
    calc Real.log (2 + T / z.im)
        ≤ Real.log (u ^ (16 : ℕ)) := Real.log_le_log (by positivity) h2T_u16
      _ = 16 * Real.log u := by rw [Real.log_pow]; push_cast; ring
      _ ≤ 16 * u := by linarith [Real.log_le_sub_one_of_pos hu_pos]
  have hlog_nonneg : 0 ≤ Real.log (2 + T / z.im) :=
    Real.log_nonneg (by
      have : 0 ≤ T / z.im := div_nonneg hT_pos.le hz_pos.le
      linarith)
  have heis_diff : |eisenstein T z - 1| ≤ 1 / 4 := by
    calc |eisenstein T z - 1|
        ≤ C₀ * Real.sqrt (z.im / T) * Real.log (2 + T / z.im) := hC₀ T hT4 z hz_fund hz_lt_2T
      _ ≤ C₀ * (1 / u ^ 2) * (16 * u) := by gcongr
      _ = 16 * C₀ / u := by field_simp
      _ ≤ 1 / 4 := (div_le_iff₀ hu_pos).mpr (by linarith)
  have heis_ge : 3 / 4 ≤ eisenstein T z := by linarith [(abs_le.mp heis_diff).1]
  have heis_sq : 9 / 16 ≤ eisenstein T z ^ 2 := by nlinarith
  have hedeg : Edeg T D c ≤ 1 / 16 := (hCdeg T hT4 D hFund hD4 c hc3 hc1).trans hdeg_le
  linarith

private lemma fiber_cl3_split
    (C₀ : ℝ) (hC₀_pos : 0 < C₀)
    (hC₀ : ∀ T : ℝ, 4 ≤ T → ∀ z : UpperHalfPlane, z ∈ fundDom → z.im < 2 * T →
      |eisenstein T z - 1| ≤ C₀ * Real.sqrt (z.im / T) * Real.log (2 + T / z.im))
    (Cdeg : ℝ)
    (hCdeg : ∀ (T : ℝ), 4 ≤ T → ∀ (D : ℕ), IsNegFundDisc D → 4 < D →
      ∀ (c : ClassGroup (quadInt D)), c ∈ cl3Subgroup D → c ≠ 1 → Edeg T D c ≤ Cdeg / T)
    (T : ℝ) (hT4 : 4 ≤ T) (hdeg_le : Cdeg / T ≤ 1 / 16)
    (hu_ge : 64 * C₀ ≤ Real.sqrt (Real.sqrt (Real.sqrt T)))
    (D : ℕ) (hFund : IsNegFundDisc D) (hDisc : IsNegDisc D) (hD4 : 4 < D) :
    ((Nat.card (cl3Subgroup D) : ℝ) - 1) ≤
      (Nat.card {c : ClassGroup (quadInt D) //
          c ∈ cl3Subgroup D ∧ c ≠ 1 ∧ T ^ (1 / 2 : ℝ) < (cmPointMax D c).im} : ℝ) +
      2 * (∑' c : {x : ClassGroup (quadInt D) // x ∈ cl3Subgroup D ∧ x ≠ 1},
          (eisenstein T (cmPointMax D c.1) ^ 2 - Edeg T D c.1)) := by
  classical
  let : Fintype (ClassGroup (quadInt D)) := Fintype.ofFinite (ClassGroup (quadInt D))
  let U : Finset (ClassGroup (quadInt D)) := Finset.univ
  let S_all : Finset (ClassGroup (quadInt D)) := U.filter (fun c => c ∈ cl3Subgroup D)
  let S : Finset (ClassGroup (quadInt D)) := U.filter (fun c => c ∈ cl3Subgroup D ∧ c ≠ 1)
  have h1_mem : (1 : ClassGroup (quadInt D)) ∈ S_all :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (cl3Subgroup D).one_mem⟩
  have hS_eq : S = S_all.erase 1 := by
    ext c
    simp only [S, S_all, U, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
    tauto
  have hcard_all : Nat.card (cl3Subgroup D) = S_all.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hcard_S : ((Nat.card (cl3Subgroup D) : ℝ) - 1) = (S.card : ℝ) := by
    have hge1 : 1 ≤ S_all.card := Finset.one_le_card.mpr ⟨1, h1_mem⟩
    rw [hcard_all, hS_eq, Finset.card_erase_of_mem h1_mem, Nat.cast_sub hge1, Nat.cast_one]
  let P_cusp : ClassGroup (quadInt D) → Prop := fun c => T ^ (1 / 2 : ℝ) < (cmPointMax D c).im
  have hpart : S.card = (S.filter P_cusp).card + (S.filter (fun c => ¬ P_cusp c)).card := by
    have hdisj : Disjoint (S.filter P_cusp) (S.filter (fun c => ¬ P_cusp c)) := by
      rw [Finset.disjoint_left]
      intro c hc1 hc2
      exact (Finset.mem_filter.mp hc2).2 (Finset.mem_filter.mp hc1).2
    have hunion : S.filter P_cusp ∪ S.filter (fun c => ¬ P_cusp c) = S := by
      ext c
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hcusp_card : (S.filter P_cusp).card =
      Nat.card {c : ClassGroup (quadInt D) //
        c ∈ cl3Subgroup D ∧ c ≠ 1 ∧ T ^ (1 / 2 : ℝ) < (cmPointMax D c).im} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext c
    simp only [S, U, P_cusp, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
  have hnoncusp_le : ((S.filter (fun c => ¬ P_cusp c)).card : ℝ) ≤
      2 * (∑' c : {x : ClassGroup (quadInt D) // x ∈ cl3Subgroup D ∧ x ≠ 1},
          (eisenstein T (cmPointMax D c.1) ^ 2 - Edeg T D c.1)) := by
    have htsum_eq :
        (∑' c : {x : ClassGroup (quadInt D) // x ∈ cl3Subgroup D ∧ x ≠ 1},
            (eisenstein T (cmPointMax D c.1) ^ 2 - Edeg T D c.1)) =
          ∑ c ∈ S, (eisenstein T (cmPointMax D c) ^ 2 - Edeg T D c) := by
      rw [tsum_eq_sum (s := Finset.univ) (fun x hx => (hx (Finset.mem_univ x)).elim)]
      exact (Finset.sum_subtype S
        (p := fun x => x ∈ cl3Subgroup D ∧ x ≠ 1)
        (fun c => by simp only [S, U, Finset.mem_filter, Finset.mem_univ, true_and])
        (fun c => eisenstein T (cmPointMax D c) ^ 2 - Edeg T D c)).symm
    rw [htsum_eq]
    have hterm_nonneg : ∀ c ∈ S, 0 ≤ eisenstein T (cmPointMax D c) ^ 2 - Edeg T D c := by
      intro c hc
      rw [Finset.mem_filter] at hc
      have h := (global_unfolding.2.1 T (by linarith) D hFund hD4 c hc.2.1 hc.2.2).2.1
      linarith
    have hsub_sum :
        ∑ c ∈ S.filter (fun c => ¬ P_cusp c),
            (eisenstein T (cmPointMax D c) ^ 2 - Edeg T D c) ≤
          ∑ c ∈ S, (eisenstein T (cmPointMax D c) ^ 2 - Edeg T D c) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun c hc _ => hterm_nonneg c hc)
    have hlower_sum :
        ((S.filter (fun c => ¬ P_cusp c)).card : ℝ) * (1 / 2 : ℝ) ≤
          ∑ c ∈ S.filter (fun c => ¬ P_cusp c),
            (eisenstein T (cmPointMax D c) ^ 2 - Edeg T D c) := by
      calc ((S.filter (fun c => ¬ P_cusp c)).card : ℝ) * (1 / 2 : ℝ)
          = ∑ _c ∈ S.filter (fun c => ¬ P_cusp c), (1 / 2 : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ c ∈ S.filter (fun c => ¬ P_cusp c),
              (eisenstein T (cmPointMax D c) ^ 2 - Edeg T D c) := by
              refine Finset.sum_le_sum fun c hc => ?_
              rw [Finset.mem_filter, Finset.mem_filter] at hc
              have him_le : (cmPointMax D c).im ≤ T ^ (1 / 2 : ℝ) := not_lt.mp hc.2
              exact noncuspidal_term_lower_bound C₀ hC₀_pos hC₀ Cdeg hCdeg T hT4 hdeg_le hu_ge
                D hFund hDisc hD4 c hc.1.2.1 hc.1.2.2 him_le
    linarith
  rw [hcard_S, hpart, Nat.cast_add, hcusp_card]
  linarith

theorem apriori_dyadic_bound :
    ∃ Y₀ C₂ : ℝ, 16 ≤ Y₀ ∧ 0 < C₂ ∧
      ∀ Y : ℝ, Y₀ ≤ Y →
        ∑ d ∈ FMinus Y \ FMinus (Y / 2),
          ((Nat.card (cl3Subgroup d.natAbs) : ℝ) - 1) ≤ C₂ * Y := (by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := eisenstein_sub_one_bound
  obtain ⟨Cdeg, hCdeg_pos, hCdeg⟩ := global_unfolding.2.2
  obtain ⟨Ccusp, hCcusp_pos, hCcusp⟩ := cuspidal_three_torsion_bound
  obtain ⟨Cmain, hCmain_pos, hCmain⟩ := main_term_sum_asymp
  obtain ⟨B, hB_nonneg, hB_deriv⟩ := exists_etaUp_deriv_bound
  obtain ⟨Cpois, hCpois_pos, hCpois⟩ := (poisson_congruence_bound B hB_nonneg).2
  let T₀ : ℝ := max 4 (max (16 * Cdeg) ((64 * C₀) ^ (8 : ℕ)))
  let Y₀ : ℝ := max (max 10000 ((1024 : ℝ) ^ (8 : ℕ))) (T₀ ^ (400 : ℕ))
  obtain ⟨I_eta, hI_eq⟩ : ∃ x : ℝ, x =
      MeasureTheory.integral
        (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ))) etaUp :=
    ⟨_, rfl⟩
  have hI_nonneg : 0 ≤ I_eta := by
    rw [hI_eq]
    exact MeasureTheory.integral_nonneg fun _ => etaUp_props.2.1 _
  let C₂ : ℝ :=
    Ccusp * (1600 ^ 2 + 16) +
      2 * (Real.pi ^ 4 / 36) * (I_eta * (3 / Real.pi ^ 2) + 2 * Cmain * I_eta) +
      3 * Cpois + 1
  have hY₀_ge16 : 16 ≤ Y₀ := by
    have : (16 : ℝ) ≤ 10000 := by norm_num
    exact this.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hC₂_pos : 0 < C₂ := by
    have h1 : 0 ≤ Ccusp * (1600 ^ 2 + 16) := by positivity
    have h2 : 0 ≤ 2 * (Real.pi ^ 4 / 36) * (I_eta * (3 / Real.pi ^ 2) + 2 * Cmain * I_eta) :=
      mul_nonneg (by positivity) (add_nonneg (mul_nonneg hI_nonneg (by positivity))
        (mul_nonneg (by positivity) hI_nonneg))
    have h3 : 0 ≤ 3 * Cpois := by positivity
    dsimp only [C₂]
    exact add_pos_of_nonneg_of_pos (add_nonneg (add_nonneg h1 h2) h3) zero_lt_one
  refine ⟨Y₀, C₂, hY₀_ge16, hC₂_pos, fun Y hY => ?_⟩
  obtain ⟨T, hT_eq⟩ : ∃ t : ℝ, t = Y ^ (1 / 400 : ℝ) := ⟨_, rfl⟩
  have hY16 : 16 ≤ Y := hY₀_ge16.trans hY
  have hY_pos : 0 < Y := by linarith only [hY16]
  have hT₀_ge4 : 4 ≤ T₀ := le_max_left _ _
  have hT₀_pos : 0 < T₀ := by linarith only [hT₀_ge4]
  have hT_ge_T₀ : T₀ ≤ T := by
    have hpow : T₀ ^ (400 : ℕ) ≤ Y := (le_max_right _ _).trans hY
    rw [hT_eq]
    calc T₀ = T₀ ^ (1 : ℝ) := (Real.rpow_one T₀).symm
      _ = (T₀ ^ (400 : ℕ)) ^ (1 / 400 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hT₀_pos.le]
          norm_num
      _ ≤ Y ^ (1 / 400 : ℝ) := Real.rpow_le_rpow (pow_nonneg hT₀_pos.le _) hpow (by norm_num)
  have hT4 : 4 ≤ T := hT₀_ge4.trans hT_ge_T₀
  have hT_pos : 0 < T := by linarith only [hT4]
  have hdeg_le : Cdeg / T ≤ 1 / 16 := by
    have h : 16 * Cdeg ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT_ge_T₀
    exact (div_le_iff₀ hT_pos).mpr (by linarith only [h])
  have hu_ge : 64 * C₀ ≤ Real.sqrt (Real.sqrt (Real.sqrt T)) := by
    let u : ℝ := Real.sqrt (Real.sqrt (Real.sqrt T))
    have hu8 : u ^ (8 : ℕ) = T := by
      have hu2 : u ^ 2 = Real.sqrt (Real.sqrt T) := Real.sq_sqrt (Real.sqrt_nonneg _)
      have hu4 : u ^ 4 = Real.sqrt T := by
        calc u ^ 4 = (u ^ 2) ^ 2 := by ring
          _ = Real.sqrt (Real.sqrt T) ^ 2 := by rw [hu2]
          _ = Real.sqrt T := Real.sq_sqrt (Real.sqrt_nonneg _)
      calc u ^ 8 = (u ^ 4) ^ 2 := by ring
        _ = Real.sqrt T ^ 2 := by rw [hu4]
        _ = T := Real.sq_sqrt hT_pos.le
    have hpow : (64 * C₀) ^ (8 : ℕ) ≤ u ^ (8 : ℕ) := by
      rw [hu8]
      exact ((le_max_right _ _).trans (le_max_right _ _)).trans hT_ge_T₀
    by_contra hnot
    have hlt : u ^ (8 : ℕ) < (64 * C₀) ^ (8 : ℕ) :=
      pow_lt_pow_left₀ (lt_of_not_ge hnot) (by positivity) (by decide)
    exact (not_lt_of_ge hpow) hlt
  have hY_ge_10000 : 10000 ≤ Y := ((le_max_left _ _).trans (le_max_left _ _)).trans hY
  have hmax_lt : max (4 : ℝ) (16 * T ^ 2) < (1 / 4 : ℝ) * Y := by
    rw [max_lt_iff]
    refine ⟨by linarith only [hY_ge_10000], ?_⟩
    have h100 : (100 : ℝ) ≤ Y ^ (1 / 2 : ℝ) := by
      calc (100 : ℝ) = (100 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ = (10000 : ℝ) ^ (1 / 2 : ℝ) := by
            rw [show (10000 : ℝ) = (100 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
              ← Real.rpow_mul (by norm_num)]
            norm_num
        _ ≤ Y ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) hY_ge_10000 (by norm_num)
    have h199 : Y ^ (1 / 2 : ℝ) ≤ Y ^ (199 / 200 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hY16]) (by norm_num)
    have hT2 : T ^ (2 : ℕ) = Y ^ (1 / 200 : ℝ) := by
      rw [hT_eq, ← Real.rpow_natCast, ← Real.rpow_mul hY_pos.le]
      norm_num
    have hmul : 64 * Y ^ (1 / 200 : ℝ) < Y := by
      have hpos200 : 0 < Y ^ (1 / 200 : ℝ) := Real.rpow_pos_of_pos hY_pos _
      calc 64 * Y ^ (1 / 200 : ℝ)
          < Y ^ (199 / 200 : ℝ) * Y ^ (1 / 200 : ℝ) :=
            mul_lt_mul_of_pos_right (by linarith only [h100, h199]) hpos200
        _ = Y ^ (199 / 200 + 1 / 200 : ℝ) := (Real.rpow_add hY_pos _ _).symm
        _ = Y := by rw [show (199 / 200 + 1 / 200 : ℝ) = 1 by norm_num, Real.rpow_one]
    rw [hT2]
    linarith only [hmul]
  have hQ_pow : 1024 * Y ^ (1 / 50 : ℝ) ≤ Y ^ (1 / 6 : ℝ) := by
    have hY_1024 : (1024 : ℝ) ^ (8 : ℕ) ≤ Y :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans hY
    have h1024 : (1024 : ℝ) ≤ Y ^ (1 / 8 : ℝ) := by
      calc (1024 : ℝ) = (1024 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ = ((1024 : ℝ) ^ (8 : ℕ)) ^ (1 / 8 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
        _ ≤ Y ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (by positivity) hY_1024 (by norm_num)
    have h11_75 : Y ^ (1 / 8 : ℝ) ≤ Y ^ (11 / 75 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hY16]) (by norm_num)
    have hpos50 : 0 ≤ Y ^ (1 / 50 : ℝ) := Real.rpow_nonneg hY_pos.le _
    calc 1024 * Y ^ (1 / 50 : ℝ)
        ≤ Y ^ (11 / 75 : ℝ) * Y ^ (1 / 50 : ℝ) :=
          mul_le_mul_of_nonneg_right (h1024.trans h11_75) hpos50
      _ = Y ^ (11 / 75 + 1 / 50 : ℝ) := (Real.rpow_add hY_pos _ _).symm
      _ = Y ^ (1 / 6 : ℝ) := by congr 1; norm_num
  have hsum_split :
      (∑ d ∈ FMinus Y \ FMinus (Y / 2), ((Nat.card (cl3Subgroup d.natAbs) : ℝ) - 1)) ≤
        (∑ d ∈ FMinus Y \ FMinus (Y / 2),
          (Nat.card {c : ClassGroup (quadInt d.natAbs) //
            c ∈ cl3Subgroup d.natAbs ∧ c ≠ 1 ∧
            T ^ (1 / 2 : ℝ) < (cmPointMax d.natAbs c).im} : ℝ)) +
        2 * ∑ d ∈ FMinus Y \ FMinus (Y / 2),
          (∑' c : {x : ClassGroup (quadInt d.natAbs) // x ∈ cl3Subgroup d.natAbs ∧ x ≠ 1},
            (eisenstein T (cmPointMax d.natAbs c.1) ^ 2 - Edeg T d.natAbs c.1)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun d hd => ?_
    obtain ⟨hFund, hDisc, hD4, _, _⟩ := mem_FMinus_sdiff_props hY16 hd
    exact fiber_cl3_split C₀ hC₀_pos hC₀ Cdeg hCdeg T hT4 hdeg_le hu_ge
      d.natAbs hFund hDisc hD4
  have hcusp_bound :
      (∑ d ∈ FMinus Y \ FMinus (Y / 2),
          (Nat.card {c : ClassGroup (quadInt d.natAbs) //
            c ∈ cl3Subgroup d.natAbs ∧ c ≠ 1 ∧
            T ^ (1 / 2 : ℝ) < (cmPointMax d.natAbs c).im} : ℝ)) ≤
        Ccusp * (1600 ^ 2 + 16) * Y := by
    have hsub :
        (∑ d ∈ FMinus Y \ FMinus (Y / 2),
            (Nat.card {c : ClassGroup (quadInt d.natAbs) //
              c ∈ cl3Subgroup d.natAbs ∧ c ≠ 1 ∧
              T ^ (1 / 2 : ℝ) < (cmPointMax d.natAbs c).im} : ℝ)) ≤
          ∑ d ∈ FMinus Y,
            (Nat.card {c : ClassGroup (quadInt d.natAbs) //
              c ∈ cl3Subgroup d.natAbs ∧ c ≠ 1 ∧
              T ^ (1 / 2 : ℝ) < (cmPointMax d.natAbs c).im} : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => Nat.cast_nonneg _)
    have hlogY_nonneg : 0 ≤ Real.log Y := Real.log_nonneg (by linarith only [hY16])
    have hT_half_pos : 0 < T ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hT_pos _
    have hlog2 : (Real.log Y) ^ 2 / T ^ (1 / 2 : ℝ) ≤ 1600 ^ 2 := by
      let w : ℝ := Y ^ (1 / 1600 : ℝ)
      have hw_pos : 0 < w := Real.rpow_pos_of_pos hY_pos _
      have hlog_w : Real.log Y ≤ 1600 * w := by
        have hwlog : Real.log w = (1 / 1600 : ℝ) * Real.log Y := by
          exact Real.log_rpow hY_pos _
        linarith only [hwlog, Real.log_le_sub_one_of_pos hw_pos]
      have hw2_T : w ^ 2 = T ^ (1 / 2 : ℝ) := by
        dsimp [w]
        rw [hT_eq, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hY_pos.le,
          ← Real.rpow_mul hY_pos.le]
        congr 1; norm_num
      apply (div_le_iff₀ hT_half_pos).mpr
      rw [← hw2_T, ← mul_pow]
      exact pow_le_pow_left₀ hlogY_nonneg hlog_w 2
    have hY15 : Y ^ (15 / 16 : ℝ) * Real.log Y ≤ 16 * Y := by
      let v : ℝ := Y ^ (1 / 16 : ℝ)
      have hv_pos : 0 < v := Real.rpow_pos_of_pos hY_pos _
      have hlog_v : Real.log Y ≤ 16 * v := by
        have hvlog : Real.log v = (1 / 16 : ℝ) * Real.log Y := by
          exact Real.log_rpow hY_pos _
        linarith only [hvlog, Real.log_le_sub_one_of_pos hv_pos]
      have hY15_nonneg : 0 ≤ Y ^ (15 / 16 : ℝ) := Real.rpow_nonneg hY_pos.le _
      calc Y ^ (15 / 16 : ℝ) * Real.log Y
          ≤ Y ^ (15 / 16 : ℝ) * (16 * v) := mul_le_mul_of_nonneg_left hlog_v hY15_nonneg
        _ = 16 * (Y ^ (15 / 16 : ℝ) * Y ^ (1 / 16 : ℝ)) := by dsimp [v]; ring
        _ = 16 * Y ^ (15 / 16 + 1 / 16 : ℝ) := by rw [← Real.rpow_add hY_pos]
        _ = 16 * Y := by rw [show (15 / 16 + 1 / 16 : ℝ) = 1 by norm_num, Real.rpow_one]
    have h1 := hCcusp Y T hY16 hT4
    have hdiv_rw : Y * (Real.log Y) ^ 2 / T ^ (1 / 2 : ℝ) =
        Y * ((Real.log Y) ^ 2 / T ^ (1 / 2 : ℝ)) := by ring
    refine (hsub.trans h1).trans ?_
    calc Ccusp * (Y * (Real.log Y) ^ 2 / T ^ (1 / 2 : ℝ) + Y ^ (15 / 16 : ℝ) * Real.log Y)
        ≤ Ccusp * (Y * 1600 ^ 2 + 16 * Y) := by
          rw [hdiv_rw]
          exact mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_left hlog2 hY_pos.le) hY15) hCcusp_pos.le
      _ = Ccusp * (1600 ^ 2 + 16) * Y := by ring
  have hnoncusp_sfund :
      (∑ d ∈ FMinus Y \ FMinus (Y / 2),
          (∑' c : {x : ClassGroup (quadInt d.natAbs) // x ∈ cl3Subgroup d.natAbs ∧ x ≠ 1},
            (eisenstein T (cmPointMax d.natAbs c.1) ^ 2 - Edeg T d.natAbs c.1))) ≤
        Sfund Y T etaUp := by
    have hunfold := global_unfolding.1 Y T (1 / 4) (5 / 4) etaUp hY_pos hT4 (by norm_num)
      (by norm_num) hmax_lt etaUp_props.2.1 etaUp_props.2.2.2.2.2
    rw [hunfold]
    have heq_eta :
        (∑ d ∈ FMinus Y \ FMinus (Y / 2),
            (∑' c : {x : ClassGroup (quadInt d.natAbs) // x ∈ cl3Subgroup d.natAbs ∧ x ≠ 1},
              (eisenstein T (cmPointMax d.natAbs c.1) ^ 2 - Edeg T d.natAbs c.1))) =
          ∑ d ∈ FMinus Y \ FMinus (Y / 2),
            etaUp ((d.natAbs : ℝ) / Y) *
              (∑' c : {x : ClassGroup (quadInt d.natAbs) // x ∈ cl3Subgroup d.natAbs ∧ x ≠ 1},
                (eisenstein T (cmPointMax d.natAbs c.1) ^ 2 - Edeg T d.natAbs c.1)) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      obtain ⟨_, _, _, hY2D, hDY⟩ := mem_FMinus_sdiff_props hY16 hd
      have hmem_Icc : (d.natAbs : ℝ) / Y ∈ Set.Icc (1 / 2 : ℝ) 1 :=
        ⟨(le_div_iff₀ hY_pos).mpr (by linarith only [hY2D]),
          (div_le_iff₀ hY_pos).mpr (by linarith only [hDY])⟩
      rw [etaUp_props.2.2.2.2.1 _ hmem_Icc, one_mul]
    rw [heq_eta]
    have hsub_F : FMinus Y \ FMinus (Y / 2) ⊆ FMinus ((5 / 4 : ℝ) * Y) :=
      Finset.sdiff_subset.trans (FMinus_mono (by linarith only [hY_pos]))
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub_F fun d hd _ => ?_
    by_cases heta0 : etaUp ((d.natAbs : ℝ) / Y) = 0
    · rw [heta0, zero_mul]
    · have hmem_supp : (d.natAbs : ℝ) / Y ∈ Set.Icc (1 / 4 : ℝ) (5 / 4) := by
        by_contra hnm
        exact heta0 (etaUp_props.2.2.2.2.2 _ hnm)
      have hD4_real : (4 : ℝ) < (d.natAbs : ℝ) :=
        lt_of_lt_of_le (max_lt_iff.mp hmax_lt).1 ((le_div_iff₀ hY_pos).mp hmem_supp.1)
      have hD4 : 4 < d.natAbs := by exact_mod_cast hD4_real
      have hFund : IsNegFundDisc d.natAbs := by
        rw [mem_FMinus_iff] at hd
        obtain ⟨D, _, _, hD_fund, rfl⟩ := hd
        rwa [Int.natAbs_neg, Int.natAbs_natCast]
      have htsum_nonneg :
          0 ≤ ∑' c : {x : ClassGroup (quadInt d.natAbs) // x ∈ cl3Subgroup d.natAbs ∧ x ≠ 1},
              (eisenstein T (cmPointMax d.natAbs c.1) ^ 2 - Edeg T d.natAbs c.1) := by
        refine tsum_nonneg fun c => ?_
        have h := (global_unfolding.2.1 T hT_pos d.natAbs hFund hD4 c.1 c.2.1 c.2.2).2.1
        linarith only [h]
      exact mul_nonneg (etaUp_props.2.1 _) htsum_nonneg
  have hsfund_bound :
      2 * Sfund Y T etaUp ≤
        (2 * (Real.pi ^ 4 / 36) * (I_eta * (3 / Real.pi ^ 2) + 2 * Cmain * I_eta) +
          3 * Cpois) * Y := by
    have hsum_s :
        2 * Sfund Y T etaUp ≤
          2 * (Real.pi ^ 4 / 36) *
              ((1 / 2 : ℝ) *
                ∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊, sigmaGlobal s * fiberIntegral Y T s etaUp) +
            ((Finset.Ico 1 ⌈2 * T⌉₊).card : ℝ) * (Cpois * Y⁻¹) := by
      classical
      calc 2 * Sfund Y T etaUp
          = ∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊,
              ∑' x : Fin 4 → ℤ,
                if IsFundValid x (s : ℤ) then
                  archWeight Y T s etaUp (fun i => (x i : ℝ))
                else 0 := by
              unfold Sfund
              ring
        _ ≤ ∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊,
              ((Real.pi ^ 4 / 36) * (sigmaGlobal s * fiberIntegral Y T s etaUp) +
                Cpois * Y⁻¹) := by
              refine Finset.sum_le_sum fun s hs => ?_
              rw [Finset.mem_Ico, Nat.lt_ceil] at hs
              exact sfund_etaUp_single_s_bound B hB_deriv Cpois hCpois Y T hY16 hT_eq hT4 hQ_pow
                s hs.1 hs.2
        _ = (Real.pi ^ 4 / 36) *
              (∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊, sigmaGlobal s * fiberIntegral Y T s etaUp) +
            ((Finset.Ico 1 ⌈2 * T⌉₊).card : ℝ) * (Cpois * Y⁻¹) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        _ = 2 * (Real.pi ^ 4 / 36) *
              ((1 / 2 : ℝ) *
                ∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊, sigmaGlobal s * fiberIntegral Y T s etaUp) +
            ((Finset.Ico 1 ⌈2 * T⌉₊).card : ℝ) * (Cpois * Y⁻¹) := by ring
    have hmain_eta :=
      hCmain Y T hY_pos hT4 etaUp etaUp_props.1.continuous.measurable etaUp_props.2.1
        ⟨1, etaUp_props.2.2.1⟩ (fun u hu => etaUp_props.2.2.2.2.2 u fun hmem =>
          hu ⟨by linarith only [hmem.1], by linarith only [hmem.2]⟩)
    rw [← hI_eq] at hmain_eta
    have hsqrtT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
    have hlogT_le : Real.log T / Real.sqrt T ≤ 2 := by
      have hlogT : Real.log T ≤ 2 * Real.sqrt T := by
        calc Real.log T = Real.log (Real.sqrt T ^ (2 : ℕ)) := by
              rw [Real.sq_sqrt hT_pos.le]
          _ = 2 * Real.log (Real.sqrt T) := by rw [Real.log_pow]; push_cast; ring
          _ ≤ 2 * Real.sqrt T := by linarith only [Real.log_le_sub_one_of_pos hsqrtT_pos]
      exact (div_le_iff₀ hsqrtT_pos).mpr hlogT
    have hmain_upper :
        (1 / 2 : ℝ) * (∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊, sigmaGlobal s * fiberIntegral Y T s etaUp) ≤
          (I_eta * (3 / Real.pi ^ 2) + 2 * Cmain * I_eta) * Y := by
      have h1 :
          (1 / 2 : ℝ) * (∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊, sigmaGlobal s * fiberIntegral Y T s etaUp) ≤
            I_eta * (3 / Real.pi ^ 2) * Y + Cmain * I_eta * (Y * (Real.log T / Real.sqrt T)) := by
        have h_abs := (abs_le.mp hmain_eta).2
        have hrw : Cmain * I_eta * (Y * Real.log T / Real.sqrt T) =
            Cmain * I_eta * (Y * (Real.log T / Real.sqrt T)) := by ring
        linarith only [h_abs, hrw]
      have h2 : Cmain * I_eta * (Y * (Real.log T / Real.sqrt T)) ≤ 2 * Cmain * I_eta * Y := by
        calc Cmain * I_eta * (Y * (Real.log T / Real.sqrt T))
            ≤ Cmain * I_eta * (Y * 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogT_le hY_pos.le)
                (mul_nonneg hCmain_pos.le hI_nonneg)
          _ = 2 * Cmain * I_eta * Y := by ring
      rw [add_mul]
      exact h1.trans (add_le_add le_rfl h2)
    have hcard_err : ((Finset.Ico 1 ⌈2 * T⌉₊).card : ℝ) * (Cpois * Y⁻¹) ≤ 3 * Cpois * Y := by
      have hcard_le : ((Finset.Ico 1 ⌈2 * T⌉₊).card : ℝ) ≤ 3 * T := by
        have hnat : (Finset.Ico 1 ⌈2 * T⌉₊).card ≤ ⌈2 * T⌉₊ := by
          rw [Nat.card_Ico]
          omega
        have hceil : (⌈2 * T⌉₊ : ℝ) < 2 * T + 1 := Nat.ceil_lt_add_one (by positivity)
        have h1 : ((Finset.Ico 1 ⌈2 * T⌉₊).card : ℝ) ≤ (⌈2 * T⌉₊ : ℝ) := by exact_mod_cast hnat
        linarith only [h1, hceil, hT4]
      have hT_le_Y : T ≤ Y := by
        calc T = Y ^ (1 / 400 : ℝ) := hT_eq
          _ ≤ Y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hY16]) (by norm_num)
          _ = Y := Real.rpow_one Y
      have hCY_nonneg : 0 ≤ Cpois * Y⁻¹ := mul_nonneg hCpois_pos.le (inv_nonneg.mpr hY_pos.le)
      calc ((Finset.Ico 1 ⌈2 * T⌉₊).card : ℝ) * (Cpois * Y⁻¹)
          ≤ (3 * T) * (Cpois * Y⁻¹) := mul_le_mul_of_nonneg_right hcard_le hCY_nonneg
        _ ≤ (3 * Y) * (Cpois * Y⁻¹) :=
            mul_le_mul_of_nonneg_right (by linarith only [hT_le_Y]) hCY_nonneg
        _ = 3 * Cpois * (Y * Y⁻¹) := by ring
        _ = 3 * Cpois := by rw [mul_inv_cancel₀ hY_pos.ne', mul_one]
        _ ≤ 3 * Cpois * Y := le_mul_of_one_le_right (by positivity) (by linarith only [hY16])
    have hpi_pos : 0 ≤ 2 * (Real.pi ^ 4 / 36) := by positivity
    refine hsum_s.trans ?_
    rw [add_mul, mul_assoc (2 * (Real.pi ^ 4 / 36)) (I_eta * (3 / Real.pi ^ 2) + 2 * Cmain * I_eta) Y]
    exact add_le_add (mul_le_mul_of_nonneg_left hmain_upper hpi_pos) hcard_err
  have htotal := hsum_split.trans (add_le_add hcusp_bound
    ((mul_le_mul_of_nonneg_left hnoncusp_sfund (by norm_num : (0 : ℝ) ≤ 2)).trans hsfund_bound))
  refine htotal.trans ?_
  dsimp only [C₂]
  linarith only [hY_pos]
  )

end Cl3DhN2Lattice
end
