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
import Formal.Cl3DhN2Lattice.D_syzygy
import Formal.Cl3DhN2Lattice.D_psi
import Formal.Cl3DhN2Lattice.D_rescaled
import Formal.Cl3DhN2Lattice.L_psi_props
import Formal.Cl3DhN2Lattice.L_compact_support
import Formal.Cl3DhN2Lattice.L_1d_deriv_chain
import Formal.Cl3DhN2Lattice.D_W_Sfund
import Formal.Cl3DhN2Lattice.D_disc
import Formal.Cl3DhN2Lattice.D_quad_field
import Formal.Cl3DhN2Lattice.D_quad_order
import Formal.Cl3DhN2Lattice.D_valid

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma iteratedDeriv_zero_fun (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun _ : ℝ => (0 : ℝ)) x = 0 := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ']
    have h : deriv (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := by
      ext y
      exact deriv_const y (0 : ℝ)
    rw [h, ih]

private lemma iteratedDeriv_eq_on_open (m : ℕ) {O : Set ℝ} (hO : IsOpen O)
    {f₁ f₂ : ℝ → ℝ} (heq : ∀ y ∈ O, f₁ y = f₂ y) :
    ∀ x ∈ O, iteratedDeriv m f₁ x = iteratedDeriv m f₂ x := by
  induction m generalizing f₁ f₂ with
  | zero =>
    intro x hx
    exact heq x hx
  | succ m ih =>
    intro x hx
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    refine ih (fun y hy => ?_) x hx
    exact Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (hO.mem_nhds hy) heq)

private lemma deriv_comp_const_add_eq (f : ℝ → ℝ) (t₀ y : ℝ) :
    deriv (fun s => f (t₀ + s)) y = deriv f (t₀ + y) := by
  by_cases hf : DifferentiableAt ℝ f (t₀ + y)
  · have h := hf.hasDerivAt.comp y ((hasDerivAt_id y).const_add t₀)
    have hfn : (f ∘ HAdd.hAdd t₀) = fun s => f (t₀ + s) := rfl
    have hd := h.deriv
    rw [hfn, mul_one] at hd
    exact hd
  · have hg : ¬ DifferentiableAt ℝ (fun s => f (t₀ + s)) y := by
      intro hg
      apply hf
      have hsub : DifferentiableAt ℝ (fun u : ℝ => id u - t₀) (t₀ + y) :=
        ((hasDerivAt_id (t₀ + y)).sub_const t₀).differentiableAt
      have hy_eq : (fun u : ℝ => id u - t₀) (t₀ + y) = y := by simp
      rw [← hy_eq] at hg
      have hcomp := hg.comp (t₀ + y) hsub
      have heq : ((fun s => f (t₀ + s)) ∘ fun u : ℝ => id u - t₀) = f := by
        ext u
        simp
      rwa [heq] at hcomp
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hg]

private lemma iteratedDeriv_comp_const_add_eq (k : ℕ) (f : ℝ → ℝ) (t₀ x : ℝ) :
    iteratedDeriv k (fun s => f (t₀ + s)) x = iteratedDeriv k f (t₀ + x) := by
  induction k generalizing f x with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have hderiv : deriv (fun s => f (t₀ + s)) = fun y => deriv f (t₀ + y) :=
      funext (deriv_comp_const_add_eq f t₀)
    rw [hderiv, ih]

private lemma exists_psi_deriv_bounds :
    ∃ C_psi : ℕ → ℝ, (∀ j : ℕ, 0 ≤ C_psi j) ∧
      ∀ (j : ℕ) (u : ℝ), |iteratedDeriv j psi u| ≤ C_psi j := by
  have hpsi_smooth : ContDiff ℝ (⊤ : ℕ∞) psi := psi_integral_eq.1.1
  have hpsi_supp : tsupport psi ⊆ Set.Icc (3 / 4 : ℝ) (7 / 4) := psi_integral_eq.2.1.1
  have hex : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, |iteratedDeriv j psi u| ≤ C := by
    intro j
    have hcont : Continuous (fun u : ℝ => |iteratedDeriv j psi u|) :=
      continuous_abs.comp
        (hpsi_smooth.continuous_iteratedDeriv j (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)))
    have hne : (Set.Icc (3 / 4 : ℝ) (7 / 4)).Nonempty := Set.nonempty_Icc.mpr (by norm_num)
    obtain ⟨u₀, _, hu₀⟩ := isCompact_Icc.exists_isMaxOn hne hcont.continuousOn
    refine ⟨|iteratedDeriv j psi u₀|, abs_nonneg _, fun u => ?_⟩
    by_cases hu : u ∈ Set.Icc (3 / 4 : ℝ) (7 / 4)
    · exact isMaxOn_iff.mp hu₀ u hu
    · have hO : IsOpen (Set.Icc (3 / 4 : ℝ) (7 / 4))ᶜ := isClosed_Icc.isOpen_compl
      have hzero_on : ∀ y ∈ (Set.Icc (3 / 4 : ℝ) (7 / 4))ᶜ, psi y = 0 := by
        intro y hy
        have hy_notsupp : y ∉ Function.support psi := fun hmem =>
          hy (hpsi_supp (subset_tsupport psi hmem))
        exact Function.notMem_support.mp hy_notsupp
      have heq := iteratedDeriv_eq_on_open j hO hzero_on u hu
      rw [heq, iteratedDeriv_zero_fun, abs_zero]
      exact abs_nonneg _
  choose C_psi hC_nn hC_bd using hex
  exact ⟨C_psi, hC_nn, hC_bd⟩

private def cubicPoly (c₀ c₁ c₂ c₃ s : ℝ) : ℝ :=
  c₀ + c₁ * s + c₂ * s ^ 2 + c₃ * s ^ 3

private lemma deriv_cubicPoly (c₀ c₁ c₂ c₃ : ℝ) :
    deriv (cubicPoly c₀ c₁ c₂ c₃) = cubicPoly c₁ (2 * c₂) (3 * c₃) 0 := by
  ext s
  have h0 : HasDerivAt (fun _ : ℝ => c₀) 0 s := hasDerivAt_const s c₀
  have h1 : HasDerivAt (fun t : ℝ => c₁ * t) (c₁ * 1) s := (hasDerivAt_id s).const_mul c₁
  have h2 : HasDerivAt (fun t : ℝ => c₂ * t ^ 2) (c₂ * (2 * s ^ (2 - 1))) s :=
    (hasDerivAt_pow 2 s).const_mul c₂
  have h3 : HasDerivAt (fun t : ℝ => c₃ * t ^ 3) (c₃ * (3 * s ^ (3 - 1))) s :=
    (hasDerivAt_pow 3 s).const_mul c₃
  have hsum := ((h0.add h1).add h2).add h3
  have hfun : cubicPoly c₀ c₁ c₂ c₃ =
      (((fun _ : ℝ => c₀) + fun t : ℝ => c₁ * t) + fun t : ℝ => c₂ * t ^ 2) +
        fun t : ℝ => c₃ * t ^ 3 := by
    ext t
    rfl
  rw [hfun, hsum.deriv, cubicPoly]
  norm_num
  ring

private lemma cubicPoly_iteratedDeriv_bound
    {c₀ c₁ c₂ c₃ M C : ℝ} (hM : 1 ≤ M) (hC : 0 ≤ C)
    (h1 : |c₁| ≤ C * M) (h2 : |2 * c₂| ≤ C * M ^ 2) (h3 : |6 * c₃| ≤ C * M ^ 3) :
    ∀ k : ℕ, 1 ≤ k → |iteratedDeriv k (cubicPoly c₀ c₁ c₂ c₃) 0| ≤ C * M ^ k
  | 0, hk => by omega
  | 1, _ => by
    rw [iteratedDeriv_succ', deriv_cubicPoly, iteratedDeriv_zero]
    simpa [cubicPoly] using h1
  | 2, _ => by
    rw [iteratedDeriv_succ', deriv_cubicPoly, iteratedDeriv_succ', deriv_cubicPoly,
      iteratedDeriv_zero]
    simpa [cubicPoly] using h2
  | 3, _ => by
    rw [iteratedDeriv_succ', deriv_cubicPoly, iteratedDeriv_succ', deriv_cubicPoly,
      iteratedDeriv_succ', deriv_cubicPoly, iteratedDeriv_zero]
    have heq : cubicPoly (2 * (3 * c₃)) (2 * (3 * 0)) (3 * 0) 0 0 = 6 * c₃ := by
      simp [cubicPoly]
      ring
    rw [heq]
    exact h3
  | k + 4, _ => by
    rw [iteratedDeriv_succ', deriv_cubicPoly, iteratedDeriv_succ', deriv_cubicPoly,
      iteratedDeriv_succ', deriv_cubicPoly, iteratedDeriv_succ', deriv_cubicPoly]
    have hzero : cubicPoly (2 * (3 * 0)) (2 * (3 * 0)) (3 * 0) 0 = fun _ : ℝ => (0 : ℝ) := by
      ext s
      simp [cubicPoly]
    rw [hzero, iteratedDeriv_zero_fun, abs_zero]
    exact mul_nonneg hC (pow_nonneg (by linarith) _)

private lemma abs_mul_two_le {a b L : ℝ} (ha : |a| ≤ L) (hb : |b| ≤ L) (hL : 0 ≤ L) :
    |a * b| ≤ L ^ 2 := by
  calc |a * b|
      = |a| * |b| := abs_mul a b
    _ ≤ L * L := mul_le_mul ha hb (abs_nonneg _) hL
    _ = L ^ 2 := by ring

private lemma abs_mul_three_le {a b c L : ℝ}
    (ha : |a| ≤ L) (hb : |b| ≤ L) (hc : |c| ≤ L) (hL : 0 ≤ L) :
    |a * b * c| ≤ L ^ 3 := by
  calc |a * b * c|
      = |a * b| * |c| := abs_mul (a * b) c
    _ ≤ L ^ 2 * L := mul_le_mul (abs_mul_two_le ha hb hL) hc (abs_nonneg _) (sq_nonneg L)
    _ = L ^ 3 := by ring

private def WSlice (V : Fin 4 → ℝ) (j : Fin 4) (t : ℝ) : Fin 4 → ℝ :=
  V + t • (Pi.single j (1 : ℝ) : Fin 4 → ℝ)

private lemma rpow_aux_bounds {R : ℝ} (hR : 1 / 2 < R) :
    let M := (2 * R) ^ (9 / 2 : ℝ)
    let L := 4 * R ^ (3 / 2 : ℝ)
    1 < M ∧ 0 ≤ L ∧ R⁻¹ ≤ 2 ∧ L ≤ 4 * M ∧ L ^ 2 ≤ 16 * M ^ 2 ∧
      L ^ 3 ≤ 64 * M ∧ L ≤ 4 * M ^ 3 := by
  intro M L
  have hR_pos : 0 < R := by linarith
  have h2R_gt : 1 < 2 * R := by linarith
  have hM_gt : 1 < M := Real.one_lt_rpow h2R_gt (by norm_num)
  have hL_nn : 0 ≤ L := by positivity
  have hRinv_le : R⁻¹ ≤ 2 := by
    have hmul : R⁻¹ * R = 1 := inv_mul_cancel₀ hR_pos.ne'
    nlinarith
  have hR32_le : R ^ (3 / 2 : ℝ) ≤ M := by
    calc R ^ (3 / 2 : ℝ)
        ≤ (2 * R) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow hR_pos.le (by linarith) (by norm_num)
      _ ≤ (2 * R) ^ (9 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2R_gt.le (by norm_num)
  have hL_le : L ≤ 4 * M := by dsimp [L]; linarith
  have hL2_le : L ^ 2 ≤ 16 * M ^ 2 := by
    calc L ^ 2 = L * L := by ring
      _ ≤ (4 * M) * (4 * M) := mul_le_mul hL_le hL_le hL_nn (by linarith)
      _ = 16 * M ^ 2 := by ring
  have hR32_cubed : (R ^ (3 / 2 : ℝ)) ^ 3 ≤ M := by
    calc (R ^ (3 / 2 : ℝ)) ^ 3
        = (R ^ (3 / 2 : ℝ)) ^ (3 : ℝ) := (Real.rpow_natCast _ 3).symm
      _ = R ^ ((3 / 2 : ℝ) * 3) := (Real.rpow_mul hR_pos.le (3 / 2 : ℝ) 3).symm
      _ = R ^ (9 / 2 : ℝ) := by norm_num
      _ ≤ (2 * R) ^ (9 / 2 : ℝ) := Real.rpow_le_rpow hR_pos.le (by linarith) (by norm_num)
  have hL3_le : L ^ 3 ≤ 64 * M := by
    have heq : L ^ 3 = 64 * (R ^ (3 / 2 : ℝ)) ^ 3 := by dsimp [L]; ring
    linarith
  have hM_le_M3 : M ≤ M ^ 3 := by nlinarith
  have hL_le_M3 : L ≤ 4 * M ^ 3 := by linarith
  exact ⟨hM_gt, hL_nn, hRinv_le, hL_le, hL2_le, hL3_le, hL_le_M3⟩

private lemma fin4_cases (j : Fin 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
  fin_cases j <;> decide

private lemma slice_tildeY_deriv_bound {R : ℝ} (hR : 1 / 2 < R)
    {X : Fin 4 → ℝ} (hX : ∀ i : Fin 4, |X i| ≤ 4 * R ^ (3 / 2 : ℝ))
    (j : Fin 4) {k : ℕ} (hk : 1 ≤ k) :
    |iteratedDeriv k (fun s : ℝ => tildeY (WSlice X j s) / R) 0| ≤
      16 * ((2 * R) ^ (9 / 2 : ℝ)) ^ k := by
  set M := (2 * R) ^ (9 / 2 : ℝ)
  set L := 4 * R ^ (3 / 2 : ℝ)
  obtain ⟨hM_gt, hL_nn, hRinv_le, hL_le, _, _, _⟩ := rpow_aux_bounds hR
  have hR_pos : 0 < R := by linarith
  have hRinv_nn : 0 ≤ R⁻¹ := inv_nonneg.mpr hR_pos.le
  have hM_ge : 1 ≤ M := hM_gt.le
  have hM2_ge : 1 ≤ M ^ 2 := by nlinarith
  have hLR : L * R⁻¹ ≤ 8 * M := by
    calc L * R⁻¹ ≤ (4 * M) * 2 := mul_le_mul hL_le hRinv_le hRinv_nn (by linarith)
      _ = 8 * M := by ring
  have hcoord : ∀ i : Fin 4, |X i / R| ≤ 8 * M := by
    intro i
    rw [div_eq_mul_inv, abs_mul, abs_of_nonneg hRinv_nn]
    exact le_trans (mul_le_mul_of_nonneg_right (hX i) hRinv_nn) hLR
  rcases fin4_cases j with rfl | rfl | rfl | rfl
  · have heq : (fun s : ℝ => tildeY (WSlice X 0 s) / R) =
        cubicPoly ((X 0 ^ 2 + X 1 * X 2) / R) (2 * (X 0 / R)) (1 / R) 0 := by
      ext s; simp [WSlice, cubicPoly, tildeY]; ring
    rw [heq]
    refine cubicPoly_iteratedDeriv_bound hM_ge (by norm_num) ?_ ?_ ?_ k hk
    · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith [hcoord 0]
    · have h2R : |2 * (1 / R)| = 2 * R⁻¹ := by
        rw [one_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hRinv_nn]
      rw [h2R]
      linarith
    · simp; positivity
  · have heq : (fun s : ℝ => tildeY (WSlice X 1 s) / R) =
        cubicPoly ((X 0 ^ 2 + X 1 * X 2) / R) (X 2 / R) 0 0 := by
      ext s; simp [WSlice, cubicPoly, tildeY]; ring
    rw [heq]
    refine cubicPoly_iteratedDeriv_bound hM_ge (by norm_num) ?_ ?_ ?_ k hk
    · linarith [hcoord 2]
    · simp; positivity
    · simp; positivity
  · have heq : (fun s : ℝ => tildeY (WSlice X 2 s) / R) =
        cubicPoly ((X 0 ^ 2 + X 1 * X 2) / R) (X 1 / R) 0 0 := by
      ext s; simp [WSlice, cubicPoly, tildeY]; ring
    rw [heq]
    refine cubicPoly_iteratedDeriv_bound hM_ge (by norm_num) ?_ ?_ ?_ k hk
    · linarith [hcoord 1]
    · simp; positivity
    · simp; positivity
  · have heq : (fun s : ℝ => tildeY (WSlice X 3 s) / R) =
        cubicPoly ((X 0 ^ 2 + X 1 * X 2) / R) 0 0 0 := by
      ext s; simp [WSlice, cubicPoly, tildeY]
    rw [heq]
    refine cubicPoly_iteratedDeriv_bound hM_ge (by norm_num) ?_ ?_ ?_ k hk <;>
      · simp; positivity

private lemma slice_tildeZ_deriv_bound {R : ℝ} (hR : 1 / 2 < R)
    {X : Fin 4 → ℝ} (hX : ∀ i : Fin 4, |X i| ≤ 4 * R ^ (3 / 2 : ℝ))
    (j : Fin 4) {k : ℕ} (hk : 1 ≤ k) :
    |iteratedDeriv k (fun s : ℝ => tildeZ (WSlice X j s) / R) 0| ≤
      16 * ((2 * R) ^ (9 / 2 : ℝ)) ^ k := by
  set M := (2 * R) ^ (9 / 2 : ℝ)
  set L := 4 * R ^ (3 / 2 : ℝ)
  obtain ⟨hM_gt, hL_nn, hRinv_le, hL_le, _, _, _⟩ := rpow_aux_bounds hR
  have hR_pos : 0 < R := by linarith
  have hRinv_nn : 0 ≤ R⁻¹ := inv_nonneg.mpr hR_pos.le
  have hM_ge : 1 ≤ M := hM_gt.le
  have hM2_ge : 1 ≤ M ^ 2 := by nlinarith
  have hLR : L * R⁻¹ ≤ 8 * M := by
    calc L * R⁻¹ ≤ (4 * M) * 2 := mul_le_mul hL_le hRinv_le hRinv_nn (by linarith)
      _ = 8 * M := by ring
  have hcoord : ∀ i : Fin 4, |X i / R| ≤ 8 * M := by
    intro i
    rw [div_eq_mul_inv, abs_mul, abs_of_nonneg hRinv_nn]
    exact le_trans (mul_le_mul_of_nonneg_right (hX i) hRinv_nn) hLR
  rcases fin4_cases j with rfl | rfl | rfl | rfl
  · have heq : (fun s : ℝ => tildeZ (WSlice X 0 s) / R) =
        cubicPoly ((X 1 ^ 2 + X 0 * X 3) / R) (X 3 / R) 0 0 := by
      ext s; simp [WSlice, cubicPoly, tildeZ]; ring
    rw [heq]
    refine cubicPoly_iteratedDeriv_bound hM_ge (by norm_num) ?_ ?_ ?_ k hk
    · linarith [hcoord 3]
    · simp; positivity
    · simp; positivity
  · have heq : (fun s : ℝ => tildeZ (WSlice X 1 s) / R) =
        cubicPoly ((X 1 ^ 2 + X 0 * X 3) / R) (2 * (X 1 / R)) (1 / R) 0 := by
      ext s; simp [WSlice, cubicPoly, tildeZ]; ring
    rw [heq]
    refine cubicPoly_iteratedDeriv_bound hM_ge (by norm_num) ?_ ?_ ?_ k hk
    · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith [hcoord 1]
    · have h2R : |2 * (1 / R)| = 2 * R⁻¹ := by
        rw [one_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hRinv_nn]
      rw [h2R]
      linarith
    · simp; positivity
  · have heq : (fun s : ℝ => tildeZ (WSlice X 2 s) / R) =
        cubicPoly ((X 1 ^ 2 + X 0 * X 3) / R) 0 0 0 := by
      ext s; simp [WSlice, cubicPoly, tildeZ]
    rw [heq]
    refine cubicPoly_iteratedDeriv_bound hM_ge (by norm_num) ?_ ?_ ?_ k hk <;>
      · simp; positivity
  · have heq : (fun s : ℝ => tildeZ (WSlice X 3 s) / R) =
        cubicPoly ((X 1 ^ 2 + X 0 * X 3) / R) (X 0 / R) 0 0 := by
      ext s; simp [WSlice, cubicPoly, tildeZ]; ring
    rw [heq]
    refine cubicPoly_iteratedDeriv_bound hM_ge (by norm_num) ?_ ?_ ?_ k hk
    · linarith [hcoord 0]
    · simp; positivity
    · simp; positivity

private lemma slice_tildeD_deriv_bound {R : ℝ} (hR : 1 / 2 < R)
    {X : Fin 4 → ℝ} (hX : ∀ i : Fin 4, |X i| ≤ 4 * R ^ (3 / 2 : ℝ))
    (j : Fin 4) {k : ℕ} (hk : 1 ≤ k) :
    |iteratedDeriv k (fun s : ℝ => tildeD (WSlice X j s)) 0| ≤
      1536 * ((2 * R) ^ (9 / 2 : ℝ)) ^ k := by
  set M := (2 * R) ^ (9 / 2 : ℝ)
  set L := 4 * R ^ (3 / 2 : ℝ)
  obtain ⟨hM_gt, hL_nn, _, _, hL2_le, hL3_le, hL_le_M3⟩ := rpow_aux_bounds hR
  have hM_ge : 1 ≤ M := hM_gt.le
  have hL2_nn : 0 ≤ L ^ 2 := sq_nonneg L
  have hL3_nn : 0 ≤ L ^ 3 := pow_nonneg hL_nn 3
  rcases fin4_cases j with rfl | rfl | rfl | rfl
  · have heq : (fun s : ℝ => tildeD (WSlice X 0 s)) =
        cubicPoly (tildeD X)
          (6 * (X 2 * X 3 * X 1) + 12 * (X 3 * X 0 * X 0) + 6 * (X 0 * X 1 * X 1))
          (12 * (X 3 * X 0) + 3 * (X 1 * X 1))
          (4 * X 3) := by
      ext s; simp [WSlice, cubicPoly, tildeD, tildeY, tildeZ, tildeR]; ring
    rw [heq]
    refine cubicPoly_iteratedDeriv_bound hM_ge (by norm_num) ?_ ?_ ?_ k hk
    · have ha := abs_mul_three_le (hX 2) (hX 3) (hX 1) hL_nn
      have hb := abs_mul_three_le (hX 3) (hX 0) (hX 0) hL_nn
      have hc := abs_mul_three_le (hX 0) (hX 1) (hX 1) hL_nn
      rw [abs_le] at ha hb hc ⊢; constructor <;> linarith
    · have ha := abs_mul_two_le (hX 3) (hX 0) hL_nn
      have hb := abs_mul_two_le (hX 1) (hX 1) hL_nn
      rw [abs_le] at ha hb ⊢; constructor <;> linarith
    · have ha := hX 3
      rw [abs_le] at ha ⊢; constructor <;> linarith
  · have heq : (fun s : ℝ => tildeD (WSlice X 1 s)) =
        cubicPoly (tildeD X)
          (6 * (X 2 * X 3 * X 0) + 12 * (X 2 * X 1 * X 1) + 6 * (X 0 * X 0 * X 1))
          (12 * (X 2 * X 1) + 3 * (X 0 * X 0))
          (4 * X 2) := by
      ext s; simp [WSlice, cubicPoly, tildeD, tildeY, tildeZ, tildeR]; ring
    rw [heq]
    refine cubicPoly_iteratedDeriv_bound hM_ge (by norm_num) ?_ ?_ ?_ k hk
    · have ha := abs_mul_three_le (hX 2) (hX 3) (hX 0) hL_nn
      have hb := abs_mul_three_le (hX 2) (hX 1) (hX 1) hL_nn
      have hc := abs_mul_three_le (hX 0) (hX 0) (hX 1) hL_nn
      rw [abs_le] at ha hb hc ⊢; constructor <;> linarith
    · have ha := abs_mul_two_le (hX 2) (hX 1) hL_nn
      have hb := abs_mul_two_le (hX 0) (hX 0) hL_nn
      rw [abs_le] at ha hb ⊢; constructor <;> linarith
    · have ha := hX 2
      rw [abs_le] at ha ⊢; constructor <;> linarith
  · have heq : (fun s : ℝ => tildeD (WSlice X 2 s)) =
        cubicPoly (tildeD X)
          (-2 * (X 2 * X 3 * X 3) + 6 * (X 3 * X 0 * X 1) + 4 * (X 1 * X 1 * X 1))
          (-(X 3 * X 3))
          0 := by
      ext s; simp [WSlice, cubicPoly, tildeD, tildeY, tildeZ, tildeR]; ring
    rw [heq]
    refine cubicPoly_iteratedDeriv_bound hM_ge (by norm_num) ?_ ?_ ?_ k hk
    · have ha := abs_mul_three_le (hX 2) (hX 3) (hX 3) hL_nn
      have hb := abs_mul_three_le (hX 3) (hX 0) (hX 1) hL_nn
      have hc := abs_mul_three_le (hX 1) (hX 1) (hX 1) hL_nn
      rw [abs_le] at ha hb hc ⊢; constructor <;> linarith
    · have ha := abs_mul_two_le (hX 3) (hX 3) hL_nn
      rw [abs_le] at ha ⊢; constructor <;> linarith
    · simp; positivity
  · have heq : (fun s : ℝ => tildeD (WSlice X 3 s)) =
        cubicPoly (tildeD X)
          (-2 * (X 2 * X 2 * X 3) + 6 * (X 2 * X 0 * X 1) + 4 * (X 0 * X 0 * X 0))
          (-(X 2 * X 2))
          0 := by
      ext s; simp [WSlice, cubicPoly, tildeD, tildeY, tildeZ, tildeR]; ring
    rw [heq]
    refine cubicPoly_iteratedDeriv_bound hM_ge (by norm_num) ?_ ?_ ?_ k hk
    · have ha := abs_mul_three_le (hX 2) (hX 2) (hX 3) hL_nn
      have hb := abs_mul_three_le (hX 2) (hX 0) (hX 1) hL_nn
      have hc := abs_mul_three_le (hX 0) (hX 0) (hX 0) hL_nn
      rw [abs_le] at ha hb hc ⊢; constructor <;> linarith
    · have ha := abs_mul_two_le (hX 2) (hX 2) hL_nn
      rw [abs_le] at ha ⊢; constructor <;> linarith
    · simp; positivity

private def leibnizSeq (Cf Cg : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * Cf k * Cg (n - k)

private lemma leibnizSeq_nonneg {Cf Cg : ℕ → ℝ}
    (hCf : ∀ k, 0 ≤ Cf k) (hCg : ∀ k, 0 ≤ Cg k) (n : ℕ) :
    0 ≤ leibnizSeq Cf Cg n :=
  Finset.sum_nonneg fun k _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCf k)) (hCg (n - k))

private lemma tilde_contDiff :
    ContDiff ℝ (⊤ : ℕ∞) tildeY ∧
    ContDiff ℝ (⊤ : ℕ∞) tildeZ ∧
    ContDiff ℝ (⊤ : ℕ∞) tildeD := by
  have hproj : ∀ i : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun V : Fin 4 → ℝ => V i) :=
    fun i => (ContinuousLinearMap.proj i : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff
  have hy : ContDiff ℝ (⊤ : ℕ∞) tildeY :=
    ((hproj 0).pow 2).add ((hproj 1).mul (hproj 2))
  have hz : ContDiff ℝ (⊤ : ℕ∞) tildeZ :=
    ((hproj 1).pow 2).add ((hproj 0).mul (hproj 3))
  have hr : ContDiff ℝ (⊤ : ℕ∞) tildeR :=
    ((hproj 2).mul (hproj 3)).sub ((hproj 0).mul (hproj 1))
  have hd : ContDiff ℝ (⊤ : ℕ∞) tildeD :=
    ((contDiff_const.mul hy).mul hz).sub (hr.pow 2)
  exact ⟨hy, hz, hd⟩

private lemma rescaledWeight_support_props
    {η : ℝ → ℝ} (hη_nonneg : ∀ u : ℝ, 0 ≤ η u)
    (hη_supp : tsupport η ⊆ Set.Icc (1 / 4 : ℝ) 2)
    {R : ℝ} (hR : 1 / 2 < R) :
    (∀ V : Fin 4 → ℝ,
      V ∉ Set.pi Set.univ
        (fun _ : Fin 4 => Set.Icc (-(3 * R ^ (3 / 2 : ℝ))) (3 * R ^ (3 / 2 : ℝ))) →
      rescaledWeight R η V = 0) ∧
    (∀ V : Fin 4 → ℝ, rescaledWeight R η V ≠ 0 →
      tildeD V ∈ Set.Icc (1 / 4 : ℝ) 2 ∧
      R / 8 ≤ tildeY V ∧ R / 8 ≤ tildeZ V ∧ 1 / 16 < R / 8) := by
  have hR_pos : 0 < R := by linarith
  have hη_Ioc : ∀ u : ℝ, u ∉ Set.Ioc (0 : ℝ) 2 → η u = 0 := by
    intro u hu
    have hu_not_Icc : u ∉ Set.Icc (1 / 4 : ℝ) 2 := fun hm =>
      hu ⟨by linarith [hm.1], hm.2⟩
    have hu_not_supp : u ∉ Function.support η := fun hm =>
      hu_not_Icc (hη_supp (subset_tsupport η hm))
    exact Function.notMem_support.mp hu_not_supp
  have hnorm_bd :=
    (rescaledWeight_support_bound 1 R 1 η zero_lt_one hR_pos le_rfl hη_nonneg hη_Ioc).2.2.1
  constructor
  · intro V hV_out
    by_contra hne
    apply hV_out
    intro i _
    have hne' : rescaledWeight (R / ((1 : ℕ) : ℝ)) η V ≠ 0 := by simpa using hne
    have hlt : ‖V‖ < 3 * R ^ (3 / 2 : ℝ) := by simpa using hnorm_bd V hne'
    have hi : |V i| ≤ 3 * R ^ (3 / 2 : ℝ) := by
      calc |V i| = ‖V i‖ := (Real.norm_eq_abs (V i)).symm
        _ ≤ ‖V‖ := norm_le_pi_norm V i
        _ ≤ 3 * R ^ (3 / 2 : ℝ) := hlt.le
    exact abs_le.mp hi
  · intro V hne
    have hpos : 0 < tildeY V ∧ 0 < tildeZ V ∧ 0 < tildeD V := by
      by_contra hnot
      apply hne
      rw [rescaledWeight, if_neg hnot]
    rw [rescaledWeight, if_pos hpos] at hne
    have hη_ne : η (tildeD V) ≠ 0 := fun h => hne (by rw [h, zero_mul, zero_mul])
    have hpsi_y_ne : psi (R * Real.sqrt (tildeD V) / (2 * tildeY V)) ≠ 0 :=
      fun h => hne (by rw [h, mul_zero, zero_mul])
    have hpsi_z_ne : psi (R * Real.sqrt (tildeD V) / (2 * tildeZ V)) ≠ 0 :=
      fun h => hne (by rw [h, mul_zero])
    have hD_mem : tildeD V ∈ Set.Icc (1 / 4 : ℝ) 2 :=
      hη_supp (subset_tsupport η (Function.mem_support.mpr hη_ne))
    have hsqrtD_ge : 1 / 2 ≤ Real.sqrt (tildeD V) := by
      have h1 : (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) :=
        (Real.sqrt_sq (by norm_num)).symm
      rw [h1]
      exact Real.sqrt_le_sqrt (by linarith [hD_mem.1])
    have hpsi_supp := psi_integral_eq.2.1.1
    have hy_mem : R * Real.sqrt (tildeD V) / (2 * tildeY V) ∈ Set.Icc (3 / 4 : ℝ) (7 / 4) :=
      hpsi_supp (subset_tsupport psi (Function.mem_support.mpr hpsi_y_ne))
    have hz_mem : R * Real.sqrt (tildeD V) / (2 * tildeZ V) ∈ Set.Icc (3 / 4 : ℝ) (7 / 4) :=
      hpsi_supp (subset_tsupport psi (Function.mem_support.mpr hpsi_z_ne))
    have hy_ub : R * Real.sqrt (tildeD V) ≤ 7 / 4 * (2 * tildeY V) :=
      (div_le_iff₀ (by linarith [hpos.1])).mp hy_mem.2
    have hz_ub : R * Real.sqrt (tildeD V) ≤ 7 / 4 * (2 * tildeZ V) :=
      (div_le_iff₀ (by linarith [hpos.2.1])).mp hz_mem.2
    have hR_sqrt : R * (1 / 2) ≤ R * Real.sqrt (tildeD V) :=
      mul_le_mul_of_nonneg_left hsqrtD_ge hR_pos.le
    exact ⟨hD_mem, by linarith [hpos.1], by linarith [hpos.2.1], by linarith⟩

private lemma rescaledWeight_contDiff
    {η : ℝ → ℝ} (hη_smooth : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_nonneg : ∀ u : ℝ, 0 ≤ η u)
    (hη_supp : tsupport η ⊆ Set.Icc (1 / 4 : ℝ) 2)
    {R : ℝ} (hR : 1 / 2 < R) :
    ContDiff ℝ (⊤ : ℕ∞) (rescaledWeight R η) := by
  obtain ⟨hy_smooth, hz_smooth, hd_smooth⟩ := tilde_contDiff
  have hpsi_smooth : ContDiff ℝ (⊤ : ℕ∞) psi := psi_integral_eq.1.1
  obtain ⟨hsqrt_on, hinv_on, _⟩ := iteratedDeriv_comp_bound.2.2
  have hsupp := (rescaledWeight_support_props hη_nonneg hη_supp hR).2
  let Ω' : Set (Fin 4 → ℝ) :=
    {W | 1 / 16 < tildeY W ∧ 1 / 16 < tildeZ W ∧ tildeD W ∈ Set.Ioo (1 / 8 : ℝ) 4}
  let S_closed : Set (Fin 4 → ℝ) :=
    {W | tildeD W ∈ Set.Icc (1 / 4 : ℝ) 2 ∧ R / 8 ≤ tildeY W ∧ R / 8 ≤ tildeZ W}
  have hΩ'_open : IsOpen Ω' :=
    (show IsOpen {W : Fin 4 → ℝ | 1 / 16 < tildeY W} from
        isOpen_lt continuous_const hy_smooth.continuous).inter
      ((show IsOpen {W : Fin 4 → ℝ | 1 / 16 < tildeZ W} from
          isOpen_lt continuous_const hz_smooth.continuous).inter
        ((show IsOpen (Set.Ioo (1 / 8 : ℝ) 4) from isOpen_Ioo).preimage
          hd_smooth.continuous))
  have hS_closed : IsClosed S_closed :=
    (isClosed_Icc.preimage hd_smooth.continuous).inter
      ((isClosed_le continuous_const hy_smooth.continuous).inter
        (isClosed_le continuous_const hz_smooth.continuous))
  let G : (Fin 4 → ℝ) → ℝ := fun W =>
    η (tildeD W) * psi ((R / 2) * Real.sqrt (tildeD W) * (tildeY W)⁻¹) *
      psi ((R / 2) * Real.sqrt (tildeD W) * (tildeZ W)⁻¹)
  rw [contDiff_iff_contDiffAt]
  intro V
  by_cases hV : V ∈ Ω'
  · have hη_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun W => η (tildeD W)) V :=
      (hη_smooth.comp hd_smooth).contDiffAt
    have hsqrt_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun W => Real.sqrt (tildeD W)) V :=
      (hsqrt_on.contDiffAt (isOpen_Ioo.mem_nhds hV.2.2)).comp V hd_smooth.contDiffAt
    have hinvY_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun W => (tildeY W)⁻¹) V :=
      (hinv_on.contDiffAt (isOpen_Ioi.mem_nhds hV.1)).comp V hy_smooth.contDiffAt
    have hinvZ_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun W => (tildeZ W)⁻¹) V :=
      (hinv_on.contDiffAt (isOpen_Ioi.mem_nhds hV.2.1)).comp V hz_smooth.contDiffAt
    have ha_at : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun W => (R / 2) * Real.sqrt (tildeD W) * (tildeY W)⁻¹) V :=
      (contDiffAt_const.mul hsqrt_at).mul hinvY_at
    have hb_at : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun W => (R / 2) * Real.sqrt (tildeD W) * (tildeZ W)⁻¹) V :=
      (contDiffAt_const.mul hsqrt_at).mul hinvZ_at
    have hG_at : ContDiffAt ℝ (⊤ : ℕ∞) G V :=
      (hη_at.mul (hpsi_smooth.contDiffAt.comp V ha_at)).mul
        (hpsi_smooth.contDiffAt.comp V hb_at)
    refine hG_at.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hΩ'_open.mem_nhds hV) ?_)
    intro W hW
    have hpos : 0 < tildeY W ∧ 0 < tildeZ W ∧ 0 < tildeD W :=
      ⟨by linarith [hW.1], by linarith [hW.2.1], by linarith [hW.2.2.1]⟩
    rw [rescaledWeight, if_pos hpos]
    dsimp [G]
    have hy_eq : R * Real.sqrt (tildeD W) / (2 * tildeY W) =
        (R / 2) * Real.sqrt (tildeD W) * (tildeY W)⁻¹ := by ring
    have hz_eq : R * Real.sqrt (tildeD W) / (2 * tildeZ W) =
        (R / 2) * Real.sqrt (tildeD W) * (tildeZ W)⁻¹ := by ring
    rw [hy_eq, hz_eq]
  · have hV_not_S : V ∈ S_closedᶜ := by
      intro hVS
      apply hV
      exact ⟨by linarith [hVS.2.1], by linarith [hVS.2.2],
        ⟨by linarith [hVS.1.1], by linarith [hVS.1.2]⟩⟩
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hS_closed.isOpen_compl.mem_nhds hV_not_S) ?_)
    intro W hW
    by_contra hne
    obtain ⟨hD, hy, hz, _⟩ := hsupp W hne
    exact hW ⟨hD, hy, hz⟩

theorem rescaledWeight_slice_deriv_bound
    (B : ℕ → ℝ) (hB : ∀ j : ℕ, 0 ≤ B j) (m : ℕ) :
    ∃ K : ℝ, 0 < K ∧
      ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ 1 / 4 →
        ∀ η : ℝ → ℝ,
          ContDiff ℝ (⊤ : ℕ∞) η →
          (∀ u : ℝ, 0 ≤ η u) →
          tsupport η ⊆ Set.Icc (1 / 4 : ℝ) 2 →
          (∀ (j : ℕ) (u : ℝ), |iteratedDeriv j η u| ≤ B j * ε₀ ^ (-(j : ℤ))) →
        ∀ R : ℝ, 1 / 2 < R →
          ContDiff ℝ (⊤ : ℕ∞) (rescaledWeight R η) ∧
          (∀ V : Fin 4 → ℝ,
            V ∉ Set.pi Set.univ
              (fun _ : Fin 4 => Set.Icc (-(3 * R ^ (3 / 2 : ℝ))) (3 * R ^ (3 / 2 : ℝ))) →
            rescaledWeight R η V = 0) ∧
          (∀ V : Fin 4 → ℝ, rescaledWeight R η V ≠ 0 →
            tildeD V ∈ Set.Icc (1 / 4 : ℝ) 2 ∧
            R / 8 ≤ tildeY V ∧ R / 8 ≤ tildeZ V ∧ 1 / 16 < R / 8) ∧
          (∀ (j : Fin 4) (V : Fin 4 → ℝ),
            |iteratedDeriv m
              (fun t : ℝ => rescaledWeight R η (V + t • (Pi.single j (1 : ℝ) : Fin 4 → ℝ))) 0| ≤
              K * ε₀ ^ (-(m : ℤ)) * R ^ (9 * (m : ℝ) / 2)) := by
  obtain ⟨hLeib, hChain, hsqrt_on, hinv_on, K₁, K₂, hK₁_nn, hK₂_nn, hK₁_bd, hK₂_bd⟩ :=
    iteratedDeriv_comp_bound
  obtain ⟨C_psi, hC_psi_nn, hC_psi_bd⟩ := exists_psi_deriv_bounds
  obtain ⟨C_sqrt_pos, hC_sqrt_pos_nn, hC_sqrt_pos_bd⟩ :=
    hChain K₁ (fun _ => 1536) hK₁_nn (fun _ => by norm_num)
  let C_sqrt : ℕ → ℝ := fun k => if k = 0 then 2 else C_sqrt_pos k
  have hC_sqrt_nn : ∀ k, 0 ≤ C_sqrt k := by
    intro k
    dsimp [C_sqrt]
    split_ifs
    · norm_num
    · exact hC_sqrt_pos_nn k
  obtain ⟨C_inv_pos, hC_inv_pos_nn, hC_inv_pos_bd⟩ :=
    hChain K₂ (fun _ => 16) hK₂_nn (fun _ => by norm_num)
  let C_inv : ℕ → ℝ := fun k => if k = 0 then 16 else C_inv_pos k
  have hC_inv_nn : ∀ k, 0 ≤ C_inv k := by
    intro k
    dsimp [C_inv]
    split_ifs
    · norm_num
    · exact hC_inv_pos_nn k
  let C_half_sqrt : ℕ → ℝ := leibnizSeq (fun _ => 1) C_sqrt
  have hC_half_sqrt_nn : ∀ k, 0 ≤ C_half_sqrt k :=
    leibnizSeq_nonneg (fun _ => zero_le_one) hC_sqrt_nn
  let C_ab : ℕ → ℝ := leibnizSeq C_half_sqrt C_inv
  have hC_ab_nn : ∀ k, 0 ≤ C_ab k := leibnizSeq_nonneg hC_half_sqrt_nn hC_inv_nn
  obtain ⟨C_psi_ab_pos, hC_psi_ab_pos_nn, hC_psi_ab_pos_bd⟩ :=
    hChain C_psi C_ab hC_psi_nn hC_ab_nn
  let C_psi_ab : ℕ → ℝ := fun k => if k = 0 then C_psi 0 else C_psi_ab_pos k
  have hC_psi_ab_nn : ∀ k, 0 ≤ C_psi_ab k := by
    intro k
    dsimp [C_psi_ab]
    split_ifs
    · exact hC_psi_nn 0
    · exact hC_psi_ab_pos_nn k
  let C_psi2 : ℕ → ℝ := leibnizSeq C_psi_ab C_psi_ab
  have hC_psi2_nn : ∀ k, 0 ≤ C_psi2 k := leibnizSeq_nonneg hC_psi_ab_nn hC_psi_ab_nn
  obtain ⟨C_eta_pos, hC_eta_pos_nn, hC_eta_pos_bd⟩ :=
    hChain B (fun _ => 1536) hB (fun _ => by norm_num)
  let C_eta : ℕ → ℝ := fun k => if k = 0 then B 0 else C_eta_pos k
  have hC_eta_nn : ∀ k, 0 ≤ C_eta k := by
    intro k
    dsimp [C_eta]
    split_ifs
    · exact hB 0
    · exact hC_eta_pos_nn k
  let C_total : ℕ → ℝ := leibnizSeq C_eta C_psi2
  have hC_total_nn : ∀ k, 0 ≤ C_total k := leibnizSeq_nonneg hC_eta_nn hC_psi2_nn
  let K : ℝ := (C_total m + 1) * 2 ^ (9 * (m : ℝ) / 2)
  have hK_pos : 0 < K :=
    mul_pos (by linarith [hC_total_nn m]) (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨K, hK_pos, ?_⟩
  intro ε₀ hε₀_pos hε₀_le η hη_smooth hη_nonneg hη_supp hη_deriv R hR
  have hbox_and_supp := rescaledWeight_support_props hη_nonneg hη_supp hR
  refine ⟨rescaledWeight_contDiff hη_smooth hη_nonneg hη_supp hR,
    hbox_and_supp.1, hbox_and_supp.2, ?_⟩
  intro j V
  obtain ⟨hy_smooth, hz_smooth, hd_smooth⟩ := tilde_contDiff
  have hpsi_smooth : ContDiff ℝ (⊤ : ℕ∞) psi := psi_integral_eq.1.1
  have hR_pos : 0 < R := by linarith
  have hW_smooth : ContDiff ℝ (⊤ : ℕ∞) (WSlice V j) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  let S_closed : Set (Fin 4 → ℝ) :=
    {W | (∀ i : Fin 4, |W i| ≤ 3 * R ^ (3 / 2 : ℝ)) ∧
      tildeD W ∈ Set.Icc (1 / 4 : ℝ) 2 ∧ R / 8 ≤ tildeY W ∧ R / 8 ≤ tildeZ W}
  have hS_closed : IsClosed S_closed := by
    have h1 : IsClosed {W : Fin 4 → ℝ | ∀ i : Fin 4, |W i| ≤ 3 * R ^ (3 / 2 : ℝ)} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun i =>
        isClosed_le (continuous_abs.comp (continuous_apply i)) continuous_const
    exact h1.inter ((isClosed_Icc.preimage hd_smooth.continuous).inter
      ((isClosed_le continuous_const hy_smooth.continuous).inter
        (isClosed_le continuous_const hz_smooth.continuous)))
  by_cases hVS : V ∈ S_closed
  · set M := (2 * R) ^ (9 / 2 : ℝ)
    have hM_gt_one : 1 < M := (rpow_aux_bounds hR).1
    have hM_pos : 0 < M := by linarith
    have hε_inv_ge : 1 ≤ ε₀⁻¹ := by
      have hmul : ε₀ * ε₀⁻¹ = 1 := mul_inv_cancel₀ hε₀_pos.ne'
      have hinv_nn : 0 ≤ ε₀⁻¹ := inv_nonneg.mpr hε₀_pos.le
      nlinarith
    have hεM_pos : 0 < ε₀⁻¹ * M := by positivity
    let g_D : ℝ → ℝ := tildeD ∘ WSlice V j
    let g_Y : ℝ → ℝ := fun t => tildeY (WSlice V j t) / R
    let g_Z : ℝ → ℝ := fun t => tildeZ (WSlice V j t) / R
    have hg_D_contDiff : ContDiff ℝ (⊤ : ℕ∞) g_D := hd_smooth.comp hW_smooth
    have hg_Y_contDiff : ContDiff ℝ (⊤ : ℕ∞) g_Y := by
      have heq : g_Y = (tildeY ∘ WSlice V j) * fun _ => R⁻¹ := by
        ext t; exact div_eq_mul_inv _ _
      rw [heq]
      exact (hy_smooth.comp hW_smooth).mul contDiff_const
    have hg_Z_contDiff : ContDiff ℝ (⊤ : ℕ∞) g_Z := by
      have heq : g_Z = (tildeZ ∘ WSlice V j) * fun _ => R⁻¹ := by
        ext t; exact div_eq_mul_inv _ _
      rw [heq]
      exact (hz_smooth.comp hW_smooth).mul contDiff_const
    let U : Set ℝ :=
      {t : ℝ | (∀ i : Fin 4, |WSlice V j t i| < 4 * R ^ (3 / 2 : ℝ)) ∧
        tildeD (WSlice V j t) ∈ Set.Ioo (1 / 8 : ℝ) 4 ∧
        1 / 16 < g_Y t ∧
        1 / 16 < g_Z t}
    have hU_open : IsOpen U := by
      have h1 : IsOpen {t : ℝ | ∀ i : Fin 4, |WSlice V j t i| < 4 * R ^ (3 / 2 : ℝ)} := by
        rw [Set.ofPred_forall]
        exact isOpen_iInter_of_finite fun i =>
          isOpen_lt (continuous_abs.comp ((continuous_apply i).comp hW_smooth.continuous))
            continuous_const
      exact h1.inter (((show IsOpen (Set.Ioo (1 / 8 : ℝ) 4) from isOpen_Ioo).preimage
          hg_D_contDiff.continuous).inter
        ((show IsOpen {t : ℝ | 1 / 16 < g_Y t} from
            isOpen_lt continuous_const hg_Y_contDiff.continuous).inter
          (show IsOpen {t : ℝ | 1 / 16 < g_Z t} from
            isOpen_lt continuous_const hg_Z_contDiff.continuous)))
    have h0U : (0 : ℝ) ∈ U := by
      have hW0 : WSlice V j 0 = V := by simp [WSlice]
      have hR32_pos : 0 < R ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hR_pos _
      refine ⟨fun i => ?_, ?_, ?_, ?_⟩
      · rw [hW0]; linarith [hVS.1 i]
      · rw [hW0]; exact ⟨by linarith [hVS.2.1.1], by linarith [hVS.2.1.2]⟩
      · show 1 / 16 < tildeY (WSlice V j 0) / R
        rw [hW0, lt_div_iff₀ hR_pos]; linarith [hVS.2.2.1]
      · show 1 / 16 < tildeZ (WSlice V j 0) / R
        rw [hW0, lt_div_iff₀ hR_pos]; linarith [hVS.2.2.2]
    let f_sqrt : ℝ → ℝ := Real.sqrt ∘ g_D
    let f_invY : ℝ → ℝ := (fun u : ℝ => u⁻¹) ∘ g_Y
    let f_invZ : ℝ → ℝ := (fun u : ℝ => u⁻¹) ∘ g_Z
    let f_half : ℝ → ℝ := fun _ => (1 / 2 : ℝ)
    let f_half_sqrt : ℝ → ℝ := f_half * f_sqrt
    let a_slice : ℝ → ℝ := f_half_sqrt * f_invY
    let b_slice : ℝ → ℝ := f_half_sqrt * f_invZ
    let psi_a : ℝ → ℝ := psi ∘ a_slice
    let psi_b : ℝ → ℝ := psi ∘ b_slice
    let psi_ab : ℝ → ℝ := psi_a * psi_b
    let eta_D : ℝ → ℝ := η ∘ g_D
    let F_slice : ℝ → ℝ := eta_D * psi_ab
    have hg_D_smooth : ContDiffOn ℝ (⊤ : ℕ∞) g_D U := hg_D_contDiff.contDiffOn
    have hg_Y_smooth : ContDiffOn ℝ (⊤ : ℕ∞) g_Y U := hg_Y_contDiff.contDiffOn
    have hg_Z_smooth : ContDiffOn ℝ (⊤ : ℕ∞) g_Z U := hg_Z_contDiff.contDiffOn
    have hmaps_D : Set.MapsTo g_D U (Set.Ioo (1 / 8 : ℝ) 4) := fun t ht => ht.2.1
    have hmaps_Y : Set.MapsTo g_Y U (Set.Ioi (1 / 16 : ℝ)) := fun t ht => ht.2.2.1
    have hmaps_Z : Set.MapsTo g_Z U (Set.Ioi (1 / 16 : ℝ)) := fun t ht => ht.2.2.2
    have hf_sqrt_smooth : ContDiffOn ℝ (⊤ : ℕ∞) f_sqrt U :=
      hsqrt_on.comp hg_D_smooth hmaps_D
    have hf_invY_smooth : ContDiffOn ℝ (⊤ : ℕ∞) f_invY U :=
      hinv_on.comp hg_Y_smooth hmaps_Y
    have hf_invZ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) f_invZ U :=
      hinv_on.comp hg_Z_smooth hmaps_Z
    have hf_half_smooth : ContDiffOn ℝ (⊤ : ℕ∞) f_half U := contDiffOn_const
    have hf_half_sqrt_smooth : ContDiffOn ℝ (⊤ : ℕ∞) f_half_sqrt U :=
      hf_half_smooth.mul hf_sqrt_smooth
    have ha_smooth : ContDiffOn ℝ (⊤ : ℕ∞) a_slice U :=
      hf_half_sqrt_smooth.mul hf_invY_smooth
    have hb_smooth : ContDiffOn ℝ (⊤ : ℕ∞) b_slice U :=
      hf_half_sqrt_smooth.mul hf_invZ_smooth
    have hpsi_a_smooth : ContDiffOn ℝ (⊤ : ℕ∞) psi_a U :=
      (hpsi_smooth.contDiffOn (s := Set.univ)).comp ha_smooth (Set.mapsTo_univ _ _)
    have hpsi_b_smooth : ContDiffOn ℝ (⊤ : ℕ∞) psi_b U :=
      (hpsi_smooth.contDiffOn (s := Set.univ)).comp hb_smooth (Set.mapsTo_univ _ _)
    have hpsi_ab_smooth : ContDiffOn ℝ (⊤ : ℕ∞) psi_ab U :=
      hpsi_a_smooth.mul hpsi_b_smooth
    have heta_D_smooth : ContDiffOn ℝ (⊤ : ℕ∞) eta_D U :=
      (hη_smooth.contDiffOn (s := Set.univ)).comp hg_D_smooth (Set.mapsTo_univ _ _)
    have hshift : ∀ t₀ s : ℝ, WSlice V j (t₀ + s) = WSlice (WSlice V j t₀) j s := by
      intro t₀ s; ext i; simp [WSlice, add_smul, add_assoc]
    have hg_D_bd : ∀ t ∈ U, ∀ k : ℕ, 1 ≤ k → |iteratedDeriv k g_D t| ≤ 1536 * M ^ k := by
      intro t ht k hk
      have heq := iteratedDeriv_comp_const_add_eq k g_D t 0
      rw [add_zero] at heq
      rw [← heq]
      have hfn : (fun s => g_D (t + s)) = fun s => tildeD (WSlice (WSlice V j t) j s) := by
        ext s; dsimp [g_D]; rw [hshift]
      rw [hfn]
      exact slice_tildeD_deriv_bound hR (fun i => (ht.1 i).le) j hk
    have hg_Y_bd : ∀ t ∈ U, ∀ k : ℕ, 1 ≤ k → |iteratedDeriv k g_Y t| ≤ 16 * M ^ k := by
      intro t ht k hk
      have heq := iteratedDeriv_comp_const_add_eq k g_Y t 0
      rw [add_zero] at heq
      rw [← heq]
      have hfn : (fun s => g_Y (t + s)) = fun s => tildeY (WSlice (WSlice V j t) j s) / R := by
        ext s; dsimp [g_Y]; rw [hshift]
      rw [hfn]
      exact slice_tildeY_deriv_bound hR (fun i => (ht.1 i).le) j hk
    have hg_Z_bd : ∀ t ∈ U, ∀ k : ℕ, 1 ≤ k → |iteratedDeriv k g_Z t| ≤ 16 * M ^ k := by
      intro t ht k hk
      have heq := iteratedDeriv_comp_const_add_eq k g_Z t 0
      rw [add_zero] at heq
      rw [← heq]
      have hfn : (fun s => g_Z (t + s)) = fun s => tildeZ (WSlice (WSlice V j t) j s) / R := by
        ext s; dsimp [g_Z]; rw [hshift]
      rw [hfn]
      exact slice_tildeZ_deriv_bound hR (fun i => (ht.1 i).le) j hk
    have hf_sqrt_bd : ∀ k : ℕ, ∀ t ∈ U, |iteratedDeriv k f_sqrt t| ≤ C_sqrt k * M ^ k := by
      intro k t ht
      by_cases hk0 : k = 0
      · subst hk0
        have hC0 : C_sqrt 0 = 2 := if_pos rfl
        rw [hC0, iteratedDeriv_zero, pow_zero, mul_one]
        change |Real.sqrt (g_D t)| ≤ 2
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        have h4 : (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        rw [h4]
        exact Real.sqrt_le_sqrt (by linarith [(hmaps_D ht).2])
      · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
        have hCk : C_sqrt k = C_sqrt_pos k := if_neg hk0
        rw [hCk]
        have hbd := hC_sqrt_pos_bd U (Set.Ioo (1 / 8 : ℝ) 4) hU_open isOpen_Ioo
          Real.sqrt g_D hsqrt_on hg_D_smooth hmaps_D 1 M le_rfl hM_pos k hk1
          (fun y hy l _ _ => by rw [one_pow, mul_one]; exact hK₁_bd l y hy)
          (fun s hs l hl1 _ => hg_D_bd s hs l hl1) t ht
        rw [one_mul] at hbd
        exact hbd
    have hf_invY_bd : ∀ k : ℕ, ∀ t ∈ U, |iteratedDeriv k f_invY t| ≤ C_inv k * M ^ k := by
      intro k t ht
      by_cases hk0 : k = 0
      · subst hk0
        have hC0 : C_inv 0 = 16 := if_pos rfl
        rw [hC0, iteratedDeriv_zero, pow_zero, mul_one]
        change |(g_Y t)⁻¹| ≤ 16
        have hy_gt : 1 / 16 < g_Y t := hmaps_Y ht
        have hy_pos : 0 < g_Y t := by linarith
        rw [abs_of_nonneg (inv_nonneg.mpr hy_pos.le)]
        have hmul : (g_Y t)⁻¹ * g_Y t = 1 := inv_mul_cancel₀ hy_pos.ne'
        nlinarith
      · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
        have hCk : C_inv k = C_inv_pos k := if_neg hk0
        rw [hCk]
        have hbd := hC_inv_pos_bd U (Set.Ioi (1 / 16 : ℝ)) hU_open isOpen_Ioi
          (fun u : ℝ => u⁻¹) g_Y hinv_on hg_Y_smooth hmaps_Y 1 M le_rfl hM_pos k hk1
          (fun y hy l _ _ => by rw [one_pow, mul_one]; exact hK₂_bd l y hy)
          (fun s hs l hl1 _ => hg_Y_bd s hs l hl1) t ht
        rw [one_mul] at hbd
        exact hbd
    have hf_invZ_bd : ∀ k : ℕ, ∀ t ∈ U, |iteratedDeriv k f_invZ t| ≤ C_inv k * M ^ k := by
      intro k t ht
      by_cases hk0 : k = 0
      · subst hk0
        have hC0 : C_inv 0 = 16 := if_pos rfl
        rw [hC0, iteratedDeriv_zero, pow_zero, mul_one]
        change |(g_Z t)⁻¹| ≤ 16
        have hz_gt : 1 / 16 < g_Z t := hmaps_Z ht
        have hz_pos : 0 < g_Z t := by linarith
        rw [abs_of_nonneg (inv_nonneg.mpr hz_pos.le)]
        have hmul : (g_Z t)⁻¹ * g_Z t = 1 := inv_mul_cancel₀ hz_pos.ne'
        nlinarith
      · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
        have hCk : C_inv k = C_inv_pos k := if_neg hk0
        rw [hCk]
        have hbd := hC_inv_pos_bd U (Set.Ioi (1 / 16 : ℝ)) hU_open isOpen_Ioi
          (fun u : ℝ => u⁻¹) g_Z hinv_on hg_Z_smooth hmaps_Z 1 M le_rfl hM_pos k hk1
          (fun y hy l _ _ => by rw [one_pow, mul_one]; exact hK₂_bd l y hy)
          (fun s hs l hl1 _ => hg_Z_bd s hs l hl1) t ht
        rw [one_mul] at hbd
        exact hbd
    have hf_half_bd : ∀ k : ℕ, ∀ t ∈ U, |iteratedDeriv k f_half t| ≤ 1 * M ^ k := by
      intro k t _
      cases k with
      | zero =>
        change |(1 / 2 : ℝ)| ≤ 1 * M ^ 0
        norm_num
      | succ k =>
        rw [iteratedDeriv_succ']
        have h : deriv f_half = fun _ => (0 : ℝ) := by ext y; exact deriv_const y (1 / 2 : ℝ)
        rw [h, iteratedDeriv_zero_fun, abs_zero]
        positivity
    have hf_half_sqrt_bd :
        ∀ k : ℕ, ∀ t ∈ U, |iteratedDeriv k f_half_sqrt t| ≤ C_half_sqrt k * M ^ k := by
      intro k t ht
      exact hLeib U hU_open k M hM_pos (fun _ => 1) C_sqrt (fun _ => zero_le_one) hC_sqrt_nn
        f_half f_sqrt hf_half_smooth hf_sqrt_smooth
        (fun s hs l _ => hf_half_bd l s hs) (fun s hs l _ => hf_sqrt_bd l s hs) t ht
    have ha_bd : ∀ k : ℕ, ∀ t ∈ U, |iteratedDeriv k a_slice t| ≤ C_ab k * M ^ k := by
      intro k t ht
      exact hLeib U hU_open k M hM_pos C_half_sqrt C_inv hC_half_sqrt_nn hC_inv_nn
        f_half_sqrt f_invY hf_half_sqrt_smooth hf_invY_smooth
        (fun s hs l _ => hf_half_sqrt_bd l s hs) (fun s hs l _ => hf_invY_bd l s hs) t ht
    have hb_bd : ∀ k : ℕ, ∀ t ∈ U, |iteratedDeriv k b_slice t| ≤ C_ab k * M ^ k := by
      intro k t ht
      exact hLeib U hU_open k M hM_pos C_half_sqrt C_inv hC_half_sqrt_nn hC_inv_nn
        f_half_sqrt f_invZ hf_half_sqrt_smooth hf_invZ_smooth
        (fun s hs l _ => hf_half_sqrt_bd l s hs) (fun s hs l _ => hf_invZ_bd l s hs) t ht
    have hpsi_a_bd : ∀ k : ℕ, ∀ t ∈ U, |iteratedDeriv k psi_a t| ≤ C_psi_ab k * M ^ k := by
      intro k t ht
      by_cases hk0 : k = 0
      · subst hk0
        have hC0 : C_psi_ab 0 = C_psi 0 := if_pos rfl
        rw [hC0, iteratedDeriv_zero, pow_zero, mul_one]
        simpa [psi_a] using hC_psi_bd 0 (a_slice t)
      · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
        have hCk : C_psi_ab k = C_psi_ab_pos k := if_neg hk0
        rw [hCk]
        have hbd := hC_psi_ab_pos_bd U Set.univ hU_open isOpen_univ
          psi a_slice (hpsi_smooth.contDiffOn (s := Set.univ)) ha_smooth
          (Set.mapsTo_univ _ _) 1 M le_rfl hM_pos k hk1
          (fun y _ l _ _ => by rw [one_pow, mul_one]; exact hC_psi_bd l y)
          (fun s hs l _ _ => ha_bd l s hs) t ht
        rw [one_mul] at hbd
        exact hbd
    have hpsi_b_bd : ∀ k : ℕ, ∀ t ∈ U, |iteratedDeriv k psi_b t| ≤ C_psi_ab k * M ^ k := by
      intro k t ht
      by_cases hk0 : k = 0
      · subst hk0
        have hC0 : C_psi_ab 0 = C_psi 0 := if_pos rfl
        rw [hC0, iteratedDeriv_zero, pow_zero, mul_one]
        simpa [psi_b] using hC_psi_bd 0 (b_slice t)
      · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
        have hCk : C_psi_ab k = C_psi_ab_pos k := if_neg hk0
        rw [hCk]
        have hbd := hC_psi_ab_pos_bd U Set.univ hU_open isOpen_univ
          psi b_slice (hpsi_smooth.contDiffOn (s := Set.univ)) hb_smooth
          (Set.mapsTo_univ _ _) 1 M le_rfl hM_pos k hk1
          (fun y _ l _ _ => by rw [one_pow, mul_one]; exact hC_psi_bd l y)
          (fun s hs l _ _ => hb_bd l s hs) t ht
        rw [one_mul] at hbd
        exact hbd
    have hpsi_ab_bd :
        ∀ k : ℕ, ∀ t ∈ U, |iteratedDeriv k psi_ab t| ≤ C_psi2 k * (ε₀⁻¹ * M) ^ k := by
      intro k t ht
      have h1 := hLeib U hU_open k M hM_pos C_psi_ab C_psi_ab hC_psi_ab_nn hC_psi_ab_nn
        psi_a psi_b hpsi_a_smooth hpsi_b_smooth
        (fun s hs l _ => hpsi_a_bd l s hs) (fun s hs l _ => hpsi_b_bd l s hs) t ht
      have hM_le : M ≤ ε₀⁻¹ * M := le_mul_of_one_le_left hM_pos.le hε_inv_ge
      have hpow : M ^ k ≤ (ε₀⁻¹ * M) ^ k := pow_le_pow_left₀ hM_pos.le hM_le k
      exact le_trans h1 (mul_le_mul_of_nonneg_left hpow (hC_psi2_nn k))
    have heta_D_bd :
        ∀ (k : ℕ), ∀ t ∈ U, |iteratedDeriv k eta_D t| ≤ C_eta k * (ε₀⁻¹ * M) ^ k := by
      intro k t ht
      have hη_inv : ∀ (l : ℕ) (y : ℝ), |iteratedDeriv l η y| ≤ B l * ε₀⁻¹ ^ l := by
        intro l y
        have hε_eq : ε₀ ^ (-(l : ℤ)) = ε₀⁻¹ ^ l := by rw [zpow_neg, zpow_natCast, inv_pow]
        rw [← hε_eq]
        exact hη_deriv l y
      by_cases hk0 : k = 0
      · subst hk0
        have hC0 : C_eta 0 = B 0 := if_pos rfl
        rw [hC0, iteratedDeriv_zero, pow_zero, mul_one]
        simpa [eta_D] using hη_inv 0 (g_D t)
      · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
        have hCk : C_eta k = C_eta_pos k := if_neg hk0
        rw [hCk]
        exact hC_eta_pos_bd U Set.univ hU_open isOpen_univ
          η g_D (hη_smooth.contDiffOn (s := Set.univ)) hg_D_smooth
          (Set.mapsTo_univ _ _) ε₀⁻¹ M hε_inv_ge hM_pos k hk1
          (fun y _ l _ _ => hη_inv l y)
          (fun s hs l hl1 _ => hg_D_bd s hs l hl1) t ht
    have hF_bd : |iteratedDeriv m F_slice 0| ≤ C_total m * (ε₀⁻¹ * M) ^ m :=
      hLeib U hU_open m (ε₀⁻¹ * M) hεM_pos C_eta C_psi2 hC_eta_nn hC_psi2_nn
        eta_D psi_ab heta_D_smooth hpsi_ab_smooth
        (fun s hs l _ => heta_D_bd l s hs) (fun s hs l _ => hpsi_ab_bd l s hs) 0 h0U
    have heq_on : ∀ t ∈ U, rescaledWeight R η (WSlice V j t) = F_slice t := by
      intro t ht
      let W := WSlice V j t
      have hD_pos : 0 < tildeD W := by linarith [ht.2.1.1]
      have hy_pos : 0 < tildeY W := by
        have h : 1 / 16 < tildeY W / R := ht.2.2.1
        have h' := (lt_div_iff₀ hR_pos).mp h
        linarith
      have hz_pos : 0 < tildeZ W := by
        have h : 1 / 16 < tildeZ W / R := ht.2.2.2
        have h' := (lt_div_iff₀ hR_pos).mp h
        linarith
      change rescaledWeight R η W =
        η (tildeD W) *
          (psi ((1 / 2 : ℝ) * Real.sqrt (tildeD W) * (tildeY W / R)⁻¹) *
            psi ((1 / 2 : ℝ) * Real.sqrt (tildeD W) * (tildeZ W / R)⁻¹))
      rw [rescaledWeight, if_pos ⟨hy_pos, hz_pos, hD_pos⟩]
      have ha_eq : (1 / 2 : ℝ) * Real.sqrt (tildeD W) * (tildeY W / R)⁻¹ =
          R * Real.sqrt (tildeD W) / (2 * tildeY W) := by
        rw [eq_div_iff (by linarith : (2 * tildeY W : ℝ) ≠ 0)]
        have hinv : (tildeY W / R)⁻¹ * (tildeY W / R) = 1 :=
          inv_mul_cancel₀ (div_ne_zero hy_pos.ne' hR_pos.ne')
        have hmulR : (tildeY W / R) * R = tildeY W := div_mul_cancel₀ _ hR_pos.ne'
        calc (1 / 2 : ℝ) * Real.sqrt (tildeD W) * (tildeY W / R)⁻¹ * (2 * tildeY W)
            = Real.sqrt (tildeD W) * ((tildeY W / R)⁻¹ * ((tildeY W / R) * R)) := by
                rw [hmulR]; ring
          _ = Real.sqrt (tildeD W) * (((tildeY W / R)⁻¹ * (tildeY W / R)) * R) := by ring
          _ = Real.sqrt (tildeD W) * (1 * R) := by rw [hinv]
          _ = R * Real.sqrt (tildeD W) := by ring
      have hb_eq : (1 / 2 : ℝ) * Real.sqrt (tildeD W) * (tildeZ W / R)⁻¹ =
          R * Real.sqrt (tildeD W) / (2 * tildeZ W) := by
        rw [eq_div_iff (by linarith : (2 * tildeZ W : ℝ) ≠ 0)]
        have hinv : (tildeZ W / R)⁻¹ * (tildeZ W / R) = 1 :=
          inv_mul_cancel₀ (div_ne_zero hz_pos.ne' hR_pos.ne')
        have hmulR : (tildeZ W / R) * R = tildeZ W := div_mul_cancel₀ _ hR_pos.ne'
        calc (1 / 2 : ℝ) * Real.sqrt (tildeD W) * (tildeZ W / R)⁻¹ * (2 * tildeZ W)
            = Real.sqrt (tildeD W) * ((tildeZ W / R)⁻¹ * ((tildeZ W / R) * R)) := by
                rw [hmulR]; ring
          _ = Real.sqrt (tildeD W) * (((tildeZ W / R)⁻¹ * (tildeZ W / R)) * R) := by ring
          _ = Real.sqrt (tildeD W) * (1 * R) := by rw [hinv]
          _ = R * Real.sqrt (tildeD W) := by ring
      rw [ha_eq, hb_eq, mul_assoc]
    have hε_eq_m : ε₀ ^ (-(m : ℤ)) = ε₀⁻¹ ^ m := by rw [zpow_neg, zpow_natCast, inv_pow]
    have hMm : M ^ m = 2 ^ (9 * (m : ℝ) / 2) * R ^ (9 * (m : ℝ) / 2) := by
      calc M ^ m
          = ((2 * R) ^ (9 / 2 : ℝ)) ^ (m : ℝ) := (Real.rpow_natCast M m).symm
        _ = (2 * R) ^ ((9 / 2 : ℝ) * (m : ℝ)) :=
            (Real.rpow_mul (by positivity) (9 / 2 : ℝ) (m : ℝ)).symm
        _ = (2 * R) ^ (9 * (m : ℝ) / 2) := by congr 1; ring
        _ = 2 ^ (9 * (m : ℝ) / 2) * R ^ (9 * (m : ℝ) / 2) :=
            Real.mul_rpow (by norm_num) hR_pos.le
    change |iteratedDeriv m (fun t : ℝ => rescaledWeight R η (WSlice V j t)) 0| ≤
      K * ε₀ ^ (-(m : ℤ)) * R ^ (9 * (m : ℝ) / 2)
    calc |iteratedDeriv m (fun t : ℝ => rescaledWeight R η (WSlice V j t)) 0|
        = |iteratedDeriv m F_slice 0| :=
            congrArg abs (iteratedDeriv_eq_on_open m hU_open heq_on 0 h0U)
      _ ≤ C_total m * (ε₀⁻¹ * M) ^ m := hF_bd
      _ = C_total m * (ε₀ ^ (-(m : ℤ)) * (2 ^ (9 * (m : ℝ) / 2) * R ^ (9 * (m : ℝ) / 2))) := by
            rw [mul_pow, ← hε_eq_m, hMm]
      _ = (C_total m * 2 ^ (9 * (m : ℝ) / 2)) * (ε₀ ^ (-(m : ℤ)) * R ^ (9 * (m : ℝ) / 2)) := by
            ring
      _ ≤ ((C_total m + 1) * 2 ^ (9 * (m : ℝ) / 2)) *
            (ε₀ ^ (-(m : ℤ)) * R ^ (9 * (m : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by norm_num) _))
            (mul_nonneg (zpow_nonneg hε₀_pos.le _) (Real.rpow_nonneg hR_pos.le _))
      _ = K * ε₀ ^ (-(m : ℤ)) * R ^ (9 * (m : ℝ) / 2) := by dsimp [K]; ring
  · let O₀ : Set ℝ := WSlice V j ⁻¹' S_closedᶜ
    have hO₀_open : IsOpen O₀ := hS_closed.isOpen_compl.preimage hW_smooth.continuous
    have h0O₀ : (0 : ℝ) ∈ O₀ := by
      change WSlice V j 0 ∈ S_closedᶜ
      have hW0 : WSlice V j 0 = V := by simp [WSlice]
      rw [hW0]
      exact hVS
    have hzero_on : ∀ t ∈ O₀, rescaledWeight R η (WSlice V j t) = 0 := by
      intro t ht
      by_contra hne
      have hbox : ∀ i : Fin 4, |WSlice V j t i| ≤ 3 * R ^ (3 / 2 : ℝ) := by
        have hin : WSlice V j t ∈ Set.pi Set.univ
            (fun _ : Fin 4 => Set.Icc (-(3 * R ^ (3 / 2 : ℝ))) (3 * R ^ (3 / 2 : ℝ))) := by
          by_contra hout
          exact hne (hbox_and_supp.1 (WSlice V j t) hout)
        intro i
        exact abs_le.mpr (hin i trivial)
      obtain ⟨hD, hy, hz, _⟩ := hbox_and_supp.2 (WSlice V j t) hne
      exact ht ⟨hbox, hD, hy, hz⟩
    change |iteratedDeriv m (fun t : ℝ => rescaledWeight R η (WSlice V j t)) 0| ≤
      K * ε₀ ^ (-(m : ℤ)) * R ^ (9 * (m : ℝ) / 2)
    have heq0 := iteratedDeriv_eq_on_open m hO₀_open hzero_on 0 h0O₀
    rw [heq0, iteratedDeriv_zero_fun, abs_zero]
    exact mul_nonneg (mul_nonneg hK_pos.le (zpow_nonneg hε₀_pos.le _))
      (Real.rpow_nonneg hR_pos.le _)

end Cl3DhN2Lattice
end
