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
import Formal.Cl3DhN2Lattice.D_reduced_form
import Formal.Cl3DhN2Lattice.L_zeta_moebius
import Formal.Cl3DhN2Lattice.L_divisor_1
import Formal.Cl3DhN2Lattice.L_divisor_2
import Formal.Cl3DhN2Lattice.L_divisor_3
import Formal.Cl3DhN2Lattice.L_class_num_sum
import Formal.Cl3DhN2Lattice.L_cuspidal_gcd
import Formal.Cl3DhN2Lattice.L_cuspidal_w0_count
import Formal.Cl3DhN2Lattice.D_Dp
import Formal.Cl3DhN2Lattice.D_eisenstein
import Formal.Cl3DhN2Lattice.D_psi
import Formal.Cl3DhN2Lattice.D_quad_order

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma mem_FMinus_iff {X : ℝ} {d : ℤ} :
    d ∈ FMinus X ↔ ∃ D : ℕ, 1 ≤ D ∧ D ≤ ⌊X⌋₊ ∧ IsNegFundDisc D ∧ d = -(D : ℤ) := by
  classical
  unfold FMinus
  simp [bind, pure, and_assoc]
  exact ⟨fun ⟨D, h1, h2, hD, h⟩ => ⟨D, h1, h2, hD, h.symm⟩,
    fun ⟨D, h1, h2, hD, h⟩ => ⟨D, h1, h2, hD, h.symm⟩⟩

private lemma FMinus_mono {X₁ X₂ : ℝ} (h : X₁ ≤ X₂) : FMinus X₁ ⊆ FMinus X₂ := by
  intro d hd
  rw [mem_FMinus_iff] at hd ⊢
  obtain ⟨D, h1, h2, hD, rfl⟩ := hd
  exact ⟨D, h1, h2.trans (Nat.floor_mono h), hD, rfl⟩

private lemma divisors_two_mul_card_le (n : ℕ) :
    (2 * n).divisors.card ≤ 2 * n.divisors.card := by
  by_cases hn : n = 0
  · subst hn; simp
  have hsub : (2 * n).divisors ⊆ n.divisors ∪ n.divisors.image (2 * ·) := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    rw [Finset.mem_union, Nat.mem_divisors, Finset.mem_image]
    by_cases h2 : 2 ∣ d
    · right
      obtain ⟨k, rfl⟩ := h2
      refine ⟨k, Nat.mem_divisors.mpr ⟨Nat.dvd_of_mul_dvd_mul_left zero_lt_two hd.1, hn⟩, rfl⟩
    · left
      have hcop : Nat.Coprime d 2 :=
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2).symm
      exact ⟨hcop.dvd_of_dvd_mul_left hd.1, hn⟩
  calc (2 * n).divisors.card
      ≤ (n.divisors ∪ n.divisors.image (2 * ·)).card := Finset.card_le_card hsub
    _ ≤ n.divisors.card + (n.divisors.image (2 * ·)).card := Finset.card_union_le _ _
    _ ≤ n.divisors.card + n.divisors.card := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * n.divisors.card := by ring

private lemma sum_inv_sq_le_two_sub (n : ℕ) :
    ∑ g ∈ Finset.Icc 1 (n + 1), (1 : ℝ) / (g : ℝ) ^ 2 ≤ 2 - 1 / ((n + 1 : ℕ) : ℝ) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1 + 1)]
    have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hk2 : (0 : ℝ) < ((k + 1 + 1 : ℕ) : ℝ) := by positivity
    have hstep : (1 : ℝ) / ((k + 1 + 1 : ℕ) : ℝ) ^ 2 ≤
        1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 1 + 1 : ℕ) : ℝ) := by
      rw [div_sub_div _ _ hk1.ne' hk2.ne',
        div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast
      nlinarith
    linarith

private lemma sum_inv_sq_le_two (N : ℕ) :
    ∑ g ∈ Finset.Icc 1 N, (1 : ℝ) / (g : ℝ) ^ 2 ≤ 2 := by
  cases N with
  | zero => simp
  | succ n =>
    have h := sum_inv_sq_le_two_sub n
    have hpos : (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) := by positivity
    linarith

private lemma sum_divisors_inv_le (Z : ℝ) (hZ : 0 ≤ Z) :
    ∑ a₀ ∈ Finset.Icc 2 ⌊Z⌋₊, ∑ g ∈ (2 * a₀).divisors, (g : ℝ)⁻¹ ≤ 4 * Z := by
  set N := ⌊Z⌋₊
  have hN : (N : ℝ) ≤ Z := Nat.floor_le hZ
  have h1 : ∑ a₀ ∈ Finset.Icc 2 N, ∑ g ∈ (2 * a₀).divisors, (g : ℝ)⁻¹ ≤
      ∑ a₀ ∈ Finset.Icc 1 N, ∑ g ∈ (2 * a₀).divisors, (g : ℝ)⁻¹ := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx
      rw [Finset.mem_Icc] at hx ⊢
      omega
    · intro x _ _
      exact Finset.sum_nonneg fun g _ => by positivity
  have h2 : ∑ a₀ ∈ Finset.Icc 1 N, ∑ g ∈ (2 * a₀).divisors, (g : ℝ)⁻¹ =
      ∑ a₀ ∈ Finset.Icc 1 N, ∑ g ∈ Finset.Icc 1 (2 * N),
        if g ∣ 2 * a₀ then (g : ℝ)⁻¹ else 0 := by
    apply Finset.sum_congr rfl
    intro a₀ ha₀
    rw [Finset.mem_Icc] at ha₀
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext g
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hdvd, hne⟩
      have hg_pos : 1 ≤ g := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hg_le : g ≤ 2 * a₀ := Nat.le_of_dvd (by omega) hdvd
      exact ⟨⟨hg_pos, by omega⟩, hdvd⟩
    · rintro ⟨_, hdvd⟩
      exact ⟨hdvd, by omega⟩
  have h3 : ∑ a₀ ∈ Finset.Icc 1 N, ∑ g ∈ Finset.Icc 1 (2 * N),
        (if g ∣ 2 * a₀ then (g : ℝ)⁻¹ else 0) =
      ∑ g ∈ Finset.Icc 1 (2 * N),
        (((Finset.Icc 1 N).filter (fun a₀ => g ∣ 2 * a₀)).card : ℝ) * (g : ℝ)⁻¹ := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro g _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have h4 : ∑ g ∈ Finset.Icc 1 (2 * N),
        (((Finset.Icc 1 N).filter (fun a₀ => g ∣ 2 * a₀)).card : ℝ) * (g : ℝ)⁻¹ ≤
      ∑ g ∈ Finset.Icc 1 (2 * N), (2 * Z) * ((1 : ℝ) / (g : ℝ) ^ 2) := by
    apply Finset.sum_le_sum
    intro g hg
    rw [Finset.mem_Icc] at hg
    have hg_pos : 0 < g := by omega
    have hcard : ((Finset.Icc 1 N).filter (fun a₀ => g ∣ 2 * a₀)).card ≤ 2 * N / g := by
      have hle : ((Finset.Icc 1 N).filter (fun a₀ => g ∣ 2 * a₀)).card ≤
          (Finset.Icc 1 (2 * N / g)).card := by
        apply Finset.card_le_card_of_injOn (fun a₀ => 2 * a₀ / g)
        · intro a₀ ha₀
          simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_Icc] at ha₀ ⊢
          obtain ⟨⟨ha1, haN⟩, hdvd⟩ := ha₀
          obtain ⟨k, hk⟩ := hdvd
          have hk_eq : 2 * a₀ / g = k := by
            rw [hk, Nat.mul_div_cancel_left k hg_pos]
          have hk_pos : 1 ≤ k := by
            rcases Nat.eq_zero_or_pos k with rfl | hpos
            · simp at hk; omega
            · exact hpos
          exact ⟨by rw [hk_eq]; exact hk_pos, Nat.div_le_div_right (by omega)⟩
        · intro a₁ ha₁ a₂ ha₂ heq
          simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Icc] at ha₁ ha₂
          dsimp only at heq
          have h1' : g * (2 * a₁ / g) = 2 * a₁ := Nat.mul_div_cancel' ha₁.2
          have h2' : g * (2 * a₂ / g) = 2 * a₂ := Nat.mul_div_cancel' ha₂.2
          rw [heq] at h1'
          omega
      simpa using hle
    have hcard_r : (((Finset.Icc 1 N).filter (fun a₀ => g ∣ 2 * a₀)).card : ℝ) ≤
        2 * Z / (g : ℝ) := by
      calc (((Finset.Icc 1 N).filter (fun a₀ => g ∣ 2 * a₀)).card : ℝ)
          ≤ ((2 * N / g : ℕ) : ℝ) := by exact_mod_cast hcard
        _ ≤ ((2 * N : ℕ) : ℝ) / (g : ℝ) := Nat.cast_div_le
        _ = 2 * (N : ℝ) / (g : ℝ) := by push_cast; ring
        _ ≤ 2 * Z / (g : ℝ) := by gcongr
    have hgr_pos : (0 : ℝ) < (g : ℝ) := by positivity
    calc (((Finset.Icc 1 N).filter (fun a₀ => g ∣ 2 * a₀)).card : ℝ) * (g : ℝ)⁻¹
        ≤ (2 * Z / (g : ℝ)) * (g : ℝ)⁻¹ := by gcongr
      _ = (2 * Z) * ((1 : ℝ) / (g : ℝ) ^ 2) := by field_simp
  calc ∑ a₀ ∈ Finset.Icc 2 N, ∑ g ∈ (2 * a₀).divisors, (g : ℝ)⁻¹
      ≤ ∑ g ∈ Finset.Icc 1 (2 * N), (2 * Z) * ((1 : ℝ) / (g : ℝ) ^ 2) := by linarith
    _ = (2 * Z) * ∑ g ∈ Finset.Icc 1 (2 * N), (1 : ℝ) / (g : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
    _ ≤ (2 * Z) * 2 := by
        gcongr
        exact sum_inv_sq_le_two (2 * N)
    _ = 4 * Z := by ring

private lemma one_le_log_of_ge_16 {Y : ℝ} (hY : 16 ≤ Y) : 1 ≤ Real.log Y := by
  have hYpos : 0 < Y := by linarith
  have hlt : Real.exp 1 < Y :=
    lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) hY
  exact ((Real.lt_log_iff_exp_lt hYpos).mpr hlt).le

private lemma inner_sum_bound (Y : ℝ) (hY : 16 ≤ Y) (a₀ g : ℕ)
    (ha₀ : 1 ≤ a₀) (hg : 1 ≤ g) (ha₀_le : (a₀ : ℝ) ≤ Y ^ (1 / 2 : ℝ) / 4) :
    let Tmax := 2 * (a₀ : ℝ) ^ (3 / 2 : ℝ) / ((g : ℝ) * Y ^ (5 / 16 : ℝ))
    ∑ t₀' ∈ Finset.Icc 1 ⌊Tmax⌋₊,
      4 * ((Nat.divisors t₀').card : ℝ) *
        (min (2 * (a₀ : ℝ) ^ (3 / 2 : ℝ) / ((g : ℝ) * (t₀' : ℝ) ^ 2))
          ((g : ℝ) * Y / (2 * (a₀ : ℝ) ^ (3 / 2 : ℝ))) + 1) ≤
      40 * Y ^ (1 / 2 : ℝ) * Real.log Y +
        16 * ((a₀ : ℝ) ^ (3 / 2 : ℝ) * Real.log Y / Y ^ (5 / 16 : ℝ)) * (g : ℝ)⁻¹ := by
  intro Tmax
  have hYpos : 0 < Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hlogY : 1 ≤ Real.log Y := one_le_log_of_ge_16 hY
  have ha₀_pos : (0 : ℝ) < (a₀ : ℝ) := by positivity
  have hg_pos : (0 : ℝ) < (g : ℝ) := by positivity
  have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  set A : ℝ := 2 * (a₀ : ℝ) ^ (3 / 2 : ℝ) / (g : ℝ)
  set B : ℝ := (g : ℝ) * Y / (2 * (a₀ : ℝ) ^ (3 / 2 : ℝ))
  set U₀ : ℝ := A / Y ^ (1 / 2 : ℝ)
  have hApos : 0 < A := by positivity
  have hBpos : 0 < B := by positivity
  have hU₀pos : 0 < U₀ := by positivity
  have hTmax_eq : Tmax = A / Y ^ (5 / 16 : ℝ) := by
    simp only [Tmax, A]
    field_simp
  have hTmax_pos : 0 < Tmax := by positivity
  have h4pow : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hA_le : A ≤ Y ^ (3 / 4 : ℝ) / 4 := by
    have hpow : (a₀ : ℝ) ^ (3 / 2 : ℝ) ≤ Y ^ (3 / 4 : ℝ) / 8 := by
      calc (a₀ : ℝ) ^ (3 / 2 : ℝ)
          ≤ (Y ^ (1 / 2 : ℝ) / 4) ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow ha₀_pos.le ha₀_le (by norm_num)
        _ = (Y ^ (1 / 2 : ℝ)) ^ (3 / 2 : ℝ) / (4 : ℝ) ^ (3 / 2 : ℝ) :=
            Real.div_rpow (by positivity) (by norm_num) _
        _ = Y ^ (3 / 4 : ℝ) / 8 := by
            rw [← Real.rpow_mul hYpos.le, h4pow]; norm_num
    calc A = 2 * (a₀ : ℝ) ^ (3 / 2 : ℝ) / (g : ℝ) := rfl
      _ ≤ 2 * (a₀ : ℝ) ^ (3 / 2 : ℝ) / 1 := by gcongr
      _ = 2 * (a₀ : ℝ) ^ (3 / 2 : ℝ) := by ring
      _ ≤ 2 * (Y ^ (3 / 4 : ℝ) / 8) := by gcongr
      _ = Y ^ (3 / 4 : ℝ) / 4 := by ring
  have hTmax_le : Tmax ≤ Y := by
    calc Tmax = A / Y ^ (5 / 16 : ℝ) := hTmax_eq
      _ ≤ (Y ^ (3 / 4 : ℝ) / 4) / Y ^ (5 / 16 : ℝ) := by gcongr
      _ = (Y ^ (3 / 4 : ℝ) / Y ^ (5 / 16 : ℝ)) / 4 := by ring
      _ = Y ^ (7 / 16 : ℝ) / 4 := by rw [← Real.rpow_sub hYpos]; norm_num
      _ ≤ Y ^ (1 : ℝ) / 4 :=
          div_le_div_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)) (by norm_num)
      _ = Y / 4 := by rw [Real.rpow_one]
      _ ≤ Y := by linarith
  have hU₀_le : U₀ ≤ Y := by
    have hpow : Y ^ (5 / 16 : ℝ) ≤ Y ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
    calc U₀ = A / Y ^ (1 / 2 : ℝ) := rfl
      _ ≤ A / Y ^ (5 / 16 : ℝ) := by gcongr
      _ = Tmax := hTmax_eq.symm
      _ ≤ Y := hTmax_le
  have hYhalf_sq : Y ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ) = Y := by
    rw [← Real.rpow_add hYpos]; norm_num
  have hBU₀ : B * U₀ = Y ^ (1 / 2 : ℝ) := by
    simp only [B, U₀, A]
    have h1 : (0 : ℝ) < Y ^ (1 / 2 : ℝ) := by positivity
    have h2 : (0 : ℝ) < (a₀ : ℝ) ^ (3 / 2 : ℝ) := by positivity
    field_simp
    linarith [hYhalf_sq]
  have hAU₀ : A / U₀ = Y ^ (1 / 2 : ℝ) := by
    simp only [U₀]
    field_simp
  let s : Finset ℕ := Finset.Icc 1 ⌊Tmax⌋₊
  have hrew : ∑ t₀' ∈ Finset.Icc 1 ⌊Tmax⌋₊,
      4 * ((Nat.divisors t₀').card : ℝ) *
        (min (2 * (a₀ : ℝ) ^ (3 / 2 : ℝ) / ((g : ℝ) * (t₀' : ℝ) ^ 2))
          ((g : ℝ) * Y / (2 * (a₀ : ℝ) ^ (3 / 2 : ℝ))) + 1) =
      4 * (∑ n ∈ s, ((Nat.divisors n).card : ℝ) * min (A / (n : ℝ) ^ 2) B +
           ∑ n ∈ s, ((Nat.divisors n).card : ℝ)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    have hAn : 2 * (a₀ : ℝ) ^ (3 / 2 : ℝ) / ((g : ℝ) * (n : ℝ) ^ 2) = A / (n : ℝ) ^ 2 := by
      simp only [A]; rw [div_div]
    rw [hAn]
    ring
  rw [hrew]
  have hsplit : ∑ n ∈ s, ((Nat.divisors n).card : ℝ) * min (A / (n : ℝ) ^ 2) B =
      ∑ n ∈ s.filter (fun n : ℕ => (n : ℝ) ≤ U₀),
        ((Nat.divisors n).card : ℝ) * min (A / (n : ℝ) ^ 2) B +
      ∑ n ∈ s.filter (fun n : ℕ => ¬ (n : ℝ) ≤ U₀),
        ((Nat.divisors n).card : ℝ) * min (A / (n : ℝ) ^ 2) B :=
    (Finset.sum_filter_add_sum_filter_not s (fun n : ℕ => (n : ℝ) ≤ U₀) _).symm
  -- Bound Part 1: n ≤ U₀
  have hpart1 : ∑ n ∈ s.filter (fun n : ℕ => (n : ℝ) ≤ U₀),
      ((Nat.divisors n).card : ℝ) * min (A / (n : ℝ) ^ 2) B ≤
      2 * Y ^ (1 / 2 : ℝ) * Real.log Y := by
    have hstep1 : ∑ n ∈ s.filter (fun n : ℕ => (n : ℝ) ≤ U₀),
        ((Nat.divisors n).card : ℝ) * min (A / (n : ℝ) ^ 2) B ≤
        ∑ n ∈ Finset.Icc 1 ⌊U₀⌋₊, ((Nat.divisors n).card : ℝ) * B := by
      calc ∑ n ∈ s.filter (fun n : ℕ => (n : ℝ) ≤ U₀),
            ((Nat.divisors n).card : ℝ) * min (A / (n : ℝ) ^ 2) B
          ≤ ∑ n ∈ s.filter (fun n : ℕ => (n : ℝ) ≤ U₀), ((Nat.divisors n).card : ℝ) * B := by
            apply Finset.sum_le_sum
            intro n _
            gcongr
            exact min_le_right _ _
        _ ≤ ∑ n ∈ Finset.Icc 1 ⌊U₀⌋₊, ((Nat.divisors n).card : ℝ) * B := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro n hn
              simp only [s, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
              exact ⟨hn.1.1, Nat.le_floor hn.2⟩
            · intro n _ _
              positivity
    rw [← Finset.sum_mul] at hstep1
    by_cases hU1 : U₀ < 1
    · have hfl : ⌊U₀⌋₊ = 0 := Nat.floor_eq_zero.mpr hU1
      rw [hfl] at hstep1
      simp only [show Finset.Icc 1 0 = ∅ from rfl, Finset.sum_empty, zero_mul] at hstep1
      exact hstep1.trans (by positivity)
    · push Not at hU1
      have htau := sum_tau_le U₀ hU1
      have hlogU : Real.log U₀ ≤ Real.log Y := Real.log_le_log hU₀pos hU₀_le
      calc ∑ n ∈ s.filter (fun n : ℕ => (n : ℝ) ≤ U₀),
            ((Nat.divisors n).card : ℝ) * min (A / (n : ℝ) ^ 2) B
          ≤ (∑ n ∈ Finset.Icc 1 ⌊U₀⌋₊, ((Nat.divisors n).card : ℝ)) * B := hstep1
        _ ≤ (U₀ * (1 + Real.log U₀)) * B := by gcongr
        _ = (B * U₀) * (1 + Real.log U₀) := by ring
        _ = Y ^ (1 / 2 : ℝ) * (1 + Real.log U₀) := by rw [hBU₀]
        _ ≤ Y ^ (1 / 2 : ℝ) * (2 * Real.log Y) := by
            gcongr; linarith
        _ = 2 * Y ^ (1 / 2 : ℝ) * Real.log Y := by ring
  -- Bound Part 2: n > U₀
  have hpart2 : ∑ n ∈ s.filter (fun n : ℕ => ¬ (n : ℝ) ≤ U₀),
      ((Nat.divisors n).card : ℝ) * min (A / (n : ℝ) ^ 2) B ≤
      8 * Y ^ (1 / 2 : ℝ) * Real.log Y := by
    let s₂ : Finset ℕ := s.filter (fun n : ℕ => ¬ (n : ℝ) ≤ U₀)
    have hstep1 : ∑ n ∈ s₂, ((Nat.divisors n).card : ℝ) * min (A / (n : ℝ) ^ 2) B ≤
        A * ∑ n ∈ s₂, ((Nat.divisors n).card : ℝ) / (n : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro n _
      calc ((Nat.divisors n).card : ℝ) * min (A / (n : ℝ) ^ 2) B
          ≤ ((Nat.divisors n).card : ℝ) * (A / (n : ℝ) ^ 2) := by
            gcongr; exact min_le_left _ _
        _ = A * (((Nat.divisors n).card : ℝ) / (n : ℝ) ^ 2) := by ring
    by_cases hU1 : U₀ < 1
    · have hA_lt : A ≤ Y ^ (1 / 2 : ℝ) := by
        have h : A = U₀ * Y ^ (1 / 2 : ℝ) := by simp only [U₀]; field_simp
        rw [h]
        nlinarith [Real.rpow_pos_of_pos hYpos (1 / 2 : ℝ)]
      have htsum : ∑ n ∈ s₂, ((Nat.divisors n).card : ℝ) / (n : ℝ) ^ 2 ≤
          Real.pi ^ 4 / 36 := by
        rw [← sum_tau_div_sq_tail.1.2]
        exact sum_tau_div_sq_tail.1.1.sum_le_tsum s₂ (fun d _ => by positivity)
      have hpi4 : Real.pi ^ 4 / 36 ≤ 3 := by
        have hpi : Real.pi < 3.15 := Real.pi_lt_d2
        have hpi0 : 0 ≤ Real.pi := Real.pi_pos.le
        have h4 : Real.pi ^ 4 ≤ (3.15 : ℝ) ^ 4 := by gcongr
        norm_num at h4
        linarith
      calc ∑ n ∈ s₂, ((Nat.divisors n).card : ℝ) * min (A / (n : ℝ) ^ 2) B
          ≤ A * ∑ n ∈ s₂, ((Nat.divisors n).card : ℝ) / (n : ℝ) ^ 2 := hstep1
        _ ≤ A * 3 := by gcongr; linarith
        _ ≤ Y ^ (1 / 2 : ℝ) * 3 := by gcongr
        _ ≤ 8 * Y ^ (1 / 2 : ℝ) * Real.log Y := by
            nlinarith [Real.rpow_pos_of_pos hYpos (1 / 2 : ℝ)]
    · push Not at hU1
      have htail := sum_tau_div_sq_tail.2 U₀ hU1
      have hsum_eq : ∑ n ∈ s₂, ((Nat.divisors n).card : ℝ) / (n : ℝ) ^ 2 =
          ∑ n ∈ s₂, if U₀ < (n : ℝ) then ((Nat.divisors n).card : ℝ) / (n : ℝ) ^ 2 else 0 := by
        apply Finset.sum_congr rfl
        intro n hn
        have hgt : U₀ < (n : ℝ) := lt_of_not_ge (Finset.mem_filter.mp hn).2
        simp [hgt]
      have htsum : ∑ n ∈ s₂, ((Nat.divisors n).card : ℝ) / (n : ℝ) ^ 2 ≤
          (6 + 2 * Real.log U₀) / U₀ := by
        rw [hsum_eq]
        refine (htail.1.sum_le_tsum s₂ fun d _ => ?_).trans htail.2
        split_ifs <;> positivity
      have hlogU : Real.log U₀ ≤ Real.log Y := Real.log_le_log hU₀pos hU₀_le
      calc ∑ n ∈ s₂, ((Nat.divisors n).card : ℝ) * min (A / (n : ℝ) ^ 2) B
          ≤ A * ∑ n ∈ s₂, ((Nat.divisors n).card : ℝ) / (n : ℝ) ^ 2 := hstep1
        _ ≤ A * ((6 + 2 * Real.log U₀) / U₀) := by gcongr
        _ = (A / U₀) * (6 + 2 * Real.log U₀) := by ring
        _ = Y ^ (1 / 2 : ℝ) * (6 + 2 * Real.log U₀) := by rw [hAU₀]
        _ ≤ Y ^ (1 / 2 : ℝ) * (8 * Real.log Y) := by
            gcongr; linarith
        _ = 8 * Y ^ (1 / 2 : ℝ) * Real.log Y := by ring
  -- Bound Part 3: +1 term
  have hpart3 : ∑ n ∈ s, ((Nat.divisors n).card : ℝ) ≤
      4 * ((a₀ : ℝ) ^ (3 / 2 : ℝ) * Real.log Y / Y ^ (5 / 16 : ℝ)) * (g : ℝ)⁻¹ := by
    have htarget : 2 * Tmax * Real.log Y =
        4 * ((a₀ : ℝ) ^ (3 / 2 : ℝ) * Real.log Y / Y ^ (5 / 16 : ℝ)) * (g : ℝ)⁻¹ := by
      simp only [Tmax]; field_simp; ring
    rw [← htarget]
    by_cases hT1 : Tmax < 1
    · have hfl : ⌊Tmax⌋₊ = 0 := Nat.floor_eq_zero.mpr hT1
      simp only [s, hfl, show Finset.Icc 1 0 = ∅ from rfl, Finset.sum_empty]
      positivity
    · push Not at hT1
      have hlogT : Real.log Tmax ≤ Real.log Y := Real.log_le_log hTmax_pos hTmax_le
      calc ∑ n ∈ s, ((Nat.divisors n).card : ℝ)
          ≤ Tmax * (1 + Real.log Tmax) := sum_tau_le Tmax hT1
        _ ≤ Tmax * (2 * Real.log Y) := by gcongr; linarith
        _ = 2 * Tmax * Real.log Y := by ring
  rw [hsplit]
  linarith

private lemma double_sum_bound (Y T : ℝ) (hY : 16 ≤ Y) (hT : 4 ≤ T)
    (hZ2 : 2 ≤ Y ^ (1 / 2 : ℝ) / (2 * T ^ (1 / 2 : ℝ))) :
    let Z : ℝ := Y ^ (1 / 2 : ℝ) / (2 * T ^ (1 / 2 : ℝ))
    ∑ a₀ ∈ Finset.Icc 2 ⌊Z⌋₊, ∑ g ∈ (2 * a₀).divisors,
      (40 * Y ^ (1 / 2 : ℝ) * Real.log Y +
        16 * ((a₀ : ℝ) ^ (3 / 2 : ℝ) * Real.log Y / Y ^ (5 / 16 : ℝ)) * (g : ℝ)⁻¹) ≤
      80 * (Y * (Real.log Y) ^ 2 / T ^ (1 / 2 : ℝ)) +
        96 * (Y ^ (15 / 16 : ℝ) * Real.log Y) := by
  intro Z
  have hYpos : 0 < Y := by linarith
  have hTpos : 0 < T := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hlogY : 1 ≤ Real.log Y := one_le_log_of_ge_16 hY
  have hZpos : 0 < Z := by positivity
  have hThalf_ge : 2 ≤ T ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    calc (2 : ℝ) = Real.sqrt 4 := by norm_num
      _ ≤ Real.sqrt T := Real.sqrt_le_sqrt hT
  have hZ_le_sqrt : Z ≤ Y ^ (1 / 2 : ℝ) := by
    simp only [Z]
    have h4 : (1 : ℝ) ≤ 2 * T ^ (1 / 2 : ℝ) := by linarith
    exact div_le_self (by positivity) h4
  have hZ_le_Y : Z ≤ Y := by
    calc Z ≤ Y ^ (1 / 2 : ℝ) := hZ_le_sqrt
      _ ≤ Y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
      _ = Y := Real.rpow_one Y
  simp_rw [Finset.sum_add_distrib]
  have hfirst : ∑ a₀ ∈ Finset.Icc 2 ⌊Z⌋₊, ∑ g ∈ (2 * a₀).divisors,
      (40 * Y ^ (1 / 2 : ℝ) * Real.log Y) ≤
      80 * (Y * (Real.log Y) ^ 2 / T ^ (1 / 2 : ℝ)) := by
    have hsum_tau : ∑ a₀ ∈ Finset.Icc 2 ⌊Z⌋₊, ((2 * a₀).divisors.card : ℝ) ≤
        4 * Z * Real.log Y := by
      have h1 : ∑ a₀ ∈ Finset.Icc 2 ⌊Z⌋₊, ((2 * a₀).divisors.card : ℝ) ≤
          2 * ∑ a₀ ∈ Finset.Icc 1 ⌊Z⌋₊, (a₀.divisors.card : ℝ) := by
        calc ∑ a₀ ∈ Finset.Icc 2 ⌊Z⌋₊, ((2 * a₀).divisors.card : ℝ)
            ≤ ∑ a₀ ∈ Finset.Icc 2 ⌊Z⌋₊, (2 * (a₀.divisors.card : ℝ)) := by
              apply Finset.sum_le_sum; intro a₀ _
              have h := Nat.cast_le (α := ℝ).mpr (divisors_two_mul_card_le a₀)
              push_cast at h
              exact h
          _ = 2 * ∑ a₀ ∈ Finset.Icc 2 ⌊Z⌋₊, (a₀.divisors.card : ℝ) := by
              rw [← Finset.mul_sum]
          _ ≤ 2 * ∑ a₀ ∈ Finset.Icc 1 ⌊Z⌋₊, (a₀.divisors.card : ℝ) := by
              gcongr; norm_num
      have hlogZ : Real.log Z ≤ Real.log Y := Real.log_le_log hZpos hZ_le_Y
      calc ∑ a₀ ∈ Finset.Icc 2 ⌊Z⌋₊, ((2 * a₀).divisors.card : ℝ)
          ≤ 2 * ∑ a₀ ∈ Finset.Icc 1 ⌊Z⌋₊, (a₀.divisors.card : ℝ) := h1
        _ ≤ 2 * (Z * (1 + Real.log Z)) := by gcongr; exact sum_tau_le Z (by linarith)
        _ ≤ 2 * (Z * (2 * Real.log Y)) := by gcongr; linarith
        _ = 4 * Z * Real.log Y := by ring
    have hconst : ∑ a₀ ∈ Finset.Icc 2 ⌊Z⌋₊, ∑ g ∈ (2 * a₀).divisors,
        (40 * Y ^ (1 / 2 : ℝ) * Real.log Y) =
        (40 * Y ^ (1 / 2 : ℝ) * Real.log Y) *
          ∑ a₀ ∈ Finset.Icc 2 ⌊Z⌋₊, ((2 * a₀).divisors.card : ℝ) := by
      simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]
      ring
    have hYhalf_sq : Y ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ) = Y := by
      rw [← Real.rpow_add hYpos]; norm_num
    calc ∑ a₀ ∈ Finset.Icc 2 ⌊Z⌋₊, ∑ g ∈ (2 * a₀).divisors,
            (40 * Y ^ (1 / 2 : ℝ) * Real.log Y)
        = (40 * Y ^ (1 / 2 : ℝ) * Real.log Y) *
            ∑ a₀ ∈ Finset.Icc 2 ⌊Z⌋₊, ((2 * a₀).divisors.card : ℝ) := hconst
      _ ≤ (40 * Y ^ (1 / 2 : ℝ) * Real.log Y) * (4 * Z * Real.log Y) := by gcongr
      _ = 80 * ((Y ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ)) * (Real.log Y) ^ 2 / T ^ (1 / 2 : ℝ)) := by
          simp only [Z]
          have : (0 : ℝ) < T ^ (1 / 2 : ℝ) := by positivity
          field_simp
          ring
      _ = 80 * (Y * (Real.log Y) ^ 2 / T ^ (1 / 2 : ℝ)) := by rw [hYhalf_sq]
  have hsecond : ∑ a₀ ∈ Finset.Icc 2 ⌊Z⌋₊, ∑ g ∈ (2 * a₀).divisors,
      16 * ((a₀ : ℝ) ^ (3 / 2 : ℝ) * Real.log Y / Y ^ (5 / 16 : ℝ)) * (g : ℝ)⁻¹ ≤
      96 * (Y ^ (15 / 16 : ℝ) * Real.log Y) := by
    have hle1 : ∑ a₀ ∈ Finset.Icc 2 ⌊Z⌋₊, ∑ g ∈ (2 * a₀).divisors,
        16 * ((a₀ : ℝ) ^ (3 / 2 : ℝ) * Real.log Y / Y ^ (5 / 16 : ℝ)) * (g : ℝ)⁻¹ ≤
        (16 * (Z ^ (3 / 2 : ℝ) * Real.log Y / Y ^ (5 / 16 : ℝ))) *
          ∑ a₀ ∈ Finset.Icc 2 ⌊Z⌋₊, ∑ g ∈ (2 * a₀).divisors, (g : ℝ)⁻¹ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro a₀ ha₀
      rw [Finset.mul_sum]
      rw [Finset.mem_Icc] at ha₀
      have ha₀_le_Z : (a₀ : ℝ) ≤ Z := (Nat.le_floor_iff hZpos.le).mp ha₀.2
      have hpow : (a₀ : ℝ) ^ (3 / 2 : ℝ) ≤ Z ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg a₀) ha₀_le_Z (by norm_num)
      apply Finset.sum_le_sum; intro g _
      gcongr
    have hZpow : Z ^ (3 / 2 : ℝ) * Z / Y ^ (5 / 16 : ℝ) ≤ Y ^ (15 / 16 : ℝ) := by
      have h1 : Z ^ (3 / 2 : ℝ) * Z = Z ^ (5 / 2 : ℝ) := by
        rw [← Real.rpow_add_one hZpos.ne']; norm_num
      have h2 : Z ^ (5 / 2 : ℝ) ≤ Y ^ (5 / 4 : ℝ) := by
        calc Z ^ (5 / 2 : ℝ)
            ≤ (Y ^ (1 / 2 : ℝ)) ^ (5 / 2 : ℝ) :=
              Real.rpow_le_rpow hZpos.le hZ_le_sqrt (by norm_num)
          _ = Y ^ (5 / 4 : ℝ) := by rw [← Real.rpow_mul hYpos.le]; norm_num
      calc Z ^ (3 / 2 : ℝ) * Z / Y ^ (5 / 16 : ℝ)
          = Z ^ (5 / 2 : ℝ) / Y ^ (5 / 16 : ℝ) := by rw [h1]
        _ ≤ Y ^ (5 / 4 : ℝ) / Y ^ (5 / 16 : ℝ) := by gcongr
        _ = Y ^ (15 / 16 : ℝ) := by rw [← Real.rpow_sub hYpos]; norm_num
    have hterm2_nn : 0 ≤ Y ^ (15 / 16 : ℝ) * Real.log Y := by positivity
    calc ∑ a₀ ∈ Finset.Icc 2 ⌊Z⌋₊, ∑ g ∈ (2 * a₀).divisors,
            16 * ((a₀ : ℝ) ^ (3 / 2 : ℝ) * Real.log Y / Y ^ (5 / 16 : ℝ)) * (g : ℝ)⁻¹
        ≤ (16 * (Z ^ (3 / 2 : ℝ) * Real.log Y / Y ^ (5 / 16 : ℝ))) *
            ∑ a₀ ∈ Finset.Icc 2 ⌊Z⌋₊, ∑ g ∈ (2 * a₀).divisors, (g : ℝ)⁻¹ := hle1
      _ ≤ (16 * (Z ^ (3 / 2 : ℝ) * Real.log Y / Y ^ (5 / 16 : ℝ))) * (4 * Z) := by
          gcongr
          exact sum_divisors_inv_le Z hZpos.le
      _ = 64 * (Z ^ (3 / 2 : ℝ) * Z / Y ^ (5 / 16 : ℝ)) * Real.log Y := by ring
      _ ≤ 64 * Y ^ (15 / 16 : ℝ) * Real.log Y := by gcongr
      _ ≤ 96 * (Y ^ (15 / 16 : ℝ) * Real.log Y) := by linarith
  exact add_le_add hfirst hsecond

private def w0PrimeSet (Y : ℝ) (a₀ g t₀' : ℕ) : Set ℤ :=
  {w₀' : ℤ |
    Nat.Coprime w₀'.natAbs t₀' ∧
    ((g : ℤ) * (t₀' : ℤ)) ^ 2 ∣ (4 * (a₀ : ℤ) ^ 3 - ((g : ℤ) * w₀') ^ 2) ∧
    0 < 4 * (a₀ : ℤ) ^ 3 - ((g : ℤ) * w₀') ^ 2 ∧
    4 * (a₀ : ℝ) ^ 3 - ((g : ℝ) * (w₀' : ℝ)) ^ 2 ≤ Y * ((g : ℝ) * (t₀' : ℝ)) ^ 2}

open Classical in
private def w0PrimeFinset (Y : ℝ) (a₀ g t₀' : ℕ) : Finset ℤ :=
  if h : (w0PrimeSet Y a₀ g t₀').Finite then h.toFinset else ∅

private lemma mem_w0PrimeFinset {Y : ℝ} {a₀ g t₀' : ℕ} {w₀' : ℤ}
    (hfin : (w0PrimeSet Y a₀ g t₀').Finite) (hw : w₀' ∈ w0PrimeSet Y a₀ g t₀') :
    w₀' ∈ w0PrimeFinset Y a₀ g t₀' := by
  rw [w0PrimeFinset, dif_pos hfin]
  exact hfin.mem_toFinset.mpr hw

private lemma card_w0PrimeFinset_le (Y : ℝ) (a₀ g t₀' : ℕ) :
    (w0PrimeFinset Y a₀ g t₀').card ≤ (w0PrimeSet Y a₀ g t₀').ncard := by
  unfold w0PrimeFinset
  split_ifs with hfin
  · rw [Set.ncard_eq_toFinset_card _ hfin]
  · simp

private def cuspidalBox (Y Z : ℝ) : Finset (ℕ × ℕ × ℕ × ℤ) :=
  (Finset.Icc 2 ⌊Z⌋₊).biUnion fun a₀ =>
    (2 * a₀).divisors.biUnion fun g =>
      (Finset.Icc 1 ⌊2 * (a₀ : ℝ) ^ (3 / 2 : ℝ) / ((g : ℝ) * Y ^ (5 / 16 : ℝ))⌋₊).biUnion
        fun t₀' => (w0PrimeFinset Y a₀ g t₀').image fun w₀' => (a₀, g, t₀', w₀')

private lemma cuspidalBox_card_le (Y T : ℝ) (hY : 16 ≤ Y) (hT : 4 ≤ T)
    (hZ2 : 2 ≤ Y ^ (1 / 2 : ℝ) / (2 * T ^ (1 / 2 : ℝ))) :
    ((cuspidalBox Y (Y ^ (1 / 2 : ℝ) / (2 * T ^ (1 / 2 : ℝ)))).card : ℝ) ≤
      80 * (Y * (Real.log Y) ^ 2 / T ^ (1 / 2 : ℝ)) +
        96 * (Y ^ (15 / 16 : ℝ) * Real.log Y) := by
  set Z : ℝ := Y ^ (1 / 2 : ℝ) / (2 * T ^ (1 / 2 : ℝ))
  let Tmax : ℕ → ℕ → ℝ := fun a₀ g =>
    2 * (a₀ : ℝ) ^ (3 / 2 : ℝ) / ((g : ℝ) * Y ^ (5 / 16 : ℝ))
  have hYpos : 0 < Y := by linarith
  have hZpos : 0 < Z := by linarith
  have hThalf_ge : 2 ≤ T ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    calc (2 : ℝ) = Real.sqrt 4 := by norm_num
      _ ≤ Real.sqrt T := Real.sqrt_le_sqrt hT
  have hZ_le_quarter : Z ≤ Y ^ (1 / 2 : ℝ) / 4 := by
    simp only [Z]
    have : (4 : ℝ) ≤ 2 * T ^ (1 / 2 : ℝ) := by linarith
    gcongr
  have hB_nat : (cuspidalBox Y Z).card ≤
      ∑ a₀ ∈ Finset.Icc 2 ⌊Z⌋₊, ∑ g ∈ (2 * a₀).divisors, ∑ t₀' ∈ Finset.Icc 1 ⌊Tmax a₀ g⌋₊,
        (w0PrimeSet Y a₀ g t₀').ncard := by
    unfold cuspidalBox
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun a₀ _ => ?_)
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun g _ => ?_)
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun t₀' _ => ?_)
    exact Finset.card_image_le.trans (card_w0PrimeFinset_le Y a₀ g t₀')
  have hB_cast : ((cuspidalBox Y Z).card : ℝ) ≤
      ∑ a₀ ∈ Finset.Icc 2 ⌊Z⌋₊, ∑ g ∈ (2 * a₀).divisors, ∑ t₀' ∈ Finset.Icc 1 ⌊Tmax a₀ g⌋₊,
        ((w0PrimeSet Y a₀ g t₀').ncard : ℝ) := by
    have h := Nat.cast_le (α := ℝ).mpr hB_nat
    simpa only [Nat.cast_sum] using h
  have hB_le : ((cuspidalBox Y Z).card : ℝ) ≤
      ∑ a₀ ∈ Finset.Icc 2 ⌊Z⌋₊, ∑ g ∈ (2 * a₀).divisors, ∑ t₀' ∈ Finset.Icc 1 ⌊Tmax a₀ g⌋₊,
        4 * ((Nat.divisors t₀').card : ℝ) *
          (min (2 * (a₀ : ℝ) ^ (3 / 2 : ℝ) / ((g : ℝ) * (t₀' : ℝ) ^ 2))
            ((g : ℝ) * Y / (2 * (a₀ : ℝ) ^ (3 / 2 : ℝ))) + 1) := by
    refine hB_cast.trans ?_
    apply Finset.sum_le_sum; intro a₀ ha₀
    rw [Finset.mem_Icc] at ha₀
    apply Finset.sum_le_sum; intro g hg
    rw [Nat.mem_divisors] at hg
    have hg1 : 1 ≤ g := Nat.pos_of_dvd_of_pos hg.1 (by omega)
    apply Finset.sum_le_sum; intro t₀' ht₀'
    rw [Finset.mem_Icc] at ht₀'
    have hw := (cuspidal_w0_prime_card_le Y a₀ g t₀' hYpos (by omega) hg1 ht₀'.1
      (w0PrimeSet Y a₀ g t₀') rfl).2
    have h2pow : (2 : ℝ) ^ t₀'.primeFactors.card ≤ ((Nat.divisors t₀').card : ℝ) := by
      have h := Nat.cast_le (α := ℝ).mpr (tau_le_const_rpow.2 t₀' ht₀'.1)
      push_cast at h
      exact h
    have hmin_nn : 0 ≤ min (2 * (a₀ : ℝ) ^ (3 / 2 : ℝ) / ((g : ℝ) * (t₀' : ℝ) ^ 2))
        ((g : ℝ) * Y / (2 * (a₀ : ℝ) ^ (3 / 2 : ℝ))) + 1 := by
      have : 0 ≤ min (2 * (a₀ : ℝ) ^ (3 / 2 : ℝ) / ((g : ℝ) * (t₀' : ℝ) ^ 2))
          ((g : ℝ) * Y / (2 * (a₀ : ℝ) ^ (3 / 2 : ℝ))) :=
        le_min (by positivity) (by positivity)
      linarith
    exact hw.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h2pow (by norm_num)) hmin_nn)
  have htriple_le :
      ∑ a₀ ∈ Finset.Icc 2 ⌊Z⌋₊, ∑ g ∈ (2 * a₀).divisors, ∑ t₀' ∈ Finset.Icc 1 ⌊Tmax a₀ g⌋₊,
        4 * ((Nat.divisors t₀').card : ℝ) *
          (min (2 * (a₀ : ℝ) ^ (3 / 2 : ℝ) / ((g : ℝ) * (t₀' : ℝ) ^ 2))
            ((g : ℝ) * Y / (2 * (a₀ : ℝ) ^ (3 / 2 : ℝ))) + 1) ≤
      ∑ a₀ ∈ Finset.Icc 2 ⌊Z⌋₊, ∑ g ∈ (2 * a₀).divisors,
        (40 * Y ^ (1 / 2 : ℝ) * Real.log Y +
          16 * ((a₀ : ℝ) ^ (3 / 2 : ℝ) * Real.log Y / Y ^ (5 / 16 : ℝ)) * (g : ℝ)⁻¹) := by
    apply Finset.sum_le_sum; intro a₀ ha₀
    rw [Finset.mem_Icc] at ha₀
    have ha₀_le_Z : (a₀ : ℝ) ≤ Z := (Nat.le_floor_iff hZpos.le).mp ha₀.2
    apply Finset.sum_le_sum; intro g hg
    rw [Nat.mem_divisors] at hg
    have hg1 : 1 ≤ g := Nat.pos_of_dvd_of_pos hg.1 (by omega)
    exact inner_sum_bound Y hY a₀ g (by omega) hg1 (ha₀_le_Z.trans hZ_le_quarter)
  exact hB_le.trans (htriple_le.trans (double_sum_bound Y T hY hT hZ2))

private structure CuspidalData (D : ℕ) (c : ClassGroup (quadInt D)) where
  a₀ : ℕ
  w₀ : ℤ
  t₀ : ℤ
  I : Ideal (quadInt D)
  β₀ : quadInt D
  ha₀ : 2 ≤ a₀
  hrep : RepresentsMaxClass D I c⁻¹
  him : (cmPointMax D c).im = Real.sqrt (D : ℝ) / (2 * (a₀ : ℝ))
  ht₀ : 1 ≤ t₀
  hβ : ((algebraMap (quadInt D) (quadField D) β₀ : quadField D) : ℂ) =
    ((w₀ : ℂ) + (t₀ : ℂ) * (Complex.I * (Real.sqrt (D : ℝ) : ℂ))) / 2
  hcube : I ^ 3 = Ideal.span {β₀}
  heq : w₀ ^ 2 + (D : ℤ) * t₀ ^ 2 = 4 * (a₀ : ℤ) ^ 3
  hgcd : Nat.gcd w₀.natAbs t₀.natAbs ∣ 2 * a₀

private def CuspidalData.tuple {D : ℕ} {c : ClassGroup (quadInt D)}
    (w : CuspidalData D c) : ℕ × ℕ × ℕ × ℤ :=
  let g := Nat.gcd w.w₀.natAbs w.t₀.natAbs
  (w.a₀, g, w.t₀.natAbs / g, w.w₀ / (g : ℤ))

private def getCuspidalData (D : ℕ) (hD : IsNegFundDisc D)
    (c : ClassGroup (quadInt D)) (hc3 : c ∈ cl3Subgroup D) (hc1 : c ≠ 1) :
    CuspidalData D c :=
  Classical.choice <| by
    obtain ⟨huniq, hprops⟩ := cuspidal_cube_generator_props.1 D hD c hc3 hc1
    obtain ⟨⟨a₀z, b₀, c₀⟩, hred, hrep⟩ := huniq.exists
    obtain ⟨_, _, ha₀z, him, w₀, t₀, β₀, ht₀, hβ, hcube, heq, hgcd⟩ :=
      hprops a₀z b₀ c₀ hred hrep
    have ha₀_cast : (a₀z.natAbs : ℤ) = a₀z := Int.natAbs_of_nonneg (by omega)
    have ha₀_rcast : (a₀z.natAbs : ℝ) = (a₀z : ℝ) := by
      simpa using congrArg (Int.cast (R := ℝ)) ha₀_cast
    exact ⟨{
      a₀ := a₀z.natAbs
      w₀ := w₀
      t₀ := t₀
      I := formMaxIdeal D a₀z b₀
      β₀ := β₀
      ha₀ := by omega
      hrep := hrep
      him := by rw [ha₀_rcast]; exact him
      ht₀ := ht₀
      hβ := hβ
      hcube := hcube
      heq := by rw [ha₀_cast]; exact heq
      hgcd := hgcd
    }⟩

private lemma cuspidalData_tuple_inj {D₁ D₂ : ℕ}
    (hD₁ : IsNegFundDisc D₁) (hD₂ : IsNegFundDisc D₂)
    {c₁ : ClassGroup (quadInt D₁)} {c₂ : ClassGroup (quadInt D₂)}
    (hc3₁ : c₁ ∈ cl3Subgroup D₁) (hc1₁ : c₁ ≠ 1)
    (hc3₂ : c₂ ∈ cl3Subgroup D₂) (hc1₂ : c₂ ≠ 1)
    (w₁ : CuspidalData D₁ c₁) (w₂ : CuspidalData D₂ c₂)
    (hfeq : w₁.tuple = w₂.tuple) :
    D₁ = D₂ ∧ HEq c₁ c₂ := by
  simp only [CuspidalData.tuple, Prod.mk.injEq] at hfeq
  obtain ⟨ha_eq, hg_eq, ht'_eq, hw'_eq⟩ := hfeq
  set g₁ := Nat.gcd w₁.w₀.natAbs w₁.t₀.natAbs
  set g₂ := Nat.gcd w₂.w₀.natAbs w₂.t₀.natAbs
  have hw_eq : w₁.w₀ = w₂.w₀ := by
    have h1 : (g₁ : ℤ) * (w₁.w₀ / (g₁ : ℤ)) = w₁.w₀ :=
      Int.mul_ediv_cancel' (Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _))
    have h2 : (g₂ : ℤ) * (w₂.w₀ / (g₂ : ℤ)) = w₂.w₀ :=
      Int.mul_ediv_cancel' (Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _))
    rw [← h1, ← h2, hw'_eq, hg_eq]
  have ht_eq : w₁.t₀ = w₂.t₀ := by
    have h1 : g₁ * (w₁.t₀.natAbs / g₁) = w₁.t₀.natAbs :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    have h2 : g₂ * (w₂.t₀.natAbs / g₂) = w₂.t₀.natAbs :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    have hnat : w₁.t₀.natAbs = w₂.t₀.natAbs := by rw [← h1, ← h2, ht'_eq, hg_eq]
    have h1' : (w₁.t₀.natAbs : ℤ) = w₁.t₀ := Int.natAbs_of_nonneg (by have := w₁.ht₀; omega)
    have h2' : (w₂.t₀.natAbs : ℤ) = w₂.t₀ := Int.natAbs_of_nonneg (by have := w₂.ht₀; omega)
    rw [← h1', ← h2', hnat]
  have htriple : ((w₁.a₀ : ℤ), w₁.w₀, w₁.t₀) = ((w₂.a₀ : ℤ), w₂.w₀, w₂.t₀) := by
    rw [ha_eq, hw_eq, ht_eq]
  exact cuspidal_cube_generator_props.2
    D₁ D₂ hD₁ hD₂ c₁ c₂ hc3₁ hc1₁ hc3₂ hc1₂
    w₁.I w₂.I (w₁.a₀ : ℤ) w₁.w₀ w₁.t₀ w₁.β₀ (w₂.a₀ : ℤ) w₂.w₀ w₂.t₀ w₂.β₀
    w₁.hrep w₁.ht₀ w₁.hβ w₁.hcube w₁.heq
    w₂.hrep w₂.ht₀ w₂.hβ w₂.hcube w₂.heq htriple

private lemma cuspidalData_tuple_mem {Y T : ℝ} (hYpos : 0 < Y) (hTpos : 0 < T)
    {D : ℕ} (hD1 : 1 ≤ D) (hDYr : (D : ℝ) ≤ Y) (hD58 : Y ^ (5 / 8 : ℝ) < (D : ℝ))
    {c : ClassGroup (quadInt D)} (him : T ^ (1 / 2 : ℝ) < (cmPointMax D c).im)
    (w : CuspidalData D c) :
    w.tuple ∈ cuspidalBox Y (Y ^ (1 / 2 : ℝ) / (2 * T ^ (1 / 2 : ℝ))) := by
  let Z : ℝ := Y ^ (1 / 2 : ℝ) / (2 * T ^ (1 / 2 : ℝ))
  let g : ℕ := Nat.gcd w.w₀.natAbs w.t₀.natAbs
  let t₀' : ℕ := w.t₀.natAbs / g
  let w₀' : ℤ := w.w₀ / (g : ℤ)
  let Tmax : ℝ := 2 * (w.a₀ : ℝ) ^ (3 / 2 : ℝ) / ((g : ℝ) * Y ^ (5 / 16 : ℝ))
  have ht₀_nat : (w.t₀.natAbs : ℤ) = w.t₀ := Int.natAbs_of_nonneg (by have := w.ht₀; omega)
  have ht₀_pos : 0 < w.t₀.natAbs := by have := w.ht₀; omega
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ ht₀_pos
  have hg_dvd_w : (g : ℤ) ∣ w.w₀ := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hw_eq : (g : ℤ) * w₀' = w.w₀ := Int.mul_ediv_cancel' hg_dvd_w
  have ht_nat_eq : g * t₀' = w.t₀.natAbs := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have ht_eq : (g : ℤ) * (t₀' : ℤ) = w.t₀ := by
    have : ((g * t₀' : ℕ) : ℤ) = w.t₀ := by rw [ht_nat_eq, ht₀_nat]
    push_cast at this
    exact this
  have ht₀'_pos : 1 ≤ t₀' :=
    Nat.div_pos (Nat.le_of_dvd ht₀_pos (Nat.gcd_dvd_right _ _)) hg_pos
  have hw_nat_eq : g * w₀'.natAbs = w.w₀.natAbs := by
    have h := congrArg Int.natAbs hw_eq
    rw [Int.natAbs_mul, Int.natAbs_natCast] at h
    exact h
  have hcop : Nat.Coprime w₀'.natAbs t₀' := by
    have h1 : w₀'.natAbs = w.w₀.natAbs / g := by
      rw [← hw_nat_eq, Nat.mul_div_cancel_left _ hg_pos]
    rw [h1]
    exact Nat.coprime_div_gcd_div_gcd hg_pos
  have ha₀_le_Z : (w.a₀ : ℝ) ≤ Z := by
    have ha₀_pos : (0 : ℝ) < (w.a₀ : ℝ) := by have := w.ha₀; positivity
    rw [w.him, lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (w.a₀ : ℝ))] at him
    have hsqrt : Real.sqrt (D : ℝ) ≤ Y ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_sqrt hDYr
    simp only [Z]
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * T ^ (1 / 2 : ℝ))]
    linarith
  have ha₀_mem : w.a₀ ∈ Finset.Icc 2 ⌊Z⌋₊ :=
    Finset.mem_Icc.mpr ⟨w.ha₀, Nat.le_floor ha₀_le_Z⟩
  have hg_mem : g ∈ (2 * w.a₀).divisors :=
    Nat.mem_divisors.mpr ⟨w.hgcd, by have := w.ha₀; omega⟩
  have heq_r : (w.w₀ : ℝ) ^ 2 + (D : ℝ) * ((g : ℝ) * (t₀' : ℝ)) ^ 2 =
      4 * (w.a₀ : ℝ) ^ 3 := by
    have h := congrArg (Int.cast (R := ℝ)) w.heq
    rw [← ht_eq] at h
    push_cast at h
    exact h
  have ht₀'_le : (t₀' : ℝ) ≤ Tmax := by
    have hsq_a : ((w.a₀ : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (w.a₀ : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast ((w.a₀ : ℝ) ^ (3 / 2 : ℝ)) 2,
        ← Real.rpow_mul (Nat.cast_nonneg w.a₀),
        show (3 / 2 : ℝ) * (2 : ℕ) = (3 : ℕ) by norm_num,
        Real.rpow_natCast]
    have hsq_Y : (Y ^ (5 / 16 : ℝ)) ^ 2 = Y ^ (5 / 8 : ℝ) := by
      rw [← Real.rpow_natCast (Y ^ (5 / 16 : ℝ)) 2, ← Real.rpow_mul hYpos.le]
      norm_num
    have hTmax_sq : Tmax ^ 2 =
        4 * (w.a₀ : ℝ) ^ 3 / ((g : ℝ) ^ 2 * Y ^ (5 / 8 : ℝ)) := by
      simp only [Tmax]
      rw [div_pow, mul_pow, mul_pow, hsq_a, hsq_Y]
      norm_num
    have hbound : Y ^ (5 / 8 : ℝ) * ((g : ℝ) * (t₀' : ℝ)) ^ 2 ≤ 4 * (w.a₀ : ℝ) ^ 3 := by
      have h1 : (D : ℝ) * ((g : ℝ) * (t₀' : ℝ)) ^ 2 ≤ 4 * (w.a₀ : ℝ) ^ 3 := by
        nlinarith [sq_nonneg (w.w₀ : ℝ)]
      have h2 : Y ^ (5 / 8 : ℝ) * ((g : ℝ) * (t₀' : ℝ)) ^ 2 ≤
          (D : ℝ) * ((g : ℝ) * (t₀' : ℝ)) ^ 2 := by
        gcongr
      linarith
    have hsq : (t₀' : ℝ) ^ 2 ≤ Tmax ^ 2 := by
      rw [hTmax_sq, le_div_iff₀ (by positivity)]
      calc (t₀' : ℝ) ^ 2 * ((g : ℝ) ^ 2 * Y ^ (5 / 8 : ℝ))
          = Y ^ (5 / 8 : ℝ) * ((g : ℝ) * (t₀' : ℝ)) ^ 2 := by ring
        _ ≤ 4 * (w.a₀ : ℝ) ^ 3 := hbound
    have hTmax_nn : 0 ≤ Tmax := by positivity
    have ht_nn : (0 : ℝ) ≤ (t₀' : ℝ) := by positivity
    nlinarith
  have ht₀'_mem : t₀' ∈ Finset.Icc 1 ⌊Tmax⌋₊ :=
    Finset.mem_Icc.mpr ⟨ht₀'_pos, Nat.le_floor ht₀'_le⟩
  have hw₀'_mem : w₀' ∈ w0PrimeSet Y w.a₀ g t₀' := by
    refine ⟨hcop, ?_, ?_, ?_⟩
    · have hdiff : 4 * (w.a₀ : ℤ) ^ 3 - ((g : ℤ) * w₀') ^ 2 =
          ((g : ℤ) * (t₀' : ℤ)) ^ 2 * (D : ℤ) := by
        rw [hw_eq, ht_eq]
        linarith [w.heq]
      exact ⟨(D : ℤ), hdiff⟩
    · have hdiff : 4 * (w.a₀ : ℤ) ^ 3 - ((g : ℤ) * w₀') ^ 2 =
          (D : ℤ) * ((g : ℤ) * (t₀' : ℤ)) ^ 2 := by
        rw [hw_eq, ht_eq]
        linarith [w.heq]
      rw [hdiff]
      positivity
    · have hwr : (g : ℝ) * (w₀' : ℝ) = (w.w₀ : ℝ) := by
        have h := congrArg (Int.cast (R := ℝ)) hw_eq
        push_cast at h
        exact h
      have hdiff : 4 * (w.a₀ : ℝ) ^ 3 - ((g : ℝ) * (w₀' : ℝ)) ^ 2 =
          (D : ℝ) * ((g : ℝ) * (t₀' : ℝ)) ^ 2 := by
        rw [hwr]
        linarith
      rw [hdiff]
      gcongr
  have hfin : (w0PrimeSet Y w.a₀ g t₀').Finite :=
    (cuspidal_w0_prime_card_le Y w.a₀ g t₀' hYpos (by have := w.ha₀; omega) hg_pos ht₀'_pos
      (w0PrimeSet Y w.a₀ g t₀') rfl).1
  simp only [cuspidalBox, Finset.mem_biUnion, Finset.mem_image, CuspidalData.tuple]
  exact ⟨w.a₀, ha₀_mem, g, hg_mem, t₀', ht₀'_mem, w₀', mem_w0PrimeFinset hfin hw₀'_mem, rfl⟩

theorem cuspidal_three_torsion_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ Y T : ℝ, 16 ≤ Y → 4 ≤ T →
      ∑ d ∈ FMinus Y,
        (Nat.card {c : ClassGroup (quadInt d.natAbs) //
          c ∈ cl3Subgroup d.natAbs ∧ c ≠ 1 ∧
          T ^ (1 / 2 : ℝ) < (cmPointMax d.natAbs c).im} : ℝ) ≤
        C * (Y * (Real.log Y) ^ 2 / T ^ (1 / 2 : ℝ) + Y ^ (15 / 16 : ℝ) * Real.log Y) := by
  refine ⟨97, by norm_num, ?_⟩
  intro Y T hY hT
  have hYpos : 0 < Y := by linarith
  have hTpos : 0 < T := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hlogY : 1 ≤ Real.log Y := one_le_log_of_ge_16 hY
  have hY58_le : Y ^ (5 / 8 : ℝ) ≤ Y := by
    calc Y ^ (5 / 8 : ℝ) ≤ Y ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
      _ = Y := Real.rpow_one Y
  have hsub : FMinus (Y ^ (5 / 8 : ℝ)) ⊆ FMinus Y := FMinus_mono hY58_le
  let P : ℤ → Type _ := fun d =>
    {c : ClassGroup (quadInt d.natAbs) //
      c ∈ cl3Subgroup d.natAbs ∧ c ≠ 1 ∧
      T ^ (1 / 2 : ℝ) < (cmPointMax d.natAbs c).im}
  rw [← Finset.sum_sdiff hsub]
  -- Part A: D ≤ Y ^ (5 / 8)
  have hsmall : ∑ d ∈ FMinus (Y ^ (5 / 8 : ℝ)), (Nat.card (P d) : ℝ) ≤
      Y ^ (15 / 16 : ℝ) * Real.log Y := by
    have hcard_le : ∑ d ∈ FMinus (Y ^ (5 / 8 : ℝ)), (Nat.card (P d) : ℝ) ≤
        ∑ d ∈ FMinus (Y ^ (5 / 8 : ℝ)), (Nat.card (cl3Subgroup d.natAbs) : ℝ) := by
      apply Finset.sum_le_sum
      intro d _
      exact_mod_cast Nat.card_le_card_of_injective
        (fun x : P d => (⟨x.1, x.2.1⟩ : cl3Subgroup d.natAbs))
        (fun x y hxy => Subtype.ext (Subtype.mk.inj hxy))
    calc ∑ d ∈ FMinus (Y ^ (5 / 8 : ℝ)), (Nat.card (P d) : ℝ)
        ≤ ∑ d ∈ FMinus (Y ^ (5 / 8 : ℝ)), (Nat.card (cl3Subgroup d.natAbs) : ℝ) := hcard_le
      _ ≤ Y ^ (15 / 16 : ℝ) := sum_classNumber_le.2 Y hY
      _ ≤ Y ^ (15 / 16 : ℝ) * Real.log Y :=
          le_mul_of_one_le_right (by positivity) hlogY
  -- Part B: Y ^ (5 / 8) < D ≤ Y
  let S_large := FMinus Y \ FMinus (Y ^ (5 / 8 : ℝ))
  let Z : ℝ := Y ^ (1 / 2 : ℝ) / (2 * T ^ (1 / 2 : ℝ))
  have hmem_large : ∀ d ∈ S_large,
      IsNegFundDisc d.natAbs ∧ 1 ≤ d.natAbs ∧ (d.natAbs : ℝ) ≤ Y ∧
      Y ^ (5 / 8 : ℝ) < (d.natAbs : ℝ) ∧ d = -(d.natAbs : ℤ) := by
    intro d hd
    rw [Finset.mem_sdiff, mem_FMinus_iff, mem_FMinus_iff] at hd
    obtain ⟨⟨D, hD1, hDY, hDf, rfl⟩, hnot⟩ := hd
    have hnat : (-(D : ℤ)).natAbs = D := by simp
    rw [hnat]
    have hDYr : (D : ℝ) ≤ Y := (Nat.le_floor_iff hYpos.le).mp hDY
    have hD58 : Y ^ (5 / 8 : ℝ) < (D : ℝ) := by
      by_contra hle
      push Not at hle
      exact hnot ⟨D, hD1, Nat.le_floor hle, hDf, rfl⟩
    exact ⟨hDf, hD1, hDYr, hD58, rfl⟩
  have hterm1_nonneg : 0 ≤ Y * (Real.log Y) ^ 2 / T ^ (1 / 2 : ℝ) := by positivity
  have hterm2_nonneg : 0 ≤ Y ^ (15 / 16 : ℝ) * Real.log Y := by positivity
  by_cases hZ2 : Z < 2
  · have hzero : ∑ d ∈ S_large, (Nat.card (P d) : ℝ) = 0 := by
      apply Finset.sum_eq_zero
      intro d hd
      obtain ⟨hDf, _, hDYr, _, _⟩ := hmem_large d hd
      have hempty : P d → False := fun ⟨c, hc3, hc1, him⟩ => by
        let w := getCuspidalData d.natAbs hDf c hc3 hc1
        have ha₀_pos : (0 : ℝ) < (w.a₀ : ℝ) := by have := w.ha₀; positivity
        rw [w.him, lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (w.a₀ : ℝ))] at him
        have hsqrt : Real.sqrt (d.natAbs : ℝ) ≤ Y ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow]
          exact Real.sqrt_le_sqrt hDYr
        have hlt : (w.a₀ : ℝ) < Z := by
          simp only [Z]
          rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * T ^ (1 / 2 : ℝ))]
          linarith
        have h2 : (2 : ℝ) ≤ (w.a₀ : ℝ) := by exact_mod_cast w.ha₀
        linarith
      have hcard0 : Nat.card (P d) = 0 :=
        (@Nat.card_eq_fintype_card (P d) ⟨∅, fun x => (hempty x).elim⟩).trans rfl
      simp [hcard0]
    rw [hzero, zero_add]
    linarith
  push Not at hZ2
  let Φ : (Σ d : S_large, P d.1) → ℕ × ℕ × ℕ × ℤ := fun x =>
    (getCuspidalData x.1.1.natAbs (hmem_large x.1.1 x.1.2).1 x.2.1 x.2.2.1 x.2.2.2.1).tuple
  have hΦ_mem : ∀ x : (Σ d : S_large, P d.1), Φ x ∈ cuspidalBox Y Z := by
    rintro ⟨⟨d, hd⟩, ⟨c, hc3, hc1, him⟩⟩
    obtain ⟨_, hD1, hDYr, hD58, _⟩ := hmem_large d hd
    exact cuspidalData_tuple_mem hYpos hTpos hD1 hDYr hD58 him
      (getCuspidalData d.natAbs (hmem_large d hd).1 c hc3 hc1)
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨⟨d₁, hd₁⟩, ⟨c₁, hc3₁, hc1₁, him₁⟩⟩ ⟨⟨d₂, hd₂⟩, ⟨c₂, hc3₂, hc1₂, him₂⟩⟩ hfeq
    obtain ⟨hDf₁, _, _, _, hd1_eq⟩ := hmem_large d₁ hd₁
    obtain ⟨hDf₂, _, _, _, hd2_eq⟩ := hmem_large d₂ hd₂
    obtain ⟨hDeq, hceq⟩ := cuspidalData_tuple_inj hDf₁ hDf₂ hc3₁ hc1₁ hc3₂ hc1₂
      (getCuspidalData d₁.natAbs (hmem_large d₁ hd₁).1 c₁ hc3₁ hc1₁)
      (getCuspidalData d₂.natAbs (hmem_large d₂ hd₂).1 c₂ hc3₂ hc1₂) hfeq
    have hdeq : d₁ = d₂ := by rw [hd1_eq, hd2_eq, hDeq]
    subst hdeq
    have hc : c₁ = c₂ := eq_of_heq hceq
    subst hc
    rfl
  have hsum_le_B : ∑ d ∈ S_large, (Nat.card (P d) : ℝ) ≤ ((cuspidalBox Y Z).card : ℝ) := by
    have : ∀ d : ℤ, Fintype (P d) := fun d => Fintype.ofFinite (P d)
    have hnat : ∑ d ∈ S_large, Nat.card (P d) ≤ (cuspidalBox Y Z).card := by
      calc ∑ d ∈ S_large, Nat.card (P d)
          = ∑ d : S_large, Nat.card (P d.1) := (Finset.sum_coe_sort S_large _).symm
        _ = ∑ d : S_large, Fintype.card (P d.1) := by
            apply Finset.sum_congr rfl; intro d _; exact Nat.card_eq_fintype_card
        _ = Fintype.card (Σ d : S_large, P d.1) := Fintype.card_sigma.symm
        _ ≤ Fintype.card (cuspidalBox Y Z) :=
            Fintype.card_le_of_injective (fun x => (⟨Φ x, hΦ_mem x⟩ : cuspidalBox Y Z))
              (fun x y hxy => hΦ_inj (Subtype.mk.inj hxy))
        _ = (cuspidalBox Y Z).card := Fintype.card_coe (cuspidalBox Y Z)
    calc ∑ d ∈ S_large, (Nat.card (P d) : ℝ)
        = ((∑ d ∈ S_large, Nat.card (P d) : ℕ) : ℝ) := (Nat.cast_sum _ _).symm
      _ ≤ ((cuspidalBox Y Z).card : ℝ) := Nat.cast_le.mpr hnat
  have hlarge := hsum_le_B.trans (cuspidalBox_card_le Y T hY hT hZ2)
  linarith

end Cl3DhN2Lattice
end
