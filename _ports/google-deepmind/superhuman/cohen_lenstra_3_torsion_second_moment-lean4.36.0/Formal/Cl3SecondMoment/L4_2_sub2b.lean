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
import Formal.Cl3SecondMoment.D_arith_funcs
import Formal.Cl3SecondMoment.D_m1_zero_quartic
import Formal.Cl3SecondMoment.L1_divisor_bound
import Formal.Cl3SecondMoment.L1_mult_ineq
import Formal.Cl3SecondMoment.L1_harmonic_and_power_sums
import Formal.Cl3SecondMoment.L1_rankin_smooth
import Formal.Cl3SecondMoment.L2_5_3
import Formal.Cl3SecondMoment.L4_2_step1
import Formal.Cl3SecondMoment.L4_2_recovery_lat
import Formal.Cl3SecondMoment.L4_2_mink_Fk
import Formal.Cl3SecondMoment.L4_2_content
import Formal.Cl3SecondMoment.L4_2_disc
import Formal.Cl3SecondMoment.D_cl_torsion
import Formal.Cl3SecondMoment.D_ideal_prim_conj
import Formal.Cl3SecondMoment.D_imag_quad
import Formal.Cl3SecondMoment.D_lattice_geom
import Formal.Cl3SecondMoment.D_minkowski_red_ideal
import Formal.Cl3SecondMoment.D_neg_fund_disc
import Formal.Cl3SecondMoment.D_poly_content
import Formal.Cl3SecondMoment.D_quartic_inv
import Formal.Cl3SecondMoment.D_rank2_datum
import Formal.Cl3SecondMoment.D_rank2_pair

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private def d1Of (d' h : ℕ) : ℕ := d' / h

private def ghOf (d' h : ℕ) : ℕ := Nat.gcd h (d1Of d' h)

private def h1Of (d' h : ℕ) : ℕ := h / ghOf d' h

private def d2Of (d' h : ℕ) : ℕ := d1Of d' h / ghOf d' h

private def H0Of (d' h : ℕ) : ℕ := d' ^ 2 / h

private def sub2bSet (B : ℝ) : Set M1ZeroTuple :=
  {t : M1ZeroTuple |
    IsM1ZeroPart2 B t ∧ B ^ ((8 : ℝ) / 10) < (t.g : ℝ) ∧ (t.g : ℝ) < 2 * B}

private def g1Of (Δ g : ℕ) : ℕ :=
  ∏ p ∈ g.primeFactors.filter (fun p => p ∉ Δ.primeFactors), p ^ g.factorization p

private def g2Of (Δ g : ℕ) : ℕ :=
  ∏ p ∈ g.primeFactors.filter (fun p => p ∈ Δ.primeFactors), p ^ g.factorization p

private def lamFin (d2 : ℕ) : Finset ℕ :=
  (Finset.range d2).filter (fun l => ((l : ZMod d2) ^ 2 + (l : ZMod d2) + 1 = 0))

private lemma rpow_pow_nat {B x : ℝ} (hB : 0 ≤ B) (n : ℕ) :
    (B ^ x) ^ n = B ^ (x * (n : ℝ)) := by
  rw [← Real.rpow_natCast (B ^ x) n, ← Real.rpow_mul hB]

private lemma natAbs_cast_eq_abs (x : ℤ) : (x.natAbs : ℝ) = |(x : ℝ)| := by
  rcases Int.natAbs_eq x with h | h
  · conv_rhs => rw [h]
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
  · conv_rhs => rw [h]
    rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]

private lemma int_mem_Icc_floor {k : ℤ} {R : ℝ} (hk : |(k : ℝ)| ≤ R) :
    k ∈ Finset.Icc (-(Nat.floor R : ℤ)) (Nat.floor R : ℤ) := by
  have hna : k.natAbs ≤ Nat.floor R := by
    apply Nat.le_floor
    rw [natAbs_cast_eq_abs]
    exact hk
  rw [Finset.mem_Icc]
  omega

private lemma card_Icc_symm (M : ℕ) :
    (Finset.Icc (-(M : ℤ)) (M : ℤ)).card = 2 * M + 1 := by
  rw [Int.card_Icc]
  omega

private lemma le_of_pow_four_le {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 4 ≤ y ^ 4) :
    x ≤ y :=
  le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) hy h

private lemma dh_identities {d' h : ℕ} (hd' : 1 ≤ d') (hh : 1 ≤ h) (hdvd : h ∣ d') :
    1 ≤ ghOf d' h ∧ 1 ≤ d2Of d' h ∧ ghOf d' h ∣ h ∧
      d' = h * ghOf d' h * d2Of d' h ∧
      H0Of d' h = h * ghOf d' h ^ 2 * d2Of d' h ^ 2 := by
  have h1 : h * d1Of d' h = d' := Nat.mul_div_cancel' hdvd
  have hgh_dvd_h : ghOf d' h ∣ h := Nat.gcd_dvd_left h (d1Of d' h)
  have hgh_dvd_d1 : ghOf d' h ∣ d1Of d' h := Nat.gcd_dvd_right h (d1Of d' h)
  have h2 : ghOf d' h * d2Of d' h = d1Of d' h := Nat.mul_div_cancel' hgh_dvd_d1
  have hd'_eq : d' = h * ghOf d' h * d2Of d' h := by
    calc d' = h * d1Of d' h := h1.symm
      _ = h * (ghOf d' h * d2Of d' h) := by rw [h2]
      _ = h * ghOf d' h * d2Of d' h := by ring
  have hgh_pos : 1 ≤ ghOf d' h := by
    by_contra h0
    have : ghOf d' h = 0 := by omega
    rw [this, mul_zero, zero_mul] at hd'_eq
    omega
  have hd2_pos : 1 ≤ d2Of d' h := by
    by_contra h0
    have : d2Of d' h = 0 := by omega
    rw [this, mul_zero] at hd'_eq
    omega
  have hH0_eq : H0Of d' h = h * ghOf d' h ^ 2 * d2Of d' h ^ 2 := by
    unfold H0Of
    have hsq : d' ^ 2 = h * (h * ghOf d' h ^ 2 * d2Of d' h ^ 2) := by
      conv_lhs => rw [hd'_eq]
      ring
    rw [hsq, Nat.mul_div_cancel_left _ (by omega : 0 < h)]
  exact ⟨hgh_pos, hd2_pos, hgh_dvd_h, hd'_eq, hH0_eq⟩

private lemma lamFin_modEq {d2 l : ℕ} (hl : l ∈ lamFin d2) :
    Int.ModEq (d2 : ℤ) ((l : ℤ) ^ 2 + (l : ℤ) + 1) 0 := by
  have hmem := (Finset.mem_filter.mp hl).2
  rw [Int.modEq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  exact hmem

private lemma lamFin_card_le {d2 : ℕ} (hd2 : 1 ≤ d2) :
    (lamFin d2).card ≤ Set.ncard {lam : ZMod d2 | lam ^ 2 + lam + 1 = 0} := by
  have : NeZero d2 := ⟨by omega⟩
  let f : ℕ → ZMod d2 := Nat.cast
  have hinj : Set.InjOn f (lamFin d2 : Set ℕ) := by
    intro a ha b hb hab
    have ha_lt : a < d2 := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have hb_lt : b < d2 := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    have hval := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt ha_lt, ZMod.val_natCast_of_lt hb_lt] at hval
  have hsub : f '' (lamFin d2 : Set ℕ) ⊆ {lam : ZMod d2 | lam ^ 2 + lam + 1 = 0} := by
    rintro _ ⟨a, ha, rfl⟩
    exact (Finset.mem_filter.mp ha).2
  calc (lamFin d2).card
      = (lamFin d2 : Set ℕ).ncard := (Set.ncard_coe_finset _).symm
    _ = (f '' (lamFin d2 : Set ℕ)).ncard := (Set.InjOn.ncard_image hinj).symm
    _ ≤ Set.ncard {lam : ZMod d2 | lam ^ 2 + lam + 1 = 0} :=
        Set.ncard_le_ncard hsub (Set.toFinite _)

private lemma sub2b_tuple_props {B : ℝ} (hB : (10 : ℝ) ^ 10 ≤ B)
    {t : M1ZeroTuple} (ht : t ∈ sub2bSet B) :
    (|(t.r2 : ℝ)| ≤ B ^ ((1 : ℝ) / 100) ∧
      |(t.r3 : ℝ)| ≤ B ^ ((1 : ℝ) / 100) ∧
      |(t.r4 : ℝ)| ≤ B ^ ((1 : ℝ) / 100) ∧
      t.r2 ≠ 0 ∧ t.r3 ≠ 0 ∧ t.r4 ≠ 0) ∧
    (B ^ ((98 : ℝ) / 100) < (t.d' : ℝ) ∧ (t.d' : ℝ) < 2 * B ^ ((101 : ℝ) / 100)) ∧
    (1 ≤ t.h ∧ (t.h : ℝ) ≤ B ^ ((1 : ℝ) / 100) ∧ t.h ∣ t.d' ∧ ¬ (2 ∣ t.d2) ∧
      Set.ncard {lam : ZMod t.d2 | lam ^ 2 + lam + 1 = 0} ≤ 2 ^ smallOmega t.d2) ∧
    (0 < t.Z2' ∧ 0 < t.Z3' ∧ t.Z2' + t.Z3' < (t.H0 : ℤ) ∧
      t.Z2 = (t.h : ℤ) * t.Z2' ∧ t.Z3 = (t.h : ℤ) * t.Z3' ∧
      Nat.gcd (Nat.gcd t.Z2'.natAbs t.Z3'.natAbs) t.d2 = 1) ∧
    (∃ l ∈ lamFin t.d2, ![t.Z2', t.Z3'] ∈ m1ZeroLattice t.d2 (l : ℤ)) := by
  have hBpos : 0 < B := by linarith [show (0 : ℝ) < (10 : ℝ) ^ 10 by norm_num]
  rcases ht with ⟨⟨⟨hM1, _, _⟩, hr_le, hd'_gt, hh_le⟩, _, _⟩
  have hr2_ge : (1 : ℝ) ≤ |(t.r2 : ℝ)| := by exact_mod_cast hM1.r2_abs_ge_one
  have hr3_ge : (1 : ℝ) ≤ |(t.r3 : ℝ)| := by exact_mod_cast hM1.r3_abs_ge_one
  have hr4_ge : (1 : ℝ) ≤ |(t.r4 : ℝ)| := by exact_mod_cast hM1.r4_abs_ge_one
  have hr_prod : |(t.r2 : ℝ)| * |(t.r3 : ℝ)| * |(t.r4 : ℝ)| ≤ B ^ ((1 : ℝ) / 100) := by
    simpa [Int.cast_mul, abs_mul] using hr_le
  have hr2_le : |(t.r2 : ℝ)| ≤ B ^ ((1 : ℝ) / 100) :=
    ((le_mul_of_one_le_right (abs_nonneg _) hr3_ge).trans
      (le_mul_of_one_le_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hr4_ge)).trans hr_prod
  have hr3_le : |(t.r3 : ℝ)| ≤ B ^ ((1 : ℝ) / 100) :=
    ((le_mul_of_one_le_left (abs_nonneg _) hr2_ge).trans
      (le_mul_of_one_le_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hr4_ge)).trans hr_prod
  have hr4_le : |(t.r4 : ℝ)| ≤ B ^ ((1 : ℝ) / 100) :=
    (le_mul_of_one_le_left (abs_nonneg _) (one_le_mul_of_one_le_of_one_le hr2_ge hr3_ge)).trans
      hr_prod
  have hr2_ne : t.r2 ≠ 0 := by intro h; have := hM1.r2_abs_ge_one; rw [h, abs_zero] at this; omega
  have hr3_ne : t.r3 ≠ 0 := by intro h; have := hM1.r3_abs_ge_one; rw [h, abs_zero] at this; omega
  have hr4_ne : t.r4 ≠ 0 := by intro h; have := hM1.r4_abs_ge_one; rw [h, abs_zero] at this; omega
  have hr_sq : (t.r2 : ℝ) ^ 2 * (t.r3 : ℝ) ^ 2 * (t.r4 : ℝ) ^ 2 ≤ B ^ ((2 : ℝ) / 100) := by
    have h1 : (|(t.r2 : ℝ)| * |(t.r3 : ℝ)| * |(t.r4 : ℝ)|) ^ 2 ≤ (B ^ ((1 : ℝ) / 100)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _))
        hr_prod 2
    have h2 : (|(t.r2 : ℝ)| * |(t.r3 : ℝ)| * |(t.r4 : ℝ)|) ^ 2 =
        (t.r2 : ℝ) ^ 2 * (t.r3 : ℝ) ^ 2 * (t.r4 : ℝ) ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs, sq_abs, sq_abs]
    have h3 : (B ^ ((1 : ℝ) / 100)) ^ 2 = B ^ ((2 : ℝ) / 100) := by
      rw [rpow_pow_nat hBpos.le, show ((1 : ℝ) / 100) * (2 : ℕ) = 2 / 100 by norm_num]
    linarith only [h1, h2, h3]
  have hr2_sq_ge : (1 : ℝ) ≤ (t.r2 : ℝ) ^ 2 := by rw [← sq_abs]; exact one_le_pow₀ hr2_ge
  have hr3_sq_ge : (1 : ℝ) ≤ (t.r3 : ℝ) ^ 2 := by rw [← sq_abs]; exact one_le_pow₀ hr3_ge
  have hr4_sq_ge : (1 : ℝ) ≤ (t.r4 : ℝ) ^ 2 := by rw [← sq_abs]; exact one_le_pow₀ hr4_ge
  have hZ2_lt : (t.Z2 : ℝ) < B ^ ((2 : ℝ) / 100) * B ^ 2 := by
    have hcoef : (t.r3 : ℝ) ^ 2 * (t.r4 : ℝ) ^ 2 ≤ B ^ ((2 : ℝ) / 100) := by
      calc (t.r3 : ℝ) ^ 2 * (t.r4 : ℝ) ^ 2
          = 1 * ((t.r3 : ℝ) ^ 2 * (t.r4 : ℝ) ^ 2) := (one_mul _).symm
        _ ≤ (t.r2 : ℝ) ^ 2 * ((t.r3 : ℝ) ^ 2 * (t.r4 : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hr2_sq_ge (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        _ = (t.r2 : ℝ) ^ 2 * (t.r3 : ℝ) ^ 2 * (t.r4 : ℝ) ^ 2 := by ring
        _ ≤ B ^ ((2 : ℝ) / 100) := hr_sq
    have hpos : 0 < (t.r3 : ℝ) ^ 2 * (t.r4 : ℝ) ^ 2 :=
      mul_pos (lt_of_lt_of_le zero_lt_one hr3_sq_ge) (lt_of_lt_of_le zero_lt_one hr4_sq_ge)
    calc (t.Z2 : ℝ) = (t.r3 : ℝ) ^ 2 * (t.r4 : ℝ) ^ 2 * (t.y2 : ℝ) := by
            simp [M1ZeroTuple.Z2]
      _ < (t.r3 : ℝ) ^ 2 * (t.r4 : ℝ) ^ 2 * B ^ 2 :=
            mul_lt_mul_of_pos_left hM1.y2_lt hpos
      _ ≤ B ^ ((2 : ℝ) / 100) * B ^ 2 :=
            mul_le_mul_of_nonneg_right hcoef (sq_nonneg B)
  have hZ3_lt : (t.Z3 : ℝ) < B ^ ((2 : ℝ) / 100) * B ^ 2 := by
    have hcoef : (t.r2 : ℝ) ^ 2 * (t.r4 : ℝ) ^ 2 ≤ B ^ ((2 : ℝ) / 100) := by
      calc (t.r2 : ℝ) ^ 2 * (t.r4 : ℝ) ^ 2
          = 1 * ((t.r2 : ℝ) ^ 2 * (t.r4 : ℝ) ^ 2) := (one_mul _).symm
        _ ≤ (t.r3 : ℝ) ^ 2 * ((t.r2 : ℝ) ^ 2 * (t.r4 : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hr3_sq_ge (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        _ = (t.r2 : ℝ) ^ 2 * (t.r3 : ℝ) ^ 2 * (t.r4 : ℝ) ^ 2 := by ring
        _ ≤ B ^ ((2 : ℝ) / 100) := hr_sq
    have hpos : 0 < (t.r2 : ℝ) ^ 2 * (t.r4 : ℝ) ^ 2 :=
      mul_pos (lt_of_lt_of_le zero_lt_one hr2_sq_ge) (lt_of_lt_of_le zero_lt_one hr4_sq_ge)
    calc (t.Z3 : ℝ) = (t.r2 : ℝ) ^ 2 * (t.r4 : ℝ) ^ 2 * (t.y3 : ℝ) := by
            simp [M1ZeroTuple.Z3]
      _ < (t.r2 : ℝ) ^ 2 * (t.r4 : ℝ) ^ 2 * B ^ 2 :=
            mul_lt_mul_of_pos_left hM1.y3_lt hpos
      _ ≤ B ^ ((2 : ℝ) / 100) * B ^ 2 :=
            mul_le_mul_of_nonneg_right hcoef (sq_nonneg B)
  rcases hM1.exists_y4 with ⟨y4, hy4_gt, hy4_lt, hZ4_eq, _⟩
  have hZ4_lt : (t.Z4 : ℝ) < B ^ ((2 : ℝ) / 100) * B ^ 2 := by
    have hcoef : (t.r2 : ℝ) ^ 2 * (t.r3 : ℝ) ^ 2 ≤ B ^ ((2 : ℝ) / 100) := by
      calc (t.r2 : ℝ) ^ 2 * (t.r3 : ℝ) ^ 2
          = ((t.r2 : ℝ) ^ 2 * (t.r3 : ℝ) ^ 2) * 1 := (mul_one _).symm
        _ ≤ ((t.r2 : ℝ) ^ 2 * (t.r3 : ℝ) ^ 2) * (t.r4 : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hr4_sq_ge (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        _ ≤ B ^ ((2 : ℝ) / 100) := hr_sq
    have hpos : 0 < (t.r2 : ℝ) ^ 2 * (t.r3 : ℝ) ^ 2 :=
      mul_pos (lt_of_lt_of_le zero_lt_one hr2_sq_ge) (lt_of_lt_of_le zero_lt_one hr3_sq_ge)
    calc (t.Z4 : ℝ) = (t.r2 : ℝ) ^ 2 * (t.r3 : ℝ) ^ 2 * (y4 : ℝ) := by
            rw [hZ4_eq]; push_cast; ring
      _ < (t.r2 : ℝ) ^ 2 * (t.r3 : ℝ) ^ 2 * B ^ 2 :=
            mul_lt_mul_of_pos_left hy4_lt hpos
      _ ≤ B ^ ((2 : ℝ) / 100) * B ^ 2 :=
            mul_le_mul_of_nonneg_right hcoef (sq_nonneg B)
  have hd'_lt : (t.d' : ℝ) < 2 * B ^ ((101 : ℝ) / 100) := by
    have hsum : (t.d' : ℝ) ^ 2 = (t.Z2 : ℝ) + (t.Z3 : ℝ) + (t.Z4 : ℝ) := by
      have : (t.d' : ℤ) ^ 2 = t.Z2 + t.Z3 + t.Z4 := by unfold M1ZeroTuple.Z4; ring
      exact_mod_cast this
    have hpow : (2 * B ^ ((101 : ℝ) / 100)) ^ 2 = 4 * (B ^ ((2 : ℝ) / 100) * B ^ 2) := by
      have h1 : (B ^ ((101 : ℝ) / 100)) ^ 2 = B ^ ((202 : ℝ) / 100) := by
        rw [rpow_pow_nat hBpos.le, show ((101 : ℝ) / 100) * (2 : ℕ) = 202 / 100 by norm_num]
      have h2 : B ^ ((2 : ℝ) / 100) * B ^ 2 = B ^ ((202 : ℝ) / 100) := by
        rw [← Real.rpow_natCast B 2, ← Real.rpow_add hBpos,
          show (2 : ℝ) / 100 + (2 : ℕ) = 202 / 100 by norm_num]
      rw [mul_pow, h1, h2]; ring
    have hpos : 0 < B ^ ((2 : ℝ) / 100) * B ^ 2 :=
      mul_pos (Real.rpow_pos_of_pos hBpos _) (sq_pos_of_pos hBpos)
    have hsq_lt : (t.d' : ℝ) ^ 2 < (2 * B ^ ((101 : ℝ) / 100)) ^ 2 := by
      linarith only [hsum, hZ2_lt, hZ3_lt, hZ4_lt, hpow, hpos]
    exact lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (by norm_num) (Real.rpow_nonneg hBpos.le _)) hsq_lt
  have hh_pos : 1 ≤ t.h := Nat.gcd_pos_of_pos_right _ (by have := hM1.d'_pos; omega)
  have hh_dvd_d' : t.h ∣ t.d' := Nat.gcd_dvd_right _ _
  have hh_dvd_y2 : t.h ∣ t.y2 := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have hh_dvd_y3 : t.h ∣ t.y3 := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  have hlat := m1_zero_recovery_and_lattice.2.2 B t hM1
  rcases hlat with ⟨hd'_eq, hH0_eq, hgcd_Z, _, hd2_odd, _, _, _, hlam_card, ⟨lam, hlam0, hlam_mem, _⟩⟩
  have hd2_pos : 1 ≤ t.d2 := by
    by_contra h0
    have : t.d2 = 0 := by omega
    rw [this, mul_zero] at hd'_eq
    have := hM1.d'_pos; omega
  have hZ2_eq : t.Z2 = (t.h : ℤ) * t.Z2' := by
    have hdvd : (t.h : ℤ) ∣ t.Z2 := by
      unfold M1ZeroTuple.Z2
      exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hh_dvd_y2) _
    exact (Int.mul_ediv_cancel' hdvd).symm
  have hZ3_eq : t.Z3 = (t.h : ℤ) * t.Z3' := by
    have hdvd : (t.h : ℤ) ∣ t.Z3 := by
      unfold M1ZeroTuple.Z3
      exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hh_dvd_y3) _
    exact (Int.mul_ediv_cancel' hdvd).symm
  have hZ2_pos : 0 < t.Z2 := by
    unfold M1ZeroTuple.Z2
    exact mul_pos (mul_pos (sq_pos_of_ne_zero hr3_ne) (sq_pos_of_ne_zero hr4_ne))
      (Int.natCast_pos.mpr (by have := hM1.y2_gt_one; omega))
  have hZ3_pos : 0 < t.Z3 := by
    unfold M1ZeroTuple.Z3
    exact mul_pos (mul_pos (sq_pos_of_ne_zero hr2_ne) (sq_pos_of_ne_zero hr4_ne))
      (Int.natCast_pos.mpr (by have := hM1.y3_gt_one; omega))
  have hZ4_pos : 0 < t.Z4 := by
    rw [hZ4_eq]
    exact mul_pos (mul_pos (sq_pos_of_ne_zero hr2_ne) (sq_pos_of_ne_zero hr3_ne))
      (Int.natCast_pos.mpr (by omega))
  have hZ2'_pos : 0 < t.Z2' := pos_of_mul_pos_right (hZ2_eq ▸ hZ2_pos) (Int.natCast_nonneg _)
  have hZ3'_pos : 0 < t.Z3' := pos_of_mul_pos_right (hZ3_eq ▸ hZ3_pos) (Int.natCast_nonneg _)
  have hZ23_lt : t.Z2' + t.Z3' < (t.H0 : ℤ) := by
    have hH0_mul : (t.h : ℤ) * (t.H0 : ℤ) = (t.d' : ℤ) ^ 2 := by
      have : t.h * t.H0 = t.d' ^ 2 := by rw [hH0_eq, hd'_eq]; ring
      exact_mod_cast this
    have hsum : t.Z2 + t.Z3 + t.Z4 = (t.d' : ℤ) ^ 2 := by unfold M1ZeroTuple.Z4; ring
    have hmul_lt : (t.h : ℤ) * (t.Z2' + t.Z3') < (t.h : ℤ) * (t.H0 : ℤ) := by
      linarith only [hZ2_eq, hZ3_eq, hZ4_pos, hH0_mul, hsum]
    exact lt_of_mul_lt_mul_left hmul_lt (Int.natCast_nonneg _)
  have : NeZero t.d2 := ⟨by omega⟩
  refine ⟨⟨hr2_le, hr3_le, hr4_le, hr2_ne, hr3_ne, hr4_ne⟩,
    ⟨hd'_gt, hd'_lt⟩,
    ⟨hh_pos, hh_le, hh_dvd_d', hd2_odd, hlam_card⟩,
    ⟨hZ2'_pos, hZ3'_pos, hZ23_lt, hZ2_eq, hZ3_eq, hgcd_Z⟩,
    ⟨lam.val, ?_, hlam_mem⟩⟩
  rw [lamFin, Finset.mem_filter, Finset.mem_range]
  exact ⟨ZMod.val_lt lam, by rwa [ZMod.natCast_zmod_val]⟩

private lemma sub2b_finite {B : ℝ} (hB : (10 : ℝ) ^ 10 ≤ B) : Set.Finite (sub2bSet B) := by
  let emb : M1ZeroTuple → ℤ × ℤ × ℤ × ℕ × ℕ × ℕ × ℕ × ℕ :=
    fun t => (t.r2, t.r3, t.r4, t.d', t.y2, t.y3, t.D, t.g)
  let Mr := Nat.floor (B ^ ((1 : ℝ) / 100))
  let Fr : Finset ℤ := Finset.Icc (-(Mr : ℤ)) (Mr : ℤ)
  let Fd : Finset ℕ := Finset.Icc 0 (Nat.floor (2 * B ^ ((101 : ℝ) / 100)))
  let Fy : Finset ℕ := Finset.Icc 0 (Nat.floor (B ^ 2))
  let FD : Finset ℕ := Finset.Icc 0 (Nat.floor (2 * B ^ 4))
  let Fg : Finset ℕ := Finset.Icc 0 (Nat.floor (2 * B))
  let box : Finset (ℤ × ℤ × ℤ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
    Fr ×ˢ Fr ×ˢ Fr ×ˢ Fd ×ˢ Fy ×ˢ Fy ×ˢ FD ×ˢ Fg
  have hsub : emb '' sub2bSet B ⊆ (box : Set _) := by
    rintro _ ⟨t, ht, rfl⟩
    have hp := sub2b_tuple_props hB ht
    have hM1 := ht.1.1.1
    simp only [Finset.mem_coe, box, Finset.mem_product, emb, Fr, Fd, Fy, FD, Fg, Mr]
    refine ⟨int_mem_Icc_floor hp.1.1, int_mem_Icc_floor hp.1.2.1, int_mem_Icc_floor hp.1.2.2.1,
      Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_floor hp.2.1.2.le⟩,
      Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_floor hM1.y2_lt.le⟩,
      Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_floor hM1.y3_lt.le⟩,
      Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_floor hM1.D_lt.le⟩,
      Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_floor hM1.g_lt.le⟩⟩
  have hinj : Set.InjOn emb (sub2bSet B) := by
    intro t₁ _ t₂ _ h
    simp only [emb, Prod.mk.injEq] at h
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact M1ZeroTuple.ext h1 h2 h3 h4 h5 h6 h7 h8
  exact Set.Finite.of_finite_image (box.finite_toSet.subset hsub) hinj

private lemma g1_g2_props {Δ g : ℕ} (hΔ : 1 ≤ Δ) (hg : 1 ≤ g) :
    1 ≤ g1Of Δ g ∧ 1 ≤ g2Of Δ g ∧ g = g1Of Δ g * g2Of Δ g ∧
      Nat.Coprime (g1Of Δ g) Δ ∧
      ∀ p ∈ (g2Of Δ g).primeFactors, p ∈ Δ.primeFactors := by
  have hg0 : g ≠ 0 := by omega
  have hΔ0 : Δ ≠ 0 := by omega
  have hmul : g1Of Δ g * g2Of Δ g = g := by
    unfold g1Of g2Of
    rw [mul_comm, Finset.prod_filter_mul_prod_filter_not]
    have hfac := Nat.prod_factorization_pow_eq_self hg0
    rw [Finsupp.prod, Nat.support_factorization] at hfac
    exact hfac
  have hg1_pos : 1 ≤ g1Of Δ g := by
    by_contra h0
    have : g1Of Δ g = 0 := by omega
    rw [this, zero_mul] at hmul
    omega
  have hg2_pos : 1 ≤ g2Of Δ g := by
    by_contra h0
    have : g2Of Δ g = 0 := by omega
    rw [this, mul_zero] at hmul
    omega
  have hcop : Nat.Coprime (g1Of Δ g) Δ := by
    apply Nat.coprime_of_dvd
    intro p hp hp1 hpΔ
    have hq := (hp.prime.dvd_finsetProd_iff _).mp hp1
    rcases hq with ⟨q, hq_mem, hpq⟩
    have hq_filt := Finset.mem_filter.mp hq_mem
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_filt.1
    have hp_eq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp (hp.dvd_of_dvd_pow hpq)
    subst hp_eq
    exact hq_filt.2 (Nat.mem_primeFactors.mpr ⟨hp, hpΔ, hΔ0⟩)
  have hg2_pf : ∀ p ∈ (g2Of Δ g).primeFactors, p ∈ Δ.primeFactors := by
    intro p hp_mem
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_dvd : p ∣ g2Of Δ g := Nat.dvd_of_mem_primeFactors hp_mem
    rcases (hp.prime.dvd_finsetProd_iff _).mp hp_dvd with ⟨q, hq_mem, hpq⟩
    have hq_filt := Finset.mem_filter.mp hq_mem
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_filt.1
    have hp_eq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp (hp.dvd_of_dvd_pow hpq)
    subst hp_eq
    exact hq_filt.2
  exact ⟨hg1_pos, hg2_pos, hmul.symm, hcop, hg2_pf⟩

private lemma sum_rpow_neg_seven_fourths_le (N : ℕ) :
    ∑ a ∈ Finset.Icc 1 N, (a : ℝ) ^ (-((7 : ℝ) / 4)) ≤ 4 := by
  by_cases hN : N = 0
  · subst hN; simp
  have hsplit : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : (1 : ℕ) ∉ Finset.Icc 2 N := by simp
  rw [hsplit, Finset.sum_insert hnot]
  have h1 : ((1 : ℕ) : ℝ) ^ (-((7 : ℝ) / 4)) = 1 := by simp
  rw [h1]
  have hpow := harmonic_and_power_sum_bounds.2.2.1 ((7 : ℝ) / 4) (by norm_num)
  let emb : {a // a ∈ Finset.Icc 2 N} ↪ {n : ℕ // (1 : ℝ) < (n : ℝ)} :=
    ⟨fun x => ⟨x.1, by
        have hx : 2 ≤ x.1 := (Finset.mem_Icc.mp x.2).1
        exact_mod_cast (by omega : 1 < x.1)⟩,
      fun x y h => Subtype.ext (by
        exact congrArg (Subtype.val : {n : ℕ // (1 : ℝ) < (n : ℝ)} → ℕ) h)⟩
  have htail : ∑ a ∈ Finset.Icc 2 N, (a : ℝ) ^ (-((7 : ℝ) / 4)) ≤
      ∑' (m : {n : ℕ // (1 : ℝ) < (n : ℝ)}), (m.1 : ℝ) ^ (-((7 : ℝ) / 4)) := by
    calc ∑ a ∈ Finset.Icc 2 N, (a : ℝ) ^ (-((7 : ℝ) / 4))
        = ∑ x ∈ (Finset.Icc 2 N).attach, (x.1 : ℝ) ^ (-((7 : ℝ) / 4)) :=
            (Finset.sum_attach _ _).symm
      _ = ∑ y ∈ (Finset.Icc 2 N).attach.map emb, (y.1 : ℝ) ^ (-((7 : ℝ) / 4)) := by
            rw [Finset.sum_map]; rfl
      _ ≤ ∑' (m : {n : ℕ // (1 : ℝ) < (n : ℝ)}), (m.1 : ℝ) ^ (-((7 : ℝ) / 4)) :=
            (hpow.1.subtype _).sum_le_tsum _ (fun m _ => by positivity)
  have htsum := hpow.2 1 le_rfl
  rw [Real.one_rpow, mul_one] at htsum
  linarith

private lemma inv_one_sub_prime_rpow_le_seven {p : ℕ} (hp : p.Prime) :
    0 ≤ (1 - (p : ℝ) ^ (-((1 : ℝ) / 4)))⁻¹ ∧
      (1 - (p : ℝ) ^ (-((1 : ℝ) / 4)))⁻¹ ≤ 7 := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hle1 : (p : ℝ) ^ (-((1 : ℝ) / 4)) ≤ (2 : ℝ) ^ (-((1 : ℝ) / 4)) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by norm_num)
  have hle2 : (2 : ℝ) ^ (-((1 : ℝ) / 4)) ≤ (6 : ℝ) / 7 := by
    apply le_of_pow_four_le (by norm_num)
    have h4 : ((2 : ℝ) ^ (-((1 : ℝ) / 4))) ^ 4 = (1 : ℝ) / 2 := by
      rw [rpow_pow_nat (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [h4]
    norm_num
  have hpos : (1 : ℝ) / 7 ≤ 1 - (p : ℝ) ^ (-((1 : ℝ) / 4)) := by linarith
  refine ⟨by positivity, ?_⟩
  calc (1 - (p : ℝ) ^ (-((1 : ℝ) / 4)))⁻¹
      ≤ ((1 : ℝ) / 7)⁻¹ := inv_anti₀ (by norm_num) hpos
    _ = 7 := by norm_num

private lemma rankin_g_sum_bound {Δ : ℕ} (hΔ : 1 ≤ Δ) {Y X : ℝ} (hY : 0 < Y)
    {G : Finset ℕ} (hG : ∀ g ∈ G, 1 ≤ g ∧ Y < (g : ℝ) ∧ (g : ℝ) ≤ X) :
    ∑ g ∈ G, ((g1Of Δ g : ℝ) ^ 2 * (g2Of Δ g : ℝ) ^ ((1 : ℝ) / 2))⁻¹ ≤
      4 * Y ^ (-((1 : ℝ) / 4)) * (7 : ℝ) ^ smallOmega Δ := (by
  let N := Nat.floor X
  let S1 : Finset ℕ := Finset.Icc 1 N
  let S2 : Finset ℕ :=
    (Finset.Icc 1 N).filter (fun m => ∀ p ∈ m.primeFactors, p ∈ Δ.primeFactors)
  let φ : ℕ → ℕ × ℕ := fun g => (g1Of Δ g, g2Of Δ g)
  have hpt : ∀ g ∈ G,
      ((g1Of Δ g : ℝ) ^ 2 * (g2Of Δ g : ℝ) ^ ((1 : ℝ) / 2))⁻¹ ≤
        Y ^ (-((1 : ℝ) / 4)) *
          ((g1Of Δ g : ℝ) ^ (-((7 : ℝ) / 4)) * (g2Of Δ g : ℝ) ^ (-((1 : ℝ) / 4))) := by
    intro g hg
    rcases hG g hg with ⟨hg1, hgY, _⟩
    rcases g1_g2_props hΔ hg1 with ⟨ha1, hb1, hmul, _, _⟩
    have ha_pos : (0 : ℝ) < (g1Of Δ g : ℝ) := by exact_mod_cast (by omega : 0 < g1Of Δ g)
    have hb_pos : (0 : ℝ) < (g2Of Δ g : ℝ) := by exact_mod_cast (by omega : 0 < g2Of Δ g)
    have hgr : (g : ℝ) = (g1Of Δ g : ℝ) * (g2Of Δ g : ℝ) := by exact_mod_cast hmul
    have hid : ((g1Of Δ g : ℝ) ^ 2 * (g2Of Δ g : ℝ) ^ ((1 : ℝ) / 2))⁻¹ =
        (g : ℝ) ^ (-((1 : ℝ) / 4)) *
          ((g1Of Δ g : ℝ) ^ (-((7 : ℝ) / 4)) * (g2Of Δ g : ℝ) ^ (-((1 : ℝ) / 4))) := by
      rw [hgr, Real.mul_rpow ha_pos.le hb_pos.le]
      have ha_id : (g1Of Δ g : ℝ) ^ (-((1 : ℝ) / 4)) * (g1Of Δ g : ℝ) ^ (-((7 : ℝ) / 4)) =
          ((g1Of Δ g : ℝ) ^ 2)⁻¹ := by
        rw [← Real.rpow_add ha_pos, show -((1 : ℝ) / 4) + -((7 : ℝ) / 4) = -(2 : ℝ) by norm_num,
          Real.rpow_neg ha_pos.le]
        norm_cast
      have hb_id : (g2Of Δ g : ℝ) ^ (-((1 : ℝ) / 4)) * (g2Of Δ g : ℝ) ^ (-((1 : ℝ) / 4)) =
          ((g2Of Δ g : ℝ) ^ ((1 : ℝ) / 2))⁻¹ := by
        rw [← Real.rpow_add hb_pos,
          show -((1 : ℝ) / 4) + -((1 : ℝ) / 4) = -((1 : ℝ) / 2) by norm_num,
          Real.rpow_neg hb_pos.le]
      rw [mul_inv]
      calc ((g1Of Δ g : ℝ) ^ 2)⁻¹ * ((g2Of Δ g : ℝ) ^ ((1 : ℝ) / 2))⁻¹
          = ((g1Of Δ g : ℝ) ^ (-((1 : ℝ) / 4)) * (g1Of Δ g : ℝ) ^ (-((7 : ℝ) / 4))) *
              ((g2Of Δ g : ℝ) ^ (-((1 : ℝ) / 4)) * (g2Of Δ g : ℝ) ^ (-((1 : ℝ) / 4))) := by
              rw [ha_id, hb_id]
        _ = (g1Of Δ g : ℝ) ^ (-((1 : ℝ) / 4)) * (g2Of Δ g : ℝ) ^ (-((1 : ℝ) / 4)) *
              ((g1Of Δ g : ℝ) ^ (-((7 : ℝ) / 4)) * (g2Of Δ g : ℝ) ^ (-((1 : ℝ) / 4))) := by ring
    rw [hid]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact Real.rpow_le_rpow_of_nonpos hY hgY.le (by norm_num)
  have hinj : ∀ a ∈ G, ∀ b ∈ G, φ a = φ b → a = b := by
    intro a ha b hb hab
    have ha_eq := (g1_g2_props hΔ (hG a ha).1).2.2.1
    have hb_eq := (g1_g2_props hΔ (hG b hb).1).2.2.1
    have h1 : g1Of Δ a = g1Of Δ b := congrArg Prod.fst hab
    have h2 : g2Of Δ a = g2Of Δ b := congrArg Prod.snd hab
    rw [ha_eq, hb_eq, h1, h2]
  have hsub : G.image φ ⊆ S1 ×ˢ S2 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨g, hg, rfl⟩
    rcases hG g hg with ⟨hg1, _, hgX⟩
    rcases g1_g2_props hΔ hg1 with ⟨ha1, hb1, hmul, _, hb_pf⟩
    have hgN : g ≤ N := Nat.le_floor hgX
    have ha_le : g1Of Δ g ≤ N := by
      calc g1Of Δ g = g1Of Δ g * 1 := (mul_one _).symm
        _ ≤ g1Of Δ g * g2Of Δ g := Nat.mul_le_mul_left _ hb1
        _ = g := hmul.symm
        _ ≤ N := hgN
    have hb_le : g2Of Δ g ≤ N := by
      calc g2Of Δ g = 1 * g2Of Δ g := (one_mul _).symm
        _ ≤ g1Of Δ g * g2Of Δ g := Nat.mul_le_mul_right _ ha1
        _ = g := hmul.symm
        _ ≤ N := hgN
    rw [Finset.mem_product]
    exact ⟨Finset.mem_Icc.mpr ⟨ha1, ha_le⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb1, hb_le⟩, hb_pf⟩⟩
  have hS1 : ∑ a ∈ S1, (a : ℝ) ^ (-((7 : ℝ) / 4)) ≤ 4 := sum_rpow_neg_seven_fourths_le N
  have hS2 : ∑ b ∈ S2, (b : ℝ) ^ (-((1 : ℝ) / 4)) ≤ (7 : ℝ) ^ smallOmega Δ := by
    have hr := (rankin_smooth_count Δ.primeFactors
      (fun p hp => Nat.prime_of_mem_primeFactors hp)).1 ((1 : ℝ) / 4) (by norm_num) S2 (by
      intro m hm
      have hf := Finset.mem_filter.mp hm
      exact ⟨by have := (Finset.mem_Icc.mp hf.1).1; omega, hf.2⟩)
    calc ∑ b ∈ S2, (b : ℝ) ^ (-((1 : ℝ) / 4))
        ≤ ∏ p ∈ Δ.primeFactors, (1 - (p : ℝ) ^ (-((1 : ℝ) / 4)))⁻¹ := hr
      _ ≤ ∏ _p ∈ Δ.primeFactors, (7 : ℝ) := by
          have hprod : ∀ s : Finset ℕ, s ⊆ Δ.primeFactors →
              (∏ p ∈ s, (1 - (p : ℝ) ^ (-((1 : ℝ) / 4)))⁻¹) ≤ ∏ _p ∈ s, (7 : ℝ) := by
            intro s
            induction s using Finset.induction_on with
            | empty => intro _; simp
            | @insert p s hp ih =>
              intro hs
              have hpΔ := hs (Finset.mem_insert_self p s)
              have hsΔ : s ⊆ Δ.primeFactors := fun q hq => hs (Finset.mem_insert_of_mem hq)
              have hbound := inv_one_sub_prime_rpow_le_seven (Nat.prime_of_mem_primeFactors hpΔ)
              rw [Finset.prod_insert hp, Finset.prod_insert hp]
              exact (mul_le_mul_of_nonneg_left (ih hsΔ) hbound.1).trans
                (mul_le_mul_of_nonneg_right hbound.2 (by rw [Finset.prod_const]; positivity))
          exact hprod Δ.primeFactors (Finset.Subset.refl _)
      _ = (7 : ℝ) ^ smallOmega Δ := by
          rw [Finset.prod_const, smallOmega]
  calc ∑ g ∈ G, ((g1Of Δ g : ℝ) ^ 2 * (g2Of Δ g : ℝ) ^ ((1 : ℝ) / 2))⁻¹
      ≤ ∑ g ∈ G, Y ^ (-((1 : ℝ) / 4)) *
          ((g1Of Δ g : ℝ) ^ (-((7 : ℝ) / 4)) * (g2Of Δ g : ℝ) ^ (-((1 : ℝ) / 4))) :=
          Finset.sum_le_sum hpt
    _ = Y ^ (-((1 : ℝ) / 4)) *
          ∑ g ∈ G, ((φ g).1 : ℝ) ^ (-((7 : ℝ) / 4)) * ((φ g).2 : ℝ) ^ (-((1 : ℝ) / 4)) := by
          rw [← Finset.mul_sum]
    _ = Y ^ (-((1 : ℝ) / 4)) *
          ∑ x ∈ G.image φ, (x.1 : ℝ) ^ (-((7 : ℝ) / 4)) * (x.2 : ℝ) ^ (-((1 : ℝ) / 4)) := by
          rw [Finset.sum_image hinj]
    _ ≤ Y ^ (-((1 : ℝ) / 4)) *
          ∑ x ∈ S1 ×ˢ S2, (x.1 : ℝ) ^ (-((7 : ℝ) / 4)) * (x.2 : ℝ) ^ (-((1 : ℝ) / 4)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = Y ^ (-((1 : ℝ) / 4)) *
          ((∑ a ∈ S1, (a : ℝ) ^ (-((7 : ℝ) / 4))) * (∑ b ∈ S2, (b : ℝ) ^ (-((1 : ℝ) / 4)))) := by
          rw [Finset.sum_product, Finset.sum_mul_sum]
    _ ≤ Y ^ (-((1 : ℝ) / 4)) * (4 * (7 : ℝ) ^ smallOmega Δ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul hS1 hS2 (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
    _ = 4 * Y ^ (-((1 : ℝ) / 4)) * (7 : ℝ) ^ smallOmega Δ := by ring
  )

private lemma basis_geom_bounds {B : ℝ} (hB : (10 : ℝ) ^ 10 ≤ B)
    {d' h gh d2 H0 : ℕ} {n1 n2 : ℝ}
    (hh_pos : 1 ≤ h) (hgh_pos : 1 ≤ gh) (hd2_pos : 1 ≤ d2) (hgh_dvd : gh ∣ h)
    (hd'_eq : d' = h * gh * d2) (hH0_eq : H0 = h * gh ^ 2 * d2 ^ 2)
    (hd'_lt : (d' : ℝ) < 2 * B ^ ((101 : ℝ) / 100))
    (hn1_ge : Real.sqrt ((2 : ℝ) / 3) * Real.sqrt (d2 : ℝ) ≤ n1)
    (hn1_le_n2 : n1 ≤ n2)
    (hn2_le : n2 ≤ Real.sqrt 2 * Real.sqrt (d2 : ℝ)) :
    0 < n1 ∧ 0 < n2 ∧
      4 * (H0 : ℝ) / n1 ≤ 24 * B ^ ((1515 : ℝ) / 1000) ∧
      1 ≤ 2 * (H0 : ℝ) / n2 ∧
      3 * (2 * (H0 : ℝ) / n2) ≤ 36 * B ^ ((1515 : ℝ) / 1000) ∧
      3 * (2 * (H0 : ℝ) / n2) * (4 * (H0 : ℝ) / n1) ≤ 288 * B ^ ((303 : ℝ) / 100) := by
  have hBpos : 0 < B := by linarith [show (0 : ℝ) < (10 : ℝ) ^ 10 by norm_num]
  have hd2_rpos : (0 : ℝ) < (d2 : ℝ) := by exact_mod_cast (by omega : 0 < d2)
  have hsqrt23_pos : 0 < Real.sqrt ((2 : ℝ) / 3) := Real.sqrt_pos.mpr (by norm_num)
  have hsqrtd2_pos : 0 < Real.sqrt (d2 : ℝ) := Real.sqrt_pos.mpr hd2_rpos
  have hn1_pos : 0 < n1 := lt_of_lt_of_le (mul_pos hsqrt23_pos hsqrtd2_pos) hn1_ge
  have hn2_pos : 0 < n2 := lt_of_lt_of_le hn1_pos hn1_le_n2
  have hH0_sq_nat : H0 ^ 2 ≤ d' ^ 3 * d2 := by
    have hgh_le : gh ≤ h := Nat.le_of_dvd hh_pos hgh_dvd
    calc H0 ^ 2 = (h * gh ^ 2 * d2 ^ 2) ^ 2 := by rw [hH0_eq]
      _ = h ^ 2 * gh ^ 3 * d2 ^ 4 * gh := by ring
      _ ≤ h ^ 2 * gh ^ 3 * d2 ^ 4 * h := Nat.mul_le_mul_left _ hgh_le
      _ = (h * gh * d2) ^ 3 * d2 := by ring
      _ = d' ^ 3 * d2 := by rw [hd'_eq]
  have hH0_sq_div : (H0 : ℝ) ^ 2 / (d2 : ℝ) ≤ 8 * B ^ ((303 : ℝ) / 100) := by
    have h1 : (H0 : ℝ) ^ 2 ≤ (d' : ℝ) ^ 3 * (d2 : ℝ) := by exact_mod_cast hH0_sq_nat
    have h2 : (H0 : ℝ) ^ 2 / (d2 : ℝ) ≤ (d' : ℝ) ^ 3 := (div_le_iff₀ hd2_rpos).mpr h1
    have h3 : (d' : ℝ) ^ 3 ≤ (2 * B ^ ((101 : ℝ) / 100)) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hd'_lt.le 3
    have h4 : (2 * B ^ ((101 : ℝ) / 100)) ^ 3 = 8 * B ^ ((303 : ℝ) / 100) := by
      rw [mul_pow, rpow_pow_nat hBpos.le,
        show ((101 : ℝ) / 100) * (3 : ℕ) = 303 / 100 by norm_num]
      ring
    linarith only [h2, h3, h4]
  have hH0_div_sqrt : (H0 : ℝ) / Real.sqrt (d2 : ℝ) ≤ 3 * B ^ ((1515 : ℝ) / 1000) := by
    have hlhs_sq : ((H0 : ℝ) / Real.sqrt (d2 : ℝ)) ^ 2 = (H0 : ℝ) ^ 2 / (d2 : ℝ) := by
      rw [div_pow, Real.sq_sqrt hd2_rpos.le]
    have hrhs_sq : (3 * B ^ ((1515 : ℝ) / 1000)) ^ 2 = 9 * B ^ ((303 : ℝ) / 100) := by
      rw [mul_pow, rpow_pow_nat hBpos.le,
        show ((1515 : ℝ) / 1000) * (2 : ℕ) = 303 / 100 by norm_num]
      ring
    have hsq : ((H0 : ℝ) / Real.sqrt (d2 : ℝ)) ^ 2 ≤ (3 * B ^ ((1515 : ℝ) / 1000)) ^ 2 := by
      rw [hlhs_sq, hrhs_sq]
      linarith only [hH0_sq_div, Real.rpow_nonneg hBpos.le ((303 : ℝ) / 100)]
    exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hsq
  have hinv23 : (Real.sqrt ((2 : ℝ) / 3))⁻¹ ≤ 2 := by
    have hsq : (2 * Real.sqrt ((2 : ℝ) / 3)) ^ 2 = 8 / 3 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3)]; norm_num
    have hge : 1 ≤ 2 * Real.sqrt ((2 : ℝ) / 3) := by nlinarith only [hsq, hsqrt23_pos]
    rw [inv_le_iff_one_le_mul₀ hsqrt23_pos]
    linarith only [hge]
  have hL : 4 * (H0 : ℝ) / n1 ≤ 24 * B ^ ((1515 : ℝ) / 1000) := by
    calc 4 * (H0 : ℝ) / n1
        ≤ 4 * (H0 : ℝ) / (Real.sqrt ((2 : ℝ) / 3) * Real.sqrt (d2 : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (mul_pos hsqrt23_pos hsqrtd2_pos) hn1_ge
      _ = 4 * (Real.sqrt ((2 : ℝ) / 3))⁻¹ * ((H0 : ℝ) / Real.sqrt (d2 : ℝ)) := by
          field_simp
      _ ≤ 4 * 2 * (3 * B ^ ((1515 : ℝ) / 1000)) := by
          apply mul_le_mul (by linarith only [hinv23]) hH0_div_sqrt (by positivity) (by norm_num)
      _ = 24 * B ^ ((1515 : ℝ) / 1000) := by ring
  have hRk_ge : 1 ≤ 2 * (H0 : ℝ) / n2 := by
    rw [one_le_div hn2_pos]
    have hsqrt2 : Real.sqrt 2 ≤ 2 := by
      have : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith only [this, Real.sqrt_nonneg 2]
    have hsqrtd2 : Real.sqrt (d2 : ℝ) ≤ (d2 : ℝ) := by
      have h1 : (1 : ℝ) ≤ (d2 : ℝ) := by exact_mod_cast hd2_pos
      have : Real.sqrt (d2 : ℝ) ^ 2 = (d2 : ℝ) := Real.sq_sqrt hd2_rpos.le
      nlinarith only [h1, this, Real.sqrt_nonneg (d2 : ℝ)]
    have hd2_le_H0 : (d2 : ℝ) ≤ (H0 : ℝ) := by
      have hnat : d2 ≤ H0 := by
        rw [hH0_eq]
        have h1 : 1 ≤ h * gh ^ 2 * d2 := Nat.succ_le_of_lt (by positivity)
        calc d2 = 1 * d2 := (one_mul _).symm
          _ ≤ (h * gh ^ 2 * d2) * d2 := Nat.mul_le_mul_right d2 h1
          _ = h * gh ^ 2 * d2 ^ 2 := by ring
      exact_mod_cast hnat
    calc n2 ≤ Real.sqrt 2 * Real.sqrt (d2 : ℝ) := hn2_le
      _ ≤ 2 * (d2 : ℝ) := mul_le_mul hsqrt2 hsqrtd2 (by positivity) (by norm_num)
      _ ≤ 2 * (H0 : ℝ) := by linarith only [hd2_le_H0]
  have h3Rk : 3 * (2 * (H0 : ℝ) / n2) ≤ 36 * B ^ ((1515 : ℝ) / 1000) := by
    calc 3 * (2 * (H0 : ℝ) / n2)
        = (3 / 2) * (4 * (H0 : ℝ) / n2) := by ring
      _ ≤ (3 / 2) * (4 * (H0 : ℝ) / n1) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact div_le_div_of_nonneg_left (by positivity) hn1_pos hn1_le_n2
      _ ≤ (3 / 2) * (24 * B ^ ((1515 : ℝ) / 1000)) := by linarith only [hL]
      _ = 36 * B ^ ((1515 : ℝ) / 1000) := by ring
  have hprod : 3 * (2 * (H0 : ℝ) / n2) * (4 * (H0 : ℝ) / n1) ≤ 288 * B ^ ((303 : ℝ) / 100) := by
    have hnn : (2 : ℝ) / 3 * (d2 : ℝ) ≤ n1 * n2 := by
      have h2 : Real.sqrt ((2 : ℝ) / 3) * Real.sqrt (d2 : ℝ) ≤ n2 := hn1_ge.trans hn1_le_n2
      calc (2 : ℝ) / 3 * (d2 : ℝ)
          = (Real.sqrt ((2 : ℝ) / 3) * Real.sqrt (d2 : ℝ)) *
              (Real.sqrt ((2 : ℝ) / 3) * Real.sqrt (d2 : ℝ)) := by
            have ha := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 / 3 by norm_num)
            have hb := Real.mul_self_sqrt hd2_rpos.le
            nlinarith only [ha, hb]
        _ ≤ n1 * n2 := mul_le_mul hn1_ge h2 (by positivity) hn1_pos.le
    calc 3 * (2 * (H0 : ℝ) / n2) * (4 * (H0 : ℝ) / n1)
        = 24 * (H0 : ℝ) ^ 2 / (n1 * n2) := by field_simp; ring
      _ ≤ 24 * (H0 : ℝ) ^ 2 / ((2 : ℝ) / 3 * (d2 : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hnn
      _ = 36 * ((H0 : ℝ) ^ 2 / (d2 : ℝ)) := by field_simp; ring
      _ ≤ 36 * (8 * B ^ ((303 : ℝ) / 100)) := by linarith only [hH0_sq_div]
      _ = 288 * B ^ ((303 : ℝ) / 100) := by ring
  exact ⟨hn1_pos, hn2_pos, hL, hRk_ge, h3Rk, hprod⟩

private lemma two_mul_B_pow_le_B_sq {B : ℝ} (hB : (10 : ℝ) ^ 10 ≤ B) :
    2 * B ^ ((101 : ℝ) / 100) ≤ B ^ (2 : ℝ) := by
  have hBpos : 0 < B := by linarith [show (0 : ℝ) < (10 : ℝ) ^ 10 by norm_num]
  have hB1 : 1 ≤ B := by linarith [show (1 : ℝ) ≤ (10 : ℝ) ^ 10 by norm_num]
  have h2 : (2 : ℝ) ≤ B ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) hBpos.le]
    linarith [show (4 : ℝ) ≤ (10 : ℝ) ^ 10 by norm_num]
  calc 2 * B ^ ((101 : ℝ) / 100)
      ≤ B ^ ((1 : ℝ) / 2) * B ^ ((101 : ℝ) / 100) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = B ^ ((151 : ℝ) / 100) := by rw [← Real.rpow_add hBpos]; norm_num
    _ ≤ B ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)

private lemma C0_rpow_le {B : ℝ} (hB : (10 : ℝ) ^ 10 ≤ B) {h : ℕ}
    (hh_le : (h : ℝ) ≤ B ^ ((1 : ℝ) / 100)) :
    ((9 * h ^ 6 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 * B ^ ((15 : ℝ) / 1000) := by
  have hBpos : 0 < B := by linarith [show (0 : ℝ) < (10 : ℝ) ^ 10 by norm_num]
  have h9 : (9 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 := by
    apply le_of_pow_four_le (by norm_num)
    rw [rpow_pow_nat (by norm_num : (0 : ℝ) ≤ 9)]
    norm_num
  have hh6 : ((h : ℝ) ^ 6) ^ ((1 : ℝ) / 4) ≤ B ^ ((15 : ℝ) / 1000) := by
    rw [← Real.rpow_natCast (h : ℝ) 6, ← Real.rpow_mul (Nat.cast_nonneg h)]
    calc (h : ℝ) ^ ((6 : ℕ) * ((1 : ℝ) / 4))
        ≤ (B ^ ((1 : ℝ) / 100)) ^ ((6 : ℕ) * ((1 : ℝ) / 4)) :=
          Real.rpow_le_rpow (Nat.cast_nonneg h) hh_le (by norm_num)
      _ = B ^ ((15 : ℝ) / 1000) := by rw [← Real.rpow_mul hBpos.le]; norm_num
  push_cast
  rw [Real.mul_rpow (by norm_num) (by positivity)]
  exact mul_le_mul h9 hh6 (by positivity) (by norm_num)

private lemma pow_four_omega_le {B C_τ : ℝ} (hB : (10 : ℝ) ^ 10 ≤ B) (hC_τ_pos : 0 < C_τ)
    (hC_τ : ∀ m : ℕ, 1 ≤ m → (tau m : ℝ) ≤ C_τ * (m : ℝ) ^ ((1 : ℝ) / 100000))
    {g : ℕ} (hg : 1 ≤ g) (hg_lt : (g : ℝ) < 2 * B) :
    (4 : ℝ) ^ smallOmega g ≤ C_τ ^ 2 * B ^ ((4 : ℝ) / 100000) := by
  have hBpos : 0 < B := by linarith [show (0 : ℝ) < (10 : ℝ) ^ 10 by norm_num]
  have h1 : (4 : ℝ) ^ smallOmega g ≤ (tau g : ℝ) ^ 2 := by
    exact_mod_cast pow_omega_le_tau_pow.1 g 4 2 hg (by norm_num) (by norm_num)
  have hg_le_sq : (g : ℝ) ≤ B ^ (2 : ℝ) := by
    rw [show B ^ (2 : ℝ) = B * B by norm_cast; ring]
    nlinarith [show (2 : ℝ) ≤ B by linarith [show (2 : ℝ) ≤ (10 : ℝ) ^ 10 by norm_num]]
  have h2 : (tau g : ℝ) ≤ C_τ * B ^ ((2 : ℝ) / 100000) := by
    calc (tau g : ℝ) ≤ C_τ * (g : ℝ) ^ ((1 : ℝ) / 100000) := hC_τ g hg
      _ ≤ C_τ * (B ^ (2 : ℝ)) ^ ((1 : ℝ) / 100000) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg g) hg_le_sq (by norm_num)) hC_τ_pos.le
      _ = C_τ * B ^ ((2 : ℝ) / 100000) := by
          rw [← Real.rpow_mul hBpos.le,
            show (2 : ℝ) * ((1 : ℝ) / 100000) = 2 / 100000 by norm_num]
  calc (4 : ℝ) ^ smallOmega g ≤ (tau g : ℝ) ^ 2 := h1
    _ ≤ (C_τ * B ^ ((2 : ℝ) / 100000)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h2 2
    _ = C_τ ^ 2 * B ^ ((4 : ℝ) / 100000) := by
        rw [mul_pow, rpow_pow_nat hBpos.le,
          show ((2 : ℝ) / 100000) * (2 : ℕ) = 4 / 100000 by norm_num]

private lemma pow_seven_omega_le {B C_τ C_disc : ℝ} (hB : (10 : ℝ) ^ 10 ≤ B)
    (hC_τ_pos : 0 < C_τ) (hC_disc_pos : 0 < C_disc)
    (hC_τ : ∀ m : ℕ, 1 ≤ m → (tau m : ℝ) ≤ C_τ * (m : ℝ) ^ ((1 : ℝ) / 100000))
    {Δ : ℕ} (hΔ : 1 ≤ Δ) (hΔ_le : (Δ : ℝ) ≤ C_disc * B ^ 19) :
    (7 : ℝ) ^ smallOmega Δ ≤
      (C_τ * C_disc ^ ((1 : ℝ) / 100000)) ^ 3 * B ^ ((57 : ℝ) / 100000) := by
  have hBpos : 0 < B := by linarith [show (0 : ℝ) < (10 : ℝ) ^ 10 by norm_num]
  have h1 : (7 : ℝ) ^ smallOmega Δ ≤ (tau Δ : ℝ) ^ 3 := by
    exact_mod_cast pow_omega_le_tau_pow.1 Δ 7 3 hΔ (by norm_num) (by norm_num)
  have h2 : (tau Δ : ℝ) ≤ C_τ * C_disc ^ ((1 : ℝ) / 100000) * B ^ ((19 : ℝ) / 100000) := by
    calc (tau Δ : ℝ) ≤ C_τ * (Δ : ℝ) ^ ((1 : ℝ) / 100000) := hC_τ Δ hΔ
      _ ≤ C_τ * (C_disc * B ^ 19) ^ ((1 : ℝ) / 100000) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg Δ) hΔ_le (by norm_num)) hC_τ_pos.le
      _ = C_τ * (C_disc ^ ((1 : ℝ) / 100000) * (B ^ 19) ^ ((1 : ℝ) / 100000)) := by
          rw [Real.mul_rpow hC_disc_pos.le (by positivity)]
      _ = C_τ * C_disc ^ ((1 : ℝ) / 100000) * B ^ ((19 : ℝ) / 100000) := by
          rw [← Real.rpow_natCast B 19, ← Real.rpow_mul hBpos.le, mul_assoc,
            show ((19 : ℕ) : ℝ) * ((1 : ℝ) / 100000) = 19 / 100000 by norm_num]
  calc (7 : ℝ) ^ smallOmega Δ ≤ (tau Δ : ℝ) ^ 3 := h1
    _ ≤ (C_τ * C_disc ^ ((1 : ℝ) / 100000) * B ^ ((19 : ℝ) / 100000)) ^ 3 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) h2 3
    _ = (C_τ * C_disc ^ ((1 : ℝ) / 100000)) ^ 3 * B ^ ((57 : ℝ) / 100000) := by
        rw [mul_pow, rpow_pow_nat hBpos.le,
          show ((19 : ℝ) / 100000) * (3 : ℕ) = 57 / 100000 by norm_num]

set_option maxHeartbeats 400000 in
private lemma fiber_card_bound {B C_τ C_disc : ℝ} (hB : (10 : ℝ) ^ 10 ≤ B)
    (hC_τ_pos : 0 < C_τ) (hC_disc_pos : 0 < C_disc)
    (hC_τ : ∀ m : ℕ, 1 ≤ m → (tau m : ℝ) ≤ C_τ * (m : ℝ) ^ ((1 : ℝ) / 100000))
    (hC_disc : ∀ (B' : ℝ) (d2 h gh : ℕ) (a1 b1 a2 b2 k : ℤ),
      1 ≤ d2 → 1 ≤ h → 1 ≤ gh → gh ∣ h →
      a1 * b2 - a2 * b1 = (d2 : ℤ) →
      (d2 : ℤ) ∣ quadFormQ a1 b1 →
      (d2 : ℤ) ∣ quadBilinQ a1 b1 a2 b2 →
      (d2 : ℤ) ∣ quadFormQ a2 b2 →
      (10 : ℝ) ^ 10 ≤ B' →
      B' ^ ((98 : ℝ) / 100) < ((h * gh * d2 : ℕ) : ℝ) →
      ((h * gh * d2 : ℕ) : ℝ) < 2 * B' ^ ((101 : ℝ) / 100) →
      (h : ℝ) ≤ B' ^ ((1 : ℝ) / 100) →
      Real.sqrt ((2 : ℝ) / 3) * (d2 : ℝ) ^ ((1 : ℝ) / 2) ≤
        Real.sqrt ((a1 : ℝ) ^ 2 + (b1 : ℝ) ^ 2) →
      Real.sqrt ((a1 : ℝ) ^ 2 + (b1 : ℝ) ^ 2) ≤
        Real.sqrt ((a2 : ℝ) ^ 2 + (b2 : ℝ) ^ 2) →
      Real.sqrt ((a2 : ℝ) ^ 2 + (b2 : ℝ) ^ 2) ≤
        Real.sqrt 2 * (d2 : ℝ) ^ ((1 : ℝ) / 2) →
      |(k : ℝ)| <
        2 * ((h * gh ^ 2 * d2 ^ 2 : ℕ) : ℝ) / Real.sqrt ((a2 : ℝ) ^ 2 + (b2 : ℝ) ^ 2) →
      |((quarticDisc (m1ZeroQuartic d2 h gh a1 b1 a2 b2 k) : ℤ) : ℝ)| ≤ C_disc * B' ^ 19)
    (r : ℤ × ℤ × ℤ) {d' h l : ℕ}
    (hd'_pos : 1 ≤ d') (hh_pos : 1 ≤ h) (hdvd : h ∣ d')
    (hd'_gt : B ^ ((98 : ℝ) / 100) < (d' : ℝ))
    (hd'_lt : (d' : ℝ) < 2 * B ^ ((101 : ℝ) / 100))
    (hh_le : (h : ℝ) ≤ B ^ ((1 : ℝ) / 100))
    (hd2_odd : ¬ (2 ∣ d2Of d' h))
    (hl : l ∈ lamFin (d2Of d' h))
    (F : Finset M1ZeroTuple)
    (hF : ∀ t ∈ F, t ∈ sub2bSet B ∧ (t.r2, t.r3, t.r4) = r ∧
      t.d' = d' ∧ t.h = h ∧ ![t.Z2', t.Z3'] ∈ m1ZeroLattice (d2Of d' h) (l : ℤ)) :
    (F.card : ℝ) ≤
      (656 + 2304 * (C_τ * C_disc ^ ((1 : ℝ) / 100000)) ^ 3) * C_τ ^ 2 *
        B ^ ((284561 : ℝ) / 100000) := by
  classical
  have hBpos : 0 < B := by linarith [show (0 : ℝ) < (10 : ℝ) ^ 10 by norm_num]
  have hB1 : 1 ≤ B := by linarith [show (1 : ℝ) ≤ (10 : ℝ) ^ 10 by norm_num]
  set gh := ghOf d' h
  set d2 := d2Of d' h
  set h1 := h1Of d' h
  set H0 := H0Of d' h
  rcases dh_identities hd'_pos hh_pos hdvd with ⟨hgh_pos, hd2_pos, hgh_dvd, hd'_eq, hH0_eq⟩
  have hlam_mod := lamFin_modEq hl
  rcases m1_zero_quartic_poly d2 h gh h1 d' H0 (l : ℤ)
      hd2_pos hh_pos hgh_pos hgh_dvd rfl hd'_eq rfl hlam_mod with
    ⟨a1, b1, a2, b2, q11, q12, q22, hbasis, hcoords, hquad, hFk_props⟩
  rcases hbasis with ⟨_, _, huniq, hdet, _, hn1_ge, hn1_le_n2, hn2_le⟩
  rcases hquad with ⟨hQ1, hBQ, hQ2, _, _, _, _⟩
  set n1 : ℝ := Real.sqrt ((a1 : ℝ) ^ 2 + (b1 : ℝ) ^ 2)
  set n2 : ℝ := Real.sqrt ((a2 : ℝ) ^ 2 + (b2 : ℝ) ^ 2)
  set Rs : ℝ := 2 * (H0 : ℝ) / n1
  set L : ℝ := 4 * (H0 : ℝ) / n1
  set Rk : ℝ := 2 * (H0 : ℝ) / n2
  set Fk : ℤ → Polynomial ℤ := fun k => m1ZeroQuartic d2 h gh a1 b1 a2 b2 k
  set C0 : ℕ := 9 * h ^ 6
  have hC0_pos : 1 ≤ C0 := Nat.succ_le_of_lt (by positivity)
  rcases basis_geom_bounds hB hh_pos hgh_pos hd2_pos hgh_dvd hd'_eq hH0_eq hd'_lt
      hn1_ge hn1_le_n2 hn2_le with ⟨hn1_pos, hn2_pos, hL_le, hRk_ge, h3Rk_le, hprod_le⟩
  have hC0_le : (C0 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 * B ^ ((15 : ℝ) / 1000) := C0_rpow_le hB hh_le
  let Kfin : Finset ℤ :=
    (Finset.Icc (-(Nat.floor Rk : ℤ)) (Nat.floor Rk : ℤ)).filter
      (fun k => |(k : ℝ)| < Rk ∧ Nat.gcd k.natAbs (Nat.gcd a1.natAbs b1.natAbs) = 1)
  let Gfin : Finset ℕ :=
    (Finset.Icc 1 (Nat.floor (2 * B))).filter
      (fun g => B ^ ((8 : ℝ) / 10) < (g : ℝ) ∧ (g : ℝ) < 2 * B)
  let Fkg : ℤ → ℕ → Finset M1ZeroTuple := fun k g =>
    F.filter (fun t => t.g = g ∧ ∃ s : ℤ, ![t.Z2', t.Z3'] = s • ![a1, b1] + k • ![a2, b2])
  have hF_sub : F ⊆ Kfin.biUnion (fun k => Gfin.biUnion (fun g => Fkg k g)) := by
    intro t ht
    rcases hF t ht with ⟨ht_sub, _, ht_d', ht_h, ht_lat⟩
    have hp := sub2b_tuple_props hB ht_sub
    have ht_d2 : t.d2 = d2 := by
      simp [M1ZeroTuple.d2, M1ZeroTuple.gh, M1ZeroTuple.d1, d2, d2Of, ghOf, d1Of, ht_d', ht_h]
    have ht_H0 : t.H0 = H0 := by simp [M1ZeroTuple.H0, H0, H0Of, ht_d', ht_h]
    rcases (huniq ![t.Z2', t.Z3'] ht_lat).exists with ⟨⟨s, k⟩, hsk⟩
    have hc := hcoords t.Z2' t.Z3' s k hsk hp.2.2.2.1.1 hp.2.2.2.1.2.1
      (by rw [← ht_H0]; exact hp.2.2.2.1.2.2.1)
      (by rw [← ht_d2]; exact hp.2.2.2.1.2.2.2.2.2)
    rw [Finset.mem_biUnion]
    refine ⟨k, ?_, Finset.mem_biUnion.mpr ⟨t.g, ?_, ?_⟩⟩
    · exact Finset.mem_filter.mpr ⟨int_mem_Icc_floor hc.2.1.le, hc.2.1, hc.2.2⟩
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨ht_sub.1.1.1.g_pos, Nat.le_floor ht_sub.2.2.le⟩,
          ht_sub.2.1, ht_sub.2.2⟩
    · exact Finset.mem_filter.mpr ⟨ht, rfl, s, hsk⟩
  have hF_card_nat : F.card ≤ ∑ k ∈ Kfin, ∑ g ∈ Gfin, (Fkg k g).card := by
    calc F.card
        ≤ (Kfin.biUnion (fun k => Gfin.biUnion (fun g => Fkg k g))).card :=
          Finset.card_le_card hF_sub
      _ ≤ ∑ k ∈ Kfin, (Gfin.biUnion (fun g => Fkg k g)).card := Finset.card_biUnion_le
      _ ≤ ∑ k ∈ Kfin, ∑ g ∈ Gfin, (Fkg k g).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
  have hFkg_le_ncard : ∀ k ∈ Kfin, ∀ g ∈ Gfin,
      (Fkg k g).card ≤
        Set.ncard {s : ℤ | (s : ℝ) ∈ Set.Icc (-Rs) Rs ∧ (g : ℤ) ^ 2 ∣ (Fk k).eval s} := by
    intro k _ g _
    let sOf : M1ZeroTuple → ℤ := fun t =>
      if hex : ∃ s : ℤ, ![t.Z2', t.Z3'] = s • ![a1, b1] + k • ![a2, b2] then hex.choose else 0
    have hsOf_eq : ∀ t ∈ Fkg k g,
        ![t.Z2', t.Z3'] = sOf t • ![a1, b1] + k • ![a2, b2] := by
      intro t ht
      have hex := (Finset.mem_filter.mp ht).2.2
      simp only [sOf, dif_pos hex]
      exact hex.choose_spec
    have hinj : Set.InjOn sOf (Fkg k g : Set M1ZeroTuple) := by
      intro t₁ ht₁ t₂ ht₂ heq
      have hvec : (![t₁.Z2', t₁.Z3'] : Fin 2 → ℤ) = ![t₂.Z2', t₂.Z3'] := by
        rw [hsOf_eq t₁ ht₁, hsOf_eq t₂ ht₂, heq]
      have hz2' : t₁.Z2' = t₂.Z2' := by simpa using congrFun hvec 0
      have hz3' : t₁.Z3' = t₂.Z3' := by simpa using congrFun hvec 1
      rcases hF t₁ (Finset.mem_filter.mp ht₁).1 with ⟨hsub₁, hr₁, hd₁, hh₁, _⟩
      rcases hF t₂ (Finset.mem_filter.mp ht₂).1 with ⟨hsub₂, hr₂, hd₂, hh₂, _⟩
      have hp₁ := sub2b_tuple_props hB hsub₁
      have hp₂ := sub2b_tuple_props hB hsub₂
      have hr2_eq : t₁.r2 = t₂.r2 := by have := hr₁.trans hr₂.symm; exact (Prod.mk.inj this).1
      have hr3_eq : t₁.r3 = t₂.r3 := by
        have := hr₁.trans hr₂.symm; exact (Prod.mk.inj (Prod.mk.inj this).2).1
      have hr4_eq : t₁.r4 = t₂.r4 := by
        have := hr₁.trans hr₂.symm; exact (Prod.mk.inj (Prod.mk.inj this).2).2
      have hd_eq : t₁.d' = t₂.d' := hd₁.trans hd₂.symm
      have hz2 : t₁.Z2 = t₂.Z2 := by
        rw [hp₁.2.2.2.1.2.2.2.1, hp₂.2.2.2.1.2.2.2.1, hh₁, hh₂, hz2']
      have hz3 : t₁.Z3 = t₂.Z3 := by
        rw [hp₁.2.2.2.1.2.2.2.2.1, hp₂.2.2.2.1.2.2.2.2.1, hh₁, hh₂, hz3']
      have hy2 : t₁.y2 = t₂.y2 := by
        unfold M1ZeroTuple.Z2 at hz2
        rw [hr3_eq, hr4_eq] at hz2
        have hne : t₂.r3 ^ 2 * t₂.r4 ^ 2 ≠ 0 := by
          have := hp₂.1.2.2.2.2.1; have := hp₂.1.2.2.2.2.2; positivity
        exact Int.ofNat.inj (mul_left_cancel₀ hne hz2)
      have hy3 : t₁.y3 = t₂.y3 := by
        unfold M1ZeroTuple.Z3 at hz3
        rw [hr2_eq, hr4_eq] at hz3
        have hne : t₂.r2 ^ 2 * t₂.r4 ^ 2 ≠ 0 := by
          have := hp₂.1.2.2.2.1; have := hp₂.1.2.2.2.2.2; positivity
        exact Int.ofNat.inj (mul_left_cancel₀ hne hz3)
      have hDg := m1_zero_recovery_and_lattice.2.1.1 B t₁ t₂ hsub₁.1.1.1 hsub₂.1.1.1
        hr2_eq hr3_eq hr4_eq hd_eq hy2 hy3
      exact M1ZeroTuple.ext hr2_eq hr3_eq hr4_eq hd_eq hy2 hy3 hDg.1 hDg.2
    have hsub : sOf '' (Fkg k g : Set M1ZeroTuple) ⊆
        {s : ℤ | (s : ℝ) ∈ Set.Icc (-Rs) Rs ∧ (g : ℤ) ^ 2 ∣ (Fk k).eval s} := by
      rintro _ ⟨t, ht, rfl⟩
      have hmem := Finset.mem_filter.mp ht
      rcases hF t hmem.1 with ⟨ht_sub, _, ht_d', ht_h, _⟩
      have ht_g : t.g = g := hmem.2.1
      have hp := sub2b_tuple_props hB ht_sub
      have ht_d2 : t.d2 = d2 := by
        simp [M1ZeroTuple.d2, M1ZeroTuple.gh, M1ZeroTuple.d1, d2, d2Of, ghOf, d1Of, ht_d', ht_h]
      have ht_H0 : t.H0 = H0 := by simp [M1ZeroTuple.H0, H0, H0Of, ht_d', ht_h]
      have hsk := hsOf_eq t ht
      have hc := hcoords t.Z2' t.Z3' (sOf t) k hsk hp.2.2.2.1.1 hp.2.2.2.1.2.1
        (by rw [← ht_H0]; exact hp.2.2.2.1.2.2.1)
        (by rw [← ht_d2]; exact hp.2.2.2.1.2.2.2.2.2)
      refine ⟨?_, ?_⟩
      · have habs := abs_lt.mp hc.1
        exact ⟨habs.1.le, habs.2.le⟩
      · have hZ2'_val : a1 * sOf t + a2 * k = t.Z2' := by
          have := congrFun hsk 0
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at this
          linarith
        have hZ3'_val : b1 * sOf t + b2 * k = t.Z3' := by
          have := congrFun hsk 1
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
            Matrix.cons_val_zero] at this
          linarith
        set Z2p : Polynomial ℤ :=
          Polynomial.C (h : ℤ) * (Polynomial.C a1 * Polynomial.X + Polynomial.C (a2 * k))
        set Z3p : Polynomial ℤ :=
          Polynomial.C (h : ℤ) * (Polynomial.C b1 * Polynomial.X + Polynomial.C (b2 * k))
        set Z4p : Polynomial ℤ := Polynomial.C ((d' : ℤ) ^ 2) - Z2p - Z3p
        set S2p : Polynomial ℤ := Z2p * Z3p + Z2p * Z4p + Z3p * Z4p
        have hpoly := (hFk_props k).2.1 Z2p Z3p Z4p S2p rfl rfl rfl rfl
        have heval := congrArg (Polynomial.eval (sOf t)) hpoly
        have heZ2 : Z2p.eval (sOf t) = t.Z2 := by
          simp only [Z2p, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
            Polynomial.eval_X]
          rw [hZ2'_val, hp.2.2.2.1.2.2.2.1, ht_h]
        have heZ3 : Z3p.eval (sOf t) = t.Z3 := by
          simp only [Z3p, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
            Polynomial.eval_X]
          rw [hZ3'_val, hp.2.2.2.1.2.2.2.2.1, ht_h]
        have heZ4 : Z4p.eval (sOf t) = t.Z4 := by
          simp only [Z4p, Polynomial.eval_sub, Polynomial.eval_C, heZ2, heZ3, M1ZeroTuple.Z4, ht_d']
        have heS2 : S2p.eval (sOf t) = t.S2 := by
          simp only [S2p, Polynomial.eval_add, Polynomial.eval_mul, heZ2, heZ3, heZ4,
            M1ZeroTuple.S2]
        simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C,
          heZ2, heZ3, heZ4, heS2] at heval
        have hdisc := ht_sub.1.1.1.disc_eq
        rw [ht_d', ht_g] at hdisc
        have hd2_ne : (d' : ℤ) ^ 2 ≠ 0 := by positivity
        have hmul_eq : (d' : ℤ) ^ 2 * (Fk k).eval (sOf t) =
            (d' : ℤ) ^ 2 * ((g : ℤ) ^ 2 * ((t.D : ℤ) * (t.r2 * t.r3 * t.r4) ^ 6)) := by
          calc (d' : ℤ) ^ 2 * (Fk k).eval (sOf t)
              = 4 * (d' : ℤ) ^ 2 * t.Z2 * t.Z3 * t.Z4 - t.S2 ^ 2 := heval
            _ = (t.D : ℤ) * (g : ℤ) ^ 2 * (t.r2 * t.r3 * t.r4) ^ 6 * (d' : ℤ) ^ 2 := hdisc.symm
            _ = (d' : ℤ) ^ 2 * ((g : ℤ) ^ 2 * ((t.D : ℤ) * (t.r2 * t.r3 * t.r4) ^ 6)) := by ring
        exact ⟨(t.D : ℤ) * (t.r2 * t.r3 * t.r4) ^ 6, mul_left_cancel₀ hd2_ne hmul_eq⟩
    have hfin : Set.Finite
        {s : ℤ | (s : ℝ) ∈ Set.Icc (-Rs) Rs ∧ (g : ℤ) ^ 2 ∣ (Fk k).eval s} := by
      refine (Finset.Icc (-(Nat.floor Rs : ℤ)) (Nat.floor Rs : ℤ)).finite_toSet.subset ?_
      intro s hs
      exact Finset.mem_coe.mpr (int_mem_Icc_floor (abs_le.mpr hs.1))
    calc (Fkg k g).card
        = (Fkg k g : Set M1ZeroTuple).ncard := (Set.ncard_coe_finset _).symm
      _ = (sOf '' (Fkg k g : Set M1ZeroTuple)).ncard := (Set.InjOn.ncard_image hinj).symm
      _ ≤ Set.ncard {s : ℤ | (s : ℝ) ∈ Set.Icc (-Rs) Rs ∧ (g : ℤ) ^ 2 ∣ (Fk k).eval s} :=
          Set.ncard_le_ncard hsub hfin
  have hFk_ne : ∀ k : ℤ, Fk k ≠ 0 := by
    intro k h0
    have hdeg := (hFk_props k).1
    rw [show m1ZeroQuartic d2 h gh a1 b1 a2 b2 k = 0 from h0, Polynomial.natDegree_zero] at hdeg
    omega
  have hFk_cont : ∀ k ∈ Kfin, intPolyContent (Fk k) ∣ C0 := fun k hk =>
    m1_zero_Fk_content_dvd hd2_pos hh_pos hgh_pos hd2_odd hgh_dvd hdet hQ1 hBQ hQ2
      (Finset.mem_filter.mp hk).2.2
  have hJsub : Set.Icc (-Rs) Rs ⊆ Set.Icc (-Rs) (-Rs + L) := by
    have : -Rs + L = Rs := by simp only [Rs, L]; ring
    rw [this]
  have hL_nonneg : 0 ≤ L := div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hn1_pos.le
  have hKfin_card : (Kfin.card : ℝ) ≤ 3 * Rk := by
    have h1 : Kfin.card ≤ 2 * Nat.floor Rk + 1 := by
      calc Kfin.card ≤ (Finset.Icc (-(Nat.floor Rk : ℤ)) (Nat.floor Rk : ℤ)).card :=
            Finset.card_filter_le _ _
        _ = 2 * Nat.floor Rk + 1 := card_Icc_symm _
    have h2 : (Kfin.card : ℝ) ≤ 2 * (Nat.floor Rk : ℝ) + 1 := by exact_mod_cast h1
    have h3 : (Nat.floor Rk : ℝ) ≤ Rk :=
      Nat.floor_le (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hn2_pos.le)
    linarith only [h2, h3, hRk_ge]
  have hGfin_card : (Gfin.card : ℝ) ≤ 2 * B := by
    have h1 : Gfin.card ≤ Nat.floor (2 * B) := by
      calc Gfin.card ≤ (Finset.Icc 1 (Nat.floor (2 * B))).card := Finset.card_filter_le _ _
        _ = Nat.floor (2 * B) := by rw [Nat.card_Icc]; omega
    exact le_trans (by exact_mod_cast h1) (Nat.floor_le (by linarith only [hBpos]))
  have h4om : ∀ g ∈ Gfin, (4 : ℝ) ^ smallOmega g ≤ C_τ ^ 2 * B ^ ((4 : ℝ) / 100000) := by
    intro g hg
    have hf := Finset.mem_filter.mp hg
    exact pow_four_omega_le hB hC_τ_pos hC_τ (Finset.mem_Icc.mp hf.1).1 hf.2.2
  let K0 : Finset ℤ := Kfin.filter (fun k => quarticDisc (Fk k) = 0)
  let K1 : Finset ℤ := Kfin.filter (fun k => quarticDisc (Fk k) ≠ 0)
  have hK0_card : (K0.card : ℝ) ≤ 4 := by
    have henc := (m1_zero_Fk_disc_exact.1 d2 h gh a1 b1 a2 b2
      hd2_pos hh_pos hgh_pos hgh_dvd hdet hQ1 hBQ hQ2).2
    have hsub_K0 : (K0 : Set ℤ) ⊆ {k : ℤ | quarticDisc (Fk k) = 0} := by
      intro k hk
      simp only [K0, Finset.mem_coe, Finset.mem_filter] at hk
      exact hk.2
    have hle : (K0.card : ℕ∞) ≤ 4 := by
      rw [← Set.encard_coe_eq_coe_finsetCard]
      exact (Set.encard_le_encard hsub_K0).trans henc
    have hnat : K0.card ≤ 4 := by exact_mod_cast hle
    exact_mod_cast hnat
  have hsum_inv_sqrt : ∑ g ∈ Gfin, (g : ℝ) ^ (-((1 : ℝ) / 2)) ≤ 3 * B ^ ((1 : ℝ) / 2) := by
    have hsubG : Gfin ⊆ Finset.Icc 1 (Nat.floor (2 * B)) := Finset.filter_subset _ _
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsubG
      (f := fun g : ℕ => (g : ℝ) ^ (-((1 : ℝ) / 2)))
      (fun g _ _ => Real.rpow_nonneg (Nat.cast_nonneg g) _)
    have h2 := harmonic_and_power_sum_bounds.2.1 (2 * B) (by linarith only [hB1])
    have h3 : 2 * Real.sqrt (2 * B) ≤ 3 * B ^ ((1 : ℝ) / 2) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_eq_rpow B, ← mul_assoc]
      have h2s : 2 * Real.sqrt 2 ≤ 3 := by
        have : (2 * Real.sqrt 2) ^ 2 = 8 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith only [this, Real.sqrt_nonneg 2]
      exact mul_le_mul_of_nonneg_right h2s (Real.rpow_nonneg hBpos.le _)
    exact (h1.trans h2).trans h3
  have hC0L_nn : 0 ≤ (C0 : ℝ) ^ ((1 : ℝ) / 4) * L :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hL_nonneg
  have hpre_nn : 0 ≤ C_τ ^ 2 * B ^ ((4 : ℝ) / 100000) :=
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hBpos.le _)
  have hsum_K0 : ∑ k ∈ K0, ∑ g ∈ Gfin, ((Fkg k g).card : ℝ) ≤
      584 * C_τ ^ 2 * B ^ ((284561 : ℝ) / 100000) := by
    have hper_k : ∀ k ∈ K0, ∑ g ∈ Gfin, ((Fkg k g).card : ℝ) ≤
        146 * C_τ ^ 2 * B ^ ((203004 : ℝ) / 100000) := by
      intro k hk0
      have hk : k ∈ Kfin := (Finset.mem_filter.mp hk0).1
      have hterm : ∀ g ∈ Gfin, ((Fkg k g).card : ℝ) ≤
          C_τ ^ 2 * B ^ ((4 : ℝ) / 100000) *
            ((C0 : ℝ) ^ ((1 : ℝ) / 4) * L * (g : ℝ) ^ (-((1 : ℝ) / 2)) + 1) := by
        intro g hg
        have hg1 : 1 ≤ g := (Finset.mem_Icc.mp (Finset.mem_filter.mp hg).1).1
        have hcrt := quartic_crt_interval_count (Fk k) (hFk_ne k) (hFk_props k).1.le
          C0 hC0_pos (hFk_cont k hk) g 1 g le_rfl hg1 (one_mul g).symm (Int.gcd_one_left _)
          (-Rs) L hL_nonneg (Set.Icc (-Rs) Rs) hJsub
        rw [Nat.cast_one] at hcrt
        have hdiv : (C0 : ℝ) ^ ((1 : ℝ) / 4) * L / ((1 : ℝ) ^ 2 * (g : ℝ) ^ ((1 : ℝ) / 2)) =
            (C0 : ℝ) ^ ((1 : ℝ) / 4) * L * (g : ℝ) ^ (-((1 : ℝ) / 2)) := by
          rw [one_pow, one_mul, div_eq_mul_inv, Real.rpow_neg (Nat.cast_nonneg g)]
        have hle_nc : ((Fkg k g).card : ℝ) ≤
            (Set.ncard {s : ℤ | (s : ℝ) ∈ Set.Icc (-Rs) Rs ∧ (g : ℤ) ^ 2 ∣ (Fk k).eval s} : ℝ) :=
          by exact_mod_cast hFkg_le_ncard k hk g hg
        have hrhs_nn : 0 ≤ (C0 : ℝ) ^ ((1 : ℝ) / 4) * L * (g : ℝ) ^ (-((1 : ℝ) / 2)) + 1 :=
          add_nonneg (mul_nonneg hC0L_nn (Real.rpow_nonneg (Nat.cast_nonneg g) _)) zero_le_one
        calc ((Fkg k g).card : ℝ)
            ≤ (4 : ℝ) ^ smallOmega g *
                ((C0 : ℝ) ^ ((1 : ℝ) / 4) * L * (g : ℝ) ^ (-((1 : ℝ) / 2)) + 1) := by
              rw [← hdiv]; exact hle_nc.trans hcrt
          _ ≤ C_τ ^ 2 * B ^ ((4 : ℝ) / 100000) *
                ((C0 : ℝ) ^ ((1 : ℝ) / 4) * L * (g : ℝ) ^ (-((1 : ℝ) / 2)) + 1) :=
              mul_le_mul_of_nonneg_right (h4om g hg) hrhs_nn
      have hmain : (C0 : ℝ) ^ ((1 : ℝ) / 4) * L * (3 * B ^ ((1 : ℝ) / 2)) ≤
          144 * B ^ ((2030 : ℝ) / 1000) := by
        calc (C0 : ℝ) ^ ((1 : ℝ) / 4) * L * (3 * B ^ ((1 : ℝ) / 2))
            ≤ (2 * B ^ ((15 : ℝ) / 1000)) * (24 * B ^ ((1515 : ℝ) / 1000)) *
                (3 * B ^ ((1 : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul hC0_le hL_le hL_nonneg
                  (mul_nonneg (by norm_num) (Real.rpow_nonneg hBpos.le _)))
                (mul_nonneg (by norm_num) (Real.rpow_nonneg hBpos.le _))
          _ = 144 * (B ^ ((15 : ℝ) / 1000) * B ^ ((1515 : ℝ) / 1000) * B ^ ((1 : ℝ) / 2)) := by
              ring
          _ = 144 * B ^ ((2030 : ℝ) / 1000) := by
              rw [← Real.rpow_add hBpos, ← Real.rpow_add hBpos,
                show (15 : ℝ) / 1000 + 1515 / 1000 + 1 / 2 = 2030 / 1000 by norm_num]
      have hB_le : 2 * B ≤ 2 * B ^ ((2030 : ℝ) / 1000) := by
        have : B ≤ B ^ ((2030 : ℝ) / 1000) := by
          conv_lhs => rw [← Real.rpow_one B]
          exact Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)
        linarith only [this]
      calc ∑ g ∈ Gfin, ((Fkg k g).card : ℝ)
          ≤ ∑ g ∈ Gfin, C_τ ^ 2 * B ^ ((4 : ℝ) / 100000) *
              ((C0 : ℝ) ^ ((1 : ℝ) / 4) * L * (g : ℝ) ^ (-((1 : ℝ) / 2)) + 1) :=
            Finset.sum_le_sum hterm
        _ = C_τ ^ 2 * B ^ ((4 : ℝ) / 100000) *
              ((C0 : ℝ) ^ ((1 : ℝ) / 4) * L * (∑ g ∈ Gfin, (g : ℝ) ^ (-((1 : ℝ) / 2))) +
                (Gfin.card : ℝ)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
              Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ C_τ ^ 2 * B ^ ((4 : ℝ) / 100000) *
              ((C0 : ℝ) ^ ((1 : ℝ) / 4) * L * (3 * B ^ ((1 : ℝ) / 2)) + 2 * B) :=
            mul_le_mul_of_nonneg_left
              (add_le_add (mul_le_mul_of_nonneg_left hsum_inv_sqrt hC0L_nn) hGfin_card) hpre_nn
        _ ≤ C_τ ^ 2 * B ^ ((4 : ℝ) / 100000) * (146 * B ^ ((2030 : ℝ) / 1000)) :=
            mul_le_mul_of_nonneg_left (by linarith only [hmain, hB_le]) hpre_nn
        _ = 146 * C_τ ^ 2 * (B ^ ((4 : ℝ) / 100000) * B ^ ((2030 : ℝ) / 1000)) := by ring
        _ = 146 * C_τ ^ 2 * B ^ ((203004 : ℝ) / 100000) := by
            rw [← Real.rpow_add hBpos,
              show (4 : ℝ) / 100000 + 2030 / 1000 = 203004 / 100000 by norm_num]
    calc ∑ k ∈ K0, ∑ g ∈ Gfin, ((Fkg k g).card : ℝ)
        ≤ ∑ _k ∈ K0, (146 * C_τ ^ 2 * B ^ ((203004 : ℝ) / 100000)) := Finset.sum_le_sum hper_k
      _ = (K0.card : ℝ) * (146 * C_τ ^ 2 * B ^ ((203004 : ℝ) / 100000)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 * (146 * C_τ ^ 2 * B ^ ((203004 : ℝ) / 100000)) :=
          mul_le_mul_of_nonneg_right hK0_card
            (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (Real.rpow_nonneg hBpos.le _))
      _ = 584 * C_τ ^ 2 * B ^ ((203004 : ℝ) / 100000) := by ring
      _ ≤ 584 * C_τ ^ 2 * B ^ ((284561 : ℝ) / 100000) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num))
            (mul_nonneg (by norm_num) (sq_nonneg _))
  let C7 : ℝ := (C_τ * C_disc ^ ((1 : ℝ) / 100000)) ^ 3
  have hC7_nn : 0 ≤ C7 :=
    pow_nonneg (mul_nonneg hC_τ_pos.le (Real.rpow_nonneg hC_disc_pos.le _)) 3
  have hsum_K1 : ∑ k ∈ K1, ∑ g ∈ Gfin, ((Fkg k g).card : ℝ) ≤
      (2304 * C7 + 72) * C_τ ^ 2 * B ^ ((284561 : ℝ) / 100000) := by
    have hper_k : ∀ k ∈ K1, ∑ g ∈ Gfin, ((Fkg k g).card : ℝ) ≤
        C_τ ^ 2 * B ^ ((4 : ℝ) / 100000) *
          ((C0 : ℝ) ^ ((1 : ℝ) / 4) * L * (4 * C7 * B ^ (-((2 : ℝ) / 10)) *
              B ^ ((57 : ℝ) / 100000)) + 2 * B) := by
      intro k hk1
      have hkf := Finset.mem_filter.mp hk1
      have hk : k ∈ Kfin := hkf.1
      have hdisc_ne : quarticDisc (Fk k) ≠ 0 := hkf.2
      set Δ : ℕ := (quarticDisc (Fk k)).natAbs
      have hΔ_pos : 1 ≤ Δ := Int.natAbs_pos.mpr hdisc_ne
      have hΔ_le : (Δ : ℝ) ≤ C_disc * B ^ 19 := by
        rw [show (Δ : ℝ) = |((quarticDisc (Fk k) : ℤ) : ℝ)| from natAbs_cast_eq_abs _]
        exact hC_disc B d2 h gh a1 b1 a2 b2 k hd2_pos hh_pos hgh_pos hgh_dvd hdet hQ1 hBQ hQ2
          hB (by rwa [← hd'_eq]) (by rwa [← hd'_eq]) hh_le
          (by rwa [← Real.sqrt_eq_rpow]) hn1_le_n2 (by rwa [← Real.sqrt_eq_rpow])
          (by rw [← hH0_eq]; exact (Finset.mem_filter.mp hk).2.1)
      have h7om : (7 : ℝ) ^ smallOmega Δ ≤ C7 * B ^ ((57 : ℝ) / 100000) :=
        pow_seven_omega_le hB hC_τ_pos hC_disc_pos hC_τ hΔ_pos hΔ_le
      have hrank := rankin_g_sum_bound hΔ_pos (Y := B ^ ((8 : ℝ) / 10)) (X := 2 * B)
        (Real.rpow_pos_of_pos hBpos _) (G := Gfin) (fun g hg => by
          have hf := Finset.mem_filter.mp hg
          exact ⟨(Finset.mem_Icc.mp hf.1).1, hf.2.1, hf.2.2.le⟩)
      have hYp : (B ^ ((8 : ℝ) / 10)) ^ (-((1 : ℝ) / 4)) = B ^ (-((2 : ℝ) / 10)) := by
        rw [← Real.rpow_mul hBpos.le]; norm_num
      have hrank' : ∑ g ∈ Gfin, ((g1Of Δ g : ℝ) ^ 2 * (g2Of Δ g : ℝ) ^ ((1 : ℝ) / 2))⁻¹ ≤
          4 * C7 * B ^ (-((2 : ℝ) / 10)) * B ^ ((57 : ℝ) / 100000) := by
        calc ∑ g ∈ Gfin, ((g1Of Δ g : ℝ) ^ 2 * (g2Of Δ g : ℝ) ^ ((1 : ℝ) / 2))⁻¹
            ≤ 4 * B ^ (-((2 : ℝ) / 10)) * (7 : ℝ) ^ smallOmega Δ := by rwa [← hYp]
          _ ≤ 4 * B ^ (-((2 : ℝ) / 10)) * (C7 * B ^ ((57 : ℝ) / 100000)) :=
              mul_le_mul_of_nonneg_left h7om
                (mul_nonneg (by norm_num) (Real.rpow_nonneg hBpos.le _))
          _ = 4 * C7 * B ^ (-((2 : ℝ) / 10)) * B ^ ((57 : ℝ) / 100000) := by ring
      have hterm : ∀ g ∈ Gfin, ((Fkg k g).card : ℝ) ≤
          C_τ ^ 2 * B ^ ((4 : ℝ) / 100000) *
            ((C0 : ℝ) ^ ((1 : ℝ) / 4) * L *
              ((g1Of Δ g : ℝ) ^ 2 * (g2Of Δ g : ℝ) ^ ((1 : ℝ) / 2))⁻¹ + 1) := by
        intro g hg
        have hg1 : 1 ≤ g := (Finset.mem_Icc.mp (Finset.mem_filter.mp hg).1).1
        rcases g1_g2_props hΔ_pos hg1 with ⟨ha1, hb1, hmul, hcop, _⟩
        have hgcd1 : Int.gcd (g1Of Δ g : ℤ) (quarticDisc (Fk k)) = 1 := by
          change (g1Of Δ g : ℤ).natAbs.gcd Δ = 1
          rw [Int.natAbs_natCast]
          exact hcop.gcd_eq_one
        have hcrt := quartic_crt_interval_count (Fk k) (hFk_ne k) (hFk_props k).1.le
          C0 hC0_pos (hFk_cont k hk) g (g1Of Δ g) (g2Of Δ g) ha1 hb1 hmul hgcd1
          (-Rs) L hL_nonneg (Set.Icc (-Rs) Rs) hJsub
        have hle_nc : ((Fkg k g).card : ℝ) ≤
            (Set.ncard {s : ℤ | (s : ℝ) ∈ Set.Icc (-Rs) Rs ∧ (g : ℤ) ^ 2 ∣ (Fk k).eval s} : ℝ) :=
          by exact_mod_cast hFkg_le_ncard k hk g hg
        rw [div_eq_mul_inv] at hcrt
        have hrhs_nn : 0 ≤ (C0 : ℝ) ^ ((1 : ℝ) / 4) * L *
            ((g1Of Δ g : ℝ) ^ 2 * (g2Of Δ g : ℝ) ^ ((1 : ℝ) / 2))⁻¹ + 1 :=
          add_nonneg (mul_nonneg hC0L_nn
            (inv_nonneg.mpr (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))))
            zero_le_one
        exact (hle_nc.trans hcrt).trans (mul_le_mul_of_nonneg_right (h4om g hg) hrhs_nn)
      calc ∑ g ∈ Gfin, ((Fkg k g).card : ℝ)
          ≤ ∑ g ∈ Gfin, C_τ ^ 2 * B ^ ((4 : ℝ) / 100000) *
              ((C0 : ℝ) ^ ((1 : ℝ) / 4) * L *
                ((g1Of Δ g : ℝ) ^ 2 * (g2Of Δ g : ℝ) ^ ((1 : ℝ) / 2))⁻¹ + 1) :=
            Finset.sum_le_sum hterm
        _ = C_τ ^ 2 * B ^ ((4 : ℝ) / 100000) *
              ((C0 : ℝ) ^ ((1 : ℝ) / 4) * L *
                (∑ g ∈ Gfin, ((g1Of Δ g : ℝ) ^ 2 * (g2Of Δ g : ℝ) ^ ((1 : ℝ) / 2))⁻¹) +
                (Gfin.card : ℝ)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
              Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ C_τ ^ 2 * B ^ ((4 : ℝ) / 100000) *
              ((C0 : ℝ) ^ ((1 : ℝ) / 4) * L *
                (4 * C7 * B ^ (-((2 : ℝ) / 10)) * B ^ ((57 : ℝ) / 100000)) + 2 * B) :=
            mul_le_mul_of_nonneg_left
              (add_le_add (mul_le_mul_of_nonneg_left hrank' hC0L_nn) hGfin_card) hpre_nn
    have hK1_le_3Rk : (K1.card : ℝ) ≤ 3 * Rk :=
      le_trans (by exact_mod_cast Finset.card_filter_le Kfin _) hKfin_card
    have ht1 : (K1.card : ℝ) * (C_τ ^ 2 * B ^ ((4 : ℝ) / 100000) *
        ((C0 : ℝ) ^ ((1 : ℝ) / 4) * L *
          (4 * C7 * B ^ (-((2 : ℝ) / 10)) * B ^ ((57 : ℝ) / 100000)))) ≤
        2304 * C7 * C_τ ^ 2 * B ^ ((284561 : ℝ) / 100000) := by
      have hKL : (K1.card : ℝ) * L ≤ 288 * B ^ ((303 : ℝ) / 100) :=
        (mul_le_mul_of_nonneg_right hK1_le_3Rk hL_nonneg).trans hprod_le
      have hfac_nn : 0 ≤ 4 * C7 * C_τ ^ 2 *
          (B ^ ((4 : ℝ) / 100000) * B ^ (-((2 : ℝ) / 10)) * B ^ ((57 : ℝ) / 100000)) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC7_nn) (sq_nonneg _))
          (mul_nonneg (mul_nonneg (Real.rpow_nonneg hBpos.le _) (Real.rpow_nonneg hBpos.le _))
            (Real.rpow_nonneg hBpos.le _))
      calc (K1.card : ℝ) * (C_τ ^ 2 * B ^ ((4 : ℝ) / 100000) *
            ((C0 : ℝ) ^ ((1 : ℝ) / 4) * L *
              (4 * C7 * B ^ (-((2 : ℝ) / 10)) * B ^ ((57 : ℝ) / 100000))))
          = 4 * C7 * C_τ ^ 2 * (B ^ ((4 : ℝ) / 100000) * B ^ (-((2 : ℝ) / 10)) *
              B ^ ((57 : ℝ) / 100000)) * ((C0 : ℝ) ^ ((1 : ℝ) / 4) * ((K1.card : ℝ) * L)) := by
            ring
        _ ≤ 4 * C7 * C_τ ^ 2 * (B ^ ((4 : ℝ) / 100000) * B ^ (-((2 : ℝ) / 10)) *
              B ^ ((57 : ℝ) / 100000)) *
              ((2 * B ^ ((15 : ℝ) / 1000)) * (288 * B ^ ((303 : ℝ) / 100))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hC0_le hKL (mul_nonneg (Nat.cast_nonneg _) hL_nonneg)
                (mul_nonneg (by norm_num) (Real.rpow_nonneg hBpos.le _))) hfac_nn
        _ = 2304 * C7 * C_τ ^ 2 *
              (B ^ ((4 : ℝ) / 100000) * B ^ (-((2 : ℝ) / 10)) * B ^ ((57 : ℝ) / 100000) *
                B ^ ((15 : ℝ) / 1000) * B ^ ((303 : ℝ) / 100)) := by ring
        _ = 2304 * C7 * C_τ ^ 2 * B ^ ((284561 : ℝ) / 100000) := by
            rw [← Real.rpow_add hBpos, ← Real.rpow_add hBpos, ← Real.rpow_add hBpos,
              ← Real.rpow_add hBpos,
              show (4 : ℝ) / 100000 + -((2 : ℝ) / 10) + 57 / 100000 + 15 / 1000 + 303 / 100 =
                284561 / 100000 by norm_num]
    have ht2 : (K1.card : ℝ) * (C_τ ^ 2 * B ^ ((4 : ℝ) / 100000) * (2 * B)) ≤
        72 * C_τ ^ 2 * B ^ ((284561 : ℝ) / 100000) := by
      calc (K1.card : ℝ) * (C_τ ^ 2 * B ^ ((4 : ℝ) / 100000) * (2 * B))
          ≤ (36 * B ^ ((1515 : ℝ) / 1000)) * (C_τ ^ 2 * B ^ ((4 : ℝ) / 100000) * (2 * B)) :=
            mul_le_mul_of_nonneg_right (hK1_le_3Rk.trans h3Rk_le)
              (mul_nonneg hpre_nn (by linarith only [hBpos]))
        _ = 72 * C_τ ^ 2 * (B ^ ((1515 : ℝ) / 1000) * B ^ ((4 : ℝ) / 100000) * B ^ (1 : ℝ)) := by
            rw [Real.rpow_one]; ring
        _ = 72 * C_τ ^ 2 * B ^ ((251504 : ℝ) / 100000) := by
            rw [← Real.rpow_add hBpos, ← Real.rpow_add hBpos,
              show (1515 : ℝ) / 1000 + 4 / 100000 + 1 = 251504 / 100000 by norm_num]
        _ ≤ 72 * C_τ ^ 2 * B ^ ((284561 : ℝ) / 100000) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num))
              (mul_nonneg (by norm_num) (sq_nonneg _))
    calc ∑ k ∈ K1, ∑ g ∈ Gfin, ((Fkg k g).card : ℝ)
        ≤ ∑ _k ∈ K1, C_τ ^ 2 * B ^ ((4 : ℝ) / 100000) *
            ((C0 : ℝ) ^ ((1 : ℝ) / 4) * L *
              (4 * C7 * B ^ (-((2 : ℝ) / 10)) * B ^ ((57 : ℝ) / 100000)) + 2 * B) :=
          Finset.sum_le_sum hper_k
      _ = (K1.card : ℝ) * (C_τ ^ 2 * B ^ ((4 : ℝ) / 100000) *
            ((C0 : ℝ) ^ ((1 : ℝ) / 4) * L *
              (4 * C7 * B ^ (-((2 : ℝ) / 10)) * B ^ ((57 : ℝ) / 100000)))) +
          (K1.card : ℝ) * (C_τ ^ 2 * B ^ ((4 : ℝ) / 100000) * (2 * B)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (2304 * C7 + 72) * C_τ ^ 2 * B ^ ((284561 : ℝ) / 100000) := by linarith only [ht1, ht2]
  have hcast : (F.card : ℝ) ≤ ∑ k ∈ Kfin, ∑ g ∈ Gfin, ((Fkg k g).card : ℝ) := by
    have := Nat.cast_le (α := ℝ).mpr hF_card_nat
    simpa only [Nat.cast_sum] using this
  have hsplit : ∑ k ∈ Kfin, ∑ g ∈ Gfin, ((Fkg k g).card : ℝ) =
      ∑ k ∈ K0, ∑ g ∈ Gfin, ((Fkg k g).card : ℝ) +
        ∑ k ∈ K1, ∑ g ∈ Gfin, ((Fkg k g).card : ℝ) := by
    have h := Finset.sum_filter_add_sum_filter_not Kfin
      (fun k => quarticDisc (Fk k) = 0)
      (fun k => ∑ g ∈ Gfin, ((Fkg k g).card : ℝ))
    rw [← h]
  calc (F.card : ℝ)
      ≤ ∑ k ∈ Kfin, ∑ g ∈ Gfin, ((Fkg k g).card : ℝ) := hcast
    _ = ∑ k ∈ K0, ∑ g ∈ Gfin, ((Fkg k g).card : ℝ) +
          ∑ k ∈ K1, ∑ g ∈ Gfin, ((Fkg k g).card : ℝ) := hsplit
    _ ≤ (656 + 2304 * C7) * C_τ ^ 2 * B ^ ((284561 : ℝ) / 100000) := by
        linarith only [hsum_K0, hsum_K1]

theorem m1_zero_subcase2b :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, (10 : ℝ) ^ 10 ≤ B →
      Set.Finite
          {t : M1ZeroTuple |
            IsM1ZeroPart2 B t ∧ B ^ ((8 : ℝ) / 10) < (t.g : ℝ) ∧ (t.g : ℝ) < 2 * B} ∧
        (Set.ncard
          {t : M1ZeroTuple |
            IsM1ZeroPart2 B t ∧ B ^ ((8 : ℝ) / 10) < (t.g : ℝ) ∧ (t.g : ℝ) < 2 * B} : ℝ) ≤
          C * B ^ ((39 : ℝ) / 10) := by
  classical
  rcases tau_le_const_mul_rpow ((1 : ℝ) / 100000) (by norm_num) with ⟨C_τ, hC_τ_pos, hC_τ⟩
  rcases m1_zero_Fk_disc_exact.2 with ⟨C_disc, hC_disc_pos, hC_disc⟩
  let C_fib : ℝ := (656 + 2304 * (C_τ * C_disc ^ ((1 : ℝ) / 100000)) ^ 3) * C_τ ^ 2
  have hC_fib_pos : 0 < C_fib :=
    mul_pos (add_pos (by norm_num)
      (mul_pos (by norm_num) (pow_pos (mul_pos hC_τ_pos (Real.rpow_pos_of_pos hC_disc_pos _)) 3)))
      (pow_pos hC_τ_pos 2)
  refine ⟨54 * C_τ * C_fib, mul_pos (mul_pos (by norm_num) hC_τ_pos) hC_fib_pos, fun B hB => ?_⟩
  have hBpos : 0 < B := by linarith [show (0 : ℝ) < (10 : ℝ) ^ 10 by norm_num]
  have hB1 : 1 ≤ B := by linarith [show (1 : ℝ) ≤ (10 : ℝ) ^ 10 by norm_num]
  have hS_fin : Set.Finite (sub2bSet B) := sub2b_finite hB
  refine ⟨hS_fin, ?_⟩
  let Sfin : Finset M1ZeroTuple := hS_fin.toFinset
  change (Set.ncard (sub2bSet B) : ℝ) ≤ _
  rw [show Set.ncard (sub2bSet B) = Sfin.card by
    rw [← Set.ncard_coe_finset Sfin]
    congr 1
    exact hS_fin.coe_toFinset.symm]
  let Mr : ℕ := Nat.floor (B ^ ((1 : ℝ) / 100))
  let R1 : Finset ℤ := Finset.Icc (-(Mr : ℤ)) (Mr : ℤ)
  let Rfin : Finset (ℤ × ℤ × ℤ) := R1 ×ˢ R1 ×ˢ R1
  let DHfin : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 (Nat.floor (2 * B ^ ((101 : ℝ) / 100))) ×ˢ
      Finset.Icc 1 (Nat.floor (B ^ ((1 : ℝ) / 100)))).filter (fun dh =>
      dh.2 ∣ dh.1 ∧
      B ^ ((98 : ℝ) / 100) < (dh.1 : ℝ) ∧
      (dh.1 : ℝ) < 2 * B ^ ((101 : ℝ) / 100) ∧
      (dh.2 : ℝ) ≤ B ^ ((1 : ℝ) / 100) ∧
      ¬ (2 ∣ d2Of dh.1 dh.2) ∧
      Set.ncard {lam : ZMod (d2Of dh.1 dh.2) | lam ^ 2 + lam + 1 = 0} ≤
        2 ^ smallOmega (d2Of dh.1 dh.2))
  let Fiber : ℤ × ℤ × ℤ → ℕ × ℕ → ℕ → Finset M1ZeroTuple := fun r dh l =>
    Sfin.filter (fun t =>
      (t.r2, t.r3, t.r4) = r ∧ t.d' = dh.1 ∧ t.h = dh.2 ∧
      ![t.Z2', t.Z3'] ∈ m1ZeroLattice (d2Of dh.1 dh.2) (l : ℤ))
  have hS_sub : Sfin ⊆ Rfin.biUnion (fun r => DHfin.biUnion (fun dh =>
      (lamFin (d2Of dh.1 dh.2)).biUnion (fun l => Fiber r dh l))) := by
    intro t ht
    have ht_sub : t ∈ sub2bSet B := hS_fin.mem_toFinset.mp ht
    have hp := sub2b_tuple_props hB ht_sub
    rcases hp.2.2.2.2 with ⟨l, hl_mem, hl_lat⟩
    rw [Finset.mem_biUnion]
    refine ⟨(t.r2, t.r3, t.r4), ?_, Finset.mem_biUnion.mpr ⟨(t.d', t.h), ?_,
      Finset.mem_biUnion.mpr ⟨l, hl_mem, ?_⟩⟩⟩
    · simp only [Rfin, R1, Mr, Finset.mem_product]
      exact ⟨int_mem_Icc_floor hp.1.1, int_mem_Icc_floor hp.1.2.1, int_mem_Icc_floor hp.1.2.2.1⟩
    · simp only [DHfin, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨ht_sub.1.1.1.d'_pos, Nat.le_floor hp.2.1.2.le⟩,
          ⟨hp.2.2.1.1, Nat.le_floor hp.2.2.1.2.1⟩⟩,
        hp.2.2.1.2.2.1, hp.2.1.1, hp.2.1.2, hp.2.2.1.2.1, hp.2.2.1.2.2.2.1, hp.2.2.1.2.2.2.2⟩
    · exact Finset.mem_filter.mpr ⟨ht, rfl, rfl, rfl, hl_lat⟩
  have hS_nat : Sfin.card ≤ ∑ r ∈ Rfin, ∑ dh ∈ DHfin, ∑ l ∈ lamFin (d2Of dh.1 dh.2),
      (Fiber r dh l).card := by
    calc Sfin.card
        ≤ (Rfin.biUnion (fun r => DHfin.biUnion (fun dh =>
            (lamFin (d2Of dh.1 dh.2)).biUnion (fun l => Fiber r dh l)))).card :=
          Finset.card_le_card hS_sub
      _ ≤ ∑ r ∈ Rfin, (DHfin.biUnion (fun dh =>
            (lamFin (d2Of dh.1 dh.2)).biUnion (fun l => Fiber r dh l))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ r ∈ Rfin, ∑ dh ∈ DHfin,
            ((lamFin (d2Of dh.1 dh.2)).biUnion (fun l => Fiber r dh l)).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
      _ ≤ ∑ r ∈ Rfin, ∑ dh ∈ DHfin, ∑ l ∈ lamFin (d2Of dh.1 dh.2), (Fiber r dh l).card :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
  have hR_card : (Rfin.card : ℝ) ≤ 27 * B ^ ((3 : ℝ) / 100) := by
    have hR1 : (R1.card : ℝ) ≤ 3 * B ^ ((1 : ℝ) / 100) := by
      have h1 : (R1.card : ℝ) = 2 * (Mr : ℝ) + 1 := by exact_mod_cast card_Icc_symm Mr
      have h2 : (Mr : ℝ) ≤ B ^ ((1 : ℝ) / 100) := Nat.floor_le (Real.rpow_nonneg hBpos.le _)
      have h3 : (1 : ℝ) ≤ B ^ ((1 : ℝ) / 100) := Real.one_le_rpow hB1 (by norm_num)
      linarith only [h1, h2, h3]
    have hcard : (Rfin.card : ℝ) = (R1.card : ℝ) ^ 3 := by
      simp only [Rfin, Finset.card_product, Nat.cast_mul]; ring
    rw [hcard]
    calc (R1.card : ℝ) ^ 3 ≤ (3 * B ^ ((1 : ℝ) / 100)) ^ 3 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hR1 3
      _ = 27 * B ^ ((3 : ℝ) / 100) := by
          rw [mul_pow, rpow_pow_nat hBpos.le,
            show ((1 : ℝ) / 100) * (3 : ℕ) = 3 / 100 by norm_num]
          ring
  have hDH_card : (DHfin.card : ℝ) ≤ 2 * B ^ ((102 : ℝ) / 100) := by
    have h1 : DHfin.card ≤
        Nat.floor (2 * B ^ ((101 : ℝ) / 100)) * Nat.floor (B ^ ((1 : ℝ) / 100)) := by
      calc DHfin.card
          ≤ (Finset.Icc 1 (Nat.floor (2 * B ^ ((101 : ℝ) / 100))) ×ˢ
              Finset.Icc 1 (Nat.floor (B ^ ((1 : ℝ) / 100)))).card := Finset.card_filter_le _ _
        _ = Nat.floor (2 * B ^ ((101 : ℝ) / 100)) * Nat.floor (B ^ ((1 : ℝ) / 100)) := by
            simp only [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel]
    calc (DHfin.card : ℝ)
        ≤ (Nat.floor (2 * B ^ ((101 : ℝ) / 100)) : ℝ) * (Nat.floor (B ^ ((1 : ℝ) / 100)) : ℝ) := by
          exact_mod_cast h1
      _ ≤ (2 * B ^ ((101 : ℝ) / 100)) * B ^ ((1 : ℝ) / 100) :=
          mul_le_mul (Nat.floor_le (mul_nonneg (by norm_num) (Real.rpow_nonneg hBpos.le _)))
            (Nat.floor_le (Real.rpow_nonneg hBpos.le _))
            (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (Real.rpow_nonneg hBpos.le _))
      _ = 2 * B ^ ((102 : ℝ) / 100) := by
          rw [mul_assoc, ← Real.rpow_add hBpos,
            show (101 : ℝ) / 100 + 1 / 100 = 102 / 100 by norm_num]
  have hLam_card : ∀ dh ∈ DHfin,
      ((lamFin (d2Of dh.1 dh.2)).card : ℝ) ≤ C_τ * B ^ ((2 : ℝ) / 100000) := by
    intro dh hdh
    rcases Finset.mem_filter.mp hdh with ⟨hmem, hdvd, _, hd'_lt, _, _, hncard⟩
    rcases Finset.mem_product.mp hmem with ⟨hd1, hh1⟩
    have hd'_pos : 1 ≤ dh.1 := (Finset.mem_Icc.mp hd1).1
    have hh_pos : 1 ≤ dh.2 := (Finset.mem_Icc.mp hh1).1
    rcases dh_identities hd'_pos hh_pos hdvd with ⟨hgh_pos, hd2_pos, _, hd'_eq, _⟩
    set d2 := d2Of dh.1 dh.2
    have h1 : (lamFin d2).card ≤ tau d2 := by
      have h2 := pow_omega_le_tau_pow.1 d2 2 1 hd2_pos (by norm_num) (by norm_num)
      rw [pow_one] at h2
      exact ((lamFin_card_le hd2_pos).trans hncard).trans h2
    have hd2_le_d' : d2 ≤ dh.1 := by
      rw [hd'_eq]
      have hmul_pos : 1 ≤ dh.2 * ghOf dh.1 dh.2 := Nat.succ_le_of_lt (by positivity)
      calc d2 = 1 * d2 := (one_mul _).symm
        _ ≤ (dh.2 * ghOf dh.1 dh.2) * d2 := Nat.mul_le_mul_right d2 hmul_pos
    have hd2_le_sq : (d2 : ℝ) ≤ B ^ (2 : ℝ) :=
      ((Nat.cast_le (α := ℝ).mpr hd2_le_d').trans hd'_lt.le).trans (two_mul_B_pow_le_B_sq hB)
    calc ((lamFin d2).card : ℝ) ≤ (tau d2 : ℝ) := by exact_mod_cast h1
      _ ≤ C_τ * (d2 : ℝ) ^ ((1 : ℝ) / 100000) := hC_τ d2 hd2_pos
      _ ≤ C_τ * (B ^ (2 : ℝ)) ^ ((1 : ℝ) / 100000) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg d2) hd2_le_sq (by norm_num)) hC_τ_pos.le
      _ = C_τ * B ^ ((2 : ℝ) / 100000) := by
          rw [← Real.rpow_mul hBpos.le,
            show (2 : ℝ) * ((1 : ℝ) / 100000) = 2 / 100000 by norm_num]
  have hfib_le : ∀ r ∈ Rfin, ∀ dh ∈ DHfin, ∀ l ∈ lamFin (d2Of dh.1 dh.2),
      ((Fiber r dh l).card : ℝ) ≤ C_fib * B ^ ((284561 : ℝ) / 100000) := by
    intro r _ dh hdh l hl
    rcases Finset.mem_filter.mp hdh with ⟨hmem, hdvd, hd'_gt, hd'_lt, hh_le, hd2_odd, _⟩
    rcases Finset.mem_product.mp hmem with ⟨hd1, hh1⟩
    exact fiber_card_bound hB hC_τ_pos hC_disc_pos hC_τ hC_disc r
      (Finset.mem_Icc.mp hd1).1 (Finset.mem_Icc.mp hh1).1 hdvd
      hd'_gt hd'_lt hh_le hd2_odd hl (Fiber r dh l) (fun t ht => by
        rcases Finset.mem_filter.mp ht with ⟨htS, hr, hd', hh, hlat⟩
        exact ⟨hS_fin.mem_toFinset.mp htS, hr, hd', hh, hlat⟩)
  have hfib_nn : 0 ≤ C_fib * B ^ ((284561 : ℝ) / 100000) :=
    mul_nonneg hC_fib_pos.le (Real.rpow_nonneg hBpos.le _)
  have hlam_nn : 0 ≤ C_τ * B ^ ((2 : ℝ) / 100000) :=
    mul_nonneg hC_τ_pos.le (Real.rpow_nonneg hBpos.le _)
  calc (Sfin.card : ℝ)
      ≤ ∑ r ∈ Rfin, ∑ dh ∈ DHfin, ∑ l ∈ lamFin (d2Of dh.1 dh.2), ((Fiber r dh l).card : ℝ) := by
        have := Nat.cast_le (α := ℝ).mpr hS_nat
        simpa only [Nat.cast_sum] using this
    _ ≤ ∑ _r ∈ Rfin, ∑ dh ∈ DHfin, ∑ _l ∈ lamFin (d2Of dh.1 dh.2),
          (C_fib * B ^ ((284561 : ℝ) / 100000)) :=
        Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun dh hdh =>
          Finset.sum_le_sum fun l hl => hfib_le r hr dh hdh l hl
    _ = (Rfin.card : ℝ) * ∑ dh ∈ DHfin,
          ((lamFin (d2Of dh.1 dh.2)).card : ℝ) * (C_fib * B ^ ((284561 : ℝ) / 100000)) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Rfin.card : ℝ) * ∑ _dh ∈ DHfin,
          (C_τ * B ^ ((2 : ℝ) / 100000)) * (C_fib * B ^ ((284561 : ℝ) / 100000)) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun dh hdh =>
            mul_le_mul_of_nonneg_right (hLam_card dh hdh) hfib_nn)
          (Nat.cast_nonneg _)
    _ = (Rfin.card : ℝ) * ((DHfin.card : ℝ) *
          ((C_τ * B ^ ((2 : ℝ) / 100000)) * (C_fib * B ^ ((284561 : ℝ) / 100000)))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (27 * B ^ ((3 : ℝ) / 100)) * ((2 * B ^ ((102 : ℝ) / 100)) *
          ((C_τ * B ^ ((2 : ℝ) / 100000)) * (C_fib * B ^ ((284561 : ℝ) / 100000)))) :=
        mul_le_mul hR_card (mul_le_mul_of_nonneg_right hDH_card (mul_nonneg hlam_nn hfib_nn))
          (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hlam_nn hfib_nn))
          (mul_nonneg (by norm_num) (Real.rpow_nonneg hBpos.le _))
    _ = 54 * C_τ * C_fib * (B ^ ((3 : ℝ) / 100) * B ^ ((102 : ℝ) / 100) *
          B ^ ((2 : ℝ) / 100000) * B ^ ((284561 : ℝ) / 100000)) := by ring
    _ = 54 * C_τ * C_fib * B ^ ((389563 : ℝ) / 100000) := by
        rw [← Real.rpow_add hBpos, ← Real.rpow_add hBpos, ← Real.rpow_add hBpos,
          show (3 : ℝ) / 100 + 102 / 100 + 2 / 100000 + 284561 / 100000 =
            389563 / 100000 by norm_num]
    _ ≤ 54 * C_τ * C_fib * B ^ ((39 : ℝ) / 10) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num))
          (mul_nonneg (mul_nonneg (by norm_num) hC_τ_pos.le) hC_fib_pos.le)

end Cl3SecondMoment
end
