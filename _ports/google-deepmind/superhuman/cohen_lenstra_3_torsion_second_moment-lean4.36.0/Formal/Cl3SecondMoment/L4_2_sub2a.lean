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
import Formal.Cl3SecondMoment.L2_5_4
import Formal.Cl3SecondMoment.L4_2_step1
import Formal.Cl3SecondMoment.L4_2_recovery_lat
import Formal.Cl3SecondMoment.L4_2_mink_Fk
import Formal.Cl3SecondMoment.D_cl_torsion
import Formal.Cl3SecondMoment.D_ideal_prim_conj
import Formal.Cl3SecondMoment.D_imag_quad
import Formal.Cl3SecondMoment.D_lattice_geom
import Formal.Cl3SecondMoment.D_minkowski_red_ideal
import Formal.Cl3SecondMoment.D_neg_fund_disc
import Formal.Cl3SecondMoment.D_rank2_datum
import Formal.Cl3SecondMoment.D_rank2_pair

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private def d1Of (d' h : ℕ) : ℕ :=
  d' / h

private def ghOf (d' h : ℕ) : ℕ :=
  Nat.gcd h (d1Of d' h)

private def h1Of (d' h : ℕ) : ℕ :=
  h / ghOf d' h

private def d2Of (d' h : ℕ) : ℕ :=
  d1Of d' h / ghOf d' h

private def H0Of (d' h : ℕ) : ℕ :=
  d' ^ 2 / h

private def ValidDHL (d' h l : ℕ) : Prop :=
  1 ≤ d' ∧ h ∣ d' ∧ l < d2Of d' h ∧ d2Of d' h ∣ l ^ 2 + l + 1

private lemma sq_pos_of_one_le_abs {x : ℤ} (hx : 1 ≤ |x|) : 0 < x ^ 2 := by
  have hne : x ≠ 0 := by
    rintro rfl
    simp at hx
  exact sq_pos_of_ne_zero hne

private lemma dhl_arith {d' h : ℕ} (hd' : 1 ≤ d') (hh_dvd : h ∣ d') :
    1 ≤ h ∧
      1 ≤ d1Of d' h ∧
      1 ≤ ghOf d' h ∧
      ghOf d' h ∣ h ∧
      ghOf d' h ≤ h ∧
      1 ≤ d2Of d' h ∧
      d' = h * ghOf d' h * d2Of d' h ∧
      d2Of d' h ∣ d' ∧
      H0Of d' h = h * ghOf d' h ^ 2 * d2Of d' h ^ 2 ∧
      (H0Of d' h : ℝ) = (d' : ℝ) ^ 2 / (h : ℝ) := by
  have hh_pos : 1 ≤ h := by
    by_contra h0
    have hz : h = 0 := by omega
    subst hz
    rw [zero_dvd_iff] at hh_dvd
    omega
  have hd1_mul : h * d1Of d' h = d' := Nat.mul_div_cancel' hh_dvd
  have hd1_pos : 1 ≤ d1Of d' h := by
    by_contra h0
    have hz : d1Of d' h = 0 := by omega
    rw [hz, mul_zero] at hd1_mul
    omega
  have hgh_pos : 1 ≤ ghOf d' h := Nat.gcd_pos_of_pos_left (d1Of d' h) hh_pos
  have hgh_dvd_h : ghOf d' h ∣ h := Nat.gcd_dvd_left h (d1Of d' h)
  have hgh_dvd_d1 : ghOf d' h ∣ d1Of d' h := Nat.gcd_dvd_right h (d1Of d' h)
  have hgh_le_h : ghOf d' h ≤ h := Nat.le_of_dvd hh_pos hgh_dvd_h
  have hd2_mul : ghOf d' h * d2Of d' h = d1Of d' h := Nat.mul_div_cancel' hgh_dvd_d1
  have hd'_eq : d' = h * ghOf d' h * d2Of d' h := by
    rw [mul_assoc, hd2_mul, hd1_mul]
  have hd2_pos : 1 ≤ d2Of d' h := by
    by_contra h0
    have hz : d2Of d' h = 0 := by omega
    rw [hz, mul_zero] at hd'_eq
    omega
  have hd2_dvd : d2Of d' h ∣ d' :=
    ⟨h * ghOf d' h, hd'_eq.trans (mul_comm _ _)⟩
  have hH0_eq : H0Of d' h = h * ghOf d' h ^ 2 * d2Of d' h ^ 2 := by
    unfold H0Of
    have hsq : d' ^ 2 = h * (h * ghOf d' h ^ 2 * d2Of d' h ^ 2) := by
      calc d' ^ 2 = (h * ghOf d' h * d2Of d' h) ^ 2 := by rw [← hd'_eq]
        _ = h * (h * ghOf d' h ^ 2 * d2Of d' h ^ 2) := by ring
    rw [hsq, Nat.mul_div_cancel_left _ hh_pos]
  have hH0_real : (H0Of d' h : ℝ) = (d' : ℝ) ^ 2 / (h : ℝ) := by
    have hmul : h * H0Of d' h = d' ^ 2 :=
      Nat.mul_div_cancel' (dvd_pow hh_dvd (by decide : 2 ≠ 0))
    have hh_ne : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [eq_div_iff hh_ne]
    exact_mod_cast (mul_comm (H0Of d' h) h).trans hmul
  exact ⟨hh_pos, hd1_pos, hgh_pos, hgh_dvd_h, hgh_le_h, hd2_pos, hd'_eq, hd2_dvd, hH0_eq, hH0_real⟩

private structure MinkData (d2 h gh h1 d' H0 : ℕ) (lam : ℤ) where
  a1 : ℤ
  b1 : ℤ
  a2 : ℤ
  b2 : ℤ
  h_basis : ∀ v : Fin 2 → ℤ, v ∈ m1ZeroLattice d2 lam →
    ∃! sk : ℤ × ℤ, v = sk.1 • (![a1, b1] : Fin 2 → ℤ) + sk.2 • (![a2, b2] : Fin 2 → ℤ)
  h_det : a1 * b2 - a2 * b1 = (d2 : ℤ)
  h_N1_le_N2 : Real.sqrt ((a1 : ℝ) ^ 2 + (b1 : ℝ) ^ 2) ≤ Real.sqrt ((a2 : ℝ) ^ 2 + (b2 : ℝ) ^ 2)
  h_N2_le : Real.sqrt ((a2 : ℝ) ^ 2 + (b2 : ℝ) ^ 2) ≤ Real.sqrt 2 * Real.sqrt (d2 : ℝ)
  h_k_bound : ∀ Z2' Z3' s k : ℤ,
    (![Z2', Z3'] : Fin 2 → ℤ) =
      s • (![a1, b1] : Fin 2 → ℤ) + k • (![a2, b2] : Fin 2 → ℤ) →
    0 < Z2' → 0 < Z3' → Z2' + Z3' < (H0 : ℤ) →
    Nat.gcd (Nat.gcd Z2'.natAbs Z3'.natAbs) d2 = 1 →
    |(k : ℝ)| < 2 * (H0 : ℝ) / Real.sqrt ((a2 : ℝ) ^ 2 + (b2 : ℝ) ^ 2)
  h_deg : ∀ k : ℤ, (m1ZeroQuartic d2 h gh a1 b1 a2 b2 k).natDegree = 4
  h_poly_eq : ∀ k : ℤ, ∀ Z2 Z3 Z4 S2 : Polynomial ℤ,
    Z2 = Polynomial.C (h : ℤ) * (Polynomial.C a1 * Polynomial.X + Polynomial.C (a2 * k)) →
    Z3 = Polynomial.C (h : ℤ) * (Polynomial.C b1 * Polynomial.X + Polynomial.C (b2 * k)) →
    Z4 = Polynomial.C ((d' : ℤ) ^ 2) - Z2 - Z3 →
    S2 = Z2 * Z3 + Z2 * Z4 + Z3 * Z4 →
    Polynomial.C ((d' : ℤ) ^ 2) * m1ZeroQuartic d2 h gh a1 b1 a2 b2 k =
      Polynomial.C (4 * (d' : ℤ) ^ 2) * Z2 * Z3 * Z4 - S2 ^ 2
  h_lead_eq : ∀ k : ℤ,
    (m1ZeroQuartic d2 h gh a1 b1 a2 b2 k).leadingCoeff =
      (m1ZeroQuartic d2 h gh a1 b1 a2 b2 k).coeff 4
  h_lead_pos : 0 < (h : ℝ) ^ 4 * ((a1 : ℝ) ^ 2 + (b1 : ℝ) ^ 2) ^ 2 / (4 * (d' : ℝ) ^ 2)
  h_lead_ge : ∀ k : ℤ,
    (h : ℝ) ^ 4 * ((a1 : ℝ) ^ 2 + (b1 : ℝ) ^ 2) ^ 2 / (4 * (d' : ℝ) ^ 2) ≤
      |((m1ZeroQuartic d2 h gh a1 b1 a2 b2 k).coeff 4 : ℝ)|

private lemma nonempty_minkData {d' h l : ℕ} (hv : ValidDHL d' h l) :
    Nonempty (MinkData (d2Of d' h) h (ghOf d' h) (h1Of d' h) d' (H0Of d' h) (l : ℤ)) := by
  obtain ⟨hh_pos, _, hgh_pos, hgh_dvd, _, hd2_pos, hd'_eq, _, _, _⟩ := dhl_arith hv.1 hv.2.1
  have hlam : Int.ModEq (d2Of d' h : ℤ) ((l : ℤ) ^ 2 + (l : ℤ) + 1) 0 := by
    rw [Int.modEq_zero_iff_dvd]
    exact_mod_cast hv.2.2.2
  obtain ⟨a1, b1, a2, b2, _, _, _, h1, h2, _, h4⟩ :=
    m1_zero_quartic_poly (d2Of d' h) h (ghOf d' h) (h1Of d' h) d' (H0Of d' h) (l : ℤ)
      hd2_pos hh_pos hgh_pos hgh_dvd rfl hd'_eq rfl hlam
  exact ⟨{
    a1 := a1
    b1 := b1
    a2 := a2
    b2 := b2
    h_basis := h1.2.2.1
    h_det := h1.2.2.2.1
    h_N1_le_N2 := h1.2.2.2.2.2.2.1
    h_N2_le := h1.2.2.2.2.2.2.2
    h_k_bound := fun Z2' Z3' s k heq hz2 hz3 hsum hgcd =>
      (h2 Z2' Z3' s k heq hz2 hz3 hsum hgcd).2.1
    h_deg := fun k => (h4 k).1
    h_poly_eq := fun k => (h4 k).2.1
    h_lead_eq := fun k => (h4 k).2.2.1.trans (h4 k).2.2.2.1.symm
    h_lead_pos := (h4 0).2.2.2.2.1
    h_lead_ge := fun k => (h4 k).2.2.2.2.2.1
  }⟩

private def chooseMinkData (d' h l : ℕ) (hv : ValidDHL d' h l) :
    MinkData (d2Of d' h) h (ghOf d' h) (h1Of d' h) d' (H0Of d' h) (l : ℤ) :=
  Classical.choice (nonempty_minkData hv)

private lemma part2_d'_lt {B : ℝ} {t : M1ZeroTuple}
    (hB : (10 : ℝ) ^ 10 ≤ B) (ht : IsM1ZeroPart2 B t) :
    (t.d' : ℝ) < 2 * B ^ ((101 : ℝ) / 100) := by
  have hB_pos : 0 < B := by positivity
  have hr_abs : |((t.r2 * t.r3 * t.r4 : ℤ) : ℝ)| ≤ B ^ ((1 : ℝ) / 100) := ht.2.1
  have hr_sq : (t.r2 : ℝ) ^ 2 * (t.r3 : ℝ) ^ 2 * (t.r4 : ℝ) ^ 2 ≤ B ^ ((2 : ℝ) / 100) := by
    have h1 : |((t.r2 * t.r3 * t.r4 : ℤ) : ℝ)| ^ 2 ≤ (B ^ ((1 : ℝ) / 100)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hr_abs 2
    rw [sq_abs] at h1
    have h2 : (B ^ ((1 : ℝ) / 100)) ^ 2 = B ^ ((2 : ℝ) / 100) := by
      rw [← Real.rpow_natCast (B ^ _), ← Real.rpow_mul hB_pos.le]
      norm_num
    have h3 : ((t.r2 * t.r3 * t.r4 : ℤ) : ℝ) ^ 2 =
        (t.r2 : ℝ) ^ 2 * (t.r3 : ℝ) ^ 2 * (t.r4 : ℝ) ^ 2 := by
      push_cast
      ring
    linarith only [h1, h2, h3]
  have hr2_ge : (1 : ℝ) ≤ (t.r2 : ℝ) ^ 2 := by
    have h : (1 : ℝ) ≤ |(t.r2 : ℝ)| := by exact_mod_cast ht.1.1.r2_abs_ge_one
    nlinarith only [h, sq_abs (t.r2 : ℝ)]
  have hr3_ge : (1 : ℝ) ≤ (t.r3 : ℝ) ^ 2 := by
    have h : (1 : ℝ) ≤ |(t.r3 : ℝ)| := by exact_mod_cast ht.1.1.r3_abs_ge_one
    nlinarith only [h, sq_abs (t.r3 : ℝ)]
  have hr4_ge : (1 : ℝ) ≤ (t.r4 : ℝ) ^ 2 := by
    have h : (1 : ℝ) ≤ |(t.r4 : ℝ)| := by exact_mod_cast ht.1.1.r4_abs_ge_one
    nlinarith only [h, sq_abs (t.r4 : ℝ)]
  have hB_exp : B ^ ((2 : ℝ) / 100) * B ^ 2 = B ^ ((202 : ℝ) / 100) := by
    rw [← Real.rpow_natCast B 2, ← Real.rpow_add hB_pos]
    norm_num
  have hZ2_lt : (t.Z2 : ℝ) < B ^ ((202 : ℝ) / 100) := by
    have hdef : (t.Z2 : ℝ) = (t.r3 : ℝ) ^ 2 * (t.r4 : ℝ) ^ 2 * (t.y2 : ℝ) := by
      unfold M1ZeroTuple.Z2; push_cast; rfl
    have hprod_pos : 0 < (t.r3 : ℝ) ^ 2 * (t.r4 : ℝ) ^ 2 := by positivity
    have hprod_le : (t.r3 : ℝ) ^ 2 * (t.r4 : ℝ) ^ 2 ≤ B ^ ((2 : ℝ) / 100) := by
      nlinarith only [hr_sq, hr2_ge, hprod_pos]
    calc (t.Z2 : ℝ) = (t.r3 : ℝ) ^ 2 * (t.r4 : ℝ) ^ 2 * (t.y2 : ℝ) := hdef
      _ < (t.r3 : ℝ) ^ 2 * (t.r4 : ℝ) ^ 2 * B ^ 2 :=
        mul_lt_mul_of_pos_left ht.1.1.y2_lt hprod_pos
      _ ≤ B ^ ((2 : ℝ) / 100) * B ^ 2 :=
        mul_le_mul_of_nonneg_right hprod_le (by positivity)
      _ = B ^ ((202 : ℝ) / 100) := hB_exp
  have hZ3_lt : (t.Z3 : ℝ) < B ^ ((202 : ℝ) / 100) := by
    have hdef : (t.Z3 : ℝ) = (t.r2 : ℝ) ^ 2 * (t.r4 : ℝ) ^ 2 * (t.y3 : ℝ) := by
      unfold M1ZeroTuple.Z3; push_cast; rfl
    have hprod_pos : 0 < (t.r2 : ℝ) ^ 2 * (t.r4 : ℝ) ^ 2 := by positivity
    have hprod_le : (t.r2 : ℝ) ^ 2 * (t.r4 : ℝ) ^ 2 ≤ B ^ ((2 : ℝ) / 100) := by
      nlinarith only [hr_sq, hr3_ge, hprod_pos]
    calc (t.Z3 : ℝ) = (t.r2 : ℝ) ^ 2 * (t.r4 : ℝ) ^ 2 * (t.y3 : ℝ) := hdef
      _ < (t.r2 : ℝ) ^ 2 * (t.r4 : ℝ) ^ 2 * B ^ 2 :=
        mul_lt_mul_of_pos_left ht.1.1.y3_lt hprod_pos
      _ ≤ B ^ ((2 : ℝ) / 100) * B ^ 2 :=
        mul_le_mul_of_nonneg_right hprod_le (by positivity)
      _ = B ^ ((202 : ℝ) / 100) := hB_exp
  obtain ⟨y4, _, hy4_lt, hZ4_eq, _⟩ := ht.1.1.exists_y4
  have hZ4_lt : (t.Z4 : ℝ) < B ^ ((202 : ℝ) / 100) := by
    have hdef : (t.Z4 : ℝ) = (t.r2 : ℝ) ^ 2 * (t.r3 : ℝ) ^ 2 * (y4 : ℝ) := by
      exact_mod_cast hZ4_eq
    have hprod_pos : 0 < (t.r2 : ℝ) ^ 2 * (t.r3 : ℝ) ^ 2 := by positivity
    have hprod_le : (t.r2 : ℝ) ^ 2 * (t.r3 : ℝ) ^ 2 ≤ B ^ ((2 : ℝ) / 100) := by
      nlinarith only [hr_sq, hr4_ge, hprod_pos]
    calc (t.Z4 : ℝ) = (t.r2 : ℝ) ^ 2 * (t.r3 : ℝ) ^ 2 * (y4 : ℝ) := hdef
      _ < (t.r2 : ℝ) ^ 2 * (t.r3 : ℝ) ^ 2 * B ^ 2 :=
        mul_lt_mul_of_pos_left hy4_lt hprod_pos
      _ ≤ B ^ ((2 : ℝ) / 100) * B ^ 2 :=
        mul_le_mul_of_nonneg_right hprod_le (by positivity)
      _ = B ^ ((202 : ℝ) / 100) := hB_exp
  have hsum : (t.d' : ℝ) ^ 2 = (t.Z2 : ℝ) + (t.Z3 : ℝ) + (t.Z4 : ℝ) := by
    have h : (t.Z4 : ℤ) = (t.d' : ℤ) ^ 2 - t.Z2 - t.Z3 := rfl
    have hr : (t.Z4 : ℝ) = (t.d' : ℝ) ^ 2 - (t.Z2 : ℝ) - (t.Z3 : ℝ) := by exact_mod_cast h
    linarith only [hr]
  have hsq_eq : (2 * B ^ ((101 : ℝ) / 100)) ^ 2 = 4 * B ^ ((202 : ℝ) / 100) := by
    have h : (B ^ ((101 : ℝ) / 100)) ^ 2 = B ^ ((202 : ℝ) / 100) := by
      rw [← Real.rpow_natCast (B ^ _), ← Real.rpow_mul hB_pos.le]
      norm_num
    nlinarith only [h]
  have hpos_pow : 0 < B ^ ((202 : ℝ) / 100) := Real.rpow_pos_of_pos hB_pos _
  have hsq_lt : (t.d' : ℝ) ^ 2 < (2 * B ^ ((101 : ℝ) / 100)) ^ 2 := by
    linarith only [hsum, hZ2_lt, hZ3_lt, hZ4_lt, hsq_eq, hpos_pow]
  have htarget_pos : 0 < 2 * B ^ ((101 : ℝ) / 100) := by positivity
  nlinarith only [hsq_lt, htarget_pos, Nat.cast_nonneg (α := ℝ) t.d']

private def rFinset (m : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (Finset.Icc (-(m : ℤ)) (m : ℤ) ×ˢ
    (Finset.Icc (-(m : ℤ)) (m : ℤ) ×ˢ Finset.Icc (-(m : ℤ)) (m : ℤ))).filter
    (fun r => r.1.natAbs * r.2.1.natAbs * r.2.2.natAbs = m)

private lemma mem_rFinset_iff {m : ℕ} (hm : 1 ≤ m) {r : ℤ × ℤ × ℤ} :
    r ∈ rFinset m ↔ r.1.natAbs * r.2.1.natAbs * r.2.2.natAbs = m := by
  unfold rFinset
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, and_iff_right_iff_imp]
  intro hmul
  have h1 : r.1.natAbs ≤ m :=
    Nat.le_of_dvd hm ⟨r.2.1.natAbs * r.2.2.natAbs, by rw [← hmul, mul_assoc]⟩
  have h2 : r.2.1.natAbs ≤ m :=
    Nat.le_of_dvd hm ⟨r.1.natAbs * r.2.2.natAbs, by rw [← hmul]; ring⟩
  have h3 : r.2.2.natAbs ≤ m :=
    Nat.le_of_dvd hm ⟨r.1.natAbs * r.2.1.natAbs, by rw [← hmul, mul_comm]⟩
  omega

private lemma card_rFinset_le (m : ℕ) (hm : 1 ≤ m) :
    (rFinset m).card ≤ 8 * tauK 3 m := by
  let dSet : Finset (Fin 3 → ℕ) :=
    (Fintype.piFinset (fun _ : Fin 3 => m.divisors)).filter
      (fun d => (∀ i : Fin 3, 1 ≤ d i) ∧ (∏ i : Fin 3, d i) = m)
  let target : Finset ((Bool × Bool × Bool) × (Fin 3 → ℕ)) :=
    Finset.univ ×ˢ dSet
  let f : ℤ × ℤ × ℤ → (Bool × Bool × Bool) × (Fin 3 → ℕ) :=
    fun r => ((decide (r.1 < 0), decide (r.2.1 < 0), decide (r.2.2 < 0)),
      ![r.1.natAbs, r.2.1.natAbs, r.2.2.natAbs])
  have hmaps : ∀ r ∈ rFinset m, f r ∈ target := by
    intro r hr
    have hmul : r.1.natAbs * r.2.1.natAbs * r.2.2.natAbs = m := (mem_rFinset_iff hm).mp hr
    have hprod : (∏ i : Fin 3, (![r.1.natAbs, r.2.1.natAbs, r.2.2.natAbs] : Fin 3 → ℕ) i) = m := by
      simpa [Fin.prod_univ_three] using hmul
    have hpos : ∀ i : Fin 3, 1 ≤ (![r.1.natAbs, r.2.1.natAbs, r.2.2.natAbs] : Fin 3 → ℕ) i := by
      intro i
      by_contra h0
      have hz : (![r.1.natAbs, r.2.1.natAbs, r.2.2.natAbs] : Fin 3 → ℕ) i = 0 := by omega
      have h0' : (∏ j : Fin 3, (![r.1.natAbs, r.2.1.natAbs, r.2.2.natAbs] : Fin 3 → ℕ) j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hz
      omega
    have hdvd : ∀ i : Fin 3, (![r.1.natAbs, r.2.1.natAbs, r.2.2.natAbs] : Fin 3 → ℕ) i ∈ m.divisors := by
      intro i
      rw [Nat.mem_divisors]
      refine ⟨?_, by omega⟩
      rw [← hprod]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    simp only [target, dSet, f, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter,
      Fintype.mem_piFinset]
    exact ⟨hdvd, hpos, hprod⟩
  have hinj : Set.InjOn f (rFinset m) := by
    intro r1 _ r2 _ heq
    have hs1 : decide (r1.1 < 0) = decide (r2.1 < 0) :=
      congrArg (fun x => x.1.1) heq
    have hs2 : decide (r1.2.1 < 0) = decide (r2.2.1 < 0) :=
      congrArg (fun x => x.1.2.1) heq
    have hs3 : decide (r1.2.2 < 0) = decide (r2.2.2 < 0) :=
      congrArg (fun x => x.1.2.2) heq
    have ha1 : r1.1.natAbs = r2.1.natAbs := congrArg (fun x => x.2 0) heq
    have ha2 : r1.2.1.natAbs = r2.2.1.natAbs := congrArg (fun x => x.2 1) heq
    have ha3 : r1.2.2.natAbs = r2.2.2.natAbs := congrArg (fun x => x.2 2) heq
    have hlt1 : r1.1 < 0 ↔ r2.1 < 0 := by simpa using hs1
    have hlt2 : r1.2.1 < 0 ↔ r2.2.1 < 0 := by simpa using hs2
    have hlt3 : r1.2.2 < 0 ↔ r2.2.2 < 0 := by simpa using hs3
    refine Prod.ext (by omega) (Prod.ext (by omega) (by omega))
  have hcard_le : (rFinset m).card ≤ target.card :=
    Finset.card_le_card_of_injOn f hmaps hinj
  have htarget_card : target.card = 8 * dSet.card := by
    simp [target]
  have hdSet_eq : (dSet : Set (Fin 3 → ℕ)) =
      {d : Fin 3 → ℕ | (∀ i : Fin 3, 1 ≤ d i) ∧ (∏ i : Fin 3, d i) = m} := by
    ext d
    simp only [dSet, Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset, Set.mem_ofPred_eq,
      and_iff_right_iff_imp]
    rintro ⟨_, hprod⟩ i
    rw [Nat.mem_divisors]
    refine ⟨?_, by omega⟩
    rw [← hprod]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hdSet_card : dSet.card = tauK 3 m := by
    rw [pow_omega_le_tau_pow.2.2.2.2.2 m 3 hm (by decide), ← hdSet_eq, Set.ncard_coe_finset]
  omega

private def RSet (B : ℝ) : Finset (ℤ × ℤ × ℤ) :=
  (Finset.Icc 1 ⌊B ^ ((1 : ℝ) / 100)⌋₊).biUnion rFinset

private lemma card_RSet_le {C1 B : ℝ} (hC1 : 0 < C1)
    (htau : ∀ m : ℕ, 1 ≤ m → (tau m : ℝ) ≤ C1 * (m : ℝ) ^ ((1 : ℝ) / 2000))
    (hB : (10 : ℝ) ^ 10 ≤ B) :
    ((RSet B).card : ℝ) ≤ 8 * C1 ^ 2 * B ^ ((11 : ℝ) / 1000) := by
  have hB_pos : 0 < B := by positivity
  have hB_ge1 : 1 ≤ B := by linarith [show (1 : ℝ) ≤ (10 : ℝ) ^ 10 by norm_num]
  have h1 : (RSet B).card ≤ ∑ m ∈ Finset.Icc 1 ⌊B ^ ((1 : ℝ) / 100)⌋₊, (rFinset m).card :=
    Finset.card_biUnion_le
  have h1' : ((RSet B).card : ℝ) ≤
      ∑ m ∈ Finset.Icc 1 ⌊B ^ ((1 : ℝ) / 100)⌋₊, ((rFinset m).card : ℝ) := by
    exact_mod_cast h1
  have hterm : ∀ m ∈ Finset.Icc 1 ⌊B ^ ((1 : ℝ) / 100)⌋₊,
      ((rFinset m).card : ℝ) ≤ 8 * C1 ^ 2 * B ^ ((1 : ℝ) / 1000) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hc : ((rFinset m).card : ℝ) ≤ 8 * (tauK 3 m : ℝ) := by
      exact_mod_cast card_rFinset_le m hm.1
    have htk : (tauK 3 m : ℝ) ≤ (tau m : ℝ) ^ 2 := by
      exact_mod_cast pow_omega_le_tau_pow.2.2.2.2.1 m 3 hm.1 (by decide)
    have htm : (tau m : ℝ) ≤ C1 * (m : ℝ) ^ ((1 : ℝ) / 2000) := htau m hm.1
    have htm_sq : (tau m : ℝ) ^ 2 ≤ C1 ^ 2 * (m : ℝ) ^ ((1 : ℝ) / 1000) := by
      have hsq : (tau m : ℝ) ^ 2 ≤ (C1 * (m : ℝ) ^ ((1 : ℝ) / 2000)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) htm 2
      have hexp : ((m : ℝ) ^ ((1 : ℝ) / 2000)) ^ 2 = (m : ℝ) ^ ((1 : ℝ) / 1000) := by
        rw [← Real.rpow_natCast ((m : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg m)]
        norm_num
      nlinarith only [hsq, hexp]
    have hm_le : (m : ℝ) ≤ B := by
      have hm1 : (m : ℝ) ≤ B ^ ((1 : ℝ) / 100) :=
        (Nat.le_floor_iff (Real.rpow_nonneg hB_pos.le _)).mp hm.2
      have hm2 : B ^ ((1 : ℝ) / 100) ≤ B ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hB_ge1 (by norm_num)
      rw [Real.rpow_one] at hm2
      linarith only [hm1, hm2]
    have hm_pow : (m : ℝ) ^ ((1 : ℝ) / 1000) ≤ B ^ ((1 : ℝ) / 1000) :=
      Real.rpow_le_rpow (Nat.cast_nonneg m) hm_le (by norm_num)
    calc ((rFinset m).card : ℝ) ≤ 8 * (tauK 3 m : ℝ) := hc
      _ ≤ 8 * (tau m : ℝ) ^ 2 := by linarith only [htk]
      _ ≤ 8 * (C1 ^ 2 * (m : ℝ) ^ ((1 : ℝ) / 1000)) := by linarith only [htm_sq]
      _ ≤ 8 * (C1 ^ 2 * B ^ ((1 : ℝ) / 1000)) := by gcongr
      _ = 8 * C1 ^ 2 * B ^ ((1 : ℝ) / 1000) := by ring
  have hsum : ∑ m ∈ Finset.Icc 1 ⌊B ^ ((1 : ℝ) / 100)⌋₊, ((rFinset m).card : ℝ) ≤
      ((Finset.Icc 1 ⌊B ^ ((1 : ℝ) / 100)⌋₊).card : ℝ) * (8 * C1 ^ 2 * B ^ ((1 : ℝ) / 1000)) := by
    calc ∑ m ∈ Finset.Icc 1 ⌊B ^ ((1 : ℝ) / 100)⌋₊, ((rFinset m).card : ℝ)
        ≤ ∑ _m ∈ Finset.Icc 1 ⌊B ^ ((1 : ℝ) / 100)⌋₊, (8 * C1 ^ 2 * B ^ ((1 : ℝ) / 1000)) :=
          Finset.sum_le_sum hterm
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_Icc : ((Finset.Icc 1 ⌊B ^ ((1 : ℝ) / 100)⌋₊).card : ℝ) ≤ B ^ ((1 : ℝ) / 100) := by
    rw [Nat.card_Icc]
    calc ((⌊B ^ ((1 : ℝ) / 100)⌋₊ + 1 - 1 : ℕ) : ℝ)
        = (⌊B ^ ((1 : ℝ) / 100)⌋₊ : ℝ) := by simp
      _ ≤ B ^ ((1 : ℝ) / 100) := Nat.floor_le (Real.rpow_nonneg hB_pos.le _)
  have hmul_exp : B ^ ((1 : ℝ) / 100) * B ^ ((1 : ℝ) / 1000) = B ^ ((11 : ℝ) / 1000) := by
    rw [← Real.rpow_add hB_pos]
    norm_num
  calc ((RSet B).card : ℝ)
      ≤ ((Finset.Icc 1 ⌊B ^ ((1 : ℝ) / 100)⌋₊).card : ℝ) * (8 * C1 ^ 2 * B ^ ((1 : ℝ) / 1000)) :=
        h1'.trans hsum
    _ ≤ B ^ ((1 : ℝ) / 100) * (8 * C1 ^ 2 * B ^ ((1 : ℝ) / 1000)) := by
        gcongr
    _ = 8 * C1 ^ 2 * (B ^ ((1 : ℝ) / 100) * B ^ ((1 : ℝ) / 1000)) := by ring
    _ = 8 * C1 ^ 2 * B ^ ((11 : ℝ) / 1000) := by rw [hmul_exp]

private def lamFinset (d2 : ℕ) : Finset ℕ :=
  (Finset.range d2).filter (fun l => d2 ∣ l ^ 2 + l + 1)

private lemma card_lamFinset_le {d2 : ℕ} (hd2 : 1 ≤ d2) :
    (lamFinset d2).card ≤ Set.ncard {lam : ZMod d2 | lam ^ 2 + lam + 1 = 0} := by
  have : NeZero d2 := ⟨by omega⟩
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (fun l : ℕ => (l : ZMod d2)) ?_ ?_ (Set.toFinite _)
  · intro l hl
    simp only [lamFinset, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hl
    simp only [Set.mem_ofPred_eq]
    have h0 : ((l ^ 2 + l + 1 : ℕ) : ZMod d2) = 0 :=
      (ZMod.natCast_eq_zero_iff (l ^ 2 + l + 1) d2).mpr hl.2
    push_cast at h0
    exact h0
  · intro l1 hl1 l2 hl2 heq
    simp only [lamFinset, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hl1 hl2
    dsimp only at heq
    have hv1 : (l1 : ZMod d2).val = l1 := ZMod.val_natCast_of_lt hl1.1
    have hv2 : (l2 : ZMod d2).val = l2 := ZMod.val_natCast_of_lt hl2.1
    rw [← hv1, ← hv2, heq]

private def goodH (d' : ℕ) : Finset ℕ :=
  open scoped Classical in
  d'.divisors.filter (fun h =>
    Set.ncard {lam : ZMod (d2Of d' h) | lam ^ 2 + lam + 1 = 0} ≤ 2 ^ smallOmega (d2Of d' h))

private def DHLSet (B : ℝ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.Icc 1 ⌊2 * B ^ ((101 : ℝ) / 100)⌋₊).biUnion (fun d' =>
    (goodH d').biUnion (fun h =>
      (lamFinset (d2Of d' h)).image (fun l => (d', h, l))))

private lemma validDHL_of_mem_DHLSet {B : ℝ} (hB_pos : 0 < B) {p : ℕ × ℕ × ℕ}
    (hp : p ∈ DHLSet B) :
    ValidDHL p.1 p.2.1 p.2.2 ∧ (p.1 : ℝ) ≤ 2 * B ^ ((101 : ℝ) / 100) := by
  classical
  rcases p with ⟨d', h, l⟩
  simp only [DHLSet, goodH, lamFinset, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter,
    Nat.mem_divisors, Finset.mem_image, Finset.mem_range, Prod.mk.injEq] at hp
  rcases hp with ⟨d0, ⟨hd0_ge, hd0_le⟩, h0, ⟨⟨hh0_dvd, _⟩, _⟩, l0, ⟨hl0_lt, hl0_dvd⟩, rfl, rfl, rfl⟩
  refine ⟨⟨hd0_ge, hh0_dvd, hl0_lt, hl0_dvd⟩, ?_⟩
  exact le_trans (Nat.cast_le.mpr hd0_le)
    (Nat.floor_le (mul_nonneg (by norm_num) (Real.rpow_nonneg hB_pos.le _)))

private lemma card_DHLSet_le {C1 B : ℝ} (hC1 : 0 < C1)
    (htau : ∀ m : ℕ, 1 ≤ m → (tau m : ℝ) ≤ C1 * (m : ℝ) ^ ((1 : ℝ) / 2000))
    (hB : (10 : ℝ) ^ 10 ≤ B) :
    ((DHLSet B).card : ℝ) ≤ 2 * C1 ^ 2 * B ^ ((1012 : ℝ) / 1000) := by
  classical
  have hB_pos : 0 < B := by positivity
  have hcard1 : (DHLSet B).card ≤
      ∑ d' ∈ Finset.Icc 1 ⌊2 * B ^ ((101 : ℝ) / 100)⌋₊, (tau d') ^ 2 := by
    calc (DHLSet B).card
        ≤ ∑ d' ∈ Finset.Icc 1 ⌊2 * B ^ ((101 : ℝ) / 100)⌋₊,
            ((goodH d').biUnion (fun h =>
              (lamFinset (d2Of d' h)).image (fun l => (d', h, l)))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ d' ∈ Finset.Icc 1 ⌊2 * B ^ ((101 : ℝ) / 100)⌋₊, (tau d') ^ 2 := by
          refine Finset.sum_le_sum fun d' hd' => ?_
          rw [Finset.mem_Icc] at hd'
          calc ((goodH d').biUnion (fun h =>
                (lamFinset (d2Of d' h)).image (fun l => (d', h, l)))).card
              ≤ ∑ h ∈ goodH d', ((lamFinset (d2Of d' h)).image (fun l => (d', h, l))).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ h ∈ goodH d', tau d' := by
                refine Finset.sum_le_sum fun h hh => ?_
                simp only [goodH, Finset.mem_filter, Nat.mem_divisors] at hh
                obtain ⟨_, _, _, _, _, hd2_pos, _, hd2_dvd, _, _⟩ := dhl_arith hd'.1 hh.1.1
                have hle1 : ((lamFinset (d2Of d' h)).image (fun l => (d', h, l))).card ≤
                    (lamFinset (d2Of d' h)).card := Finset.card_image_le
                have hle2 : (lamFinset (d2Of d' h)).card ≤ 2 ^ smallOmega (d2Of d' h) :=
                  (card_lamFinset_le hd2_pos).trans hh.2
                have hle3 : 2 ^ smallOmega (d2Of d' h) ≤ tau (d2Of d' h) ^ 1 :=
                  pow_omega_le_tau_pow.1 (d2Of d' h) 2 1 hd2_pos (by decide) (by decide)
                rw [pow_one] at hle3
                have hle4 : tau (d2Of d' h) ≤ tau d' := by
                  unfold tau
                  exact Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega) hd2_dvd)
                omega
            _ ≤ ∑ _h ∈ d'.divisors, tau d' :=
                Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
            _ = (tau d') ^ 2 := by
                rw [Finset.sum_const, smul_eq_mul, sq]; rfl
  have hcard1' : ((DHLSet B).card : ℝ) ≤
      ∑ d' ∈ Finset.Icc 1 ⌊2 * B ^ ((101 : ℝ) / 100)⌋₊, (tau d' : ℝ) ^ 2 := by
    exact_mod_cast hcard1
  have h2B_le : 2 * B ^ ((101 : ℝ) / 100) ≤ B ^ 2 := by
    have h2_le : (2 : ℝ) ≤ B ^ ((99 : ℝ) / 100) := by
      have h10 : (2 : ℝ) ≤ ((10 : ℝ) ^ 10) ^ ((99 : ℝ) / 100) := by
        have h : ((10 : ℝ) ^ 10) ^ ((99 : ℝ) / 100) = (10 : ℝ) ^ ((99 : ℝ) / 10) := by
          rw [← Real.rpow_natCast (10 : ℝ) 10, ← Real.rpow_mul (by norm_num)]
          norm_num
        rw [h]
        have h10_1 : (10 : ℝ) ^ (1 : ℝ) ≤ (10 : ℝ) ^ ((99 : ℝ) / 10) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        rw [Real.rpow_one] at h10_1
        linarith only [h10_1]
      exact h10.trans (Real.rpow_le_rpow (by positivity) hB (by norm_num))
    calc 2 * B ^ ((101 : ℝ) / 100)
        ≤ B ^ ((99 : ℝ) / 100) * B ^ ((101 : ℝ) / 100) := by gcongr
      _ = B ^ 2 := by
          rw [← Real.rpow_add hB_pos, ← Real.rpow_natCast B 2]
          norm_num
  have hterm : ∀ d' ∈ Finset.Icc 1 ⌊2 * B ^ ((101 : ℝ) / 100)⌋₊,
      (tau d' : ℝ) ^ 2 ≤ C1 ^ 2 * B ^ ((2 : ℝ) / 1000) := by
    intro d' hd'
    rw [Finset.mem_Icc] at hd'
    have htd : (tau d' : ℝ) ≤ C1 * (d' : ℝ) ^ ((1 : ℝ) / 2000) := htau d' hd'.1
    have htd_sq : (tau d' : ℝ) ^ 2 ≤ C1 ^ 2 * (d' : ℝ) ^ ((1 : ℝ) / 1000) := by
      have hsq : (tau d' : ℝ) ^ 2 ≤ (C1 * (d' : ℝ) ^ ((1 : ℝ) / 2000)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) htd 2
      have hexp : ((d' : ℝ) ^ ((1 : ℝ) / 2000)) ^ 2 = (d' : ℝ) ^ ((1 : ℝ) / 1000) := by
        rw [← Real.rpow_natCast ((d' : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg d')]
        norm_num
      nlinarith only [hsq, hexp]
    have hd'_le : (d' : ℝ) ≤ B ^ 2 :=
      le_trans ((Nat.le_floor_iff (by positivity)).mp hd'.2) h2B_le
    have hd'_pow : (d' : ℝ) ^ ((1 : ℝ) / 1000) ≤ B ^ ((2 : ℝ) / 1000) := by
      calc (d' : ℝ) ^ ((1 : ℝ) / 1000)
          ≤ (B ^ 2) ^ ((1 : ℝ) / 1000) :=
            Real.rpow_le_rpow (Nat.cast_nonneg d') hd'_le (by norm_num)
        _ = B ^ ((2 : ℝ) / 1000) := by
            rw [← Real.rpow_natCast B 2, ← Real.rpow_mul hB_pos.le]
            norm_num
    calc (tau d' : ℝ) ^ 2 ≤ C1 ^ 2 * (d' : ℝ) ^ ((1 : ℝ) / 1000) := htd_sq
      _ ≤ C1 ^ 2 * B ^ ((2 : ℝ) / 1000) := by gcongr
  have hsum : ∑ d' ∈ Finset.Icc 1 ⌊2 * B ^ ((101 : ℝ) / 100)⌋₊, (tau d' : ℝ) ^ 2 ≤
      ((Finset.Icc 1 ⌊2 * B ^ ((101 : ℝ) / 100)⌋₊).card : ℝ) *
        (C1 ^ 2 * B ^ ((2 : ℝ) / 1000)) := by
    calc ∑ d' ∈ Finset.Icc 1 ⌊2 * B ^ ((101 : ℝ) / 100)⌋₊, (tau d' : ℝ) ^ 2
        ≤ ∑ _d' ∈ Finset.Icc 1 ⌊2 * B ^ ((101 : ℝ) / 100)⌋₊,
            (C1 ^ 2 * B ^ ((2 : ℝ) / 1000)) :=
          Finset.sum_le_sum hterm
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_Icc : ((Finset.Icc 1 ⌊2 * B ^ ((101 : ℝ) / 100)⌋₊).card : ℝ) ≤
      2 * B ^ ((101 : ℝ) / 100) := by
    rw [Nat.card_Icc]
    calc ((⌊2 * B ^ ((101 : ℝ) / 100)⌋₊ + 1 - 1 : ℕ) : ℝ)
        = (⌊2 * B ^ ((101 : ℝ) / 100)⌋₊ : ℝ) := by simp
      _ ≤ 2 * B ^ ((101 : ℝ) / 100) := Nat.floor_le (by positivity)
  have hmul_exp : B ^ ((101 : ℝ) / 100) * B ^ ((2 : ℝ) / 1000) = B ^ ((1012 : ℝ) / 1000) := by
    rw [← Real.rpow_add hB_pos]
    norm_num
  calc ((DHLSet B).card : ℝ)
      ≤ ((Finset.Icc 1 ⌊2 * B ^ ((101 : ℝ) / 100)⌋₊).card : ℝ) *
          (C1 ^ 2 * B ^ ((2 : ℝ) / 1000)) := hcard1'.trans hsum
    _ ≤ (2 * B ^ ((101 : ℝ) / 100)) * (C1 ^ 2 * B ^ ((2 : ℝ) / 1000)) := by gcongr
    _ = 2 * C1 ^ 2 * (B ^ ((101 : ℝ) / 100) * B ^ ((2 : ℝ) / 1000)) := by ring
    _ = 2 * C1 ^ 2 * B ^ ((1012 : ℝ) / 1000) := by rw [hmul_exp]

private def sSublevelSet (B : ℝ) (d' h l : ℕ) (hv : ValidDHL d' h l) (k : ℤ) : Set ℤ :=
  let md := chooseMinkData d' h l hv
  let f := (m1ZeroQuartic (d2Of d' h) h (ghOf d' h) md.a1 md.b1 md.a2 md.b2 k).map
    (Int.castRingHom ℝ)
  {s : ℤ | |f.eval (s : ℝ)| ≤ 2 * B ^ ((566 : ℝ) / 100)}

private lemma sSublevelSet_finite_and_card {B : ℝ} (hB_pos : 0 < B)
    {d' h l : ℕ} (hv : ValidDHL d' h l) (k : ℤ) :
    (sSublevelSet B d' h l hv k).Finite ∧
      ((sSublevelSet B d' h l hv k).ncard : ℝ) ≤
        16 * B ^ ((1415 : ℝ) / 1000) * Real.sqrt (d' : ℝ) /
            ((h : ℝ) * Real.sqrt (((chooseMinkData d' h l hv).a1 : ℝ) ^ 2 +
              ((chooseMinkData d' h l hv).b1 : ℝ) ^ 2)) +
          4 := by
  let md := chooseMinkData d' h l hv
  let F := m1ZeroQuartic (d2Of d' h) h (ghOf d' h) md.a1 md.b1 md.a2 md.b2 k
  let f := F.map (Int.castRingHom ℝ)
  have hf_deg : f.natDegree = 4 := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
    exact md.h_deg k
  have hT_pos : 0 < 2 * B ^ ((566 : ℝ) / 100) := by positivity
  obtain ⟨hfin, hcard⟩ := quartic_sublevel_count f hf_deg (2 * B ^ ((566 : ℝ) / 100)) hT_pos
  refine ⟨hfin, ?_⟩
  obtain ⟨hh_pos, _, _, _, _, _, _, _, _, _⟩ := dhl_arith hv.1 hv.2.1
  have hlead_eq : f.leadingCoeff = (F.coeff 4 : ℝ) := by
    rw [Polynomial.leadingCoeff_map_of_injective Int.cast_injective, md.h_lead_eq k]
    rfl
  let N1 : ℝ := Real.sqrt ((md.a1 : ℝ) ^ 2 + (md.b1 : ℝ) ^ 2)
  have hN1_sq : N1 ^ 2 = (md.a1 : ℝ) ^ 2 + (md.b1 : ℝ) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hN1_pos : 0 < N1 := by
    have hpos := md.h_lead_pos
    have hsq_pos : 0 < (md.a1 : ℝ) ^ 2 + (md.b1 : ℝ) ^ 2 := by
      by_contra hle
      have hz : (md.a1 : ℝ) ^ 2 + (md.b1 : ℝ) ^ 2 = 0 := by
        nlinarith only [hle, sq_nonneg (md.a1 : ℝ), sq_nonneg (md.b1 : ℝ)]
      rw [hz] at hpos
      norm_num at hpos
    exact Real.sqrt_pos.mpr hsq_pos
  have hh_rpos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh_pos
  have hd'_rpos : (0 : ℝ) < (d' : ℝ) := Nat.cast_pos.mpr hv.1
  have hlead_lb : (h : ℝ) ^ 4 * N1 ^ 4 / (4 * (d' : ℝ) ^ 2) ≤ |f.leadingCoeff| := by
    rw [hlead_eq]
    have h4 : N1 ^ 4 = ((md.a1 : ℝ) ^ 2 + (md.b1 : ℝ) ^ 2) ^ 2 := by
      calc N1 ^ 4 = (N1 ^ 2) ^ 2 := by ring
        _ = ((md.a1 : ℝ) ^ 2 + (md.b1 : ℝ) ^ 2) ^ 2 := by rw [hN1_sq]
    rw [h4]
    exact md.h_lead_ge k
  have hlb_pos : 0 < (h : ℝ) ^ 4 * N1 ^ 4 / (4 * (d' : ℝ) ^ 2) := by positivity
  let X : ℝ := 2 * B ^ ((1415 : ℝ) / 1000) * Real.sqrt (d' : ℝ) / ((h : ℝ) * N1)
  have hX_pos : 0 < X := by positivity
  have hX4 : X ^ 4 = 16 * B ^ ((566 : ℝ) / 100) * (d' : ℝ) ^ 2 / ((h : ℝ) ^ 4 * N1 ^ 4) := by
    have hB4 : (B ^ ((1415 : ℝ) / 1000)) ^ 4 = B ^ ((566 : ℝ) / 100) := by
      rw [← Real.rpow_natCast (B ^ _), ← Real.rpow_mul hB_pos.le]
      norm_num
    have hd4 : (Real.sqrt (d' : ℝ)) ^ 4 = (d' : ℝ) ^ 2 := by
      calc (Real.sqrt (d' : ℝ)) ^ 4 = ((Real.sqrt (d' : ℝ)) ^ 2) ^ 2 := by ring
        _ = (d' : ℝ) ^ 2 := by rw [Real.sq_sqrt hd'_rpos.le]
    dsimp only [X]
    rw [div_pow, mul_pow, mul_pow, mul_pow, hB4, hd4]
    norm_num
  have hratio_le : 2 * B ^ ((566 : ℝ) / 100) / |f.leadingCoeff| ≤ X ^ 4 := by
    calc 2 * B ^ ((566 : ℝ) / 100) / |f.leadingCoeff|
        ≤ 2 * B ^ ((566 : ℝ) / 100) / ((h : ℝ) ^ 4 * N1 ^ 4 / (4 * (d' : ℝ) ^ 2)) :=
          div_le_div_of_nonneg_left hT_pos.le hlb_pos hlead_lb
      _ = 8 * B ^ ((566 : ℝ) / 100) * (d' : ℝ) ^ 2 / ((h : ℝ) ^ 4 * N1 ^ 4) := by
          rw [div_div_eq_mul_div]; ring
      _ ≤ 16 * B ^ ((566 : ℝ) / 100) * (d' : ℝ) ^ 2 / ((h : ℝ) ^ 4 * N1 ^ 4) := by
          gcongr; norm_num
      _ = X ^ 4 := hX4.symm
  have hrpow_le : (2 * B ^ ((566 : ℝ) / 100) / |f.leadingCoeff|) ^ (1 / 4 : ℝ) ≤ X := by
    calc (2 * B ^ ((566 : ℝ) / 100) / |f.leadingCoeff|) ^ (1 / 4 : ℝ)
        ≤ (X ^ 4) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hratio_le (by norm_num)
      _ = X := by
          rw [← Real.rpow_natCast X 4, ← Real.rpow_mul hX_pos.le]
          norm_num
  have hcard' : ((sSublevelSet B d' h l hv k).ncard : ℝ) ≤ 4 * (2 * X + 1) := by
    calc ((sSublevelSet B d' h l hv k).ncard : ℝ)
        ≤ 4 * (2 * (2 * B ^ ((566 : ℝ) / 100) / |f.leadingCoeff|) ^ (1 / 4 : ℝ) + 1) := hcard
      _ ≤ 4 * (2 * X + 1) := by linarith only [hrpow_le]
  calc ((sSublevelSet B d' h l hv k).ncard : ℝ)
      ≤ 4 * (2 * X + 1) := hcard'
    _ = 16 * B ^ ((1415 : ℝ) / 1000) * Real.sqrt (d' : ℝ) / ((h : ℝ) * N1) + 4 := by
        dsimp only [X]; ring

private def ksFinset (B : ℝ) (hB_pos : 0 < B) (p : ℕ × ℕ × ℕ) : Finset (ℤ × ℤ) :=
  open scoped Classical in
  if hv : ValidDHL p.1 p.2.1 p.2.2 then
    let md := chooseMinkData p.1 p.2.1 p.2.2 hv
    let K : ℝ := 2 * (H0Of p.1 p.2.1 : ℝ) /
      Real.sqrt ((md.a2 : ℝ) ^ 2 + (md.b2 : ℝ) ^ 2)
    let Mk : ℕ := ⌊K⌋₊
    (Finset.Icc (-(Mk : ℤ)) (Mk : ℤ)).biUnion (fun k =>
      ((sSublevelSet_finite_and_card hB_pos hv k).1.toFinset).image (fun s => (k, s)))
  else
    ∅

private lemma card_ksFinset_le {B : ℝ} (hB : (10 : ℝ) ^ 10 ≤ B)
    {d' h l : ℕ} (hv : ValidDHL d' h l)
    (hd'_le : (d' : ℝ) ≤ 2 * B ^ ((101 : ℝ) / 100)) :
    ((ksFinset B (by positivity) (d', h, l)).card : ℝ) ≤ 360 * B ^ ((293 : ℝ) / 100) := by
  have hB_pos : 0 < B := by positivity
  have hB_ge1 : 1 ≤ B := by linarith [show (1 : ℝ) ≤ (10 : ℝ) ^ 10 by norm_num]
  let md := chooseMinkData d' h l hv
  let N1 : ℝ := Real.sqrt ((md.a1 : ℝ) ^ 2 + (md.b1 : ℝ) ^ 2)
  let N2 : ℝ := Real.sqrt ((md.a2 : ℝ) ^ 2 + (md.b2 : ℝ) ^ 2)
  let K : ℝ := 2 * (H0Of d' h : ℝ) / N2
  let Mk : ℕ := ⌊K⌋₊
  obtain ⟨hh_pos, _, hgh_pos, _, hgh_le_h, hd2_pos, hd'_eq, _, hH0_eq, hH0_real⟩ :=
    dhl_arith hv.1 hv.2.1
  have hh_rpos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh_pos
  have hd2_rpos : (0 : ℝ) < (d2Of d' h : ℝ) := Nat.cast_pos.mpr hd2_pos
  have hd'_rpos : (0 : ℝ) < (d' : ℝ) := Nat.cast_pos.mpr hv.1
  have hN1N2_ge : (d2Of d' h : ℝ) ≤ N1 * N2 := by
    have hdet : (md.a1 : ℝ) * (md.b2 : ℝ) - (md.a2 : ℝ) * (md.b1 : ℝ) = (d2Of d' h : ℝ) := by
      exact_mod_cast md.h_det
    have hlag : ((md.a1 : ℝ) ^ 2 + (md.b1 : ℝ) ^ 2) * ((md.a2 : ℝ) ^ 2 + (md.b2 : ℝ) ^ 2) =
        ((md.a1 : ℝ) * (md.b2 : ℝ) - (md.a2 : ℝ) * (md.b1 : ℝ)) ^ 2 +
        ((md.a1 : ℝ) * (md.a2 : ℝ) + (md.b1 : ℝ) * (md.b2 : ℝ)) ^ 2 := by ring
    have hsq : (d2Of d' h : ℝ) ^ 2 ≤
        ((md.a1 : ℝ) ^ 2 + (md.b1 : ℝ) ^ 2) * ((md.a2 : ℝ) ^ 2 + (md.b2 : ℝ) ^ 2) := by
      nlinarith only [hdet, hlag, sq_nonneg ((md.a1 : ℝ) * (md.a2 : ℝ) + (md.b1 : ℝ) * (md.b2 : ℝ))]
    calc (d2Of d' h : ℝ) = Real.sqrt ((d2Of d' h : ℝ) ^ 2) :=
          (Real.sqrt_sq hd2_rpos.le).symm
      _ ≤ Real.sqrt (((md.a1 : ℝ) ^ 2 + (md.b1 : ℝ) ^ 2) *
            ((md.a2 : ℝ) ^ 2 + (md.b2 : ℝ) ^ 2)) :=
          Real.sqrt_le_sqrt hsq
      _ = N1 * N2 := Real.sqrt_mul (by positivity) _
  have hN1_nn : 0 ≤ N1 := Real.sqrt_nonneg _
  have hN1_le_N2 : N1 ≤ N2 := md.h_N1_le_N2
  have hN2_ge_sqrt : Real.sqrt (d2Of d' h : ℝ) ≤ N2 := by
    have hsq : (d2Of d' h : ℝ) ≤ N2 ^ 2 := by
      calc (d2Of d' h : ℝ) ≤ N1 * N2 := hN1N2_ge
        _ ≤ N2 * N2 := mul_le_mul_of_nonneg_right hN1_le_N2 (Real.sqrt_nonneg _)
        _ = N2 ^ 2 := (sq N2).symm
    calc Real.sqrt (d2Of d' h : ℝ) ≤ Real.sqrt (N2 ^ 2) := Real.sqrt_le_sqrt hsq
      _ = N2 := Real.sqrt_sq (Real.sqrt_nonneg _)
  have hN2_pos : 0 < N2 := lt_of_lt_of_le (Real.sqrt_pos.mpr hd2_rpos) hN2_ge_sqrt
  have hN1_pos : 0 < N1 := by
    by_contra hle
    have hz : N1 = 0 := by linarith only [hle, hN1_nn]
    rw [hz, zero_mul] at hN1N2_ge
    linarith only [hN1N2_ge, hd2_rpos]
  have hd'_le_h2d2 : (d' : ℝ) ≤ (h : ℝ) ^ 2 * (d2Of d' h : ℝ) := by
    have h1 : d' ≤ h * h * d2Of d' h := by
      calc d' = h * ghOf d' h * d2Of d' h := hd'_eq
        _ ≤ h * h * d2Of d' h := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hgh_le_h)
    have h1' : (d' : ℝ) ≤ (h : ℝ) * (h : ℝ) * (d2Of d' h : ℝ) := by exact_mod_cast h1
    simpa [sq] using h1'
  have hh2N1N2_ge : (d' : ℝ) ≤ (h : ℝ) ^ 2 * N1 * N2 := by
    calc (d' : ℝ) ≤ (h : ℝ) ^ 2 * (d2Of d' h : ℝ) := hd'_le_h2d2
      _ ≤ (h : ℝ) ^ 2 * (N1 * N2) := by gcongr
      _ = (h : ℝ) ^ 2 * N1 * N2 := by ring
  have hhN2_ge : Real.sqrt (d' : ℝ) ≤ (h : ℝ) * N2 := by
    have hsq : (d' : ℝ) ≤ ((h : ℝ) * N2) ^ 2 := by
      calc (d' : ℝ) ≤ (h : ℝ) ^ 2 * (d2Of d' h : ℝ) := hd'_le_h2d2
        _ ≤ (h : ℝ) ^ 2 * N2 ^ 2 := by
            gcongr
            calc (d2Of d' h : ℝ) = (Real.sqrt (d2Of d' h : ℝ)) ^ 2 :=
                  (Real.sq_sqrt hd2_rpos.le).symm
              _ ≤ N2 ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hN2_ge_sqrt 2
        _ = ((h : ℝ) * N2) ^ 2 := by ring
    calc Real.sqrt (d' : ℝ) ≤ Real.sqrt (((h : ℝ) * N2) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = (h : ℝ) * N2 := Real.sqrt_sq (by positivity)
  have hK_ge1 : 1 ≤ K := by
    dsimp only [K]
    rw [one_le_div hN2_pos]
    have hN2_ub : N2 ≤ Real.sqrt 2 * Real.sqrt (d2Of d' h : ℝ) := md.h_N2_le
    have hH0_ge : (d2Of d' h : ℝ) ^ 2 ≤ (H0Of d' h : ℝ) := by
      have h1 : d2Of d' h ^ 2 ≤ H0Of d' h := by
        have hpos_fac : 1 ≤ h * ghOf d' h ^ 2 := Nat.mul_pos hh_pos (pow_pos hgh_pos 2)
        calc d2Of d' h ^ 2 = 1 * d2Of d' h ^ 2 := (one_mul _).symm
          _ ≤ (h * ghOf d' h ^ 2) * d2Of d' h ^ 2 := Nat.mul_le_mul_right _ hpos_fac
          _ = H0Of d' h := hH0_eq.symm
      exact_mod_cast h1
    have hd2_ge1 : (1 : ℝ) ≤ (d2Of d' h : ℝ) := by exact_mod_cast hd2_pos
    have hsqrt_le : Real.sqrt 2 * Real.sqrt (d2Of d' h : ℝ) ≤ 2 * (d2Of d' h : ℝ) ^ 2 := by
      have hpow4 : (d2Of d' h : ℝ) ≤ (d2Of d' h : ℝ) ^ 4 :=
        le_self_pow₀ hd2_ge1 (by norm_num : 4 ≠ 0)
      have hsq : (Real.sqrt 2 * Real.sqrt (d2Of d' h : ℝ)) ^ 2 ≤
          (2 * (d2Of d' h : ℝ) ^ 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hd2_rpos.le]
        have heq : (2 * (d2Of d' h : ℝ) ^ 2) ^ 2 = 4 * (d2Of d' h : ℝ) ^ 4 := by ring
        linarith only [hpow4, hd2_rpos, heq]
      nlinarith only [hsq, Real.sqrt_nonneg 2, Real.sqrt_nonneg (d2Of d' h : ℝ), hd2_rpos]
    linarith only [hN2_ub, hH0_ge, hsqrt_le]
  have hks_eq : ksFinset B hB_pos (d', h, l) =
      (Finset.Icc (-(Mk : ℤ)) (Mk : ℤ)).biUnion (fun k =>
        ((sSublevelSet_finite_and_card hB_pos hv k).1.toFinset).image (fun s => (k, s))) := by
    unfold ksFinset
    rw [dif_pos hv]
  let S_ub : ℝ := 16 * B ^ ((1415 : ℝ) / 1000) * Real.sqrt (d' : ℝ) / ((h : ℝ) * N1) + 4
  have hS_ub_nn : 0 ≤ S_ub := by positivity
  have hcard_ks : ((ksFinset B hB_pos (d', h, l)).card : ℝ) ≤
      ((Finset.Icc (-(Mk : ℤ)) (Mk : ℤ)).card : ℝ) * S_ub := by
    rw [hks_eq]
    have h1 : ((Finset.Icc (-(Mk : ℤ)) (Mk : ℤ)).biUnion (fun k =>
        ((sSublevelSet_finite_and_card hB_pos hv k).1.toFinset).image (fun s => (k, s)))).card ≤
        ∑ k ∈ Finset.Icc (-(Mk : ℤ)) (Mk : ℤ),
          (((sSublevelSet_finite_and_card hB_pos hv k).1.toFinset).image (fun s => (k, s))).card :=
      Finset.card_biUnion_le
    have h1' : (((Finset.Icc (-(Mk : ℤ)) (Mk : ℤ)).biUnion (fun k =>
        ((sSublevelSet_finite_and_card hB_pos hv k).1.toFinset).image (fun s => (k, s)))).card :
        ℝ) ≤
        ∑ k ∈ Finset.Icc (-(Mk : ℤ)) (Mk : ℤ),
          ((((sSublevelSet_finite_and_card hB_pos hv k).1.toFinset).image
            (fun s => (k, s))).card : ℝ) := by
      exact_mod_cast h1
    refine h1'.trans ?_
    calc ∑ k ∈ Finset.Icc (-(Mk : ℤ)) (Mk : ℤ),
            ((((sSublevelSet_finite_and_card hB_pos hv k).1.toFinset).image
              (fun s => (k, s))).card : ℝ)
        ≤ ∑ _k ∈ Finset.Icc (-(Mk : ℤ)) (Mk : ℤ), S_ub := by
          refine Finset.sum_le_sum fun k _ => ?_
          have himg : ((((sSublevelSet_finite_and_card hB_pos hv k).1.toFinset).image
              (fun s => (k, s))).card : ℝ) ≤
              (((sSublevelSet_finite_and_card hB_pos hv k).1.toFinset).card : ℝ) := by
            exact_mod_cast Finset.card_image_le
          have hnc : (((sSublevelSet_finite_and_card hB_pos hv k).1.toFinset).card : ℝ) =
              ((sSublevelSet B d' h l hv k).ncard : ℝ) := by
            rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
          exact himg.trans (hnc.le.trans (sSublevelSet_finite_and_card hB_pos hv k).2)
      _ = ((Finset.Icc (-(Mk : ℤ)) (Mk : ℤ)).card : ℝ) * S_ub := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_k : ((Finset.Icc (-(Mk : ℤ)) (Mk : ℤ)).card : ℝ) ≤ 6 * (d' : ℝ) ^ 2 / ((h : ℝ) * N2) := by
    have hc : (Finset.Icc (-(Mk : ℤ)) (Mk : ℤ)).card = 2 * Mk + 1 := by
      rw [Int.card_Icc]
      omega
    rw [hc]
    push_cast
    have hMk_le : (Mk : ℝ) ≤ K := Nat.floor_le (by positivity)
    have hK_eq : K = 2 * (d' : ℝ) ^ 2 / ((h : ℝ) * N2) := by
      dsimp only [K]
      rw [hH0_real]
      ring
    calc 2 * (Mk : ℝ) + 1 ≤ 2 * K + K := by linarith only [hMk_le, hK_ge1]
      _ = 3 * K := by ring
      _ = 3 * (2 * (d' : ℝ) ^ 2 / ((h : ℝ) * N2)) := by rw [hK_eq]
      _ = 6 * (d' : ℝ) ^ 2 / ((h : ℝ) * N2) := by ring
  have hterm1 : (6 * (d' : ℝ) ^ 2 / ((h : ℝ) * N2)) *
      (16 * B ^ ((1415 : ℝ) / 1000) * Real.sqrt (d' : ℝ) / ((h : ℝ) * N1)) ≤
      96 * B ^ ((1415 : ℝ) / 1000) * ((d' : ℝ) * Real.sqrt (d' : ℝ)) := by
    have heq : (6 * (d' : ℝ) ^ 2 / ((h : ℝ) * N2)) *
        (16 * B ^ ((1415 : ℝ) / 1000) * Real.sqrt (d' : ℝ) / ((h : ℝ) * N1)) =
        96 * B ^ ((1415 : ℝ) / 1000) *
          ((d' : ℝ) ^ 2 * Real.sqrt (d' : ℝ) / ((h : ℝ) ^ 2 * N1 * N2)) := by ring
    rw [heq]
    gcongr
    calc (d' : ℝ) ^ 2 * Real.sqrt (d' : ℝ) / ((h : ℝ) ^ 2 * N1 * N2)
        ≤ (d' : ℝ) ^ 2 * Real.sqrt (d' : ℝ) / (d' : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hd'_rpos hh2N1N2_ge
      _ = (d' : ℝ) * Real.sqrt (d' : ℝ) := by
          field_simp [hd'_rpos.ne']
  have hterm2 : (6 * (d' : ℝ) ^ 2 / ((h : ℝ) * N2)) * 4 ≤
      24 * ((d' : ℝ) * Real.sqrt (d' : ℝ)) := by
    have heq : (6 * (d' : ℝ) ^ 2 / ((h : ℝ) * N2)) * 4 =
        24 * ((d' : ℝ) ^ 2 / ((h : ℝ) * N2)) := by ring
    rw [heq]
    gcongr
    have hsq_pos : 0 < Real.sqrt (d' : ℝ) := Real.sqrt_pos.mpr hd'_rpos
    calc (d' : ℝ) ^ 2 / ((h : ℝ) * N2)
        ≤ (d' : ℝ) ^ 2 / Real.sqrt (d' : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hsq_pos hhN2_ge
      _ = (d' : ℝ) * Real.sqrt (d' : ℝ) := by
          rw [div_eq_iff hsq_pos.ne']
          calc (d' : ℝ) ^ 2 = (d' : ℝ) * (d' : ℝ) := sq (d' : ℝ)
            _ = (d' : ℝ) * (Real.sqrt (d' : ℝ) * Real.sqrt (d' : ℝ)) := by
                rw [Real.mul_self_sqrt hd'_rpos.le]
            _ = (d' : ℝ) * Real.sqrt (d' : ℝ) * Real.sqrt (d' : ℝ) := by ring
  have hB1415_ge1 : 1 ≤ B ^ ((1415 : ℝ) / 1000) :=
    Real.one_le_rpow hB_ge1 (by norm_num)
  have hd32_le : (d' : ℝ) * Real.sqrt (d' : ℝ) ≤ 3 * B ^ ((1515 : ℝ) / 1000) := by
    have hsqrt_le : Real.sqrt (d' : ℝ) ≤ Real.sqrt 2 * B ^ ((101 : ℝ) / 200) := by
      calc Real.sqrt (d' : ℝ)
          ≤ Real.sqrt (2 * B ^ ((101 : ℝ) / 100)) := Real.sqrt_le_sqrt hd'_le
        _ = Real.sqrt 2 * Real.sqrt (B ^ ((101 : ℝ) / 100)) := Real.sqrt_mul (by norm_num) _
        _ = Real.sqrt 2 * B ^ ((101 : ℝ) / 200) := by
            rw [Real.sqrt_eq_rpow (B ^ ((101 : ℝ) / 100)), ← Real.rpow_mul hB_pos.le]
            norm_num
    have h2sqrt2 : 2 * Real.sqrt 2 ≤ 3 := by
      nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    have hexp : B ^ ((101 : ℝ) / 100) * B ^ ((101 : ℝ) / 200) = B ^ ((1515 : ℝ) / 1000) := by
      rw [← Real.rpow_add hB_pos]
      norm_num
    calc (d' : ℝ) * Real.sqrt (d' : ℝ)
        ≤ (2 * B ^ ((101 : ℝ) / 100)) * (Real.sqrt 2 * B ^ ((101 : ℝ) / 200)) :=
          mul_le_mul hd'_le hsqrt_le (Real.sqrt_nonneg _) (by positivity)
      _ = (2 * Real.sqrt 2) * (B ^ ((101 : ℝ) / 100) * B ^ ((101 : ℝ) / 200)) := by ring
      _ ≤ 3 * B ^ ((1515 : ℝ) / 1000) := by
          rw [hexp]
          exact mul_le_mul_of_nonneg_right h2sqrt2 (by positivity)
  have hsum_exp : B ^ ((1415 : ℝ) / 1000) * B ^ ((1515 : ℝ) / 1000) = B ^ ((293 : ℝ) / 100) := by
    rw [← Real.rpow_add hB_pos]
    norm_num
  calc ((ksFinset B hB_pos (d', h, l)).card : ℝ)
      ≤ ((Finset.Icc (-(Mk : ℤ)) (Mk : ℤ)).card : ℝ) * S_ub := hcard_ks
    _ ≤ (6 * (d' : ℝ) ^ 2 / ((h : ℝ) * N2)) * S_ub :=
        mul_le_mul_of_nonneg_right hcard_k hS_ub_nn
    _ = (6 * (d' : ℝ) ^ 2 / ((h : ℝ) * N2)) *
          (16 * B ^ ((1415 : ℝ) / 1000) * Real.sqrt (d' : ℝ) / ((h : ℝ) * N1)) +
        (6 * (d' : ℝ) ^ 2 / ((h : ℝ) * N2)) * 4 := by
          dsimp only [S_ub]; ring
    _ ≤ 96 * B ^ ((1415 : ℝ) / 1000) * ((d' : ℝ) * Real.sqrt (d' : ℝ)) +
        24 * ((d' : ℝ) * Real.sqrt (d' : ℝ)) := add_le_add hterm1 hterm2
    _ ≤ 96 * B ^ ((1415 : ℝ) / 1000) * ((d' : ℝ) * Real.sqrt (d' : ℝ)) +
        24 * B ^ ((1415 : ℝ) / 1000) * ((d' : ℝ) * Real.sqrt (d' : ℝ)) := by
          have hnn : 0 ≤ (d' : ℝ) * Real.sqrt (d' : ℝ) := by positivity
          nlinarith only [hB1415_ge1, hnn]
    _ = 120 * B ^ ((1415 : ℝ) / 1000) * ((d' : ℝ) * Real.sqrt (d' : ℝ)) := by ring
    _ ≤ 120 * B ^ ((1415 : ℝ) / 1000) * (3 * B ^ ((1515 : ℝ) / 1000)) := by gcongr
    _ = 360 * (B ^ ((1415 : ℝ) / 1000) * B ^ ((1515 : ℝ) / 1000)) := by ring
    _ = 360 * B ^ ((293 : ℝ) / 100) := by rw [hsum_exp]

private def minkBasis4 (d' h l : ℕ) : ℤ × ℤ × ℤ × ℤ :=
  open scoped Classical in
  if hv : ValidDHL d' h l then
    let md := chooseMinkData d' h l hv
    (md.a1, md.b1, md.a2, md.b2)
  else
    (0, 0, 0, 0)

private lemma minkBasis4_eq {d' h l : ℕ} (hv : ValidDHL d' h l) :
    minkBasis4 d' h l =
      ((chooseMinkData d' h l hv).a1, (chooseMinkData d' h l hv).b1,
        (chooseMinkData d' h l hv).a2, (chooseMinkData d' h l hv).b2) := by
  unfold minkBasis4
  rw [dif_pos hv]

private lemma exists_encoding {B : ℝ} (hB : (10 : ℝ) ^ 10 ≤ B) {t : M1ZeroTuple}
    (ht : IsM1ZeroPart2 B t ∧ 1 ≤ t.g ∧ (t.g : ℝ) ≤ B ^ ((8 : ℝ) / 10)) :
    ∃ (l : ℕ) (k s : ℤ),
      ((t.r2, t.r3, t.r4) ∈ RSet B) ∧
      ((t.d', t.h, l) ∈ DHLSet B) ∧
      ((k, s) ∈ ksFinset B (by positivity) (t.d', t.h, l)) ∧
      (![t.Z2', t.Z3'] : Fin 2 → ℤ) =
        s • (![(minkBasis4 t.d' t.h l).1, (minkBasis4 t.d' t.h l).2.1] : Fin 2 → ℤ) +
          k • (![(minkBasis4 t.d' t.h l).2.2.1, (minkBasis4 t.d' t.h l).2.2.2] : Fin 2 → ℤ) := by
  classical
  have hB_pos : 0 < B := by positivity
  have ht_tup : IsM1ZeroTuple B t := ht.1.1.1
  have hr_mem : (t.r2, t.r3, t.r4) ∈ RSet B := by
    let m : ℕ := t.r2.natAbs * t.r3.natAbs * t.r4.natAbs
    have hm_eq : (m : ℤ) = t.r2 * t.r3 * t.r4 := by
      have hpos : 0 < t.r2 * t.r3 * t.r4 := ht_tup.r_prod_pos
      have habs : ((t.r2 * t.r3 * t.r4).natAbs : ℤ) = t.r2 * t.r3 * t.r4 :=
        Int.natAbs_of_nonneg hpos.le
      rw [Int.natAbs_mul, Int.natAbs_mul] at habs
      exact habs
    have hm_ge1 : 1 ≤ m := by
      have : 0 < t.r2 * t.r3 * t.r4 := ht_tup.r_prod_pos
      omega
    have hm_le : m ≤ ⌊B ^ ((1 : ℝ) / 100)⌋₊ := by
      refine Nat.le_floor ?_
      have hr_abs : |((t.r2 * t.r3 * t.r4 : ℤ) : ℝ)| ≤ B ^ ((1 : ℝ) / 100) := ht.1.2.1
      have hpos_r : (0 : ℝ) < ((t.r2 * t.r3 * t.r4 : ℤ) : ℝ) := by
        exact_mod_cast ht_tup.r_prod_pos
      rw [abs_of_pos hpos_r] at hr_abs
      have hm_r : (m : ℝ) = ((t.r2 * t.r3 * t.r4 : ℤ) : ℝ) := by exact_mod_cast hm_eq
      linarith only [hr_abs, hm_r]
    unfold RSet
    rw [Finset.mem_biUnion]
    exact ⟨m, Finset.mem_Icc.mpr ⟨hm_ge1, hm_le⟩, (mem_rFinset_iff hm_ge1).mpr rfl⟩
  have hrec := m1_zero_recovery_and_lattice.2.2 B t ht_tup
  have hh_dvd : t.h ∣ t.d' := Nat.gcd_dvd_right (Nat.gcd t.y2 t.y3) t.d'
  obtain ⟨hh_pos, _, _, _, _, hd2_pos, _, _, _, _⟩ := dhl_arith ht_tup.d'_pos hh_dvd
  have hd2_def : d2Of t.d' t.h = t.d2 := rfl
  obtain ⟨lam, hlam_eq, hlat_mem, _⟩ := hrec.2.2.2.2.2.2.2.2.2
  have : NeZero t.d2 := ⟨by rw [← hd2_def]; omega⟩
  let l : ℕ := lam.val
  have hl_lt : l < d2Of t.d' t.h := ZMod.val_lt lam
  have hl_dvd : d2Of t.d' t.h ∣ l ^ 2 + l + 1 := by
    rw [hd2_def, ← ZMod.natCast_eq_zero_iff]
    push_cast
    simpa [l] using hlam_eq
  have hv : ValidDHL t.d' t.h l := ⟨ht_tup.d'_pos, hh_dvd, hl_lt, hl_dvd⟩
  have hd'_lt : (t.d' : ℝ) < 2 * B ^ ((101 : ℝ) / 100) := part2_d'_lt hB ht.1
  have hdhl_mem : (t.d', t.h, l) ∈ DHLSet B := by
    unfold DHLSet
    rw [Finset.mem_biUnion]
    refine ⟨t.d', Finset.mem_Icc.mpr ⟨ht_tup.d'_pos, Nat.le_floor hd'_lt.le⟩, ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨t.h, ?_, ?_⟩
    · simp only [goodH, Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨hh_dvd, by have := ht_tup.d'_pos; omega⟩, hrec.2.2.2.2.2.2.2.2.1⟩
    · rw [Finset.mem_image]
      exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl_lt, hl_dvd⟩, rfl⟩
  let md := chooseMinkData t.d' t.h l hv
  obtain ⟨⟨s, k⟩, hsk_eq, _⟩ := md.h_basis ![t.Z2', t.Z3'] hlat_mem
  have hh_dvd_y2 : t.h ∣ t.y2 := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have hh_dvd_y3 : t.h ∣ t.y3 := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  have hZ2_eq : (t.h : ℤ) * t.Z2' = t.Z2 := by
    unfold M1ZeroTuple.Z2' M1ZeroTuple.Z2
    exact Int.mul_ediv_cancel' (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hh_dvd_y2) _)
  have hZ3_eq : (t.h : ℤ) * t.Z3' = t.Z3 := by
    unfold M1ZeroTuple.Z3' M1ZeroTuple.Z3
    exact Int.mul_ediv_cancel' (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hh_dvd_y3) _)
  have hZ2_pos : 0 < t.Z2 := by
    unfold M1ZeroTuple.Z2
    have hr3 : 0 < t.r3 ^ 2 := sq_pos_of_one_le_abs ht_tup.r3_abs_ge_one
    have hr4 : 0 < t.r4 ^ 2 := sq_pos_of_one_le_abs ht_tup.r4_abs_ge_one
    have hy2 : (0 : ℤ) < (t.y2 : ℤ) := by have := ht_tup.y2_gt_one; omega
    exact mul_pos (mul_pos hr3 hr4) hy2
  have hZ3_pos : 0 < t.Z3 := by
    unfold M1ZeroTuple.Z3
    have hr2 : 0 < t.r2 ^ 2 := sq_pos_of_one_le_abs ht_tup.r2_abs_ge_one
    have hr4 : 0 < t.r4 ^ 2 := sq_pos_of_one_le_abs ht_tup.r4_abs_ge_one
    have hy3 : (0 : ℤ) < (t.y3 : ℤ) := by have := ht_tup.y3_gt_one; omega
    exact mul_pos (mul_pos hr2 hr4) hy3
  obtain ⟨y4, hy4_gt, _, hZ4_eq, _⟩ := ht_tup.exists_y4
  have hZ4_pos : 0 < t.Z4 := by
    rw [hZ4_eq]
    have hr2 : 0 < t.r2 ^ 2 := sq_pos_of_one_le_abs ht_tup.r2_abs_ge_one
    have hr3 : 0 < t.r3 ^ 2 := sq_pos_of_one_le_abs ht_tup.r3_abs_ge_one
    have hy4 : (0 : ℤ) < (y4 : ℤ) := by omega
    exact mul_pos (mul_pos hr2 hr3) hy4
  have hh_zpos : (0 : ℤ) < (t.h : ℤ) := by omega
  have hZ2'_pos : 0 < t.Z2' := pos_of_mul_pos_right (hZ2_eq.symm ▸ hZ2_pos) hh_zpos.le
  have hZ3'_pos : 0 < t.Z3' := pos_of_mul_pos_right (hZ3_eq.symm ▸ hZ3_pos) hh_zpos.le
  have hH0_mul : (t.h : ℤ) * (H0Of t.d' t.h : ℤ) = (t.d' : ℤ) ^ 2 := by
    have : t.h * H0Of t.d' t.h = t.d' ^ 2 :=
      Nat.mul_div_cancel' (dvd_pow hh_dvd (by decide : 2 ≠ 0))
    exact_mod_cast this
  have hsum_lt : t.Z2' + t.Z3' < (H0Of t.d' t.h : ℤ) := by
    have hZ4_def : t.Z4 = (t.d' : ℤ) ^ 2 - t.Z2 - t.Z3 := rfl
    have hmul_lt : (t.h : ℤ) * (t.Z2' + t.Z3') < (t.h : ℤ) * (H0Of t.d' t.h : ℤ) := by
      linarith only [hZ2_eq, hZ3_eq, hZ4_pos, hZ4_def, hH0_mul]
    exact lt_of_mul_lt_mul_left hmul_lt hh_zpos.le
  have hk_lt : |(k : ℝ)| < 2 * (H0Of t.d' t.h : ℝ) /
      Real.sqrt ((md.a2 : ℝ) ^ 2 + (md.b2 : ℝ) ^ 2) :=
    md.h_k_bound t.Z2' t.Z3' s k hsk_eq hZ2'_pos hZ3'_pos hsum_lt hrec.2.2.1
  let K : ℝ := 2 * (H0Of t.d' t.h : ℝ) / Real.sqrt ((md.a2 : ℝ) ^ 2 + (md.b2 : ℝ) ^ 2)
  let Mk : ℕ := ⌊K⌋₊
  have hk_Icc : k ∈ Finset.Icc (-(Mk : ℤ)) (Mk : ℤ) := by
    rw [Finset.mem_Icc]
    have hK_lt : K < (Mk : ℝ) + 1 := Nat.lt_floor_add_one K
    have hk_pos : (k : ℝ) < (Mk : ℝ) + 1 := lt_of_le_of_lt (le_abs_self _) (hk_lt.trans hK_lt)
    have hk_neg : -(k : ℝ) < (Mk : ℝ) + 1 := lt_of_le_of_lt (neg_le_abs _) (hk_lt.trans hK_lt)
    have h1 : k < (Mk : ℤ) + 1 := by exact_mod_cast hk_pos
    have h2 : -k < (Mk : ℤ) + 1 := by exact_mod_cast hk_neg
    omega
  have hs_mem : s ∈ sSublevelSet B t.d' t.h l hv k := by
    let F := m1ZeroQuartic (d2Of t.d' t.h) t.h (ghOf t.d' t.h) md.a1 md.b1 md.a2 md.b2 k
    let Z2p : Polynomial ℤ :=
      Polynomial.C (t.h : ℤ) * (Polynomial.C md.a1 * Polynomial.X + Polynomial.C (md.a2 * k))
    let Z3p : Polynomial ℤ :=
      Polynomial.C (t.h : ℤ) * (Polynomial.C md.b1 * Polynomial.X + Polynomial.C (md.b2 * k))
    let Z4p : Polynomial ℤ := Polynomial.C ((t.d' : ℤ) ^ 2) - Z2p - Z3p
    let S2p : Polynomial ℤ := Z2p * Z3p + Z2p * Z4p + Z3p * Z4p
    have hpeq := md.h_poly_eq k Z2p Z3p Z4p S2p rfl rfl rfl rfl
    have hev := congrArg (Polynomial.eval s) hpeq
    have hZ2p_ev : Z2p.eval s = t.Z2 := by
      have hz2' : t.Z2' = s * md.a1 + k * md.a2 := by
        simpa using congrFun hsk_eq 0
      simp only [Z2p, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
      rw [← hZ2_eq, hz2']
      ring
    have hZ3p_ev : Z3p.eval s = t.Z3 := by
      have hz3' : t.Z3' = s * md.b1 + k * md.b2 := by
        simpa using congrFun hsk_eq 1
      simp only [Z3p, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
      rw [← hZ3_eq, hz3']
      ring
    have hZ4p_ev : Z4p.eval s = t.Z4 := by
      simp only [Z4p, Polynomial.eval_sub, Polynomial.eval_C, hZ2p_ev, hZ3p_ev]
      rfl
    have hS2p_ev : S2p.eval s = t.S2 := by
      simp only [S2p, Polynomial.eval_add, Polynomial.eval_mul, hZ2p_ev, hZ3p_ev, hZ4p_ev]
      rfl
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C,
      hZ2p_ev, hZ3p_ev, hZ4p_ev, hS2p_ev] at hev
    rw [← ht_tup.disc_eq] at hev
    have hd'2_ne : (t.d' : ℤ) ^ 2 ≠ 0 := by
      have := ht_tup.d'_pos
      positivity
    have hF_ev : F.eval s = (t.D : ℤ) * (t.g : ℤ) ^ 2 * (t.r2 * t.r3 * t.r4) ^ 6 := by
      have hev' : (t.d' : ℤ) ^ 2 * F.eval s =
          (t.d' : ℤ) ^ 2 * ((t.D : ℤ) * (t.g : ℤ) ^ 2 * (t.r2 * t.r3 * t.r4) ^ 6) :=
        hev.trans (mul_comm _ _)
      exact mul_left_cancel₀ hd'2_ne hev'
    have hmap_ev : (F.map (Int.castRingHom ℝ)).eval (s : ℝ) = ((F.eval s : ℤ) : ℝ) := by
      rw [Polynomial.eval_map]
      simpa [Polynomial.eval₂_id] using
        (Polynomial.hom_eval₂ F (RingHom.id ℤ) (Int.castRingHom ℝ) s).symm
    change |(F.map (Int.castRingHom ℝ)).eval (s : ℝ)| ≤ 2 * B ^ ((566 : ℝ) / 100)
    rw [hmap_ev, hF_ev]
    push_cast
    have hD_nn : (0 : ℝ) ≤ (t.D : ℝ) := Nat.cast_nonneg _
    have hg_sq : (t.g : ℝ) ^ 2 ≤ B ^ ((16 : ℝ) / 10) := by
      calc (t.g : ℝ) ^ 2 ≤ (B ^ ((8 : ℝ) / 10)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) ht.2.2 2
        _ = B ^ ((16 : ℝ) / 10) := by
            rw [← Real.rpow_natCast (B ^ _), ← Real.rpow_mul hB_pos.le]
            norm_num
    have heven6 : Even 6 := ⟨3, rfl⟩
    have hr6 : ((t.r2 : ℝ) * (t.r3 : ℝ) * (t.r4 : ℝ)) ^ 6 ≤ B ^ ((6 : ℝ) / 100) := by
      have h1 : |((t.r2 : ℝ) * (t.r3 : ℝ) * (t.r4 : ℝ))| ≤ B ^ ((1 : ℝ) / 100) := by
        have h := ht.1.2.1
        push_cast at h
        exact h
      have h2 : |((t.r2 : ℝ) * (t.r3 : ℝ) * (t.r4 : ℝ))| ^ 6 ≤ (B ^ ((1 : ℝ) / 100)) ^ 6 :=
        pow_le_pow_left₀ (abs_nonneg _) h1 6
      have h3 : |((t.r2 : ℝ) * (t.r3 : ℝ) * (t.r4 : ℝ))| ^ 6 =
          ((t.r2 : ℝ) * (t.r3 : ℝ) * (t.r4 : ℝ)) ^ 6 := by
        rw [← abs_pow, abs_of_nonneg (heven6.pow_nonneg _)]
      have h4 : (B ^ ((1 : ℝ) / 100)) ^ 6 = B ^ ((6 : ℝ) / 100) := by
        rw [← Real.rpow_natCast (B ^ _), ← Real.rpow_mul hB_pos.le]
        norm_num
      linarith only [h2, h3, h4]
    have hprod_nn : 0 ≤ (t.D : ℝ) * (t.g : ℝ) ^ 2 * ((t.r2 : ℝ) * (t.r3 : ℝ) * (t.r4 : ℝ)) ^ 6 :=
      mul_nonneg (mul_nonneg hD_nn (sq_nonneg _)) (heven6.pow_nonneg _)
    rw [abs_of_nonneg hprod_nn]
    have hexp : 2 * B ^ 4 * B ^ ((16 : ℝ) / 10) * B ^ ((6 : ℝ) / 100) =
        2 * B ^ ((566 : ℝ) / 100) := by
      rw [← Real.rpow_natCast B 4, mul_assoc 2, ← Real.rpow_add hB_pos, mul_assoc 2,
        ← Real.rpow_add hB_pos]
      norm_num
    calc (t.D : ℝ) * (t.g : ℝ) ^ 2 * ((t.r2 : ℝ) * (t.r3 : ℝ) * (t.r4 : ℝ)) ^ 6
        ≤ (2 * B ^ 4) * B ^ ((16 : ℝ) / 10) * B ^ ((6 : ℝ) / 100) := by
          refine mul_le_mul (mul_le_mul ht_tup.D_lt.le hg_sq (sq_nonneg _) (by positivity))
            hr6 (heven6.pow_nonneg _) (by positivity)
      _ = 2 * B ^ ((566 : ℝ) / 100) := hexp
  have hks_mem : (k, s) ∈ ksFinset B hB_pos (t.d', t.h, l) := by
    unfold ksFinset
    rw [dif_pos hv, Finset.mem_biUnion]
    refine ⟨k, hk_Icc, Finset.mem_image.mpr ?_⟩
    exact ⟨s, (Set.Finite.mem_toFinset _).mpr hs_mem, rfl⟩
  refine ⟨l, k, s, hr_mem, hdhl_mem, hks_mem, ?_⟩
  rw [minkBasis4_eq hv]
  exact hsk_eq

theorem m1_zero_subcase2a :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, (10 : ℝ) ^ 10 ≤ B →
      Set.Finite
          {t : M1ZeroTuple | IsM1ZeroPart2 B t ∧ 1 ≤ t.g ∧ (t.g : ℝ) ≤ B ^ ((8 : ℝ) / 10)} ∧
        (Set.ncard
            {t : M1ZeroTuple | IsM1ZeroPart2 B t ∧ 1 ≤ t.g ∧ (t.g : ℝ) ≤ B ^ ((8 : ℝ) / 10)} :
            ℝ) ≤
          C * B ^ ((396 : ℝ) / 100) := by
  classical
  obtain ⟨C1, hC1_pos, htau⟩ := tau_le_const_mul_rpow ((1 : ℝ) / 2000) (by norm_num)
  refine ⟨5760 * C1 ^ 4, by positivity, fun B hB => ?_⟩
  have hB_pos : 0 < B := by positivity
  have hB_ge1 : 1 ≤ B := by linarith [show (1 : ℝ) ≤ (10 : ℝ) ^ 10 by norm_num]
  let S : Set M1ZeroTuple :=
    {t : M1ZeroTuple | IsM1ZeroPart2 B t ∧ 1 ≤ t.g ∧ (t.g : ℝ) ≤ B ^ ((8 : ℝ) / 10)}
  let fiberUnion : Finset ((ℕ × ℕ × ℕ) × (ℤ × ℤ)) :=
    (DHLSet B).biUnion (fun p => (ksFinset B hB_pos p).image (fun ks => (p, ks)))
  let totalFinset : Finset ((ℤ × ℤ × ℤ) × ((ℕ × ℕ × ℕ) × (ℤ × ℤ))) :=
    RSet B ×ˢ fiberUnion
  let enc : M1ZeroTuple → (ℤ × ℤ × ℤ) × ((ℕ × ℕ × ℕ) × (ℤ × ℤ)) := fun t =>
    if ht : t ∈ S then
      let hex := exists_encoding hB ht
      let l := Classical.choose hex
      let hex2 := Classical.choose_spec hex
      let k := Classical.choose hex2
      let hex3 := Classical.choose_spec hex2
      let s := Classical.choose hex3
      ((t.r2, t.r3, t.r4), ((t.d', t.h, l), (k, s)))
    else
      ((0, 0, 0), ((0, 0, 0), (0, 0)))
  have henc_mem : ∀ t ∈ S, enc t ∈ (totalFinset : Set _) := by
    intro t ht
    simp only [enc, dif_pos ht, Finset.mem_coe, totalFinset, fiberUnion, Finset.mem_product,
      Finset.mem_biUnion, Finset.mem_image]
    have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (exists_encoding hB ht)))
    refine ⟨hspec.1, (t.d', t.h, Classical.choose (exists_encoding hB ht)), hspec.2.1,
      (Classical.choose (Classical.choose_spec (exists_encoding hB ht)),
        Classical.choose (Classical.choose_spec (Classical.choose_spec (exists_encoding hB ht)))),
      hspec.2.2.1, rfl⟩
  have hvec_congr : ∀ {d1 d2 h1 h2 l1 l2 : ℕ} {s1 s2 k1 k2 : ℤ},
      d1 = d2 → h1 = h2 → l1 = l2 → s1 = s2 → k1 = k2 →
      s1 • (![(minkBasis4 d1 h1 l1).1, (minkBasis4 d1 h1 l1).2.1] : Fin 2 → ℤ) +
        k1 • (![(minkBasis4 d1 h1 l1).2.2.1, (minkBasis4 d1 h1 l1).2.2.2] : Fin 2 → ℤ) =
      s2 • (![(minkBasis4 d2 h2 l2).1, (minkBasis4 d2 h2 l2).2.1] : Fin 2 → ℤ) +
        k2 • (![(minkBasis4 d2 h2 l2).2.2.1, (minkBasis4 d2 h2 l2).2.2.2] : Fin 2 → ℤ) := by
    rintro _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl
    rfl
  have henc_inj : Set.InjOn enc S := by
    intro t1 ht1 t2 ht2 heq
    simp only [enc, dif_pos ht1, dif_pos ht2, Prod.mk.injEq] at heq
    rcases heq with ⟨⟨hr2, hr3, hr4⟩, ⟨hd', hh, hl⟩, ⟨hk, hs⟩⟩
    have hspec1 := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (exists_encoding hB ht1)))).2.2.2
    have hspec2 := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (exists_encoding hB ht2)))).2.2.2
    have hZ'_vec : (![t1.Z2', t1.Z3'] : Fin 2 → ℤ) = ![t2.Z2', t2.Z3'] :=
      hspec1.trans ((hvec_congr hd' hh hl hs hk).trans hspec2.symm)
    have hZ2' : t1.Z2' = t2.Z2' := congrFun hZ'_vec 0
    have hZ3' : t1.Z3' = t2.Z3' := congrFun hZ'_vec 1
    have hh1_dvd_y2 : t1.h ∣ t1.y2 := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
    have hh2_dvd_y2 : t2.h ∣ t2.y2 := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
    have hh1_dvd_y3 : t1.h ∣ t1.y3 := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
    have hh2_dvd_y3 : t2.h ∣ t2.y3 := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
    have hZ2_1 : (t1.h : ℤ) * t1.Z2' = t1.Z2 :=
      Int.mul_ediv_cancel' (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hh1_dvd_y2) _)
    have hZ2_2 : (t2.h : ℤ) * t2.Z2' = t2.Z2 :=
      Int.mul_ediv_cancel' (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hh2_dvd_y2) _)
    have hZ3_1 : (t1.h : ℤ) * t1.Z3' = t1.Z3 :=
      Int.mul_ediv_cancel' (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hh1_dvd_y3) _)
    have hZ3_2 : (t2.h : ℤ) * t2.Z3' = t2.Z3 :=
      Int.mul_ediv_cancel' (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hh2_dvd_y3) _)
    have hZ2_eq : t1.Z2 = t2.Z2 := by rw [← hZ2_1, ← hZ2_2, hh, hZ2']
    have hZ3_eq : t1.Z3 = t2.Z3 := by rw [← hZ3_1, ← hZ3_2, hh, hZ3']
    have hr2_ne : t1.r2 ^ 2 ≠ 0 := (sq_pos_of_one_le_abs ht1.1.1.1.r2_abs_ge_one).ne'
    have hr3_ne : t1.r3 ^ 2 ≠ 0 := (sq_pos_of_one_le_abs ht1.1.1.1.r3_abs_ge_one).ne'
    have hr4_ne : t1.r4 ^ 2 ≠ 0 := (sq_pos_of_one_le_abs ht1.1.1.1.r4_abs_ge_one).ne'
    have hy2 : t1.y2 = t2.y2 := by
      unfold M1ZeroTuple.Z2 at hZ2_eq
      rw [← hr3, ← hr4] at hZ2_eq
      exact_mod_cast mul_left_cancel₀ (mul_ne_zero hr3_ne hr4_ne) hZ2_eq
    have hy3 : t1.y3 = t2.y3 := by
      unfold M1ZeroTuple.Z3 at hZ3_eq
      rw [← hr2, ← hr4] at hZ3_eq
      exact_mod_cast mul_left_cancel₀ (mul_ne_zero hr2_ne hr4_ne) hZ3_eq
    obtain ⟨hD, hg⟩ :=
      m1_zero_recovery_and_lattice.2.1.1 B t1 t2 ht1.1.1.1 ht2.1.1.1 hr2 hr3 hr4 hd' hy2 hy3
    exact M1ZeroTuple.ext hr2 hr3 hr4 hd' hy2 hy3 hD hg
  have hfin : S.Finite :=
    (totalFinset.finite_toSet.subset (Set.image_subset_iff.mpr henc_mem)).of_finite_image henc_inj
  refine ⟨hfin, ?_⟩
  have hnc_le : S.ncard ≤ totalFinset.card := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard_of_injOn enc henc_mem henc_inj totalFinset.finite_toSet
  have hnc_le' : (S.ncard : ℝ) ≤ (totalFinset.card : ℝ) := by exact_mod_cast hnc_le
  have hfiber_card : (fiberUnion.card : ℝ) ≤
      ((DHLSet B).card : ℝ) * (360 * B ^ ((293 : ℝ) / 100)) := by
    have h1 : fiberUnion.card ≤
        ∑ p ∈ DHLSet B, ((ksFinset B hB_pos p).image (fun ks => (p, ks))).card :=
      Finset.card_biUnion_le
    have h1' : (fiberUnion.card : ℝ) ≤
        ∑ p ∈ DHLSet B, (((ksFinset B hB_pos p).image (fun ks => (p, ks))).card : ℝ) := by
      exact_mod_cast h1
    refine h1'.trans ?_
    calc ∑ p ∈ DHLSet B, (((ksFinset B hB_pos p).image (fun ks => (p, ks))).card : ℝ)
        ≤ ∑ _p ∈ DHLSet B, (360 * B ^ ((293 : ℝ) / 100)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have himg : (((ksFinset B hB_pos p).image (fun ks => (p, ks))).card : ℝ) ≤
              ((ksFinset B hB_pos p).card : ℝ) := by
            exact_mod_cast Finset.card_image_le
          obtain ⟨hv, hd'_le⟩ := validDHL_of_mem_DHLSet hB_pos hp
          exact himg.trans (card_ksFinset_le hB hv hd'_le)
      _ = ((DHLSet B).card : ℝ) * (360 * B ^ ((293 : ℝ) / 100)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hR_le : ((RSet B).card : ℝ) ≤ 8 * C1 ^ 2 * B ^ ((11 : ℝ) / 1000) :=
    card_RSet_le hC1_pos htau hB
  have hDHL_le : ((DHLSet B).card : ℝ) ≤ 2 * C1 ^ 2 * B ^ ((1012 : ℝ) / 1000) :=
    card_DHLSet_le hC1_pos htau hB
  have htot_eq : (totalFinset.card : ℝ) = ((RSet B).card : ℝ) * (fiberUnion.card : ℝ) := by
    simp [totalFinset]
  have hexp_sum : B ^ ((11 : ℝ) / 1000) * B ^ ((1012 : ℝ) / 1000) * B ^ ((293 : ℝ) / 100) =
      B ^ ((3953 : ℝ) / 1000) := by
    rw [← Real.rpow_add hB_pos, ← Real.rpow_add hB_pos]
    norm_num
  have hexp_le : B ^ ((3953 : ℝ) / 1000) ≤ B ^ ((396 : ℝ) / 100) :=
    Real.rpow_le_rpow_of_exponent_le hB_ge1 (by norm_num)
  calc (S.ncard : ℝ)
      ≤ (totalFinset.card : ℝ) := hnc_le'
    _ = ((RSet B).card : ℝ) * (fiberUnion.card : ℝ) := htot_eq
    _ ≤ (8 * C1 ^ 2 * B ^ ((11 : ℝ) / 1000)) *
          ((2 * C1 ^ 2 * B ^ ((1012 : ℝ) / 1000)) * (360 * B ^ ((293 : ℝ) / 100))) := by
        refine mul_le_mul hR_le ?_ (Nat.cast_nonneg _) (by positivity)
        exact hfiber_card.trans (mul_le_mul_of_nonneg_right hDHL_le (by positivity))
    _ = 5760 * C1 ^ 4 *
          (B ^ ((11 : ℝ) / 1000) * B ^ ((1012 : ℝ) / 1000) * B ^ ((293 : ℝ) / 100)) := by ring
    _ = 5760 * C1 ^ 4 * B ^ ((3953 : ℝ) / 1000) := by rw [hexp_sum]
    _ ≤ 5760 * C1 ^ 4 * B ^ ((396 : ℝ) / 100) := by gcongr

end Cl3SecondMoment
end
