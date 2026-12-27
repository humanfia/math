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
import Formal.Cl3SecondMoment.D_v1_zero_tuple
import Formal.Cl3SecondMoment.L1_harmonic_and_power_sums
import Formal.Cl3SecondMoment.L4_1_red
import Formal.Cl3SecondMoment.D_arith_funcs
import Formal.Cl3SecondMoment.D_cl_torsion
import Formal.Cl3SecondMoment.D_ideal_prim_conj
import Formal.Cl3SecondMoment.D_imag_quad
import Formal.Cl3SecondMoment.D_minkowski_red_ideal
import Formal.Cl3SecondMoment.D_neg_fund_disc
import Formal.Cl3SecondMoment.D_rank2_datum
import Formal.Cl3SecondMoment.D_rank2_pair

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private def rotFin : Fin 3 → Fin 3
  | 0 => 1
  | 1 => 2
  | 2 => 0

private lemma rotFin_injective : Function.Injective rotFin := by
  decide

private def v1ZeroRot (t : V1ZeroTuple) : V1ZeroTuple where
  d2 := t.d3
  d3 := t.d4
  d4 := t.d2
  m2 := t.m3
  m3 := t.m4
  m4 := t.m2
  q2 := t.q3
  q3 := t.q4
  q4 := t.q2

private lemma v1ZeroRot_d (t : V1ZeroTuple) (j : Fin 3) :
    (v1ZeroRot t).d j = t.d (rotFin j) := by
  fin_cases j <;> rfl

private lemma v1ZeroRot_m (t : V1ZeroTuple) (j : Fin 3) :
    (v1ZeroRot t).m j = t.m (rotFin j) := by
  fin_cases j <;> rfl

private lemma v1ZeroRot_q (t : V1ZeroTuple) (j : Fin 3) :
    (v1ZeroRot t).q j = t.q (rotFin j) := by
  fin_cases j <;> rfl

private lemma v1ZeroRot_X (t : V1ZeroTuple) (j : Fin 3) :
    (v1ZeroRot t).X j = t.X (rotFin j) := by
  fin_cases j <;> rfl

private lemma v1ZeroRot_cubed (t : V1ZeroTuple) :
    v1ZeroRot (v1ZeroRot (v1ZeroRot t)) = t := by
  cases t
  rfl

private lemma v1ZeroRot_qprod (t : V1ZeroTuple) :
    (v1ZeroRot t).q2 * (v1ZeroRot t).q3 * (v1ZeroRot t).q4 =
      t.q2 * t.q3 * t.q4 := by
  dsimp [v1ZeroRot]
  ring

private lemma v1ZeroRot_valid {B : ℝ} {t : V1ZeroTuple} (ht : IsV1ZeroTuple B t) :
    IsV1ZeroTuple B (v1ZeroRot t) where
  d_pos j := by
    rw [v1ZeroRot_d]
    exact ht.d_pos (rotFin j)
  m_pos j := by
    rw [v1ZeroRot_m]
    exact ht.m_pos (rotFin j)
  q_ne_zero j := by
    rw [v1ZeroRot_q]
    exact ht.q_ne_zero (rotFin j)
  d_squarefree j := by
    rw [v1ZeroRot_d]
    exact ht.d_squarefree (rotFin j)
  d_coprime j k hjk := by
    rw [v1ZeroRot_d, v1ZeroRot_d]
    exact ht.d_coprime _ _ (rotFin_injective.ne hjk)
  d_m_coprime j k := by
    rw [v1ZeroRot_d, v1ZeroRot_m]
    exact ht.d_m_coprime _ _
  q_dm_coprime j k l hjk hjl hkl := by
    rw [v1ZeroRot_q, v1ZeroRot_d, v1ZeroRot_m, v1ZeroRot_d, v1ZeroRot_m]
    exact ht.q_dm_coprime _ _ _
      (rotFin_injective.ne hjk) (rotFin_injective.ne hjl) (rotFin_injective.ne hkl)
  ddmm_lt j k l hjk hjl hkl := by
    rw [v1ZeroRot_d, v1ZeroRot_d, v1ZeroRot_m, v1ZeroRot_m]
    exact ht.ddmm_lt _ _ _
      (rotFin_injective.ne hjk) (rotFin_injective.ne hjl) (rotFin_injective.ne hkl)
  ddq_lt j k l hjk hjl hkl := by
    rw [v1ZeroRot_d, v1ZeroRot_d, v1ZeroRot_q]
    exact ht.ddq_lt _ _ _
      (rotFin_injective.ne hjk) (rotFin_injective.ne hjl) (rotFin_injective.ne hkl)
  qq_dvd j k l hjk hjl hkl := by
    rw [v1ZeroRot_q, v1ZeroRot_q, v1ZeroRot_X, v1ZeroRot_X, v1ZeroRot_X]
    exact ht.qq_dvd _ _ _
      (rotFin_injective.ne hjk) (rotFin_injective.ne hjl) (rotFin_injective.ne hkl)
  qprod_sq_dvd j k l hjk hjl hkl := by
    rw [v1ZeroRot_qprod, v1ZeroRot_X, v1ZeroRot_X, v1ZeroRot_X]
    exact ht.qprod_sq_dvd _ _ _
      (rotFin_injective.ne hjk) (rotFin_injective.ne hjl) (rotFin_injective.ne hkl)

private def signOfBool (b : Bool) : ℤ :=
  if b then 1 else -1

private lemma sign_mul_natAbs (z : ℤ) :
    signOfBool (decide (0 ≤ z)) * (z.natAbs : ℤ) = z := by
  cases z with
  | ofNat n =>
    simp [signOfBool]
  | negSucc n =>
    simp only [signOfBool, Int.natAbs_negSucc]
    have hnot : ¬ (0 : ℤ) ≤ Int.negSucc n := by omega
    simp only [decide_eq_false hnot, Bool.false_eq_true, ↓reduceIte]
    omega

private lemma int_dvd_natAbs_cast (z : ℤ) : z ∣ (z.natAbs : ℤ) := by
  rcases Int.natAbs_eq z with h | h
  · exact ⟨1, by linarith⟩
  · exact ⟨-1, by linarith⟩

private lemma natAbs_dvd_of_int_dvd {a b : ℤ} (h : a ∣ b) : a.natAbs ∣ b.natAbs := by
  rcases h with ⟨c, rfl⟩
  exact ⟨c.natAbs, Int.natAbs_mul a c⟩

private lemma eq_one_of_dvd_of_coprime {a b : ℕ} (hdiv : a ∣ b) (hcop : Nat.Coprime a b) :
    a = 1 := by
  calc
    a = Nat.gcd a b := (Nat.gcd_eq_left hdiv).symm
    _ = 1 := hcop

private lemma eq_sq_and_cube_of_cube_eq_sq {x y : ℕ} (hx : 1 ≤ x) (h : x ^ 3 = y ^ 2) :
    ∃ u : ℕ, 1 ≤ u ∧ x = u ^ 2 ∧ y = u ^ 3 := by
  have hx2_dvd_y2 : x ^ 2 ∣ y ^ 2 := ⟨x, by rw [← h]; ring⟩
  have hx_dvd_y : x ∣ y := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hx2_dvd_y2
  rcases hx_dvd_y with ⟨u, rfl⟩
  have hx2_pos : 0 < x ^ 2 := by positivity
  have hxeq : x ^ 2 * x = x ^ 2 * u ^ 2 := by
    calc
      x ^ 2 * x = x ^ 3 := by ring
      _ = (x * u) ^ 2 := h
      _ = x ^ 2 * u ^ 2 := by ring
  have hxu : x = u ^ 2 := Nat.eq_of_mul_eq_mul_left hx2_pos hxeq
  have hu1 : 1 ≤ u := by
    by_contra hu0
    have : u = 0 := by omega
    subst this
    omega
  refine ⟨u, hu1, hxu, ?_⟩
  rw [hxu]
  ring

private lemma exists_squarefree_mul_sq :
    ∀ n : ℕ, 1 ≤ n → ∃ s t : ℕ, 1 ≤ s ∧ 1 ≤ t ∧ Squarefree s ∧ n = s * t ^ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hsf : Squarefree n
    · exact ⟨n, 1, hn, le_rfl, hsf, by ring⟩
    · simp only [Squarefree, not_forall] at hsf
      rcases hsf with ⟨d, hdvd, hnotunit⟩
      have hd0 : d ≠ 0 := by
        rintro rfl
        simp only [mul_zero, zero_dvd_iff] at hdvd
        omega
      have hd2 : 2 ≤ d := by
        have h1 : d ≠ 1 := fun h1 => hnotunit (by rw [h1]; exact isUnit_one)
        omega
      rcases hdvd with ⟨m, hm⟩
      have hm_pos : 1 ≤ m := by
        by_contra hm0
        have : m = 0 := by omega
        rw [this, mul_zero] at hm
        omega
      have hm_lt : m < n := by
        have h4 : 4 ≤ d * d := by nlinarith
        nlinarith
      rcases ih m hm_lt hm_pos with ⟨s, t, hs1, ht1, hsf_s, hms⟩
      refine ⟨s, t * d, hs1, by nlinarith, hsf_s, ?_⟩
      rw [hm, hms]
      ring

private lemma dvd_of_squarefree_dvd_sq {s k : ℕ} (hs : Squarefree s) (h : s ∣ k ^ 2) : s ∣ k := by
  have hs0 : 0 < s := Nat.pos_of_ne_zero hs.ne_zero
  set g := Nat.gcd s k
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left k hs0
  rcases Nat.gcd_dvd_left s k with ⟨s', hs'⟩
  rcases Nat.gcd_dvd_right s k with ⟨k', hk'⟩
  have hcop : Nat.Coprime s' k' := by
    have hdiv := Nat.coprime_div_gcd_div_gcd hg0
    have hs'_eq : s / g = s' := by rw [hs', Nat.mul_div_cancel_left _ hg0]
    have hk'_eq : k / g = k' := by rw [hk', Nat.mul_div_cancel_left _ hg0]
    rwa [hs'_eq, hk'_eq] at hdiv
  have hmul : g * s' ∣ g * (g * k' ^ 2) := by
    rw [← hs']
    have hk2 : k ^ 2 = g * (g * k' ^ 2) := by rw [hk']; ring
    rwa [← hk2]
  have hs'_dvd : s' ∣ g * k' ^ 2 := (mul_dvd_mul_iff_left hg0.ne').mp hmul
  have hs'_dvd_g : s' ∣ g := (hcop.pow_right 2).dvd_of_dvd_mul_right hs'_dvd
  have hs'2_dvd_s : s' * s' ∣ s := by
    rw [hs']
    exact mul_dvd_mul_right hs'_dvd_g s'
  have hs'_eq : s' = 1 := Nat.isUnit_iff.mp (hs s' hs'2_dvd_s)
  rw [hs', hs'_eq, mul_one]
  exact Nat.gcd_dvd_right s k

private lemma v1Zero_case1_param {B : ℝ} {t : V1ZeroTuple}
    (ht : IsV1ZeroTuple B t) (hX : t.X 0 = t.X 1) :
    t.d2 = 1 ∧ t.d3 = 1 ∧
    ∃ gm gq s2 t2 s3 t3 q4t : ℕ,
      1 ≤ gm ∧ 1 ≤ gq ∧ 1 ≤ s2 ∧ 1 ≤ t2 ∧ 1 ≤ s3 ∧ 1 ≤ t3 ∧ 1 ≤ q4t ∧
      t.m2 = gm * (s2 * t2 ^ 2) ^ 2 ∧
      t.m3 = gm * (s3 * t3 ^ 2) ^ 2 ∧
      t.q2.natAbs = gq * (s3 * t3 ^ 2) ^ 3 ∧
      t.q3.natAbs = gq * (s2 * t2 ^ 2) ^ 3 ∧
      t.q4.natAbs = gq * s2 ^ 2 * t2 ^ 3 * s3 ^ 2 * t3 ^ 3 * q4t := by
  set aq2 := t.q2.natAbs
  set aq3 := t.q3.natAbs
  set aq4 := t.q4.natAbs
  have hm2_pos : 1 ≤ t.m2 := ht.m_pos 0
  have hm3_pos : 1 ≤ t.m3 := ht.m_pos 1
  have haq2_pos : 1 ≤ aq2 := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (ht.q_ne_zero 0))
  have haq3_pos : 1 ≤ aq3 := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (ht.q_ne_zero 1))
  have haq4_pos : 1 ≤ aq4 := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (ht.q_ne_zero 2))
  have hX0_eq : t.X 0 = ((t.d2 * t.m2 ^ 3 * aq2 ^ 2 : ℕ) : ℤ) := by
    change (t.d2 : ℤ) * (t.m2 : ℤ) ^ 3 * t.q2 ^ 2 = _
    simp only [aq2, Nat.cast_mul, Nat.cast_pow, Int.natCast_natAbs, sq_abs]
  have hX1_eq : t.X 1 = ((t.d3 * t.m3 ^ 3 * aq3 ^ 2 : ℕ) : ℤ) := by
    change (t.d3 : ℤ) * (t.m3 : ℤ) ^ 3 * t.q3 ^ 2 = _
    simp only [aq3, Nat.cast_mul, Nat.cast_pow, Int.natCast_natAbs, sq_abs]
  have hX2_eq : t.X 2 = ((t.d4 * t.m4 ^ 3 * aq4 ^ 2 : ℕ) : ℤ) := by
    change (t.d4 : ℤ) * (t.m4 : ℤ) ^ 3 * t.q4 ^ 2 = _
    simp only [aq4, Nat.cast_mul, Nat.cast_pow, Int.natCast_natAbs, sq_abs]
  have hnat_eq : t.d2 * t.m2 ^ 3 * aq2 ^ 2 = t.d3 * t.m3 ^ 3 * aq3 ^ 2 := by
    exact_mod_cast (hX0_eq.symm.trans (hX.trans hX1_eq))
  have hd2_cop_aq3 : Nat.Coprime t.d2 aq3 := by
    have h : Nat.Coprime aq3 (t.d2 * t.m2 * t.d4 * t.m4) :=
      ht.q_dm_coprime 1 0 2 (by decide) (by decide) (by decide)
    exact (h.coprime_dvd_right ⟨t.m2 * t.d4 * t.m4, by ring⟩).symm
  have hd3_cop_aq2 : Nat.Coprime t.d3 aq2 := by
    have h : Nat.Coprime aq2 (t.d3 * t.m3 * t.d4 * t.m4) :=
      ht.q_dm_coprime 0 1 2 (by decide) (by decide) (by decide)
    exact (h.coprime_dvd_right ⟨t.m3 * t.d4 * t.m4, by ring⟩).symm
  have hd2 : t.d2 = 1 := by
    have hcop1 : Nat.Coprime t.d2 t.d3 := ht.d_coprime 0 1 (by decide)
    have hcop2 : Nat.Coprime t.d2 (t.m3 ^ 3) := (ht.d_m_coprime 0 1).pow_right 3
    have hcop3 : Nat.Coprime t.d2 (aq3 ^ 2) := hd2_cop_aq3.pow_right 2
    have hcop : Nat.Coprime t.d2 (t.d3 * t.m3 ^ 3 * aq3 ^ 2) :=
      (hcop1.mul_right hcop2).mul_right hcop3
    have hdiv : t.d2 ∣ t.d3 * t.m3 ^ 3 * aq3 ^ 2 := by
      rw [← hnat_eq]
      exact ⟨t.m2 ^ 3 * aq2 ^ 2, by ring⟩
    exact eq_one_of_dvd_of_coprime hdiv hcop
  have hd3 : t.d3 = 1 := by
    have hcop1 : Nat.Coprime t.d3 t.d2 := ht.d_coprime 1 0 (by decide)
    have hcop2 : Nat.Coprime t.d3 (t.m2 ^ 3) := (ht.d_m_coprime 1 0).pow_right 3
    have hcop3 : Nat.Coprime t.d3 (aq2 ^ 2) := hd3_cop_aq2.pow_right 2
    have hcop : Nat.Coprime t.d3 (t.d2 * t.m2 ^ 3 * aq2 ^ 2) :=
      (hcop1.mul_right hcop2).mul_right hcop3
    have hdiv : t.d3 ∣ t.d2 * t.m2 ^ 3 * aq2 ^ 2 := by
      rw [hnat_eq]
      exact ⟨t.m3 ^ 3 * aq3 ^ 2, by ring⟩
    exact eq_one_of_dvd_of_coprime hdiv hcop
  have hmq_eq : t.m2 ^ 3 * aq2 ^ 2 = t.m3 ^ 3 * aq3 ^ 2 := by
    simpa [hd2, hd3] using hnat_eq
  set gm := Nat.gcd t.m2 t.m3
  set gq := Nat.gcd aq2 aq3
  have hgm_pos : 0 < gm := Nat.gcd_pos_of_pos_left t.m3 (by omega)
  have hgq_pos : 0 < gq := Nat.gcd_pos_of_pos_left aq3 (by omega)
  set m2' := t.m2 / gm
  set m3' := t.m3 / gm
  set q2' := aq2 / gq
  set q3' := aq3 / gq
  have hm2_eq : t.m2 = gm * m2' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left t.m2 t.m3)).symm
  have hm3_eq : t.m3 = gm * m3' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right t.m2 t.m3)).symm
  have hq2_eq : aq2 = gq * q2' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left aq2 aq3)).symm
  have hq3_eq : aq3 = gq * q3' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right aq2 aq3)).symm
  have hcop_m : Nat.Coprime m2' m3' := Nat.coprime_div_gcd_div_gcd hgm_pos
  have hcop_q : Nat.Coprime q2' q3' := Nat.coprime_div_gcd_div_gcd hgq_pos
  have hm2'_pos : 1 ≤ m2' := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at hm2_eq
    omega
  have hm3'_pos : 1 ≤ m3' := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at hm3_eq
    omega
  have hred_eq : m2' ^ 3 * q2' ^ 2 = m3' ^ 3 * q3' ^ 2 := by
    have hmul : (gm ^ 3 * gq ^ 2) * (m2' ^ 3 * q2' ^ 2) =
        (gm ^ 3 * gq ^ 2) * (m3' ^ 3 * q3' ^ 2) := by
      calc
        (gm ^ 3 * gq ^ 2) * (m2' ^ 3 * q2' ^ 2) = (gm * m2') ^ 3 * (gq * q2') ^ 2 := by ring
        _ = t.m2 ^ 3 * aq2 ^ 2 := by rw [← hm2_eq, ← hq2_eq]
        _ = t.m3 ^ 3 * aq3 ^ 2 := hmq_eq
        _ = (gm * m3') ^ 3 * (gq * q3') ^ 2 := by rw [hm3_eq, hq3_eq]
        _ = (gm ^ 3 * gq ^ 2) * (m3' ^ 3 * q3' ^ 2) := by ring
    exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul
  have hm2'_cube : m2' ^ 3 = q3' ^ 2 := by
    have h1 : m2' ^ 3 ∣ q3' ^ 2 :=
      ((hcop_m.pow_left 3).pow_right 3).dvd_of_dvd_mul_left ⟨q2' ^ 2, by rw [← hred_eq]⟩
    have h2 : q3' ^ 2 ∣ m2' ^ 3 :=
      ((hcop_q.symm.pow_left 2).pow_right 2).dvd_of_dvd_mul_right ⟨m3' ^ 3, by rw [hred_eq]; ring⟩
    exact Nat.dvd_antisymm h1 h2
  have hm3'_cube : m3' ^ 3 = q2' ^ 2 := by
    have h1 : m3' ^ 3 ∣ q2' ^ 2 :=
      ((hcop_m.symm.pow_left 3).pow_right 3).dvd_of_dvd_mul_left ⟨q3' ^ 2, by rw [hred_eq]⟩
    have h2 : q2' ^ 2 ∣ m3' ^ 3 :=
      ((hcop_q.pow_left 2).pow_right 2).dvd_of_dvd_mul_right ⟨m2' ^ 3, by rw [← hred_eq]; ring⟩
    exact Nat.dvd_antisymm h1 h2
  rcases eq_sq_and_cube_of_cube_eq_sq hm2'_pos hm2'_cube with ⟨u2, hu2_pos, hu2_sq, hu2_cb⟩
  rcases eq_sq_and_cube_of_cube_eq_sq hm3'_pos hm3'_cube with ⟨u3, hu3_pos, hu3_sq, hu3_cb⟩
  have hcop_u : Nat.Coprime u2 u3 := by
    have hu2_dvd : u2 ∣ m2' := ⟨u2, by rw [hu2_sq]; ring⟩
    have hu3_dvd : u3 ∣ m3' := ⟨u3, by rw [hu3_sq]; ring⟩
    exact (hcop_m.coprime_dvd_left hu2_dvd).coprime_dvd_right hu3_dvd
  rcases exists_squarefree_mul_sq u2 hu2_pos with ⟨s2, t2, hs2_pos, ht2_pos, hsf_s2, hu2_fac⟩
  rcases exists_squarefree_mul_sq u3 hu3_pos with ⟨s3, t3, hs3_pos, ht3_pos, hsf_s3, hu3_fac⟩
  have hcop_s : Nat.Coprime s2 s3 := by
    have hs2_dvd : s2 ∣ u2 := ⟨t2 ^ 2, hu2_fac⟩
    have hs3_dvd : s3 ∣ u3 := ⟨t3 ^ 2, hu3_fac⟩
    exact (hcop_u.coprime_dvd_left hs2_dvd).coprime_dvd_right hs3_dvd
  have hqq_dvd_diff : t.q2 * t.q3 ∣ t.X 2 - t.X 0 - t.X 1 :=
    ht.qq_dvd 2 0 1 (by decide) (by decide) (by decide)
  have hqq_dvd_X0 : t.q2 * t.q3 ∣ t.X 0 := by
    have hdiv_nat : aq2 * aq3 ∣ t.d2 * t.m2 ^ 3 * aq2 ^ 2 := by
      refine ⟨gm ^ 3 * u2 ^ 3 * u3 ^ 3, ?_⟩
      rw [hd2, hm2_eq, hq2_eq, hq3_eq, hu2_sq, hu2_cb, hu3_cb]
      ring
    have hdiv_int : ((aq2 * aq3 : ℕ) : ℤ) ∣ t.X 0 := by
      rw [hX0_eq]
      exact_mod_cast hdiv_nat
    have hnat_mul : (t.q2 * t.q3).natAbs = aq2 * aq3 := Int.natAbs_mul t.q2 t.q3
    exact dvd_trans (by rw [← hnat_mul]; exact int_dvd_natAbs_cast (t.q2 * t.q3)) hdiv_int
  have hqq_dvd_X2 : t.q2 * t.q3 ∣ t.X 2 := by
    have h2 : t.q2 * t.q3 ∣ t.X 0 + t.X 1 := by
      rw [← hX]
      exact dvd_add hqq_dvd_X0 hqq_dvd_X0
    have hsum : t.X 2 - t.X 0 - t.X 1 + (t.X 0 + t.X 1) = t.X 2 := by ring
    rw [← hsum]
    exact dvd_add hqq_dvd_diff h2
  have haq_dvd_X2 : aq2 * aq3 ∣ t.d4 * t.m4 ^ 3 * aq4 ^ 2 := by
    have h1 := natAbs_dvd_of_int_dvd hqq_dvd_X2
    rw [Int.natAbs_mul, hX2_eq, Int.natAbs_natCast] at h1
    exact h1
  have hcop_aq_dm4 : Nat.Coprime (aq2 * aq3) (t.d4 * t.m4 ^ 3) := by
    have h2 : Nat.Coprime aq2 (t.d3 * t.m3 * t.d4 * t.m4) :=
      ht.q_dm_coprime 0 1 2 (by decide) (by decide) (by decide)
    have h3 : Nat.Coprime aq3 (t.d2 * t.m2 * t.d4 * t.m4) :=
      ht.q_dm_coprime 1 0 2 (by decide) (by decide) (by decide)
    have h2d : Nat.Coprime aq2 t.d4 :=
      h2.coprime_dvd_right ⟨t.d3 * t.m3 * t.m4, by ring⟩
    have h2m : Nat.Coprime aq2 t.m4 :=
      h2.coprime_dvd_right ⟨t.d3 * t.m3 * t.d4, by ring⟩
    have h3d : Nat.Coprime aq3 t.d4 :=
      h3.coprime_dvd_right ⟨t.d2 * t.m2 * t.m4, by ring⟩
    have h3m : Nat.Coprime aq3 t.m4 :=
      h3.coprime_dvd_right ⟨t.d2 * t.m2 * t.d4, by ring⟩
    exact (h2d.mul_left h3d).mul_right ((h2m.mul_left h3m).pow_right 3)
  have haq_dvd_aq4sq : aq2 * aq3 ∣ aq4 ^ 2 :=
    hcop_aq_dm4.dvd_of_dvd_mul_left haq_dvd_X2
  set A := gq * s2 * t2 ^ 3 * s3 * t3 ^ 3
  have hA_pos : 0 < A := by positivity
  have haq_eq_A : aq2 * aq3 = A ^ 2 * (s2 * s3) := by
    rw [hq2_eq, hq3_eq, hu2_cb, hu3_cb, hu2_fac, hu3_fac]
    dsimp [A]
    ring
  have hA2_dvd : A ^ 2 ∣ aq4 ^ 2 := by
    rw [haq_eq_A] at haq_dvd_aq4sq
    exact dvd_trans ⟨s2 * s3, rfl⟩ haq_dvd_aq4sq
  have hA_dvd : A ∣ aq4 := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hA2_dvd
  rcases hA_dvd with ⟨k, hk⟩
  have hs2s3_dvd_k2 : s2 * s3 ∣ k ^ 2 := by
    have h1 : A ^ 2 * (s2 * s3) ∣ A ^ 2 * k ^ 2 := by
      rw [← haq_eq_A]
      have : aq4 ^ 2 = A ^ 2 * k ^ 2 := by rw [hk]; ring
      rwa [← this]
    exact (mul_dvd_mul_iff_left (by positivity : A ^ 2 ≠ 0)).mp h1
  have hs2_dvd_k : s2 ∣ k :=
    dvd_of_squarefree_dvd_sq hsf_s2 (dvd_trans ⟨s3, rfl⟩ hs2s3_dvd_k2)
  have hs3_dvd_k : s3 ∣ k :=
    dvd_of_squarefree_dvd_sq hsf_s3 (dvd_trans ⟨s2, by ring⟩ hs2s3_dvd_k2)
  have hs2s3_dvd_k : s2 * s3 ∣ k := hcop_s.mul_dvd_of_dvd_of_dvd hs2_dvd_k hs3_dvd_k
  rcases hs2s3_dvd_k with ⟨q4t, hq4t⟩
  have hq4t_pos : 1 ≤ q4t := by
    by_contra h0
    have : q4t = 0 := by omega
    rw [this, mul_zero] at hq4t
    rw [hq4t, mul_zero] at hk
    omega
  refine ⟨hd2, hd3, gm, gq, s2, t2, s3, t3, q4t,
    hgm_pos, hgq_pos, hs2_pos, ht2_pos, hs3_pos, ht3_pos, hq4t_pos, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hm2_eq, hu2_sq, hu2_fac]
  · rw [hm3_eq, hu3_sq, hu3_fac]
  · rw [hq2_eq, hu3_cb, hu3_fac]
  · rw [hq3_eq, hu2_cb, hu2_fac]
  · rw [hk, hq4t]
    dsimp [A]
    ring

private lemma card_filter_mul_le {α : Type*} (S : Finset α) (f : α → ℕ)
    (hf : ∀ x ∈ S, 1 ≤ f x) (N : ℕ) :
    (((S ×ˢ Finset.Icc 1 N).filter (fun p => p.2 * f p.1 ≤ N)).card : ℝ) ≤
      (N : ℝ) * ∑ x ∈ S, (1 : ℝ) / (f x : ℝ) := by
  have hcard :
      ((S ×ˢ Finset.Icc 1 N).filter (fun p => p.2 * f p.1 ≤ N)).card =
        ∑ x ∈ S, ((Finset.Icc 1 N).filter (fun g => g * f x ≤ N)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.card_filter]
  rw [hcard, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  have hfx_pos : 0 < f x := hf x hx
  have hsub :
      (Finset.Icc 1 N).filter (fun g => g * f x ≤ N) ⊆ Finset.Icc 1 (N / f x) := by
    intro g hg
    simp only [Finset.mem_filter, Finset.mem_Icc] at hg ⊢
    exact ⟨hg.1.1, (Nat.le_div_iff_mul_le hfx_pos).mpr hg.2⟩
  have hcle : ((Finset.Icc 1 N).filter (fun g => g * f x ≤ N)).card ≤ N / f x := by
    calc
      ((Finset.Icc 1 N).filter (fun g => g * f x ≤ N)).card
          ≤ (Finset.Icc 1 (N / f x)).card := Finset.card_le_card hsub
      _ = N / f x := by simp [Nat.card_Icc]
  have hreal : (((Finset.Icc 1 N).filter (fun g => g * f x ≤ N)).card : ℝ) ≤
      ((N / f x : ℕ) : ℝ) := by exact_mod_cast hcle
  have hdiv : ((N / f x : ℕ) : ℝ) ≤ (N : ℝ) / (f x : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hfx_pos)]
    exact_mod_cast Nat.div_mul_le_self N (f x)
  calc
    (((Finset.Icc 1 N).filter (fun g => g * f x ≤ N)).card : ℝ)
        ≤ (N : ℝ) / (f x : ℝ) := le_trans hreal hdiv
    _ = (N : ℝ) * ((1 : ℝ) / (f x : ℝ)) := by ring

private lemma sum_prod_one_div_mul {α β : Type*} (s : Finset α) (t : Finset β)
    (f : α → ℝ) (g : β → ℝ) :
    (∑ p ∈ s ×ˢ t, (1 : ℝ) / (f p.1 * g p.2)) =
      (∑ a ∈ s, (1 : ℝ) / f a) * (∑ b ∈ t, (1 : ℝ) / g b) := by
  rw [Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [div_mul_div_comm, one_mul]

private lemma sum_inv_sq_le_two_sub {N : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / ((n : ℝ) ^ 2)) ≤ 2 - (1 : ℝ) / (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp
    norm_num
  | succ k hk ih =>
    have hmem : k + 1 ∉ Finset.Icc 1 k := by simp
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert hmem]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hstep :
        (1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2) ≤
          (1 : ℝ) / (k : ℝ) - (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      push_cast
      have h1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      field_simp
      nlinarith
    linarith

private lemma sum_inv_sq_le_two (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / ((n : ℝ) ^ 2)) ≤ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · simp
  · have h := sum_inv_sq_le_two_sub hpos
    have hnn : (0 : ℝ) ≤ (1 : ℝ) / (N : ℝ) := by positivity
    linarith

private lemma sum_inv_cube_le_two (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / ((n : ℝ) ^ 3)) ≤ 2 := by
  refine le_trans (Finset.sum_le_sum fun n hn => ?_) (sum_inv_sq_le_two N)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  exact one_div_le_one_div_of_le hn2 (by nlinarith)

private abbrev QBase := ℕ × ℕ × ℕ × ℕ × ℕ

private def qBaseWeight (x : QBase) : ℕ :=
  x.1 ^ 2 * x.2.1 ^ 3 * x.2.2.1 ^ 2 * x.2.2.2.1 ^ 3 * x.2.2.2.2

private def qBaseSet (N : ℕ) : Finset QBase :=
  Finset.Icc 1 N ×ˢ
    (Finset.Icc 1 N ×ˢ (Finset.Icc 1 N ×ˢ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N)))

private def qFinset (N : ℕ) : Finset (QBase × ℕ) :=
  (qBaseSet N ×ˢ Finset.Icc 1 N).filter (fun p => p.2 * qBaseWeight p.1 ≤ N)

private def mFinset (N : ℕ) : Finset ((ℕ × ℕ) × ℕ) :=
  ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N) ×ˢ Finset.Icc 1 N).filter
    (fun p => p.2 * (p.1.1 * p.1.2) ≤ N)

private def reconTuple (p : (Bool × Bool × Bool) × (QBase × ℕ) × ((ℕ × ℕ) × ℕ)) :
    V1ZeroTuple where
  d2 := 1
  d3 := 1
  d4 := p.2.2.1.2
  m2 := p.2.2.1.1 * (p.2.1.1.1 * p.2.1.1.2.1 ^ 2) ^ 2
  m3 := p.2.2.1.1 * (p.2.1.1.2.2.1 * p.2.1.1.2.2.2.1 ^ 2) ^ 2
  m4 := p.2.2.2
  q2 := signOfBool p.1.1 * ((p.2.1.2 * (p.2.1.1.2.2.1 * p.2.1.1.2.2.2.1 ^ 2) ^ 3 : ℕ) : ℤ)
  q3 := signOfBool p.1.2.1 * ((p.2.1.2 * (p.2.1.1.1 * p.2.1.1.2.1 ^ 2) ^ 3 : ℕ) : ℤ)
  q4 := signOfBool p.1.2.2 *
    ((p.2.1.2 * p.2.1.1.1 ^ 2 * p.2.1.1.2.1 ^ 3 *
      p.2.1.1.2.2.1 ^ 2 * p.2.1.1.2.2.2.1 ^ 3 * p.2.1.1.2.2.2.2 : ℕ) : ℤ)

private lemma qFinset_card_le {B : ℝ} (hB : 100 < B) :
    ((qFinset (Nat.floor (2 * B))).card : ℝ) ≤ 32 * B * (1 + Real.log (2 * B)) := by
  set N := Nat.floor (2 * B)
  have hwt : ∀ x ∈ qBaseSet N, 1 ≤ qBaseWeight x := by
    intro x hx
    simp only [qBaseSet, Finset.mem_product, Finset.mem_Icc] at hx
    rcases hx with ⟨⟨h1, _⟩, ⟨h2, _⟩, ⟨h3, _⟩, ⟨h4, _⟩, ⟨h5, _⟩⟩
    have h1' : 0 < x.1 := h1
    have h2' : 0 < x.2.1 := h2
    have h3' : 0 < x.2.2.1 := h3
    have h4' : 0 < x.2.2.2.1 := h4
    have h5' : 0 < x.2.2.2.2 := h5
    change 0 < x.1 ^ 2 * x.2.1 ^ 3 * x.2.2.1 ^ 2 * x.2.2.2.1 ^ 3 * x.2.2.2.2
    positivity
  have h1 := card_filter_mul_le (qBaseSet N) qBaseWeight hwt N
  have hsum_eq :
      (∑ x ∈ qBaseSet N, (1 : ℝ) / (qBaseWeight x : ℝ)) =
        (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / ((n : ℝ) ^ 2)) *
        ((∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / ((n : ℝ) ^ 3)) *
        ((∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / ((n : ℝ) ^ 2)) *
        ((∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / ((n : ℝ) ^ 3)) *
          (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ))))) := by
    have hrw : ∀ x : QBase, (qBaseWeight x : ℝ) =
        ((x.1 : ℝ) ^ 2) * (((x.2.1 : ℝ) ^ 3) *
          (((x.2.2.1 : ℝ) ^ 2) * (((x.2.2.2.1 : ℝ) ^ 3) * (x.2.2.2.2 : ℝ)))) := by
      intro x
      dsimp [qBaseWeight]
      push_cast
      ring
    simp_rw [hrw]
    dsimp [qBaseSet]
    rw [sum_prod_one_div_mul (Finset.Icc 1 N) _ (fun a : ℕ => (a : ℝ) ^ 2)
      (fun b : ℕ × ℕ × ℕ × ℕ =>
        ((b.1 : ℝ) ^ 3) * (((b.2.1 : ℝ) ^ 2) * (((b.2.2.1 : ℝ) ^ 3) * (b.2.2.2 : ℝ))))]
    congr 1
    rw [sum_prod_one_div_mul (Finset.Icc 1 N) _ (fun a : ℕ => (a : ℝ) ^ 3)
      (fun b : ℕ × ℕ × ℕ => ((b.1 : ℝ) ^ 2) * (((b.2.1 : ℝ) ^ 3) * (b.2.2 : ℝ)))]
    congr 1
    rw [sum_prod_one_div_mul (Finset.Icc 1 N) _ (fun a : ℕ => (a : ℝ) ^ 2)
      (fun b : ℕ × ℕ => ((b.1 : ℝ) ^ 3) * (b.2 : ℝ))]
    congr 1
    exact sum_prod_one_div_mul (Finset.Icc 1 N) (Finset.Icc 1 N)
      (fun a : ℕ => (a : ℝ) ^ 3) (fun b : ℕ => (b : ℝ))
  have hS2 : (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / ((n : ℝ) ^ 2)) ≤ 2 := sum_inv_sq_le_two N
  have hS3 : (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / ((n : ℝ) ^ 3)) ≤ 2 := sum_inv_cube_le_two N
  have hH : (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ)) ≤ 1 + Real.log (2 * B) :=
    (harmonic_and_power_sum_bounds.1 (2 * B) (by linarith)).2
  have hN_le : (N : ℝ) ≤ 2 * B := Nat.floor_le (by linarith)
  have hS2_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / ((n : ℝ) ^ 2) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hS3_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / ((n : ℝ) ^ 3) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hH_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hprod_le :
      (∑ x ∈ qBaseSet N, (1 : ℝ) / (qBaseWeight x : ℝ)) ≤
        16 * (1 + Real.log (2 * B)) := by
    rw [hsum_eq]
    have hp1 : (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / ((n : ℝ) ^ 3)) *
        (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ)) ≤ 2 * (1 + Real.log (2 * B)) :=
      mul_le_mul hS3 hH hH_nn (by norm_num)
    have hp2 : (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / ((n : ℝ) ^ 2)) *
        ((∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / ((n : ℝ) ^ 3)) *
          (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ))) ≤
        2 * (2 * (1 + Real.log (2 * B))) :=
      mul_le_mul hS2 hp1 (mul_nonneg hS3_nn hH_nn) (by norm_num)
    have hp3 : (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / ((n : ℝ) ^ 3)) *
        ((∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / ((n : ℝ) ^ 2)) *
          ((∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / ((n : ℝ) ^ 3)) *
            (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ)))) ≤
        2 * (2 * (2 * (1 + Real.log (2 * B)))) :=
      mul_le_mul hS3 hp2 (mul_nonneg hS2_nn (mul_nonneg hS3_nn hH_nn)) (by norm_num)
    have hp4 : (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / ((n : ℝ) ^ 2)) *
        ((∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / ((n : ℝ) ^ 3)) *
          ((∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / ((n : ℝ) ^ 2)) *
            ((∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / ((n : ℝ) ^ 3)) *
              (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ))))) ≤
        2 * (2 * (2 * (2 * (1 + Real.log (2 * B))))) :=
      mul_le_mul hS2 hp3
        (mul_nonneg hS3_nn (mul_nonneg hS2_nn (mul_nonneg hS3_nn hH_nn))) (by norm_num)
    linarith
  have hsum_nn : 0 ≤ ∑ x ∈ qBaseSet N, (1 : ℝ) / (qBaseWeight x : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  calc
    ((qFinset N).card : ℝ)
        ≤ (N : ℝ) * ∑ x ∈ qBaseSet N, (1 : ℝ) / (qBaseWeight x : ℝ) := h1
    _ ≤ (2 * B) * (16 * (1 + Real.log (2 * B))) :=
        mul_le_mul hN_le hprod_le hsum_nn (by linarith)
    _ = 32 * B * (1 + Real.log (2 * B)) := by ring

private lemma mFinset_card_le {B : ℝ} (hB : 100 < B) :
    ((mFinset (Nat.floor (B ^ 2))).card : ℝ) ≤ B ^ 2 * (1 + Real.log (B ^ 2)) ^ 2 := by
  set N := Nat.floor (B ^ 2)
  have hwt : ∀ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, 1 ≤ p.1 * p.2 := by
    intro p hp
    simp only [Finset.mem_product, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
    exact Nat.mul_pos h1 h2
  have h1 := card_filter_mul_le (Finset.Icc 1 N ×ˢ Finset.Icc 1 N) (fun p => p.1 * p.2) hwt N
  have hsum_eq :
      (∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, (1 : ℝ) / ((p.1 * p.2 : ℕ) : ℝ)) =
        (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ)) ^ 2 := by
    have hrw : ∀ p : ℕ × ℕ, ((p.1 * p.2 : ℕ) : ℝ) = (p.1 : ℝ) * (p.2 : ℝ) := by
      intro p
      push_cast
      rfl
    simp_rw [hrw]
    rw [sum_prod_one_div_mul (Finset.Icc 1 N) (Finset.Icc 1 N) (fun a => (a : ℝ)) (fun b => (b : ℝ))]
    ring
  have hH : (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ)) ≤ 1 + Real.log (B ^ 2) :=
    (harmonic_and_power_sum_bounds.1 (B ^ 2) (by nlinarith)).2
  have hH_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hN_le : (N : ℝ) ≤ B ^ 2 := Nat.floor_le (by positivity)
  have hsq_le :
      (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ)) ^ 2 ≤ (1 + Real.log (B ^ 2)) ^ 2 := by
    have hlog_nn : 0 ≤ 1 + Real.log (B ^ 2) := le_trans hH_nn hH
    nlinarith
  calc
    ((mFinset N).card : ℝ)
        ≤ (N : ℝ) * ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
            (1 : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) := h1
    _ = (N : ℝ) * (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ)) ^ 2 := by rw [hsum_eq]
    _ ≤ B ^ 2 * (1 + Real.log (B ^ 2)) ^ 2 :=
        mul_le_mul hN_le hsq_le (sq_nonneg _) (by positivity)

private lemma log_cube_le_rpow {B : ℝ} (hB : 100 < B) :
    (1 + Real.log (2 * B)) * (1 + Real.log (B ^ 2)) ^ 2 ≤ 216000 * B ^ (0.1 : ℝ) := by
  have hBpos : 0 < B := by linarith
  set z := B ^ ((1 : ℝ) / 30)
  have hzpos : 0 < z := Real.rpow_pos_of_pos hBpos _
  have hlogz : Real.log z = ((1 : ℝ) / 30) * Real.log B := by
    dsimp [z]
    rw [Real.log_rpow hBpos]
  have hlog_le : Real.log z ≤ z - 1 := Real.log_le_sub_one_of_pos hzpos
  have hlogB_le : Real.log B ≤ 30 * z - 30 := by linarith
  have hlog2B_le : Real.log (2 * B) ≤ Real.log (B ^ 2) :=
    Real.log_le_log (by linarith) (by nlinarith)
  have hlogB2_eq : Real.log (B ^ 2) = 2 * Real.log B := by
    rw [Real.log_pow]
    norm_num
  have hlog2B_nn : 0 ≤ Real.log (2 * B) := Real.log_nonneg (by linarith)
  have hlogB2_nn : 0 ≤ Real.log (B ^ 2) := Real.log_nonneg (by nlinarith)
  have h1 : 1 + Real.log (2 * B) ≤ 60 * z := by linarith
  have h2 : 1 + Real.log (B ^ 2) ≤ 60 * z := by linarith
  have hcube : (1 + Real.log (2 * B)) * (1 + Real.log (B ^ 2)) ^ 2 ≤ (60 * z) ^ 3 := by
    have hsq : (1 + Real.log (B ^ 2)) ^ 2 ≤ (60 * z) ^ 2 := by nlinarith
    have hmul : (1 + Real.log (2 * B)) * (1 + Real.log (B ^ 2)) ^ 2 ≤ (60 * z) * (60 * z) ^ 2 :=
      mul_le_mul h1 hsq (sq_nonneg _) (by positivity)
    linarith
  have hz3 : z ^ 3 = B ^ (0.1 : ℝ) := by
    dsimp [z]
    rw [← Real.rpow_natCast (B ^ ((1 : ℝ) / 30)) 3, ← Real.rpow_mul hBpos.le]
    congr 1
    norm_num
  calc
    (1 + Real.log (2 * B)) * (1 + Real.log (B ^ 2)) ^ 2
        ≤ (60 * z) ^ 3 := hcube
    _ = 216000 * z ^ 3 := by ring
    _ = 216000 * B ^ (0.1 : ℝ) := by rw [hz3]

theorem v1_zero_case1 :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 100 < B →
      Set.Finite
        {t : V1ZeroTuple |
          IsV1ZeroTuple B t ∧ ∃ j k : Fin 3, j ≠ k ∧ t.X j = t.X k} ∧
      (Set.ncard
        {t : V1ZeroTuple |
          IsV1ZeroTuple B t ∧ ∃ j k : Fin 3, j ≠ k ∧ t.X j = t.X k} : ℝ) ≤
        C * B ^ (3.1 : ℝ) := by
  refine ⟨165888000, by norm_num, fun B hB => ?_⟩
  have hBpos : 0 < B := by linarith
  set S : Set V1ZeroTuple :=
    {t : V1ZeroTuple | IsV1ZeroTuple B t ∧ ∃ j k : Fin 3, j ≠ k ∧ t.X j = t.X k}
  set S01 : Set V1ZeroTuple :=
    {t : V1ZeroTuple | IsV1ZeroTuple B t ∧ t.X 0 = t.X 1}
  set Nq := Nat.floor (2 * B)
  set Nm := Nat.floor (B ^ 2)
  set P : Finset ((Bool × Bool × Bool) × (QBase × ℕ) × ((ℕ × ℕ) × ℕ)) :=
    (Finset.univ : Finset (Bool × Bool × Bool)) ×ˢ (qFinset Nq ×ˢ mFinset Nm)
  set F : Finset V1ZeroTuple := P.image reconTuple
  have hS01_sub : S01 ⊆ (F : Set V1ZeroTuple) := by
    intro t ⟨ht, hX⟩
    rcases v1Zero_case1_param ht hX with
      ⟨hd2, hd3, gm, gq, s2, t2, s3, t3, q4t,
       hgm1, hgq1, hs21, ht21, hs31, ht31, hq4t1,
       hm2, hm3, haq2, haq3, haq4⟩
    have hq4_lt : (t.q4.natAbs : ℝ) < 2 * B := by
      have h := ht.ddq_lt 2 0 1 (by decide) (by decide) (by decide)
      change (t.d2 : ℝ) * (t.d3 : ℝ) * (t.q4.natAbs : ℝ) < 2 * B at h
      simpa [hd2, hd3] using h
    have hq4_le : t.q4.natAbs ≤ Nq := Nat.le_floor hq4_lt.le
    have hq4_pos : 0 < t.q4.natAbs :=
      Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (ht.q_ne_zero 2))
    have hqprod_eq : gq * qBaseWeight (s2, t2, s3, t3, q4t) = t.q4.natAbs := by
      rw [haq4]
      dsimp [qBaseWeight]
      ring
    have hgq_le : gq ≤ Nq := le_trans
      (Nat.le_of_dvd hq4_pos ⟨s2 ^ 2 * t2 ^ 3 * s3 ^ 2 * t3 ^ 3 * q4t, by rw [haq4]; ring⟩) hq4_le
    have hs2_le : s2 ≤ Nq := le_trans
      (Nat.le_of_dvd hq4_pos ⟨gq * s2 * t2 ^ 3 * s3 ^ 2 * t3 ^ 3 * q4t, by rw [haq4]; ring⟩) hq4_le
    have ht2_le : t2 ≤ Nq := le_trans
      (Nat.le_of_dvd hq4_pos ⟨gq * s2 ^ 2 * t2 ^ 2 * s3 ^ 2 * t3 ^ 3 * q4t, by rw [haq4]; ring⟩)
      hq4_le
    have hs3_le : s3 ≤ Nq := le_trans
      (Nat.le_of_dvd hq4_pos ⟨gq * s2 ^ 2 * t2 ^ 3 * s3 * t3 ^ 3 * q4t, by rw [haq4]; ring⟩) hq4_le
    have ht3_le : t3 ≤ Nq := le_trans
      (Nat.le_of_dvd hq4_pos ⟨gq * s2 ^ 2 * t2 ^ 3 * s3 ^ 2 * t3 ^ 2 * q4t, by rw [haq4]; ring⟩)
      hq4_le
    have hq4t_le : q4t ≤ Nq := le_trans
      (Nat.le_of_dvd hq4_pos ⟨gq * s2 ^ 2 * t2 ^ 3 * s3 ^ 2 * t3 ^ 3, by rw [haq4]; ring⟩) hq4_le
    have hq_mem : ((s2, t2, s3, t3, q4t), gq) ∈ qFinset Nq := by
      simp only [qFinset, qBaseSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨⟨⟨hs21, hs2_le⟩, ⟨ht21, ht2_le⟩, ⟨hs31, hs3_le⟩, ⟨ht31, ht3_le⟩, ⟨hq4t1, hq4t_le⟩⟩,
        ⟨hgq1, hgq_le⟩⟩, ?_⟩
      omega
    have hm_lt : (t.m4 * (gm * t.d4) : ℝ) < B ^ 2 := by
      have h := ht.ddmm_lt 0 1 2 (by decide) (by decide) (by decide)
      change (t.d3 : ℝ) * (t.d4 : ℝ) * (t.m3 : ℝ) * (t.m4 : ℝ) < B ^ 2 at h
      have hgm_le_m3 : gm ≤ t.m3 := by
        rw [hm3]
        have hs3' : 0 < s3 := hs31
        have ht3' : 0 < t3 := ht31
        have hu : 0 < (s3 * t3 ^ 2) ^ 2 := by positivity
        exact Nat.le_mul_of_pos_right gm hu
      have hnat_le : t.m4 * (gm * t.d4) ≤ t.d3 * t.d4 * t.m3 * t.m4 := by
        rw [hd3, one_mul]
        calc
          t.m4 * (gm * t.d4) = t.d4 * gm * t.m4 := by ring
          _ ≤ t.d4 * t.m3 * t.m4 := by gcongr
      have hcast_le : ((t.m4 * (gm * t.d4) : ℕ) : ℝ) ≤
          (t.d3 : ℝ) * (t.d4 : ℝ) * (t.m3 : ℝ) * (t.m4 : ℝ) := by
        exact_mod_cast hnat_le
      push_cast at hcast_le
      linarith
    have hm_le : t.m4 * (gm * t.d4) ≤ Nm := by
      refine Nat.le_floor ?_
      push_cast
      exact hm_lt.le
    have hd4_pos : 1 ≤ t.d4 := ht.d_pos 2
    have hm4_pos : 1 ≤ t.m4 := ht.m_pos 2
    have hmprod_pos : 0 < t.m4 * (gm * t.d4) := by positivity
    have hgm_le : gm ≤ Nm := le_trans
      (Nat.le_of_dvd hmprod_pos ⟨t.m4 * t.d4, by ring⟩) hm_le
    have hd4_le : t.d4 ≤ Nm := le_trans
      (Nat.le_of_dvd hmprod_pos ⟨t.m4 * gm, by ring⟩) hm_le
    have hm4_le : t.m4 ≤ Nm := le_trans
      (Nat.le_of_dvd hmprod_pos ⟨gm * t.d4, by ring⟩) hm_le
    have hm_mem : ((gm, t.d4), t.m4) ∈ mFinset Nm := by
      simp only [mFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨⟨hgm1, hgm_le⟩, ⟨hd4_pos, hd4_le⟩⟩, ⟨hm4_pos, hm4_le⟩⟩, hm_le⟩
    rw [Finset.mem_coe]
    refine Finset.mem_image.mpr
      ⟨((decide (0 ≤ t.q2), decide (0 ≤ t.q3), decide (0 ≤ t.q4)),
        ((s2, t2, s3, t3, q4t), gq), ((gm, t.d4), t.m4)), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨hq_mem, hm_mem⟩⟩
    · ext
      · exact hd2.symm
      · exact hd3.symm
      · rfl
      · exact hm2.symm
      · exact hm3.symm
      · rfl
      · change signOfBool (decide (0 ≤ t.q2)) * ((gq * (s3 * t3 ^ 2) ^ 3 : ℕ) : ℤ) = t.q2
        rw [← haq2]
        exact sign_mul_natAbs t.q2
      · change signOfBool (decide (0 ≤ t.q3)) * ((gq * (s2 * t2 ^ 2) ^ 3 : ℕ) : ℤ) = t.q3
        rw [← haq3]
        exact sign_mul_natAbs t.q3
      · change signOfBool (decide (0 ≤ t.q4)) *
            ((gq * s2 ^ 2 * t2 ^ 3 * s3 ^ 2 * t3 ^ 3 * q4t : ℕ) : ℤ) = t.q4
        rw [← haq4]
        exact sign_mul_natAbs t.q4
  have hS01_fin : S01.Finite := F.finite_toSet.subset hS01_sub
  have hS_sub : S ⊆ S01 ∪ (v1ZeroRot '' S01) ∪ ((v1ZeroRot ∘ v1ZeroRot) '' S01) := by
    intro t ⟨ht, j, k, hjk, hXjk⟩
    fin_cases j <;> fin_cases k
    · exact absurd rfl hjk
    · exact Or.inl (Or.inl ⟨ht, hXjk⟩)
    · refine Or.inl (Or.inr ⟨v1ZeroRot (v1ZeroRot t),
        ⟨v1ZeroRot_valid (v1ZeroRot_valid ht), ?_⟩, v1ZeroRot_cubed t⟩)
      rw [v1ZeroRot_X, v1ZeroRot_X, v1ZeroRot_X, v1ZeroRot_X]
      exact hXjk.symm
    · exact Or.inl (Or.inl ⟨ht, hXjk.symm⟩)
    · exact absurd rfl hjk
    · refine Or.inr ⟨v1ZeroRot t, ⟨v1ZeroRot_valid ht, ?_⟩, v1ZeroRot_cubed t⟩
      rw [v1ZeroRot_X, v1ZeroRot_X]
      exact hXjk
    · refine Or.inl (Or.inr ⟨v1ZeroRot (v1ZeroRot t),
        ⟨v1ZeroRot_valid (v1ZeroRot_valid ht), ?_⟩, v1ZeroRot_cubed t⟩)
      rw [v1ZeroRot_X, v1ZeroRot_X, v1ZeroRot_X, v1ZeroRot_X]
      exact hXjk
    · refine Or.inr ⟨v1ZeroRot t, ⟨v1ZeroRot_valid ht, ?_⟩, v1ZeroRot_cubed t⟩
      rw [v1ZeroRot_X, v1ZeroRot_X]
      exact hXjk.symm
    · exact absurd rfl hjk
  have hU_fin : (S01 ∪ (v1ZeroRot '' S01) ∪ ((v1ZeroRot ∘ v1ZeroRot) '' S01)).Finite :=
    (hS01_fin.union (hS01_fin.image _)).union (hS01_fin.image _)
  have hS_fin : S.Finite := hU_fin.subset hS_sub
  refine ⟨hS_fin, ?_⟩
  have hS01_card : S01.ncard ≤ P.card := by
    rw [Set.ncard_eq_toFinset_card S01 hS01_fin]
    have h1 : hS01_fin.toFinset.card ≤ F.card :=
      Finset.card_le_card fun x hx => hS01_sub (hS01_fin.mem_toFinset.mp hx)
    exact le_trans h1 Finset.card_image_le
  have hS_card : S.ncard ≤ 3 * P.card := by
    have h1 := Set.ncard_le_ncard hS_sub hU_fin
    have h2 := Set.ncard_union_le (S01 ∪ v1ZeroRot '' S01) ((v1ZeroRot ∘ v1ZeroRot) '' S01)
    have h3 := Set.ncard_union_le S01 (v1ZeroRot '' S01)
    have h4 : (v1ZeroRot '' S01).ncard ≤ S01.ncard := Set.ncard_image_le hS01_fin
    have h5 : ((v1ZeroRot ∘ v1ZeroRot) '' S01).ncard ≤ S01.ncard := Set.ncard_image_le hS01_fin
    omega
  have hS_card_r : (S.ncard : ℝ) ≤ 3 * (P.card : ℝ) := by exact_mod_cast hS_card
  have hP_card : (P.card : ℝ) = 8 * ((qFinset Nq).card : ℝ) * ((mFinset Nm).card : ℝ) := by
    have hsign : (Finset.univ : Finset (Bool × Bool × Bool)).card = 8 := by decide
    have hnat : P.card = 8 * ((qFinset Nq).card * (mFinset Nm).card) := by
      simp only [P, Finset.card_product, hsign]
    rw [hnat]
    push_cast
    ring
  have hQ_le : ((qFinset Nq).card : ℝ) ≤ 32 * B * (1 + Real.log (2 * B)) := qFinset_card_le hB
  have hM_le : ((mFinset Nm).card : ℝ) ≤ B ^ 2 * (1 + Real.log (B ^ 2)) ^ 2 := mFinset_card_le hB
  have hQ_nn : (0 : ℝ) ≤ ((qFinset Nq).card : ℝ) := Nat.cast_nonneg _
  have hM_nn : (0 : ℝ) ≤ ((mFinset Nm).card : ℝ) := Nat.cast_nonneg _
  have hQM_le :
      ((qFinset Nq).card : ℝ) * ((mFinset Nm).card : ℝ) ≤
        (32 * B * (1 + Real.log (2 * B))) * (B ^ 2 * (1 + Real.log (B ^ 2)) ^ 2) :=
    mul_le_mul hQ_le hM_le hM_nn (le_trans hQ_nn hQ_le)
  have hlog_le := log_cube_le_rpow hB
  have hrpow : B ^ 3 * B ^ (0.1 : ℝ) = B ^ (3.1 : ℝ) := by
    rw [← Real.rpow_natCast B 3, ← Real.rpow_add hBpos]
    congr 1
    norm_num
  calc
    (S.ncard : ℝ)
        ≤ 3 * (P.card : ℝ) := hS_card_r
    _ = 24 * (((qFinset Nq).card : ℝ) * ((mFinset Nm).card : ℝ)) := by
        rw [hP_card]
        ring
    _ ≤ 24 * ((32 * B * (1 + Real.log (2 * B))) * (B ^ 2 * (1 + Real.log (B ^ 2)) ^ 2)) := by
        linarith
    _ = 768 * B ^ 3 * ((1 + Real.log (2 * B)) * (1 + Real.log (B ^ 2)) ^ 2) := by ring
    _ ≤ 768 * B ^ 3 * (216000 * B ^ (0.1 : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_le (by positivity)
    _ = 165888000 * (B ^ 3 * B ^ (0.1 : ℝ)) := by ring
    _ = 165888000 * B ^ (3.1 : ℝ) := by rw [hrpow]

end Cl3SecondMoment
end
