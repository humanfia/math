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
import Formal.Cl3SecondMoment.D_poly_content
import Formal.Cl3SecondMoment.D_m1_zero_quartic
import Formal.Cl3SecondMoment.L4_2_mink_Fk
import Formal.Cl3SecondMoment.D_arith_funcs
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

private lemma intPolyContent_dvd_coeff_natAbs (f : Polynomial ℤ) (j : ℕ) :
    intPolyContent f ∣ (f.coeff j).natAbs := by
  by_cases hj : j ∈ f.support
  · exact Finset.gcd_dvd hj
  · simp only [Polynomial.mem_support_iff, not_not] at hj
    rw [hj, Int.natAbs_zero]
    exact dvd_zero _

private lemma prime_int_dvd_mul {p : ℕ} (hp : p.Prime) {x y : ℤ}
    (h : (p : ℤ) ∣ x * y) : (p : ℤ) ∣ x ∨ (p : ℤ) ∣ y := by
  rw [Int.ofNat_dvd_left, Int.natAbs_mul] at h
  rcases hp.dvd_mul.mp h with hx | hy
  · exact Or.inl (Int.ofNat_dvd_left.mpr hx)
  · exact Or.inr (Int.ofNat_dvd_left.mpr hy)

private lemma prime_pow_dvd_of_pow_two_mul_add_one_dvd_sq {p m : ℕ} (hp : p.Prime) {n : ℕ}
    (h : p ^ (2 * m + 1) ∣ n ^ 2) : p ^ (m + 1) ∣ n := by
  by_cases hn : n = 0
  · subst hn; exact dvd_zero _
  · have hn2 : n ^ 2 ≠ 0 := pow_ne_zero 2 hn
    rw [hp.pow_dvd_iff_le_factorization hn2, Nat.factorization_pow, Finsupp.smul_apply,
      smul_eq_mul] at h
    rw [hp.pow_dvd_iff_le_factorization hn]
    omega

private lemma prime_pow_int_dvd_of_sq {p m : ℕ} (hp : p.Prime) {x : ℤ}
    (h : (p : ℤ) ^ (2 * m + 1) ∣ x ^ 2) : (p : ℤ) ^ (m + 1) ∣ x := by
  rw [← Nat.cast_pow, Int.ofNat_dvd_left] at h ⊢
  rw [Int.natAbs_pow] at h
  exact prime_pow_dvd_of_pow_two_mul_add_one_dvd_sq hp h

private lemma prime_dvd_both_of_dvd_quadFormQ {p : ℕ} (hp : p.Prime) {a b : ℤ}
    (hQ : (p : ℤ) ∣ quadFormQ a b) (hprod : (p : ℤ) ∣ a * b * (a + b)) :
    (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b := by
  have ha_to_b : (p : ℤ) ∣ a → (p : ℤ) ∣ b := fun ha => by
    have hb2 : (p : ℤ) ∣ b ^ 2 := by
      have heq : b ^ 2 = quadFormQ a b - a * (a + b) := by unfold quadFormQ; ring
      rw [heq]
      exact dvd_sub hQ (dvd_mul_of_dvd_left ha _)
    rw [sq] at hb2
    exact (prime_int_dvd_mul hp hb2).elim id id
  have hb_to_a : (p : ℤ) ∣ b → (p : ℤ) ∣ a := fun hb => by
    have ha2 : (p : ℤ) ∣ a ^ 2 := by
      have heq : a ^ 2 = quadFormQ a b - b * (a + b) := by unfold quadFormQ; ring
      rw [heq]
      exact dvd_sub hQ (dvd_mul_of_dvd_left hb _)
    rw [sq] at ha2
    exact (prime_int_dvd_mul hp ha2).elim id id
  rcases prime_int_dvd_mul hp hprod with hab | hab_sum
  · rcases prime_int_dvd_mul hp hab with ha | hb
    · exact ⟨ha, ha_to_b ha⟩
    · exact ⟨hb_to_a hb, hb⟩
  · have hab : (p : ℤ) ∣ a * b := by
      have heq : a * b = (a + b) ^ 2 - quadFormQ a b := by unfold quadFormQ; ring
      rw [heq]
      exact dvd_sub (dvd_pow hab_sum (by norm_num)) hQ
    rcases prime_int_dvd_mul hp hab with ha | hb
    · exact ⟨ha, ha_to_b ha⟩
    · exact ⟨hb_to_a hb, hb⟩

private lemma two_dvd_both_of_dvd_quadFormQ {a b : ℤ}
    (hQ : (2 : ℤ) ∣ quadFormQ a b) : (2 : ℤ) ∣ a ∧ (2 : ℤ) ∣ b := by
  have hprod : (2 : ℤ) ∣ a * b * (a + b) := by
    rcases Int.even_or_odd a with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * b * (m + m + b), by ring⟩
    · rcases Int.even_or_odd b with ⟨n, rfl⟩ | ⟨n, rfl⟩
      · exact ⟨(2 * m + 1) * n * (2 * m + 1 + (n + n)), by ring⟩
      · exact ⟨(2 * m + 1) * (2 * n + 1) * (m + n + 1), by ring⟩
  exact prime_dvd_both_of_dvd_quadFormQ Nat.prime_two hQ hprod

theorem m1_zero_Fk_content_dvd
    {d2 h gh : ℕ} {a1 b1 a2 b2 k : ℤ}
    (hd2 : 1 ≤ d2) (hh : 1 ≤ h) (hgh : 1 ≤ gh)
    (hodd : ¬ (2 ∣ d2)) (hgh_dvd : gh ∣ h)
    (hdet : a1 * b2 - a2 * b1 = (d2 : ℤ))
    (hQ1 : (d2 : ℤ) ∣ quadFormQ a1 b1)
    (hBQ : (d2 : ℤ) ∣ quadBilinQ a1 b1 a2 b2)
    (hQ2 : (d2 : ℤ) ∣ quadFormQ a2 b2)
    (hk : Nat.gcd k.natAbs (Nat.gcd a1.natAbs b1.natAbs) = 1) :
    intPolyContent (m1ZeroQuartic d2 h gh a1 b1 a2 b2 k) ∣ 9 * h ^ 6 := by
  have hh_ne : h ≠ 0 := by omega
  let h1 : ℕ := h / gh
  have hh1_dvd : h1 ∣ h := Nat.div_dvd_of_dvd hgh_dvd
  have hh1_ne : h1 ≠ 0 := by
    intro h0
    have := Nat.mul_div_cancel' hgh_dvd
    change gh * h1 = h at this
    rw [h0, mul_zero] at this
    omega
  let d' : ℤ := (h : ℤ) * (gh : ℤ) * (d2 : ℤ)
  let H0 : ℤ := (h : ℤ) * (gh : ℤ) ^ 2 * (d2 : ℤ) ^ 2
  let q11 : ℤ := quadFormQ a1 b1 / (d2 : ℤ)
  let q12 : ℤ := quadBilinQ a1 b1 a2 b2 / (d2 : ℤ)
  let q22 : ℤ := quadFormQ a2 b2 / (d2 : ℤ)
  have hq11_eq : (d2 : ℤ) * q11 = quadFormQ a1 b1 := Int.mul_ediv_cancel' hQ1
  have hq12_eq : (d2 : ℤ) * q12 = quadBilinQ a1 b1 a2 b2 := Int.mul_ediv_cancel' hBQ
  have hq22_eq : (d2 : ℤ) * q22 = quadFormQ a2 b2 := Int.mul_ediv_cancel' hQ2
  have hq11_ne : q11 ≠ 0 := by
    intro hq0
    have hQ0 : a1 ^ 2 + a1 * b1 + b1 ^ 2 = 0 := by
      have := hq11_eq
      rw [hq0, mul_zero] at this
      exact this.symm
    have hsq : (2 * a1 + b1) ^ 2 + 3 * b1 ^ 2 = 0 := by linarith
    have hb0 : b1 = 0 := by nlinarith
    have ha0 : a1 = 0 := by nlinarith
    rw [ha0, hb0] at hdet
    omega
  have hq11_natAbs_ne : q11.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hq11_ne
  have hdisc : q12 ^ 2 = 4 * q11 * q22 - 3 := by
    have hd2_sq_ne : (d2 : ℤ) ^ 2 ≠ 0 := by positivity
    have hmul : (d2 : ℤ) ^ 2 * (4 * q11 * q22 - q12 ^ 2) = (d2 : ℤ) ^ 2 * 3 := by
      calc (d2 : ℤ) ^ 2 * (4 * q11 * q22 - q12 ^ 2)
          = 4 * ((d2 : ℤ) * q11) * ((d2 : ℤ) * q22) - ((d2 : ℤ) * q12) ^ 2 := by ring
        _ = 4 * quadFormQ a1 b1 * quadFormQ a2 b2 - quadBilinQ a1 b1 a2 b2 ^ 2 := by
            rw [hq11_eq, hq12_eq, hq22_eq]
        _ = 3 * (a1 * b2 - a2 * b1) ^ 2 := by unfold quadFormQ quadBilinQ; ring
        _ = (d2 : ℤ) ^ 2 * 3 := by rw [hdet]; ring
    have hcancel := mul_left_cancel₀ hd2_sq_ne hmul
    linarith
  let x : Polynomial ℤ := Polynomial.C a1 * Polynomial.X + Polynomial.C (a2 * k)
  let y : Polynomial ℤ := Polynomial.C b1 * Polynomial.X + Polynomial.C (b2 * k)
  let z : Polynomial ℤ := Polynomial.C H0 - x - y
  let U : Polynomial ℤ :=
    Polynomial.C (d' * (h : ℤ)) * (x + y) -
      Polynomial.C (h1 : ℤ) *
        (Polynomial.C q11 * Polynomial.X ^ 2 +
          Polynomial.C (q12 * k) * Polynomial.X +
          Polynomial.C (q22 * k ^ 2))
  let F : Polynomial ℤ := m1ZeroQuartic d2 h gh a1 b1 a2 b2 k
  let u2 : ℤ := -(h1 : ℤ) * q11
  let u1 : ℤ := d' * (h : ℤ) * (a1 + b1) - (h1 : ℤ) * (q12 * k)
  let u0 : ℤ := d' * (h : ℤ) * (a2 * k + b2 * k) - (h1 : ℤ) * (q22 * k ^ 2)
  let p3 : ℤ := -a1 * b1 * (a1 + b1)
  let p2 : ℤ := a1 * b1 * (H0 - a2 * k - b2 * k) - (a1 * (b2 * k) + a2 * k * b1) * (a1 + b1)
  let p1 : ℤ :=
    (a1 * (b2 * k) + a2 * k * b1) * (H0 - a2 * k - b2 * k) - a2 * k * (b2 * k) * (a1 + b1)
  let p0 : ℤ := a2 * k * (b2 * k) * (H0 - a2 * k - b2 * k)
  have hxyz : x * y * z =
      Polynomial.C p3 * Polynomial.X ^ 3 + Polynomial.C p2 * Polynomial.X ^ 2 +
        Polynomial.C p1 * Polynomial.X + Polynomial.C p0 := by
    dsimp only [x, y, z, p3, p2, p1, p0]
    simp only [map_add, map_sub, map_mul, map_neg]
    ring
  have hU : U =
      Polynomial.C u2 * Polynomial.X ^ 2 + Polynomial.C u1 * Polynomial.X + Polynomial.C u0 := by
    dsimp only [U, x, y, u2, u1, u0]
    simp only [map_add, map_sub, map_mul, map_neg]
    ring
  have hF_expand : F =
      Polynomial.C (-u2 ^ 2) * Polynomial.X ^ 4 +
        Polynomial.C (4 * (h : ℤ) ^ 3 * p3 - 2 * u2 * u1) * Polynomial.X ^ 3 +
        Polynomial.C (4 * (h : ℤ) ^ 3 * p2 - u1 ^ 2 - 2 * u2 * u0) * Polynomial.X ^ 2 +
        Polynomial.C (4 * (h : ℤ) ^ 3 * p1 - 2 * u1 * u0) * Polynomial.X +
        Polynomial.C (4 * (h : ℤ) ^ 3 * p0 - u0 ^ 2) := by
    have hF_def : F = Polynomial.C (4 * (h : ℤ) ^ 3) * (x * y * z) - U ^ 2 := by
      show Polynomial.C (4 * (h : ℤ) ^ 3) * x * y * z - U ^ 2 = _
      ring
    rw [hF_def, hxyz, hU]
    simp only [map_sub, map_mul, map_neg, map_pow, map_ofNat]
    ring
  have hc4 : F.coeff 4 = -u2 ^ 2 := by
    rw [hF_expand]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    simp
  have hc3 : F.coeff 3 = 4 * (h : ℤ) ^ 3 * p3 - 2 * u2 * u1 := by
    rw [hF_expand]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    simp
  have hc2 : F.coeff 2 = 4 * (h : ℤ) ^ 3 * p2 - u1 ^ 2 - 2 * u2 * u0 := by
    rw [hF_expand]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    simp
  have hdvd_coeff : ∀ {p n : ℕ}, p ^ n ∣ intPolyContent F → ∀ j : ℕ, (p : ℤ) ^ n ∣ F.coeff j := by
    intro p n hpn j
    rw [← Nat.cast_pow, Int.ofNat_dvd_left]
    exact dvd_trans hpn (intPolyContent_dvd_coeff_natAbs F j)
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hpe
  let α : ℕ := h.factorization p
  have hpα : p ^ α ∣ h := Nat.ordProj_dvd h p
  have hnotα : ¬ (p ^ (α + 1) ∣ h) := by
    rw [hp.pow_dvd_iff_le_factorization hh_ne]
    omega
  by_cases hp2 : p = 2
  · subst hp2
    have he_le : e ≤ 6 * α := by
      by_contra hgt
      have h2le : 2 * α + 1 ≤ e := by omega
      have hc4_dvd : (2 : ℤ) ^ (2 * α + 1) ∣ -u2 ^ 2 := by
        rw [← hc4]
        exact hdvd_coeff (dvd_trans (Nat.pow_dvd_pow 2 h2le) hpe) 4
      have hu2_dvd : (2 : ℤ) ^ (α + 1) ∣ u2 :=
        prime_pow_int_dvd_of_sq hp (dvd_neg.mp hc4_dvd)
      have hu2_nat : 2 ^ (α + 1) ∣ h1 * q11.natAbs := by
        have h' : ((2 ^ (α + 1) : ℕ) : ℤ) ∣ u2 := by push_cast; exact hu2_dvd
        rw [Int.ofNat_dvd_left] at h'
        simpa [u2, Int.natAbs_mul, Int.natAbs_neg] using h'
      have hq11_odd : ¬ (2 ∣ q11.natAbs) := by
        intro h2q
        have h2qZ : (2 : ℤ) ∣ q11 := Int.ofNat_dvd_left.mpr h2q
        have h2Q : (2 : ℤ) ∣ quadFormQ a1 b1 := by
          rw [← hq11_eq]
          exact dvd_mul_of_dvd_right h2qZ _
        obtain ⟨h2a, h2b⟩ := two_dvd_both_of_dvd_quadFormQ h2Q
        have h2d2 : (2 : ℤ) ∣ (d2 : ℤ) := by
          rw [← hdet]
          exact dvd_sub (dvd_mul_of_dvd_left h2a _) (dvd_mul_of_dvd_right h2b _)
        exact hodd (Int.ofNat_dvd.mp h2d2)
      have hcop : Nat.Coprime (2 ^ (α + 1)) q11.natAbs :=
        (hp.coprime_iff_not_dvd.mpr hq11_odd).pow_left _
      have hh1_pow : 2 ^ (α + 1) ∣ h1 := hcop.dvd_of_dvd_mul_right hu2_nat
      exact hnotα (dvd_trans hh1_pow hh1_dvd)
    calc 2 ^ e ∣ 2 ^ (6 * α) := Nat.pow_dvd_pow 2 he_le
      _ = (2 ^ α) ^ 6 := by rw [← pow_mul, mul_comm]
      _ ∣ h ^ 6 := pow_dvd_pow_of_dvd hpα 6
      _ ∣ 9 * h ^ 6 := dvd_mul_left _ _
  · by_cases hp3 : p = 3
    · subst hp3
      have he_le : e ≤ 6 * α + 2 := by
        by_contra hgt
        have h3le : 2 * (α + 1) + 1 ≤ e := by omega
        have hc4_dvd : (3 : ℤ) ^ (2 * (α + 1) + 1) ∣ -u2 ^ 2 := by
          rw [← hc4]
          exact hdvd_coeff (dvd_trans (Nat.pow_dvd_pow 3 h3le) hpe) 4
        have hu2_dvd : (3 : ℤ) ^ (α + 2) ∣ u2 :=
          prime_pow_int_dvd_of_sq hp (dvd_neg.mp hc4_dvd)
        have hu2_nat : 3 ^ (α + 2) ∣ h1 * q11.natAbs := by
          have h' : ((3 ^ (α + 2) : ℕ) : ℤ) ∣ u2 := by push_cast; exact hu2_dvd
          rw [Int.ofNat_dvd_left] at h'
          simpa [u2, Int.natAbs_mul, Int.natAbs_neg] using h'
        have hq11_not9 : ¬ (3 ^ 2 ∣ q11.natAbs) := by
          intro h9q
          have h9qZ : (9 : ℤ) ∣ q11 := by
            have := Int.ofNat_dvd_left.mpr h9q
            simpa using this
          have h3qZ : (3 : ℤ) ∣ q11 := dvd_trans (by norm_num) h9qZ
          have h3q12_sq : (3 : ℤ) ∣ q12 ^ 2 := by
            rw [hdisc]
            exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h3qZ _) _) (dvd_refl 3)
          have h3q12 : (3 : ℤ) ∣ q12 := by
            rw [sq] at h3q12_sq
            exact (prime_int_dvd_mul hp h3q12_sq).elim id id
          have h9q12_sq : (9 : ℤ) ∣ q12 ^ 2 := by
            have := pow_dvd_pow_of_dvd h3q12 2
            simpa using this
          have h9_dvd_3 : (9 : ℤ) ∣ 3 := by
            have heq : (3 : ℤ) = 4 * q11 * q22 - q12 ^ 2 := by linarith
            rw [heq]
            exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h9qZ _) _) h9q12_sq
          omega
        have hq11_fac : q11.natAbs.factorization 3 ≤ 1 := by
          rw [hp.pow_dvd_iff_le_factorization hq11_natAbs_ne] at hq11_not9
          omega
        have hh1_fac : h1.factorization 3 ≤ α := by
          rw [← hp.pow_dvd_iff_le_factorization hh_ne]
          exact dvd_trans (Nat.ordProj_dvd h1 3) hh1_dvd
        rw [hp.pow_dvd_iff_le_factorization (mul_ne_zero hh1_ne hq11_natAbs_ne),
          Nat.factorization_mul hh1_ne hq11_natAbs_ne, Finsupp.add_apply] at hu2_nat
        omega
      calc 3 ^ e ∣ 3 ^ (6 * α + 2) := Nat.pow_dvd_pow 3 he_le
        _ = 9 * (3 ^ α) ^ 6 := by rw [pow_add, ← pow_mul, mul_comm 6 α]; ring
        _ ∣ 9 * h ^ 6 := mul_dvd_mul_left 9 (pow_dvd_pow_of_dvd hpα 6)
    · have he_le : e ≤ 6 * α := by
        by_contra hgt
        have hple : 6 * α + 1 ≤ e := by omega
        have hp_c4 : (p : ℤ) ^ (2 * (3 * α) + 1) ∣ -u2 ^ 2 := by
          rw [← hc4]
          have hle' : 2 * (3 * α) + 1 ≤ e := by omega
          exact hdvd_coeff (dvd_trans (Nat.pow_dvd_pow p hle') hpe) 4
        have hu2_dvd : (p : ℤ) ^ (3 * α + 1) ∣ u2 :=
          prime_pow_int_dvd_of_sq hp (dvd_neg.mp hp_c4)
        have hp_q11 : (p : ℤ) ∣ q11 := by
          by_contra hnotq
          have hnotq_nat : ¬ (p ∣ q11.natAbs) := fun hq => hnotq (Int.ofNat_dvd_left.mpr hq)
          have hu2_nat : p ^ (3 * α + 1) ∣ h1 * q11.natAbs := by
            rw [← Nat.cast_pow, Int.ofNat_dvd_left] at hu2_dvd
            simpa [u2, Int.natAbs_mul, Int.natAbs_neg] using hu2_dvd
          have hcop : Nat.Coprime (p ^ (3 * α + 1)) q11.natAbs :=
            (hp.coprime_iff_not_dvd.mpr hnotq_nat).pow_left _
          have hh1_pow : p ^ (3 * α + 1) ∣ h1 := hcop.dvd_of_dvd_mul_right hu2_nat
          exact hnotα (dvd_trans (Nat.pow_dvd_pow p (by omega)) (dvd_trans hh1_pow hh1_dvd))
        have hp3le : 3 * α + 1 ≤ e := by omega
        have hp_c3 : (p : ℤ) ^ (3 * α + 1) ∣ 4 * (h : ℤ) ^ 3 * p3 - 2 * u2 * u1 := by
          rw [← hc3]
          exact hdvd_coeff (dvd_trans (Nat.pow_dvd_pow p hp3le) hpe) 3
        have hp_term3 : (p : ℤ) ^ (3 * α + 1) ∣ 4 * (h : ℤ) ^ 3 * p3 := by
          have h2u : (p : ℤ) ^ (3 * α + 1) ∣ 2 * u2 * u1 :=
            dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hu2_dvd _) _
          have := dvd_add hp_c3 h2u
          simpa using this
        have hp_prod : (p : ℤ) ∣ a1 * b1 * (a1 + b1) := by
          by_contra hnotp
          have hnotp_nat : ¬ (p ∣ (a1 * b1 * (a1 + b1)).natAbs) :=
            fun h' => hnotp (Int.ofNat_dvd_left.mpr h')
          have hnot4 : ¬ (p ∣ 4) := by
            intro h4
            have h2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using h4)
            have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
            exact hp2 this
          have hcop : Nat.Coprime (p ^ (3 * α + 1)) (4 * (a1 * b1 * (a1 + b1)).natAbs) :=
            ((hp.coprime_iff_not_dvd.mpr hnot4).mul_right
              (hp.coprime_iff_not_dvd.mpr hnotp_nat)).pow_left _
          have hnat : p ^ (3 * α + 1) ∣ h ^ 3 * (4 * (a1 * b1 * (a1 + b1)).natAbs) := by
            rw [← Nat.cast_pow, Int.ofNat_dvd_left] at hp_term3
            have habs : (4 * (h : ℤ) ^ 3 * p3).natAbs =
                h ^ 3 * (4 * (a1 * b1 * (a1 + b1)).natAbs) := by
              have hp3_eq : p3 = -(a1 * b1 * (a1 + b1)) := by dsimp only [p3]; ring
              rw [hp3_eq, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_pow,
                Int.natAbs_natCast]
              have h4abs : (4 : ℤ).natAbs = 4 := rfl
              rw [h4abs]
              ring
            rwa [habs] at hp_term3
          have hh3_pow : p ^ (3 * α + 1) ∣ h ^ 3 := hcop.dvd_of_dvd_mul_right hnat
          rw [hp.pow_dvd_iff_le_factorization (pow_ne_zero 3 hh_ne), Nat.factorization_pow,
            Finsupp.smul_apply, smul_eq_mul] at hh3_pow
          omega
        have hp_Q1 : (p : ℤ) ∣ quadFormQ a1 b1 := by
          rw [← hq11_eq]
          exact dvd_mul_of_dvd_right hp_q11 _
        obtain ⟨hp_a1, hp_b1⟩ := prime_dvd_both_of_dvd_quadFormQ hp hp_Q1 hp_prod
        have hp_d2 : (p : ℤ) ∣ (d2 : ℤ) := by
          rw [← hdet]
          exact dvd_sub (dvd_mul_of_dvd_left hp_a1 _) (dvd_mul_of_dvd_right hp_b1 _)
        have hnot_k : ¬ (p ∣ k.natAbs) := by
          intro hpk
          have hp_ab : p ∣ Nat.gcd a1.natAbs b1.natAbs :=
            Nat.dvd_gcd (Int.ofNat_dvd_left.mp hp_a1) (Int.ofNat_dvd_left.mp hp_b1)
          have hp_one : p ∣ 1 := by
            rw [← hk]
            exact Nat.dvd_gcd hpk hp_ab
          exact hp.not_dvd_one hp_one
        have hnot_q12 : ¬ (p ∣ q12.natAbs) := by
          intro hpq12
          have hpq12Z : (p : ℤ) ∣ q12 := Int.ofNat_dvd_left.mpr hpq12
          have hp_dvd_3 : (p : ℤ) ∣ 3 := by
            have heq : (3 : ℤ) = 4 * q11 * q22 - q12 ^ 2 := by linarith
            rw [heq]
            exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp_q11 _) _)
              (dvd_pow hpq12Z (by norm_num))
          have hp_nat_3 : p ∣ 3 := Int.ofNat_dvd.mp hp_dvd_3
          exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hp_nat_3)
        have hp_c2 : (p : ℤ) ^ (3 * α + 1) ∣ 4 * (h : ℤ) ^ 3 * p2 - u1 ^ 2 - 2 * u2 * u0 := by
          rw [← hc2]
          exact hdvd_coeff (dvd_trans (Nat.pow_dvd_pow p hp3le) hpe) 2
        have hp_p2 : (p : ℤ) ∣ p2 := by
          dsimp only [p2]
          exact dvd_sub
            (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp_a1 _) _)
            (dvd_mul_of_dvd_left
              (dvd_add (dvd_mul_of_dvd_left hp_a1 _) (dvd_mul_of_dvd_right hp_b1 _)) _)
        have hp_hZ : (p : ℤ) ^ α ∣ (h : ℤ) := by
          rw [← Nat.cast_pow]
          exact Int.ofNat_dvd.mpr hpα
        have hp_4h3p2 : (p : ℤ) ^ (3 * α + 1) ∣ 4 * (h : ℤ) ^ 3 * p2 := by
          have hh3 : (p : ℤ) ^ (3 * α) ∣ (h : ℤ) ^ 3 := by
            have := pow_dvd_pow_of_dvd hp_hZ 3
            rwa [← pow_mul, mul_comm α 3] at this
          rw [pow_succ]
          exact mul_dvd_mul (dvd_mul_of_dvd_right hh3 4) hp_p2
        have hp_2u2u0 : (p : ℤ) ^ (3 * α + 1) ∣ 2 * u2 * u0 :=
          dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hu2_dvd _) _
        have hp_u1_sq : (p : ℤ) ^ (3 * α + 1) ∣ u1 ^ 2 := by
          have heq : u1 ^ 2 =
              4 * (h : ℤ) ^ 3 * p2 - 2 * u2 * u0 -
                (4 * (h : ℤ) ^ 3 * p2 - u1 ^ 2 - 2 * u2 * u0) := by ring
          rw [heq]
          exact dvd_sub (dvd_sub hp_4h3p2 hp_2u2u0) hp_c2
        have hp_u1_sq' : (p : ℤ) ^ (2 * α + 1) ∣ u1 ^ 2 :=
          dvd_trans (pow_dvd_pow (p : ℤ) (by omega)) hp_u1_sq
        have hp_u1 : (p : ℤ) ^ (α + 1) ∣ u1 := prime_pow_int_dvd_of_sq hp hp_u1_sq'
        have hp_u1_first : (p : ℤ) ^ (α + 1) ∣ d' * (h : ℤ) * (a1 + b1) := by
          have heq : d' * (h : ℤ) * (a1 + b1) =
              ((h : ℤ) * (d2 : ℤ)) * ((gh : ℤ) * (h : ℤ) * (a1 + b1)) := by
            dsimp only [d']; ring
          rw [heq, pow_succ]
          exact dvd_mul_of_dvd_left (mul_dvd_mul hp_hZ hp_d2) _
        have hp_u1_second : (p : ℤ) ^ (α + 1) ∣ (h1 : ℤ) * (q12 * k) := by
          have heq : (h1 : ℤ) * (q12 * k) = d' * (h : ℤ) * (a1 + b1) - u1 := by
            dsimp only [u1]; ring
          rw [heq]
          exact dvd_sub hp_u1_first hp_u1
        have hp_h1_mul : p ^ (α + 1) ∣ h1 * (q12.natAbs * k.natAbs) := by
          rw [← Nat.cast_pow, Int.ofNat_dvd_left] at hp_u1_second
          simpa [Int.natAbs_mul] using hp_u1_second
        have hcop : Nat.Coprime (p ^ (α + 1)) (q12.natAbs * k.natAbs) :=
          ((hp.coprime_iff_not_dvd.mpr hnot_q12).mul_right
            (hp.coprime_iff_not_dvd.mpr hnot_k)).pow_left _
        have hh1_pow : p ^ (α + 1) ∣ h1 := hcop.dvd_of_dvd_mul_right hp_h1_mul
        exact hnotα (dvd_trans hh1_pow hh1_dvd)
      calc p ^ e ∣ p ^ (6 * α) := Nat.pow_dvd_pow p he_le
        _ = (p ^ α) ^ 6 := by rw [← pow_mul, mul_comm]
        _ ∣ h ^ 6 := pow_dvd_pow_of_dvd hpα 6
        _ ∣ 9 * h ^ 6 := dvd_mul_left _ _

end Cl3SecondMoment
end
