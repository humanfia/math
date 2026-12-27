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
import Formal.Cl3SecondMoment.D_neg_fund_disc
import Formal.Cl3SecondMoment.D_imag_quad

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private def conjRingHom (D : ℕ) : ImagQuadField D →+* ImagQuadField D where
  toFun := ImagQuadField.conj
  map_one' := star_one _
  map_mul' x y := by
    change star (x * y) = star x * star y
    rw [star_mul, mul_comm]
  map_zero' := star_zero _
  map_add' := star_add

private def conjAlgHom (D : ℕ) : ImagQuadField D →ₐ[ℤ] ImagQuadField D where
  toRingHom := conjRingHom D
  commutes' n := by
    simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
      MonoidHom.coe_coe, eq_intCast, map_intCast]

private lemma algebraMap_rat_eq {D : ℕ} (q : ℚ) :
    algebraMap ℚ (ImagQuadField D) q = ⟨q, 0⟩ := by
  rw [Algebra.algebraMap_eq_smul_one]
  ext
  · change q * (1 : ℚ) = q; ring
  · change q * (0 : ℚ) = 0; ring

private lemma algebraMap_int_eq {D : ℕ} (n : ℤ) :
    algebraMap ℤ (ImagQuadField D) n = ⟨(n : ℚ), 0⟩ := by
  rw [IsScalarTower.algebraMap_apply ℤ ℚ (ImagQuadField D), algebraMap_rat_eq]
  simp

private lemma conj_mem_integralClosure {D : ℕ} {z : ImagQuadField D}
    (hz : z ∈ integralClosure ℤ (ImagQuadField D)) :
    ImagQuadField.conj z ∈ integralClosure ℤ (ImagQuadField D) :=
  IsIntegral.map (conjAlgHom D) hz

private lemma exists_int_of_algebraMap_mem_integralClosure {D : ℕ} {q : ℚ}
    (hq : algebraMap ℚ (ImagQuadField D) q ∈ integralClosure ℤ (ImagQuadField D)) :
    ∃ m : ℤ, q = (m : ℚ) := by
  have hq_int : IsIntegral ℤ q := by
    rcases hq with ⟨p, hp, hpeval⟩
    refine ⟨p, hp, ?_⟩
    change Polynomial.aeval (algebraMap ℚ (ImagQuadField D) q) p = 0 at hpeval
    rw [Polynomial.aeval_algebraMap_apply] at hpeval
    change Polynomial.aeval q p = 0
    have h := congrArg QuadraticAlgebra.re hpeval
    try rw [algebraMap_rat_eq] at h
    first
      | exact h
      | simpa only [map_zero] using h
      | simpa only [map_zero, algebraMap_rat_eq] using h
      | simpa using h
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq_int
  exact ⟨m, hm.symm⟩

private lemma exists_int_of_squarefree_mul_sq {d : ℕ} (hd : Squarefree d) {q : ℚ} {k : ℤ}
    (h : (d : ℚ) * q ^ 2 = (k : ℚ)) :
    ∃ b : ℤ, q = (b : ℚ) := by
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
  have hq_eq : (d : ℚ) * (q.num : ℚ) ^ 2 = (k : ℚ) * (q.den : ℚ) ^ 2 := by
    rw [← Rat.num_div_den q, div_pow, ← mul_div_assoc, div_eq_iff (pow_ne_zero 2 hden_ne)] at h
    exact h
  have hq_int : (d : ℤ) * q.num ^ 2 = k * (q.den : ℤ) ^ 2 := by
    exact_mod_cast hq_eq
  have hq_nat : d * q.num.natAbs ^ 2 = k.natAbs * q.den ^ 2 := by
    have := congrArg Int.natAbs hq_int
    simpa [Int.natAbs_mul, Int.natAbs_pow] using this
  have hdvd : q.den ^ 2 ∣ d * q.num.natAbs ^ 2 := ⟨k.natAbs, by rw [hq_nat, mul_comm]⟩
  have hcop : Nat.Coprime (q.den ^ 2) (q.num.natAbs ^ 2) := q.reduced.symm.pow 2 2
  have hden_sq_dvd : q.den ^ 2 ∣ d := hcop.dvd_of_dvd_mul_right hdvd
  have hunit : IsUnit q.den := hd q.den (by simpa [sq] using hden_sq_dvd)
  have hden_one : q.den = 1 := Nat.isUnit_iff.mp hunit
  refine ⟨q.num, ?_⟩
  rw [← Rat.num_div_den q, hden_one]
  simp

private lemma four_dvd_sq_add_mul_sq {D : ℕ} (hD : IsNegFundDisc D) {a b : ℤ}
    (hmod : a ≡ (D : ℤ) * b [ZMOD 2]) :
    ∃ m : ℤ, a ^ 2 + (D : ℤ) * b ^ 2 = 4 * m := by
  rcases hD.2 with ⟨_, hmod4⟩ | ⟨h4, _, _⟩
  · rw [Int.ModEq, Int.mul_emod] at hmod
    have hD2 : (D : ℤ) % 2 = 1 := by omega
    have hab : a % 2 = b % 2 := by rw [hD2] at hmod; omega
    set qa := a / 2
    set qb := b / 2
    set r := a % 2
    set qd := D / 4
    have ha : a = 2 * qa + r := by omega
    have hb : b = 2 * qb + r := by omega
    have hD4 : (D : ℤ) = 4 * (qd : ℤ) + 3 := by omega
    refine ⟨qa ^ 2 + qa * r + (qd : ℤ) * (2 * qb + r) ^ 2 + 3 * qb ^ 2 + 3 * qb * r + r ^ 2, ?_⟩
    rw [ha, hb, hD4]
    ring
  · rw [Int.ModEq, Int.mul_emod] at hmod
    have hD2 : (D : ℤ) % 2 = 0 := by omega
    have ha0 : a % 2 = 0 := by rw [hD2] at hmod; omega
    set qa := a / 2
    set qd := D / 4
    have ha : a = 2 * qa := by omega
    have hD4 : (D : ℤ) = 4 * (qd : ℤ) := by omega
    refine ⟨qa ^ 2 + (qd : ℤ) * b ^ 2, ?_⟩
    rw [ha, hD4]
    ring

private lemma padicValNat_eq_zero_of_not_dvd' {p n : ℕ} (h : ¬ p ∣ n) :
    padicValNat p n = 0 := by
  by_contra hne
  have h1 : 1 ≤ padicValNat p n := Nat.one_le_iff_ne_zero.mpr hne
  have hd1 : p ∣ p ^ padicValNat p n := by
    have := Nat.pow_dvd_pow p h1
    rwa [pow_one] at this
  refine h (dvd_trans hd1 ?_)
  first
    | exact pow_padicValNat_dvd p n
    | exact pow_multiplicity_dvd
    | (have hh : p ^ multiplicity p n ∣ n := pow_padicValNat_dvd p n
       rwa [← Nat.padicValNat_def] at hh)
    | (have hh : p ^ multiplicity p n ∣ n := pow_multiplicity_dvd
       rwa [← Nat.padicValNat_def] at hh)

private lemma padicValNat_le_one_of_squarefree {p n : ℕ} (hp : p.Prime) (hn : Squarefree n) :
    padicValNat p n ≤ 1 := by
  by_contra hgt
  have h2 : 2 ≤ padicValNat p n := by omega
  have hd2 : p * p ∣ p ^ padicValNat p n := by
    rw [← sq]
    exact Nat.pow_dvd_pow p h2
  have hdvd : p * p ∣ n := by
    first
      | exact dvd_trans hd2 (pow_padicValNat_dvd p n)
      | exact dvd_trans hd2 pow_multiplicity_dvd
      | (have hh : p ^ multiplicity p n ∣ n := pow_padicValNat_dvd p n
         rw [← Nat.padicValNat_def] at hh
         exact dvd_trans hd2 hh)
      | (have hh : p ^ multiplicity p n ∣ n := pow_multiplicity_dvd
         rw [← Nat.padicValNat_def] at hh
         exact dvd_trans hd2 hh)
  exact hp.ne_one (Nat.isUnit_iff.mp (hn p hdvd))

theorem mem_ringOfIntegers_iff {D : ℕ} (hD : IsNegFundDisc D) :
    (∀ x y : ℚ,
      ImagQuadField.mkHalf D x y ∈ integralClosure ℤ (ImagQuadField D) ↔
        ∃ a b : ℤ, x = (a : ℚ) ∧ y = (b : ℚ) ∧ a ≡ (D : ℤ) * b [ZMOD 2]) ∧
    (∀ (z : ImagQuadField D) (x y : ℚ),
      z = ImagQuadField.mkHalf D x y →
      z ∈ integralClosure ℤ (ImagQuadField D) →
        ImagQuadField.conj z ∈ integralClosure ℤ (ImagQuadField D) ∧
          ImagQuadField.normIm z = y ∧
          (∃ b : ℤ, ImagQuadField.normIm z = (b : ℚ)) ∧
          ImagQuadField.quadNorm z = (x ^ 2 + (D : ℚ) * y ^ 2) / 4 ∧
          (∃ n : ℕ, ImagQuadField.quadNorm z = (n : ℚ)) ∧
          (ImagQuadField.quadNorm z = 0 ↔ z = 0)) ∧
    ((∀ p : ℕ, p.Prime → Odd p → padicValNat p D ≤ 1) ∧
      (padicValNat 2 D = 0 ∨ padicValNat 2 D = 2 ∨ padicValNat 2 D = 3) ∧
      (D % 4 = 3 → padicValNat 2 D = 0) ∧
      (∀ d₀ : ℕ, D = 4 * d₀ → d₀ % 4 = 1 → padicValNat 2 D = 2) ∧
      (∀ d₀ : ℕ, D = 4 * d₀ → d₀ % 4 = 2 → padicValNat 2 D = 3)) := by
  have hpart1 :
      ∀ x y : ℚ,
        ImagQuadField.mkHalf D x y ∈ integralClosure ℤ (ImagQuadField D) ↔
          ∃ a b : ℤ, x = (a : ℚ) ∧ y = (b : ℚ) ∧ a ≡ (D : ℤ) * b [ZMOD 2] := by
    intro x y
    constructor
    · intro hz
      set z := ImagQuadField.mkHalf D x y
      have hcz : ImagQuadField.conj z ∈ integralClosure ℤ (ImagQuadField D) :=
        conj_mem_integralClosure hz
      have htr_mem : z + ImagQuadField.conj z ∈ integralClosure ℤ (ImagQuadField D) :=
        (integralClosure ℤ (ImagQuadField D)).add_mem hz hcz
      have hnm_mem : z * ImagQuadField.conj z ∈ integralClosure ℤ (ImagQuadField D) :=
        (integralClosure ℤ (ImagQuadField D)).mul_mem hz hcz
      have htr_eq : z + ImagQuadField.conj z = algebraMap ℚ (ImagQuadField D) x := by
        rw [algebraMap_rat_eq]
        ext <;> simp [z, ImagQuadField.mkHalf, ImagQuadField.conj] <;> ring
      have hnm_eq : z * ImagQuadField.conj z =
          algebraMap ℚ (ImagQuadField D) ((x ^ 2 + (D : ℚ) * y ^ 2) / 4) := by
        rw [algebraMap_rat_eq]
        ext <;> simp [z, ImagQuadField.mkHalf, ImagQuadField.conj] <;> ring
      rw [htr_eq] at htr_mem
      rw [hnm_eq] at hnm_mem
      obtain ⟨a, hx⟩ := exists_int_of_algebraMap_mem_integralClosure htr_mem
      obtain ⟨m, hm⟩ := exists_int_of_algebraMap_mem_integralClosure hnm_mem
      have hDy2 : (D : ℚ) * y ^ 2 = ((4 * m - a ^ 2 : ℤ) : ℚ) := by
        push_cast
        rw [hx] at hm
        linarith
      rcases hD.2 with ⟨hsq, hmod4⟩ | ⟨h4, hsq, hmod4⟩
      · obtain ⟨b, hy⟩ := exists_int_of_squarefree_mul_sq hsq hDy2
        refine ⟨a, b, hx, hy, ?_⟩
        have heq_q : (a : ℚ) ^ 2 + (D : ℚ) * (b : ℚ) ^ 2 = 4 * (m : ℚ) := by
          rw [hx, hy] at hm
          linarith
        have heq : a ^ 2 + (D : ℤ) * b ^ 2 = 4 * m := by exact_mod_cast heq_q
        set qa := a / 2
        set qb := b / 2
        set r := a % 2
        set s := b % 2
        set qd := D / 4
        have ha : a = 2 * qa + r := by omega
        have hb : b = 2 * qb + s := by omega
        have hD4 : (D : ℤ) = 4 * (qd : ℤ) + 3 := by omega
        have hexp : a ^ 2 + (D : ℤ) * b ^ 2 =
            4 * (qa ^ 2 + qa * r + (qd : ℤ) * (2 * qb + s) ^ 2 + 3 * qb ^ 2 + 3 * qb * s) +
              (r ^ 2 + 3 * s ^ 2) := by
          rw [ha, hb, hD4]
          ring
        have hM : ∃ M : ℤ, 4 * M = r ^ 2 + 3 * s ^ 2 :=
          ⟨m - (qa ^ 2 + qa * r + (qd : ℤ) * (2 * qb + s) ^ 2 + 3 * qb ^ 2 + 3 * qb * s),
            by linarith⟩
        rcases hM with ⟨M, hM⟩
        have hr : r = 0 ∨ r = 1 := by omega
        have hs : s = 0 ∨ s = 1 := by omega
        have hrs : r = s := by
          rcases hr with hr | hr <;> rcases hs with hs | hs <;> rw [hr, hs] at hM <;> omega
        rw [Int.ModEq, Int.mul_emod]
        have hD2 : (D : ℤ) % 2 = 1 := by omega
        rw [hD2]
        omega
      · set d₀ := D / 4
        have hD_eq : D = 4 * d₀ := (Nat.mul_div_cancel' h4).symm
        have hd₀y : (d₀ : ℚ) * (2 * y) ^ 2 = ((4 * m - a ^ 2 : ℤ) : ℚ) := by
          rw [← hDy2, hD_eq]
          push_cast
          ring
        obtain ⟨y₁, hy₁_eq⟩ := exists_int_of_squarefree_mul_sq hsq hd₀y
        have heq_q : (a : ℚ) ^ 2 + (d₀ : ℚ) * (y₁ : ℚ) ^ 2 = 4 * (m : ℚ) := by
          rw [← hy₁_eq]
          rw [hx, hD_eq] at hm
          push_cast at hm
          linarith
        have heq : a ^ 2 + (d₀ : ℤ) * y₁ ^ 2 = 4 * m := by exact_mod_cast heq_q
        set qa := a / 2
        set qy := y₁ / 2
        set r := a % 2
        set s := y₁ % 2
        set qd := d₀ / 4
        set t := d₀ % 4
        have ha : a = 2 * qa + r := by omega
        have hy₁ : y₁ = 2 * qy + s := by omega
        have hd₀4 : (d₀ : ℤ) = 4 * (qd : ℤ) + (t : ℤ) := by omega
        have hexp : a ^ 2 + (d₀ : ℤ) * y₁ ^ 2 =
            4 * (qa ^ 2 + qa * r + (qd : ℤ) * (2 * qy + s) ^ 2 + (t : ℤ) * (qy ^ 2 + qy * s)) +
              (r ^ 2 + (t : ℤ) * s ^ 2) := by
          rw [ha, hy₁, hd₀4]
          ring
        have hM : ∃ M : ℤ, 4 * M = r ^ 2 + (t : ℤ) * s ^ 2 :=
          ⟨m - (qa ^ 2 + qa * r + (qd : ℤ) * (2 * qy + s) ^ 2 + (t : ℤ) * (qy ^ 2 + qy * s)),
            by linarith⟩
        rcases hM with ⟨M, hM⟩
        have hr : r = 0 ∨ r = 1 := by omega
        have hs : s = 0 ∨ s = 1 := by omega
        have ht : (t : ℤ) = 1 ∨ (t : ℤ) = 2 := by omega
        have hrs : r = 0 ∧ s = 0 := by
          rcases hr with hr | hr <;> rcases hs with hs | hs <;> rcases ht with ht | ht <;>
            rw [hr, hs, ht] at hM <;> omega
        refine ⟨a, qy, hx, ?_, ?_⟩
        · have hy₁_two : y₁ = 2 * qy := by omega
          rw [hy₁_two] at hy₁_eq
          push_cast at hy₁_eq
          linarith
        · rw [Int.ModEq, Int.mul_emod]
          have hD2 : (D : ℤ) % 2 = 0 := by omega
          rw [hD2]
          omega
    · rintro ⟨a, b, hx, hy, hmod⟩
      obtain ⟨m, hm⟩ := four_dvd_sq_add_mul_sq hD hmod
      refine ⟨Polynomial.X ^ 2 + (Polynomial.C (-a) * Polynomial.X + Polynomial.C m), ?_, ?_⟩
      · apply Polynomial.Monic.add_of_left (Polynomial.monic_X_pow 2)
        rw [Polynomial.degree_X_pow]
        refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
        · refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
          have hX : (Polynomial.X : Polynomial ℤ).degree ≤ (1 : ℕ) := by simp
          have h1 : (Polynomial.C (-a)).degree + (Polynomial.X : Polynomial ℤ).degree ≤ (1 : ℕ) :=
            le_trans (add_le_add Polynomial.degree_C_le hX) (by simp)
          exact lt_of_le_of_lt h1 (WithBot.coe_lt_coe.mpr (by norm_num))
        · exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr (by norm_num))
      · have hmq : (a : ℚ) ^ 2 + (D : ℚ) * (b : ℚ) ^ 2 = 4 * (m : ℚ) := by exact_mod_cast hm
        simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_mul,
          Polynomial.eval₂_X, Polynomial.eval₂_C, algebraMap_int_eq]
        ext
        · simp [sq, ImagQuadField.mkHalf, hx, hy]
          linear_combination -hmq / 4
        · simp [sq, ImagQuadField.mkHalf, hx, hy]
          ring
  refine ⟨hpart1, ?_, ?_⟩
  · intro z x y hz hzint
    subst hz
    obtain ⟨a, b, hx, hy, hmod⟩ := (hpart1 x y).mp hzint
    obtain ⟨m, hm⟩ := four_dvd_sq_add_mul_sq hD hmod
    have hnormIm : ImagQuadField.normIm (ImagQuadField.mkHalf D x y) = y := by
      simp [ImagQuadField.normIm, ImagQuadField.mkHalf]
      ring
    have hquadNorm :
        ImagQuadField.quadNorm (ImagQuadField.mkHalf D x y) = (x ^ 2 + (D : ℚ) * y ^ 2) / 4 := by
      simp [ImagQuadField.quadNorm, ImagQuadField.mkHalf]
      ring
    refine ⟨conj_mem_integralClosure hzint, hnormIm, ⟨b, by rw [hnormIm, hy]⟩, hquadNorm, ?_, ?_⟩
    · have hm_nonneg : 0 ≤ m := by
        have hD0 : (0 : ℤ) ≤ (D : ℤ) := Nat.cast_nonneg D
        nlinarith [sq_nonneg a, sq_nonneg b]
      refine ⟨m.toNat, ?_⟩
      have hmq : (a : ℚ) ^ 2 + (D : ℚ) * (b : ℚ) ^ 2 = 4 * (m : ℚ) := by exact_mod_cast hm
      have htoNat : ((m.toNat : ℕ) : ℚ) = (m : ℚ) := by
        exact_mod_cast Int.toNat_of_nonneg hm_nonneg
      rw [hquadNorm, hx, hy, hmq, htoNat]
      ring
    · constructor
      · intro h0
        have hDpos : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr hD.1
        rw [hquadNorm] at h0
        have hsum0 : x ^ 2 + (D : ℚ) * y ^ 2 = 0 := by linarith
        have hx2 : x ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
        have hy2 : (D : ℚ) * y ^ 2 = 0 := by linarith
        have hx0 : x = 0 := sq_eq_zero_iff.mp hx2
        have hy0 : y = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hy2).resolve_left hDpos.ne')
        ext <;> simp [ImagQuadField.mkHalf, hx0, hy0]
      · intro h0
        rw [h0]
        simp [ImagQuadField.quadNorm]
  · have h3c : D % 4 = 3 → padicValNat 2 D = 0 := fun hmod =>
      padicValNat_eq_zero_of_not_dvd' (by omega)
    have h3d : ∀ d₀ : ℕ, D = 4 * d₀ → d₀ % 4 = 1 → padicValNat 2 D = 2 := by
      intro d₀ hD_eq hd₀_mod
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hd₀_ne : d₀ ≠ 0 := by omega
      have hndvd : ¬ 2 ∣ d₀ := by omega
      rw [hD_eq, show (4 : ℕ) = 2 ^ 2 by norm_num]
      have hzero : padicValNat 2 d₀ = 0 := padicValNat_eq_zero_of_not_dvd' hndvd
      have hzero' : multiplicity 2 d₀ = 0 := by
        rw [← Nat.padicValNat_def]
        exact hzero
      rw [Nat.padicValNat_def]
      rw [Nat.multiplicity_mul (p := 2) (by norm_num : (2 : ℕ) ^ 2 ≠ 0) hd₀_ne,
        Nat.multiplicity_prime_pow (p := 2) 2, hzero']
    have h3e : ∀ d₀ : ℕ, D = 4 * d₀ → d₀ % 4 = 2 → padicValNat 2 D = 3 := by
      intro d₀ hD_eq hd₀_mod
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      set k := d₀ / 2
      have hd₀_eq : d₀ = 2 * k := by omega
      have hk_ne : k ≠ 0 := by omega
      have hndvd : ¬ 2 ∣ k := by omega
      have hD_k : D = 2 ^ 3 * k := by omega
      rw [hD_k]
      have hzero : padicValNat 2 k = 0 := padicValNat_eq_zero_of_not_dvd' hndvd
      have hzero' : multiplicity 2 k = 0 := by
        rw [← Nat.padicValNat_def]
        exact hzero
      rw [Nat.padicValNat_def]
      rw [Nat.multiplicity_mul (p := 2) (by norm_num : (2 : ℕ) ^ 3 ≠ 0) hk_ne,
        Nat.multiplicity_prime_pow (p := 2) 3, hzero']
    refine ⟨?_, ?_, h3c, h3d, h3e⟩
    · intro p hp hodd
      have : Fact p.Prime := ⟨hp⟩
      rcases hD.2 with ⟨hsq, _⟩ | ⟨h4, hsq, _⟩
      · exact padicValNat_le_one_of_squarefree hp hsq
      · set d₀ := D / 4
        have hD_eq : D = 4 * d₀ := (Nat.mul_div_cancel' h4).symm
        have hd₀_ne : d₀ ≠ 0 := by
          have := hD.1
          omega
        have hndvd4 : ¬ p ∣ 4 := by
          intro hdvd
          have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using hdvd)
          have hple : p ≤ 2 := Nat.le_of_dvd (by norm_num) hp2
          have hpge : 2 ≤ p := hp.two_le
          have hp_eq : p = 2 := le_antisymm hple hpge
          rcases hodd with ⟨k, hk⟩
          omega
        rw [hD_eq]
        have hzero : padicValNat p 4 = 0 := padicValNat_eq_zero_of_not_dvd' hndvd4
        have hzero' : multiplicity p 4 = 0 := by
          rw [← Nat.padicValNat_def]
          exact hzero
        rw [Nat.padicValNat_def]
        rw [Nat.multiplicity_mul (p := p) (by norm_num : (4 : ℕ) ≠ 0) hd₀_ne,
          hzero', zero_add]
        rw [← Nat.padicValNat_def]
        exact padicValNat_le_one_of_squarefree hp hsq
    · rcases hD.2 with ⟨_, hmod4⟩ | ⟨h4, _, hmod4⟩
      · exact Or.inl (h3c hmod4)
      · have hD_eq : D = 4 * (D / 4) := (Nat.mul_div_cancel' h4).symm
        rcases hmod4 with h1 | h2
        · exact Or.inr (Or.inl (h3d (D / 4) hD_eq h1))
        · exact Or.inr (Or.inr (h3e (D / 4) hD_eq h2))

end Cl3SecondMoment
end
