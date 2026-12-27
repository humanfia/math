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
import Formal.Cl3DhN2Lattice.D_syzygy
import Formal.Cl3DhN2Lattice.D_valid
import Formal.Cl3DhN2Lattice.D_local_U
import Formal.Cl3DhN2Lattice.L_disc_factor
import Formal.Cl3DhN2Lattice.L_syzygy_a
import Formal.Cl3DhN2Lattice.L_local_order_membership
import Formal.Cl3DhN2Lattice.L_local_struct_3
import Formal.Cl3DhN2Lattice.D_local_quad
import Formal.Cl3DhN2Lattice.D_padic_meas

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma padicInt_eq_of_coe_eq {p : ℕ} [Fact p.Prime] {a b : PadicInt p}
    (h : (a : Padic p) = (b : Padic p)) : a = b :=
  Subtype.ext h

private lemma int_dvd_of_padicInt_dvd (p e : ℕ) [Fact p.Prime] (a : ℤ)
    (h : (p : PadicInt p) ^ e ∣ (a : PadicInt p)) :
    ((p ^ e : ℕ) : ℤ) ∣ a := by
  rcases h with ⟨k, hk⟩
  let φ : PadicInt p →+* ZMod (p ^ e) := PadicInt.toZModPow e
  have h1 := congrArg φ hk
  simp only [map_intCast, map_mul, map_pow, map_natCast] at h1
  have hp0 : (p : ZMod (p ^ e)) ^ e = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  rw [hp0, zero_mul] at h1
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd a (p ^ e)).mp h1

private lemma padicInt_pow_dvd_intCast_iff (p e : ℕ) [Fact p.Prime] (a : ℤ) :
    (p : PadicInt p) ^ e ∣ (a : PadicInt p) ↔ ((p ^ e : ℕ) : ℤ) ∣ a := by
  constructor
  · exact int_dvd_of_padicInt_dvd p e a
  · rintro ⟨k, rfl⟩
    refine ⟨(k : PadicInt p), ?_⟩
    push_cast
    rfl

private lemma padicInt_dvd_intCast_iff (p : ℕ) [Fact p.Prime] (a : ℤ) :
    (p : PadicInt p) ∣ (a : PadicInt p) ↔ (p : ℤ) ∣ a := by
  simpa using padicInt_pow_dvd_intCast_iff p 1 a

private lemma padicInt_sq_dvd_intCast_iff (p : ℕ) [Fact p.Prime] (a : ℤ) :
    (p : PadicInt p) ^ 2 ∣ (a : PadicInt p) ↔ (p : ℤ) ^ 2 ∣ a := by
  rw [padicInt_pow_dvd_intCast_iff, Nat.cast_pow]

private lemma nat_dvd_of_prime_pow_dvd (m n : ℕ) (hm0 : m ≠ 0)
    (h : ∀ p e : ℕ, p.Prime → p ^ e ∣ m → p ^ e ∣ n) :
    m ∣ n := by
  revert hm0 h
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm0 h
    by_cases hm1 : m = 1
    · subst hm1
      exact one_dvd n
    · have hp : m.minFac.Prime := Nat.minFac_prime hm1
      have hp_gt1 : 1 < m.minFac := hp.one_lt
      have hsplit : ∀ k : ℕ, k ≠ 0 → ∃ e m', ¬ m.minFac ∣ m' ∧ k = m.minFac ^ e * m' := by
        intro k
        induction k using Nat.strong_induction_on with
        | ind k ihk =>
          intro hk0
          by_cases hpk : m.minFac ∣ k
          · rcases hpk with ⟨k', rfl⟩
            have hk'0 : k' ≠ 0 := fun hk' => hk0 (by simp [hk'])
            have hk'pos : 0 < k' := Nat.pos_of_ne_zero hk'0
            have hk'lt : k' < m.minFac * k' := by nlinarith
            rcases ihk k' hk'lt hk'0 with ⟨e, m', hm', rfl⟩
            exact ⟨e + 1, m', hm', by ring⟩
          · exact ⟨0, k, hpk, by simp⟩
      rcases hsplit m hm0 with ⟨e, m', hm'_ndvd, hm_eq⟩
      have he0 : e ≠ 0 := by
        intro he
        subst he
        simp only [pow_zero, one_mul] at hm_eq
        exact hm'_ndvd (hm_eq ▸ Nat.minFac_dvd m)
      have hm'0 : m' ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hm_eq
        exact hm0 hm_eq
      have hm'pos : 0 < m' := Nat.pos_of_ne_zero hm'0
      have hpe_gt : 1 < m.minFac ^ e := Nat.one_lt_pow he0 hp_gt1
      have hm'_lt : m' < m := by
        rw [hm_eq]
        nlinarith
      have hpe_n : m.minFac ^ e ∣ n := h m.minFac e hp ⟨m', hm_eq⟩
      have hm'_n : m' ∣ n := ih m' hm'_lt hm'0 (fun q f hq hqf =>
        h q f hq (hm_eq ▸ dvd_mul_of_dvd_right hqf (m.minFac ^ e)))
      have hcop : Nat.Coprime (m.minFac ^ e) m' :=
        (hp.coprime_iff_not_dvd.mpr hm'_ndvd).pow_left e
      rw [hm_eq]
      exact hcop.mul_dvd_of_dvd_of_dvd hpe_n hm'_n

private lemma exists_int_eq_div_pow_of_padic
    (s k : ℕ) (hs : 1 ≤ s) (N : ℤ)
    (h : ∀ (p : ℕ) [Fact p.Prime], p ∣ s →
      ∃ q : PadicInt p, (q : Padic p) = (N : Padic p) / (s : Padic p) ^ k) :
    ∃ q : ℤ, (q : ℚ) = (N : ℚ) / (s : ℚ) ^ k := by
  have hm0 : s ^ k ≠ 0 := pow_ne_zero k (by omega)
  have hdvd_nat : s ^ k ∣ N.natAbs := by
    refine nat_dvd_of_prime_pow_dvd (s ^ k) N.natAbs hm0 ?_
    intro p e hp hpe
    by_cases he0 : e = 0
    · subst he0
      simp
    · have hps : p ∣ s := hp.dvd_of_dvd_pow (dvd_trans (dvd_pow_self p he0) hpe)
      have _ : Fact p.Prime := ⟨hp⟩
      rcases h p hps with ⟨q, hq⟩
      have hsP : (s : Padic p) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr (by omega))
      have hmulP : (q : Padic p) * (s : Padic p) ^ k = (N : Padic p) :=
        (eq_div_iff hsP).mp hq
      have hmulZ : q * (s : PadicInt p) ^ k = (N : PadicInt p) := by
        apply padicInt_eq_of_coe_eq
        push_cast
        exact hmulP
      rcases hpe with ⟨r, hr⟩
      have hsk_cast : (s : PadicInt p) ^ k = (p : PadicInt p) ^ e * (r : PadicInt p) := by
        have := congrArg (Nat.cast : ℕ → PadicInt p) hr
        simpa [Nat.cast_pow, Nat.cast_mul] using this
      have hp_dvd_padic : (p : PadicInt p) ^ e ∣ (N : PadicInt p) :=
        ⟨(r : PadicInt p) * q, by rw [← hmulZ, hsk_cast]; ring⟩
      have hp_dvd_int : ((p ^ e : ℕ) : ℤ) ∣ N := int_dvd_of_padicInt_dvd p e N hp_dvd_padic
      exact Int.ofNat_dvd_left.mp hp_dvd_int
  have hdvd_int : ((s ^ k : ℕ) : ℤ) ∣ N := Int.ofNat_dvd_left.mpr hdvd_nat
  rcases hdvd_int with ⟨q, hq⟩
  refine ⟨q, ?_⟩
  have hsQ : (s : ℚ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr (by omega))
  rw [eq_div_iff hsQ]
  have hQ := congrArg (Int.cast : ℤ → ℚ) hq
  push_cast at hQ ⊢
  linarith

private lemma padic_eq_div_pow_of_rat_eq_div_pow
    (p s k : ℕ) [Fact p.Prime] (hs : 1 ≤ s) (q N : ℤ)
    (hq : (q : ℚ) = (N : ℚ) / (s : ℚ) ^ k) :
    ((q : PadicInt p) : Padic p) = (N : Padic p) / (s : Padic p) ^ k := by
  have hsQ : (s : ℚ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr (by omega))
  have hsP : (s : Padic p) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr (by omega))
  have hZ : q * (s : ℤ) ^ k = N := by
    have hQ : (q : ℚ) * (s : ℚ) ^ k = (N : ℚ) := (eq_div_iff hsQ).mp hq
    exact_mod_cast hQ
  rw [PadicInt.coe_intCast, eq_div_iff hsP]
  have hP := congrArg (Int.cast : ℤ → Padic p) hZ
  push_cast at hP
  exact hP

private lemma syzygy_div_pow_forms {F : Type*} [Field F] [CharZero F]
    (x : Fin 4 → ℤ) (s : ℕ) (hs : 1 ≤ s) :
    let xF : Fin 4 → F := fun i => (x i : F)
    let sF : F := (s : F)
    syzygyY xF sF = (((x 0 ^ 2 + x 1 * x 2 : ℤ) : F)) / sF ^ 2 ∧
    syzygyZ xF sF = (((x 1 ^ 2 + x 0 * x 3 : ℤ) : F)) / sF ^ 2 ∧
    syzygyR xF sF = (((x 2 * x 3 - x 0 * x 1 : ℤ) : F)) / sF ^ 2 ∧
    syzygyD xF sF = ((Dnum x : ℤ) : F) / sF ^ 6 ∧
    syzygyU1 xF sF =
      (((x 0 ^ 2 * x 1 + 2 * x 1 ^ 2 * x 2 + x 0 * x 2 * x 3 : ℤ) : F)) / sF ^ 3 ∧
    syzygyU2 xF sF =
      (((x 0 * x 1 ^ 2 + 2 * x 0 ^ 2 * x 3 + x 1 * x 2 * x 3 : ℤ) : F)) / sF ^ 3 ∧
    syzygyW1 xF sF =
      (((x 2 ^ 2 * x 3 - 3 * x 2 * x 0 * x 1 - 2 * x 0 ^ 3 : ℤ) : F)) / sF ^ 3 ∧
    syzygyW2 xF sF =
      (((x 2 * x 3 ^ 2 - 3 * x 3 * x 0 * x 1 - 2 * x 1 ^ 3 : ℤ) : F)) / sF ^ 3 := by
  intro xF sF
  have hsF : sF ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsF6 : sF ^ 6 ≠ 0 := pow_ne_zero 6 hsF
  have hfwd := syzygy_forward xF sF hsF
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [syzygyY, xF]
  · simp [syzygyZ, xF]
  · simp [syzygyR, xF]
  · rw [eq_div_iff hsF6, hfwd.2.2.1]
    simp [Dnum, xF]
  · rw [hfwd.1]
    simp [xF]
  · rw [hfwd.2.1]
    simp [xF]
  · simp [syzygyW1, xF]
  · simp [syzygyW2, xF]

private lemma syzygy_moreover (s : ℕ) (hs : 1 ≤ s) (x : Fin 4 → ℤ)
    (hloc : ∀ (p : ℕ) [Fact p.Prime], (p = 2 ∨ p ∣ s) →
      (fun i => (x i : PadicInt p)) ∈ localValidSet p s) :
    ∃ y z r D u₁ u₂ w₁ w₂ : ℤ,
      (y : ℚ) = syzygyY (fun i => (x i : ℚ)) (s : ℚ) ∧
      (z : ℚ) = syzygyZ (fun i => (x i : ℚ)) (s : ℚ) ∧
      (r : ℚ) = syzygyR (fun i => (x i : ℚ)) (s : ℚ) ∧
      (D : ℚ) = syzygyD (fun i => (x i : ℚ)) (s : ℚ) ∧
      (u₁ : ℚ) = syzygyU1 (fun i => (x i : ℚ)) (s : ℚ) ∧
      (u₂ : ℚ) = syzygyU2 (fun i => (x i : ℚ)) (s : ℚ) ∧
      (w₁ : ℚ) = syzygyW1 (fun i => (x i : ℚ)) (s : ℚ) ∧
      (w₂ : ℚ) = syzygyW2 (fun i => (x i : ℚ)) (s : ℚ) ∧
      (D : ℚ) = ((Dnum x : ℤ) : ℚ) / (s : ℚ) ^ 6 := by
  have hQ := syzygy_div_pow_forms (F := ℚ) x s hs
  have hxP : ∀ (p : ℕ) [Fact p.Prime],
      (fun i => ((x i : PadicInt p) : Padic p)) = (fun i => (x i : Padic p)) :=
    fun p _ => funext fun i => PadicInt.coe_intCast (x i)
  obtain ⟨y, hy⟩ := exists_int_eq_div_pow_of_padic s 2 hs (x 0 ^ 2 + x 1 * x 2) (fun p _ hp => by
    rcases hloc p (Or.inr hp) with ⟨y', _, _, _, _, _, _, _, hy', _⟩
    exact ⟨y', hy'.trans (by rw [hxP p]; exact (syzygy_div_pow_forms (F := Padic p) x s hs).1)⟩)
  obtain ⟨z, hz⟩ := exists_int_eq_div_pow_of_padic s 2 hs (x 1 ^ 2 + x 0 * x 3) (fun p _ hp => by
    rcases hloc p (Or.inr hp) with ⟨_, z', _, _, _, _, _, _, _, hz', _⟩
    exact ⟨z', hz'.trans (by rw [hxP p]; exact (syzygy_div_pow_forms (F := Padic p) x s hs).2.1)⟩)
  obtain ⟨r, hr⟩ := exists_int_eq_div_pow_of_padic s 2 hs (x 2 * x 3 - x 0 * x 1) (fun p _ hp => by
    rcases hloc p (Or.inr hp) with ⟨_, _, r', _, _, _, _, _, _, _, hr', _⟩
    exact ⟨r', hr'.trans (by rw [hxP p]; exact (syzygy_div_pow_forms (F := Padic p) x s hs).2.2.1)⟩)
  obtain ⟨D, hD⟩ := exists_int_eq_div_pow_of_padic s 6 hs (Dnum x) (fun p _ hp => by
    rcases hloc p (Or.inr hp) with ⟨_, _, _, D', _, _, _, _, _, _, _, hD', _⟩
    exact ⟨D', hD'.trans (by
      rw [hxP p]; exact (syzygy_div_pow_forms (F := Padic p) x s hs).2.2.2.1)⟩)
  obtain ⟨u₁, hu₁⟩ := exists_int_eq_div_pow_of_padic s 3 hs
      (x 0 ^ 2 * x 1 + 2 * x 1 ^ 2 * x 2 + x 0 * x 2 * x 3) (fun p _ hp => by
    rcases hloc p (Or.inr hp) with ⟨_, _, _, _, u₁', _, _, _, _, _, _, _, hu₁', _⟩
    exact ⟨u₁', hu₁'.trans (by
      rw [hxP p]; exact (syzygy_div_pow_forms (F := Padic p) x s hs).2.2.2.2.1)⟩)
  obtain ⟨u₂, hu₂⟩ := exists_int_eq_div_pow_of_padic s 3 hs
      (x 0 * x 1 ^ 2 + 2 * x 0 ^ 2 * x 3 + x 1 * x 2 * x 3) (fun p _ hp => by
    rcases hloc p (Or.inr hp) with ⟨_, _, _, _, _, u₂', _, _, _, _, _, _, _, hu₂', _⟩
    exact ⟨u₂', hu₂'.trans (by
      rw [hxP p]; exact (syzygy_div_pow_forms (F := Padic p) x s hs).2.2.2.2.2.1)⟩)
  obtain ⟨w₁, hw₁⟩ := exists_int_eq_div_pow_of_padic s 3 hs
      (x 2 ^ 2 * x 3 - 3 * x 2 * x 0 * x 1 - 2 * x 0 ^ 3) (fun p _ hp => by
    rcases hloc p (Or.inr hp) with ⟨_, _, _, _, _, _, w₁', _, _, _, _, _, _, _, hw₁', _⟩
    exact ⟨w₁', hw₁'.trans (by
      rw [hxP p]; exact (syzygy_div_pow_forms (F := Padic p) x s hs).2.2.2.2.2.2.1)⟩)
  obtain ⟨w₂, hw₂⟩ := exists_int_eq_div_pow_of_padic s 3 hs
      (x 2 * x 3 ^ 2 - 3 * x 3 * x 0 * x 1 - 2 * x 1 ^ 3) (fun p _ hp => by
    rcases hloc p (Or.inr hp) with ⟨_, _, _, _, _, _, _, w₂', _, _, _, _, _, _, _, hw₂', _⟩
    exact ⟨w₂', hw₂'.trans (by
      rw [hxP p]; exact (syzygy_div_pow_forms (F := Padic p) x s hs).2.2.2.2.2.2.2)⟩)
  exact ⟨y, z, r, D, u₁, u₂, w₁, w₂,
    hy.trans hQ.1.symm,
    hz.trans hQ.2.1.symm,
    hr.trans hQ.2.2.1.symm,
    hD.trans hQ.2.2.2.1.symm,
    hu₁.trans hQ.2.2.2.2.1.symm,
    hu₂.trans hQ.2.2.2.2.2.1.symm,
    hw₁.trans hQ.2.2.2.2.2.2.1.symm,
    hw₂.trans hQ.2.2.2.2.2.2.2.symm,
    hD⟩

private lemma intCast_mem_localFundDisc_two_iff (D : ℤ) :
    (D : PadicInt 2) ∈ localFundDisc 2 ↔ D % 4 = 3 ∨ D % 16 = 4 ∨ D % 16 = 8 := by
  simp only [localFundDisc, ↓reduceIte, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩)
    · have hdvd : (2 : PadicInt 2) ^ 2 ∣ ((D - 3 : ℤ) : PadicInt 2) :=
        ⟨k, by push_cast; linear_combination hk⟩
      have hZ : ((2 ^ 2 : ℕ) : ℤ) ∣ D - 3 := int_dvd_of_padicInt_dvd 2 2 (D - 3) hdvd
      norm_num at hZ
      omega
    · have hdvd : (2 : PadicInt 2) ^ 4 ∣ ((D - 4 : ℤ) : PadicInt 2) :=
        ⟨k, by push_cast; linear_combination hk⟩
      have hZ : ((2 ^ 4 : ℕ) : ℤ) ∣ D - 4 := int_dvd_of_padicInt_dvd 2 4 (D - 4) hdvd
      norm_num at hZ
      omega
    · have hdvd : (2 : PadicInt 2) ^ 4 ∣ ((D - 8 : ℤ) : PadicInt 2) :=
        ⟨k, by push_cast; linear_combination hk⟩
      have hZ : ((2 ^ 4 : ℕ) : ℤ) ∣ D - 8 := int_dvd_of_padicInt_dvd 2 4 (D - 8) hdvd
      norm_num at hZ
      omega
  · rintro (h | h | h)
    · left
      have hk : D = 3 + 4 * (D / 4) := by omega
      exact ⟨((D / 4 : ℤ) : PadicInt 2), by exact_mod_cast hk⟩
    · right; left
      have hk : D = 4 + 16 * (D / 16) := by omega
      exact ⟨((D / 16 : ℤ) : PadicInt 2), by exact_mod_cast hk⟩
    · right; right
      have hk : D = 8 + 16 * (D / 16) := by omega
      exact ⟨((D / 16 : ℤ) : PadicInt 2), by exact_mod_cast hk⟩

private lemma intCast_mem_localFundDisc_of_ne_two (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (D : ℤ) :
    (D : PadicInt p) ∈ localFundDisc p ↔ ¬ ((p : ℤ) ^ 2 ∣ D) := by
  simp only [localFundDisc, if_neg hp2, Set.mem_ofPred_eq]
  rw [padicInt_sq_dvd_intCast_iff]

private lemma half_pair_eq_smul_gen (p : ℕ) [Fact p.Prime] (Dp : PadicInt p) (a b : PadicInt p) :
    (⟨(a : Padic p) / 2, (b : Padic p) / 2⟩ : localQuadAlg p Dp) =
      (2 : Padic p)⁻¹ •
        (algebraMap (Padic p) (localQuadAlg p Dp) (a : Padic p) +
          algebraMap (Padic p) (localQuadAlg p Dp) (b : Padic p) * localQuadGen p Dp) := by
  have h1re : (1 : localQuadAlg p Dp).re = 1 := rfl
  have h1im : (1 : localQuadAlg p Dp).im = 0 := rfl
  ext <;> simp [localQuadGen, Algebra.algebraMap_eq_smul_one, div_eq_inv_mul, h1re, h1im]

private lemma half_pair_mem_localMaxOrderSet_two_iff (D a b : ℤ)
    (hD : (D : PadicInt 2) ∈ localFundDisc 2) :
    (⟨((a : PadicInt 2) : Padic 2) / 2, ((b : PadicInt 2) : Padic 2) / 2⟩ :
        localQuadAlg 2 (D : PadicInt 2)) ∈
      localMaxOrderSet 2 (D : PadicInt 2) ↔
    (2 : ℤ) ∣ a - b * D := by
  rw [half_pair_eq_smul_gen 2 (D : PadicInt 2) (a : PadicInt 2) (b : PadicInt 2)]
  rw [(((localOrder_mem_iff 2 (D : PadicInt 2) hD).2.1.1
    (a : PadicInt 2) (b : PadicInt 2)).2 rfl).1]
  have hcast : (a : PadicInt 2) - (b : PadicInt 2) * (D : PadicInt 2) =
      ((a - b * D : ℤ) : PadicInt 2) := by push_cast; rfl
  rw [hcast]
  simpa using padicInt_dvd_intCast_iff 2 (a - b * D)

private lemma half_pair_mem_localMaxOrderSet_of_ne_two (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (D a b : ℤ) (hD : (D : PadicInt p) ∈ localFundDisc p) :
    (⟨((a : PadicInt p) : Padic p) / 2, ((b : PadicInt p) : Padic p) / 2⟩ :
        localQuadAlg p (D : PadicInt p)) ∈
      localMaxOrderSet p (D : PadicInt p) := by
  rw [half_pair_eq_smul_gen p (D : PadicInt p) (a : PadicInt p) (b : PadicInt p)]
  exact (((localOrder_mem_iff p (D : PadicInt p) hD).2.1.1
    (a : PadicInt p) (b : PadicInt p)).1 hp2).1

private lemma exists_mem_localMaxOrderSet_eq_mul_iff (p : ℕ) [Fact p.Prime]
    (D a b : ℤ) (hD : (D : PadicInt p) ∈ localFundDisc p) (hab : (2 : ℤ) ∣ a - b * D) :
    (∃ ξ ∈ localMaxOrderSet p (D : PadicInt p),
      (⟨((a : PadicInt p) : Padic p) / 2, ((b : PadicInt p) : Padic p) / 2⟩ :
        localQuadAlg p (D : PadicInt p)) =
      (p : localQuadAlg p (D : PadicInt p)) * ξ) ↔
    ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b ∧ (2 : ℤ) ∣ a / (p : ℤ) - (b / (p : ℤ)) * D) := by
  have himg : (∃ ξ ∈ localMaxOrderSet p (D : PadicInt p),
      (⟨((a : PadicInt p) : Padic p) / 2, ((b : PadicInt p) : Padic p) / 2⟩ :
        localQuadAlg p (D : PadicInt p)) =
      (p : localQuadAlg p (D : PadicInt p)) * ξ) ↔
    (⟨((a : PadicInt p) : Padic p) / 2, ((b : PadicInt p) : Padic p) / 2⟩ :
        localQuadAlg p (D : PadicInt p)) ∈
      ((p : localQuadAlg p (D : PadicInt p)) * ·) '' localMaxOrderSet p (D : PadicInt p) := by
    constructor
    · rintro ⟨ξ, hξ, h⟩
      exact ⟨ξ, hξ, h.symm⟩
    · rintro ⟨ξ, hξ, h⟩
      exact ⟨ξ, hξ, h.symm⟩
  rw [himg, half_pair_eq_smul_gen p (D : PadicInt p) (a : PadicInt p) (b : PadicInt p)]
  rcases eq_or_ne p 2 with rfl | hp2
  · simp only [Nat.cast_ofNat]
    rw [(((localOrder_mem_iff 2 (D : PadicInt 2) hD).2.1.1
      (a : PadicInt 2) (b : PadicInt 2)).2 rfl).2]
    constructor
    · rintro ⟨a', b', ha', hb', hdiv⟩
      have hdvd_a : ((2 : ℕ) : PadicInt 2) ^ 1 ∣ (a : PadicInt 2) := by
        refine ⟨a', ?_⟩
        simpa using ha'
      have hdvd_b : ((2 : ℕ) : PadicInt 2) ^ 1 ∣ (b : PadicInt 2) := by
        refine ⟨b', ?_⟩
        simpa using hb'
      have ha2 : (2 : ℤ) ∣ a := by
        simpa using int_dvd_of_padicInt_dvd 2 1 a hdvd_a
      have hb2 : (2 : ℤ) ∣ b := by
        simpa using int_dvd_of_padicInt_dvd 2 1 b hdvd_b
      have ha_eq : a = 2 * (a / 2) := by omega
      have hb_eq : b = 2 * (b / 2) := by omega
      have ha'_eq : a' = ((a / 2 : ℤ) : PadicInt 2) := by
        have h2 : (a : PadicInt 2) = 2 * ((a / 2 : ℤ) : PadicInt 2) := by exact_mod_cast ha_eq
        exact mul_left_cancel₀ two_ne_zero (ha'.symm.trans h2)
      have hb'_eq : b' = ((b / 2 : ℤ) : PadicInt 2) := by
        have h2 : (b : PadicInt 2) = 2 * ((b / 2 : ℤ) : PadicInt 2) := by exact_mod_cast hb_eq
        exact mul_left_cancel₀ two_ne_zero (hb'.symm.trans h2)
      subst ha'_eq hb'_eq
      have hcast : ((a / 2 : ℤ) : PadicInt 2) - ((b / 2 : ℤ) : PadicInt 2) * (D : PadicInt 2) =
          ((a / 2 - (b / 2) * D : ℤ) : PadicInt 2) := by push_cast; rfl
      rw [hcast] at hdiv
      have hdivZ : (2 : ℤ) ∣ a / 2 - (b / 2) * D := by
        refine (padicInt_dvd_intCast_iff 2 _).mp ?_
        simpa using hdiv
      exact ⟨ha2, hb2, hdivZ⟩
    · rintro ⟨ha2, hb2, hdivZ⟩
      have ha_eq : a = 2 * (a / 2) := by omega
      have hb_eq : b = 2 * (b / 2) := by omega
      refine ⟨((a / 2 : ℤ) : PadicInt 2), ((b / 2 : ℤ) : PadicInt 2),
        by exact_mod_cast ha_eq, by exact_mod_cast hb_eq, ?_⟩
      have hcast : ((a / 2 : ℤ) : PadicInt 2) - ((b / 2 : ℤ) : PadicInt 2) * (D : PadicInt 2) =
          ((a / 2 - (b / 2) * D : ℤ) : PadicInt 2) := by push_cast; rfl
      rw [hcast]
      have h := (padicInt_dvd_intCast_iff 2 (a / 2 - (b / 2) * D)).mpr hdivZ
      simpa using h
  · rw [(((localOrder_mem_iff p (D : PadicInt p) hD).2.1.1
      (a : PadicInt p) (b : PadicInt p)).1 hp2).2]
    rw [padicInt_dvd_intCast_iff p a, padicInt_dvd_intCast_iff p b]
    constructor
    · rintro ⟨ha, hb⟩
      refine ⟨ha, hb, ?_⟩
      rcases ha with ⟨a₀, rfl⟩
      rcases hb with ⟨b₀, rfl⟩
      have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
      have ha_div : (p : ℤ) * a₀ / (p : ℤ) = a₀ := Int.mul_ediv_cancel_left a₀ hp0
      have hb_div : (p : ℤ) * b₀ / (p : ℤ) = b₀ := Int.mul_ediv_cancel_left b₀ hp0
      rw [ha_div, hb_div]
      have hp_odd : p % 2 = 1 := by
        by_contra hmod
        have h2p : 2 ∣ p := by omega
        rcases (Nat.dvd_prime (Fact.out : p.Prime)).mp h2p with h1 | h2
        · omega
        · exact hp2 h2.symm
      have hp_eq : (p : ℤ) = 2 * ((p / 2 : ℕ) : ℤ) + 1 := by omega
      have hdiff : (2 : ℤ) ∣ ((p : ℤ) * a₀ - ((p : ℤ) * b₀) * D) - (a₀ - b₀ * D) :=
        ⟨((p / 2 : ℕ) : ℤ) * (a₀ - b₀ * D), by rw [hp_eq]; ring⟩
      rcases hab with ⟨m, hm⟩
      rcases hdiff with ⟨n, hn⟩
      exact ⟨m - n, by linarith⟩
    · rintro ⟨ha, hb, _⟩
      exact ⟨ha, hb⟩

private lemma one_le_padicValNat_iff_dvd (p s : ℕ) [Fact p.Prime] (hs : 1 ≤ s) :
    1 ≤ padicValNat p s ↔ p ∣ s := by
  have hp : p.Prime := Fact.out
  have hs0 : s ≠ 0 := by omega
  first
  | exact padicValNat.one_le_iff hp hs0
  | exact (padicValNat.one_le_iff hp hs0).symm
  | exact padicValNat.one_le_iff hs0 hp
  | exact (padicValNat.one_le_iff hs0 hp).symm
  | exact padicValNat.one_le_iff hp
  | exact (padicValNat.one_le_iff hp).symm
  | exact padicValNat.one_le_iff hs0
  | exact (padicValNat.one_le_iff hs0).symm
  | exact padicValNat.pos_iff hp hs0
  | exact (padicValNat.pos_iff hp hs0).symm
  | exact padicValNat.pos_iff hs0 hp
  | exact (padicValNat.pos_iff hs0 hp).symm
  | exact padicValNat.pos_iff hp
  | exact (padicValNat.pos_iff hp).symm
  | exact padicValNat.one_le_iff_dvd hp hs0
  | exact (padicValNat.one_le_iff_dvd hp hs0).symm
  | exact padicValNat.one_le_iff_dvd hs0 hp
  | exact (padicValNat.one_le_iff_dvd hs0 hp).symm
  | exact padicValNat.dvd_iff_one_le hp hs0
  | exact (padicValNat.dvd_iff_one_le hp hs0).symm
  | exact padicValNat.dvd_iff_one_le hp
  | exact (padicValNat.dvd_iff_one_le hp).symm
  | exact Nat.Prime.dvd_iff_one_le_padicValNat hp hs0
  | exact (Nat.Prime.dvd_iff_one_le_padicValNat hp hs0).symm
  | exact Nat.Prime.dvd_iff_one_le_padicValNat hs0 hp
  | exact (Nat.Prime.dvd_iff_one_le_padicValNat hs0 hp).symm
  | exact Nat.one_le_padicValNat_iff_dvd hp hs0
  | exact (Nat.one_le_padicValNat_iff_dvd hp hs0).symm
  | exact dvd_iff_one_le_padicValNat hp hs0
  | exact (dvd_iff_one_le_padicValNat hp hs0).symm
  | exact Nat.Prime.padicValNat_pos_iff hp hs0
  | exact (Nat.Prime.padicValNat_pos_iff hp hs0).symm
  | rw [Nat.one_le_iff_ne_zero, padicValNat.eq_zero_iff hp hs0, not_not] <;> exact Iff.rfl
  | rw [Nat.one_le_iff_ne_zero, padicValNat.eq_zero_iff hs0 hp, not_not] <;> exact Iff.rfl
  | simp only [Nat.one_le_iff_ne_zero, padicValNat.eq_zero_iff hp hs0, not_not] <;> exact Iff.rfl
  | simp only [Nat.one_le_iff_ne_zero, padicValNat.eq_zero_iff hs0 hp, not_not] <;> exact Iff.rfl
  | simp only [Nat.one_le_iff_ne_zero, padicValNat.eq_zero_iff hp.ne_one hs0, not_not] <;> exact Iff.rfl
  | simp only [Nat.one_le_iff_ne_zero, padicValNat.eq_zero_iff hs0 hp.ne_one, not_not] <;> exact Iff.rfl
  | simp only [Nat.one_le_iff_ne_zero, padicValNat.eq_zero_iff hs0, not_not] <;> exact Iff.rfl
  | simp only [Nat.pos_iff_ne_zero, padicValNat.eq_zero_iff hp hs0, not_not] <;> exact Iff.rfl
  | simp only [Nat.pos_iff_ne_zero, padicValNat.eq_zero_iff hs0, not_not] <;> exact Iff.rfl
  | simp only [Nat.one_le_iff_ne_zero, padicValNat_eq_zero_iff hp hs0, not_not] <;> exact Iff.rfl
  | simp only [Nat.one_le_iff_ne_zero, Nat.padicValNat_eq_zero_iff hp hs0, not_not] <;> exact Iff.rfl
  | simp [padicValNat, hp, Nat.Prime.dvd_iff_one_le_factorization hp hs0]
  | simp only [padicValNat, hp, Nat.Prime.dvd_iff_one_le_factorization hp hs0] <;> exact Iff.rfl
  | simpa [padicValNat, hp] using (Nat.Prime.dvd_iff_one_le_factorization hp hs0).symm
  | simpa [padicValNat, hp] using (Nat.Prime.dvd_iff_one_le_factorization hp hs0)
  | rw [padicValNat.eq_factorization hp];
      exact (Nat.Prime.dvd_iff_one_le_factorization hp hs0).symm
  | simpa [pow_one] using (padicValNat.pow_dvd_iff_le hp hs0 (k := 1)).symm
  | simpa [pow_one] using (padicValNat.pow_dvd_iff_le hp hs0 (k := 1))
  | simpa [pow_one] using (Nat.Prime.pow_dvd_iff_le_factorization hp hs0 (k := 1)).symm
  | simpa [pow_one] using (Nat.Prime.pow_dvd_iff_le_factorization hp hs0 (k := 1))
  | simpa [padicValNat, hp, pow_one] using (Nat.Prime.pow_dvd_iff_le_factorization hp hs0 (k := 1)).symm
  | simpa [padicValNat, hp, Nat.factorization]
  | simpa [padicValNat, Nat.maxPowDvdDiv, hp] using (Nat.Prime.dvd_iff_one_le_factorization hp hs0).symm
  | simpa [padicValNat, Nat.maxPowDvdDiv, hp] using (Nat.Prime.dvd_iff_one_le_factorization hp hs0)
  | simp only [padicValNat, Nat.maxPowDvdDiv, dif_pos hp] <;> exact Iff.rfl
  | simp only [padicValNat, Nat.maxPowDvdDiv, if_pos hp] <;> exact Iff.rfl
  | simp only [padicValNat, dif_pos hp] <;> exact Iff.rfl
  | simp only [padicValNat, if_pos hp] <;> exact Iff.rfl
  | simpa only [padicValNat, Nat.maxPowDvdDiv, dif_pos hp] using (Nat.Prime.dvd_iff_one_le_factorization hp hs0).symm
  | simpa only [padicValNat, Nat.maxPowDvdDiv, if_pos hp] using (Nat.Prime.dvd_iff_one_le_factorization hp hs0).symm
  | rw [iff_comm]
    exact?
  | rw [Iff.comm]
    exact?
  | exact?

private lemma padic_syzygy_eq_of_rat_eq
    (p s : ℕ) [Fact p.Prime] (hs : 1 ≤ s) (x : Fin 4 → ℤ)
    (y z r D u₁ u₂ w₁ w₂ : ℤ)
    (hy : (y : ℚ) = syzygyY (fun i => (x i : ℚ)) (s : ℚ))
    (hz : (z : ℚ) = syzygyZ (fun i => (x i : ℚ)) (s : ℚ))
    (hr : (r : ℚ) = syzygyR (fun i => (x i : ℚ)) (s : ℚ))
    (hD : (D : ℚ) = syzygyD (fun i => (x i : ℚ)) (s : ℚ))
    (hu₁ : (u₁ : ℚ) = syzygyU1 (fun i => (x i : ℚ)) (s : ℚ))
    (hu₂ : (u₂ : ℚ) = syzygyU2 (fun i => (x i : ℚ)) (s : ℚ))
    (hw₁ : (w₁ : ℚ) = syzygyW1 (fun i => (x i : ℚ)) (s : ℚ))
    (hw₂ : (w₂ : ℚ) = syzygyW2 (fun i => (x i : ℚ)) (s : ℚ)) :
    let xP : Fin 4 → Padic p := fun i => ((x i : PadicInt p) : Padic p)
    let sP : Padic p := (s : Padic p)
    ((y : PadicInt p) : Padic p) = syzygyY xP sP ∧
    ((z : PadicInt p) : Padic p) = syzygyZ xP sP ∧
    ((r : PadicInt p) : Padic p) = syzygyR xP sP ∧
    ((D : PadicInt p) : Padic p) = syzygyD xP sP ∧
    ((u₁ : PadicInt p) : Padic p) = syzygyU1 xP sP ∧
    ((u₂ : PadicInt p) : Padic p) = syzygyU2 xP sP ∧
    ((w₁ : PadicInt p) : Padic p) = syzygyW1 xP sP ∧
    ((w₂ : PadicInt p) : Padic p) = syzygyW2 xP sP := by
  intro xP sP
  have hxP : xP = (fun i => (x i : Padic p)) := funext fun i => PadicInt.coe_intCast (x i)
  have hQ := syzygy_div_pow_forms (F := ℚ) x s hs
  have hP := syzygy_div_pow_forms (F := Padic p) x s hs
  rw [hxP]
  exact ⟨
    (padic_eq_div_pow_of_rat_eq_div_pow p s 2 hs y _ (hy.trans hQ.1)).trans hP.1.symm,
    (padic_eq_div_pow_of_rat_eq_div_pow p s 2 hs z _ (hz.trans hQ.2.1)).trans hP.2.1.symm,
    (padic_eq_div_pow_of_rat_eq_div_pow p s 2 hs r _ (hr.trans hQ.2.2.1)).trans hP.2.2.1.symm,
    (padic_eq_div_pow_of_rat_eq_div_pow p s 6 hs D _ (hD.trans hQ.2.2.2.1)).trans hP.2.2.2.1.symm,
    (padic_eq_div_pow_of_rat_eq_div_pow p s 3 hs u₁ _
      (hu₁.trans hQ.2.2.2.2.1)).trans hP.2.2.2.2.1.symm,
    (padic_eq_div_pow_of_rat_eq_div_pow p s 3 hs u₂ _
      (hu₂.trans hQ.2.2.2.2.2.1)).trans hP.2.2.2.2.2.1.symm,
    (padic_eq_div_pow_of_rat_eq_div_pow p s 3 hs w₁ _
      (hw₁.trans hQ.2.2.2.2.2.2.1)).trans hP.2.2.2.2.2.2.1.symm,
    (padic_eq_div_pow_of_rat_eq_div_pow p s 3 hs w₂ _
      (hw₂.trans hQ.2.2.2.2.2.2.2)).trans hP.2.2.2.2.2.2.2.symm⟩

theorem isValid_iff_forall_localValidSet (s : ℕ) (hs : 1 ≤ s) (x : Fin 4 → ℤ) :
    (x 0 * x 1 ≠ 0 →
      0 < syzygyY (fun i => (x i : ℚ)) (s : ℚ) →
      0 < syzygyZ (fun i => (x i : ℚ)) (s : ℚ) →
      4 < syzygyD (fun i => (x i : ℚ)) (s : ℚ) →
      ((IsOrderValid x (s : ℤ) ∧
          ∃ D : ℤ, (D : ℚ) = syzygyD (fun i => (x i : ℚ)) (s : ℚ) ∧
            ∀ p : ℕ, Nat.Prime p → p ≠ 2 → p ∣ s → ¬ ((p : ℤ) ^ 2 ∣ D)) ↔
        ∀ (p : ℕ) [Fact p.Prime], (p = 2 ∨ p ∣ s) →
          (fun i => (x i : PadicInt p)) ∈ localValidSet p s) ∧
      (IsFundValid x (s : ℤ) ↔
        ∀ (p : ℕ) [Fact p.Prime],
          (fun i => (x i : PadicInt p)) ∈ localValidSet p s)) ∧
    ((∀ (p : ℕ) [Fact p.Prime], (p = 2 ∨ p ∣ s) →
        (fun i => (x i : PadicInt p)) ∈ localValidSet p s) →
      ∃ y z r D u₁ u₂ w₁ w₂ : ℤ,
        (y : ℚ) = syzygyY (fun i => (x i : ℚ)) (s : ℚ) ∧
        (z : ℚ) = syzygyZ (fun i => (x i : ℚ)) (s : ℚ) ∧
        (r : ℚ) = syzygyR (fun i => (x i : ℚ)) (s : ℚ) ∧
        (D : ℚ) = syzygyD (fun i => (x i : ℚ)) (s : ℚ) ∧
        (u₁ : ℚ) = syzygyU1 (fun i => (x i : ℚ)) (s : ℚ) ∧
        (u₂ : ℚ) = syzygyU2 (fun i => (x i : ℚ)) (s : ℚ) ∧
        (w₁ : ℚ) = syzygyW1 (fun i => (x i : ℚ)) (s : ℚ) ∧
        (w₂ : ℚ) = syzygyW2 (fun i => (x i : ℚ)) (s : ℚ) ∧
        (D : ℚ) = ((Dnum x : ℤ) : ℚ) / (s : ℚ) ^ 6) := by
  refine ⟨?_, syzygy_moreover s hs x⟩
  intro hv hy_pos hz_pos hD_gt4
  have hpart1 :
      (IsOrderValid x (s : ℤ) ∧
          ∃ D : ℤ, (D : ℚ) = syzygyD (fun i => (x i : ℚ)) (s : ℚ) ∧
            ∀ p : ℕ, Nat.Prime p → p ≠ 2 → p ∣ s → ¬ ((p : ℤ) ^ 2 ∣ D)) ↔
        ∀ (p : ℕ) [Fact p.Prime], (p = 2 ∨ p ∣ s) →
          (fun i => (x i : PadicInt p)) ∈ localValidSet p s := by
    constructor
    · rintro ⟨⟨_, _, y, z, r, D, u₁, u₂, w₁, w₂,
        hy, hz, hr, hD, hu₁, hu₂, hw₁, hw₂,
        _, _, _, hD_mod, h2u₁, h2u₂, h2r, h2w₁, h2w₂, hcond4⟩,
        D', hD', hodd_sqfree⟩
      simp only [Int.cast_natCast] at hy hz hr hD hu₁ hu₂ hw₁ hw₂
      have hD_eq' : D' = D := by exact_mod_cast hD'.trans hD.symm
      rw [hD_eq'] at hodd_sqfree
      intro p _ hp2s
      have hP := padic_syzygy_eq_of_rat_eq p s hs x y z r D u₁ u₂ w₁ w₂
        hy hz hr hD hu₁ hu₂ hw₁ hw₂
      have hD_fund : (D : PadicInt p) ∈ localFundDisc p := by
        rcases eq_or_ne p 2 with rfl | hp2
        · exact (intCast_mem_localFundDisc_two_iff D).mpr hD_mod
        · rw [intCast_mem_localFundDisc_of_ne_two p hp2 D]
          exact hodd_sqfree p Fact.out hp2 (hp2s.resolve_left hp2)
      refine ⟨(y : PadicInt p), (z : PadicInt p), (r : PadicInt p), (D : PadicInt p),
        (u₁ : PadicInt p), (u₂ : PadicInt p), (w₁ : PadicInt p), (w₂ : PadicInt p),
        hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1,
        hP.2.2.2.2.1, hP.2.2.2.2.2.1, hP.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2,
        hD_fund, ?_⟩
      dsimp only [syzygyAlpha1, syzygyAlpha2, syzygyGamma, syzygyBeta1, syzygyBeta2]
      rw [← hP.2.2.2.2.1, ← hP.2.2.2.2.2.1, ← hP.2.2.1, ← hP.2.2.2.2.2.2.1, ← hP.2.2.2.2.2.2.2]
      have hs_coe : (s : Padic p) = (((s : ℤ) : PadicInt p) : Padic p) :=
        ((PadicInt.coe_intCast (s : ℤ)).trans (Int.cast_natCast s)).symm
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rcases eq_or_ne p 2 with rfl | hp2
        · exact (half_pair_mem_localMaxOrderSet_two_iff D u₁ (x 0) hD_fund).mpr h2u₁
        · exact half_pair_mem_localMaxOrderSet_of_ne_two p hp2 D u₁ (x 0) hD_fund
      · rcases eq_or_ne p 2 with rfl | hp2
        · exact (half_pair_mem_localMaxOrderSet_two_iff D u₂ (x 1) hD_fund).mpr h2u₂
        · exact half_pair_mem_localMaxOrderSet_of_ne_two p hp2 D u₂ (x 1) hD_fund
      · rw [hs_coe]
        rcases eq_or_ne p 2 with rfl | hp2
        · exact (half_pair_mem_localMaxOrderSet_two_iff D r (s : ℤ) hD_fund).mpr h2r
        · exact half_pair_mem_localMaxOrderSet_of_ne_two p hp2 D r (s : ℤ) hD_fund
      · rcases eq_or_ne p 2 with rfl | hp2
        · exact (half_pair_mem_localMaxOrderSet_two_iff D w₁ (x 2) hD_fund).mpr h2w₁
        · exact half_pair_mem_localMaxOrderSet_of_ne_two p hp2 D w₁ (x 2) hD_fund
      · rcases eq_or_ne p 2 with rfl | hp2
        · exact (half_pair_mem_localMaxOrderSet_two_iff D w₂ (x 3) hD_fund).mpr h2w₂
        · exact half_pair_mem_localMaxOrderSet_of_ne_two p hp2 D w₂ (x 3) hD_fund
      · intro hp_val
        have hps : p ∣ s := (one_le_padicValNat_iff_dvd p s hs).mp hp_val
        have hpsZ : (p : ℤ) ∣ (s : ℤ) := Int.ofNat_dvd.mpr hps
        have hc4 := hcond4 p Fact.out hpsZ
        constructor
        · intro hpD
          have hpDZ : (p : ℤ) ∣ D := (padicInt_dvd_intCast_iff p D).mp hpD
          obtain ⟨hny, hnz⟩ := hc4.1 hpDZ
          exact ⟨fun h => hny ((padicInt_sq_dvd_intCast_iff p y).mp h),
            fun h => hnz ((padicInt_sq_dvd_intCast_iff p z).mp h)⟩
        · intro hnpD
          have hnpDZ : ¬ ((p : ℤ) ∣ D) := fun h => hnpD ((padicInt_dvd_intCast_iff p D).mpr h)
          obtain ⟨hnβ₁, hnβ₂⟩ := hc4.2 hnpDZ
          exact ⟨fun h => hnβ₁ ((exists_mem_localMaxOrderSet_eq_mul_iff p D w₁ (x 2)
              hD_fund h2w₁).mp h),
            fun h => hnβ₂ ((exists_mem_localMaxOrderSet_eq_mul_iff p D w₂ (x 3)
              hD_fund h2w₂).mp h)⟩
    · intro hloc
      obtain ⟨y, z, r, D, u₁, u₂, w₁, w₂,
        hy, hz, hr, hD, hu₁, hu₂, hw₁, hw₂, _⟩ := syzygy_moreover s hs x hloc
      have hyZ_pos : 0 < y := by exact_mod_cast hy.symm ▸ hy_pos
      have hzZ_pos : 0 < z := by exact_mod_cast hz.symm ▸ hz_pos
      have hDZ_gt4 : 4 < D := by exact_mod_cast hD.symm ▸ hD_gt4
      have hP2 := padic_syzygy_eq_of_rat_eq 2 s hs x y z r D u₁ u₂ w₁ w₂
        hy hz hr hD hu₁ hu₂ hw₁ hw₂
      rcases hloc 2 (Or.inl rfl) with ⟨y₂, z₂, r₂, D₂, u₁₂, u₂₂, w₁₂, w₂₂,
        hy₂, hz₂, hr₂, hD₂, hu₁₂, hu₂₂, hw₁₂, hw₂₂,
        hD₂_fund, hα₁₂, hα₂₂, hγ₂, hβ₁₂, hβ₂₂, _⟩
      obtain rfl : D₂ = (D : PadicInt 2) := padicInt_eq_of_coe_eq (hD₂.trans hP2.2.2.2.1.symm)
      have hD_mod : D % 4 = 3 ∨ D % 16 = 4 ∨ D % 16 = 8 :=
        (intCast_mem_localFundDisc_two_iff D).mp hD₂_fund
      dsimp only [syzygyAlpha1, syzygyAlpha2, syzygyGamma, syzygyBeta1, syzygyBeta2]
        at hα₁₂ hα₂₂ hγ₂ hβ₁₂ hβ₂₂
      rw [← hP2.2.2.2.2.1] at hα₁₂
      rw [← hP2.2.2.2.2.2.1] at hα₂₂
      have hs_coe2 : (s : Padic 2) = (((s : ℤ) : PadicInt 2) : Padic 2) :=
        ((PadicInt.coe_intCast (s : ℤ)).trans (Int.cast_natCast s)).symm
      rw [← hP2.2.2.1, hs_coe2] at hγ₂
      rw [← hP2.2.2.2.2.2.2.1] at hβ₁₂
      rw [← hP2.2.2.2.2.2.2.2] at hβ₂₂
      have h2u₁ : (2 : ℤ) ∣ u₁ - x 0 * D :=
        (half_pair_mem_localMaxOrderSet_two_iff D u₁ (x 0) hD₂_fund).mp hα₁₂
      have h2u₂ : (2 : ℤ) ∣ u₂ - x 1 * D :=
        (half_pair_mem_localMaxOrderSet_two_iff D u₂ (x 1) hD₂_fund).mp hα₂₂
      have h2r : (2 : ℤ) ∣ r - (s : ℤ) * D :=
        (half_pair_mem_localMaxOrderSet_two_iff D r (s : ℤ) hD₂_fund).mp hγ₂
      have h2w₁ : (2 : ℤ) ∣ w₁ - x 2 * D :=
        (half_pair_mem_localMaxOrderSet_two_iff D w₁ (x 2) hD₂_fund).mp hβ₁₂
      have h2w₂ : (2 : ℤ) ∣ w₂ - x 3 * D :=
        (half_pair_mem_localMaxOrderSet_two_iff D w₂ (x 3) hD₂_fund).mp hβ₂₂
      refine ⟨⟨by exact_mod_cast hs, hv, y, z, r, D, u₁, u₂, w₁, w₂,
        by simpa using hy, by simpa using hz, by simpa using hr, by simpa using hD,
        by simpa using hu₁, by simpa using hu₂, by simpa using hw₁, by simpa using hw₂,
        hyZ_pos, hzZ_pos, hDZ_gt4, hD_mod, h2u₁, h2u₂, h2r, h2w₁, h2w₂, ?_⟩,
        ⟨D, hD, ?_⟩⟩
      · intro p hp hpsZ
        have _ : Fact p.Prime := ⟨hp⟩
        have hps : p ∣ s := Int.ofNat_dvd.mp hpsZ
        have hP := padic_syzygy_eq_of_rat_eq p s hs x y z r D u₁ u₂ w₁ w₂
          hy hz hr hD hu₁ hu₂ hw₁ hw₂
        rcases hloc p (Or.inr hps) with ⟨yp, zp, _, Dp, _, _, _, _,
          hyp, hzp, _, hDp, _, _, _, _, hDp_fund, _, _, _, _, _, hval⟩
        obtain rfl : yp = (y : PadicInt p) := padicInt_eq_of_coe_eq (hyp.trans hP.1.symm)
        obtain rfl : zp = (z : PadicInt p) := padicInt_eq_of_coe_eq (hzp.trans hP.2.1.symm)
        obtain rfl : Dp = (D : PadicInt p) := padicInt_eq_of_coe_eq (hDp.trans hP.2.2.2.1.symm)
        have hc := hval ((one_le_padicValNat_iff_dvd p s hs).mpr hps)
        dsimp only [syzygyBeta1, syzygyBeta2] at hc
        rw [← hP.2.2.2.2.2.2.1, ← hP.2.2.2.2.2.2.2] at hc
        constructor
        · intro hpDZ
          have hpD : (p : PadicInt p) ∣ (D : PadicInt p) := (padicInt_dvd_intCast_iff p D).mpr hpDZ
          obtain ⟨hny, hnz⟩ := hc.1 hpD
          exact ⟨fun h => hny ((padicInt_sq_dvd_intCast_iff p y).mpr h),
            fun h => hnz ((padicInt_sq_dvd_intCast_iff p z).mpr h)⟩
        · intro hnpDZ
          have hnpD : ¬ ((p : PadicInt p) ∣ (D : PadicInt p)) :=
            fun h => hnpDZ ((padicInt_dvd_intCast_iff p D).mp h)
          obtain ⟨hnβ₁, hnβ₂⟩ := hc.2 hnpD
          exact ⟨fun h => hnβ₁ ((exists_mem_localMaxOrderSet_eq_mul_iff p D w₁ (x 2)
              hDp_fund h2w₁).mpr h),
            fun h => hnβ₂ ((exists_mem_localMaxOrderSet_eq_mul_iff p D w₂ (x 3)
              hDp_fund h2w₂).mpr h)⟩
      · intro p hp hp2 hps
        have _ : Fact p.Prime := ⟨hp⟩
        have hP := padic_syzygy_eq_of_rat_eq p s hs x y z r D u₁ u₂ w₁ w₂
          hy hz hr hD hu₁ hu₂ hw₁ hw₂
        rcases hloc p (Or.inr hps) with ⟨_, _, _, Dp, _, _, _, _,
          _, _, _, hDp, _, _, _, _, hDp_fund, _⟩
        obtain rfl : Dp = (D : PadicInt p) := padicInt_eq_of_coe_eq (hDp.trans hP.2.2.2.1.symm)
        exact (intCast_mem_localFundDisc_of_ne_two p hp2 D).mp hDp_fund
  refine ⟨hpart1, ?_⟩
  constructor
  · rintro ⟨hov, D_nat, hD_nat, hFund⟩
    simp only [Int.cast_natCast] at hD_nat
    have hD_nat_gt4 : 4 < D_nat := by exact_mod_cast hD_nat.symm ▸ hD_gt4
    have hD1 : 1 ≤ D_nat := by omega
    obtain ⟨_, hodd_sqfree⟩ := (disc_unique_factorization D_nat hD1).1.1.mp hFund
    have hodd_int : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ ((p : ℤ) ^ 2 ∣ (D_nat : ℤ)) := by
      intro p hp hp2 hdvd
      have hdvd_nat : p ^ 2 ∣ D_nat := by
        refine Int.ofNat_dvd.mp ?_
        simpa [Nat.cast_pow] using hdvd
      exact hodd_sqfree p hp (hp.odd_of_ne_two hp2) hdvd_nat
    have hloc_2s := hpart1.mp ⟨hov, (D_nat : ℤ), by simpa using hD_nat,
      fun p hp hp2 _ => hodd_int p hp hp2⟩
    intro p _
    by_cases hp2s : p = 2 ∨ p ∣ s
    · exact hloc_2s p hp2s
    · obtain ⟨hp2, hps⟩ : p ≠ 2 ∧ ¬ (p ∣ s) := not_or.mp hp2s
      have hp_prime : p.Prime := Fact.out
      have hp_cop : ¬ (p ∣ 2 * s) := by
        intro hdvd
        rcases hp_prime.dvd_mul.mp hdvd with hp_two | hp_s
        · exact hp2 (((Nat.dvd_prime Nat.prime_two).mp hp_two).resolve_left hp_prime.ne_one)
        · exact hps hp_s
      rw [(localValidSet_of_coprime_two_mul p s hs hp_cop).1]
      refine ⟨((D_nat : ℤ) : PadicInt p), ?_, ?_⟩
      · have hxP : (fun i => ((x i : PadicInt p) : Padic p)) = (fun i => (x i : Padic p)) :=
          funext fun i => PadicInt.coe_intCast (x i)
        rw [hxP]
        have hQ := (syzygy_div_pow_forms (F := ℚ) x s hs).2.2.2.1
        have hP := (syzygy_div_pow_forms (F := Padic p) x s hs).2.2.2.1
        have hDZ : ((D_nat : ℤ) : ℚ) = syzygyD (fun i => (x i : ℚ)) (s : ℚ) := by
          simpa using hD_nat
        exact (padic_eq_div_pow_of_rat_eq_div_pow p s 6 hs (D_nat : ℤ) (Dnum x)
          (hDZ.trans hQ)).trans hP.symm
      · exact fun h => hodd_int p hp_prime hp2 ((padicInt_sq_dvd_intCast_iff p (D_nat : ℤ)).mp h)
  · intro hloc_all
    obtain ⟨hov, D, hD, hodd_div_s⟩ := hpart1.mpr (fun p _ _ => hloc_all p)
    have hDZ_gt4 : 4 < D := by exact_mod_cast hD.symm ▸ hD_gt4
    let D_nat : ℕ := D.toNat
    have hD_nat_eq : (D_nat : ℤ) = D := Int.toNat_of_nonneg (by omega)
    have hD1 : 1 ≤ D_nat := by omega
    refine ⟨hov, D_nat, ?_, ?_⟩
    · simp only [Int.cast_natCast]
      exact (congrArg (Int.cast : ℤ → ℚ) hD_nat_eq).trans hD
    · refine (disc_unique_factorization D_nat hD1).1.1.mpr ⟨?_, ?_⟩
      · rcases hloc_all 2 with ⟨_, _, _, D₂, _, _, _, _, _, _, _, hD₂, _, _, _, _, hD₂_fund, _⟩
        have hxP2 : (fun i => ((x i : PadicInt 2) : Padic 2)) = (fun i => (x i : Padic 2)) :=
          funext fun i => PadicInt.coe_intCast (x i)
        have hQ := (syzygy_div_pow_forms (F := ℚ) x s hs).2.2.2.1
        have hP := (syzygy_div_pow_forms (F := Padic 2) x s hs).2.2.2.1
        have hDP2 : ((D : PadicInt 2) : Padic 2) =
            syzygyD (fun i => ((x i : PadicInt 2) : Padic 2)) (s : Padic 2) := by
          rw [hxP2]
          exact (padic_eq_div_pow_of_rat_eq_div_pow 2 s 6 hs D (Dnum x)
            (hD.trans hQ)).trans hP.symm
        obtain rfl : D₂ = (D : PadicInt 2) := padicInt_eq_of_coe_eq (hD₂.trans hDP2.symm)
        have hcast : (D_nat : PadicInt 2) = (D : PadicInt 2) := by
          rw [← hD_nat_eq]
          simp
        rw [hcast]
        exact hD₂_fund
      · intro p hp hodd hdvd_nat
        have hp2 : p ≠ 2 := by
          rintro rfl
          rcases hodd with ⟨k, hk⟩
          omega
        have hdvdZ : (p : ℤ) ^ 2 ∣ D := by
          rw [← hD_nat_eq]
          simpa [Nat.cast_pow] using Int.ofNat_dvd.mpr hdvd_nat
        by_cases hps : p ∣ s
        · exact hodd_div_s p hp hp2 hps hdvdZ
        · have _ : Fact p.Prime := ⟨hp⟩
          have hp_cop : ¬ (p ∣ 2 * s) := by
            intro hdvd
            rcases hp.dvd_mul.mp hdvd with hp_two | hp_s
            · exact hp2 (((Nat.dvd_prime Nat.prime_two).mp hp_two).resolve_left hp.ne_one)
            · exact hps hp_s
          have hx_mem := hloc_all p
          rw [(localValidSet_of_coprime_two_mul p s hs hp_cop).1] at hx_mem
          rcases hx_mem with ⟨Dp, hDp, hnp2⟩
          have hxP : (fun i => ((x i : PadicInt p) : Padic p)) = (fun i => (x i : Padic p)) :=
            funext fun i => PadicInt.coe_intCast (x i)
          have hQ := (syzygy_div_pow_forms (F := ℚ) x s hs).2.2.2.1
          have hP := (syzygy_div_pow_forms (F := Padic p) x s hs).2.2.2.1
          have hDP : ((D : PadicInt p) : Padic p) =
              syzygyD (fun i => ((x i : PadicInt p) : Padic p)) (s : Padic p) := by
            rw [hxP]
            exact (padic_eq_div_pow_of_rat_eq_div_pow p s 6 hs D (Dnum x)
              (hD.trans hQ)).trans hP.symm
          obtain rfl : Dp = (D : PadicInt p) := padicInt_eq_of_coe_eq (hDp.trans hDP.symm)
          exact hnp2 ((padicInt_sq_dvd_intCast_iff p D).mpr hdvdZ)

end Cl3DhN2Lattice
end
