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
import Formal.Cl3DhN2Lattice.D_Dp
import Formal.Cl3DhN2Lattice.D_padic_meas
import Formal.Cl3DhN2Lattice.D_local_quad
import Formal.Cl3DhN2Lattice.L_padic_linear_measure
import Formal.Cl3DhN2Lattice.L_local_order_membership
import Formal.Cl3DhN2Lattice.L_padic_hensel_sq

set_option autoImplicit false
set_option maxRecDepth 10000
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma nat_lt_prime_pow (p : ℕ) (hp : 2 ≤ p) : ∀ n : ℕ, n < p ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := nat_lt_prime_pow p hp n
    have hpos : 0 < p ^ n := pow_pos (by omega : 0 < p) n
    have hmul : 2 * p ^ n ≤ p * p ^ n := Nat.mul_le_mul_right (p ^ n) hp
    have hpow : p * p ^ n = p ^ (n + 1) := (pow_succ' p n).symm
    omega

private lemma exists_prime_pow_gt (p : ℕ) [Fact p.Prime] (x : ℝ) :
    ∃ n : ℕ, x < (p : ℝ) ^ n := by
  refine ⟨⌈x⌉₊, ?_⟩
  have h1 : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
  have h2 : (⌈x⌉₊ : ℝ) < ((p ^ ⌈x⌉₊ : ℕ) : ℝ) :=
    Nat.cast_lt.mpr (nat_lt_prime_pow p (Fact.out : p.Prime).two_le ⌈x⌉₊)
  rw [Nat.cast_pow] at h2
  exact lt_of_le_of_lt h1 h2

private lemma ramified_mem_localFundDisc (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (hD : IsLocalQuadRamified p D) : D ∈ localFundDisc p := by
  unfold IsLocalQuadRamified at hD
  unfold localFundDisc
  split_ifs with hp
  · simp only [hp, ↓reduceIte] at hD
    exact Or.inr hD
  · simp only [hp, ↓reduceIte] at hD
    exact hD.2

private lemma padic2_not_three_add_four_mul (D : PadicInt 2)
    (hD : (∃ k : PadicInt 2, D = 4 + 16 * k) ∨ (∃ k : PadicInt 2, D = 8 + 16 * k)) :
    ¬ ∃ m : PadicInt 2, D = 3 + 4 * m := by
  rintro ⟨m, hm⟩
  have h1 : PadicInt.toZMod D = (1 : ZMod 2) := by
    rw [hm]
    simp only [map_add, map_mul, map_ofNat]
    have h4 : (4 : ZMod 2) = 0 := by decide
    have h3 : (3 : ZMod 2) = 1 := by decide
    rw [h4, zero_mul, add_zero, h3]
  have h0 : PadicInt.toZMod D = (0 : ZMod 2) := by
    rcases hD with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
    · simp only [map_add, map_mul, map_ofNat]
      have h4 : (4 : ZMod 2) = 0 := by decide
      have h8 : (8 : ZMod 2) = 0 := by decide
      have h16 : (16 : ZMod 2) = 0 := by decide
      simp [h4, h8, h16]
  rw [h0] at h1
  exact absurd h1 (by decide)

private lemma ramified_traceCoeff_eq_zero (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (hD : IsLocalQuadRamified p D) : localOrderTraceCoeff p D = 0 := by
  unfold localOrderTraceCoeff
  obtain rfl | hp := eq_or_ne p 2
  · simp only [↓reduceIte] at hD ⊢
    unfold IsLocalQuadRamified at hD
    simp only [↓reduceIte] at hD
    rw [if_neg (padic2_not_three_add_four_mul D hD)]
  · simp [hp]

private lemma padicInt_norm_eq_one_iff_not_dvd (p : ℕ) [Fact p.Prime] (z : PadicInt p) :
    ‖z‖ = 1 ↔ ¬ ((p : PadicInt p) ∣ z) := by
  rw [← PadicInt.norm_lt_one_iff_dvd]
  constructor
  · intro h hlt
    linarith
  · intro h
    exact le_antisymm (PadicInt.norm_le_one z) (not_lt.mp h)

private lemma padicInt_dvd_iff_toZMod_eq_zero (p : ℕ) [Fact p.Prime] (z : PadicInt p) :
    (p : PadicInt p) ∣ z ↔ PadicInt.toZMod z = 0 := by
  constructor
  · rintro ⟨w, rfl⟩
    rw [map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]
  · intro hz
    by_contra hndvd
    have hunit : IsUnit z :=
      PadicInt.isUnit_iff.mpr ((padicInt_norm_eq_one_iff_not_dvd p z).mpr hndvd)
    have hz_unit : IsUnit (PadicInt.toZMod z) := hunit.map PadicInt.toZMod
    rw [hz] at hz_unit
    have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr (Fact.out : p.Prime).ne_one
    exact not_isUnit_zero hz_unit

private lemma padicInt_dvd_pow_iff_toZModPow_eq_zero (p : ℕ) [Fact p.Prime] (n : ℕ)
    (z : PadicInt p) :
    (p : PadicInt p) ^ n ∣ z ↔ PadicInt.toZModPow n z = 0 := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker]

private lemma padicInt2_dvd_pow_iff_toZModPow_eq_zero (n : ℕ) (z : PadicInt 2) :
    (2 : PadicInt 2) ^ n ∣ z ↔ PadicInt.toZModPow n z = 0 := by
  simpa using padicInt_dvd_pow_iff_toZModPow_eq_zero 2 n z

private lemma ramified_normCoeff_cases (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (hD : IsLocalQuadRamified p D) :
    ((localOrderNormCoeff p D : Padic p) =
        if p = 2 then (D : Padic p) / 4 else (D : Padic p)) ∧
      (((p : PadicInt p) ∣ localOrderNormCoeff p D ∧
          ¬ ((p : PadicInt p) ^ 2 ∣ localOrderNormCoeff p D)) ∨
        (p = 2 ∧ ∃ k : PadicInt p, localOrderNormCoeff p D = 1 + 4 * k)) := by
  obtain rfl | hp := eq_or_ne p 2
  · unfold IsLocalQuadRamified at hD
    simp only [↓reduceIte] at hD ⊢
    have hnot3 : ¬ ∃ k : PadicInt 2, D = 3 + 4 * k := padic2_not_three_add_four_mul D hD
    have h4 : ∃ k : PadicInt 2, D = 4 * k := by
      rcases hD with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨1 + 4 * k, by ring⟩
      · exact ⟨2 + 4 * k, by ring⟩
    have hν : 4 * localOrderNormCoeff 2 D = D := by
      unfold localOrderNormCoeff
      simp only [↓reduceIte, dif_neg hnot3, dif_pos h4]
      exact (Classical.choose_spec h4).symm
    have hcoe : (localOrderNormCoeff 2 D : Padic 2) = (D : Padic 2) / 4 := by
      have hcoe4 : (4 : Padic 2) * (localOrderNormCoeff 2 D : Padic 2) = (D : Padic 2) := by
        calc (4 : Padic 2) * (localOrderNormCoeff 2 D : Padic 2)
            = ((4 * localOrderNormCoeff 2 D : PadicInt 2) : Padic 2) := by push_cast; rfl
          _ = (D : Padic 2) := congrArg (Subtype.val : PadicInt 2 → Padic 2) hν
      rw [← hcoe4]
      ring
    refine ⟨hcoe, ?_⟩
    rcases hD with ⟨k, hk⟩ | ⟨k, hk⟩
    · right
      refine ⟨trivial, k, ?_⟩
      apply mul_left_cancel₀ (show (4 : PadicInt 2) ≠ 0 by norm_num)
      rw [hν, hk]
      ring
    · left
      have hν_eq : localOrderNormCoeff 2 D = 2 + 4 * k := by
        apply mul_left_cancel₀ (show (4 : PadicInt 2) ≠ 0 by norm_num)
        rw [hν, hk]
        ring
      rw [hν_eq]
      refine ⟨⟨1 + 2 * k, by ring⟩, ?_⟩
      intro hdvd
      have hf0 : (PadicInt.toZModPow 2 : PadicInt 2 →+* ZMod (2 ^ 2)) (2 + 4 * k) = 0 :=
        (padicInt_dvd_pow_iff_toZModPow_eq_zero 2 2 (2 + 4 * k)).mp hdvd
      have hf2 : (PadicInt.toZModPow 2 : PadicInt 2 →+* ZMod (2 ^ 2)) (2 + 4 * k) = 2 := by
        simp only [map_add, map_mul, map_ofNat]
        have h4z : (4 : ZMod 4) = 0 := by decide
        change (2 : ZMod 4) + (4 : ZMod 4) * _ = (2 : ZMod 4)
        rw [h4z, zero_mul, add_zero]
      rw [hf2] at hf0
      exact absurd hf0 (by decide)
  · unfold IsLocalQuadRamified at hD
    simp only [hp, ↓reduceIte] at hD ⊢
    have hν : localOrderNormCoeff p D = D := by
      unfold localOrderNormCoeff
      simp [hp]
    rw [hν]
    exact ⟨rfl, Or.inl hD⟩

private lemma padicInt_norm_eq_inv_p_of_dvd_not_sq_dvd (p : ℕ) [Fact p.Prime] (z : PadicInt p)
    (hdvd : (p : PadicInt p) ∣ z) (hndvd : ¬ ((p : PadicInt p) ^ 2 ∣ z)) :
    ‖z‖ = (p : ℝ)⁻¹ := by
  rcases hdvd with ⟨w, rfl⟩
  have hnw : ¬ ((p : PadicInt p) ∣ w) := by
    rintro ⟨t, rfl⟩
    exact hndvd ⟨t, by ring⟩
  have hw1 : ‖w‖ = 1 := (padicInt_norm_eq_one_iff_not_dvd p w).mpr hnw
  rw [norm_mul, PadicInt.norm_p, hw1, mul_one]

private lemma zmod4_sq_add_sq_eq_zero :
    ∀ x y : ZMod 4, x ^ 2 + y ^ 2 = 0 → ∃ u v : ZMod 4, x = 2 * u ∧ y = 2 * v := by
  decide

private lemma padicInt_unit_quad_norm_values (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (hD : IsLocalQuadRamified p D) (a₀ b₀ : PadicInt p)
    (hab : ¬ ((p : PadicInt p) ∣ a₀ ∧ (p : PadicInt p) ∣ b₀)) :
    ‖a₀ ^ 2 + localOrderNormCoeff p D * b₀ ^ 2‖ = 1 ∨
      ‖a₀ ^ 2 + localOrderNormCoeff p D * b₀ ^ 2‖ = (p : ℝ)⁻¹ := by
  set ν := localOrderNormCoeff p D
  set s : PadicInt p := a₀ ^ 2 + ν * b₀ ^ 2
  suffices hnsq : ¬ ((p : PadicInt p) ^ 2 ∣ s) by
    by_cases hp_s : (p : PadicInt p) ∣ s
    · exact Or.inr (padicInt_norm_eq_inv_p_of_dvd_not_sq_dvd p s hp_s hnsq)
    · exact Or.inl ((padicInt_norm_eq_one_iff_not_dvd p s).mpr hp_s)
  intro hsq
  rcases (ramified_normCoeff_cases p D hD).2 with ⟨hpν, hnp2ν⟩ | ⟨hp2, k, hk⟩
  · have hps : (p : PadicInt p) ∣ s := by
      rcases hsq with ⟨t, ht⟩
      exact ⟨(p : PadicInt p) * t, by rw [ht]; ring⟩
    have hpa2 : (p : PadicInt p) ∣ a₀ ^ 2 := by
      have hνb : (p : PadicInt p) ∣ ν * b₀ ^ 2 := dvd_mul_of_dvd_left hpν (b₀ ^ 2)
      have hsub : s - ν * b₀ ^ 2 = a₀ ^ 2 := by unfold s; ring
      rw [← hsub]
      exact dvd_sub hps hνb
    have hpa : (p : PadicInt p) ∣ a₀ := by
      rw [padicInt_dvd_iff_toZMod_eq_zero] at hpa2 ⊢
      rw [map_pow, sq_eq_zero_iff] at hpa2
      exact hpa2
    have hpa2_sq : (p : PadicInt p) ^ 2 ∣ a₀ ^ 2 := pow_dvd_pow_of_dvd hpa 2
    have hp2_νb : (p : PadicInt p) ^ 2 ∣ ν * b₀ ^ 2 := by
      have hsub : s - a₀ ^ 2 = ν * b₀ ^ 2 := by unfold s; ring
      rw [← hsub]
      exact dvd_sub hsq hpa2_sq
    rcases hpν with ⟨u, hu⟩
    have hnu : ¬ ((p : PadicInt p) ∣ u) := by
      rintro ⟨v, rfl⟩
      exact hnp2ν ⟨v, by rw [hu]; ring⟩
    rcases hp2_νb with ⟨t, ht⟩
    have hub : (p : PadicInt p) ∣ u * b₀ ^ 2 := by
      refine ⟨t, ?_⟩
      have hp_ne : (p : PadicInt p) ≠ 0 := by
        exact_mod_cast (Fact.out : p.Prime).ne_zero
      apply mul_left_cancel₀ hp_ne
      calc (p : PadicInt p) * (u * b₀ ^ 2)
          = ν * b₀ ^ 2 := by dsimp [ν]; rw [hu]; ring
        _ = (p : PadicInt p) ^ 2 * t := ht
        _ = (p : PadicInt p) * ((p : PadicInt p) * t) := by ring
    have hpb : (p : PadicInt p) ∣ b₀ := by
      rw [padicInt_dvd_iff_toZMod_eq_zero] at hnu hub ⊢
      rw [map_mul, map_pow, mul_eq_zero] at hub
      rcases hub with hu0 | hb0
      · exact absurd hu0 hnu
      · exact sq_eq_zero_iff.mp hb0
    exact hab ⟨hpa, hpb⟩
  · subst hp2
    let f4 : PadicInt 2 →+* ZMod 4 := PadicInt.toZModPow 2
    have hf0 : f4 s = 0 :=
      (padicInt_dvd_pow_iff_toZModPow_eq_zero 2 2 s).mp hsq
    have hfν : f4 ν = 1 := by
      dsimp [ν]
      rw [hk, map_add, map_mul, map_one, map_ofNat]
      have h4z : (4 : ZMod 4) = 0 := by decide
      rw [h4z, zero_mul, add_zero]
    have hfs : (f4 a₀) ^ 2 + (f4 b₀) ^ 2 = 0 := by
      have h1 : f4 s = 0 := hf0
      unfold s at h1
      rw [map_add, map_mul, map_pow, map_pow, hfν, one_mul] at h1
      exact h1
    rcases zmod4_sq_add_sq_eq_zero _ _ hfs with ⟨u, v, hu, hv⟩
    have h2a : (2 : PadicInt 2) ∣ a₀ := by
      have hdvd4 : (2 : PadicInt 2) ^ 2 ∣ a₀ - 2 * (u.val : PadicInt 2) := by
        rw [padicInt2_dvd_pow_iff_toZModPow_eq_zero]
        change f4 (a₀ - 2 * (u.val : PadicInt 2)) = 0
        rw [map_sub, map_mul, map_ofNat, map_natCast, ZMod.natCast_zmod_val, hu, sub_self]
      rcases hdvd4 with ⟨w, hw⟩
      exact ⟨(u.val : PadicInt 2) + 2 * w, by linear_combination hw⟩
    have h2b : (2 : PadicInt 2) ∣ b₀ := by
      have hdvd4 : (2 : PadicInt 2) ^ 2 ∣ b₀ - 2 * (v.val : PadicInt 2) := by
        rw [padicInt2_dvd_pow_iff_toZModPow_eq_zero]
        change f4 (b₀ - 2 * (v.val : PadicInt 2)) = 0
        rw [map_sub, map_mul, map_ofNat, map_natCast, ZMod.natCast_zmod_val, hv, sub_self]
      rcases hdvd4 with ⟨w, hw⟩
      exact ⟨(v.val : PadicInt 2) + 2 * w, by linear_combination hw⟩
    exact hab ⟨h2a, h2b⟩

private lemma padic_pair_scale (p : ℕ) [Fact p.Prime] (x y : Padic p) (hxy : x ≠ 0 ∨ y ≠ 0) :
    ∃ (r : ℤ) (a₀ b₀ : PadicInt p),
      x = (p : Padic p) ^ r * (a₀ : Padic p) ∧
      y = (p : Padic p) ^ r * (b₀ : Padic p) ∧
      ¬ ((p : PadicInt p) ∣ a₀ ∧ (p : PadicInt p) ∣ b₀) := by
  classical
  have hp_gt_one : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp_padic_ne : (p : Padic p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  obtain ⟨m, hm⟩ := exists_prime_pow_gt p (max ‖x‖ ‖y‖)
  have hx_int : ‖(p : Padic p) ^ m * x‖ ≤ 1 := by
    rw [norm_mul, norm_pow, Padic.norm_p, inv_pow]
    have hle : ‖x‖ ≤ (p : ℝ) ^ m := le_trans (le_max_left _ _) (le_of_lt hm)
    calc ((p : ℝ) ^ m)⁻¹ * ‖x‖
        ≤ ((p : ℝ) ^ m)⁻¹ * (p : ℝ) ^ m := by gcongr
      _ = 1 := inv_mul_cancel₀ (pow_ne_zero m hp_pos.ne')
  have hy_int : ‖(p : Padic p) ^ m * y‖ ≤ 1 := by
    rw [norm_mul, norm_pow, Padic.norm_p, inv_pow]
    have hle : ‖y‖ ≤ (p : ℝ) ^ m := le_trans (le_max_right _ _) (le_of_lt hm)
    calc ((p : ℝ) ^ m)⁻¹ * ‖y‖
        ≤ ((p : ℝ) ^ m)⁻¹ * (p : ℝ) ^ m := by gcongr
      _ = 1 := inv_mul_cancel₀ (pow_ne_zero m hp_pos.ne')
  let a : PadicInt p := ⟨(p : Padic p) ^ m * x, hx_int⟩
  let b : PadicInt p := ⟨(p : Padic p) ^ m * y, hy_int⟩
  have hab_pos : 0 < max ‖a‖ ‖b‖ := by
    rcases hxy with hx0 | hy0
    · have ha0 : a ≠ 0 := by
        intro ha
        have hax : (p : Padic p) ^ m * x = 0 := congrArg Subtype.val ha
        exact mul_ne_zero (pow_ne_zero m hp_padic_ne) hx0 hax
      exact lt_of_lt_of_le (norm_pos_iff.mpr ha0) (le_max_left _ _)
    · have hb0 : b ≠ 0 := by
        intro hb
        have hby : (p : Padic p) ^ m * y = 0 := congrArg Subtype.val hb
        exact mul_ne_zero (pow_ne_zero m hp_padic_ne) hy0 hby
      exact lt_of_lt_of_le (norm_pos_iff.mpr hb0) (le_max_right _ _)
  let P : ℕ → Prop := fun k => (p : PadicInt p) ^ k ∣ a ∧ (p : PadicInt p) ^ k ∣ b
  have hex_not : ∃ N : ℕ, ¬ P N := by
    obtain ⟨N, hN⟩ := exists_prime_pow_gt p (max ‖a‖ ‖b‖)⁻¹
    refine ⟨N, ?_⟩
    rintro ⟨⟨qa, hqa⟩, ⟨qb, hqb⟩⟩
    have hna : ‖a‖ ≤ ((p : ℝ) ^ N)⁻¹ := by
      rw [hqa, norm_mul, norm_pow, PadicInt.norm_p, inv_pow]
      exact mul_le_of_le_one_right (inv_nonneg.mpr (pow_nonneg hp_pos.le N))
        (PadicInt.norm_le_one qa)
    have hnb : ‖b‖ ≤ ((p : ℝ) ^ N)⁻¹ := by
      rw [hqb, norm_mul, norm_pow, PadicInt.norm_p, inv_pow]
      exact mul_le_of_le_one_right (inv_nonneg.mpr (pow_nonneg hp_pos.le N))
        (PadicInt.norm_le_one qb)
    have hmax_le : max ‖a‖ ‖b‖ ≤ ((p : ℝ) ^ N)⁻¹ := max_le hna hnb
    have hlt : (max ‖a‖ ‖b‖)⁻¹ < ((max ‖a‖ ‖b‖)⁻¹) := by
      calc (max ‖a‖ ‖b‖)⁻¹
          < (p : ℝ) ^ N := hN
        _ = (((p : ℝ) ^ N)⁻¹)⁻¹ := (inv_inv _).symm
        _ ≤ (max ‖a‖ ‖b‖)⁻¹ := inv_anti₀ hab_pos hmax_le
    exact lt_irrefl _ hlt
  set M := Nat.find hex_not
  have hM_spec : ¬ P M := Nat.find_spec hex_not
  have hM_ne : M ≠ 0 := by
    intro h0
    rw [h0] at hM_spec
    exact hM_spec ⟨by simp, by simp⟩
  let k := M - 1
  have hkM : k + 1 = M := Nat.sub_add_cancel (Nat.pos_of_ne_zero hM_ne)
  have hPk : P k := by
    by_contra hnk
    exact Nat.find_min hex_not (by omega) hnk
  rcases hPk with ⟨⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩⟩
  have hnot_ab : ¬ ((p : PadicInt p) ∣ a₀ ∧ (p : PadicInt p) ∣ b₀) := by
    rintro ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩
    apply hM_spec
    rw [← hkM]
    exact ⟨⟨u, by rw [ha₀]; ring⟩, ⟨v, by rw [hb₀]; ring⟩⟩
  refine ⟨(k : ℤ) - (m : ℤ), a₀, b₀, ?_, ?_, hnot_ab⟩
  · have ha_coe : (p : Padic p) ^ m * x = (p : Padic p) ^ k * (a₀ : Padic p) := by
      have := congrArg (Subtype.val : PadicInt p → Padic p) ha₀
      simpa using this
    rw [zpow_sub₀ hp_padic_ne, zpow_natCast, zpow_natCast, div_mul_eq_mul_div,
      eq_div_iff (pow_ne_zero m hp_padic_ne), mul_comm x _, ha_coe]
  · have hb_coe : (p : Padic p) ^ m * y = (p : Padic p) ^ k * (b₀ : Padic p) := by
      have := congrArg (Subtype.val : PadicInt p → Padic p) hb₀
      simpa using this
    rw [zpow_sub₀ hp_padic_ne, zpow_natCast, zpow_natCast, div_mul_eq_mul_div,
      eq_div_iff (pow_ne_zero m hp_padic_ne), mul_comm y _, hb_coe]

private lemma ramified_quad_form_props (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (hD : IsLocalQuadRamified p D) (x y : Padic p) :
    ((x ≠ 0 ∨ y ≠ 0) → x ^ 2 + (localOrderNormCoeff p D : Padic p) * y ^ 2 ≠ 0) ∧
      (‖x ^ 2 + (localOrderNormCoeff p D : Padic p) * y ^ 2‖ ≤ 1 ↔ (‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1)) := by
  have hp_gt_one : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  set ν := localOrderNormCoeff p D
  have hmain : x ≠ 0 ∨ y ≠ 0 →
      x ^ 2 + (ν : Padic p) * y ^ 2 ≠ 0 ∧
        (‖x ^ 2 + (ν : Padic p) * y ^ 2‖ ≤ 1 → ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1) := by
    intro hxy
    rcases padic_pair_scale p x y hxy with ⟨r, a₀, b₀, rfl, rfl, hab⟩
    set s : PadicInt p := a₀ ^ 2 + ν * b₀ ^ 2
    have hval_eq :
        ((p : Padic p) ^ r * (a₀ : Padic p)) ^ 2 +
          (ν : Padic p) * ((p : Padic p) ^ r * (b₀ : Padic p)) ^ 2 =
          ((p : Padic p) ^ r) ^ 2 * (s : Padic p) := by
      have hs_coe : (s : Padic p) = (a₀ : Padic p) ^ 2 + (ν : Padic p) * (b₀ : Padic p) ^ 2 := by
        unfold s
        push_cast
        rfl
      rw [hs_coe]
      ring
    have hs_norm : ‖(s : Padic p)‖ = 1 ∨ ‖(s : Padic p)‖ = (p : ℝ)⁻¹ := by
      rw [← PadicInt.norm_def]
      exact padicInt_unit_quad_norm_values p D hD a₀ b₀ hab
    have hs_ge : (p : ℝ)⁻¹ ≤ ‖(s : Padic p)‖ := by
      rcases hs_norm with h1 | hinv
      · rw [h1]
        exact inv_le_one_of_one_le₀ hp_gt_one.le
      · rw [hinv]
    have hpr_norm : ‖(p : Padic p) ^ r‖ = (p : ℝ) ^ (-r) := by
      rw [norm_zpow, Padic.norm_p, inv_zpow, ← zpow_neg]
    have hnorm_prod :
        ‖((p : Padic p) ^ r * (a₀ : Padic p)) ^ 2 +
          (ν : Padic p) * ((p : Padic p) ^ r * (b₀ : Padic p)) ^ 2‖ =
          ((p : ℝ) ^ (-r)) ^ 2 * ‖(s : Padic p)‖ := by
      rw [hval_eq, norm_mul, norm_pow, hpr_norm]
    refine ⟨?_, ?_⟩
    · intro hzero
      rw [hzero, norm_zero] at hnorm_prod
      have hpos1 : 0 < ((p : ℝ) ^ (-r)) ^ 2 := sq_pos_of_pos (zpow_pos hp_pos (-r))
      have hpos2 : 0 < ‖(s : Padic p)‖ := lt_of_lt_of_le (inv_pos.mpr hp_pos) hs_ge
      linarith [mul_pos hpos1 hpos2]
    · intro hle1
      rw [hnorm_prod] at hle1
      have hr_nonneg : 0 ≤ r := by
        by_contra hr_neg
        have hmr_ge : (1 : ℤ) ≤ -r := by omega
        have hp_le_pr : (p : ℝ) ≤ (p : ℝ) ^ (-r) := by
          simpa using zpow_le_zpow_right₀ hp_gt_one.le hmr_ge
        have hgt : 1 < ((p : ℝ) ^ (-r)) ^ 2 * ‖(s : Padic p)‖ := by
          calc (1 : ℝ) < (p : ℝ) := hp_gt_one
            _ = (p : ℝ) ^ 2 * (p : ℝ)⁻¹ := by field_simp
            _ ≤ ((p : ℝ) ^ (-r)) ^ 2 * ‖(s : Padic p)‖ := by
                gcongr
        linarith
      have hpr_le1 : (p : ℝ) ^ (-r) ≤ 1 := zpow_le_one_of_nonpos₀ hp_gt_one.le (by omega)
      constructor
      · rw [norm_mul, hpr_norm, ← PadicInt.norm_def]
        exact mul_le_one₀ hpr_le1 (norm_nonneg _) (PadicInt.norm_le_one a₀)
      · rw [norm_mul, hpr_norm, ← PadicInt.norm_def]
        exact mul_le_one₀ hpr_le1 (norm_nonneg _) (PadicInt.norm_le_one b₀)
  refine ⟨fun hxy => (hmain hxy).1, ?_⟩
  constructor
  · intro hle
    by_cases hx0 : x = 0
    · by_cases hy0 : y = 0
      · subst hx0 hy0
        simp
      · exact (hmain (Or.inr hy0)).2 hle
    · exact (hmain (Or.inl hx0)).2 hle
  · rintro ⟨hx, hy⟩
    let a : PadicInt p := ⟨x, hx⟩
    let b : PadicInt p := ⟨y, hy⟩
    let c : PadicInt p := a ^ 2 + ν * b ^ 2
    have hc : x ^ 2 + (ν : Padic p) * y ^ 2 = (c : Padic p) := by
      unfold c
      push_cast
      rfl
    rw [hc, ← PadicInt.norm_def]
    exact PadicInt.norm_le_one c

private lemma ramified_norm_formula (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (hD : IsLocalQuadRamified p D) (x y : Padic p) :
    localQuadNorm
      (algebraMap (Padic p) (localQuadAlg p D) x +
        algebraMap (Padic p) (localQuadAlg p D) y * localOmega p D) =
      x ^ 2 + (if p = 2 then (D : Padic p) / 4 else (D : Padic p)) * y ^ 2 := by
  obtain rfl | hp := eq_or_ne p 2
  · unfold IsLocalQuadRamified at hD
    simp only [↓reduceIte] at hD ⊢
    have hnot3 : ¬ ∃ k : PadicInt 2, D = 3 + 4 * k := padic2_not_three_add_four_mul D hD
    have hω : localOmega 2 D = ⟨0, 1 / 2⟩ := by
      unfold localOmega
      simp [hnot3]
    have hE : algebraMap (Padic 2) (localQuadAlg 2 D) x +
        algebraMap (Padic 2) (localQuadAlg 2 D) y * localOmega 2 D =
        (⟨x, y * (1 / 2)⟩ : localQuadAlg 2 D) := by
      rw [hω]
      ext <;> simp <;> ring
    rw [hE, localQuadNorm]
    change x ^ 2 + (D : Padic 2) * (y * (1 / 2)) ^ 2 =
      x ^ 2 + (D : Padic 2) / 4 * y ^ 2
    first | (ring_nf; done) | (field_simp; ring; done)
  · simp only [hp, ↓reduceIte]
    have hω : localOmega p D = ⟨0, 1⟩ := by
      unfold localOmega
      simp [hp]
    have hE : algebraMap (Padic p) (localQuadAlg p D) x +
        algebraMap (Padic p) (localQuadAlg p D) y * localOmega p D =
        (⟨x, y⟩ : localQuadAlg p D) := by
      rw [hω]
      ext <;> simp <;> ring
    rw [hE, localQuadNorm]
    try (change x ^ 2 + (D : Padic p) * y ^ 2 = x ^ 2 + (D : Padic p) * y ^ 2; ring)

private lemma ramified_basis_eq (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (hD : IsLocalQuadRamified p D) (ξ : localQuadAlg p D) :
    algebraMap (Padic p) (localQuadAlg p D) ξ.re +
      algebraMap (Padic p) (localQuadAlg p D)
        (if p = 2 then 2 * ξ.im else ξ.im) * localOmega p D = ξ := by
  obtain rfl | hp := eq_or_ne p 2
  · unfold IsLocalQuadRamified at hD
    simp only [↓reduceIte] at hD ⊢
    have hnot3 : ¬ ∃ k : PadicInt 2, D = 3 + 4 * k := padic2_not_three_add_four_mul D hD
    have hω : localOmega 2 D = ⟨0, 1 / 2⟩ := by
      unfold localOmega
      simp [hnot3]
    rw [hω]
    ext
    · simp
    · simp; ring
  · simp only [hp, ↓reduceIte]
    have hω : localOmega p D = ⟨0, 1⟩ := by
      unfold localOmega
      simp [hp]
    rw [hω]
    ext
    · simp
    · simp; try ring

private lemma localQuadNorm_mul (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (z w : localQuadAlg p D) :
    localQuadNorm (z * w) = localQuadNorm z * localQuadNorm w := by
  simp only [localQuadNorm, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
  ring

private lemma localQuadAlg_mul_conj_inv (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (z : localQuadAlg p D) (hz : localQuadNorm z ≠ 0) :
    ∃ w : localQuadAlg p D, z * w = 1 ∧ w * z = 1 ∧ localQuadNorm w = (localQuadNorm z)⁻¹ := by
  let c : Padic p := (localQuadNorm z)⁻¹
  refine ⟨⟨c * z.re, -(c * z.im)⟩, ?_, ?_, ?_⟩
  · ext
    · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one]
      have h : z.re * (c * z.re) + -(D : Padic p) * z.im * -(c * z.im) =
          c * localQuadNorm z := by
        unfold localQuadNorm; ring
      rw [h]
      exact inv_mul_cancel₀ hz
    · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one]
      ring
  · ext
    · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one]
      have h : c * z.re * z.re + -(D : Padic p) * -(c * z.im) * z.im =
          c * localQuadNorm z := by
        unfold localQuadNorm; ring
      rw [h]
      exact inv_mul_cancel₀ hz
    · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one]
      ring
  · calc localQuadNorm (⟨c * z.re, -(c * z.im)⟩ : localQuadAlg p D)
        = (c * z.re) ^ 2 + (D : Padic p) * (-(c * z.im)) ^ 2 := rfl
      _ = c ^ 2 * (z.re ^ 2 + (D : Padic p) * z.im ^ 2) := by ring
      _ = c ^ 2 * localQuadNorm z := rfl
      _ = c * (c * localQuadNorm z) := by ring
      _ = c * 1 := by rw [show c * localQuadNorm z = 1 from inv_mul_cancel₀ hz]
      _ = c := mul_one c

private def ramifiedNormMonoidHom (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (hD : IsLocalQuadRamified p D) : localMaxOrder p D →* PadicInt p where
  toFun α := α.re ^ 2 + localOrderNormCoeff p D * α.im ^ 2
  map_one' := by simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_mul' α β := by
    have hτ : localOrderTraceCoeff p D = 0 := ramified_traceCoeff_eq_zero p D hD
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, hτ, zero_mul, add_zero]
    ring

private lemma ramifiedNormMonoidHom_coe (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (hD : IsLocalQuadRamified p D) (α : localMaxOrder p D) :
    ((ramifiedNormMonoidHom p D hD α : PadicInt p) : Padic p) =
      localQuadNorm (localOrderToAlg p D α) := by
  rw [localOrderToAlg, ramified_norm_formula p D hD, ← (ramified_normCoeff_cases p D hD).1]
  simp only [ramifiedNormMonoidHom, MonoidHom.coe_mk, OneHom.coe_mk]
  push_cast
  rfl

private lemma localMaxOrder_isUnit_iff_norm_eq_one (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (hD : IsLocalQuadRamified p D) (α : localMaxOrder p D) :
    IsUnit α ↔ ‖localQuadNorm (localOrderToAlg p D α)‖ = 1 := by
  rw [← ramifiedNormMonoidHom_coe p D hD α, ← PadicInt.norm_def, ← PadicInt.isUnit_iff]
  constructor
  · intro hα
    exact hα.map (ramifiedNormMonoidHom p D hD)
  · intro hn
    rcases hn with ⟨u, hu⟩
    have hτ : localOrderTraceCoeff p D = 0 := ramified_traceCoeff_eq_zero p D hD
    let β : localMaxOrder p D := ⟨(u⁻¹).val * α.re, -((u⁻¹).val * α.im)⟩
    have hαβ : α * β = 1 := by
      ext
      · simp only [β, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one]
        have h : α.re * ((u⁻¹).val * α.re) +
            -localOrderNormCoeff p D * α.im * -((u⁻¹).val * α.im) =
            (u⁻¹).val * ramifiedNormMonoidHom p D hD α := by
          simp only [ramifiedNormMonoidHom, MonoidHom.coe_mk, OneHom.coe_mk]
          ring
        rw [h, ← hu]
        exact congrArg (fun (x : PadicInt p) => (x : Padic p)) (Units.inv_mul u)
      · simp only [β, QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one, hτ]
        ring
    have hβα : β * α = 1 := by
      ext
      · simp only [β, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one]
        have h : (u⁻¹).val * α.re * α.re +
            -localOrderNormCoeff p D * -((u⁻¹).val * α.im) * α.im =
            (u⁻¹).val * ramifiedNormMonoidHom p D hD α := by
          simp only [ramifiedNormMonoidHom, MonoidHom.coe_mk, OneHom.coe_mk]
          ring
        rw [h, ← hu]
        exact congrArg (fun (x : PadicInt p) => (x : Padic p)) (Units.inv_mul u)
      · simp only [β, QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one, hτ]
        ring
    exact ⟨⟨α, β, hαβ, hβα⟩, rfl⟩

private lemma exists_ramified_uniformizer (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (hD : IsLocalQuadRamified p D) :
    ∃ ϖ : localMaxOrder p D, ‖localQuadNorm (localOrderToAlg p D ϖ)‖ = (p : ℝ)⁻¹ := by
  rcases (ramified_normCoeff_cases p D hD).2 with ⟨hpν, hnp2ν⟩ | ⟨hp2, k, hk⟩
  · refine ⟨⟨0, 1⟩, ?_⟩
    rw [← ramifiedNormMonoidHom_coe p D hD, ← PadicInt.norm_def]
    have hval : ramifiedNormMonoidHom p D hD ⟨0, 1⟩ = localOrderNormCoeff p D := by
      simp [ramifiedNormMonoidHom]
    rw [hval]
    exact padicInt_norm_eq_inv_p_of_dvd_not_sq_dvd p _ hpν hnp2ν
  · subst hp2
    refine ⟨⟨1, 1⟩, ?_⟩
    rw [← ramifiedNormMonoidHom_coe 2 D hD, ← PadicInt.norm_def]
    have hval : ramifiedNormMonoidHom 2 D hD ⟨1, 1⟩ = 2 + 4 * k := by
      simp only [ramifiedNormMonoidHom, MonoidHom.coe_mk, OneHom.coe_mk, hk]
      ring
    rw [hval]
    apply padicInt_norm_eq_inv_p_of_dvd_not_sq_dvd 2 (2 + 4 * k) ⟨1 + 2 * k, by ring⟩
    intro hdvd
    have hf0 : (PadicInt.toZModPow 2 : PadicInt 2 →+* ZMod (2 ^ 2)) (2 + 4 * k) = 0 :=
      (padicInt_dvd_pow_iff_toZModPow_eq_zero 2 2 (2 + 4 * k)).mp hdvd
    have hf2 : (PadicInt.toZModPow 2 : PadicInt 2 →+* ZMod (2 ^ 2)) (2 + 4 * k) = 2 := by
      simp only [map_add, map_mul, map_ofNat]
      have h4z : (4 : ZMod 4) = 0 := by decide
      rw [h4z, zero_mul, add_zero]
    rw [hf2] at hf0
    exact absurd hf0 (by decide)

private def ramifiedMulMatrix (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (α : localMaxOrder p D) : Matrix (Fin 2) (Fin 2) (PadicInt p) :=
  Matrix.of ![![α.re, -localOrderNormCoeff p D * α.im], ![α.im, α.re]]

private lemma localOrderEquiv_apply (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (v : Fin 2 → PadicInt p) :
    localOrderEquiv p D v = ⟨v 0, v 1⟩ := rfl

private lemma localOrderEquiv_ramifiedMulMatrix (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (hD : IsLocalQuadRamified p D) (α : localMaxOrder p D) (v : Fin 2 → PadicInt p) :
    localOrderEquiv p D ((ramifiedMulMatrix p D α).mulVec v) = α * localOrderEquiv p D v := by
  have hτ : localOrderTraceCoeff p D = 0 := ramified_traceCoeff_eq_zero p D hD
  rw [localOrderEquiv_apply, localOrderEquiv_apply]
  ext
  · simp [ramifiedMulMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [ramifiedMulMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hτ]
    ring

private lemma det_ramifiedMulMatrix (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (hD : IsLocalQuadRamified p D) (α : localMaxOrder p D) :
    (ramifiedMulMatrix p D α).det = ramifiedNormMonoidHom p D hD α := by
  simp only [ramifiedMulMatrix, ramifiedNormMonoidHom, MonoidHom.coe_mk, OneHom.coe_mk,
    Matrix.det_fin_two_of]
  ring

private lemma localOrderMeas_apply_preimage (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (S : Set (localMaxOrder p D))
    (hpre : MeasurableSet ((localOrderEquiv p D) ⁻¹' S)) :
    localOrderMeas p D S = padicMeasPi p 2 ((localOrderEquiv p D) ⁻¹' S) := by
  have hmeas : Measurable (localOrderEquiv p D) := by
    rintro _ ⟨t, ht, rfl⟩
    have hp : (localOrderEquiv p D) ⁻¹'
        ((fun z : localMaxOrder p D => ![z.re, z.im]) ⁻¹' t) = t := by
      ext v
      change (localOrderEquiv p D).symm (localOrderEquiv p D v) ∈ t ↔ v ∈ t
      rw [LinearEquiv.symm_apply_apply]
    rw [hp]
    exact ht
  have hS : MeasurableSet S := by
    refine ⟨(localOrderEquiv p D) ⁻¹' S, hpre, ?_⟩
    ext z
    change localOrderEquiv p D ((localOrderEquiv p D).symm z) ∈ S ↔ z ∈ S
    rw [LinearEquiv.apply_symm_apply]
  exact MeasureTheory.Measure.map_apply hmeas hS

private lemma zmod8_one_add_four_mul :
    ∀ z : ZMod 8, (1 + 4 * z : ZMod 8) = 1 ∨ (1 + 4 * z : ZMod 8) = 5 := by
  decide

private lemma zmod8_two_add_four_mul :
    ∀ z : ZMod 8, (2 + 4 * z : ZMod 8) = 2 ∨ (2 + 4 * z : ZMod 8) = 6 := by
  decide

private lemma zmod8_units_card : Fintype.card (ZMod 8)ˣ = 4 := by
  decide

private lemma zmod8_norm_card_1 :
    Fintype.card {w : (ZMod 8)ˣ // ∃ x y : ZMod 8, x ^ 2 + (1 : ZMod 8) * y ^ 2 = w.val} = 2 := by
  decide

private lemma zmod8_norm_card_5 :
    Fintype.card {w : (ZMod 8)ˣ // ∃ x y : ZMod 8, x ^ 2 + (5 : ZMod 8) * y ^ 2 = w.val} = 2 := by
  decide

private lemma zmod8_norm_card_2 :
    Fintype.card {w : (ZMod 8)ˣ // ∃ x y : ZMod 8, x ^ 2 + (2 : ZMod 8) * y ^ 2 = w.val} = 2 := by
  decide

private lemma zmod8_norm_card_6 :
    Fintype.card {w : (ZMod 8)ˣ // ∃ x y : ZMod 8, x ^ 2 + (6 : ZMod 8) * y ^ 2 = w.val} = 2 := by
  decide

private lemma localQuadNorm_pow (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (z : localQuadAlg p D) (m : ℕ) :
    localQuadNorm (z ^ m) = (localQuadNorm z) ^ m := by
  induction m with
  | zero => simp [localQuadNorm, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  | succ m ih => rw [pow_succ, pow_succ, localQuadNorm_mul, ih]

private lemma padicInt2_eight_dvd_of_norm_lt (z : PadicInt 2) (hz : ‖z‖ < (4 : ℝ)⁻¹) :
    (2 : PadicInt 2) ^ 3 ∣ z := by
  have hz1_lt : ‖z‖ < 1 := by linarith
  rcases (PadicInt.norm_lt_one_iff_dvd z).mp hz1_lt with ⟨z₁, rfl⟩
  rw [norm_mul, PadicInt.norm_p] at hz
  have hz2_lt : ‖z₁‖ < 1 := by linarith
  rcases (PadicInt.norm_lt_one_iff_dvd z₁).mp hz2_lt with ⟨z₂, rfl⟩
  rw [norm_mul, PadicInt.norm_p] at hz
  have hz3_lt : ‖z₂‖ < 1 := by linarith
  rcases (PadicInt.norm_lt_one_iff_dvd z₂).mp hz3_lt with ⟨z₃, rfl⟩
  exact ⟨z₃, by ring⟩

private lemma padicInt_unit_of_zmod_unit (p : ℕ) [Fact p.Prime] (a : PadicInt p)
    (ha : IsUnit (PadicInt.toZMod a)) : IsUnit a := by
  rw [PadicInt.isUnit_iff, padicInt_norm_eq_one_iff_not_dvd]
  intro hdvd
  have h0 : PadicInt.toZMod a = 0 := (padicInt_dvd_iff_toZMod_eq_zero p a).mp hdvd
  have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr (Fact.out : p.Prime).ne_one
  exact not_isUnit_zero (h0 ▸ ha)

private lemma padicInt2_unit_of_zmod8_unit (a : PadicInt 2)
    (ha : IsUnit ((PadicInt.toZModPow 3 : PadicInt 2 →+* ZMod 8) a)) : IsUnit a := by
  rw [PadicInt.isUnit_iff, padicInt_norm_eq_one_iff_not_dvd]
  rintro ⟨b, rfl⟩
  let f8 : PadicInt 2 →+* ZMod 8 := PadicInt.toZModPow 3
  have ha' : IsUnit (f8 (((2 : ℕ) : PadicInt 2) * b)) := ha
  rcases ha' with ⟨w, hw⟩
  have h1 : (w⁻¹).val * w.val = (1 : ZMod 8) := Units.inv_mul w
  have hw' : w.val = 2 * f8 b := by
    rw [hw, map_mul, map_natCast]
    rfl
  have h4 : (4 : ZMod 8) = 0 := by
    calc (4 : ZMod 8)
        = 4 * ((w⁻¹).val * w.val) := by rw [h1, mul_one]
      _ = 4 * ((w⁻¹).val * (2 * f8 b)) := by rw [hw']
      _ = (8 : ZMod 8) * ((w⁻¹).val * f8 b) := by ring
      _ = 0 := by
          have h8 : (8 : ZMod 8) = 0 := by decide
          rw [h8, zero_mul]
  exact absurd h4 (by decide)

private lemma ramified_units_subgroup_props (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (hD : IsLocalQuadRamified p D) :
    let H : Subgroup (PadicInt p)ˣ := (Units.map (ramifiedNormMonoidHom p D hD)).range
    IsOpen (Units.val '' (H : Set (PadicInt p)ˣ)) ∧
      IsOpen (H : Set (PadicInt p)ˣ) ∧
      H.index = 2 := by
  intro H
  obtain rfl | hp := eq_or_ne p 2
  · let f8 : PadicInt 2 →+* ZMod 8 := PadicInt.toZModPow 3
    let π8 : (PadicInt 2)ˣ →* (ZMod 8)ˣ := Units.map (f8 : PadicInt 2 →* ZMod 8)
    have hπ8_surj : Function.Surjective π8 := by
      intro w
      let a : PadicInt 2 := (w.val.val : PadicInt 2)
      have hfa : f8 a = w.val := by
        change (PadicInt.toZModPow 3 : PadicInt 2 →+* ZMod 8) (w.val.val : PadicInt 2) = w.val
        rw [map_natCast, ZMod.natCast_zmod_val]
      have ha_unit : IsUnit a := by
        apply padicInt2_unit_of_zmod8_unit
        change IsUnit (f8 a)
        rw [hfa]
        exact w.isUnit
      rcases ha_unit with ⟨u, hu⟩
      refine ⟨u, Units.ext ?_⟩
      change f8 u.val = w.val
      rw [hu, hfa]
    have hker_le : π8.ker ≤ H := by
      intro u hu
      have hf1 : f8 u.val = 1 := congrArg Units.val hu
      have hdvd8 : (2 : PadicInt 2) ^ 3 ∣ u.val - 1 := by
        rw [padicInt2_dvd_pow_iff_toZModPow_eq_zero]
        change f8 (u.val - 1) = 0
        rw [map_sub, map_one, hf1, sub_self]
      rcases hdvd8 with ⟨k, hk⟩
      have hu_eq : u.val = 1 + (2 : PadicInt 2) ^ 3 * k := by linear_combination hk
      obtain ⟨r, hr⟩ := (padicInt_one_add_pow_three_isSquare 2).1 u.val ⟨k, hu_eq⟩
      let α₀ : localMaxOrder 2 D := ⟨r.val, 0⟩
      have hnorm_α₀ : ramifiedNormMonoidHom 2 D hD α₀ = u.val := by
        simp [ramifiedNormMonoidHom, α₀, hr]
      have hunit_α₀ : IsUnit α₀ := by
        rw [localMaxOrder_isUnit_iff_norm_eq_one 2 D hD, ← ramifiedNormMonoidHom_coe 2 D hD,
          ← PadicInt.norm_def, hnorm_α₀]
        exact PadicInt.isUnit_iff.mp u.isUnit
      rcases hunit_α₀ with ⟨α, hα⟩
      refine ⟨α, Units.ext ?_⟩
      change ramifiedNormMonoidHom 2 D hD α.val = u.val
      rw [hα, hnorm_α₀]
    let S8 : Subgroup (ZMod 8)ˣ := H.map π8
    have hH_comap : H = S8.comap π8 := by
      apply le_antisymm (Subgroup.le_comap_map π8 H)
      intro u hu
      rcases hu with ⟨h, hhH, hheq⟩
      have hmem_ker : h⁻¹ * u ∈ π8.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hheq, inv_mul_cancel]
      have hprod : u = h * (h⁻¹ * u) := by group
      rw [hprod]
      exact H.mul_mem hhH (hker_le hmem_ker)
    have hE_open : IsOpen (Units.val '' (H : Set (PadicInt 2)ˣ)) := by
      rw [Metric.isOpen_iff]
      rintro _ ⟨u₀, hu₀, rfl⟩
      refine ⟨(4 : ℝ)⁻¹, by norm_num, ?_⟩
      intro y hy
      rw [Metric.mem_ball, dist_eq_norm] at hy
      have hdvd8 : (2 : PadicInt 2) ^ 3 ∣ y - u₀.val := padicInt2_eight_dvd_of_norm_lt _ hy
      have hfy : f8 y = f8 u₀.val := by
        have h0 : f8 (y - u₀.val) = 0 :=
          (padicInt2_dvd_pow_iff_toZModPow_eq_zero 3 (y - u₀.val)).mp hdvd8
        exact sub_eq_zero.mp (by rw [← map_sub, h0])
      have hy_unit : IsUnit y := by
        apply padicInt2_unit_of_zmod8_unit
        change IsUnit (f8 y)
        rw [hfy]
        exact (π8 u₀).isUnit
      rcases hy_unit with ⟨u, rfl⟩
      refine ⟨u, ?_, rfl⟩
      change u ∈ H
      rw [hH_comap, Subgroup.mem_comap]
      refine ⟨u₀, hu₀, Units.ext ?_⟩
      exact hfy.symm
    have hH_open : IsOpen (H : Set (PadicInt 2)ˣ) := by
      have hpre : (H : Set (PadicInt 2)ˣ) =
          Units.val ⁻¹' (Units.val '' (H : Set (PadicInt 2)ˣ)) :=
        (Set.preimage_image_eq _ (fun _ _ h => Units.ext h)).symm
      rw [hpre]
      exact hE_open.preimage Units.continuous_val
    obtain ⟨ν8, hν8_eq⟩ : ∃ ν8 : ZMod 8, f8 (localOrderNormCoeff 2 D) = ν8 := ⟨_, rfl⟩
    have hS8_mem : ∀ w : (ZMod 8)ˣ, w ∈ S8 ↔ ∃ x y : ZMod 8, x ^ 2 + ν8 * y ^ 2 = w.val := by
      intro w
      constructor
      · rintro ⟨u, ⟨α, rfl⟩, rfl⟩
        refine ⟨f8 α.val.re, f8 α.val.im, ?_⟩
        change (f8 α.val.re) ^ 2 + ν8 * (f8 α.val.im) ^ 2 =
          f8 (ramifiedNormMonoidHom 2 D hD α.val)
        simp [ramifiedNormMonoidHom, hν8_eq]
      · rintro ⟨x, y, hxy⟩
        let a : PadicInt 2 := (x.val : PadicInt 2)
        let b : PadicInt 2 := (y.val : PadicInt 2)
        have hfa : f8 a = x := by
          change (PadicInt.toZModPow 3 : PadicInt 2 →+* ZMod 8) (x.val : PadicInt 2) = x
          rw [map_natCast, ZMod.natCast_zmod_val]
        have hfb : f8 b = y := by
          change (PadicInt.toZModPow 3 : PadicInt 2 →+* ZMod 8) (y.val : PadicInt 2) = y
          rw [map_natCast, ZMod.natCast_zmod_val]
        let α₀ : localMaxOrder 2 D := ⟨a, b⟩
        have hfm : f8 (ramifiedNormMonoidHom 2 D hD α₀) = w.val := by
          simp only [ramifiedNormMonoidHom, MonoidHom.coe_mk, OneHom.coe_mk, α₀,
            map_add, map_mul, map_pow, hfa, hfb, hν8_eq]
          exact hxy
        have hm_unit : IsUnit (ramifiedNormMonoidHom 2 D hD α₀) := by
          apply padicInt2_unit_of_zmod8_unit
          change IsUnit (f8 (ramifiedNormMonoidHom 2 D hD α₀))
          rw [hfm]
          exact w.isUnit
        have hα₀_unit : IsUnit α₀ := by
          rw [localMaxOrder_isUnit_iff_norm_eq_one 2 D hD, ← ramifiedNormMonoidHom_coe 2 D hD,
            ← PadicInt.norm_def]
          exact PadicInt.isUnit_iff.mp hm_unit
        rcases hα₀_unit with ⟨α, hα⟩
        refine ⟨Units.map (ramifiedNormMonoidHom 2 D hD) α, ⟨α, rfl⟩, Units.ext ?_⟩
        change f8 (ramifiedNormMonoidHom 2 D hD α.val) = w.val
        rw [hα, hfm]
    have hν8_cases : ν8 = 1 ∨ ν8 = 5 ∨ ν8 = 2 ∨ ν8 = 6 := by
      unfold IsLocalQuadRamified at hD
      simp only [↓reduceIte] at hD
      have hnot3 : ¬ ∃ k : PadicInt 2, D = 3 + 4 * k := padic2_not_three_add_four_mul D hD
      have h4 : ∃ k : PadicInt 2, D = 4 * k := by
        rcases hD with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨1 + 4 * k, by ring⟩
        · exact ⟨2 + 4 * k, by ring⟩
      have hν : 4 * localOrderNormCoeff 2 D = D := by
        unfold localOrderNormCoeff
        simp only [↓reduceIte, dif_neg hnot3, dif_pos h4]
        exact (Classical.choose_spec h4).symm
      rcases hD with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hν_eq : localOrderNormCoeff 2 D = 1 + 4 * k := by
          apply mul_left_cancel₀ (show (4 : PadicInt 2) ≠ 0 by norm_num)
          rw [hν, hk]; ring
        have hfν : ν8 = 1 + 4 * f8 k := by
          rw [← hν8_eq, hν_eq, map_add, map_one, map_mul, map_ofNat]
        rcases zmod8_one_add_four_mul (f8 k) with h1 | h5
        · exact Or.inl (hfν.trans h1)
        · exact Or.inr (Or.inl (hfν.trans h5))
      · have hν_eq : localOrderNormCoeff 2 D = 2 + 4 * k := by
          apply mul_left_cancel₀ (show (4 : PadicInt 2) ≠ 0 by norm_num)
          rw [hν, hk]; ring
        have hfν : ν8 = 2 + 4 * f8 k := by
          rw [← hν8_eq, hν_eq, map_add, map_ofNat, map_mul, map_ofNat]
        rcases zmod8_two_add_four_mul (f8 k) with h2 | h6
        · exact Or.inr (Or.inr (Or.inl (hfν.trans h2)))
        · exact Or.inr (Or.inr (Or.inr (hfν.trans h6)))
    have hcard_S8 : Nat.card S8 = 2 := by
      rw [Nat.card_congr (Equiv.subtypeEquivRight hS8_mem)]
      rcases hν8_cases with rfl | rfl | rfl | rfl
      · rw [Nat.card_eq_fintype_card]; exact zmod8_norm_card_1
      · rw [Nat.card_eq_fintype_card]; exact zmod8_norm_card_5
      · rw [Nat.card_eq_fintype_card]; exact zmod8_norm_card_2
      · rw [Nat.card_eq_fintype_card]; exact zmod8_norm_card_6
    have hindex_S8 : S8.index = 2 := by
      have hmul := Subgroup.index_mul_card S8
      rw [hcard_S8, Nat.card_eq_fintype_card, zmod8_units_card] at hmul
      omega
    have hindex_H : H.index = 2 := by
      rw [hH_comap, Subgroup.index_comap_of_surjective S8 hπ8_surj, hindex_S8]
    exact ⟨hE_open, hH_open, hindex_H⟩
  · let fp : PadicInt p →+* ZMod p := PadicInt.toZMod
    let πp : (PadicInt p)ˣ →* (ZMod p)ˣ := Units.map (fp : PadicInt p →* ZMod p)
    have hπp_surj : Function.Surjective πp := by
      intro w
      let a : PadicInt p := (w.val.val : PadicInt p)
      have hfa : fp a = w.val := by
        change PadicInt.toZMod (w.val.val : PadicInt p) = w.val
        rw [map_natCast, ZMod.natCast_zmod_val]
      have ha_unit : IsUnit a := by
        apply padicInt_unit_of_zmod_unit
        change IsUnit (fp a)
        rw [hfa]
        exact w.isUnit
      rcases ha_unit with ⟨u, hu⟩
      refine ⟨u, Units.ext ?_⟩
      change fp u.val = w.val
      rw [hu, hfa]
    let sqHom : (ZMod p)ˣ →* (ZMod p)ˣ :=
      { toFun := fun w => w ^ 2
        map_one' := one_pow 2
        map_mul' := fun a b => mul_pow a b 2 }
    let Sp : Subgroup (ZMod p)ˣ := sqHom.range
    have hfp_ν : fp (localOrderNormCoeff p D) = 0 := by
      have hD_odd : (p : PadicInt p) ∣ D ∧ ¬ ((p : PadicInt p) ^ 2 ∣ D) := by
        unfold IsLocalQuadRamified at hD
        simpa [hp] using hD
      have hν_eq : localOrderNormCoeff p D = D := by
        unfold localOrderNormCoeff
        simp [hp]
      rw [hν_eq]
      exact (padicInt_dvd_iff_toZMod_eq_zero p D).mp hD_odd.1
    have hH_comap : H = Sp.comap πp := by
      ext u
      constructor
      · rintro ⟨α, rfl⟩
        rw [Subgroup.mem_comap]
        have hfu : fp (ramifiedNormMonoidHom p D hD α.val) = (fp α.val.re) ^ 2 := by
          simp [ramifiedNormMonoidHom, hfp_ν]
        have hre_unit : IsUnit (fp α.val.re) := by
          have hsq_unit : IsUnit ((fp α.val.re) ^ 2) := by
            rw [← hfu]
            exact (πp (Units.map (ramifiedNormMonoidHom p D hD) α)).isUnit
          rw [sq] at hsq_unit
          exact isUnit_of_mul_isUnit_left hsq_unit
        rcases hre_unit with ⟨x_u, hx_u⟩
        refine ⟨x_u, Units.ext ?_⟩
        change x_u.val ^ 2 = fp (ramifiedNormMonoidHom p D hD α.val)
        rw [hx_u, hfu]
      · intro hu
        rw [Subgroup.mem_comap] at hu
        rcases hu with ⟨x_u, hx_u⟩
        obtain ⟨v, hv⟩ := hπp_surj x_u
        let w : (PadicInt p)ˣ := (v ^ 2)⁻¹ * u
        have hfw : fp w.val = 1 := by
          have hw_map : πp w = 1 := by
            simp only [w, map_mul, map_inv, map_pow, hv]
            change (sqHom x_u)⁻¹ * πp u = 1
            rw [hx_u, inv_mul_cancel]
          exact congrArg Units.val hw_map
        have hdvd_p : (p : PadicInt p) ∣ w.val - 1 := by
          rw [padicInt_dvd_iff_toZMod_eq_zero]
          change fp (w.val - 1) = 0
          rw [map_sub, map_one, hfw, sub_self]
        rcases hdvd_p with ⟨k, hk⟩
        have hw_eq : w.val = 1 + (p : PadicInt p) * k := by linear_combination hk
        obtain ⟨t, ht⟩ := (padicInt_one_add_pow_three_isSquare p).2.1 hp w.val ⟨k, hw_eq⟩
        let r : (PadicInt p)ˣ := v * t
        have hr_sq : r.val ^ 2 = u.val := by
          have hw_val : w.val = ((v ^ 2)⁻¹).val * u.val := rfl
          have hv_inv : v.val ^ 2 * ((v ^ 2)⁻¹).val = 1 := Units.mul_inv (v ^ 2)
          calc r.val ^ 2 = v.val ^ 2 * t.val ^ 2 := by simp [r]; ring
            _ = v.val ^ 2 * (((v ^ 2)⁻¹).val * u.val) := by rw [ht, hw_val]
            _ = (v.val ^ 2 * ((v ^ 2)⁻¹).val) * u.val := by ring
            _ = u.val := by rw [hv_inv, one_mul]
        let α₀ : localMaxOrder p D := ⟨r.val, 0⟩
        have hnorm_α₀ : ramifiedNormMonoidHom p D hD α₀ = u.val := by
          simp [ramifiedNormMonoidHom, α₀, hr_sq]
        have hunit_α₀ : IsUnit α₀ := by
          rw [localMaxOrder_isUnit_iff_norm_eq_one p D hD, ← ramifiedNormMonoidHom_coe p D hD,
            ← PadicInt.norm_def, hnorm_α₀]
          exact PadicInt.isUnit_iff.mp u.isUnit
        rcases hunit_α₀ with ⟨α, hα⟩
        refine ⟨α, Units.ext ?_⟩
        change ramifiedNormMonoidHom p D hD α.val = u.val
        rw [hα, hnorm_α₀]
    have hE_open : IsOpen (Units.val '' (H : Set (PadicInt p)ˣ)) := by
      rw [Metric.isOpen_iff]
      rintro _ ⟨u₀, hu₀, rfl⟩
      refine ⟨1, zero_lt_one, ?_⟩
      intro y hy
      rw [Metric.mem_ball, dist_eq_norm] at hy
      have hdvd_p : (p : PadicInt p) ∣ y - u₀.val :=
        (PadicInt.norm_lt_one_iff_dvd (y - u₀.val)).mp hy
      have hfy : fp y = fp u₀.val := by
        have h0 : fp (y - u₀.val) = 0 :=
          (padicInt_dvd_iff_toZMod_eq_zero p (y - u₀.val)).mp hdvd_p
        exact sub_eq_zero.mp (by rw [← map_sub, h0])
      have hy_unit : IsUnit y := by
        apply padicInt_unit_of_zmod_unit
        change IsUnit (fp y)
        rw [hfy]
        exact (πp u₀).isUnit
      rcases hy_unit with ⟨u, rfl⟩
      refine ⟨u, ?_, rfl⟩
      change u ∈ H
      rw [hH_comap, Subgroup.mem_comap]
      have hu₀' : u₀ ∈ H := hu₀
      rw [hH_comap, Subgroup.mem_comap] at hu₀'
      have hπ_eq : πp u = πp u₀ := Units.ext hfy
      rw [hπ_eq]
      exact hu₀'
    have hH_open : IsOpen (H : Set (PadicInt p)ˣ) := by
      have hpre : (H : Set (PadicInt p)ˣ) =
          Units.val ⁻¹' (Units.val '' (H : Set (PadicInt p)ˣ)) :=
        (Set.preimage_image_eq _ (fun _ _ h => Units.ext h)).symm
      rw [hpre]
      exact hE_open.preimage Units.continuous_val
    let negOne : (ZMod p)ˣ := ⟨-1, -1, by ring, by ring⟩
    have h1_ne_neg1 : (1 : (ZMod p)ˣ) ≠ negOne := by
      intro heq
      have hval : (1 : ZMod p) = -1 := congrArg Units.val heq
      have h2 : ((2 : ℕ) : ZMod p) = 0 := by
        calc ((2 : ℕ) : ZMod p) = 1 + 1 := by rw [Nat.cast_ofNat, ← one_add_one_eq_two]
          _ = -1 + 1 := by rw [← hval]
          _ = 0 := by ring
      have hdvd2 : p ∣ 2 := (CharP.cast_eq_zero_iff (ZMod p) p 2).mp h2
      have hp_le : p ≤ 2 := Nat.le_of_dvd (by omega) hdvd2
      have hp_ge : 2 ≤ p := (Fact.out : p.Prime).two_le
      omega
    have hker_card : Nat.card sqHom.ker = 2 := by
      let f_ker : Bool → sqHom.ker := fun b =>
        if b then ⟨1, sqHom.map_one⟩
        else ⟨negOne, Units.ext (by simp [sqHom, negOne])⟩
      have hf_bij : Function.Bijective f_ker := by
        refine ⟨?_, ?_⟩
        · intro b₁ b₂ hb
          have hval := congrArg (fun x : sqHom.ker => (x : (ZMod p)ˣ)) hb
          cases b₁ <;> cases b₂
          · rfl
          · exfalso
            exact h1_ne_neg1 (by simpa [f_ker] using hval.symm)
          · exfalso
            exact h1_ne_neg1 (by simpa [f_ker] using hval)
          · rfl
        · rintro ⟨w, hw⟩
          have hw_val : w.val ^ 2 = (1 : ZMod p) := congrArg Units.val hw
          rcases sq_eq_one_iff.mp hw_val with hw1 | hwm1
          · exact ⟨true, Subtype.ext (Units.ext hw1.symm)⟩
          · exact ⟨false, Subtype.ext (Units.ext hwm1.symm)⟩
      rw [Nat.card_congr (Equiv.ofBijective f_ker hf_bij).symm]
      simp
    have hindex_Sp : Sp.index = 2 := by
      have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
      have : Finite Sp := inferInstance
      have hker_idx : sqHom.ker.index = Nat.card Sp :=
        Nat.card_congr (QuotientGroup.quotientKerEquivRange sqHom).toEquiv
      have hmul1 := Subgroup.index_mul_card Sp
      have hmul2 := Subgroup.index_mul_card sqHom.ker
      rw [hker_idx, hker_card] at hmul2
      have hSp_pos : 0 < Nat.card Sp := Nat.card_pos
      have heq_mul : Sp.index * Nat.card Sp = 2 * Nat.card Sp := by
        calc Sp.index * Nat.card Sp = Nat.card (ZMod p)ˣ := hmul1
          _ = Nat.card Sp * 2 := hmul2.symm
          _ = 2 * Nat.card Sp := mul_comm _ _
      exact Nat.eq_of_mul_eq_mul_right hSp_pos heq_mul
    have hindex_H : H.index = 2 := by
      rw [hH_comap, Subgroup.index_comap_of_surjective Sp hπp_surj, hindex_Sp]
    exact ⟨hE_open, hH_open, hindex_H⟩

theorem ramified_norm_index_two (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (hD : IsLocalQuadRamified p D) :
    ((∀ x y : Padic p,
        localQuadNorm
          (algebraMap (Padic p) (localQuadAlg p D) x +
            algebraMap (Padic p) (localQuadAlg p D) y * localOmega p D) =
          x ^ 2 + (if p = 2 then (D : Padic p) / 4 else (D : Padic p)) * y ^ 2) ∧
      (∀ x y : Padic p, (x, y) ≠ (0, 0) →
        x ^ 2 + (if p = 2 then (D : Padic p) / 4 else (D : Padic p)) * y ^ 2 ≠ 0) ∧
      localMaxOrderSet p D = {ξ : localQuadAlg p D | ‖localQuadNorm ξ‖ ≤ 1}) ∧
    (∃ ϖ : localMaxOrder p D,
      ‖localQuadNorm (localOrderToAlg p D ϖ)‖ = (p : ℝ)⁻¹ ∧
      ∀ m : ℕ,
        {ξ : localMaxOrder p D |
          ‖localQuadNorm (localOrderToAlg p D ξ)‖ = ((p : ℝ) ^ m)⁻¹} =
          Set.range (fun u : (localMaxOrder p D)ˣ => ϖ ^ m * u.val) ∧
        localOrderMeas p D
          {ξ : localMaxOrder p D |
            ‖localQuadNorm (localOrderToAlg p D ξ)‖ = ((p : ℝ) ^ m)⁻¹} =
          ((p : ENNReal) ^ m)⁻¹ * (1 - (p : ENNReal)⁻¹)) ∧
    ((Set.range (fun ξ : (localQuadAlg p D)ˣ => localQuadNorm ξ.val) ∩
        Set.range (fun u : (PadicInt p)ˣ => (u.val : Padic p)) =
      Set.range (fun α : (localMaxOrder p D)ˣ =>
        localQuadNorm (localOrderToAlg p D α.val))) ∧
      ∃ H : Subgroup (PadicInt p)ˣ,
        (H : Set (PadicInt p)ˣ) =
          {u : (PadicInt p)ˣ |
            ∃ α : (localMaxOrder p D)ˣ,
              localQuadNorm (localOrderToAlg p D α.val) = (u.val : Padic p)} ∧
        IsOpen (H : Set (PadicInt p)ˣ) ∧
        H.index = 2 ∧
        padicMeas p ((Units.val : (PadicInt p)ˣ → PadicInt p) '' (H : Set (PadicInt p)ˣ)) =
          (2 : ENNReal)⁻¹ * (1 - (p : ENNReal)⁻¹)) := by
  have hp_prime : p.Prime := Fact.out
  have hp_gt_one : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp_prime.one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hD_mem : D ∈ localFundDisc p := ramified_mem_localFundDisc p D hD
  have hinj : Function.Injective (localOrderToAlg p D) := (localOrder_mem_iff p D hD_mem).1.1
  obtain ⟨φ, hφ⟩ := (localOrder_mem_iff p D hD_mem).1.2.1
  have hdEff_eq : (localOrderNormCoeff p D : Padic p) =
      if p = 2 then (D : Padic p) / 4 else (D : Padic p) :=
    (ramified_normCoeff_cases p D hD).1
  have hpart1_norm : ∀ x y : Padic p,
      localQuadNorm
        (algebraMap (Padic p) (localQuadAlg p D) x +
          algebraMap (Padic p) (localQuadAlg p D) y * localOmega p D) =
        x ^ 2 + (if p = 2 then (D : Padic p) / 4 else (D : Padic p)) * y ^ 2 :=
    ramified_norm_formula p D hD
  have hpart1_ne : ∀ x y : Padic p, (x, y) ≠ (0, 0) →
      x ^ 2 + (if p = 2 then (D : Padic p) / 4 else (D : Padic p)) * y ^ 2 ≠ 0 := by
    intro x y hne
    have hxy : x ≠ 0 ∨ y ≠ 0 := by
      by_cases hx : x = 0
      · right
        intro hy
        exact hne (Prod.ext hx hy)
      · exact Or.inl hx
    rw [← hdEff_eq]
    exact (ramified_quad_form_props p D hD x y).1 hxy
  have hpart1_order : localMaxOrderSet p D = {ξ : localQuadAlg p D | ‖localQuadNorm ξ‖ ≤ 1} := by
    ext ξ
    constructor
    · rintro ⟨z, rfl⟩
      rw [Set.mem_ofPred_eq, ← ramifiedNormMonoidHom_coe p D hD z, ← PadicInt.norm_def]
      exact PadicInt.norm_le_one _
    · intro hξ
      rw [Set.mem_ofPred_eq] at hξ
      let x : Padic p := ξ.re
      let y : Padic p := if p = 2 then 2 * ξ.im else ξ.im
      have hξ_eq : algebraMap (Padic p) (localQuadAlg p D) x +
          algebraMap (Padic p) (localQuadAlg p D) y * localOmega p D = ξ :=
        ramified_basis_eq p D hD ξ
      rw [← hξ_eq, hpart1_norm, ← hdEff_eq, (ramified_quad_form_props p D hD x y).2] at hξ
      refine ⟨⟨⟨x, hξ.1⟩, ⟨y, hξ.2⟩⟩, ?_⟩
      simpa [localOrderToAlg] using hξ_eq
  refine ⟨⟨hpart1_norm, hpart1_ne, hpart1_order⟩, ?_, ?_⟩
  · obtain ⟨ϖ, hϖ⟩ := exists_ramified_uniformizer p D hD
    refine ⟨ϖ, hϖ, ?_⟩
    let B : ℕ → Set (localMaxOrder p D) := fun k =>
      Set.range (fun α : localMaxOrder p D => ϖ ^ k * α)
    have hB_char : ∀ k : ℕ,
        B k = {ξ : localMaxOrder p D |
          ‖localQuadNorm (localOrderToAlg p D ξ)‖ ≤ ((p : ℝ) ^ k)⁻¹} := by
      intro k
      ext ξ
      constructor
      · rintro ⟨α, rfl⟩
        rw [Set.mem_ofPred_eq, ← hφ, map_mul, map_pow, hφ, hφ, localQuadNorm_mul,
          localQuadNorm_pow, norm_mul, norm_pow, hϖ, inv_pow]
        have hα_le : ‖localQuadNorm (localOrderToAlg p D α)‖ ≤ 1 := by
          rw [← ramifiedNormMonoidHom_coe p D hD α, ← PadicInt.norm_def]
          exact PadicInt.norm_le_one _
        exact mul_le_of_le_one_right (inv_nonneg.mpr (pow_nonneg hp_pos.le k)) hα_le
      · intro hξ
        rw [Set.mem_ofPred_eq] at hξ
        let zϖ := localOrderToAlg p D ϖ
        have hzϖ_norm : ‖localQuadNorm zϖ‖ = (p : ℝ)⁻¹ := hϖ
        have hzϖ_ne : localQuadNorm zϖ ≠ 0 := by
          intro h0
          rw [h0, norm_zero] at hzϖ_norm
          exact (inv_ne_zero hp_pos.ne') hzϖ_norm.symm
        obtain ⟨wϖ, hzϖw, _, hnw⟩ := localQuadAlg_mul_conj_inv p D zϖ hzϖ_ne
        let η : localQuadAlg p D := wϖ ^ k * localOrderToAlg p D ξ
        have hη_norm : ‖localQuadNorm η‖ ≤ 1 := by
          simp only [η, localQuadNorm_mul, localQuadNorm_pow, hnw, norm_mul, norm_pow,
            norm_inv, hzϖ_norm, inv_inv]
          calc (p : ℝ) ^ k * ‖localQuadNorm (localOrderToAlg p D ξ)‖
              ≤ (p : ℝ) ^ k * ((p : ℝ) ^ k)⁻¹ := by gcongr
            _ = 1 := mul_inv_cancel₀ (pow_ne_zero k hp_pos.ne')
        have hη_mem : η ∈ localMaxOrderSet p D := by
          rw [hpart1_order]
          exact hη_norm
        rcases hη_mem with ⟨α, hα⟩
        refine ⟨α, hinj ?_⟩
        rw [← hφ, map_mul, map_pow, hφ, hφ, hα]
        have hcancel : ∀ n : ℕ, ∀ t : localQuadAlg p D, zϖ ^ n * (wϖ ^ n * t) = t := by
          intro n
          induction n with
          | zero => simp
          | succ n ih =>
            intro t
            calc zϖ ^ (n + 1) * (wϖ ^ (n + 1) * t)
                = zϖ ^ n * (zϖ * wϖ * (wϖ ^ n * t)) := by
                  rw [pow_succ, pow_succ']
                  simp only [mul_assoc]
              _ = zϖ ^ n * (wϖ ^ n * t) := by rw [hzϖw, one_mul]
              _ = t := ih t
        exact hcancel k (localOrderToAlg p D ξ)
    have hB_meas : ∀ k : ℕ,
        MeasurableSet ((localOrderEquiv p D) ⁻¹' (B k)) ∧
          padicMeasPi p 2 ((localOrderEquiv p D) ⁻¹' (B k)) = ((p : ENNReal) ^ k)⁻¹ := by
      intro k
      let A := ramifiedMulMatrix p D (ϖ ^ k)
      have hpre_eq : (localOrderEquiv p D) ⁻¹' (B k) = A.mulVec '' Set.univ := by
        ext v
        simp only [B, Set.mem_preimage, Set.mem_range, Set.image_univ]
        constructor
        · rintro ⟨α, hα⟩
          refine ⟨(localOrderEquiv p D).symm α, ?_⟩
          apply (localOrderEquiv p D).injective
          rw [localOrderEquiv_ramifiedMulMatrix p D hD (ϖ ^ k), LinearEquiv.apply_symm_apply, hα]
        · rintro ⟨w, rfl⟩
          exact ⟨localOrderEquiv p D w, (localOrderEquiv_ramifiedMulMatrix p D hD (ϖ ^ k) w).symm⟩
      have hdet_norm : ‖A.det‖ = ((p : ℝ) ^ k)⁻¹ := by
        rw [det_ramifiedMulMatrix p D hD (ϖ ^ k), map_pow, norm_pow, PadicInt.norm_def,
          ramifiedNormMonoidHom_coe p D hD ϖ, hϖ, inv_pow]
      have hdet_ne : A.det ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hdet_norm
        exact (inv_ne_zero (pow_ne_zero k hp_pos.ne')) hdet_norm.symm
      obtain ⟨hm, hmu⟩ :=
        (padicMeas_linear_image p 2 (by omega)).2.1 A hdet_ne Set.univ MeasurableSet.univ
      rw [hpre_eq, hmu, MeasureTheory.measure_univ, mul_one, hdet_norm,
        ENNReal.ofReal_inv_of_pos (pow_pos hp_pos k), ENNReal.ofReal_pow hp_pos.le,
        ENNReal.ofReal_natCast]
      exact ⟨hm, rfl⟩
    intro m
    let Sm : Set (localMaxOrder p D) :=
      {ξ : localMaxOrder p D | ‖localQuadNorm (localOrderToAlg p D ξ)‖ = ((p : ℝ) ^ m)⁻¹}
    have hSm_range : Sm = Set.range (fun u : (localMaxOrder p D)ˣ => ϖ ^ m * u.val) := by
      ext ξ
      constructor
      · intro hξ
        have hξ_Bm : ξ ∈ B m := by
          rw [hB_char m]
          exact le_of_eq hξ
        rcases hξ_Bm with ⟨α, rfl⟩
        have hξ_norm : ((p : ℝ) ^ m)⁻¹ * ‖localQuadNorm (localOrderToAlg p D α)‖ =
            ((p : ℝ) ^ m)⁻¹ := by
          have h1 : ‖localQuadNorm (localOrderToAlg p D (ϖ ^ m * α))‖ = ((p : ℝ) ^ m)⁻¹ := hξ
          rw [← hφ, map_mul, map_pow, hφ, hφ, localQuadNorm_mul, localQuadNorm_pow,
            norm_mul, norm_pow, hϖ, inv_pow] at h1
          exact h1
        have hα_norm : ‖localQuadNorm (localOrderToAlg p D α)‖ = 1 := by
          apply mul_left_cancel₀ (inv_ne_zero (pow_ne_zero m hp_pos.ne'))
          rw [hξ_norm, mul_one]
        rcases (localMaxOrder_isUnit_iff_norm_eq_one p D hD α).mpr hα_norm with ⟨u, rfl⟩
        exact ⟨u, rfl⟩
      · rintro ⟨u, rfl⟩
        have hu_norm : ‖localQuadNorm (localOrderToAlg p D u.val)‖ = 1 :=
          (localMaxOrder_isUnit_iff_norm_eq_one p D hD u.val).mp u.isUnit
        change ‖localQuadNorm (localOrderToAlg p D (ϖ ^ m * u.val))‖ = ((p : ℝ) ^ m)⁻¹
        rw [← hφ, map_mul, map_pow, hφ, hφ, localQuadNorm_mul, localQuadNorm_pow,
          norm_mul, norm_pow, hϖ, inv_pow, hu_norm, mul_one]
    have hSm_diff : Sm = B m \ B (m + 1) := by
      ext ξ
      constructor
      · intro hξ
        refine ⟨?_, ?_⟩
        · rw [hB_char m]; exact le_of_eq hξ
        · rw [hB_char (m + 1), Set.mem_ofPred_eq, hξ]
          apply not_le_of_gt
          exact inv_strictAnti₀ (pow_pos hp_pos m)
            (pow_lt_pow_right₀ hp_gt_one (Nat.lt_succ_self m))
      · rintro ⟨hBm, hnBm1⟩
        rcases hBm with ⟨α, rfl⟩
        by_contra hne
        have hα_ne1 : ‖localQuadNorm (localOrderToAlg p D α)‖ ≠ 1 := by
          intro h1
          apply hne
          change ‖localQuadNorm (localOrderToAlg p D (ϖ ^ m * α))‖ = ((p : ℝ) ^ m)⁻¹
          rw [← hφ, map_mul, map_pow, hφ, hφ, localQuadNorm_mul, localQuadNorm_pow,
            norm_mul, norm_pow, hϖ, inv_pow, h1, mul_one]
        rw [← ramifiedNormMonoidHom_coe p D hD α, ← PadicInt.norm_def] at hα_ne1
        have hdvd_p : (p : PadicInt p) ∣ ramifiedNormMonoidHom p D hD α := by
          by_contra hndvd
          exact hα_ne1 ((padicInt_norm_eq_one_iff_not_dvd p _).mpr hndvd)
        rcases hdvd_p with ⟨d, hd⟩
        have hα_le : ‖localQuadNorm (localOrderToAlg p D α)‖ ≤ (p : ℝ)⁻¹ := by
          rw [← ramifiedNormMonoidHom_coe p D hD α, ← PadicInt.norm_def, hd, norm_mul,
            PadicInt.norm_p]
          exact mul_le_of_le_one_right (inv_nonneg.mpr hp_pos.le) (PadicInt.norm_le_one d)
        apply hnBm1
        rw [hB_char (m + 1), Set.mem_ofPred_eq, ← hφ, map_mul, map_pow, hφ, hφ,
          localQuadNorm_mul, localQuadNorm_pow, norm_mul, norm_pow, hϖ, inv_pow,
          pow_succ, mul_inv]
        exact mul_le_mul_of_nonneg_left hα_le (inv_nonneg.mpr (pow_nonneg hp_pos.le m))
    have hBm_sub : B (m + 1) ⊆ B m := by
      intro ξ hξ
      rw [hB_char (m + 1)] at hξ
      rw [hB_char m]
      exact le_trans hξ (inv_anti₀ (pow_pos hp_pos m)
        (pow_le_pow_right₀ hp_gt_one.le (Nat.le_succ m)))
    refine ⟨hSm_range, ?_⟩
    change localOrderMeas p D Sm = ((p : ENNReal) ^ m)⁻¹ * (1 - (p : ENNReal)⁻¹)
    obtain ⟨hmeas_m, hmu_m⟩ := hB_meas m
    obtain ⟨hmeas_m1, hmu_m1⟩ := hB_meas (m + 1)
    have hpre_Sm : (localOrderEquiv p D) ⁻¹' Sm =
        (localOrderEquiv p D) ⁻¹' (B m) \ (localOrderEquiv p D) ⁻¹' (B (m + 1)) := by
      rw [hSm_diff]; rfl
    have hmeas_Sm : MeasurableSet ((localOrderEquiv p D) ⁻¹' Sm) := by
      rw [hpre_Sm]
      exact hmeas_m.diff hmeas_m1
    rw [localOrderMeas_apply_preimage p D Sm hmeas_Sm, hpre_Sm]
    have hsub_pre : (localOrderEquiv p D) ⁻¹' (B (m + 1)) ⊆
        (localOrderEquiv p D) ⁻¹' (B m) := Set.preimage_mono hBm_sub
    have hunion_eq :
        ((localOrderEquiv p D) ⁻¹' (B m) \ (localOrderEquiv p D) ⁻¹' (B (m + 1))) ∪
          (localOrderEquiv p D) ⁻¹' (B (m + 1)) =
        (localOrderEquiv p D) ⁻¹' (B m) :=
      Set.sdiff_union_of_subset hsub_pre
    have hadd_mu :
        padicMeasPi p 2
            ((localOrderEquiv p D) ⁻¹' (B m) \ (localOrderEquiv p D) ⁻¹' (B (m + 1))) +
          padicMeasPi p 2 ((localOrderEquiv p D) ⁻¹' (B (m + 1))) =
        padicMeasPi p 2 ((localOrderEquiv p D) ⁻¹' (B m)) := by
      rw [← MeasureTheory.measure_union disjoint_sdiff_self_left hmeas_m1, hunion_eq]
    have hp_enn_ne0 : (p : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
    have hp_enn_netop : (p : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top p
    have hb_le1 : (p : ENNReal)⁻¹ ≤ 1 :=
      ENNReal.inv_le_one.mpr (Nat.one_le_cast.mpr hp_prime.pos)
    have hm1_eq : ((p : ENNReal) ^ (m + 1))⁻¹ =
        ((p : ENNReal) ^ m)⁻¹ * (p : ENNReal)⁻¹ := by
      rw [pow_succ, ENNReal.mul_inv (Or.inl (pow_ne_zero m hp_enn_ne0)) (Or.inl ?_)]
      exact ENNReal.pow_ne_top hp_enn_netop
    have hm1_netop : ((p : ENNReal) ^ (m + 1))⁻¹ ≠ ⊤ :=
      ENNReal.inv_ne_top.mpr (pow_ne_zero (m + 1) hp_enn_ne0)
    have hprod_netop : ((p : ENNReal) ^ m)⁻¹ * (p : ENNReal)⁻¹ ≠ ⊤ := by
      rw [← hm1_eq]; exact hm1_netop
    rw [hmu_m, hmu_m1] at hadd_mu
    have hdiff_val :
        padicMeasPi p 2
          ((localOrderEquiv p D) ⁻¹' (B m) \ (localOrderEquiv p D) ⁻¹' (B (m + 1))) =
        ((p : ENNReal) ^ m)⁻¹ - ((p : ENNReal) ^ (m + 1))⁻¹ := by
      rw [← hadd_mu, ENNReal.add_sub_cancel_right hm1_netop]
    have hcalc : ((p : ENNReal) ^ m)⁻¹ - ((p : ENNReal) ^ m)⁻¹ * (p : ENNReal)⁻¹ =
        ((p : ENNReal) ^ m)⁻¹ * (1 - (p : ENNReal)⁻¹) := by
      calc ((p : ENNReal) ^ m)⁻¹ - ((p : ENNReal) ^ m)⁻¹ * (p : ENNReal)⁻¹
          = (((p : ENNReal) ^ m)⁻¹ * (1 - (p : ENNReal)⁻¹) +
              ((p : ENNReal) ^ m)⁻¹ * (p : ENNReal)⁻¹) -
            ((p : ENNReal) ^ m)⁻¹ * (p : ENNReal)⁻¹ := by
              rw [← mul_add, tsub_add_cancel_of_le hb_le1, mul_one]
        _ = ((p : ENNReal) ^ m)⁻¹ * (1 - (p : ENNReal)⁻¹) :=
              ENNReal.add_sub_cancel_right hprod_netop
    rw [hdiff_val, hm1_eq, hcalc]
  · have hpart3_inter :
        Set.range (fun ξ : (localQuadAlg p D)ˣ => localQuadNorm ξ.val) ∩
          Set.range (fun u : (PadicInt p)ˣ => (u.val : Padic p)) =
        Set.range (fun α : (localMaxOrder p D)ˣ =>
          localQuadNorm (localOrderToAlg p D α.val)) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_range]
      constructor
      · rintro ⟨⟨ξ, rfl⟩, ⟨u, hu⟩⟩
        have hξ_norm1 : ‖localQuadNorm ξ.val‖ = 1 := by
          rw [← hu, ← PadicInt.norm_def]
          exact PadicInt.isUnit_iff.mp u.isUnit
        have hξ_mem : ξ.val ∈ localMaxOrderSet p D := by
          rw [hpart1_order]
          exact le_of_eq hξ_norm1
        rcases hξ_mem with ⟨α₀, hα₀⟩
        have hα₀_unit : IsUnit α₀ := by
          rw [localMaxOrder_isUnit_iff_norm_eq_one p D hD, hα₀]
          exact hξ_norm1
        rcases hα₀_unit with ⟨α, rfl⟩
        exact ⟨α, congrArg localQuadNorm hα₀⟩
      · rintro ⟨α, rfl⟩
        refine ⟨?_, ?_⟩
        · let ξ : (localQuadAlg p D)ˣ := Units.map (φ : localMaxOrder p D →* localQuadAlg p D) α
          exact ⟨ξ, congrArg localQuadNorm (hφ α.val)⟩
        · exact ⟨Units.map (ramifiedNormMonoidHom p D hD) α, ramifiedNormMonoidHom_coe p D hD α.val⟩
    let H : Subgroup (PadicInt p)ˣ := (Units.map (ramifiedNormMonoidHom p D hD)).range
    have hH_carrier : (H : Set (PadicInt p)ˣ) =
        {u : (PadicInt p)ˣ |
          ∃ α : (localMaxOrder p D)ˣ,
            localQuadNorm (localOrderToAlg p D α.val) = (u.val : Padic p)} := by
      ext u
      simp only [H, MonoidHom.coe_range, Set.mem_range, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨α, rfl⟩
        exact ⟨α, (ramifiedNormMonoidHom_coe p D hD α.val).symm⟩
      · rintro ⟨α, hα⟩
        refine ⟨α, Units.ext (Subtype.ext ?_)⟩
        change ((ramifiedNormMonoidHom p D hD α.val : PadicInt p) : Padic p) = (u.val : Padic p)
        exact (ramifiedNormMonoidHom_coe p D hD α.val).trans hα
    obtain ⟨hE_open, hH_open, hH_index⟩ := ramified_units_subgroup_props p D hD
    have hH_index' : H.index = 2 := hH_index
    refine ⟨hpart3_inter, H, hH_carrier, hH_open, hH_index', ?_⟩
    let E : Set (PadicInt p) := (Units.val : (PadicInt p)ˣ → PadicInt p) '' (H : Set (PadicInt p)ˣ)
    have hH_ne_top : H ≠ ⊤ := by
      intro htop
      have h1 : H.index = 1 := by rw [htop, Subgroup.index_top]
      rw [hH_index'] at h1
      omega
    have hex_not_mem : ∃ g : (PadicInt p)ˣ, g ∉ H := by
      by_contra hall
      apply hH_ne_top
      ext u
      simp only [Subgroup.mem_top, iff_true]
      by_contra hu
      exact hall ⟨u, hu⟩
    rcases hex_not_mem with ⟨g, hg_not_H⟩
    have hcoset_cover : ∀ u : (PadicInt p)ˣ, u ∈ H ∨ ∃ h ∈ H, u = g * h := by
      classical
      let Q := (PadicInt p)ˣ ⧸ H
      have hcard_Q : Nat.card Q = 2 := hH_index'
      have : Finite Q := Nat.finite_of_card_ne_zero (by omega)
      let : Fintype Q := Fintype.ofFinite Q
      have hfcard : Fintype.card Q = 2 := by rwa [← Nat.card_eq_fintype_card]
      obtain ⟨eQ⟩ := Fintype.truncEquivFinOfCardEq hfcard
      let q₁ : Q := QuotientGroup.mk 1
      let q₂ : Q := QuotientGroup.mk g
      have hq12 : q₁ ≠ q₂ := by
        intro heq
        rw [QuotientGroup.eq] at heq
        simp only [inv_one, one_mul] at heq
        exact hg_not_H heq
      intro u
      let qu : Q := QuotientGroup.mk u
      have hqu : qu = q₁ ∨ qu = q₂ := by
        by_contra hne
        have hn1 : qu ≠ q₁ := fun h => hne (Or.inl h)
        have hn2 : qu ≠ q₂ := fun h => hne (Or.inr h)
        have hv1 : (eQ qu).val < 2 := (eQ qu).isLt
        have hv2 : (eQ q₁).val < 2 := (eQ q₁).isLt
        have hv3 : (eQ q₂).val < 2 := (eQ q₂).isLt
        have hd1 : (eQ qu).val ≠ (eQ q₁).val := fun h => hn1 (eQ.injective (Fin.ext h))
        have hd2 : (eQ qu).val ≠ (eQ q₂).val := fun h => hn2 (eQ.injective (Fin.ext h))
        have hd3 : (eQ q₁).val ≠ (eQ q₂).val := fun h => hq12 (eQ.injective (Fin.ext h))
        omega
      rcases hqu with h1 | h2
      · left
        rw [QuotientGroup.eq] at h1
        simpa using h1
      · right
        have h2' : q₂ = qu := h2.symm
        rw [QuotientGroup.eq] at h2'
        exact ⟨g⁻¹ * u, h2', by group⟩
    let E' : Set (PadicInt p) := (fun x : PadicInt p => g.val * x) '' E
    have hE'_pre : E' = (fun x : PadicInt p => (g⁻¹).val * x) ⁻¹' E := by
      ext x
      simp only [E', Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hinv : (g⁻¹).val * (g.val * y) = y := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
        rwa [hinv]
      · intro hx
        refine ⟨(g⁻¹).val * x, hx, ?_⟩
        rw [← mul_assoc, Units.mul_inv, one_mul]
    have hE_meas : MeasurableSet E := hE_open.measurableSet
    have hE'_meas : MeasurableSet E' := by
      rw [hE'_pre]
      exact (hE_open.preimage (continuous_const.mul continuous_id)).measurableSet
    have hdisj : Disjoint E E' := by
      rw [Set.disjoint_left]
      rintro _ ⟨h₁, hh₁, rfl⟩ ⟨_, ⟨h₂, hh₂, rfl⟩, heq⟩
      have hu_eq : g * h₂ = h₁ := Units.ext heq
      have hg_mem : g = h₁ * h₂⁻¹ := by rw [← hu_eq]; group
      rw [hg_mem] at hg_not_H
      exact hg_not_H (H.mul_mem hh₁ (H.inv_mem hh₂))
    have hunion_units : E ∪ E' = Set.range (fun u : (PadicInt p)ˣ => (u : PadicInt p)) := by
      ext x
      constructor
      · rintro (⟨h, _, rfl⟩ | ⟨_, ⟨h, _, rfl⟩, rfl⟩)
        · exact ⟨h, rfl⟩
        · exact ⟨g * h, rfl⟩
      · rintro ⟨u, rfl⟩
        rcases hcoset_cover u with huH | ⟨h, hhH, rfl⟩
        · exact Or.inl ⟨u, huH, rfl⟩
        · exact Or.inr ⟨h.val, ⟨h, hhH, rfl⟩, rfl⟩
    have hmu_eq : padicMeas p E' = padicMeas p E := by
      let A₁ : Matrix (Fin 1) (Fin 1) (PadicInt p) := Matrix.of ![![g.val]]
      have hdet1_norm : ‖A₁.det‖ = 1 := by
        rw [Matrix.det_fin_one]
        simp only [A₁, Matrix.of_apply, Matrix.cons_val_zero]
        exact PadicInt.isUnit_iff.mp g.isUnit
      have hdet1_ne : A₁.det ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hdet1_norm
        norm_num at hdet1_norm
      let P_E : Set (Fin 1 → PadicInt p) := Set.univ.pi (fun _ : Fin 1 => E)
      let P_E' : Set (Fin 1 → PadicInt p) := Set.univ.pi (fun _ : Fin 1 => E')
      have hPE_meas : MeasurableSet P_E := MeasurableSet.univ_pi (fun _ => hE_meas)
      have himg_PE : A₁.mulVec '' P_E = P_E' := by
        ext w
        simp only [P_E, P_E', Set.mem_image, Set.mem_univ_pi, Fin.forall_fin_one]
        constructor
        · rintro ⟨v, hv, rfl⟩
          refine ⟨v 0, hv, ?_⟩
          simp [A₁, Matrix.mulVec, dotProduct]
        · rintro ⟨y, hy, hwy⟩
          refine ⟨fun _ => y, hy, funext fun i => ?_⟩
          rw [Fin.eq_zero i]
          simpa [A₁, Matrix.mulVec, dotProduct] using hwy
      obtain ⟨_, hmu_pi⟩ :=
        (padicMeas_linear_image p 1 (le_refl 1)).2.1 A₁ hdet1_ne P_E hPE_meas
      rw [himg_PE, hdet1_norm, ENNReal.ofReal_one, one_mul] at hmu_pi
      have hpi_E : padicMeasPi p 1 P_E = padicMeas p E := by
        simp [padicMeasPi, P_E, MeasureTheory.Measure.pi_pi]
      have hpi_E' : padicMeasPi p 1 P_E' = padicMeas p E' := by
        simp [padicMeasPi, P_E', MeasureTheory.Measure.pi_pi]
      rw [← hpi_E', ← hpi_E, hmu_pi]
    have hmu_units :
        padicMeas p (Set.range (fun u : (PadicInt p)ˣ => (u : PadicInt p))) =
          1 - (p : ENNReal)⁻¹ := by
      have h0 := (padicMeas_linear_image p 1 (le_refl 1)).1.2 0
      simpa using h0
    have htwo_mu : 2 * padicMeas p E = 1 - (p : ENNReal)⁻¹ := by
      calc 2 * padicMeas p E
          = padicMeas p E + padicMeas p E := two_mul _
        _ = padicMeas p E + padicMeas p E' := by rw [hmu_eq]
        _ = padicMeas p (E ∪ E') := (MeasureTheory.measure_union hdisj hE'_meas).symm
        _ = 1 - (p : ENNReal)⁻¹ := by rw [hunion_units, hmu_units]
    calc padicMeas p E
        = ((2 : ENNReal)⁻¹ * 2) * padicMeas p E := by
            rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
      _ = (2 : ENNReal)⁻¹ * (2 * padicMeas p E) := mul_assoc _ _ _
      _ = (2 : ENNReal)⁻¹ * (1 - (p : ENNReal)⁻¹) := by rw [htwo_mu]

end Cl3DhN2Lattice
end
