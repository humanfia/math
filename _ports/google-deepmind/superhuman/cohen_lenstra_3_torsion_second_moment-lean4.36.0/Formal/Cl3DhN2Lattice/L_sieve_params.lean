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
import Formal.Cl3DhN2Lattice.D_psi
import Formal.Cl3DhN2Lattice.D_local_U
import Formal.Cl3DhN2Lattice.D_W_Sfund
import Formal.Cl3DhN2Lattice.D_rescaled
import Formal.Cl3DhN2Lattice.D_sieve
import Formal.Cl3DhN2Lattice.L_psi_props
import Formal.Cl3DhN2Lattice.L_local_struct_2
import Formal.Cl3DhN2Lattice.L_compact_support
import Formal.Cl3DhN2Lattice.D_local_quad
import Formal.Cl3DhN2Lattice.D_mobius_R
import Formal.Cl3DhN2Lattice.D_padic_meas
import Formal.Cl3DhN2Lattice.D_quad_field
import Formal.Cl3DhN2Lattice.D_quad_order

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

theorem sieve_param_bounds (X T D₁ B : ℝ) (hX : X1 ≤ X)
    (hT : T = X ^ (1 / 400 : ℝ)) (hD₁ : D₁ = X ^ (1 / 32 : ℝ))
    (hB : B = 3 * T ^ (3 / 2 : ℝ) * X ^ (1 / 4 : ℝ)) :
    (8 ≤ T ∧ 4 < T ∧
      5 < D₁ ∧
      3 < X ^ (1 / 16 : ℝ) ∧
      4 < 16 * T ^ 2 ∧ 16 * T ^ 2 < (1 / 4 : ℝ) * X ∧
      4096 * X ^ (29 / 200 : ℝ) ≤ X ^ (1 / 6 : ℝ) ∧
      8 * Real.sqrt 2 * X ^ (603 / 400 : ℝ) ≤ X ^ 2) ∧
    (∀ (η : ℝ → ℝ) (s : ℕ) (x : Fin 4 → ℤ),
      (∀ u : ℝ, 0 ≤ η u ∧ η u ≤ 1) →
      (∀ u : ℝ, u ∉ Set.Icc (1 / 4 : ℝ) 2 → η u = 0) →
      1 ≤ s → (s : ℝ) < 2 * T →
      x ∈ Ubase s →
      0 < archWeight X T s η (fun i => (x i : ℝ)) →
      ∃ y z r D u₁ u₂ w₁ w₂ : ℤ,
        (y : ℚ) = syzygyY (fun i => (x i : ℚ)) (s : ℚ) ∧
        (z : ℚ) = syzygyZ (fun i => (x i : ℚ)) (s : ℚ) ∧
        (r : ℚ) = syzygyR (fun i => (x i : ℚ)) (s : ℚ) ∧
        (D : ℚ) = syzygyD (fun i => (x i : ℚ)) (s : ℚ) ∧
        (u₁ : ℚ) = syzygyU1 (fun i => (x i : ℚ)) (s : ℚ) ∧
        (u₂ : ℚ) = syzygyU2 (fun i => (x i : ℚ)) (s : ℚ) ∧
        (w₁ : ℚ) = syzygyW1 (fun i => (x i : ℚ)) (s : ℚ) ∧
        (w₂ : ℚ) = syzygyW2 (fun i => (x i : ℚ)) (s : ℚ) ∧
        (D : ℚ) = ((Dnum x : ℤ) : ℚ) / (s : ℚ) ^ 6 ∧
        X / 4 ≤ (D : ℝ) ∧ (D : ℝ) ≤ 2 * X ∧
        4 < D ∧
        (D % 4 = 3 ∨ D % 16 = 4 ∨ D % 16 = 8) ∧
        IsNegDisc D.toNat ∧
        (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ s → ¬ ((p : ℤ) ^ 2 ∣ D)) ∧
        (∀ d : ℤ, Int.gcd d (2 * (s : ℤ)) = 1 → (d ^ 2 ∣ Dnum x ↔ d ^ 2 ∣ D)) ∧
        ‖(fun i => (x i : ℝ))‖ < B ∧
        1 ≤ y ∧ 1 ≤ z ∧
        (y : ℝ) < Real.sqrt 2 * T * X ^ (1 / 2 : ℝ) ∧
        (z : ℝ) < Real.sqrt 2 * T * X ^ (1 / 2 : ℝ) ∧
        0 < archWeight X T s η (fun i => (x i : ℝ)) ∧
        archWeight X T s η (fun i => (x i : ℝ)) ≤ (⨆ u : ℝ, |psi u|) ^ 2 * T ^ (-2 : ℤ)) := by
  -- Part (1): numerical inequalities from X ≥ X1 = 8^400 = 2^1200
  have hX_pow : (2 : ℝ) ^ (1200 : ℝ) ≤ X := by
    have h2 : (2 : ℝ) ^ (1200 : ℕ) = X1 := by
      rw [X1, show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← pow_mul]
    calc (2 : ℝ) ^ (1200 : ℝ) = (2 : ℝ) ^ ((1200 : ℕ) : ℝ) := by norm_num
      _ = (2 : ℝ) ^ (1200 : ℕ) := Real.rpow_natCast 2 1200
      _ = X1 := h2
      _ ≤ X := hX
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hX_pow
  have hpow_le : ∀ (n : ℕ) (a : ℝ), 0 ≤ a → (n : ℝ) ≤ 1200 * a → (2 : ℝ) ^ n ≤ X ^ a := by
    intro n a ha hna
    calc (2 : ℝ) ^ n = (2 : ℝ) ^ (n : ℝ) := (Real.rpow_natCast 2 n).symm
      _ ≤ (2 : ℝ) ^ (1200 * a) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hna
      _ = ((2 : ℝ) ^ (1200 : ℝ)) ^ a := Real.rpow_mul (by norm_num) 1200 a
      _ ≤ X ^ a := Real.rpow_le_rpow (by positivity) hX_pow ha
  have hT_ge8 : 8 ≤ T := by
    rw [hT]
    have h := hpow_le 3 (1 / 400) (by norm_num) (by norm_num)
    norm_num at h
    exact h
  have hT_gt4 : 4 < T := by linarith
  have hT_pos : 0 < T := by linarith
  have hD1_gt5 : 5 < D₁ := by
    rw [hD₁]
    have h := hpow_le 3 (1 / 32) (by norm_num) (by norm_num)
    norm_num at h
    linarith
  have hX16_gt3 : 3 < X ^ (1 / 16 : ℝ) := by
    have h := hpow_le 2 (1 / 16) (by norm_num) (by norm_num)
    norm_num at h
    linarith
  have h16T2_gt4 : 4 < 16 * T ^ 2 := by nlinarith
  have h16T2_lt : 16 * T ^ 2 < (1 / 4 : ℝ) * X := by
    have hT2_eq : T ^ 2 = X ^ (1 / 200 : ℝ) := by
      rw [hT, ← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]
      congr 1
      norm_num
    have h64 : (64 : ℝ) < X ^ (199 / 200 : ℝ) := by
      have h := hpow_le 7 (199 / 200) (by norm_num) (by norm_num)
      norm_num at h
      linarith
    have hX_split : X = X ^ (199 / 200 : ℝ) * X ^ (1 / 200 : ℝ) := by
      rw [← Real.rpow_add hX_pos, show (199 / 200 : ℝ) + 1 / 200 = 1 by norm_num, Real.rpow_one]
    have hpos : 0 < X ^ (1 / 200 : ℝ) := Real.rpow_pos_of_pos hX_pos _
    calc 16 * T ^ 2 = 16 * X ^ (1 / 200 : ℝ) := by rw [hT2_eq]
      _ < ((1 / 4 : ℝ) * X ^ (199 / 200 : ℝ)) * X ^ (1 / 200 : ℝ) :=
          mul_lt_mul_of_pos_right (by linarith) hpos
      _ = (1 / 4 : ℝ) * (X ^ (199 / 200 : ℝ) * X ^ (1 / 200 : ℝ)) := by ring
      _ = (1 / 4 : ℝ) * X := by rw [← hX_split]
  have h4096 : 4096 * X ^ (29 / 200 : ℝ) ≤ X ^ (1 / 6 : ℝ) := by
    have h12 : (4096 : ℝ) ≤ X ^ (13 / 600 : ℝ) := by
      have h := hpow_le 12 (13 / 600) (by norm_num) (by norm_num)
      norm_num at h
      exact h
    calc 4096 * X ^ (29 / 200 : ℝ)
        ≤ X ^ (13 / 600 : ℝ) * X ^ (29 / 200 : ℝ) :=
          mul_le_mul_of_nonneg_right h12 (by positivity)
      _ = X ^ ((13 / 600 : ℝ) + 29 / 200) := (Real.rpow_add hX_pos _ _).symm
      _ = X ^ (1 / 6 : ℝ) := by congr 1; norm_num
  have h8sqrt2 : 8 * Real.sqrt 2 * X ^ (603 / 400 : ℝ) ≤ X ^ 2 := by
    have hsqrt2 : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    have h16 : (16 : ℝ) ≤ X ^ (197 / 400 : ℝ) := by
      have h := hpow_le 4 (197 / 400) (by norm_num) (by norm_num)
      norm_num at h
      exact h
    have hpos : 0 ≤ X ^ (603 / 400 : ℝ) := by positivity
    calc 8 * Real.sqrt 2 * X ^ (603 / 400 : ℝ)
        ≤ 16 * X ^ (603 / 400 : ℝ) := by nlinarith
      _ ≤ X ^ (197 / 400 : ℝ) * X ^ (603 / 400 : ℝ) :=
          mul_le_mul_of_nonneg_right h16 hpos
      _ = X ^ ((197 / 400 : ℝ) + 603 / 400) := (Real.rpow_add hX_pos _ _).symm
      _ = X ^ ((2 : ℕ) : ℝ) := by congr 1; norm_num
      _ = X ^ 2 := Real.rpow_natCast X 2
  refine ⟨⟨hT_ge8, hT_gt4, hD1_gt5, hX16_gt3, h16T2_gt4, h16T2_lt, h4096, h8sqrt2⟩, ?_⟩
  -- Part (2): tuple integrality, congruence, divisibility, and size bounds
  intro η s x hη_bnd hη_supp hs1 _hsT hx_ubase hW_pos
  have hloc : ∀ (p : ℕ) [Fact p.Prime], (p = 2 ∨ p ∣ s) →
      (fun i => (x i : PadicInt p)) ∈ localValidSet p s := by
    intro p hp hps
    apply hx_ubase p
    rcases hps with rfl | hdvd
    · exact Finset.mem_insert_self 2 _
    · exact Finset.mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨hp.out, hdvd, by omega⟩)
  obtain ⟨y, z, r, D, u₁, u₂, w₁, w₂, hy, hz, hr, hD, hu₁, hu₂, hw₁, hw₂, hD_num⟩ :=
    (isValid_iff_forall_localValidSet s hs1 x).2 hloc
  -- Relate the integer syzygy values to their real evaluations
  have hyR : (y : ℝ) = syzygyY (fun i => (x i : ℝ)) (s : ℝ) := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) hy
    simp only [syzygyY] at h ⊢
    push_cast at h ⊢
    exact h
  have hzR : (z : ℝ) = syzygyZ (fun i => (x i : ℝ)) (s : ℝ) := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) hz
    simp only [syzygyZ] at h ⊢
    push_cast at h ⊢
    exact h
  have hDR : (D : ℝ) = syzygyD (fun i => (x i : ℝ)) (s : ℝ) := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) hD
    simp only [syzygyD, syzygyY, syzygyZ, syzygyR] at h ⊢
    push_cast at h ⊢
    exact h
  -- Unpack positivity of archWeight
  have hW_split :
      (0 < (y : ℝ) ∧ 0 < (z : ℝ) ∧ 0 < (D : ℝ)) ∧
      archWeight X T s η (fun i => (x i : ℝ)) =
        η ((D : ℝ) / X) *
          psiT T (Real.sqrt (D : ℝ) / (2 * (y : ℝ))) *
          psiT T (Real.sqrt (D : ℝ) / (2 * (z : ℝ))) := by
    have hdef : archWeight X T s η (fun i => (x i : ℝ)) =
        if 0 < (y : ℝ) ∧ 0 < (z : ℝ) ∧ 0 < (D : ℝ) then
          η ((D : ℝ) / X) *
            psiT T (Real.sqrt (D : ℝ) / (2 * (y : ℝ))) *
            psiT T (Real.sqrt (D : ℝ) / (2 * (z : ℝ)))
        else 0 := by
      rw [hyR, hzR, hDR]
      rfl
    have h := hW_pos
    rw [hdef] at h ⊢
    split_ifs at h ⊢ with hcond
    · exact ⟨hcond, rfl⟩
    · exact absurd h (lt_irrefl 0)
  obtain ⟨⟨hyR_pos, hzR_pos, _hDR_pos⟩, hW_eq⟩ := hW_split
  -- Bounds on D from support of η
  have hη_ne : η ((D : ℝ) / X) ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_mul] at hW_eq
    linarith
  have hD_mem : (D : ℝ) / X ∈ Set.Icc (1 / 4 : ℝ) 2 := by
    by_contra hnot
    exact hη_ne (hη_supp _ hnot)
  have hD_lower : X / 4 ≤ (D : ℝ) := by
    have h := (le_div_iff₀ hX_pos).mp hD_mem.1
    linarith
  have hD_upper : (D : ℝ) ≤ 2 * X := (div_le_iff₀ hX_pos).mp hD_mem.2
  have hD_gt4 : 4 < D := by
    have : (4 : ℝ) < (D : ℝ) :=
      calc (4 : ℝ) < 16 * T ^ 2 := h16T2_gt4
        _ < (1 / 4 : ℝ) * X := h16T2_lt
        _ = X / 4 := by ring
        _ ≤ (D : ℝ) := hD_lower
    exact_mod_cast this
  -- Local membership of D in 𝒟_p for p = 2 and p ∣ s
  have hD_local : ∀ (p : ℕ) [Fact p.Prime], (p = 2 ∨ p ∣ s) →
      (D : PadicInt p) ∈ localFundDisc p := by
    intro p _ hps
    obtain ⟨_, _, _, Dp, _, _, _, _, _, _, _, hDp_val, _, _, _, _, hDp_mem, _⟩ := hloc p hps
    have hDp_cast : ((D : PadicInt p) : Padic p) =
        syzygyD (fun i => ((x i : PadicInt p) : Padic p)) (s : Padic p) := by
      have h := congrArg (fun q : ℚ => (q : Padic p)) hD
      simp only [syzygyD, syzygyY, syzygyZ, syzygyR] at h ⊢
      push_cast at h ⊢
      exact h
    have hDeq : (D : PadicInt p) = Dp := Subtype.ext (by rw [hDp_cast, ← hDp_val])
    rwa [hDeq]
  -- 2-adic congruence and negative discriminant condition
  have hD_mod : D % 4 = 3 ∨ D % 16 = 4 ∨ D % 16 = 8 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hD2 : (D : PadicInt 2) ∈ localFundDisc 2 := hD_local 2 (Or.inl rfl)
    simp only [localFundDisc, ↓reduceIte, Set.mem_ofPred_eq] at hD2
    rcases hD2 with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
    · left
      have hm := congrArg (PadicInt.toZModPow 2) hk
      simp only [map_intCast, map_add, map_mul, map_ofNat] at hm
      have h4 : (4 : ZMod (2 ^ 2)) = 0 := by decide
      rw [h4, zero_mul, add_zero] at hm
      have h0 : ((D - 3 : ℤ) : ZMod (2 ^ 2)) = 0 := by
        push_cast
        exact sub_eq_zero.mpr hm
      obtain ⟨m, hm'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (D - 3) (2 ^ 2)).mp h0
      norm_num at hm'
      omega
    · right; left
      have hm := congrArg (PadicInt.toZModPow 4) hk
      simp only [map_intCast, map_add, map_mul, map_ofNat] at hm
      have h16 : (16 : ZMod (2 ^ 4)) = 0 := by decide
      rw [h16, zero_mul, add_zero] at hm
      have h0 : ((D - 4 : ℤ) : ZMod (2 ^ 4)) = 0 := by
        push_cast
        exact sub_eq_zero.mpr hm
      obtain ⟨m, hm'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (D - 4) (2 ^ 4)).mp h0
      norm_num at hm'
      omega
    · right; right
      have hm := congrArg (PadicInt.toZModPow 4) hk
      simp only [map_intCast, map_add, map_mul, map_ofNat] at hm
      have h16 : (16 : ZMod (2 ^ 4)) = 0 := by decide
      rw [h16, zero_mul, add_zero] at hm
      have h0 : ((D - 8 : ℤ) : ZMod (2 ^ 4)) = 0 := by
        push_cast
        exact sub_eq_zero.mpr hm
      obtain ⟨m, hm'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (D - 8) (2 ^ 4)).mp h0
      norm_num at hm'
      omega
  have hD_negDisc : IsNegDisc D.toNat := by
    unfold IsNegDisc
    omega
  -- Odd prime squarefree condition for p ∣ s
  have hD_odd_sq : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ s → ¬ ((p : ℤ) ^ 2 ∣ D) := by
    intro p hp hp2 hps hdvd
    have : Fact p.Prime := ⟨hp⟩
    have hDp : (D : PadicInt p) ∈ localFundDisc p := hD_local p (Or.inr hps)
    simp only [localFundDisc, hp2, ↓reduceIte, Set.mem_ofPred_eq] at hDp
    apply hDp
    obtain ⟨k, hk⟩ := hdvd
    refine ⟨(k : PadicInt p), ?_⟩
    have hc := congrArg (fun a : ℤ => (a : PadicInt p)) hk
    push_cast at hc
    exact hc
  -- Divisibility equivalence d² ∣ Dnum x ↔ d² ∣ D for gcd(d, 2s) = 1
  have hDnum_eq : Dnum x = (s : ℤ) ^ 6 * D := by
    have hs_q_ne : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hq : ((Dnum x : ℤ) : ℚ) = (s : ℚ) ^ 6 * (D : ℚ) := by
      rw [hD_num, mul_div_cancel₀ _ (pow_ne_zero 6 hs_q_ne)]
    exact_mod_cast hq
  have hdvd_iff : ∀ d : ℤ, Int.gcd d (2 * (s : ℤ)) = 1 → (d ^ 2 ∣ Dnum x ↔ d ^ 2 ∣ D) := by
    intro d hd
    have hcop : IsCoprime d (s : ℤ) :=
      (Int.isCoprime_iff_gcd_eq_one.mpr hd).of_mul_right_right
    have hcop_pow : IsCoprime (d ^ 2) ((s : ℤ) ^ 6) := hcop.pow_left.pow_right
    rw [hDnum_eq]
    exact ⟨hcop_pow.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h _⟩
  -- Compact-support norm bound
  have hx_norm : ‖(fun i => (x i : ℝ))‖ < B := by
    have hη_supp_ioc : ∀ u : ℝ, u ∉ Set.Ioc (0 : ℝ) 2 → η u = 0 := fun u hu =>
      hη_supp u fun hmem => hu ⟨by linarith [hmem.1], hmem.2⟩
    have h := (rescaledWeight_support_bound X T s η hX_pos hT_pos hs1
      (fun u => (hη_bnd u).1) hη_supp_ioc).2.2.2 (fun i => (x i : ℝ)) hW_pos.ne'
    rwa [← hB] at h
  -- Lower and upper bounds on y and z
  have hy_ge1 : 1 ≤ y := by
    have : (0 : ℤ) < y := by exact_mod_cast hyR_pos
    omega
  have hz_ge1 : 1 ≤ z := by
    have : (0 : ℤ) < z := by exact_mod_cast hzR_pos
    omega
  obtain ⟨⟨_, hpsi_nonneg⟩, _, _, hM_pos, _, hpsiT_all⟩ := psi_integral_eq
  obtain ⟨hpsiT_bnd, hpsiT_supp⟩ := hpsiT_all T hT_pos
  have hsqrtD_le : Real.sqrt (D : ℝ) ≤ Real.sqrt 2 * X ^ (1 / 2 : ℝ) := by
    calc Real.sqrt (D : ℝ) ≤ Real.sqrt (2 * X) := Real.sqrt_le_sqrt hD_upper
      _ = Real.sqrt 2 * Real.sqrt X := Real.sqrt_mul (by norm_num) X
      _ = Real.sqrt 2 * X ^ (1 / 2 : ℝ) := by rw [Real.sqrt_eq_rpow X]
  have hy_lt : (y : ℝ) < Real.sqrt 2 * T * X ^ (1 / 2 : ℝ) := by
    have hne : psiT T (Real.sqrt (D : ℝ) / (2 * (y : ℝ))) ≠ 0 := by
      intro h0
      rw [h0, mul_zero, zero_mul] at hW_eq
      linarith
    have hmem : Real.sqrt (D : ℝ) / (2 * (y : ℝ)) ∈ Set.Ioo (1 / (2 * T)) (2 / T) := by
      by_contra hnot
      exact hne (hpsiT_supp _ hnot)
    have hlt := hmem.1
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hlt
    have hy_T : (y : ℝ) < T * Real.sqrt (D : ℝ) := by linarith
    calc (y : ℝ) < T * Real.sqrt (D : ℝ) := hy_T
      _ ≤ T * (Real.sqrt 2 * X ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hsqrtD_le hT_pos.le
      _ = Real.sqrt 2 * T * X ^ (1 / 2 : ℝ) := by ring
  have hz_lt : (z : ℝ) < Real.sqrt 2 * T * X ^ (1 / 2 : ℝ) := by
    have hne : psiT T (Real.sqrt (D : ℝ) / (2 * (z : ℝ))) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hW_eq
      linarith
    have hmem : Real.sqrt (D : ℝ) / (2 * (z : ℝ)) ∈ Set.Ioo (1 / (2 * T)) (2 / T) := by
      by_contra hnot
      exact hne (hpsiT_supp _ hnot)
    have hlt := hmem.1
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hlt
    have hz_T : (z : ℝ) < T * Real.sqrt (D : ℝ) := by linarith
    calc (z : ℝ) < T * Real.sqrt (D : ℝ) := hz_T
      _ ≤ T * (Real.sqrt 2 * X ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hsqrtD_le hT_pos.le
      _ = Real.sqrt 2 * T * X ^ (1 / 2 : ℝ) := by ring
  -- Pointwise upper bound on archWeight
  have hW_le : archWeight X T s η (fun i => (x i : ℝ)) ≤
      (⨆ u : ℝ, |psi u|) ^ 2 * T ^ (-2 : ℤ) := by
    set M := sSup (Set.range psi)
    have hsup_eq : M = ⨆ u : ℝ, |psi u| := by
      have habs : (fun u : ℝ => |psi u|) = psi :=
        funext fun u => abs_of_nonneg (hpsi_nonneg u)
      simp only [iSup, habs, M]
    have hη_le := (hη_bnd ((D : ℝ) / X)).2
    have hpy := hpsiT_bnd (Real.sqrt (D : ℝ) / (2 * (y : ℝ)))
    have hpz := hpsiT_bnd (Real.sqrt (D : ℝ) / (2 * (z : ℝ)))
    have h1 : η ((D : ℝ) / X) * psiT T (Real.sqrt (D : ℝ) / (2 * (y : ℝ))) ≤
        1 * (M / T) :=
      mul_le_mul hη_le hpy.2 hpy.1 zero_le_one
    have h2 : η ((D : ℝ) / X) * psiT T (Real.sqrt (D : ℝ) / (2 * (y : ℝ))) *
        psiT T (Real.sqrt (D : ℝ) / (2 * (z : ℝ))) ≤ 1 * (M / T) * (M / T) :=
      mul_le_mul h1 hpz.2 hpz.1 (by positivity)
    calc archWeight X T s η (fun i => (x i : ℝ))
        = η ((D : ℝ) / X) * psiT T (Real.sqrt (D : ℝ) / (2 * (y : ℝ))) *
            psiT T (Real.sqrt (D : ℝ) / (2 * (z : ℝ))) := hW_eq
      _ ≤ 1 * (M / T) * (M / T) := h2
      _ = M ^ 2 * T ^ (-2 : ℤ) := by
          rw [zpow_neg, zpow_two, mul_inv, div_eq_mul_inv]
          ring
      _ = (⨆ u : ℝ, |psi u|) ^ 2 * T ^ (-2 : ℤ) := by rw [hsup_eq]
  exact ⟨y, z, r, D, u₁, u₂, w₁, w₂,
    hy, hz, hr, hD, hu₁, hu₂, hw₁, hw₂, hD_num,
    hD_lower, hD_upper, hD_gt4, hD_mod, hD_negDisc,
    hD_odd_sq, hdvd_iff, hx_norm, hy_ge1, hz_ge1,
    hy_lt, hz_lt, hW_pos, hW_le⟩

end Cl3DhN2Lattice
end
