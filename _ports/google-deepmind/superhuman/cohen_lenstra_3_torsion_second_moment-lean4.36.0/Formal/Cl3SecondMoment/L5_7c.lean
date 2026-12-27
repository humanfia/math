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
import Formal.Cl3SecondMoment.D_rank2_pair
import Formal.Cl3SecondMoment.D_rank2_datum
import Formal.Cl3SecondMoment.D_fourth_ideal
import Formal.Cl3SecondMoment.D_local_type
import Formal.Cl3SecondMoment.D_bad_data
import Formal.Cl3SecondMoment.L1_ring_of_integers
import Formal.Cl3SecondMoment.L3_2_ids
import Formal.Cl3SecondMoment.L3_2_quad
import Formal.Cl3SecondMoment.L3_6
import Formal.Cl3SecondMoment.L5_5a
import Formal.Cl3SecondMoment.L5_7b
import Formal.Cl3SecondMoment.D_P12
import Formal.Cl3SecondMoment.D_arith_funcs
import Formal.Cl3SecondMoment.D_cl_torsion
import Formal.Cl3SecondMoment.D_ideal_prim_conj
import Formal.Cl3SecondMoment.D_minkowski_red_ideal

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma imagQuad_natCast_eq' {D : ℕ} (n : ℕ) :
    (n : ImagQuadField D) = ⟨(n : ℚ), 0⟩ := by
  induction n with
  | zero => ext <;> simp
  | succ n ih =>
    rw [Nat.cast_succ, Nat.cast_succ, ih]
    ext <;> simp <;> rfl

private lemma imagQuad_intCast_eq' {D : ℕ} (n : ℤ) :
    (n : ImagQuadField D) = ⟨(n : ℚ), 0⟩ := by
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · rw [Int.cast_natCast, Int.cast_natCast]
    exact imagQuad_natCast_eq' k
  · rw [Int.cast_neg, Int.cast_neg, Int.cast_natCast, Int.cast_natCast, imagQuad_natCast_eq' k]
    ext <;> simp

private lemma imagQuad_conj_mul {D : ℕ} (x y : ImagQuadField D) :
    ImagQuadField.conj (x * y) = ImagQuadField.conj x * ImagQuadField.conj y :=
  map_mul (ImagQuadField.conjRingEquiv D) x y

private lemma imagQuad_conj_conj {D : ℕ} (x : ImagQuadField D) :
    ImagQuadField.conj (ImagQuadField.conj x) = x :=
  (ImagQuadField.conjRingEquiv D).left_inv x

private lemma imagQuad_conj_natCast {D : ℕ} (n : ℕ) :
    ImagQuadField.conj (n : ImagQuadField D) = (n : ImagQuadField D) :=
  map_natCast (ImagQuadField.conjRingEquiv D) n

private lemma imagQuad_mkHalf_mul_conj {D : ℕ} (x y : ℚ) :
    ImagQuadField.mkHalf D x y * ImagQuadField.conj (ImagQuadField.mkHalf D x y) =
      ⟨(x ^ 2 + (D : ℚ) * y ^ 2) / 4, 0⟩ := by
  ext <;> simp [ImagQuadField.mkHalf, ImagQuadField.conj] <;> ring

private lemma imagQuad_normIm_intCast_mul {D : ℕ} (a : ℤ) (z : ImagQuadField D) :
    ImagQuadField.normIm ((a : ImagQuadField D) * z) = (a : ℚ) * ImagQuadField.normIm z := by
  rw [imagQuad_intCast_eq' a]
  simp only [ImagQuadField.normIm]
  have him : ((⟨(a : ℚ), 0⟩ : ImagQuadField D) * z).im = (a : ℚ) * z.im := by simp
  rw [him]
  ring

private lemma imagQuad_mul_nat_cancel {D : ℕ} {a b : ImagQuadField D} {n : ℕ} (hn : n ≠ 0)
    (h : a * (n : ImagQuadField D) = b * (n : ImagQuadField D)) : a = b := by
  rw [imagQuad_natCast_eq' n] at h
  have hre := congrArg QuadraticAlgebra.re h
  have him := congrArg QuadraticAlgebra.im h
  simp [hn] at hre him
  ext
  · exact hre
  · exact him

private lemma imagQuad_div_nat_mul {D : ℕ}
    (z : ImagQuadField D) {n : ℕ} (hn : n ≠ 0) :
    (z / (n : ImagQuadField D)) * (n : ImagQuadField D) = z := by
  have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hnorm : QuadraticAlgebra.norm ({ re := (n : ℚ), im := 0 } : ImagQuadField D) =
      (n : ℚ) ^ 2 := by
    dsimp [QuadraticAlgebra.norm]
    ring
  rw [imagQuad_natCast_eq' n]
  change (z * (⟨(n : ℚ), 0⟩ : ImagQuadField D)⁻¹) * ⟨(n : ℚ), 0⟩ = z
  ext <;> simp [hnorm] <;> field_simp [hnq] <;> ring

private lemma exists_int_normIm_of_ringOfIntegers {D : ℕ} [hD : Fact (IsNegFundDisc D)]
    (η : NumberField.RingOfIntegers (ImagQuadField D)) :
    ∃ m : ℤ, ImagQuadField.normIm (η : ImagQuadField D) = (m : ℚ) := by
  have hmk : (η : ImagQuadField D) =
      ImagQuadField.mkHalf D (2 * (η : ImagQuadField D).re) (2 * (η : ImagQuadField D).im) := by
    ext <;> simp [ImagQuadField.mkHalf]
  exact ((mem_ringOfIntegers_iff hD.out).2.1 (η : ImagQuadField D) _ _ hmk η.2).2.2.1

private lemma zmod_ne_zero_of_truncValNat_eq_zero {p : ℕ} [Fact p.Prime] {x : ℤ}
    (h : truncValNat p 2 x = 0) : (x : ZMod p) ≠ 0 := by
  have hp : p.Prime := Fact.out
  have hx0 : x ≠ 0 := by
    intro hx
    subst hx
    simp [truncValNat] at h
  rw [truncValNat_of_ne_zero hx0] at h
  have hfac : x.natAbs.factorization p = 0 := by omega
  have hndvd : ¬ (p : ℤ) ∣ x := by
    rw [← intPadicVal_eq_zero_iff hp, intPadicVal_of_ne_zero hx0, hfac]
    rfl
  intro hzero
  exact hndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp hzero)

set_option maxHeartbeats 400000 in
theorem family2_fourth_ideal_align
    {pair : Rank2Pair} (d : Rank2Datum pair) (hd : d.IsNondeg)
    (p : ℕ) [Fact p.Prime] (hp_odd : 2 < p)
    (hp_bad : p ∈ d.badPrimeSpec.primes)
    (hτ : d.badPrimeSpec.tau p = LocalType.mk 2 0 0 0 0 1 1 1 0)
    (θ3 : ZMod p) (hθ3_ne : θ3 ≠ 0)
    (hθ3_cube : θ3 ^ 3 = (d.q3 : ZMod p) * (d.q2 : ZMod p)⁻¹)
    {θ4 : ZMod p} (hθ4 : θ4 = (d.v1 : ZMod p) * ((d.q2 : ZMod p) * θ3)⁻¹)
    {c : Fin 3 → ZMod p} (hc : c = ![1, θ3⁻¹, θ4⁻¹])
    (hlin : ∑ i : Fin 3, c i * ((d.FF i / p : ℕ) : ZMod p) * (d.uF i : ZMod p) = 0) :
    (fun (w : Fin 3 → ℤ) (i : Fin 3) => (w i : ZMod p)) ''
        (fourthIdealImage d : Set (Fin 3 → ℤ)) =
      (Submodule.span (ZMod p) ({c} : Set (Fin 3 → ZMod p)) : Set (Fin 3 → ZMod p)) := by
  have hp_prime : p.Prime := Fact.out
  have hp_odd' : Odd p := hp_prime.odd_of_ne_two (by omega)
  have hp_bad' : p ∈ d.badPrimes := by rwa [← d.badPrimeSpec_primes]
  have hτ' : d.localTypeAt p = LocalType.mk 2 0 0 0 0 1 1 1 0 := by
    rwa [← d.badPrimeSpec_tau hp_bad']
  rcases family2_linear_cong d hd hp_bad' hp_odd' hτ' with
    ⟨hy_ndvd, hFF, M1', _, _, _, _, _, hM1_eq, hM1'_ndvd, _⟩
  rcases bad_data_valid_and_local_factor d hd with
    ⟨_, hg_fac, _, _, _, _, _, _, _, _, hFF_dvd_nF, _⟩
  -- Nonvanishing of parameters in ZMod p
  have hy2_ne : (d.y2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : (p : ℤ) ∣ (d.y2 : ℤ) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (d.y2 : ℤ) p).mp (by simpa using h0)
    have hdvd_nat : p ∣ d.y2 := Int.ofNat_dvd.mp hdvd
    exact hy_ndvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd_nat d.y3) d.y4)
  have hy3_ne : (d.y3 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : (p : ℤ) ∣ (d.y3 : ℤ) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (d.y3 : ℤ) p).mp (by simpa using h0)
    have hdvd_nat : p ∣ d.y3 := Int.ofNat_dvd.mp hdvd
    exact hy_ndvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdvd_nat d.y2) d.y4)
  have hy4_ne : (d.y4 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : (p : ℤ) ∣ (d.y4 : ℤ) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (d.y4 : ℤ) p).mp (by simpa using h0)
    have hdvd_nat : p ∣ d.y4 := Int.ofNat_dvd.mp hdvd
    exact hy_ndvd (dvd_mul_of_dvd_right hdvd_nat (d.y2 * d.y3))
  have hM1'_ne : (M1' : ZMod p) ≠ 0 := fun h0 =>
    hM1'_ndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd M1' p).mp h0)
  have he_eq : d.M1.natAbs.factorization p = 2 := congrArg LocalType.e hτ'
  have hv1_ne : (d.v1 : ZMod p) ≠ 0 := zmod_ne_zero_of_truncValNat_eq_zero (by
    have h := congrArg LocalType.a hτ'
    dsimp only [Rank2Datum.localTypeAt] at h
    rwa [he_eq] at h)
  have hq2_ne : (d.q2 : ZMod p) ≠ 0 := zmod_ne_zero_of_truncValNat_eq_zero (by
    have h := congrArg LocalType.b2 hτ'
    dsimp only [Rank2Datum.localTypeAt] at h
    rwa [he_eq] at h)
  -- Rescaled n_j = p * UZ_j
  let UZ : Fin 3 → ℤ := fun i => ((d.FF i / p : ℕ) : ℤ) * d.uF i
  have hnF_eq : ∀ i : Fin 3, d.nF i = (p : ℤ) * UZ i := by
    intro i
    have h1 : (d.FF i : ℤ) * d.uF i = d.nF i := Int.mul_ediv_cancel' (hFF_dvd_nF i)
    have h2 : p * (d.FF i / p) = d.FF i := Nat.mul_div_cancel' (hFF i).1
    calc d.nF i = (d.FF i : ℤ) * d.uF i := h1.symm
      _ = ((p * (d.FF i / p) : ℕ) : ℤ) * d.uF i := by rw [h2]
      _ = (p : ℤ) * UZ i := by
        dsimp only [UZ]
        push_cast
        ring
  have hn2_zmod : (d.n2 : ZMod p) = 0 := by
    have h := hnF_eq 0
    rw [Rank2Datum.nF_zero] at h
    rw [h]
    simp
  have hn4_zmod : (d.n4 : ZMod p) = 0 := by
    have h := hnF_eq 2
    rw [Rank2Datum.nF_two] at h
    rw [h]
    simp
  -- Relations among q2, q3, q4, v1, θ3, θ4 in ZMod p
  have hM1_zmod : (d.q2 : ZMod p) * (d.q3 : ZMod p) * (d.q4 : ZMod p) = (d.v1 : ZMod p) ^ 3 := by
    have h : ((d.M1 : ℤ) : ZMod p) = 0 := by
      rw [hM1_eq]
      simp
    unfold Rank2Datum.M1 at h
    push_cast at h
    exact sub_eq_zero.mp h
  have hq3_eq : (d.q3 : ZMod p) = (d.q2 : ZMod p) * θ3 ^ 3 := by
    calc (d.q3 : ZMod p) = (d.q3 : ZMod p) * (d.q2 : ZMod p)⁻¹ * (d.q2 : ZMod p) :=
          (inv_mul_cancel_right₀ hq2_ne _).symm
      _ = θ3 ^ 3 * (d.q2 : ZMod p) := by rw [← hθ3_cube]
      _ = (d.q2 : ZMod p) * θ3 ^ 3 := mul_comm _ _
  have hq2θ3_ne : (d.q2 : ZMod p) * θ3 ≠ 0 := mul_ne_zero hq2_ne hθ3_ne
  have hv1_eq : (d.v1 : ZMod p) = (d.q2 : ZMod p) * θ3 * θ4 := by
    calc (d.v1 : ZMod p) = (d.v1 : ZMod p) * ((d.q2 : ZMod p) * θ3)⁻¹ * ((d.q2 : ZMod p) * θ3) :=
          (inv_mul_cancel_right₀ hq2θ3_ne _).symm
      _ = θ4 * ((d.q2 : ZMod p) * θ3) := by rw [← hθ4]
      _ = (d.q2 : ZMod p) * θ3 * θ4 := by ring
  have hθ4_ne : θ4 ≠ 0 := by
    intro h0
    apply hv1_ne
    rw [hv1_eq, h0, mul_zero]
  have hq4_eq : (d.q4 : ZMod p) = (d.q2 : ZMod p) * θ4 ^ 3 := by
    have hcancel : (d.q2 : ZMod p) ^ 2 * θ3 ^ 3 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hq2_ne) (pow_ne_zero 3 hθ3_ne)
    apply mul_left_cancel₀ hcancel
    calc ((d.q2 : ZMod p) ^ 2 * θ3 ^ 3) * (d.q4 : ZMod p)
        = (d.q2 : ZMod p) * (d.q3 : ZMod p) * (d.q4 : ZMod p) := by rw [hq3_eq]; ring
      _ = (d.v1 : ZMod p) ^ 3 := hM1_zmod
      _ = ((d.q2 : ZMod p) ^ 2 * θ3 ^ 3) * ((d.q2 : ZMod p) * θ4 ^ 3) := by rw [hv1_eq]; ring
  -- Linear and quadratic equations in ZMod p
  let U : Fin 3 → ZMod p := fun i => (UZ i : ZMod p)
  have hvec_sum : ∀ f : Fin 3 → ZMod p,
      (∑ i : Fin 3, c i * f i) = f 0 + θ3⁻¹ * f 1 + θ4⁻¹ * f 2 := by
    intro f
    rw [Fin.sum_univ_three, hc]
    simp
  have hlin' : U 0 + θ3⁻¹ * U 1 + θ4⁻¹ * U 2 = 0 := by
    rw [← hvec_sum U, ← hlin]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [U, UZ]
    rw [Int.cast_mul, Int.cast_natCast, ← mul_assoc]
  have hU2 : θ3 * U 2 = -θ4 * (θ3 * U 0 + U 1) := by
    have h1 : θ3 * θ4 * (U 0 + θ3⁻¹ * U 1 + θ4⁻¹ * U 2) = 0 := by
      rw [hlin', mul_zero]
    have h2 : θ3 * θ4 * (U 0 + θ3⁻¹ * U 1 + θ4⁻¹ * U 2) =
        θ3 * θ4 * U 0 + (θ3 * θ3⁻¹) * (θ4 * U 1) + (θ4 * θ4⁻¹) * (θ3 * U 2) := by
      ring
    rw [h2, mul_inv_cancel₀ hθ3_ne, mul_inv_cancel₀ hθ4_ne, one_mul, one_mul] at h1
    linear_combination h1
  have hp2_ne : ((p : ℤ) ^ 2 : ℤ) ≠ 0 :=
    pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp_prime.ne_zero)
  have hquad2 : (d.q2 : ZMod p) * U 1 * U 2 - (d.v1 : ZMod p) * U 0 ^ 2 =
      (d.y2 : ZMod p) * (M1' : ZMod p) := by
    have hq := (datum_norm_and_quad_eq d 0 1 2 (by decide) (by decide) (by decide)).2
    rw [hnF_eq 0, hnF_eq 1, hnF_eq 2, hM1_eq] at hq
    simp only [Rank2Datum.qF_zero, Rank2Datum.yF_zero] at hq
    have hq_int : d.q2 * UZ 1 * UZ 2 - d.v1 * UZ 0 ^ 2 = (d.y2 : ℤ) * M1' :=
      mul_left_cancel₀ hp2_ne (by linear_combination hq)
    have hq_mod := congrArg (Int.cast : ℤ → ZMod p) hq_int
    simpa [U] using hq_mod
  have hquad3 : (d.q3 : ZMod p) * U 0 * U 2 - (d.v1 : ZMod p) * U 1 ^ 2 =
      (d.y3 : ZMod p) * (M1' : ZMod p) := by
    have hq := (datum_norm_and_quad_eq d 1 0 2 (by decide) (by decide) (by decide)).2
    rw [hnF_eq 1, hnF_eq 0, hnF_eq 2, hM1_eq] at hq
    simp only [Rank2Datum.qF_one, Rank2Datum.yF_one] at hq
    have hq_int : d.q3 * UZ 0 * UZ 2 - d.v1 * UZ 1 ^ 2 = (d.y3 : ℤ) * M1' :=
      mul_left_cancel₀ hp2_ne (by linear_combination hq)
    have hq_mod := congrArg (Int.cast : ℤ → ZMod p) hq_int
    simpa [U] using hq_mod
  have hquad4 : (d.q4 : ZMod p) * U 0 * U 1 - (d.v1 : ZMod p) * U 2 ^ 2 =
      (d.y4 : ZMod p) * (M1' : ZMod p) := by
    have hq := (datum_norm_and_quad_eq d 2 0 1 (by decide) (by decide) (by decide)).2
    rw [hnF_eq 2, hnF_eq 0, hnF_eq 1, hM1_eq] at hq
    simp only [Rank2Datum.qF_two, Rank2Datum.yF_two] at hq
    have hq_int : d.q4 * UZ 0 * UZ 1 - d.v1 * UZ 2 ^ 2 = (d.y4 : ℤ) * M1' :=
      mul_left_cancel₀ hp2_ne (by linear_combination hq)
    have hq_mod := congrArg (Int.cast : ℤ → ZMod p) hq_int
    simpa [U] using hq_mod
  let S0 : ZMod p := θ3 ^ 2 * U 0 ^ 2 + θ3 * U 0 * U 1 + U 1 ^ 2
  have hy2_S0 : (d.y2 : ZMod p) * (M1' : ZMod p) * θ3 = -(d.q2 : ZMod p) * θ4 * S0 := by
    calc (d.y2 : ZMod p) * (M1' : ZMod p) * θ3
        = ((d.q2 : ZMod p) * U 1 * U 2 - (d.v1 : ZMod p) * U 0 ^ 2) * θ3 := by rw [← hquad2]
      _ = (d.q2 : ZMod p) * U 1 * (θ3 * U 2) - ((d.q2 : ZMod p) * θ3 * θ4) * U 0 ^ 2 * θ3 := by
        rw [hv1_eq]; ring
      _ = -(d.q2 : ZMod p) * θ4 * S0 := by rw [hU2]; dsimp only [S0]; ring
  have hy3_S0 : (d.y3 : ZMod p) * (M1' : ZMod p) = -(d.q2 : ZMod p) * θ3 * θ4 * S0 := by
    calc (d.y3 : ZMod p) * (M1' : ZMod p)
        = (d.q3 : ZMod p) * U 0 * U 2 - (d.v1 : ZMod p) * U 1 ^ 2 := hquad3.symm
      _ = ((d.q2 : ZMod p) * θ3 ^ 2) * U 0 * (θ3 * U 2) -
            ((d.q2 : ZMod p) * θ3 * θ4) * U 1 ^ 2 := by
        rw [hq3_eq, hv1_eq]; ring
      _ = -(d.q2 : ZMod p) * θ3 * θ4 * S0 := by rw [hU2]; dsimp only [S0]; ring
  have hy4_S0 : (d.y4 : ZMod p) * (M1' : ZMod p) * θ3 = -(d.q2 : ZMod p) * θ4 ^ 3 * S0 := by
    apply mul_left_cancel₀ hθ3_ne
    calc θ3 * ((d.y4 : ZMod p) * (M1' : ZMod p) * θ3)
        = θ3 ^ 2 * ((d.q4 : ZMod p) * U 0 * U 1 - (d.v1 : ZMod p) * U 2 ^ 2) := by
          rw [← hquad4]; ring
      _ = θ3 ^ 2 * ((d.q2 : ZMod p) * θ4 ^ 3) * U 0 * U 1 -
            ((d.q2 : ZMod p) * θ3 * θ4) * (θ3 * U 2) ^ 2 := by
          rw [hq4_eq, hv1_eq]; ring
      _ = θ3 * (-(d.q2 : ZMod p) * θ4 ^ 3 * S0) := by rw [hU2]; dsimp only [S0]; ring
  have hy3_eq : (d.y3 : ZMod p) = θ3 ^ 2 * (d.y2 : ZMod p) := by
    apply mul_right_cancel₀ hM1'_ne
    calc (d.y3 : ZMod p) * (M1' : ZMod p)
        = -(d.q2 : ZMod p) * θ3 * θ4 * S0 := hy3_S0
      _ = θ3 * (-(d.q2 : ZMod p) * θ4 * S0) := by ring
      _ = θ3 * ((d.y2 : ZMod p) * (M1' : ZMod p) * θ3) := by rw [← hy2_S0]
      _ = (θ3 ^ 2 * (d.y2 : ZMod p)) * (M1' : ZMod p) := by ring
  have hy4_eq : (d.y4 : ZMod p) = θ4 ^ 2 * (d.y2 : ZMod p) := by
    apply mul_right_cancel₀ (mul_ne_zero hM1'_ne hθ3_ne)
    calc (d.y4 : ZMod p) * ((M1' : ZMod p) * θ3)
        = (d.y4 : ZMod p) * (M1' : ZMod p) * θ3 := by ring
      _ = -(d.q2 : ZMod p) * θ4 ^ 3 * S0 := hy4_S0
      _ = θ4 ^ 2 * (-(d.q2 : ZMod p) * θ4 * S0) := by ring
      _ = θ4 ^ 2 * ((d.y2 : ZMod p) * (M1' : ZMod p) * θ3) := by rw [← hy2_S0]
      _ = (θ4 ^ 2 * (d.y2 : ZMod p)) * ((M1' : ZMod p) * θ3) := by ring
  -- Extract algebraic identities from L3_2_ids and L3_6
  rcases datum_syzygy_and_norms d with
    ⟨_, ⟨⟨hu1_norm, _, hu3_norm, hu4_norm⟩, _, _⟩, ⟨⟨hr2_eq, _, hr4_eq⟩, ⟨hn2_eq, _, hn4_eq⟩, _⟩,
      ⟨hγ2_cross, _, hγ4_cross⟩⟩
  rcases fourth_ideal_embedding d with
    ⟨b1, c1', ω1, _, _, _, _, _, _, ⟨hη_int, _, _⟩,
      ⟨_, ⟨z', _, _, _, hv'_map, hz'_map, hclosure, hcross⟩⟩, _, _⟩
  have hy1_ne_nat : d.y1 ≠ 0 := by have := d.hy1_gt; omega
  have hy2_ne_nat : d.y2 ≠ 0 := by have := d.hy2_gt; omega
  have hy3_ne_nat : d.y3 ≠ 0 := by have := d.hy3_gt; omega
  have hy4_ne_nat : d.y4 ≠ 0 := by have := d.hy4_gt; omega
  -- Norm identities for β3 and β4 in ImagQuadField
  have hβ3_norm : (d.beta3 : ImagQuadField pair.D) *
      ImagQuadField.conj (d.beta3 : ImagQuadField pair.D) =
      (d.y1 : ImagQuadField pair.D) * (d.y2 : ImagQuadField pair.D) *
        (d.y4 : ImagQuadField pair.D) := by
    rw [d.hbeta3_eq, imagQuad_mkHalf_mul_conj, imagQuad_natCast_eq' d.y1,
      imagQuad_natCast_eq' d.y2, imagQuad_natCast_eq' d.y4]
    have hq : ((d.u3 : ℚ) ^ 2 + (pair.D : ℚ) * (d.v3 : ℚ) ^ 2) / 4 =
        (d.y1 : ℚ) * (d.y2 : ℚ) * (d.y4 : ℚ) := by
      have hcast : ((d.u3 ^ 2 + (pair.D : ℤ) * d.v3 ^ 2 : ℤ) : ℚ) =
          ((4 * (d.y1 : ℤ) * (d.y2 : ℤ) * (d.y4 : ℤ) : ℤ) : ℚ) := by rw [hu3_norm]
      push_cast at hcast
      linarith
    ext <;> simp [hq]
  have hβ4_norm : (d.beta4 : ImagQuadField pair.D) *
      ImagQuadField.conj (d.beta4 : ImagQuadField pair.D) =
      (d.y1 : ImagQuadField pair.D) * (d.y2 : ImagQuadField pair.D) *
        (d.y3 : ImagQuadField pair.D) := by
    rw [d.hbeta4_eq, imagQuad_mkHalf_mul_conj, imagQuad_natCast_eq' d.y1,
      imagQuad_natCast_eq' d.y2, imagQuad_natCast_eq' d.y3]
    have hq : ((d.u4 : ℚ) ^ 2 + (pair.D : ℚ) * (d.v4 : ℚ) ^ 2) / 4 =
        (d.y1 : ℚ) * (d.y2 : ℚ) * (d.y3 : ℚ) := by
      have hcast : ((d.u4 ^ 2 + (pair.D : ℤ) * d.v4 ^ 2 : ℤ) : ℚ) =
          ((4 * (d.y1 : ℤ) * (d.y2 : ℤ) * (d.y3 : ℤ) : ℤ) : ℚ) := by rw [hu4_norm]
      push_cast at hcast
      linarith
    ext <;> simp [hq]
  -- Cross-element identities for conj(γ4) and conj(γ2)
  have hv1r4 : d.v1 * d.r4 - d.u1 * d.n4 = 2 * (d.y2 : ℤ) * (d.y3 : ℤ) * d.q4 := by
    have hy4_ne_z : (2 * (d.y4 : ℤ)) ≠ 0 := by have := d.hy4_gt; omega
    apply mul_left_cancel₀ hy4_ne_z
    calc 2 * (d.y4 : ℤ) * (d.v1 * d.r4 - d.u1 * d.n4)
        = d.v1 * (2 * (d.y4 : ℤ) * d.r4) - d.u1 * (2 * (d.y4 : ℤ) * d.n4) := by ring
      _ = d.v1 * (d.u1 * d.w4 + (pair.D : ℤ) * d.v1 * d.q4) -
            d.u1 * (d.v1 * d.w4 - d.u1 * d.q4) := by rw [hr4_eq, hn4_eq]
      _ = (d.u1 ^ 2 + (pair.D : ℤ) * d.v1 ^ 2) * d.q4 := by ring
      _ = (4 * (d.y2 : ℤ) * (d.y3 : ℤ) * (d.y4 : ℤ)) * d.q4 := by rw [hu1_norm]
      _ = 2 * (d.y4 : ℤ) * (2 * (d.y2 : ℤ) * (d.y3 : ℤ) * d.q4) := by ring
  have hv1r2 : d.v1 * d.r2 - d.u1 * d.n2 = 2 * (d.y3 : ℤ) * (d.y4 : ℤ) * d.q2 := by
    have hy2_ne_z : (2 * (d.y2 : ℤ)) ≠ 0 := by have := d.hy2_gt; omega
    apply mul_left_cancel₀ hy2_ne_z
    calc 2 * (d.y2 : ℤ) * (d.v1 * d.r2 - d.u1 * d.n2)
        = d.v1 * (2 * (d.y2 : ℤ) * d.r2) - d.u1 * (2 * (d.y2 : ℤ) * d.n2) := by ring
      _ = d.v1 * (d.u1 * d.w2 + (pair.D : ℤ) * d.v1 * d.q2) -
            d.u1 * (d.v1 * d.w2 - d.u1 * d.q2) := by rw [hr2_eq, hn2_eq]
      _ = (d.u1 ^ 2 + (pair.D : ℤ) * d.v1 ^ 2) * d.q2 := by ring
      _ = (4 * (d.y2 : ℤ) * (d.y3 : ℤ) * (d.y4 : ℤ)) * d.q2 := by rw [hu1_norm]
      _ = 2 * (d.y2 : ℤ) * (2 * (d.y3 : ℤ) * (d.y4 : ℤ) * d.q2) := by ring
  have hv1_conj_γ4 : (d.v1 : ImagQuadField pair.D) *
      ImagQuadField.conj (d.gamma4 : ImagQuadField pair.D) =
      (((d.y2 : ℤ) * (d.y3 : ℤ) * d.q4 : ℤ) : ImagQuadField pair.D) +
        (d.n4 : ImagQuadField pair.D) * ImagQuadField.conj (d.beta1 : ImagQuadField pair.D) := by
    rw [d.hgamma4_eq, d.hbeta1_eq, imagQuad_intCast_eq' d.v1,
      imagQuad_intCast_eq' ((d.y2 : ℤ) * (d.y3 : ℤ) * d.q4), imagQuad_intCast_eq' d.n4]
    have hre : (d.v1 : ℚ) * (d.r4 : ℚ) - (d.u1 : ℚ) * (d.n4 : ℚ) =
        2 * (d.y2 : ℚ) * (d.y3 : ℚ) * (d.q4 : ℚ) := by
      have hcast := congrArg (Int.cast : ℤ → ℚ) hv1r4
      push_cast at hcast
      exact hcast
    ext
    · simp [ImagQuadField.mkHalf, ImagQuadField.conj]
      linarith
    · simp [ImagQuadField.mkHalf, ImagQuadField.conj]
      ring
  have hv1_conj_γ2 : (d.v1 : ImagQuadField pair.D) *
      ImagQuadField.conj (d.gamma2 : ImagQuadField pair.D) =
      (((d.y3 : ℤ) * (d.y4 : ℤ) * d.q2 : ℤ) : ImagQuadField pair.D) +
        (d.n2 : ImagQuadField pair.D) * ImagQuadField.conj (d.beta1 : ImagQuadField pair.D) := by
    rw [d.hgamma2_eq, d.hbeta1_eq, imagQuad_intCast_eq' d.v1,
      imagQuad_intCast_eq' ((d.y3 : ℤ) * (d.y4 : ℤ) * d.q2), imagQuad_intCast_eq' d.n2]
    have hre : (d.v1 : ℚ) * (d.r2 : ℚ) - (d.u1 : ℚ) * (d.n2 : ℚ) =
        2 * (d.y3 : ℚ) * (d.y4 : ℚ) * (d.q2 : ℚ) := by
      have hcast := congrArg (Int.cast : ℤ → ℚ) hv1r2
      push_cast at hcast
      exact hcast
    ext
    · simp [ImagQuadField.mkHalf, ImagQuadField.conj]
      linarith
    · simp [ImagQuadField.mkHalf, ImagQuadField.conj]
      ring
  have hconj_γ4_mul : ImagQuadField.conj (d.gamma4 : ImagQuadField pair.D) *
      (d.y1 : ImagQuadField pair.D) =
      (d.beta2 : ImagQuadField pair.D) * ImagQuadField.conj (d.beta3 : ImagQuadField pair.D) := by
    have h1 : (d.gamma4 : ImagQuadField pair.D) * (d.y1 : ImagQuadField pair.D) =
        ImagQuadField.conj (d.beta2 : ImagQuadField pair.D) * (d.beta3 : ImagQuadField pair.D) := by
      calc (d.gamma4 : ImagQuadField pair.D) * (d.y1 : ImagQuadField pair.D)
          = ((ImagQuadField.conj (d.beta2 : ImagQuadField pair.D) *
              (d.beta3 : ImagQuadField pair.D)) / (d.y1 : ImagQuadField pair.D)) *
            (d.y1 : ImagQuadField pair.D) := by rw [hγ4_cross]
        _ = ImagQuadField.conj (d.beta2 : ImagQuadField pair.D) *
              (d.beta3 : ImagQuadField pair.D) := imagQuad_div_nat_mul _ hy1_ne_nat
    have h2 := congrArg ImagQuadField.conj h1
    rw [imagQuad_conj_mul, imagQuad_conj_natCast, imagQuad_conj_mul, imagQuad_conj_conj] at h2
    exact h2
  have hconj_γ2_mul : ImagQuadField.conj (d.gamma2 : ImagQuadField pair.D) *
      (d.y1 : ImagQuadField pair.D) =
      (d.beta3 : ImagQuadField pair.D) * ImagQuadField.conj (d.beta4 : ImagQuadField pair.D) := by
    have h1 : (d.gamma2 : ImagQuadField pair.D) * (d.y1 : ImagQuadField pair.D) =
        ImagQuadField.conj (d.beta3 : ImagQuadField pair.D) * (d.beta4 : ImagQuadField pair.D) := by
      calc (d.gamma2 : ImagQuadField pair.D) * (d.y1 : ImagQuadField pair.D)
          = ((ImagQuadField.conj (d.beta3 : ImagQuadField pair.D) *
              (d.beta4 : ImagQuadField pair.D)) / (d.y1 : ImagQuadField pair.D)) *
            (d.y1 : ImagQuadField pair.D) := by rw [hγ2_cross]
        _ = ImagQuadField.conj (d.beta3 : ImagQuadField pair.D) *
              (d.beta4 : ImagQuadField pair.D) := imagQuad_div_nat_mul _ hy1_ne_nat
    have h2 := congrArg ImagQuadField.conj h1
    rw [imagQuad_conj_mul, imagQuad_conj_natCast, imagQuad_conj_mul, imagQuad_conj_conj] at h2
    exact h2
  -- Show every w ∈ fourthIdealImage d reduces mod p to (w 0) • c
  let red : (Fin 3 → ℤ) → (Fin 3 → ZMod p) := fun w i => (w i : ZMod p)
  have hred_eq : ∀ w ∈ fourthIdealImage d, red w = (w 0 : ZMod p) • c := by
    intro w hw
    rcases mem_fourthIdealImage_iff_forall.mp hw with ⟨ξ, hξ, hw_map⟩
    rcases hη_int ξ hξ 0 with ⟨η2, hη2⟩
    rcases hη_int ξ hξ 1 with ⟨η3, hη3⟩
    rcases hη_int ξ hξ 2 with ⟨η4, hη4⟩
    simp only [Rank2Datum.betaF_zero] at hη2
    simp only [Rank2Datum.betaF_one] at hη3
    simp only [Rank2Datum.betaF_two] at hη4
    have hw0_im : ImagQuadField.normIm (η2 : ImagQuadField pair.D) = (w 0 : ℚ) := by
      rw [hη2, ← fourthIdealMap_apply_zero, hw_map 0]
    have hw1_im : ImagQuadField.normIm (η3 : ImagQuadField pair.D) = (w 1 : ℚ) := by
      rw [hη3, ← fourthIdealMap_apply_one, hw_map 1]
    have hw2_im : ImagQuadField.normIm (η4 : ImagQuadField pair.D) = (w 2 : ℚ) := by
      rw [hη4, ← fourthIdealMap_apply_two, hw_map 2]
    have hη2_mul : (η2 : ImagQuadField pair.D) * (d.y1 : ImagQuadField pair.D) =
        (d.beta2 : ImagQuadField pair.D) * (ξ : ImagQuadField pair.D) := by
      rw [hη2]
      exact imagQuad_div_nat_mul _ hy1_ne_nat
    have hη3_mul : (η3 : ImagQuadField pair.D) * (d.y1 : ImagQuadField pair.D) =
        (d.beta3 : ImagQuadField pair.D) * (ξ : ImagQuadField pair.D) := by
      rw [hη3]
      exact imagQuad_div_nat_mul _ hy1_ne_nat
    have hη4_mul : (η4 : ImagQuadField pair.D) * (d.y1 : ImagQuadField pair.D) =
        (d.beta4 : ImagQuadField pair.D) * (ξ : ImagQuadField pair.D) := by
      rw [hη4]
      exact imagQuad_div_nat_mul _ hy1_ne_nat
    -- Identity: conj(γ4) * η3 = y2 * y4 * η2
    have hrel_32 : ImagQuadField.conj (d.gamma4 : ImagQuadField pair.D) *
        (η3 : ImagQuadField pair.D) =
        (((d.y2 : ℤ) * (d.y4 : ℤ) : ℤ) : ImagQuadField pair.D) * (η2 : ImagQuadField pair.D) := by
      have hcast_y24 : (((d.y2 : ℤ) * (d.y4 : ℤ) : ℤ) : ImagQuadField pair.D) =
          (d.y2 : ImagQuadField pair.D) * (d.y4 : ImagQuadField pair.D) := by
        push_cast; rfl
      rw [hcast_y24]
      apply imagQuad_mul_nat_cancel hy1_ne_nat
      apply imagQuad_mul_nat_cancel hy1_ne_nat
      calc (ImagQuadField.conj (d.gamma4 : ImagQuadField pair.D) * (η3 : ImagQuadField pair.D)) *
              (d.y1 : ImagQuadField pair.D) * (d.y1 : ImagQuadField pair.D)
          = (ImagQuadField.conj (d.gamma4 : ImagQuadField pair.D) * (d.y1 : ImagQuadField pair.D)) *
              ((η3 : ImagQuadField pair.D) * (d.y1 : ImagQuadField pair.D)) := by ring
        _ = ((d.beta2 : ImagQuadField pair.D) *
              ImagQuadField.conj (d.beta3 : ImagQuadField pair.D)) *
              ((d.beta3 : ImagQuadField pair.D) * (ξ : ImagQuadField pair.D)) := by
            rw [hconj_γ4_mul, hη3_mul]
        _ = ((d.beta3 : ImagQuadField pair.D) *
              ImagQuadField.conj (d.beta3 : ImagQuadField pair.D)) *
              ((d.beta2 : ImagQuadField pair.D) * (ξ : ImagQuadField pair.D)) := by ring
        _ = ((d.y1 : ImagQuadField pair.D) * (d.y2 : ImagQuadField pair.D) *
              (d.y4 : ImagQuadField pair.D)) *
              ((η2 : ImagQuadField pair.D) * (d.y1 : ImagQuadField pair.D)) := by
            rw [hβ3_norm, ← hη2_mul]
        _ = ((d.y2 : ImagQuadField pair.D) * (d.y4 : ImagQuadField pair.D) *
              (η2 : ImagQuadField pair.D)) * (d.y1 : ImagQuadField pair.D) *
              (d.y1 : ImagQuadField pair.D) := by ring
    -- Identity: conj(γ2) * η4 = y2 * y3 * η3
    have hrel_43 : ImagQuadField.conj (d.gamma2 : ImagQuadField pair.D) *
        (η4 : ImagQuadField pair.D) =
        (((d.y2 : ℤ) * (d.y3 : ℤ) : ℤ) : ImagQuadField pair.D) * (η3 : ImagQuadField pair.D) := by
      have hcast_y23 : (((d.y2 : ℤ) * (d.y3 : ℤ) : ℤ) : ImagQuadField pair.D) =
          (d.y2 : ImagQuadField pair.D) * (d.y3 : ImagQuadField pair.D) := by
        push_cast; rfl
      rw [hcast_y23]
      apply imagQuad_mul_nat_cancel hy1_ne_nat
      apply imagQuad_mul_nat_cancel hy1_ne_nat
      calc (ImagQuadField.conj (d.gamma2 : ImagQuadField pair.D) * (η4 : ImagQuadField pair.D)) *
              (d.y1 : ImagQuadField pair.D) * (d.y1 : ImagQuadField pair.D)
          = (ImagQuadField.conj (d.gamma2 : ImagQuadField pair.D) * (d.y1 : ImagQuadField pair.D)) *
              ((η4 : ImagQuadField pair.D) * (d.y1 : ImagQuadField pair.D)) := by ring
        _ = ((d.beta3 : ImagQuadField pair.D) *
              ImagQuadField.conj (d.beta4 : ImagQuadField pair.D)) *
              ((d.beta4 : ImagQuadField pair.D) * (ξ : ImagQuadField pair.D)) := by
            rw [hconj_γ2_mul, hη4_mul]
        _ = ((d.beta4 : ImagQuadField pair.D) *
              ImagQuadField.conj (d.beta4 : ImagQuadField pair.D)) *
              ((d.beta3 : ImagQuadField pair.D) * (ξ : ImagQuadField pair.D)) := by ring
        _ = ((d.y1 : ImagQuadField pair.D) * (d.y2 : ImagQuadField pair.D) *
              (d.y3 : ImagQuadField pair.D)) *
              ((η3 : ImagQuadField pair.D) * (d.y1 : ImagQuadField pair.D)) := by
            rw [hβ4_norm, ← hη3_mul]
        _ = ((d.y2 : ImagQuadField pair.D) * (d.y3 : ImagQuadField pair.D) *
              (η3 : ImagQuadField pair.D)) * (d.y1 : ImagQuadField pair.D) *
              (d.y1 : ImagQuadField pair.D) := by ring
    -- Multiply by v1 and extract integer imaginary parts
    let ζ3 : NumberField.RingOfIntegers (ImagQuadField pair.D) := conjAut pair.D d.beta1 * η3
    let ζ4 : NumberField.RingOfIntegers (ImagQuadField pair.D) := conjAut pair.D d.beta1 * η4
    rcases exists_int_normIm_of_ringOfIntegers ζ3 with ⟨m3, hm3⟩
    rcases exists_int_normIm_of_ringOfIntegers ζ4 with ⟨m4, hm4⟩
    have hζ3_coe : (ζ3 : ImagQuadField pair.D) =
        ImagQuadField.conj (d.beta1 : ImagQuadField pair.D) * (η3 : ImagQuadField pair.D) := rfl
    have hζ4_coe : (ζ4 : ImagQuadField pair.D) =
        ImagQuadField.conj (d.beta1 : ImagQuadField pair.D) * (η4 : ImagQuadField pair.D) := rfl
    have him_eq_32 : (d.y2 : ℤ) * (d.y3 : ℤ) * d.q4 * w 1 + d.n4 * m3 =
        d.v1 * (d.y2 : ℤ) * (d.y4 : ℤ) * w 0 := by
      have hfield : (((d.y2 : ℤ) * (d.y3 : ℤ) * d.q4 : ℤ) : ImagQuadField pair.D) *
            (η3 : ImagQuadField pair.D) +
          (d.n4 : ImagQuadField pair.D) * (ζ3 : ImagQuadField pair.D) =
          ((d.v1 * (d.y2 : ℤ) * (d.y4 : ℤ) : ℤ) : ImagQuadField pair.D) *
            (η2 : ImagQuadField pair.D) := by
        rw [hζ3_coe]
        calc (((d.y2 : ℤ) * (d.y3 : ℤ) * d.q4 : ℤ) : ImagQuadField pair.D) *
                (η3 : ImagQuadField pair.D) +
              (d.n4 : ImagQuadField pair.D) *
                (ImagQuadField.conj (d.beta1 : ImagQuadField pair.D) * (η3 : ImagQuadField pair.D))
            = (((((d.y2 : ℤ) * (d.y3 : ℤ) * d.q4 : ℤ) : ImagQuadField pair.D) +
                (d.n4 : ImagQuadField pair.D) *
                  ImagQuadField.conj (d.beta1 : ImagQuadField pair.D))) *
                (η3 : ImagQuadField pair.D) := by ring
          _ = ((d.v1 : ImagQuadField pair.D) *
                ImagQuadField.conj (d.gamma4 : ImagQuadField pair.D)) *
                (η3 : ImagQuadField pair.D) := by rw [← hv1_conj_γ4]
          _ = (d.v1 : ImagQuadField pair.D) *
                (ImagQuadField.conj (d.gamma4 : ImagQuadField pair.D) *
                  (η3 : ImagQuadField pair.D)) := by ring
          _ = (d.v1 : ImagQuadField pair.D) *
                ((((d.y2 : ℤ) * (d.y4 : ℤ) : ℤ) : ImagQuadField pair.D) *
                  (η2 : ImagQuadField pair.D)) := by rw [hrel_32]
          _ = ((d.v1 * (d.y2 : ℤ) * (d.y4 : ℤ) : ℤ) : ImagQuadField pair.D) *
                (η2 : ImagQuadField pair.D) := by push_cast; ring
      have him := congrArg ImagQuadField.normIm hfield
      rw [ImagQuadField.normIm_add, imagQuad_normIm_intCast_mul, imagQuad_normIm_intCast_mul,
        imagQuad_normIm_intCast_mul, hw1_im, hm3, hw0_im] at him
      exact Int.cast_injective (α := ℚ) (by push_cast at him ⊢; linear_combination him)
    have him_eq_43 : (d.y3 : ℤ) * (d.y4 : ℤ) * d.q2 * w 2 + d.n2 * m4 =
        d.v1 * (d.y2 : ℤ) * (d.y3 : ℤ) * w 1 := by
      have hfield : (((d.y3 : ℤ) * (d.y4 : ℤ) * d.q2 : ℤ) : ImagQuadField pair.D) *
            (η4 : ImagQuadField pair.D) +
          (d.n2 : ImagQuadField pair.D) * (ζ4 : ImagQuadField pair.D) =
          ((d.v1 * (d.y2 : ℤ) * (d.y3 : ℤ) : ℤ) : ImagQuadField pair.D) *
            (η3 : ImagQuadField pair.D) := by
        rw [hζ4_coe]
        calc (((d.y3 : ℤ) * (d.y4 : ℤ) * d.q2 : ℤ) : ImagQuadField pair.D) *
                (η4 : ImagQuadField pair.D) +
              (d.n2 : ImagQuadField pair.D) *
                (ImagQuadField.conj (d.beta1 : ImagQuadField pair.D) * (η4 : ImagQuadField pair.D))
            = (((((d.y3 : ℤ) * (d.y4 : ℤ) * d.q2 : ℤ) : ImagQuadField pair.D) +
                (d.n2 : ImagQuadField pair.D) *
                  ImagQuadField.conj (d.beta1 : ImagQuadField pair.D))) *
                (η4 : ImagQuadField pair.D) := by ring
          _ = ((d.v1 : ImagQuadField pair.D) *
                ImagQuadField.conj (d.gamma2 : ImagQuadField pair.D)) *
                (η4 : ImagQuadField pair.D) := by rw [← hv1_conj_γ2]
          _ = (d.v1 : ImagQuadField pair.D) *
                (ImagQuadField.conj (d.gamma2 : ImagQuadField pair.D) *
                  (η4 : ImagQuadField pair.D)) := by ring
          _ = (d.v1 : ImagQuadField pair.D) *
                ((((d.y2 : ℤ) * (d.y3 : ℤ) : ℤ) : ImagQuadField pair.D) *
                  (η3 : ImagQuadField pair.D)) := by rw [hrel_43]
          _ = ((d.v1 * (d.y2 : ℤ) * (d.y3 : ℤ) : ℤ) : ImagQuadField pair.D) *
                (η3 : ImagQuadField pair.D) := by push_cast; ring
      have him := congrArg ImagQuadField.normIm hfield
      rw [ImagQuadField.normIm_add, imagQuad_normIm_intCast_mul, imagQuad_normIm_intCast_mul,
        imagQuad_normIm_intCast_mul, hw2_im, hm4, hw1_im] at him
      exact Int.cast_injective (α := ℚ) (by push_cast at him ⊢; linear_combination him)
    -- Reduce modulo p to solve for w 1 and w 2
    have hw1_mod : (w 1 : ZMod p) = (w 0 : ZMod p) * θ3⁻¹ := by
      have hmod := congrArg (Int.cast : ℤ → ZMod p) him_eq_32
      push_cast at hmod
      rw [hn4_zmod, zero_mul, add_zero] at hmod
      have hcancel : (d.y2 : ZMod p) ^ 2 * (d.q2 : ZMod p) * θ3 ^ 3 * θ4 ^ 3 ≠ 0 :=
        mul_ne_zero
          (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hy2_ne) hq2_ne) (pow_ne_zero 3 hθ3_ne))
          (pow_ne_zero 3 hθ4_ne)
      apply mul_left_cancel₀ hcancel
      have hmod' : ((d.y2 : ZMod p) ^ 2 * (d.q2 : ZMod p) * θ3 ^ 3 * θ4 ^ 3) * (w 1 : ZMod p) =
          ((d.y2 : ZMod p) ^ 2 * (d.q2 : ZMod p) * θ3 ^ 2 * θ4 ^ 3) * (w 0 : ZMod p) := by
        calc ((d.y2 : ZMod p) ^ 2 * (d.q2 : ZMod p) * θ3 ^ 3 * θ4 ^ 3) * (w 1 : ZMod p)
            = θ3 * ((d.y2 : ZMod p) * (θ3 ^ 2 * (d.y2 : ZMod p)) *
                ((d.q2 : ZMod p) * θ4 ^ 3) * (w 1 : ZMod p)) := by ring
          _ = θ3 * ((d.y2 : ZMod p) * (d.y3 : ZMod p) * (d.q4 : ZMod p) * (w 1 : ZMod p)) := by
              rw [← hy3_eq, ← hq4_eq]
          _ = θ3 * ((d.v1 : ZMod p) * (d.y2 : ZMod p) * (d.y4 : ZMod p) * (w 0 : ZMod p)) := by
              rw [hmod]
          _ = θ3 * (((d.q2 : ZMod p) * θ3 * θ4) * (d.y2 : ZMod p) *
                (θ4 ^ 2 * (d.y2 : ZMod p)) * (w 0 : ZMod p)) := by rw [hv1_eq, hy4_eq]
          _ = ((d.y2 : ZMod p) ^ 2 * (d.q2 : ZMod p) * θ3 ^ 2 * θ4 ^ 3) * (w 0 : ZMod p) := by ring
      rw [hmod']
      calc ((d.y2 : ZMod p) ^ 2 * (d.q2 : ZMod p) * θ3 ^ 2 * θ4 ^ 3) * (w 0 : ZMod p)
          = ((d.y2 : ZMod p) ^ 2 * (d.q2 : ZMod p) * θ3 ^ 2 * θ4 ^ 3) * (θ3 * θ3⁻¹) *
              (w 0 : ZMod p) := by rw [mul_inv_cancel₀ hθ3_ne, mul_one]
        _ = ((d.y2 : ZMod p) ^ 2 * (d.q2 : ZMod p) * θ3 ^ 3 * θ4 ^ 3) *
              ((w 0 : ZMod p) * θ3⁻¹) := by ring
    have hw2_mod : (w 2 : ZMod p) = (w 0 : ZMod p) * θ4⁻¹ := by
      have hmod := congrArg (Int.cast : ℤ → ZMod p) him_eq_43
      push_cast at hmod
      rw [hn2_zmod, zero_mul, add_zero] at hmod
      have hcancel : (d.y3 : ZMod p) * (d.y2 : ZMod p) * (d.q2 : ZMod p) * θ4 ^ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero hy3_ne hy2_ne) hq2_ne) (pow_ne_zero 2 hθ4_ne)
      apply mul_left_cancel₀ hcancel
      have hmod' : ((d.y3 : ZMod p) * (d.y2 : ZMod p) * (d.q2 : ZMod p) * θ4 ^ 2) *
            (w 2 : ZMod p) =
          ((d.y3 : ZMod p) * (d.y2 : ZMod p) * (d.q2 : ZMod p) * θ4) * (w 0 : ZMod p) := by
        calc ((d.y3 : ZMod p) * (d.y2 : ZMod p) * (d.q2 : ZMod p) * θ4 ^ 2) * (w 2 : ZMod p)
            = (d.y3 : ZMod p) * (θ4 ^ 2 * (d.y2 : ZMod p)) * (d.q2 : ZMod p) *
                (w 2 : ZMod p) := by ring
          _ = (d.y3 : ZMod p) * (d.y4 : ZMod p) * (d.q2 : ZMod p) * (w 2 : ZMod p) := by
              rw [← hy4_eq]
          _ = (d.v1 : ZMod p) * (d.y2 : ZMod p) * (d.y3 : ZMod p) * (w 1 : ZMod p) := hmod
          _ = ((d.q2 : ZMod p) * θ3 * θ4) * (d.y2 : ZMod p) * (d.y3 : ZMod p) *
                ((w 0 : ZMod p) * θ3⁻¹) := by rw [hv1_eq, hw1_mod]
          _ = ((d.y3 : ZMod p) * (d.y2 : ZMod p) * (d.q2 : ZMod p) * θ4) * (θ3 * θ3⁻¹) *
                (w 0 : ZMod p) := by ring
          _ = ((d.y3 : ZMod p) * (d.y2 : ZMod p) * (d.q2 : ZMod p) * θ4) * (w 0 : ZMod p) := by
              rw [mul_inv_cancel₀ hθ3_ne, mul_one]
      rw [hmod']
      calc ((d.y3 : ZMod p) * (d.y2 : ZMod p) * (d.q2 : ZMod p) * θ4) * (w 0 : ZMod p)
          = ((d.y3 : ZMod p) * (d.y2 : ZMod p) * (d.q2 : ZMod p) * θ4) * (θ4 * θ4⁻¹) *
              (w 0 : ZMod p) := by rw [mul_inv_cancel₀ hθ4_ne, mul_one]
        _ = ((d.y3 : ZMod p) * (d.y2 : ZMod p) * (d.q2 : ZMod p) * θ4 ^ 2) *
              ((w 0 : ZMod p) * θ4⁻¹) := by ring
    ext i
    fin_cases i
    · simp [red, hc]
    · simpa [red, hc] using hw1_mod
    · simpa [red, hc] using hw2_mod
  -- Show the reduction of fourthIdealImage d modulo p is nonzero
  have hex_nz : ∃ w0 ∈ fourthIdealImage d, red w0 ≠ 0 := by
    by_contra hall_not
    have hall : ∀ w ∈ fourthIdealImage d, red w = 0 := fun w hw =>
      Classical.byContradiction fun hne => hall_not ⟨w, hw, hne⟩
    let v' : Fin 3 → ℤ := ![d.v2, d.v3, d.v4]
    have hv'_mem : v' ∈ fourthIdealImage d := by
      rw [← hclosure]
      exact AddSubgroup.subset_closure (Set.mem_insert (![d.v2, d.v3, d.v4]) {z'})
    have hz'_mem : z' ∈ fourthIdealImage d := by
      rw [← hclosure]
      exact AddSubgroup.subset_closure
        (Set.mem_insert_of_mem (![d.v2, d.v3, d.v4]) (Set.mem_singleton z'))
    have hv'_dvd : ∀ i : Fin 3, (p : ℤ) ∣ v' i := fun i =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd (v' i) p).mp (congrFun (hall v' hv'_mem) i)
    have hz'_dvd : ∀ i : Fin 3, (p : ℤ) ∣ z' i := fun i =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd (z' i) p).mp (congrFun (hall z' hz'_mem) i)
    let a : Fin 3 → ℤ := fun i => v' i / (p : ℤ)
    let b : Fin 3 → ℤ := fun i => z' i / (p : ℤ)
    have hv'_smul : v' = (p : ℤ) • a := by
      ext i
      exact (Int.mul_ediv_cancel' (hv'_dvd i)).symm
    have hz'_smul : z' = (p : ℤ) • b := by
      ext i
      exact (Int.mul_ediv_cancel' (hz'_dvd i)).symm
    have hcross_smul : crossProduct v' z' = (p : ℤ) • ((p : ℤ) • crossProduct a b) := by
      rw [hv'_smul, hz'_smul, map_smul, map_smul, LinearMap.smul_apply]
    have hnF_dvd : ∀ i : Fin 3, (p : ℤ) ^ 2 ∣ d.nF i := by
      intro i
      have hi := congrFun hcross i
      rw [hcross_smul] at hi
      simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply] at hi
      refine ⟨-(crossProduct a b i), ?_⟩
      linarith
    have hp2_dvd_n : ∀ i : Fin 3, p ^ 2 ∣ (d.nF i).natAbs := by
      intro i
      have h := Int.natAbs_dvd_natAbs.mpr (hnF_dvd i)
      simpa using h
    have hp2_dvd_g : p ^ 2 ∣ d.g :=
      Nat.dvd_gcd (hp2_dvd_n 0) (Nat.dvd_gcd (hp2_dvd_n 1) (hp2_dvd_n 2))
    have hg_ne : d.g ≠ 0 := by
      intro h0
      have hn2_0 : d.n2.natAbs = 0 := (Nat.gcd_eq_zero_iff.mp h0).1
      have hn2_eq0 : d.n2 = 0 := Int.natAbs_eq_zero.mp hn2_0
      exact hd.2.2 (by simp [hn2_eq0])
    have h2_le : 2 ≤ d.g.factorization p :=
      (hp_prime.pow_dvd_iff_le_factorization hg_ne).mp hp2_dvd_g
    have hfac_eq : d.g.factorization p = 1 := by
      have h1 := hg_fac p hp_bad
      rw [hτ] at h1
      simpa using h1
    omega
  -- Conclude set equality
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    exact ⟨(w 0 : ZMod p), (hred_eq w hw).symm⟩
  · intro hx
    rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hx
    rcases hx with ⟨t, rfl⟩
    rcases hex_nz with ⟨w0, hw0, hw0_ne⟩
    have hw0_red : red w0 = (w0 0 : ZMod p) • c := hred_eq w0 hw0
    have hw0_0_ne : (w0 0 : ZMod p) ≠ 0 := by
      intro h0
      apply hw0_ne
      rw [hw0_red, h0, zero_smul]
    let s : ZMod p := t * (w0 0 : ZMod p)⁻¹
    refine ⟨(s.val : ℤ) • w0, (fourthIdealImage d).zsmul_mem hw0 (s.val : ℤ), ?_⟩
    have hred_smul : red ((s.val : ℤ) • w0) = s • red w0 := by
      ext i
      change ((((s.val : ℤ) • w0) i : ℤ) : ZMod p) = s * (w0 i : ZMod p)
      rw [Pi.smul_apply, zsmul_eq_mul, Int.cast_id, Int.cast_mul, Int.cast_natCast,
        ZMod.natCast_zmod_val]
    change red ((s.val : ℤ) • w0) = t • c
    rw [hred_smul, hw0_red, smul_smul]
    congr 1
    dsimp only [s]
    field_simp [hw0_0_ne]

end Cl3SecondMoment
end
