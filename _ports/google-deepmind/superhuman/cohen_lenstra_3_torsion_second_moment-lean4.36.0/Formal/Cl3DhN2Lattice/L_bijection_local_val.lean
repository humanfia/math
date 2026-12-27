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
import Formal.Cl3DhN2Lattice.D_quad_order
import Formal.Cl3DhN2Lattice.D_syzygy
import Formal.Cl3DhN2Lattice.D_valid
import Formal.Cl3DhN2Lattice.L_disc_factor
import Formal.Cl3DhN2Lattice.L_quad_field_basis
import Formal.Cl3DhN2Lattice.L_quad_order_basis
import Formal.Cl3DhN2Lattice.L_norm_eq_index
import Formal.Cl3DhN2Lattice.L_prime_splitting
import Formal.Cl3DhN2Lattice.L_syzygy_a
import Formal.Cl3DhN2Lattice.D_Dp

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private def toC (D₀ : ℕ) : quadInt D₀ →+* ℂ :=
  (quadField D₀).val.toRingHom.comp (algebraMap (quadInt D₀) (quadField D₀))

private theorem toC_apply (D₀ : ℕ) (ξ : quadInt D₀) :
    toC D₀ ξ = ((algebraMap (quadInt D₀) (quadField D₀) ξ : quadField D₀) : ℂ) :=
  rfl

private theorem toC_injective (D₀ : ℕ) : Function.Injective (toC D₀) :=
  Subtype.val_injective.comp (IsFractionRing.injective (quadInt D₀) (quadField D₀))

private theorem isNegFundDisc_pos {D₀ : ℕ} (hD₀ : IsNegFundDisc D₀) : 1 ≤ D₀ := by
  rcases hD₀ with ⟨h, _⟩ | ⟨m, rfl, hm, _⟩ <;> omega

private theorem isNegFundDisc_isNegDisc {D₀ : ℕ} (hD₀ : IsNegFundDisc D₀) : IsNegDisc D₀ := by
  refine ⟨isNegFundDisc_pos hD₀, ?_⟩
  rcases hD₀ with ⟨h, _⟩ | ⟨m, rfl, hm, _⟩ <;> omega

private theorem sqrt_mul_sq_nat (f D₀ : ℕ) :
    (Real.sqrt ((f ^ 2 * D₀ : ℕ) : ℝ) : ℂ) = (f : ℂ) * (Real.sqrt (D₀ : ℝ) : ℂ) := by
  have h : Real.sqrt ((f ^ 2 * D₀ : ℕ) : ℝ) = (f : ℝ) * Real.sqrt (D₀ : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow, Real.sqrt_mul (sq_nonneg (f : ℝ)),
      Real.sqrt_sq (Nat.cast_nonneg f)]
  exact_mod_cast h

private theorem ideal_mul_ne_bot {D₀ : ℕ} {I J : Ideal (quadInt D₀)}
    (hI : I ≠ ⊥) (hJ : J ≠ ⊥) : I * J ≠ ⊥ := by
  rw [← Ideal.zero_eq_bot] at hI hJ ⊢
  exact mul_ne_zero hI hJ

private theorem ideal_pow_ne_bot {D₀ : ℕ} {I : Ideal (quadInt D₀)}
    (hI : I ≠ ⊥) (n : ℕ) : I ^ n ≠ ⊥ := by
  rw [← Ideal.zero_eq_bot] at hI ⊢
  exact pow_ne_zero n hI

private theorem quadInt_intCast_ne_zero {D₀ : ℕ} {m : ℤ} (hm : m ≠ 0) :
    (m : quadInt D₀) ≠ 0 := by
  intro h0
  have : (m : ℂ) = 0 := by simpa using congr_arg (toC D₀) h0
  exact hm (by exact_mod_cast this)

private theorem quadInt_natCast_ne_zero {D₀ p : ℕ} (hp : p ≠ 0) :
    (p : quadInt D₀) ≠ 0 := by
  simpa only [Int.cast_natCast] using
    quadInt_intCast_ne_zero (D₀ := D₀) (Nat.cast_ne_zero.mpr hp)

private theorem quadInt_span_nat_ne_bot {D₀ p : ℕ} (hp : p ≠ 0) :
    Ideal.span {(p : quadInt D₀)} ≠ ⊥ := by
  rw [ne_eq, Ideal.span_singleton_eq_bot]
  exact quadInt_natCast_ne_zero hp

private theorem quadInt_norm_eq {D₀ f D : ℕ} (hD₀ : IsNegFundDisc D₀)
    (hD_eq : D = f ^ 2 * D₀) (ξ : quadInt D₀) (a b : ℤ)
    (hξ : toC D₀ ξ = ((a : ℂ) + (b : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2) :
    4 * Algebra.norm ℤ ξ = a ^ 2 + (D : ℤ) * b ^ 2 := by
  have hD₀_pos : 1 ≤ D₀ := isNegFundDisc_pos hD₀
  have hD₀_neg : IsNegDisc D₀ := isNegFundDisc_isNegDisc hD₀
  obtain ⟨e, he⟩ := (quadField_ringOfIntegers_eq.2.1 D₀ hD₀).1
  obtain ⟨b₀, hb₀0, hb₀1⟩ := (quadOrder_mem_iff D₀ 1 D₀ hD₀_neg hD₀ le_rfl (by simp)).1.2.2.1
  let eLin : quadOrder D₀ ≃ₗ[ℤ] quadInt D₀ := e.toAddEquiv.toIntLinearEquiv
  let b' : Module.Basis (Fin 2) ℤ (quadInt D₀) := b₀.map eLin
  have hb'0_C : toC D₀ (b' 0) = 1 := by
    change toC D₀ (e (b₀ 0)) = 1
    rw [toC_apply, he, hb₀0]
  have hb'1_C : toC D₀ (b' 1) = ((D₀ : ℂ) + Complex.I * (Real.sqrt D₀ : ℂ)) / 2 := by
    change toC D₀ (e (b₀ 1)) = _
    rw [toC_apply, he, hb₀1]
  have hb'0 : b' 0 = 1 := toC_injective D₀ (by rw [hb'0_C, map_one])
  have h4dvd : (4 : ℤ) ∣ (D₀ : ℤ) ^ 2 + (D₀ : ℤ) := by
    rcases hD₀_neg.2 with hmod | hmod
    · have h0 : (D₀ : ℤ) % 4 = 0 := by omega
      have : ((D₀ : ℤ) ^ 2 + (D₀ : ℤ)) % 4 = 0 := by
        rw [Int.add_emod, sq, Int.mul_emod, h0]; norm_num
      exact Int.dvd_of_emod_eq_zero this
    · have h3 : (D₀ : ℤ) % 4 = 3 := by omega
      have : ((D₀ : ℤ) ^ 2 + (D₀ : ℤ)) % 4 = 0 := by
        rw [Int.add_emod, sq, Int.mul_emod, h3]; norm_num
      exact Int.dvd_of_emod_eq_zero this
  obtain ⟨c, hc⟩ := h4dvd
  have hsq_I : (Complex.I * (Real.sqrt D₀ : ℂ)) ^ 2 = -(D₀ : ℂ) := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg D₀),
      Complex.ofReal_natCast, neg_one_mul]
  have hb'1_sq : b' 1 * b' 1 = (-c) • b' 0 + (D₀ : ℤ) • b' 1 := by
    apply toC_injective D₀
    rw [map_mul, map_add, map_zsmul, map_zsmul, hb'0_C, hb'1_C]
    have hcC : (4 : ℂ) * (c : ℂ) = (D₀ : ℂ) ^ 2 + (D₀ : ℂ) := by
      exact_mod_cast hc.symm
    simp only [zsmul_eq_mul, Int.cast_neg, Int.cast_natCast, mul_one]
    linear_combination (1 / 4 : ℂ) * hsq_I + (1 / 4 : ℂ) * hcC
  set m : ℤ := b'.repr ξ 0
  set n : ℤ := b'.repr ξ 1
  have hξ_eq : ξ = m • b' 0 + n • b' 1 := by
    have := (b'.sum_repr ξ).symm
    rw [Fin.sum_univ_two] at this
    exact this
  have hmul0 : ξ * b' 0 = m • b' 0 + n • b' 1 := by
    rw [hb'0, mul_one, hξ_eq, hb'0]
  have hmul1 : ξ * b' 1 = (-(n * c)) • b' 0 + (m + n * (D₀ : ℤ)) • b' 1 := by
    calc ξ * b' 1 = (m • b' 0 + n • b' 1) * b' 1 := by rw [← hξ_eq]
      _ = m • (b' 0 * b' 1) + n • (b' 1 * b' 1) := by
          rw [add_mul, smul_mul_assoc, smul_mul_assoc]
      _ = m • b' 1 + n • ((-c) • b' 0 + (D₀ : ℤ) • b' 1) := by
          rw [hb'0, one_mul, hb'1_sq, hb'0]
      _ = (-(n * c)) • b' 0 + (m + n * (D₀ : ℤ)) • b' 1 := by
          rw [smul_add, smul_smul, smul_smul, add_smul, mul_neg]
          abel
  have hrepr : ∀ (u v : ℤ),
      b'.repr (u • b' 0 + v • b' 1) 0 = u ∧ b'.repr (u • b' 0 + v • b' 1) 1 = v := by
    intro u v
    have h : b'.repr (u • b' 0 + v • b' 1) =
        u • Finsupp.single (0 : Fin 2) (1 : ℤ) + v • Finsupp.single (1 : Fin 2) (1 : ℤ) := by
      rw [map_add, map_zsmul, map_zsmul, b'.repr_self, b'.repr_self]
    rw [h]
    simp
  have hnorm_eq : Algebra.norm ℤ ξ = m * (m + n * (D₀ : ℤ)) + n ^ 2 * c := by
    rw [Algebra.norm_eq_matrix_det b' ξ, Matrix.det_fin_two]
    have h00 : Algebra.leftMulMatrix b' ξ 0 0 = m := by
      rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
      change b'.repr (ξ * b' 0) 0 = m
      rw [hmul0]; exact (hrepr m n).1
    have h10 : Algebra.leftMulMatrix b' ξ 1 0 = n := by
      rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
      change b'.repr (ξ * b' 0) 1 = n
      rw [hmul0]; exact (hrepr m n).2
    have h01 : Algebra.leftMulMatrix b' ξ 0 1 = -(n * c) := by
      rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
      change b'.repr (ξ * b' 1) 0 = -(n * c)
      rw [hmul1]; exact (hrepr (-(n * c)) (m + n * (D₀ : ℤ))).1
    have h11 : Algebra.leftMulMatrix b' ξ 1 1 = m + n * (D₀ : ℤ) := by
      rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
      change b'.repr (ξ * b' 1) 1 = m + n * (D₀ : ℤ)
      rw [hmul1]; exact (hrepr (-(n * c)) (m + n * (D₀ : ℤ))).2
    rw [h00, h10, h01, h11]
    ring
  have hξ_C1 : toC D₀ ξ =
      ((((2 * m + n * (D₀ : ℤ) : ℤ) : ℚ) / 2 : ℚ) : ℂ) +
        ((((n : ℤ) : ℚ) / 2 : ℚ) : ℂ) * (Complex.I * (Real.sqrt D₀ : ℂ)) := by
    conv_lhs => rw [hξ_eq]
    rw [map_add, map_zsmul, map_zsmul, hb'0_C, hb'1_C]
    push_cast
    ring
  have hξ_C2 : toC D₀ ξ =
      ((((a : ℤ) : ℚ) / 2 : ℚ) : ℂ) +
        (((((f : ℤ) * b : ℤ) : ℚ) / 2 : ℚ) : ℂ) * (Complex.I * (Real.sqrt D₀ : ℂ)) := by
    rw [hξ, hD_eq, sqrt_mul_sq_nat]
    push_cast
    ring
  have huniq := (quadField_ringOfIntegers_eq.1 D₀ hD₀_pos).2.2.2.1
    (((2 * m + n * (D₀ : ℤ) : ℤ) : ℚ) / 2) ((n : ℚ) / 2)
    ((a : ℚ) / 2) ((((f : ℤ) * b : ℤ) : ℚ) / 2)
    (hξ_C1.symm.trans hξ_C2)
  have ha_eq : 2 * m + n * (D₀ : ℤ) = a := by
    have hq : ((2 * m + n * (D₀ : ℤ) : ℤ) : ℚ) = (a : ℚ) := by linarith [huniq.1]
    exact_mod_cast hq
  have hn_eq : n = (f : ℤ) * b := by
    have hq : (n : ℚ) = (((f : ℤ) * b : ℤ) : ℚ) := by linarith [huniq.2]
    exact_mod_cast hq
  rw [hnorm_eq, ← ha_eq, hD_eq]
  push_cast
  rw [hn_eq]
  linear_combination -((f : ℤ) * b) ^ 2 * hc

private theorem maxIdealNorm_pos {D₀ : ℕ} (hD₀ : IsNegFundDisc D₀)
    {I : Ideal (quadInt D₀)} (hI : I ≠ ⊥) : 0 < maxIdealNorm D₀ I := by
  obtain ⟨e, _⟩ := (quadField_ringOfIntegers_eq.2.1 D₀ hD₀).1
  let J : Ideal (quadOrder D₀) := Ideal.comap e.toRingHom I
  have hJ : J ≠ ⊥ := by
    intro hbot
    apply hI
    rw [eq_bot_iff]
    intro x hx
    have hmem : e.symm x ∈ J := by
      change e (e.symm x) ∈ I
      simpa using hx
    rw [hbot, Ideal.mem_bot] at hmem
    have : x = 0 := by simpa using congr_arg e hmem
    simp [this]
  have hfinJ : Finite (quadOrder D₀ ⧸ J) :=
    ((quadOrder_norm_eq_index D₀ (isNegFundDisc_isNegDisc hD₀)).2.2.2 J hJ).1
  have hmap : Ideal.map e.toRingHom J = I := by
    apply le_antisymm
    · exact Ideal.map_comap_le
    · intro x hx
      have : e.symm x ∈ J := by
        change e (e.symm x) ∈ I
        simpa using hx
      simpa using Ideal.mem_map_of_mem e.toRingHom this
  let eqv := Ideal.quotientEquiv J I e hmap.symm
  have : Finite (quadInt D₀ ⧸ I) := Finite.of_equiv _ eqv.toEquiv
  exact Nat.card_pos

private theorem mult_eq_zero_of_not_dvd {R : Type*} [CommRing R] {P I : Ideal R}
    (h : ¬ P ∣ I) : multiplicity P I = 0 := by
  by_contra hne
  have h1 : 1 ≤ multiplicity P I := Nat.one_le_iff_ne_zero.mpr hne
  exact h ((pow_one P ▸ pow_dvd_pow P h1).trans (pow_multiplicity_dvd P I))

private theorem finiteMultiplicity_of_norm_ge_two {D₀ : ℕ} (hD₀ : IsNegFundDisc D₀)
    {P I : Ideal (quadInt D₀)} (hP0 : P ≠ ⊥) (hPnorm : 2 ≤ maxIdealNorm D₀ P)
    (hI0 : I ≠ ⊥) : FiniteMultiplicity P I := by
  have hmul := (quadInt_prime_splitting D₀ hD₀).2.2.1.2
  have hone := (quadInt_prime_splitting D₀ hD₀).2.2.1.1
  have hpow : ∀ k : ℕ, maxIdealNorm D₀ (P ^ k) = maxIdealNorm D₀ P ^ k := by
    intro k
    induction k with
    | zero =>
      simpa [Ideal.one_eq_top] using hone
    | succ k ih =>
      rw [pow_succ, pow_succ, hmul (P ^ k) P (ideal_pow_ne_bot hP0 k) hP0, ih]
  refine ⟨maxIdealNorm D₀ I, ?_⟩
  rintro ⟨J, hJeq⟩
  have hJ0 : J ≠ ⊥ := by
    intro hbot
    apply hI0
    rw [hJeq, hbot, Ideal.mul_bot]
  have hJpos : 1 ≤ maxIdealNorm D₀ J := maxIdealNorm_pos hD₀ hJ0
  have hnormI : maxIdealNorm D₀ I =
      maxIdealNorm D₀ P ^ (maxIdealNorm D₀ I + 1) * maxIdealNorm D₀ J :=
    calc maxIdealNorm D₀ I
        = maxIdealNorm D₀ (P ^ (maxIdealNorm D₀ I + 1) * J) := congr_arg _ hJeq
      _ = maxIdealNorm D₀ (P ^ (maxIdealNorm D₀ I + 1)) * maxIdealNorm D₀ J :=
          hmul _ _ (ideal_pow_ne_bot hP0 _) hJ0
      _ = maxIdealNorm D₀ P ^ (maxIdealNorm D₀ I + 1) * maxIdealNorm D₀ J := by rw [hpow]
  have h2pow : 2 ^ (maxIdealNorm D₀ I + 1) ≤ maxIdealNorm D₀ P ^ (maxIdealNorm D₀ I + 1) :=
    Nat.pow_le_pow_left hPnorm _
  have hlt : maxIdealNorm D₀ I < 2 ^ (maxIdealNorm D₀ I + 1) := by
    have := Nat.lt_two_pow_self (n := maxIdealNorm D₀ I + 1)
    omega
  have hge : maxIdealNorm D₀ P ^ (maxIdealNorm D₀ I + 1) ≤ maxIdealNorm D₀ I := by
    conv_rhs => rw [hnormI]
    exact Nat.le_mul_of_pos_right _ hJpos
  omega

private theorem ideal_mult_mul {D₀ : ℕ} (hD₀ : IsNegFundDisc D₀)
    {P I J : Ideal (quadInt D₀)} (hP_prime : P.IsPrime) (hP0 : P ≠ ⊥)
    (hPnorm : 2 ≤ maxIdealNorm D₀ P) (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    multiplicity P (I * J) = multiplicity P I + multiplicity P J :=
  multiplicity_mul (Ideal.prime_of_isPrime hP0 hP_prime)
    (finiteMultiplicity_of_norm_ge_two hD₀ hP0 hPnorm (ideal_mul_ne_bot hI hJ))

private theorem ideal_mult_pow {D₀ : ℕ} (hD₀ : IsNegFundDisc D₀)
    {P I : Ideal (quadInt D₀)} (hP_prime : P.IsPrime) (hP0 : P ≠ ⊥)
    (hPnorm : 2 ≤ maxIdealNorm D₀ P) (hI : I ≠ ⊥) (n : ℕ) :
    multiplicity P (I ^ n) = n * multiplicity P I := by
  induction n with
  | zero =>
    rw [pow_zero, zero_mul]
    apply mult_eq_zero_of_not_dvd
    intro h
    have htop : (⊤ : Ideal (quadInt D₀)) ≤ P := by
      rw [← Ideal.one_eq_top]; exact Ideal.le_of_dvd h
    exact hP_prime.ne_top (top_unique htop)
  | succ n ih =>
    rw [pow_succ, ideal_mult_mul hD₀ hP_prime hP0 hPnorm (ideal_pow_ne_bot hI n) hI, ih]
    ring

private theorem not_sq_dvd_pow_of_le_one {D₀ p : ℕ} (hD₀ : IsNegFundDisc D₀) (hp : p.Prime)
    {P : Ideal (quadInt D₀)} (hP0 : P ≠ ⊥) (hP_norm : maxIdealNorm D₀ P = p)
    {k : ℕ} (hk : k ≤ 1) : ¬ (P ^ 2 ∣ P ^ k) := by
  rintro ⟨J, hJ⟩
  have hmul := (quadInt_prime_splitting D₀ hD₀).2.2.1.2
  have hone := (quadInt_prime_splitting D₀ hD₀).2.2.1.1
  have hJ0 : J ≠ ⊥ := by
    intro hbot
    exact ideal_pow_ne_bot hP0 k (by rw [hJ, hbot, Ideal.mul_bot])
  have hJpos : 1 ≤ maxIdealNorm D₀ J := maxIdealNorm_pos hD₀ hJ0
  have hP2_norm : maxIdealNorm D₀ (P ^ 2) = p ^ 2 := by
    rw [sq, sq, hmul P P hP0 hP0, hP_norm]
  have hn : maxIdealNorm D₀ (P ^ k) = p ^ 2 * maxIdealNorm D₀ J := by
    rw [hJ, hmul (P ^ 2) J (ideal_pow_ne_bot hP0 2) hJ0, hP2_norm]
  interval_cases k
  · rw [pow_zero, Ideal.one_eq_top, hone] at hn
    have h4 : 4 ≤ p ^ 2 * maxIdealNorm D₀ J :=
      calc 4 = 2 ^ 2 * 1 := by norm_num
        _ ≤ p ^ 2 * maxIdealNorm D₀ J := Nat.mul_le_mul (Nat.pow_le_pow_left hp.two_le 2) hJpos
    omega
  · rw [pow_one, hP_norm] at hn
    have h2 : 2 ≤ p * maxIdealNorm D₀ J :=
      calc 2 = 2 * 1 := by norm_num
        _ ≤ p * maxIdealNorm D₀ J := Nat.mul_le_mul hp.two_le hJpos
    have hlt : p < p * (p * maxIdealNorm D₀ J) :=
      calc p = p * 1 := (mul_one p).symm
        _ < p * (p * maxIdealNorm D₀ J) := Nat.mul_lt_mul_of_pos_left (by omega) hp.pos
    rw [sq, mul_assoc] at hn
    omega

private theorem map_conj_conj (D₀ : ℕ) (I : Ideal (quadInt D₀)) :
    Ideal.map (maxOrderConj D₀).toRingHom (Ideal.map (maxOrderConj D₀).toRingHom I) = I := by
  rw [Ideal.map_map]
  have hid : (maxOrderConj D₀).toRingHom.comp (maxOrderConj D₀).toRingHom = RingHom.id _ :=
    RingHom.ext fun x => (maxOrderConj D₀).left_inv x
  rw [hid, Ideal.map_id]

private theorem not_dvd_of_second_coord {D₀ f D p : ℕ} (hD₀ : IsNegFundDisc D₀)
    (hD_eq : D = f ^ 2 * D₀) (hp : p.Prime) (hpf : ¬ p ∣ f)
    {a b : ℤ} (hpb : ¬ ((p : ℤ) ∣ b)) (ξ : quadInt D₀)
    (hξ : toC D₀ ξ = ((a : ℂ) + (b : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2) :
    ¬ ((p : quadInt D₀) ∣ ξ) := by
  rintro ⟨η, hη⟩
  have hD₀_pos : 1 ≤ D₀ := isNegFundDisc_pos hD₀
  obtain ⟨e, he⟩ := (quadField_ringOfIntegers_eq.2.1 D₀ hD₀).1
  have hmem : toC D₀ η ∈ quadOrder D₀ := by
    have := he (e.symm η)
    simp only [RingEquiv.apply_symm_apply] at this
    rw [toC_apply, this]
    exact (e.symm η).2
  obtain ⟨m, n, hmn⟩ := (quadField_ringOfIntegers_eq.2.1 D₀ hD₀).2 (toC D₀ η) |>.mp hmem
  have h1 : toC D₀ ξ =
      ((a : ℚ) / 2 : ℚ) + (((((f : ℤ) * b : ℤ) : ℚ) / 2 : ℚ) : ℂ) *
        (Complex.I * (Real.sqrt D₀ : ℂ)) := by
    rw [hξ, hD_eq, sqrt_mul_sq_nat]
    push_cast
    ring
  have h2 : toC D₀ ξ =
      ((((p : ℤ) * (2 * m + n * (D₀ : ℤ)) : ℤ) : ℚ) / 2 : ℚ) +
        (((((p : ℤ) * n : ℤ) : ℚ) / 2 : ℚ) : ℂ) *
          (Complex.I * (Real.sqrt D₀ : ℂ)) := by
    rw [hη, map_mul, map_natCast, hmn]
    push_cast
    ring
  have huniq := (quadField_ringOfIntegers_eq.1 D₀ hD₀_pos).2.2.2.1
    ((a : ℚ) / 2) ((((f : ℤ) * b : ℤ) : ℚ) / 2)
    ((((p : ℤ) * (2 * m + n * (D₀ : ℤ)) : ℤ) : ℚ) / 2) ((((p : ℤ) * n : ℤ) : ℚ) / 2)
    (h1.symm.trans h2)
  have hfb : (f : ℤ) * b = (p : ℤ) * n := by
    have hq : (((f : ℤ) * b : ℤ) : ℚ) = (((p : ℤ) * n : ℤ) : ℚ) := by linarith [huniq.2]
    exact_mod_cast hq
  have hdvd : (p : ℤ) ∣ (f : ℤ) * b := ⟨n, hfb⟩
  have hpZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  rcases hpZ.dvd_or_dvd hdvd with h | h
  · exact hpf (Int.natCast_dvd_natCast.mp h)
  · exact hpb h

private theorem not_dvd_of_valid_beta {D₀ f D p : ℕ} (hD : IsNegDisc D)
    (hD₀ : IsNegFundDisc D₀) (hf : 1 ≤ f) (hD_eq : D = f ^ 2 * D₀)
    (hp : p.Prime) (hpf : ¬ p ∣ f) {w t : ℤ}
    (hmod : (2 : ℤ) ∣ w - t * (D : ℤ))
    (hnot : ¬ ((p : ℤ) ∣ w ∧ (p : ℤ) ∣ t ∧
      (2 : ℤ) ∣ w / (p : ℤ) - (t / (p : ℤ)) * (D : ℤ)))
    (β : quadInt D₀)
    (hβ : toC D₀ β = ((w : ℂ) + (t : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2) :
    ¬ ((p : quadInt D₀) ∣ β) := by
  rintro ⟨η, hη⟩
  have hq := quadOrder_mem_iff D f D₀ hD hD₀ hf hD_eq
  have hβ_mem : ((w : ℂ) + (t : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2 ∈ quadOrder D := by
    rw [hq.2.1]
    exact Int.modEq_iff_dvd.mpr (dvd_sub_comm.mp hmod)
  have h5 := hq.2.2.2.2 p hp hpf _ hβ_mem
  have hex_max : ∃ α : quadInt D₀,
      ((w : ℂ) + (t : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2 =
        (p : ℂ) * ((algebraMap (quadInt D₀) (quadField D₀) α : quadField D₀) : ℂ) := by
    refine ⟨η, ?_⟩
    rw [← hβ, hη, map_mul, map_natCast, toC_apply]
  have hex_ord := h5.mpr hex_max
  obtain ⟨hpw, hpt, hdiv_mod⟩ := (hq.2.2.1 p hp w t hβ_mem).1.mp hex_ord
  exact hnot ⟨hpw, hpt, dvd_sub_comm.mp (Int.modEq_iff_dvd.mp hdiv_mod)⟩

private theorem le_mul_of_isMaximal_ne {R : Type*} [CommRing R] {P Q I : Ideal R}
    (hP : P.IsMaximal) (hQ : Q.IsMaximal) (hne : P ≠ Q)
    (hPI : I ≤ P) (hQI : I ≤ Q) : I ≤ P * Q := by
  have hsup : P ⊔ Q = ⊤ := hP.coprime_of_ne hQ hne
  have h1 : (1 : R) ∈ P ⊔ Q := by rw [hsup]; trivial
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1
  intro x hx
  have hx1 : x = a * x + x * b := by
    calc x = x * 1 := (mul_one x).symm
      _ = x * (a + b) := by rw [hab]
      _ = a * x + x * b := by ring
  rw [hx1]
  exact add_mem (Ideal.mul_mem_mul ha (hQI hx)) (Ideal.mul_mem_mul (hPI hx) hb)

private theorem syzygyAlg_toC_rel {D : ℕ} {d : ℚ} (hd : (D : ℚ) = d) :
    let φ : QuadraticAlgebra ℚ (-d) 0 → ℂ := fun ξ =>
      (ξ.re : ℂ) + (ξ.im : ℂ) * (Complex.I * (Real.sqrt D : ℂ))
    (∀ a b, φ (a * b) = φ a * φ b) ∧
    (∀ (c : ℚ) b, φ (c • b) = (c : ℂ) * φ b) ∧
    (∀ a, φ (a ^ 3) = φ a ^ 3) := by
  intro φ
  have hsq : (Complex.I * (Real.sqrt D : ℂ)) ^ 2 = -(D : ℂ) := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg D),
      Complex.ofReal_natCast, neg_one_mul]
  have hdC : (d : ℂ) = (D : ℂ) := by exact_mod_cast hd.symm
  have hmul : ∀ a b, φ (a * b) = φ a * φ b := by
    intro a b
    simp only [φ, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, zero_mul, add_zero]
    push_cast
    rw [hdC]
    linear_combination -(a.im : ℂ) * (b.im : ℂ) * hsq
  have hsmul : ∀ (c : ℚ) b, φ (c • b) = (c : ℂ) * φ b := by
    intro c b
    simp only [φ, QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, smul_eq_mul]
    push_cast
    ring
  refine ⟨hmul, hsmul, fun a => ?_⟩
  rw [show a ^ 3 = a * (a * a) by ring, hmul, hmul]
  ring

private theorem syzygyNorm_half {d : ℚ} (a b : ℚ) :
    syzygyNorm (⟨a / 2, b / 2⟩ : QuadraticAlgebra ℚ (-d) 0) = (a ^ 2 + d * b ^ 2) / 4 := by
  simp only [syzygyNorm, syzygyConj, QuadraticAlgebra.re_mul]
  ring

private theorem norm_eq_of_syzygy {D₀ f D : ℕ} (hD₀ : IsNegFundDisc D₀)
    (hD_eq : D = f ^ 2 * D₀) {d : ℚ} (hD : (D : ℚ) = d)
    (ξ : quadInt D₀) (a b N : ℤ)
    (hξ : toC D₀ ξ = ((a : ℂ) + (b : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2)
    (hN : syzygyNorm (⟨(a : ℚ) / 2, (b : ℚ) / 2⟩ : QuadraticAlgebra ℚ (-d) 0) = (N : ℚ)) :
    Algebra.norm ℤ ξ = N := by
  have h1 := quadInt_norm_eq hD₀ hD_eq ξ a b hξ
  rw [syzygyNorm_half, ← hD] at hN
  have h2 : ((a ^ 2 + (D : ℤ) * b ^ 2 : ℤ) : ℚ) = ((4 * N : ℤ) : ℚ) := by
    push_cast; linarith
  have h3 : a ^ 2 + (D : ℤ) * b ^ 2 = 4 * N := by exact_mod_cast h2
  omega

private theorem local_case_inert {D₀ f p : ℕ} {y z : ℤ} {α₁ α₂ γ β₁ β₂ : quadInt D₀}
    (hD₀ : IsNegFundDisc D₀) (hp : p.Prime)
    (hα₁_ne : α₁ ≠ 0) (hα₂_ne : α₂ ≠ 0) (hγ_ne : γ ≠ 0) (hβ₁_ne : β₁ ≠ 0) (hβ₂_ne : β₂ ≠ 0)
    (hvN_α₁ : padicValInt p (Algebra.norm ℤ α₁) = 2 * padicValInt p y + padicValInt p z)
    (hvN_α₂ : padicValInt p (Algebra.norm ℤ α₂) = padicValInt p y + 2 * padicValInt p z)
    (hvN_γ : padicValInt p (Algebra.norm ℤ γ) = padicValInt p y + padicValInt p z)
    (hvN_β₁ : padicValInt p (Algebra.norm ℤ β₁) = 3 * padicValInt p y)
    (hvN_β₂ : padicValInt p (Algebra.norm ℤ β₂) = 3 * padicValInt p z)
    (hIp_prime : (Ideal.span {(p : quadInt D₀)}).IsPrime)
    (ha0 : padicValInt p y = 0) (hb0 : padicValInt p z = 0) :
    ∃ (S : Finset (Ideal (quadInt D₀))) (e₁ e₂ : Ideal (quadInt D₀) → ℕ),
      (∀ P : Ideal (quadInt D₀),
        P ∈ S ↔ P.IsPrime ∧ Ideal.span {(p : quadInt D₀)} ≤ P) ∧
      (∀ P : Ideal (quadInt D₀), P ∉ S → e₁ P = 0 ∧ e₂ P = 0) ∧
      ((p ∣ f ∨ (Ideal.span {(p : quadInt D₀)}).IsPrime) →
        (∀ P ∈ S, e₁ P = 0 ∧ e₂ P = 0) ∧
        padicValInt p y = 0 ∧ padicValInt p z = 0) ∧
      (¬ (Ideal.span {(p : quadInt D₀)} ∣ (∏ P ∈ S, P ^ (e₁ P))) ∧
        ¬ (Ideal.span {(p : quadInt D₀)} ∣ (∏ P ∈ S, P ^ (e₂ P))) ∧
        (∀ P ∈ S, P ^ 2 = Ideal.span {(p : quadInt D₀)} → e₁ P ≤ 1 ∧ e₂ P ≤ 1) ∧
        (∀ P ∈ S, P ≠ Ideal.map (maxOrderConj D₀).toRingHom P →
          min (e₁ P) (e₁ (Ideal.map (maxOrderConj D₀).toRingHom P)) = 0 ∧
          min (e₂ P) (e₂ (Ideal.map (maxOrderConj D₀).toRingHom P)) = 0)) ∧
      ((∑ P ∈ S, padicValNat p (maxIdealNorm D₀ P) * e₁ P) = padicValInt p y ∧
        (∑ P ∈ S, padicValNat p (maxIdealNorm D₀ P) * e₂ P) = padicValInt p z) ∧
      (∀ P ∈ S,
        multiplicity P (Ideal.span {α₁}) =
          2 * e₁ P + e₂ (Ideal.map (maxOrderConj D₀).toRingHom P) ∧
        multiplicity P (Ideal.span {α₂}) =
          e₁ (Ideal.map (maxOrderConj D₀).toRingHom P) + 2 * e₂ P ∧
        multiplicity P (Ideal.span {γ}) = e₁ P + e₂ P ∧
        multiplicity P (Ideal.span {β₁}) = 3 * e₁ P ∧
        multiplicity P (Ideal.span {β₂}) = 3 * e₂ P) := by
  have hval := (quadInt_prime_splitting D₀ hD₀).2.2.2.2
  have hIp_ne : Ideal.span {(p : quadInt D₀)} ≠ ⊥ := quadInt_span_nat_ne_bot hp.ne_zero
  refine ⟨{Ideal.span {(p : quadInt D₀)}}, fun _ => 0, fun _ => 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Q
    simp only [Finset.mem_singleton]
    constructor
    · intro h; rw [h]; exact ⟨hIp_prime, le_rfl⟩
    · rintro ⟨hQ_prime, hle⟩
      exact ((hIp_prime.isMaximal hIp_ne).eq_of_le hQ_prime.ne_top hle).symm
  · intro _ _; exact ⟨rfl, rfl⟩
  · intro _; exact ⟨fun _ _ => ⟨rfl, rfl⟩, ha0, hb0⟩
  · have hnd_one : ¬ (Ideal.span {(p : quadInt D₀)} ∣ (1 : Ideal (quadInt D₀))) := by
      intro h
      have htop : (⊤ : Ideal (quadInt D₀)) ≤ Ideal.span {(p : quadInt D₀)} := by
        rw [← Ideal.one_eq_top]; exact Ideal.le_of_dvd h
      exact hIp_prime.ne_top (top_unique htop)
    refine ⟨by simpa using hnd_one, by simpa using hnd_one,
      fun _ _ _ => ⟨Nat.zero_le 1, Nat.zero_le 1⟩,
      fun _ _ _ => ⟨rfl, rfl⟩⟩
  · simp [ha0, hb0]
  · intro Q hQ
    rw [Finset.mem_singleton] at hQ
    rw [hQ]
    dsimp only
    have h1 := (hval α₁ hα₁_ne p hp).1 hIp_prime
    have h2 := (hval α₂ hα₂_ne p hp).1 hIp_prime
    have h3 := (hval γ hγ_ne p hp).1 hIp_prime
    have h4 := (hval β₁ hβ₁_ne p hp).1 hIp_prime
    have h5 := (hval β₂ hβ₂_ne p hp).1 hIp_prime
    rw [hvN_α₁, ha0, hb0] at h1
    rw [hvN_α₂, ha0, hb0] at h2
    rw [hvN_γ, ha0, hb0] at h3
    rw [hvN_β₁, ha0] at h4
    rw [hvN_β₂, hb0] at h5
    refine ⟨by omega, by omega, by omega, by omega, by omega⟩

private theorem local_case_ramified {D₀ f p : ℕ} {y z : ℤ} {α₁ α₂ γ β₁ β₂ : quadInt D₀}
    {P : Ideal (quadInt D₀)}
    (hD₀ : IsNegFundDisc D₀) (hp : p.Prime)
    (hα₁_ne : α₁ ≠ 0) (hα₂_ne : α₂ ≠ 0) (hγ_ne : γ ≠ 0) (hβ₁_ne : β₁ ≠ 0) (hβ₂_ne : β₂ ≠ 0)
    (hvN_α₁ : padicValInt p (Algebra.norm ℤ α₁) = 2 * padicValInt p y + padicValInt p z)
    (hvN_α₂ : padicValInt p (Algebra.norm ℤ α₂) = padicValInt p y + 2 * padicValInt p z)
    (hvN_γ : padicValInt p (Algebra.norm ℤ γ) = padicValInt p y + padicValInt p z)
    (hvN_β₁ : padicValInt p (Algebra.norm ℤ β₁) = 3 * padicValInt p y)
    (hvN_β₂ : padicValInt p (Algebra.norm ℤ β₂) = 3 * padicValInt p z)
    (hpf_zero : p ∣ f → padicValInt p y = 0 ∧ padicValInt p z = 0)
    (hP_prime : P.IsPrime) (hIp_eq : Ideal.span {(p : quadInt D₀)} = P ^ 2)
    (hP_norm : maxIdealNorm D₀ P = p)
    (hP_conj : Ideal.map (maxOrderConj D₀).toRingHom P = P)
    (ha_le : padicValInt p y ≤ 1) (hb_le : padicValInt p z ≤ 1) :
    ∃ (S : Finset (Ideal (quadInt D₀))) (e₁ e₂ : Ideal (quadInt D₀) → ℕ),
      (∀ Q : Ideal (quadInt D₀),
        Q ∈ S ↔ Q.IsPrime ∧ Ideal.span {(p : quadInt D₀)} ≤ Q) ∧
      (∀ Q : Ideal (quadInt D₀), Q ∉ S → e₁ Q = 0 ∧ e₂ Q = 0) ∧
      ((p ∣ f ∨ (Ideal.span {(p : quadInt D₀)}).IsPrime) →
        (∀ Q ∈ S, e₁ Q = 0 ∧ e₂ Q = 0) ∧
        padicValInt p y = 0 ∧ padicValInt p z = 0) ∧
      (¬ (Ideal.span {(p : quadInt D₀)} ∣ (∏ Q ∈ S, Q ^ (e₁ Q))) ∧
        ¬ (Ideal.span {(p : quadInt D₀)} ∣ (∏ Q ∈ S, Q ^ (e₂ Q))) ∧
        (∀ Q ∈ S, Q ^ 2 = Ideal.span {(p : quadInt D₀)} → e₁ Q ≤ 1 ∧ e₂ Q ≤ 1) ∧
        (∀ Q ∈ S, Q ≠ Ideal.map (maxOrderConj D₀).toRingHom Q →
          min (e₁ Q) (e₁ (Ideal.map (maxOrderConj D₀).toRingHom Q)) = 0 ∧
          min (e₂ Q) (e₂ (Ideal.map (maxOrderConj D₀).toRingHom Q)) = 0)) ∧
      ((∑ Q ∈ S, padicValNat p (maxIdealNorm D₀ Q) * e₁ Q) = padicValInt p y ∧
        (∑ Q ∈ S, padicValNat p (maxIdealNorm D₀ Q) * e₂ Q) = padicValInt p z) ∧
      (∀ Q ∈ S,
        multiplicity Q (Ideal.span {α₁}) =
          2 * e₁ Q + e₂ (Ideal.map (maxOrderConj D₀).toRingHom Q) ∧
        multiplicity Q (Ideal.span {α₂}) =
          e₁ (Ideal.map (maxOrderConj D₀).toRingHom Q) + 2 * e₂ Q ∧
        multiplicity Q (Ideal.span {γ}) = e₁ Q + e₂ Q ∧
        multiplicity Q (Ideal.span {β₁}) = 3 * e₁ Q ∧
        multiplicity Q (Ideal.span {β₂}) = 3 * e₂ Q) := by
  classical
  have hval := (quadInt_prime_splitting D₀ hD₀).2.2.2.2
  have hne_IR := ((quadInt_prime_splitting D₀ hD₀).1 p hp).2.1
  have hIp_ne : Ideal.span {(p : quadInt D₀)} ≠ ⊥ := quadInt_span_nat_ne_bot hp.ne_zero
  have hP_ne0 : P ≠ ⊥ := by
    intro hbot
    apply hIp_ne
    rw [hIp_eq, hbot, ← Ideal.zero_eq_bot, zero_pow two_ne_zero]
  have hP_max : P.IsMaximal := hP_prime.isMaximal hP_ne0
  let e₁ : Ideal (quadInt D₀) → ℕ := fun Q => if Q = P then padicValInt p y else 0
  let e₂ : Ideal (quadInt D₀) → ℕ := fun Q => if Q = P then padicValInt p z else 0
  refine ⟨{P}, e₁, e₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Q
    simp only [Finset.mem_singleton]
    constructor
    · intro h
      rw [h]
      refine ⟨hP_prime, ?_⟩
      rw [hIp_eq]
      exact Ideal.le_of_dvd (dvd_pow_self P two_ne_zero)
    · rintro ⟨hQ_prime, hle⟩
      rw [hIp_eq] at hle
      have hPQ : P ≤ Q := fun w hw => hQ_prime.mem_of_pow_mem 2 (hle (Ideal.pow_mem_pow hw 2))
      exact (hP_max.eq_of_le hQ_prime.ne_top hPQ).symm
  · intro Q hQ
    rw [Finset.mem_singleton] at hQ
    simp [e₁, e₂, hQ]
  · rintro (hpf | hIp_pr)
    · obtain ⟨ha0, hb0⟩ := hpf_zero hpf
      refine ⟨?_, ha0, hb0⟩
      intro Q hQ
      rw [Finset.mem_singleton] at hQ
      rw [hQ]
      simp [e₁, e₂, ha0, hb0]
    · exact False.elim (hne_IR ⟨hIp_pr, P, hP_prime, hIp_eq⟩)
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [e₁, hIp_eq] using not_sq_dvd_pow_of_le_one hD₀ hp hP_ne0 hP_norm ha_le
    · simpa [e₂, hIp_eq] using not_sq_dvd_pow_of_le_one hD₀ hp hP_ne0 hP_norm hb_le
    · intro Q hQ _
      rw [Finset.mem_singleton] at hQ
      rw [hQ]
      simp [e₁, e₂, ha_le, hb_le]
    · intro Q hQ hne
      rw [Finset.mem_singleton] at hQ
      rw [hQ] at hne
      exact False.elim (hne hP_conj.symm)
  · simp [e₁, e₂, hP_norm, Nat.padicValNat_def, Nat.multiplicity_self hp.one_lt]
  · intro Q hQ
    rw [Finset.mem_singleton] at hQ
    rw [hQ]
    simp only [e₁, e₂, hP_conj, ↓reduceIte]
    have h1 := (hval α₁ hα₁_ne p hp).2.1 P hP_prime hIp_eq
    have h2 := (hval α₂ hα₂_ne p hp).2.1 P hP_prime hIp_eq
    have h3 := (hval γ hγ_ne p hp).2.1 P hP_prime hIp_eq
    have h4 := (hval β₁ hβ₁_ne p hp).2.1 P hP_prime hIp_eq
    have h5 := (hval β₂ hβ₂_ne p hp).2.1 P hP_prime hIp_eq
    rw [hvN_α₁] at h1
    rw [hvN_α₂] at h2
    rw [hvN_γ] at h3
    rw [hvN_β₁] at h4
    rw [hvN_β₂] at h5
    exact ⟨h1.symm, h2.symm, h3.symm, h4.symm, h5.symm⟩

private theorem split_multiplicity_int {D₀ p : ℕ} {P : Ideal (quadInt D₀)}
    (hD₀ : IsNegFundDisc D₀) (hp : p.Prime)
    (hP_prime : P.IsPrime)
    (hPc_prime : (Ideal.map (maxOrderConj D₀).toRingHom P).IsPrime)
    (hP_ne : P ≠ Ideal.map (maxOrderConj D₀).toRingHom P)
    (hIp_eq : Ideal.span {(p : quadInt D₀)} = P * Ideal.map (maxOrderConj D₀).toRingHom P)
    (hP_norm : maxIdealNorm D₀ P = p)
    (hPc_norm : maxIdealNorm D₀ (Ideal.map (maxOrderConj D₀).toRingHom P) = p)
    {m : ℤ} (hm : 0 < m) :
    multiplicity P (Ideal.span {(m : quadInt D₀)}) = padicValInt p m ∧
    multiplicity (Ideal.map (maxOrderConj D₀).toRingHom P) (Ideal.span {(m : quadInt D₀)}) =
      padicValInt p m := by
  have : Fact p.Prime := ⟨hp⟩
  let Pc : Ideal (quadInt D₀) := Ideal.map (maxOrderConj D₀).toRingHom P
  have hPc_pr' : Pc.IsPrime := hPc_prime
  have hval := (quadInt_prime_splitting D₀ hD₀).2.2.2.2
  have hp_ring_ne : (p : quadInt D₀) ≠ 0 := quadInt_natCast_ne_zero hp.ne_zero
  have hIp_ne : Ideal.span {(p : quadInt D₀)} ≠ ⊥ := quadInt_span_nat_ne_bot hp.ne_zero
  have hP_ne0 : P ≠ ⊥ := by
    intro hbot; apply hIp_ne; rw [hIp_eq, hbot, Ideal.bot_mul]
  have hPc_ne0 : Pc ≠ ⊥ := by
    intro hbot; apply hIp_ne; rw [hIp_eq]; change P * Pc = ⊥; rw [hbot, Ideal.mul_bot]
  have hP_norm2 : 2 ≤ maxIdealNorm D₀ P := hP_norm ▸ hp.two_le
  have hPc_norm2 : 2 ≤ maxIdealNorm D₀ Pc := hPc_norm ▸ hp.two_le
  have hp1 : padicValInt p (p : ℤ) = 1 := by
    rw [padicValInt, Int.natAbs_natCast, Nat.multiplicity_self hp.one_lt]
  have hnorm_p : Algebra.norm ℤ (p : quadInt D₀) = (p : ℤ) ^ 2 := by
    have h1 := quadInt_norm_eq hD₀ (f := 1) (D := D₀) (by simp) (p : quadInt D₀) (2 * (p : ℤ)) 0
      (by rw [map_natCast]; push_cast; ring)
    linarith
  have hvp_sum : multiplicity P (Ideal.span {(p : quadInt D₀)}) +
      multiplicity Pc (Ideal.span {(p : quadInt D₀)}) = 2 := by
    have h := (hval (p : quadInt D₀) hp_ring_ne p hp).2.2 P hP_prime hP_ne hIp_eq
    rw [hnorm_p, sq, padicValInt.mul (Nat.cast_ne_zero.mpr hp.ne_zero)
      (Nat.cast_ne_zero.mpr hp.ne_zero), hp1] at h
    change _ = multiplicity P (Ideal.span {(p : quadInt D₀)}) +
      multiplicity Pc (Ideal.span {(p : quadInt D₀)}) at h
    omega
  have hvP_le : multiplicity P (Ideal.span {(p : quadInt D₀)}) ≤ 1 := by
    rw [hIp_eq]
    change multiplicity P (P * Pc) ≤ 1
    rw [ideal_mult_mul hD₀ hP_prime hP_ne0 hP_norm2 hP_ne0 hPc_ne0]
    have h2 : multiplicity P Pc = 0 := by
      apply mult_eq_zero_of_not_dvd
      intro hd
      exact hP_ne ((hPc_pr'.isMaximal hPc_ne0).eq_of_le hP_prime.ne_top (Ideal.le_of_dvd hd)).symm
    have h1 : multiplicity P P ≤ 1 := by
      by_contra h
      have hd : P ^ 2 ∣ P ^ 1 := by
        rw [pow_one]
        exact (pow_dvd_pow P (by omega : 2 ≤ multiplicity P P)).trans (pow_multiplicity_dvd P P)
      exact not_sq_dvd_pow_of_le_one hD₀ hp hP_ne0 hP_norm le_rfl hd
    rw [h2, add_zero]
    exact h1
  have hvPc_le : multiplicity Pc (Ideal.span {(p : quadInt D₀)}) ≤ 1 := by
    rw [hIp_eq]
    change multiplicity Pc (P * Pc) ≤ 1
    rw [ideal_mult_mul hD₀ hPc_pr' hPc_ne0 hPc_norm2 hP_ne0 hPc_ne0]
    have h1 : multiplicity Pc P = 0 := by
      apply mult_eq_zero_of_not_dvd
      intro hd
      exact hP_ne ((hP_prime.isMaximal hP_ne0).eq_of_le hPc_pr'.ne_top (Ideal.le_of_dvd hd))
    have h2 : multiplicity Pc Pc ≤ 1 := by
      by_contra h
      have hd : Pc ^ 2 ∣ Pc ^ 1 := by
        rw [pow_one]
        exact (pow_dvd_pow Pc (by omega : 2 ≤ multiplicity Pc Pc)).trans (pow_multiplicity_dvd Pc Pc)
      exact not_sq_dvd_pow_of_le_one hD₀ hp hPc_ne0 hPc_norm le_rfl hd
    rw [h1, zero_add]
    exact h2
  have hvP_p : multiplicity P (Ideal.span {(p : quadInt D₀)}) = 1 := by omega
  have hvPc_p : multiplicity Pc (Ideal.span {(p : quadInt D₀)}) = 1 := by omega
  set k := padicValInt p m
  have hpk : (p : ℤ) ^ k ∣ m := by
    have := Int.natCast_dvd.mpr (pow_multiplicity_dvd p m.natAbs)
    simpa [k, padicValInt] using this
  obtain ⟨m', hm'⟩ := hpk
  have hm'_ne : m' ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hm'; omega
  have hpk_v : ∀ j : ℕ, padicValInt p ((p : ℤ) ^ j) = j := by
    intro j
    induction j with
    | zero => simp [padicValInt]
    | succ j ih =>
      rw [pow_succ, padicValInt.mul (pow_ne_zero j (Nat.cast_ne_zero.mpr hp.ne_zero))
        (Nat.cast_ne_zero.mpr hp.ne_zero), ih, hp1]
  have hnp_m' : ¬ ((p : ℤ) ∣ m') := by
    rintro ⟨q, hq⟩
    have hq_ne : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hq; exact hm'_ne hq
    have hv1 : padicValInt p m = k + padicValInt p m' := by
      rw [hm', padicValInt.mul (pow_ne_zero k (Nat.cast_ne_zero.mpr hp.ne_zero)) hm'_ne, hpk_v k]
    have hv2 : padicValInt p m' = 1 + padicValInt p q := by
      rw [hq, padicValInt.mul (Nat.cast_ne_zero.mpr hp.ne_zero) hq_ne, hp1]
    omega
  have hm'_ring_ne : (m' : quadInt D₀) ≠ 0 := quadInt_intCast_ne_zero hm'_ne
  have hnorm_m' : Algebra.norm ℤ (m' : quadInt D₀) = m' ^ 2 := by
    have h1 := quadInt_norm_eq hD₀ (f := 1) (D := D₀) (by simp) (m' : quadInt D₀) (2 * m') 0
      (by rw [map_intCast]; push_cast; ring)
    linarith
  have hvm'_sum : multiplicity P (Ideal.span {(m' : quadInt D₀)}) +
      multiplicity Pc (Ideal.span {(m' : quadInt D₀)}) = 0 := by
    have h := (hval (m' : quadInt D₀) hm'_ring_ne p hp).2.2 P hP_prime hP_ne hIp_eq
    rw [hnorm_m', sq, padicValInt.mul hm'_ne hm'_ne] at h
    have h0 : padicValInt p m' = 0 := by
      apply multiplicity_eq_zero_of_not_dvd
      intro hd
      exact hnp_m' (Int.natCast_dvd.mpr hd)
    change _ = multiplicity P (Ideal.span {(m' : quadInt D₀)}) +
      multiplicity Pc (Ideal.span {(m' : quadInt D₀)}) at h
    omega
  have hm'P : multiplicity P (Ideal.span {(m' : quadInt D₀)}) = 0 := by omega
  have hm'Pc : multiplicity Pc (Ideal.span {(m' : quadInt D₀)}) = 0 := by omega
  have hspan_m'_ne : Ideal.span {(m' : quadInt D₀)} ≠ ⊥ := by
    simpa only [ne_eq, Ideal.span_singleton_eq_bot] using hm'_ring_ne
  have hid : Ideal.span {(m : quadInt D₀)} =
      Ideal.span {(p : quadInt D₀)} ^ k * Ideal.span {(m' : quadInt D₀)} := by
    rw [hm', Int.cast_mul, Int.cast_pow, Int.cast_natCast,
      ← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_pow]
  constructor
  · rw [hid, ideal_mult_mul hD₀ hP_prime hP_ne0 hP_norm2 (ideal_pow_ne_bot hIp_ne k) hspan_m'_ne,
      ideal_mult_pow hD₀ hP_prime hP_ne0 hP_norm2 hIp_ne k, hvP_p, hm'P, mul_one, add_zero]
  · change multiplicity Pc (Ideal.span {(m : quadInt D₀)}) = k
    rw [hid, ideal_mult_mul hD₀ hPc_pr' hPc_ne0 hPc_norm2 (ideal_pow_ne_bot hIp_ne k) hspan_m'_ne,
      ideal_mult_pow hD₀ hPc_pr' hPc_ne0 hPc_norm2 hIp_ne k, hvPc_p, hm'Pc, mul_one, add_zero]

set_option maxHeartbeats 400000 in
private theorem local_case_split {D₀ f p : ℕ} {y z : ℤ} {α₁ α₂ γ β₁ β₂ : quadInt D₀}
    {P : Ideal (quadInt D₀)}
    (hD₀ : IsNegFundDisc D₀) (hp : p.Prime)
    (hy_pos : 0 < y) (hz_pos : 0 < z)
    (hα₁_ne : α₁ ≠ 0) (hα₂_ne : α₂ ≠ 0) (hγ_ne : γ ≠ 0) (hβ₁_ne : β₁ ≠ 0) (hβ₂_ne : β₂ ≠ 0)
    (hrel_α₁ : α₁ * γ = (z : quadInt D₀) * β₁)
    (hrel_α₂ : α₂ * γ = (y : quadInt D₀) * β₂)
    (hrel_β : β₁ * β₂ = γ ^ 3)
    (hvN_β₁ : padicValInt p (Algebra.norm ℤ β₁) = 3 * padicValInt p y)
    (hvN_β₂ : padicValInt p (Algebra.norm ℤ β₂) = 3 * padicValInt p z)
    (hpf_zero : p ∣ f → padicValInt p y = 0 ∧ padicValInt p z = 0)
    (hP_prime : P.IsPrime)
    (hPc_prime : (Ideal.map (maxOrderConj D₀).toRingHom P).IsPrime)
    (hP_ne : P ≠ Ideal.map (maxOrderConj D₀).toRingHom P)
    (hIp_eq : Ideal.span {(p : quadInt D₀)} = P * Ideal.map (maxOrderConj D₀).toRingHom P)
    (hP_norm : maxIdealNorm D₀ P = p)
    (hPc_norm : maxIdealNorm D₀ (Ideal.map (maxOrderConj D₀).toRingHom P) = p)
    (hprim : (padicValInt p y = 0 ∧ padicValInt p z = 0) ∨
      (¬ ((p : quadInt D₀) ∣ β₁) ∧ ¬ ((p : quadInt D₀) ∣ β₂)) ∨
      ¬ ((p : quadInt D₀) ∣ γ)) :
    ∃ (S : Finset (Ideal (quadInt D₀))) (e₁ e₂ : Ideal (quadInt D₀) → ℕ),
      (∀ Q : Ideal (quadInt D₀),
        Q ∈ S ↔ Q.IsPrime ∧ Ideal.span {(p : quadInt D₀)} ≤ Q) ∧
      (∀ Q : Ideal (quadInt D₀), Q ∉ S → e₁ Q = 0 ∧ e₂ Q = 0) ∧
      ((p ∣ f ∨ (Ideal.span {(p : quadInt D₀)}).IsPrime) →
        (∀ Q ∈ S, e₁ Q = 0 ∧ e₂ Q = 0) ∧
        padicValInt p y = 0 ∧ padicValInt p z = 0) ∧
      (¬ (Ideal.span {(p : quadInt D₀)} ∣ (∏ Q ∈ S, Q ^ (e₁ Q))) ∧
        ¬ (Ideal.span {(p : quadInt D₀)} ∣ (∏ Q ∈ S, Q ^ (e₂ Q))) ∧
        (∀ Q ∈ S, Q ^ 2 = Ideal.span {(p : quadInt D₀)} → e₁ Q ≤ 1 ∧ e₂ Q ≤ 1) ∧
        (∀ Q ∈ S, Q ≠ Ideal.map (maxOrderConj D₀).toRingHom Q →
          min (e₁ Q) (e₁ (Ideal.map (maxOrderConj D₀).toRingHom Q)) = 0 ∧
          min (e₂ Q) (e₂ (Ideal.map (maxOrderConj D₀).toRingHom Q)) = 0)) ∧
      ((∑ Q ∈ S, padicValNat p (maxIdealNorm D₀ Q) * e₁ Q) = padicValInt p y ∧
        (∑ Q ∈ S, padicValNat p (maxIdealNorm D₀ Q) * e₂ Q) = padicValInt p z) ∧
      (∀ Q ∈ S,
        multiplicity Q (Ideal.span {α₁}) =
          2 * e₁ Q + e₂ (Ideal.map (maxOrderConj D₀).toRingHom Q) ∧
        multiplicity Q (Ideal.span {α₂}) =
          e₁ (Ideal.map (maxOrderConj D₀).toRingHom Q) + 2 * e₂ Q ∧
        multiplicity Q (Ideal.span {γ}) = e₁ Q + e₂ Q ∧
        multiplicity Q (Ideal.span {β₁}) = 3 * e₁ Q ∧
        multiplicity Q (Ideal.span {β₂}) = 3 * e₂ Q) := by
  classical
  let Pc : Ideal (quadInt D₀) := Ideal.map (maxOrderConj D₀).toRingHom P
  have hPc_pr' : Pc.IsPrime := hPc_prime
  have hP_ne' : P ≠ Pc := hP_ne
  have hPc_norm' : maxIdealNorm D₀ Pc = p := hPc_norm
  have hPc_conj : Ideal.map (maxOrderConj D₀).toRingHom Pc = P := map_conj_conj D₀ P
  have hval := (quadInt_prime_splitting D₀ hD₀).2.2.2.2
  have hne_IS := ((quadInt_prime_splitting D₀ hD₀).1 p hp).2.2.1
  have hne_RS := ((quadInt_prime_splitting D₀ hD₀).1 p hp).2.2.2.1
  have hIp_ne : Ideal.span {(p : quadInt D₀)} ≠ ⊥ := quadInt_span_nat_ne_bot hp.ne_zero
  have hP_ne0 : P ≠ ⊥ := by
    intro hbot; apply hIp_ne; rw [hIp_eq, hbot, Ideal.bot_mul]
  have hPc_ne0 : Pc ≠ ⊥ := by
    intro hbot; apply hIp_ne; rw [hIp_eq]; change P * Pc = ⊥; rw [hbot, Ideal.mul_bot]
  have hP_max : P.IsMaximal := hP_prime.isMaximal hP_ne0
  have hPc_max : Pc.IsMaximal := hPc_pr'.isMaximal hPc_ne0
  have hP_Pr : Prime P := Ideal.prime_of_isPrime hP_ne0 hP_prime
  have hPc_Pr : Prime Pc := Ideal.prime_of_isPrime hPc_ne0 hPc_pr'
  have hP_norm2 : 2 ≤ maxIdealNorm D₀ P := hP_norm ▸ hp.two_le
  have hPc_norm2 : 2 ≤ maxIdealNorm D₀ Pc := hPc_norm' ▸ hp.two_le
  have hspan_ne : ∀ ξ : quadInt D₀, ξ ≠ 0 → Ideal.span {ξ} ≠ ⊥ := fun ξ hξ => by
    simpa only [ne_eq, Ideal.span_singleton_eq_bot] using hξ
  have hnot_dvd_or : ∀ ξ : quadInt D₀, ¬ ((p : quadInt D₀) ∣ ξ) →
      multiplicity P (Ideal.span {ξ}) = 0 ∨ multiplicity Pc (Ideal.span {ξ}) = 0 := by
    intro ξ hnd
    by_cases h1 : P ∣ Ideal.span {ξ}
    · right
      apply mult_eq_zero_of_not_dvd
      intro h2
      apply hnd
      rw [← Ideal.span_singleton_le_span_singleton, hIp_eq]
      exact le_mul_of_isMaximal_ne hP_max hPc_max hP_ne'
        (Ideal.le_of_dvd h1) (Ideal.le_of_dvd h2)
    · left
      exact mult_eq_zero_of_not_dvd h1
  have hsum_β₁ : multiplicity P (Ideal.span {β₁}) + multiplicity Pc (Ideal.span {β₁}) =
      3 * padicValInt p y := by
    have := (hval β₁ hβ₁_ne p hp).2.2 P hP_prime hP_ne hIp_eq
    rw [hvN_β₁] at this; exact this.symm
  have hsum_β₂ : multiplicity P (Ideal.span {β₂}) + multiplicity Pc (Ideal.span {β₂}) =
      3 * padicValInt p z := by
    have := (hval β₂ hβ₂_ne p hp).2.2 P hP_prime hP_ne hIp_eq
    rw [hvN_β₂] at this; exact this.symm
  have hβγ_id : Ideal.span {β₁} * Ideal.span {β₂} = Ideal.span {γ} ^ 3 := by
    rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_pow, hrel_β]
  have hβγ_P : multiplicity P (Ideal.span {β₁}) + multiplicity P (Ideal.span {β₂}) =
      3 * multiplicity P (Ideal.span {γ}) := by
    rw [← ideal_mult_mul hD₀ hP_prime hP_ne0 hP_norm2 (hspan_ne β₁ hβ₁_ne) (hspan_ne β₂ hβ₂_ne),
      hβγ_id, ideal_mult_pow hD₀ hP_prime hP_ne0 hP_norm2 (hspan_ne γ hγ_ne) 3]
  have hβγ_Pc : multiplicity Pc (Ideal.span {β₁}) + multiplicity Pc (Ideal.span {β₂}) =
      3 * multiplicity Pc (Ideal.span {γ}) := by
    rw [← ideal_mult_mul hD₀ hPc_pr' hPc_ne0 hPc_norm2 (hspan_ne β₁ hβ₁_ne) (hspan_ne β₂ hβ₂_ne),
      hβγ_id, ideal_mult_pow hD₀ hPc_pr' hPc_ne0 hPc_norm2 (hspan_ne γ hγ_ne) 3]
  have hβ_prim :
      (multiplicity P (Ideal.span {β₁}) = 0 ∨ multiplicity Pc (Ideal.span {β₁}) = 0) ∧
      (multiplicity P (Ideal.span {β₂}) = 0 ∨ multiplicity Pc (Ideal.span {β₂}) = 0) := by
    rcases hprim with ⟨ha0, hb0⟩ | ⟨hnd₁, hnd₂⟩ | hndγ
    · exact ⟨Or.inl (by omega), Or.inl (by omega)⟩
    · exact ⟨hnot_dvd_or β₁ hnd₁, hnot_dvd_or β₂ hnd₂⟩
    · rcases hnot_dvd_or γ hndγ with hγP | hγPc
      · exact ⟨Or.inl (by omega), Or.inl (by omega)⟩
      · exact ⟨Or.inr (by omega), Or.inr (by omega)⟩
  let S : Finset (Ideal (quadInt D₀)) := {P, Pc}
  let e₁ : Ideal (quadInt D₀) → ℕ := fun Q =>
    if Q ∈ S then multiplicity Q (Ideal.span {β₁}) / 3 else 0
  let e₂ : Ideal (quadInt D₀) → ℕ := fun Q =>
    if Q ∈ S then multiplicity Q (Ideal.span {β₂}) / 3 else 0
  have h3e₁P : 3 * e₁ P = multiplicity P (Ideal.span {β₁}) := by
    simp only [e₁, S, Finset.mem_insert, true_or, ↓reduceIte]
    rcases hβ_prim.1 with h | h <;> omega
  have h3e₁Pc : 3 * e₁ Pc = multiplicity Pc (Ideal.span {β₁}) := by
    simp only [e₁, S, Finset.mem_insert, Finset.mem_singleton, or_true, ↓reduceIte]
    rcases hβ_prim.1 with h | h <;> omega
  have h3e₂P : 3 * e₂ P = multiplicity P (Ideal.span {β₂}) := by
    simp only [e₂, S, Finset.mem_insert, true_or, ↓reduceIte]
    rcases hβ_prim.2 with h | h <;> omega
  have h3e₂Pc : 3 * e₂ Pc = multiplicity Pc (Ideal.span {β₂}) := by
    simp only [e₂, S, Finset.mem_insert, Finset.mem_singleton, or_true, ↓reduceIte]
    rcases hβ_prim.2 with h | h <;> omega
  have he₁_sum : e₁ P + e₁ Pc = padicValInt p y := by omega
  have he₂_sum : e₂ P + e₂ Pc = padicValInt p z := by omega
  have he₁_zero : e₁ P = 0 ∨ e₁ Pc = 0 := by rcases hβ_prim.1 with h | h <;> omega
  have he₂_zero : e₂ P = 0 ∨ e₂ Pc = 0 := by rcases hβ_prim.2 with h | h <;> omega
  have hvy := split_multiplicity_int hD₀ hp hP_prime hPc_prime hP_ne hIp_eq hP_norm hPc_norm hy_pos
  have hvz := split_multiplicity_int hD₀ hp hP_prime hPc_prime hP_ne hIp_eq hP_norm hPc_norm hz_pos
  have hvy_Pc : multiplicity Pc (Ideal.span {(y : quadInt D₀)}) = padicValInt p y := hvy.2
  have hvz_Pc : multiplicity Pc (Ideal.span {(z : quadInt D₀)}) = padicValInt p z := hvz.2
  have hnot_prod_dvd : ∀ c₁ c₂ : ℕ, (c₁ = 0 ∨ c₂ = 0) →
      ¬ (Ideal.span {(p : quadInt D₀)} ∣ P ^ c₁ * Pc ^ c₂) := by
    intro c₁ c₂ hzero hdvd
    rw [hIp_eq] at hdvd
    change P * Pc ∣ P ^ c₁ * Pc ^ c₂ at hdvd
    rcases hzero with rfl | rfl
    · rw [pow_zero, one_mul] at hdvd
      have h2 : P ∣ Pc := hP_Pr.dvd_of_dvd_pow ((dvd_mul_right P Pc).trans hdvd)
      exact hP_ne' (hPc_max.eq_of_le hP_prime.ne_top (Ideal.le_of_dvd h2)).symm
    · rw [pow_zero, mul_one] at hdvd
      have h2 : Pc ∣ P := hPc_Pr.dvd_of_dvd_pow ((dvd_mul_left Pc P).trans hdvd)
      exact hP_ne' (hP_max.eq_of_le hPc_pr'.ne_top (Ideal.le_of_dvd h2))
  refine ⟨S, e₁, e₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Q
    simp only [S, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h)
      · rw [h]; exact ⟨hP_prime, hIp_eq ▸ Ideal.le_of_dvd (dvd_mul_right P Pc)⟩
      · rw [h]; exact ⟨hPc_pr', hIp_eq ▸ Ideal.le_of_dvd (dvd_mul_left Pc P)⟩
    · rintro ⟨hQ_prime, hle⟩
      rw [hIp_eq] at hle
      rcases hQ_prime.mul_le.mp hle with hPQ | hPcQ
      · left; exact (hP_max.eq_of_le hQ_prime.ne_top hPQ).symm
      · right; exact (hPc_max.eq_of_le hQ_prime.ne_top hPcQ).symm
  · intro Q hQ; simp [e₁, e₂, hQ]
  · rintro (hpf | hIp_pr)
    · obtain ⟨ha0, hb0⟩ := hpf_zero hpf
      refine ⟨?_, ha0, hb0⟩
      intro Q hQ
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hQ
      rcases hQ with h | h <;> rw [h] <;> exact ⟨by omega, by omega⟩
    · exact False.elim (hne_IS ⟨hIp_pr, P, hP_prime, hP_ne, hIp_eq⟩)
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Finset.prod_pair hP_ne']
      exact hnot_prod_dvd (e₁ P) (e₁ Pc) he₁_zero
    · rw [Finset.prod_pair hP_ne']
      exact hnot_prod_dvd (e₂ P) (e₂ Pc) he₂_zero
    · intro Q hQ hQ2
      have hQ_pr : Q.IsPrime := by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hQ
        rcases hQ with h | h <;> rw [h] <;> assumption
      exact False.elim (hne_RS ⟨⟨Q, hQ_pr, hQ2.symm⟩, ⟨P, hP_prime, hP_ne, hIp_eq⟩⟩)
    · intro Q hQ _
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hQ
      rcases hQ with h | h
      · rw [h]
        change min (e₁ P) (e₁ Pc) = 0 ∧ min (e₂ P) (e₂ Pc) = 0
        rcases he₁_zero with h1 | h1 <;> rcases he₂_zero with h2 | h2 <;> simp [h1, h2]
      · rw [h, hPc_conj]
        rcases he₁_zero with h1 | h1 <;> rcases he₂_zero with h2 | h2 <;> simp [h1, h2]
  · rw [Finset.sum_pair hP_ne', Finset.sum_pair hP_ne', hP_norm, hPc_norm',
      Nat.padicValNat_def, Nat.multiplicity_self hp.one_lt, one_mul, one_mul, one_mul, one_mul]
    exact ⟨he₁_sum, he₂_sum⟩
  · intro Q hQ
    have hα₁_val : ∀ {R : Ideal (quadInt D₀)}, R.IsPrime → R ≠ ⊥ → 2 ≤ maxIdealNorm D₀ R →
        multiplicity R (Ideal.span {α₁}) + multiplicity R (Ideal.span {γ}) =
          multiplicity R (Ideal.span {(z : quadInt D₀)}) + multiplicity R (Ideal.span {β₁}) := by
      intro R hR_pr hR0 hRnorm
      have hz_ring_ne : (z : quadInt D₀) ≠ 0 := quadInt_intCast_ne_zero (ne_of_gt hz_pos)
      have hid : Ideal.span {α₁} * Ideal.span {γ} =
          Ideal.span {(z : quadInt D₀)} * Ideal.span {β₁} := by
        rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton,
          hrel_α₁]
      rw [← ideal_mult_mul hD₀ hR_pr hR0 hRnorm (hspan_ne α₁ hα₁_ne) (hspan_ne γ hγ_ne),
        hid, ideal_mult_mul hD₀ hR_pr hR0 hRnorm (hspan_ne _ hz_ring_ne) (hspan_ne β₁ hβ₁_ne)]
    have hα₂_val : ∀ {R : Ideal (quadInt D₀)}, R.IsPrime → R ≠ ⊥ → 2 ≤ maxIdealNorm D₀ R →
        multiplicity R (Ideal.span {α₂}) + multiplicity R (Ideal.span {γ}) =
          multiplicity R (Ideal.span {(y : quadInt D₀)}) + multiplicity R (Ideal.span {β₂}) := by
      intro R hR_pr hR0 hRnorm
      have hy_ring_ne : (y : quadInt D₀) ≠ 0 := quadInt_intCast_ne_zero (ne_of_gt hy_pos)
      have hid : Ideal.span {α₂} * Ideal.span {γ} =
          Ideal.span {(y : quadInt D₀)} * Ideal.span {β₂} := by
        rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton,
          hrel_α₂]
      rw [← ideal_mult_mul hD₀ hR_pr hR0 hRnorm (hspan_ne α₂ hα₂_ne) (hspan_ne γ hγ_ne),
        hid, ideal_mult_mul hD₀ hR_pr hR0 hRnorm (hspan_ne _ hy_ring_ne) (hspan_ne β₂ hβ₂_ne)]
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hQ
    rcases hQ with h | h
    · rw [h]
      have h1 := hα₁_val hP_prime hP_ne0 hP_norm2
      have h2 := hα₂_val hP_prime hP_ne0 hP_norm2
      rw [hvz.1] at h1
      rw [hvy.1] at h2
      have hγ_eq : multiplicity P (Ideal.span {γ}) = e₁ P + e₂ P :=
        Nat.mul_left_cancel (by norm_num : 0 < 3)
          (by rw [← hβγ_P, ← h3e₁P, ← h3e₂P]; ring)
      have hα₁_eq : multiplicity P (Ideal.span {α₁}) = 2 * e₁ P + e₂ Pc := by
        rw [hγ_eq, ← h3e₁P, ← he₂_sum] at h1
        exact Nat.add_right_cancel (m := e₁ P + e₂ P) (by rw [h1]; ring)
      have hα₂_eq : multiplicity P (Ideal.span {α₂}) = e₁ Pc + 2 * e₂ P := by
        rw [hγ_eq, ← h3e₂P, ← he₁_sum] at h2
        exact Nat.add_right_cancel (m := e₁ P + e₂ P) (by rw [h2]; ring)
      exact ⟨hα₁_eq, hα₂_eq, hγ_eq, h3e₁P.symm, h3e₂P.symm⟩
    · rw [h, hPc_conj]
      have h1 := hα₁_val hPc_pr' hPc_ne0 hPc_norm2
      have h2 := hα₂_val hPc_pr' hPc_ne0 hPc_norm2
      rw [hvz_Pc] at h1
      rw [hvy_Pc] at h2
      have hγ_eq : multiplicity Pc (Ideal.span {γ}) = e₁ Pc + e₂ Pc :=
        Nat.mul_left_cancel (by norm_num : 0 < 3)
          (by rw [← hβγ_Pc, ← h3e₁Pc, ← h3e₂Pc]; ring)
      have hα₁_eq : multiplicity Pc (Ideal.span {α₁}) = 2 * e₁ Pc + e₂ P := by
        rw [hγ_eq, ← h3e₁Pc, ← he₂_sum] at h1
        exact Nat.add_right_cancel (m := e₁ Pc + e₂ Pc) (by rw [h1]; ring)
      have hα₂_eq : multiplicity Pc (Ideal.span {α₂}) = e₁ P + 2 * e₂ Pc := by
        rw [hγ_eq, ← h3e₂Pc, ← he₁_sum] at h2
        exact Nat.add_right_cancel (m := e₁ Pc + e₂ Pc) (by rw [h2]; ring)
      exact ⟨hα₁_eq, hα₂_eq, hγ_eq, h3e₁Pc.symm, h3e₂Pc.symm⟩

theorem bijection_local_valuations
    (x : Fin 4 → ℤ) (s : ℤ)
    (y z r : ℤ) (D : ℕ) (u₁ u₂ w₁ w₂ : ℤ)
    (D₀ f : ℕ)
    (α₁ α₂ γ β₁ β₂ : quadInt D₀)
    (hvalid : IsOrderValid x s)
    (hy : (y : ℚ) = syzygyY (fun i => (x i : ℚ)) (s : ℚ))
    (hz : (z : ℚ) = syzygyZ (fun i => (x i : ℚ)) (s : ℚ))
    (hr : (r : ℚ) = syzygyR (fun i => (x i : ℚ)) (s : ℚ))
    (hD : (D : ℚ) = syzygyD (fun i => (x i : ℚ)) (s : ℚ))
    (hu₁ : (u₁ : ℚ) = syzygyU1 (fun i => (x i : ℚ)) (s : ℚ))
    (hu₂ : (u₂ : ℚ) = syzygyU2 (fun i => (x i : ℚ)) (s : ℚ))
    (hw₁ : (w₁ : ℚ) = syzygyW1 (fun i => (x i : ℚ)) (s : ℚ))
    (hw₂ : (w₂ : ℚ) = syzygyW2 (fun i => (x i : ℚ)) (s : ℚ))
    (hD₀ : IsNegFundDisc D₀)
    (hf_pos : 1 ≤ f)
    (hf_odd : Odd f)
    (hD_eq : D = f ^ 2 * D₀)
    (hcop : Nat.Coprime f (s * y * z).natAbs)
    (hα₁ : ((algebraMap (quadInt D₀) (quadField D₀) α₁ : quadField D₀) : ℂ) =
      ((u₁ : ℂ) + (x 0 : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2)
    (hα₂ : ((algebraMap (quadInt D₀) (quadField D₀) α₂ : quadField D₀) : ℂ) =
      ((u₂ : ℂ) + (x 1 : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2)
    (hγ : ((algebraMap (quadInt D₀) (quadField D₀) γ : quadField D₀) : ℂ) =
      ((r : ℂ) + (s : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2)
    (hβ₁ : ((algebraMap (quadInt D₀) (quadField D₀) β₁ : quadField D₀) : ℂ) =
      ((w₁ : ℂ) + (x 2 : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2)
    (hβ₂ : ((algebraMap (quadInt D₀) (quadField D₀) β₂ : quadField D₀) : ℂ) =
      ((w₂ : ℂ) + (x 3 : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2) :
    ∀ p : ℕ, Nat.Prime p →
      ∃ (S : Finset (Ideal (quadInt D₀))) (e₁ e₂ : Ideal (quadInt D₀) → ℕ),
        (∀ P : Ideal (quadInt D₀),
          P ∈ S ↔ P.IsPrime ∧ Ideal.span {(p : quadInt D₀)} ≤ P) ∧
        (∀ P : Ideal (quadInt D₀), P ∉ S → e₁ P = 0 ∧ e₂ P = 0) ∧
        ((p ∣ f ∨ (Ideal.span {(p : quadInt D₀)}).IsPrime) →
          (∀ P ∈ S, e₁ P = 0 ∧ e₂ P = 0) ∧
          padicValInt p y = 0 ∧ padicValInt p z = 0) ∧
        (¬ (Ideal.span {(p : quadInt D₀)} ∣ (∏ P ∈ S, P ^ (e₁ P))) ∧
          ¬ (Ideal.span {(p : quadInt D₀)} ∣ (∏ P ∈ S, P ^ (e₂ P))) ∧
          (∀ P ∈ S, P ^ 2 = Ideal.span {(p : quadInt D₀)} → e₁ P ≤ 1 ∧ e₂ P ≤ 1) ∧
          (∀ P ∈ S, P ≠ Ideal.map (maxOrderConj D₀).toRingHom P →
            min (e₁ P) (e₁ (Ideal.map (maxOrderConj D₀).toRingHom P)) = 0 ∧
            min (e₂ P) (e₂ (Ideal.map (maxOrderConj D₀).toRingHom P)) = 0)) ∧
        ((∑ P ∈ S, padicValNat p (maxIdealNorm D₀ P) * e₁ P) = padicValInt p y ∧
          (∑ P ∈ S, padicValNat p (maxIdealNorm D₀ P) * e₂ P) = padicValInt p z) ∧
        (∀ P ∈ S,
          multiplicity P (Ideal.span {α₁}) =
            2 * e₁ P + e₂ (Ideal.map (maxOrderConj D₀).toRingHom P) ∧
          multiplicity P (Ideal.span {α₂}) =
            e₁ (Ideal.map (maxOrderConj D₀).toRingHom P) + 2 * e₂ P ∧
          multiplicity P (Ideal.span {γ}) = e₁ P + e₂ P ∧
          multiplicity P (Ideal.span {β₁}) = 3 * e₁ P ∧
          multiplicity P (Ideal.span {β₂}) = 3 * e₂ P) := by
  have _ := hf_odd
  obtain ⟨hs_pos, _, y', z', r', D', u₁', u₂', w₁', w₂',
    hy', hz', _, hD', _, _, hw₁', hw₂',
    hy_pos, hz_pos, hD_gt4, hD_mod, _, _, _, hw₁_mod, hw₂_mod, hprime_cond⟩ := hvalid
  have hy_eq : y' = y := Int.cast_injective (hy'.trans hy.symm)
  have hz_eq : z' = z := Int.cast_injective (hz'.trans hz.symm)
  have hD'_eq : D' = (D : ℤ) := Int.cast_injective (by simpa using hD'.trans hD.symm)
  have hw₁_eq : w₁' = w₁ := Int.cast_injective (hw₁'.trans hw₁.symm)
  have hw₂_eq : w₂' = w₂ := Int.cast_injective (hw₂'.trans hw₂.symm)
  rw [hy_eq] at hy_pos hprime_cond
  rw [hz_eq] at hz_pos hprime_cond
  rw [hD'_eq] at hD_gt4 hD_mod hw₁_mod hw₂_mod hprime_cond
  rw [hw₁_eq] at hw₁_mod hprime_cond
  rw [hw₂_eq] at hw₂_mod hprime_cond
  have hD_neg : IsNegDisc D := ⟨by omega, by omega⟩
  have hy_ne : y ≠ 0 := ne_of_gt hy_pos
  have hz_ne : z ≠ 0 := ne_of_gt hz_pos
  have hs_ne : (s : ℚ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
  let xq : Fin 4 → ℚ := fun i => (x i : ℚ)
  obtain ⟨_, _, _, _, _, _, hαγ₁, hαγ₂, hββ, hNα₁, hNα₂, hNγ, hNβ₁, hNβ₂, _, _⟩ :=
    syzygy_forward xq (s : ℚ) hs_ne
  obtain ⟨hφ_mul, hφ_smul, hφ_pow⟩ := syzygyAlg_toC_rel hD
  let φ : QuadraticAlgebra ℚ (-syzygyD xq (s : ℚ)) 0 → ℂ := fun ξ =>
    (ξ.re : ℂ) + (ξ.im : ℂ) * (Complex.I * (Real.sqrt D : ℂ))
  have hφ_α₁ : φ (syzygyAlpha1 xq (s : ℚ)) = toC D₀ α₁ := by
    simp only [φ, syzygyAlpha1, xq, ← hu₁, toC_apply, hα₁]; push_cast; ring
  have hφ_α₂ : φ (syzygyAlpha2 xq (s : ℚ)) = toC D₀ α₂ := by
    simp only [φ, syzygyAlpha2, xq, ← hu₂, toC_apply, hα₂]; push_cast; ring
  have hφ_γ : φ (syzygyGamma xq (s : ℚ)) = toC D₀ γ := by
    simp only [φ, syzygyGamma, xq, ← hr, toC_apply, hγ]; push_cast; ring
  have hφ_β₁ : φ (syzygyBeta1 xq (s : ℚ)) = toC D₀ β₁ := by
    simp only [φ, syzygyBeta1, xq, ← hw₁, toC_apply, hβ₁]; push_cast; ring
  have hφ_β₂ : φ (syzygyBeta2 xq (s : ℚ)) = toC D₀ β₂ := by
    simp only [φ, syzygyBeta2, xq, ← hw₂, toC_apply, hβ₂]; push_cast; ring
  have hrel_α₁ : α₁ * γ = (z : quadInt D₀) * β₁ := by
    apply toC_injective D₀
    rw [map_mul, map_mul, map_intCast, ← hφ_α₁, ← hφ_γ, ← hφ_β₁, ← hφ_mul, hαγ₁, hφ_smul]
    change ((syzygyZ (fun i => (x i : ℚ)) (s : ℚ) : ℚ) : ℂ) * _ = _
    rw [← hz]; push_cast; rfl
  have hrel_α₂ : α₂ * γ = (y : quadInt D₀) * β₂ := by
    apply toC_injective D₀
    rw [map_mul, map_mul, map_intCast, ← hφ_α₂, ← hφ_γ, ← hφ_β₂, ← hφ_mul, hαγ₂, hφ_smul]
    change ((syzygyY (fun i => (x i : ℚ)) (s : ℚ) : ℚ) : ℂ) * _ = _
    rw [← hy]; push_cast; rfl
  have hrel_β : β₁ * β₂ = γ ^ 3 := by
    apply toC_injective D₀
    rw [map_mul, map_pow, ← hφ_β₁, ← hφ_β₂, ← hφ_γ, ← hφ_mul, ← hφ_pow, hββ]
  have hnorm_α₁ : Algebra.norm ℤ α₁ = y ^ 2 * z :=
    norm_eq_of_syzygy hD₀ hD_eq hD α₁ u₁ (x 0) (y ^ 2 * z) hα₁ (by
      push_cast; simpa only [syzygyAlpha1, xq, ← hu₁, ← hy, ← hz] using hNα₁)
  have hnorm_α₂ : Algebra.norm ℤ α₂ = y * z ^ 2 :=
    norm_eq_of_syzygy hD₀ hD_eq hD α₂ u₂ (x 1) (y * z ^ 2) hα₂ (by
      push_cast; simpa only [syzygyAlpha2, xq, ← hu₂, ← hy, ← hz] using hNα₂)
  have hnorm_γ : Algebra.norm ℤ γ = y * z :=
    norm_eq_of_syzygy hD₀ hD_eq hD γ r s (y * z) hγ (by
      push_cast; simpa only [syzygyGamma, xq, ← hr, ← hy, ← hz] using hNγ)
  have hnorm_β₁ : Algebra.norm ℤ β₁ = y ^ 3 :=
    norm_eq_of_syzygy hD₀ hD_eq hD β₁ w₁ (x 2) (y ^ 3) hβ₁ (by
      push_cast; simpa only [syzygyBeta1, xq, ← hw₁, ← hy] using hNβ₁)
  have hnorm_β₂ : Algebra.norm ℤ β₂ = z ^ 3 :=
    norm_eq_of_syzygy hD₀ hD_eq hD β₂ w₂ (x 3) (z ^ 3) hβ₂ (by
      push_cast; simpa only [syzygyBeta2, xq, ← hw₂, ← hz] using hNβ₂)
  have hnorm_zero : Algebra.norm ℤ (0 : quadInt D₀) = 0 := by
    have := quadInt_norm_eq hD₀ hD_eq 0 0 0 (by simp)
    omega
  have hne_of_norm_pos : ∀ {ξ : quadInt D₀}, 0 < Algebra.norm ℤ ξ → ξ ≠ 0 := by
    intro ξ hpos h0; rw [h0, hnorm_zero] at hpos; exact lt_irrefl 0 hpos
  have hα₁_ne : α₁ ≠ 0 := hne_of_norm_pos (hnorm_α₁ ▸ mul_pos (pow_pos hy_pos 2) hz_pos)
  have hα₂_ne : α₂ ≠ 0 := hne_of_norm_pos (hnorm_α₂ ▸ mul_pos hy_pos (pow_pos hz_pos 2))
  have hγ_ne : γ ≠ 0 := hne_of_norm_pos (hnorm_γ ▸ mul_pos hy_pos hz_pos)
  have hβ₁_ne : β₁ ≠ 0 := hne_of_norm_pos (hnorm_β₁ ▸ pow_pos hy_pos 3)
  have hβ₂_ne : β₂ ≠ 0 := hne_of_norm_pos (hnorm_β₂ ▸ pow_pos hz_pos 3)
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  have hvN_α₁ : padicValInt p (Algebra.norm ℤ α₁) = 2 * padicValInt p y + padicValInt p z := by
    rw [hnorm_α₁, sq, padicValInt.mul (mul_ne_zero hy_ne hy_ne) hz_ne,
      padicValInt.mul hy_ne hy_ne]; ring
  have hvN_α₂ : padicValInt p (Algebra.norm ℤ α₂) = padicValInt p y + 2 * padicValInt p z := by
    rw [hnorm_α₂, sq, padicValInt.mul hy_ne (mul_ne_zero hz_ne hz_ne),
      padicValInt.mul hz_ne hz_ne]; ring
  have hvN_γ : padicValInt p (Algebra.norm ℤ γ) = padicValInt p y + padicValInt p z := by
    rw [hnorm_γ, padicValInt.mul hy_ne hz_ne]
  have hvN_β₁ : padicValInt p (Algebra.norm ℤ β₁) = 3 * padicValInt p y := by
    rw [hnorm_β₁, show y ^ 3 = y * (y * y) by ring,
      padicValInt.mul hy_ne (mul_ne_zero hy_ne hy_ne), padicValInt.mul hy_ne hy_ne]; ring
  have hvN_β₂ : padicValInt p (Algebra.norm ℤ β₂) = 3 * padicValInt p z := by
    rw [hnorm_β₂, show z ^ 3 = z * (z * z) by ring,
      padicValInt.mul hz_ne (mul_ne_zero hz_ne hz_ne), padicValInt.mul hz_ne hz_ne]; ring
  have hpf_zero : p ∣ f → padicValInt p y = 0 ∧ padicValInt p z = 0 := by
    intro hpf
    have hny : ¬ p ∣ y.natAbs := by
      intro hpy
      have h1 : p ∣ (s * y * z).natAbs := by
        rw [Int.natAbs_mul, Int.natAbs_mul]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpy _) _
      exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpf h1)
    have hnz : ¬ p ∣ z.natAbs := by
      intro hpz
      have h1 : p ∣ (s * y * z).natAbs := by
        rw [Int.natAbs_mul, Int.natAbs_mul]
        exact dvd_mul_of_dvd_right hpz _
      exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpf h1)
    exact ⟨multiplicity_eq_zero_of_not_dvd hny, multiplicity_eq_zero_of_not_dvd hnz⟩
  have hprim_of_unram : ¬ p ∣ D₀ →
      (padicValInt p y = 0 ∧ padicValInt p z = 0) ∨
      (¬ ((p : quadInt D₀) ∣ β₁) ∧ ¬ ((p : quadInt D₀) ∣ β₂)) ∨
      ¬ ((p : quadInt D₀) ∣ γ) := by
    intro hnpD₀
    by_cases hpf : p ∣ f
    · exact Or.inl (hpf_zero hpf)
    · by_cases hps : (p : ℤ) ∣ s
      · right; left
        have hnpD : ¬ ((p : ℤ) ∣ (D : ℤ)) := by
          intro h
          have h' : p ∣ f ^ 2 * D₀ := by
            rw [← hD_eq]; exact Int.natCast_dvd_natCast.mp h
          rcases hp.dvd_mul.mp h' with hf2 | hD0
          · exact hpf (hp.dvd_of_dvd_pow hf2)
          · exact hnpD₀ hD0
        obtain ⟨hnot₁, hnot₂⟩ := (hprime_cond p hp hps).2 hnpD
        exact ⟨not_dvd_of_valid_beta hD_neg hD₀ hf_pos hD_eq hp hpf hw₁_mod hnot₁ β₁ hβ₁,
          not_dvd_of_valid_beta hD_neg hD₀ hf_pos hD_eq hp hpf hw₂_mod hnot₂ β₂ hβ₂⟩
      · right; right
        exact not_dvd_of_second_coord hD₀ hD_eq hp hpf hps γ hγ
  have hval := (quadInt_prime_splitting D₀ hD₀).2.2.2.2
  rcases ((quadInt_prime_splitting D₀ hD₀).1 p hp).1 with
    ⟨hnpD₀, hIp_prime, _, _⟩ |
    ⟨hpD₀, P, hP_prime, hIp_eq, hP_norm, hP_conj, _⟩ |
    ⟨hnpD₀, P, hP_prime, hPc_prime, hP_ne, hIp_eq, hP_norm, hPc_norm⟩
  · have hab : padicValInt p y = 0 ∧ padicValInt p z = 0 := by
      rcases hprim_of_unram hnpD₀ with h | ⟨hnd₁, hnd₂⟩ | hndγ
      · exact h
      · have hm₁ : multiplicity (Ideal.span {(p : quadInt D₀)}) (Ideal.span {β₁}) = 0 := by
          apply mult_eq_zero_of_not_dvd
          rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_span_singleton]
          exact hnd₁
        have hm₂ : multiplicity (Ideal.span {(p : quadInt D₀)}) (Ideal.span {β₂}) = 0 := by
          apply mult_eq_zero_of_not_dvd
          rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_span_singleton]
          exact hnd₂
        have h1 := (hval β₁ hβ₁_ne p hp).1 hIp_prime
        have h2 := (hval β₂ hβ₂_ne p hp).1 hIp_prime
        rw [hvN_β₁, hm₁] at h1
        rw [hvN_β₂, hm₂] at h2
        omega
      · have hmγ : multiplicity (Ideal.span {(p : quadInt D₀)}) (Ideal.span {γ}) = 0 := by
          apply mult_eq_zero_of_not_dvd
          rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_span_singleton]
          exact hndγ
        have h1 := (hval γ hγ_ne p hp).1 hIp_prime
        rw [hvN_γ, hmγ] at h1
        omega
    exact local_case_inert hD₀ hp hα₁_ne hα₂_ne hγ_ne hβ₁_ne hβ₂_ne
      hvN_α₁ hvN_α₂ hvN_γ hvN_β₁ hvN_β₂ hIp_prime hab.1 hab.2
  · have hab_le : padicValInt p y ≤ 1 ∧ padicValInt p z ≤ 1 := by
      by_cases hpf : p ∣ f
      · obtain ⟨ha0, hb0⟩ := hpf_zero hpf; omega
      · by_cases hps : (p : ℤ) ∣ s
        · have hpD : (p : ℤ) ∣ (D : ℤ) := by
            rw [hD_eq]
            exact Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_right hpD₀ _)
          obtain ⟨hny2, hnz2⟩ := (hprime_cond p hp hps).1 hpD
          have hle_one : ∀ {m : ℤ}, ¬ ((p : ℤ) ^ 2 ∣ m) → padicValInt p m ≤ 1 := by
            intro m hnm
            by_contra h
            have h2 : 2 ≤ padicValInt p m := by omega
            have hd : p ^ 2 ∣ m.natAbs := (Nat.pow_dvd_pow p h2).trans (pow_multiplicity_dvd p m.natAbs)
            exact hnm (by simpa using Int.natCast_dvd.mpr hd)
          exact ⟨hle_one hny2, hle_one hnz2⟩
        · have hndγ : ¬ ((p : quadInt D₀) ∣ γ) :=
            not_dvd_of_second_coord hD₀ hD_eq hp hpf hps γ hγ
          have hnd_Ip : ¬ (P ^ 2 ∣ Ideal.span {γ}) := by
            rw [← hIp_eq, Ideal.dvd_iff_le, Ideal.span_singleton_le_span_singleton]
            exact hndγ
          have hγv := (hval γ hγ_ne p hp).2.1 P hP_prime hIp_eq
          rw [hvN_γ] at hγv
          have hsum_le : padicValInt p y + padicValInt p z ≤ 1 := by
            by_contra h
            have h1 : P ^ 2 ∣ P ^ (multiplicity P (Ideal.span {γ})) :=
              pow_dvd_pow P (by omega)
            exact hnd_Ip (h1.trans (pow_multiplicity_dvd P (Ideal.span {γ})))
          omega
    exact local_case_ramified hD₀ hp hα₁_ne hα₂_ne hγ_ne hβ₁_ne hβ₂_ne
      hvN_α₁ hvN_α₂ hvN_γ hvN_β₁ hvN_β₂ hpf_zero hP_prime hIp_eq hP_norm hP_conj
      hab_le.1 hab_le.2
  · exact local_case_split hD₀ hp hy_pos hz_pos hα₁_ne hα₂_ne hγ_ne hβ₁_ne hβ₂_ne
      hrel_α₁ hrel_α₂ hrel_β hvN_β₁ hvN_β₂ hpf_zero hP_prime hPc_prime hP_ne hIp_eq
      hP_norm hPc_norm (hprim_of_unram hnpD₀)

end Cl3DhN2Lattice
end
