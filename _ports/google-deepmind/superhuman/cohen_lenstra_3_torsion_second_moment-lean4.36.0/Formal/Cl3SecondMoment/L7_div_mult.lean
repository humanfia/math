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
import Formal.Cl3SecondMoment.D_rank2_pair
import Formal.Cl3SecondMoment.D_rank2_datum
import Formal.Cl3SecondMoment.D_local_type
import Formal.Cl3SecondMoment.D_bad_data
import Formal.Cl3SecondMoment.D_adm_spec
import Formal.Cl3SecondMoment.L1_divisor_bound
import Formal.Cl3SecondMoment.L3_7
import Formal.Cl3SecondMoment.L5_5a
import Formal.Cl3SecondMoment.L5_6
import Formal.Cl3SecondMoment.L5_8
import Formal.Cl3SecondMoment.L6_norm_ineq
import Formal.Cl3SecondMoment.D_P12
import Formal.Cl3SecondMoment.D_box_saving
import Formal.Cl3SecondMoment.D_cl_torsion
import Formal.Cl3SecondMoment.D_ideal_prim_conj
import Formal.Cl3SecondMoment.D_imag_quad
import Formal.Cl3SecondMoment.D_minkowski_red_ideal
import Formal.Cl3SecondMoment.D_neg_fund_disc
import Formal.Cl3SecondMoment.D_refined_lattice
import Formal.Cl3SecondMoment.D_regimes

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma prod_prime_pow_ne_zero' {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime)
    (k : ℕ → ℕ) : (∏ p ∈ s, p ^ k p) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun p hp => _root_.pow_ne_zero _ (hs p hp).ne_zero

private lemma factorization_prod_prime_pow {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime)
    (k : ℕ → ℕ) (q : ℕ) :
    (∏ p ∈ s, p ^ k p).factorization q = if q ∈ s then k q else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_prime : a.Prime := hs a (Finset.mem_insert_self a s)
    have hs' : ∀ p ∈ s, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert ha,
      Nat.factorization_mul (_root_.pow_ne_zero _ ha_prime.ne_zero)
        (prod_prime_pow_ne_zero' hs' k),
      Finsupp.add_apply, ha_prime.factorization_pow, Finsupp.single_apply, ih hs']
    by_cases hqa : q = a
    · subst hqa
      simp [ha]
    · have haq : a ≠ q := Ne.symm hqa
      simp [hqa, haq]

private def imagQuadBasis (D : ℕ) : Module.Basis (Fin 2) ℚ (ImagQuadField D) :=
  Module.Basis.ofEquivFun
    { toFun := fun z i => if i = 0 then z.re else z.im
      invFun := fun f => ⟨f 0, f 1⟩
      left_inv := fun z => by ext <;> simp
      right_inv := fun f => by ext i; fin_cases i <;> simp
      map_add' := fun z w => by ext i; fin_cases i <;> simp
      map_smul' := fun c z => by ext i; fin_cases i <;> simp }

private lemma imagQuad_algebraNorm_eq_quadNorm (D : ℕ) [Fact (IsNegFundDisc D)]
    (z : ImagQuadField D) :
    Algebra.norm ℚ z = ImagQuadField.quadNorm z := by
  rw [Algebra.norm_apply, ← LinearMap.det_toMatrix (imagQuadBasis D), Matrix.det_fin_two]
  have h00 :
      LinearMap.toMatrix (imagQuadBasis D) (imagQuadBasis D)
        (Algebra.lmul ℚ (ImagQuadField D) z) 0 0 = z.re := by
    simp [LinearMap.toMatrix_apply, imagQuadBasis]
  have h10 :
      LinearMap.toMatrix (imagQuadBasis D) (imagQuadBasis D)
        (Algebra.lmul ℚ (ImagQuadField D) z) 1 0 = z.im := by
    simp [LinearMap.toMatrix_apply, imagQuadBasis]
  have h01 :
      LinearMap.toMatrix (imagQuadBasis D) (imagQuadBasis D)
        (Algebra.lmul ℚ (ImagQuadField D) z) 0 1 = -(D : ℚ) * z.im := by
    simp [LinearMap.toMatrix_apply, imagQuadBasis]
  have h11 :
      LinearMap.toMatrix (imagQuadBasis D) (imagQuadBasis D)
        (Algebra.lmul ℚ (ImagQuadField D) z) 1 1 = z.re := by
    simp [LinearMap.toMatrix_apply, imagQuadBasis]
  rw [h00, h10, h01, h11, ImagQuadField.quadNorm]
  ring

private lemma imagQuad_quadNorm_mul (D : ℕ) (z w : ImagQuadField D) :
    ImagQuadField.quadNorm (z * w) =
      ImagQuadField.quadNorm z * ImagQuadField.quadNorm w := by
  simp only [ImagQuadField.quadNorm, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
  ring

private lemma imagQuad_quadNorm_conj (D : ℕ) (z : ImagQuadField D) :
    ImagQuadField.quadNorm (ImagQuadField.conj z) = ImagQuadField.quadNorm z := by
  simp only [ImagQuadField.quadNorm, ImagQuadField.conj, QuadraticAlgebra.re_star,
    QuadraticAlgebra.im_star]
  ring

private lemma imagQuad_quadNorm_div_natCast (D n : ℕ) (hn : n ≠ 0) (z : ImagQuadField D) :
    ImagQuadField.quadNorm (z / (n : ImagQuadField D)) =
      ImagQuadField.quadNorm z / (n : ℚ) ^ 2 := by
  have hcast : ∀ m : ℕ, (m : ImagQuadField D) = ⟨(m : ℚ), 0⟩ := by
    intro m
    induction m with
    | zero => ext <;> simp
    | succ m ih =>
      rw [Nat.cast_succ, Nat.cast_succ, ih]
      ext <;> simp <;> rfl
  have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hdiv : z / (n : ImagQuadField D) = ⟨z.re / (n : ℚ), z.im / (n : ℚ)⟩ := by
    rw [hcast n]
    change QuadraticAlgebra.instDiv.div z ⟨(n : ℚ), 0⟩ = _
    delta QuadraticAlgebra.instDiv
    dsimp only
    ext <;> simp [QuadraticAlgebra.norm] <;> (field_simp [hnq]; try ring)
  rw [hdiv, ImagQuadField.quadNorm, ImagQuadField.quadNorm]
  field_simp [hnq]

private lemma imagQuad_quadNorm_mkHalf (D : ℕ) (a b : ℤ) :
    ImagQuadField.quadNorm (ImagQuadField.mkHalf D (a : ℚ) (b : ℚ)) =
      ((a : ℚ) ^ 2 + (D : ℚ) * (b : ℚ) ^ 2) / 4 := by
  simp only [ImagQuadField.quadNorm, ImagQuadField.mkHalf]
  ring

private lemma imagQuad_span_absNorm_eq (D : ℕ) [Fact (IsNegFundDisc D)]
    (x : NumberField.RingOfIntegers (ImagQuadField D)) (a b : ℤ)
    (hx : (x : ImagQuadField D) = ImagQuadField.mkHalf D (a : ℚ) (b : ℚ)) :
    4 * (idealNorm (Ideal.span {x}) : ℤ) = a ^ 2 + (D : ℤ) * b ^ 2 := by
  have hnorm_loc :
      Algebra.norm ℚ (x : ImagQuadField D) = ((Algebra.norm ℤ x : ℤ) : ℚ) := by
    have h := Algebra.norm_localization (R := ℤ) (M := nonZeroDivisors ℤ)
      (S := NumberField.RingOfIntegers (ImagQuadField D))
      (Rₘ := ℚ) (Sₘ := ImagQuadField D) x
    simpa using h
  have hq : ((Algebra.norm ℤ x : ℤ) : ℚ) =
      ((a : ℚ) ^ 2 + (D : ℚ) * (b : ℚ) ^ 2) / 4 := by
    rw [← hnorm_loc, imagQuad_algebraNorm_eq_quadNorm, hx, imagQuad_quadNorm_mkHalf]
  have hq4 : ((4 * Algebra.norm ℤ x : ℤ) : ℚ) = ((a ^ 2 + (D : ℤ) * b ^ 2 : ℤ) : ℚ) := by
    push_cast
    linarith
  have hz : 4 * Algebra.norm ℤ x = a ^ 2 + (D : ℤ) * b ^ 2 := Rat.intCast_injective hq4
  have hnn : 0 ≤ Algebra.norm ℤ x := by
    have hDnn : (0 : ℤ) ≤ (D : ℤ) := Int.natCast_nonneg D
    nlinarith [sq_nonneg a, sq_nonneg b]
  have habs : (idealNorm (Ideal.span {x}) : ℤ) = Algebra.norm ℤ x := by
    unfold idealNorm
    rw [Ideal.absNorm_span_singleton]
    exact Int.natAbs_of_nonneg hnn
  linarith

private lemma coord_lt_two_mul_B_of_triple {B : ℝ} (hB : 0 < B)
    {D y2 y3 y4 : ℕ} {u v : ℤ}
    (hD_pos : 0 < D) (hD_hi : (D : ℝ) < 2 * B ^ 4)
    (hy2 : 3 * y2 ^ 2 ≤ D) (hy3 : 3 * y3 ^ 2 ≤ D) (hy4 : 3 * y4 ^ 2 ≤ D)
    (hnorm : 4 * ((y2 * y3 * y4 : ℕ) : ℤ) = u ^ 2 + (D : ℤ) * v ^ 2) :
    (v.natAbs : ℝ) < 2 * B := by
  have hDv_z : (D : ℤ) * (v.natAbs : ℤ) ^ 2 ≤ 4 * ((y2 * y3 * y4 : ℕ) : ℤ) := by
    have hvsq : (v.natAbs : ℤ) ^ 2 = v ^ 2 := Int.natAbs_sq v
    nlinarith [sq_nonneg u]
  have hDv : D * v.natAbs ^ 2 ≤ 4 * (y2 * y3 * y4) := by
    exact_mod_cast hDv_z
  have hpow : 27 * D ^ 2 * v.natAbs ^ 4 ≤ 16 * D ^ 3 := by
    calc 27 * D ^ 2 * v.natAbs ^ 4
        = 27 * (D * v.natAbs ^ 2) ^ 2 := by ring
      _ ≤ 27 * (4 * (y2 * y3 * y4)) ^ 2 :=
          Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left hDv 2)
      _ = 16 * ((3 * y2 ^ 2) * (3 * y3 ^ 2) * (3 * y4 ^ 2)) := by ring
      _ ≤ 16 * (D * D * D) :=
          Nat.mul_le_mul_left 16
            (Nat.mul_le_mul (Nat.mul_le_mul hy2 hy3) hy4)
      _ = 16 * D ^ 3 := by ring
  have hv4_nat : 27 * v.natAbs ^ 4 ≤ 16 * D := by
    have hD2 : 0 < D ^ 2 := _root_.pow_pos hD_pos 2
    have hpow' : D ^ 2 * (27 * v.natAbs ^ 4) ≤ D ^ 2 * (16 * D) := by
      linarith [show D ^ 2 * (27 * v.natAbs ^ 4) = 27 * D ^ 2 * v.natAbs ^ 4 by ring,
                show D ^ 2 * (16 * D) = 16 * D ^ 3 by ring]
    exact Nat.le_of_mul_le_mul_left hpow' hD2
  have hv4_r : (27 : ℝ) * (v.natAbs : ℝ) ^ 4 ≤ 16 * (D : ℝ) := by
    have := Nat.cast_le (α := ℝ).mpr hv4_nat
    push_cast at this
    exact this
  have hB4 : 0 < B ^ 4 := _root_.pow_pos hB 4
  have hlt4 : (v.natAbs : ℝ) ^ 4 < (2 * B) ^ 4 := by
    have : (2 * B) ^ 4 = 16 * B ^ 4 := by ring
    linarith
  by_contra hge
  have hge' : 2 * B ≤ (v.natAbs : ℝ) := not_lt.mp hge
  have hle4 : (2 * B) ^ 4 ≤ (v.natAbs : ℝ) ^ 4 :=
    pow_le_pow_left₀ (by linarith) hge' 4
  linarith

private lemma n_lt_two_mul_B_sq_of_quad {B : ℝ} (hB : 0 < B)
    {D y2 y3 y4 : ℕ} {r n : ℤ}
    (hD_pos : 0 < D) (hD_hi : (D : ℝ) < 2 * B ^ 4)
    (hy2 : 3 * y2 ^ 2 ≤ D) (hy3 : 3 * y3 ^ 2 ≤ D) (hy4 : 3 * y4 ^ 2 ≤ D)
    (hnorm : 4 * ((y2 ^ 2 * y3 * y4 : ℕ) : ℤ) = r ^ 2 + (D : ℤ) * n ^ 2) :
    (n.natAbs : ℝ) < 2 * B ^ 2 := by
  have hDn_z : (D : ℤ) * (n.natAbs : ℤ) ^ 2 ≤ 4 * ((y2 ^ 2 * y3 * y4 : ℕ) : ℤ) := by
    have hnsq : (n.natAbs : ℤ) ^ 2 = n ^ 2 := Int.natAbs_sq n
    nlinarith [sq_nonneg r]
  have hDn : D * n.natAbs ^ 2 ≤ 4 * (y2 ^ 2 * y3 * y4) := by
    exact_mod_cast hDn_z
  have hpow : 81 * D ^ 2 * n.natAbs ^ 4 ≤ 16 * D ^ 4 := by
    calc 81 * D ^ 2 * n.natAbs ^ 4
        = 81 * (D * n.natAbs ^ 2) ^ 2 := by ring
      _ ≤ 81 * (4 * (y2 ^ 2 * y3 * y4)) ^ 2 :=
          Nat.mul_le_mul_left 81 (Nat.pow_le_pow_left hDn 2)
      _ = 16 * ((3 * y2 ^ 2) ^ 2 * (3 * y3 ^ 2) * (3 * y4 ^ 2)) := by ring
      _ ≤ 16 * (D ^ 2 * D * D) :=
          Nat.mul_le_mul_left 16
            (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hy2 2) hy3) hy4)
      _ = 16 * D ^ 4 := by ring
  have hn4_nat : 81 * n.natAbs ^ 4 ≤ 16 * D ^ 2 := by
    have hD2 : 0 < D ^ 2 := _root_.pow_pos hD_pos 2
    have hpow' : D ^ 2 * (81 * n.natAbs ^ 4) ≤ D ^ 2 * (16 * D ^ 2) := by
      linarith [show D ^ 2 * (81 * n.natAbs ^ 4) = 81 * D ^ 2 * n.natAbs ^ 4 by ring,
                show D ^ 2 * (16 * D ^ 2) = 16 * D ^ 4 by ring]
    exact Nat.le_of_mul_le_mul_left hpow' hD2
  have hn4_r : (81 : ℝ) * (n.natAbs : ℝ) ^ 4 ≤ 16 * (D : ℝ) ^ 2 := by
    have := Nat.cast_le (α := ℝ).mpr hn4_nat
    push_cast at this
    exact this
  have hDsq : (D : ℝ) ^ 2 < 4 * B ^ 8 := by
    have hDnn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
    nlinarith
  have hB8 : 0 < B ^ 8 := _root_.pow_pos hB 8
  have hlt4 : (n.natAbs : ℝ) ^ 4 < (2 * B ^ 2) ^ 4 := by
    have : (2 * B ^ 2) ^ 4 = 16 * B ^ 8 := by ring
    linarith
  by_contra hge
  have hge' : 2 * B ^ 2 ≤ (n.natAbs : ℝ) := not_lt.mp hge
  have hle4 : (2 * B ^ 2) ^ 4 ≤ (n.natAbs : ℝ) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hge' 4
  linarith

private lemma datum_M1_and_n2_bounds {B : ℝ} (hB : 2 ≤ B) {pair : Rank2Pair}
    (d : Rank2Datum pair) (hD_hi : (pair.D : ℝ) < 2 * B ^ 4) :
    (d.M1.natAbs : ℝ) < 16 * B ^ 3 ∧ (d.n2.natAbs : ℝ) < 2 * B ^ 2 := by
  have hBpos : 0 < B := by linarith
  have hDpos : 0 < pair.D := pair.hD.1
  have hnorm_beta1 :
      4 * ((d.y2 * d.y3 * d.y4 : ℕ) : ℤ) = d.u1 ^ 2 + (pair.D : ℤ) * d.v1 ^ 2 := by
    have h := imagQuad_span_absNorm_eq pair.D d.beta1 d.u1 d.v1 d.hbeta1_eq
    have hyn : idealNorm (Ideal.span {d.beta1}) = d.y2 * d.y3 * d.y4 := by
      rw [d.hy2_def, d.hy3_def, d.hy4_def]
      unfold idealNorm
      rw [d.hbeta1_span, map_mul, map_mul]
    rwa [hyn] at h
  have hnorm_alpha2 :
      4 * ((d.y2 * d.y2 * d.y2 : ℕ) : ℤ) = d.w2 ^ 2 + (pair.D : ℤ) * d.q2 ^ 2 := by
    have h := imagQuad_span_absNorm_eq pair.D d.alpha2 d.w2 d.q2 d.halpha2_eq
    have hyn : idealNorm (Ideal.span {d.alpha2}) = d.y2 * d.y2 * d.y2 := by
      rw [d.hy2_def]
      unfold idealNorm
      rw [d.halpha2_span, map_pow]
      ring
    rwa [hyn] at h
  have hnorm_alpha3 :
      4 * ((d.y3 * d.y3 * d.y3 : ℕ) : ℤ) = d.w3 ^ 2 + (pair.D : ℤ) * d.q3 ^ 2 := by
    have h := imagQuad_span_absNorm_eq pair.D d.alpha3 d.w3 d.q3 d.halpha3_eq
    have hyn : idealNorm (Ideal.span {d.alpha3}) = d.y3 * d.y3 * d.y3 := by
      rw [d.hy3_def]
      unfold idealNorm
      rw [d.halpha3_span, map_pow]
      ring
    rwa [hyn] at h
  have hnorm_alpha4 :
      4 * ((d.y4 * d.y4 * d.y4 : ℕ) : ℤ) = d.w4 ^ 2 + (pair.D : ℤ) * d.q4 ^ 2 := by
    have h := imagQuad_span_absNorm_eq pair.D d.alpha4 d.w4 d.q4 d.halpha4_eq
    have hyn : idealNorm (Ideal.span {d.alpha4}) = d.y4 * d.y4 * d.y4 := by
      rw [d.hy4_def]
      unfold idealNorm
      rw [d.halpha4_span, map_pow]
      ring
    rwa [hyn] at h
  have hnorm_gamma2 :
      4 * ((d.y2 ^ 2 * d.y3 * d.y4 : ℕ) : ℤ) = d.r2 ^ 2 + (pair.D : ℤ) * d.n2 ^ 2 := by
    have hq_lhs : ImagQuadField.quadNorm (d.gamma2 : ImagQuadField pair.D) =
        ((d.r2 : ℚ) ^ 2 + (pair.D : ℚ) * (d.n2 : ℚ) ^ 2) / 4 := by
      rw [d.hgamma2_eq, imagQuad_quadNorm_mkHalf]
    have hq_b1 : ImagQuadField.quadNorm (d.beta1 : ImagQuadField pair.D) =
        ((d.y2 * d.y3 * d.y4 : ℕ) : ℚ) := by
      rw [d.hbeta1_eq, imagQuad_quadNorm_mkHalf]
      have : ((d.u1 : ℚ) ^ 2 + (pair.D : ℚ) * (d.v1 : ℚ) ^ 2) =
          4 * ((d.y2 * d.y3 * d.y4 : ℕ) : ℚ) := by
        exact_mod_cast hnorm_beta1.symm
      linarith
    have hq_a2 : ImagQuadField.quadNorm (d.alpha2 : ImagQuadField pair.D) =
        ((d.y2 * d.y2 * d.y2 : ℕ) : ℚ) := by
      rw [d.halpha2_eq, imagQuad_quadNorm_mkHalf]
      have : ((d.w2 : ℚ) ^ 2 + (pair.D : ℚ) * (d.q2 : ℚ) ^ 2) =
          4 * ((d.y2 * d.y2 * d.y2 : ℕ) : ℚ) := by
        exact_mod_cast hnorm_alpha2.symm
      linarith
    have hq_rhs : ImagQuadField.quadNorm (d.gamma2 : ImagQuadField pair.D) =
        ((d.y2 ^ 2 * d.y3 * d.y4 : ℕ) : ℚ) := by
      rw [d.hgamma2_def,
        imagQuad_quadNorm_div_natCast pair.D d.y2 (by have := d.hy2_gt; omega),
        imagQuad_quadNorm_mul, imagQuad_quadNorm_conj, hq_b1, hq_a2]
      have hy2_ne : (d.y2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := d.hy2_gt; omega)
      push_cast
      field_simp [hy2_ne]
    have hq_eq : ((4 * ((d.y2 ^ 2 * d.y3 * d.y4 : ℕ) : ℤ) : ℤ) : ℚ) =
        ((d.r2 ^ 2 + (pair.D : ℤ) * d.n2 ^ 2 : ℤ) : ℚ) := by
      push_cast at hq_rhs ⊢
      linarith
    exact Rat.intCast_injective hq_eq
  have hv1 : (d.v1.natAbs : ℝ) < 2 * B :=
    coord_lt_two_mul_B_of_triple hBpos hDpos hD_hi d.hy2_sq d.hy3_sq d.hy4_sq hnorm_beta1
  have hq2 : (d.q2.natAbs : ℝ) < 2 * B :=
    coord_lt_two_mul_B_of_triple hBpos hDpos hD_hi d.hy2_sq d.hy2_sq d.hy2_sq hnorm_alpha2
  have hq3 : (d.q3.natAbs : ℝ) < 2 * B :=
    coord_lt_two_mul_B_of_triple hBpos hDpos hD_hi d.hy3_sq d.hy3_sq d.hy3_sq hnorm_alpha3
  have hq4 : (d.q4.natAbs : ℝ) < 2 * B :=
    coord_lt_two_mul_B_of_triple hBpos hDpos hD_hi d.hy4_sq d.hy4_sq d.hy4_sq hnorm_alpha4
  have hn2 : (d.n2.natAbs : ℝ) < 2 * B ^ 2 :=
    n_lt_two_mul_B_sq_of_quad hBpos hDpos hD_hi d.hy2_sq d.hy3_sq d.hy4_sq hnorm_gamma2
  have hM1_nat : d.M1.natAbs ≤
      d.q2.natAbs * d.q3.natAbs * d.q4.natAbs + d.v1.natAbs ^ 3 := by
    calc d.M1.natAbs
        = (d.q2 * d.q3 * d.q4 - d.v1 ^ 3).natAbs := rfl
      _ ≤ (d.q2 * d.q3 * d.q4).natAbs + (d.v1 ^ 3).natAbs := Int.natAbs_sub_le _ _
      _ = d.q2.natAbs * d.q3.natAbs * d.q4.natAbs + d.v1.natAbs ^ 3 := by
          rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow]
  have hM1_r : (d.M1.natAbs : ℝ) < 16 * B ^ 3 := by
    have hcast : (d.M1.natAbs : ℝ) ≤
        (d.q2.natAbs : ℝ) * (d.q3.natAbs : ℝ) * (d.q4.natAbs : ℝ) +
          (d.v1.natAbs : ℝ) ^ 3 := by
      have := Nat.cast_le (α := ℝ).mpr hM1_nat
      push_cast at this
      exact this
    have hq23 : (d.q2.natAbs : ℝ) * (d.q3.natAbs : ℝ) < (2 * B) * (2 * B) :=
      mul_lt_mul'' hq2 hq3 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hq234 : (d.q2.natAbs : ℝ) * (d.q3.natAbs : ℝ) * (d.q4.natAbs : ℝ) <
        (2 * B) * (2 * B) * (2 * B) :=
      mul_lt_mul'' hq23 hq4 (by positivity) (Nat.cast_nonneg _)
    have hv13 : (d.v1.natAbs : ℝ) ^ 3 < (2 * B) ^ 3 :=
      pow_lt_pow_left₀ hv1 (Nat.cast_nonneg _) (by decide)
    linarith [show (2 * B) * (2 * B) * (2 * B) + (2 * B) ^ 3 = 16 * B ^ 3 by ring]
  exact ⟨hM1_r, hn2⟩

private lemma datum_n_ne_zero {pair : Rank2Pair} (d : Rank2Datum pair) (hd : d.IsNondeg) :
    d.n2 ≠ 0 ∧ d.n3 ≠ 0 ∧ d.n4 ≠ 0 := by
  have h := hd.2.2
  refine ⟨?_, ?_, ?_⟩
  · intro h0; apply h; simp [h0]
  · intro h0; apply h; simp [h0]
  · intro h0; apply h; simp [h0]

private lemma datum_g_ne_zero {pair : Rank2Pair} (d : Rank2Datum pair) (hd : d.IsNondeg) :
    d.g ≠ 0 := by
  have hn2 : d.n2.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (datum_n_ne_zero d hd).1
  unfold Rank2Datum.g
  intro h0
  exact hn2 (Nat.eq_zero_of_gcd_eq_zero_left h0)

private lemma datum_g_factorization {pair : Rank2Pair} (d : Rank2Datum pair) (hd : d.IsNondeg)
    (p : ℕ) :
    d.g.factorization p =
      min (d.n2.natAbs.factorization p)
        (min (d.n3.natAbs.factorization p) (d.n4.natAbs.factorization p)) := by
  rcases datum_n_ne_zero d hd with ⟨hn2, hn3, hn4⟩
  have h2 : d.n2.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn2
  have h3 : d.n3.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn3
  have h4 : d.n4.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn4
  have h34 : Nat.gcd d.n3.natAbs d.n4.natAbs ≠ 0 := by
    intro h0; exact h3 (Nat.eq_zero_of_gcd_eq_zero_left h0)
  unfold Rank2Datum.g
  rw [Nat.factorization_gcd h2 h34, Nat.factorization_gcd h3 h4]
  simp [Finsupp.inf_apply]

private lemma datum_exists_min_nF {pair : Rank2Pair} (d : Rank2Datum pair) (p : ℕ) :
    ∃ j : Fin 3,
      (d.nF j).natAbs.factorization p =
        min (d.n2.natAbs.factorization p)
          (min (d.n3.natAbs.factorization p) (d.n4.natAbs.factorization p)) := by
  by_cases h2 : d.n2.natAbs.factorization p ≤
      min (d.n3.natAbs.factorization p) (d.n4.natAbs.factorization p)
  · exact ⟨0, by simp [min_eq_left h2]⟩
  · by_cases h3 : d.n3.natAbs.factorization p ≤ d.n4.natAbs.factorization p
    · exact ⟨1, by simp; omega⟩
    · exact ⟨2, by simp; omega⟩

private lemma datum_badPrimes_prime {pair : Rank2Pair} (d : Rank2Datum pair) :
    ∀ p ∈ d.badPrimes, p.Prime := fun _ hp =>
  (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1

private lemma datum_Mbad_dvd_M1 {pair : Rank2Pair} (d : Rank2Datum pair) (hd : d.IsNondeg) :
    d.Mbad ∣ d.M1.natAbs := by
  have hM1 : d.M1.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hd.2.1
  have hMbad_ne : d.Mbad ≠ 0 := d.badPrimeSpec.Mbad_ne_zero
  rw [← Nat.factorization_le_iff_dvd hMbad_ne hM1]
  intro p
  have hMbad_eq : d.Mbad = ∏ q ∈ d.badPrimes, q ^ (d.localTypeAt q).e := by
    unfold Rank2Datum.Mbad BadPrimeSpec.Mbad
    rw [d.badPrimeSpec_primes]
    refine Finset.prod_congr rfl fun q hq => ?_
    rw [d.badPrimeSpec_tau hq]
  rw [hMbad_eq, factorization_prod_prime_pow (datum_badPrimes_prime d)]
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le _

private lemma datum_coprime_g0_prod_bad {pair : Rank2Pair} (d : Rank2Datum pair)
    (hd : d.IsNondeg) (k : ℕ → ℕ) :
    Nat.Coprime d.g0 (∏ p ∈ d.badPrimes, p ^ k p) := by
  have hcop : Nat.Coprime d.g0 d.M1.natAbs :=
    (bad_data_valid_and_local_factor d hd).2.2.2.1
  refine Nat.Coprime.prod_right fun p hp => ?_
  have hp_dvd : p ∣ d.M1.natAbs :=
    (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).2.1
  exact (hcop.coprime_dvd_right hp_dvd).pow_right (k p)

private lemma datum_g0_factorization {pair : Rank2Pair} (d : Rank2Datum pair) (p : ℕ) :
    d.g0.factorization p =
      if p ∈ d.g.primeFactors.filter (fun q : ℕ => ¬ ((q : ℤ) ∣ d.M1))
      then d.g.factorization p else 0 := by
  unfold Rank2Datum.g0
  exact factorization_prod_prime_pow
    (fun q hq => (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1).1) _ p

private lemma datum_Eext_eq_prod {pair : Rank2Pair} (d : Rank2Datum pair) :
    d.Eext = ∏ p ∈ d.badPrimes, p ^ (d.localTypeAt p).extra := by
  unfold Rank2Datum.Eext BadPrimeSpec.Eext
  rw [d.badPrimeSpec_primes]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [d.badPrimeSpec_tau hp]

private lemma datum_Eext_factorization {pair : Rank2Pair} (d : Rank2Datum pair) (p : ℕ) :
    d.Eext.factorization p =
      if p ∈ d.badPrimes then (d.localTypeAt p).extra else 0 := by
  rw [datum_Eext_eq_prod]
  exact factorization_prod_prime_pow (datum_badPrimes_prime d) _ p

private lemma datum_gExt_factorization {pair : Rank2Pair} (d : Rank2Datum pair) (p : ℕ) :
    d.gExt.factorization p =
      if p ∈ d.badPrimes.filter (fun q => (d.localTypeAt q).e < (d.localTypeAt q).extra)
      then (d.localTypeAt p).extra else 0 := by
  have hgExt_eq : d.gExt =
      ∏ q ∈ d.badPrimes.filter (fun q => (d.localTypeAt q).e < (d.localTypeAt q).extra),
        q ^ (d.localTypeAt q).extra := by
    unfold Rank2Datum.gExt BadPrimeSpec.gExt
    rw [d.badPrimeSpec_primes]
    have hfilt :
        d.badPrimes.filter (fun q => (d.badPrimeSpec.tau q).e < (d.badPrimeSpec.tau q).extra) =
        d.badPrimes.filter (fun q => (d.localTypeAt q).e < (d.localTypeAt q).extra) := by
      ext q
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨hq, hlt⟩ => ⟨hq, by rwa [d.badPrimeSpec_tau hq] at hlt⟩,
             fun ⟨hq, hlt⟩ => ⟨hq, by rwa [d.badPrimeSpec_tau hq]⟩⟩
    rw [hfilt]
    refine Finset.prod_congr rfl fun q hq => ?_
    rw [d.badPrimeSpec_tau (Finset.mem_filter.mp hq).1]
  rw [hgExt_eq]
  exact factorization_prod_prime_pow
    (fun q hq => datum_badPrimes_prime d q (Finset.mem_filter.mp hq).1) _ p

private lemma datum_D0_dvd_g {pair : Rank2Pair} (d : Rank2Datum pair) (hd : d.IsNondeg) :
    d.D0 ∣ d.g := by
  have hg_ne : d.g ≠ 0 := datum_g_ne_zero d hd
  have hg0_ne : d.g0 ≠ 0 := by have := d.g0_pos; omega
  have hEext_ne : d.Eext ≠ 0 := d.badPrimeSpec.Eext_pos.ne'
  have hg0_dvd : d.g0 ∣ d.g := by
    rw [← Nat.factorization_le_iff_dvd hg0_ne hg_ne]
    intro p
    rw [datum_g0_factorization]
    split_ifs <;> omega
  have hEext_dvd : d.Eext ∣ d.g := by
    rw [← Nat.factorization_le_iff_dvd hEext_ne hg_ne]
    intro p
    rw [datum_Eext_factorization]
    split_ifs
    · dsimp only [Rank2Datum.localTypeAt]; omega
    · omega
  have hcop : Nat.Coprime d.g0 d.Eext := by
    rw [datum_Eext_eq_prod]
    exact datum_coprime_g0_prod_bad d hd _
  exact hcop.mul_dvd_of_dvd_of_dvd hg0_dvd hEext_dvd

private lemma padicValNat_eq_factorization_of_prime {p : ℕ} (hp : p.Prime) (n : ℕ) :
    padicValNat p n = n.factorization p := by
  rw [Nat.factorization_def n hp]
  simp only [Nat.padicValNat_def]

private lemma datum_g0_sq_Eext_cube_dvd {pair : Rank2Pair} (d : Rank2Datum pair)
    (hd : d.IsNondeg) :
    d.g0 ^ 2 * d.Eext ^ 3 ∣ d.v1.natAbs * (d.q2 * d.q3 * d.q4).natAbs := by
  by_cases hq : d.q2 * d.q3 * d.q4 = 0
  · simp [hq]
  have hq2 : d.q2.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (fun h0 => hq (by simp [h0]))
  have hq3 : d.q3.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (fun h0 => hq (by simp [h0]))
  have hq4 : d.q4.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (fun h0 => hq (by simp [h0]))
  have hv1 : d.v1.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (by have := hd.1; omega)
  have hg0_ne : d.g0 ≠ 0 := by have := d.g0_pos; omega
  have hEext_ne : d.Eext ≠ 0 := d.badPrimeSpec.Eext_pos.ne'
  have hLHS : d.g0 ^ 2 * d.Eext ^ 3 ≠ 0 :=
    _root_.mul_ne_zero (_root_.pow_ne_zero 2 hg0_ne) (_root_.pow_ne_zero 3 hEext_ne)
  have hRHS : d.v1.natAbs * (d.q2 * d.q3 * d.q4).natAbs ≠ 0 :=
    _root_.mul_ne_zero hv1 (Int.natAbs_ne_zero.mpr hq)
  rw [← Nat.factorization_le_iff_dvd hLHS hRHS]
  intro p
  rw [Nat.factorization_mul (_root_.pow_ne_zero 2 hg0_ne) (_root_.pow_ne_zero 3 hEext_ne),
    Finsupp.add_apply, Nat.factorization_pow, Nat.factorization_pow,
    Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
    Int.natAbs_mul, Int.natAbs_mul,
    Nat.factorization_mul hv1 (_root_.mul_ne_zero (_root_.mul_ne_zero hq2 hq3) hq4),
    Nat.factorization_mul (_root_.mul_ne_zero hq2 hq3) hq4,
    Nat.factorization_mul hq2 hq3]
  simp only [Finsupp.add_apply]
  have hqF_le : ∀ j : Fin 3,
      (d.qF j).natAbs.factorization p ≤
        d.q2.natAbs.factorization p + d.q3.natAbs.factorization p +
          d.q4.natAbs.factorization p := by
    intro j; fin_cases j <;> simp <;> omega
  rw [datum_g0_factorization d p, datum_Eext_factorization d p]
  by_cases hg0_mem : p ∈ d.g.primeFactors.filter (fun q : ℕ => ¬ ((q : ℤ) ∣ d.M1))
  · have hp_pf : p ∈ d.g.primeFactors := (Finset.mem_filter.mp hg0_mem).1
    have hp : p.Prime := (Nat.mem_primeFactors.mp hp_pf).1
    have hndvd : ¬ ((p : ℤ) ∣ d.M1) := (Finset.mem_filter.mp hg0_mem).2
    have hnot_bad : p ∉ d.badPrimes := by
      rw [d.mem_badPrimes_iff hd.2.1]
      intro hbad
      exact hndvd hbad.2.1
    rw [if_pos hg0_mem, if_neg hnot_bad, Nat.mul_zero, Nat.add_zero]
    have hct_pos : 1 ≤ d.g.factorization p := by
      have hsupp : p ∈ d.g.factorization.support := by simpa using hp_pf
      have hne := Finsupp.mem_support_iff.mp hsupp
      omega
    have hM1_zero : d.M1.natAbs.factorization p = 0 := by
      by_contra hne
      have hsupp : p ∈ d.M1.natAbs.factorization.support := Finsupp.mem_support_iff.mpr hne
      have hpf' : p ∈ d.M1.natAbs.primeFactors := by simpa using hsupp
      have hdvd_nat : p ∣ d.M1.natAbs := (Nat.mem_primeFactors.mp hpf').2.1
      exact hndvd (by simpa [← Int.natAbs_dvd_natAbs] using hdvd_nat)
    rcases datum_exists_min_nF d p with ⟨j, hj⟩
    have hgfac := datum_g_factorization d hd p
    have hbound := (datum_padic_gcd_bound d hd hp).1 j
      (by simpa only [padicValNat_eq_factorization_of_prime hp] using hj)
      (by
        simp only [padicValNat_eq_factorization_of_prime hp]
        omega)
    simp only [padicValNat_eq_factorization_of_prime hp] at hbound
    have hle := hqF_le j
    split_ifs at hbound <;> omega
  · rw [if_neg hg0_mem, Nat.mul_zero, Nat.zero_add]
    by_cases hbad_mem : p ∈ d.badPrimes
    · rw [if_pos hbad_mem]
      by_cases hex0 : (d.localTypeAt p).extra = 0
      · rw [hex0, Nat.mul_zero]; exact Nat.zero_le _
      · have hp_pf : p ∈ d.M1.natAbs.primeFactors := (Finset.mem_filter.mp hbad_mem).1
        have hp : p.Prime := (Nat.mem_primeFactors.mp hp_pf).1
        have he_pos : 1 ≤ d.M1.natAbs.factorization p := by
          have hsupp : p ∈ d.M1.natAbs.factorization.support := by simpa using hp_pf
          have hne := Finsupp.mem_support_iff.mp hsupp
          omega
        have hex_def : (d.localTypeAt p).extra =
            d.g.factorization p - d.M1.natAbs.factorization p := rfl
        rcases datum_exists_min_nF d p with ⟨j, hj⟩
        have hgfac := datum_g_factorization d hd p
        have hbound := (datum_padic_gcd_bound d hd hp).1 j
          (by simpa only [padicValNat_eq_factorization_of_prime hp] using hj)
          (by
            simp only [padicValNat_eq_factorization_of_prime hp]
            omega)
        simp only [padicValNat_eq_factorization_of_prime hp] at hbound
        have hle := hqF_le j
        split_ifs at hbound <;> omega
    · rw [if_neg hbad_mem, Nat.mul_zero]
      exact Nat.zero_le _

private lemma datum_isAdmissibleSpec {pair : Rank2Pair} (d : Rank2Datum pair)
    (hd : d.IsNondeg) : IsAdmissibleSpec d.badPrimeSpec := by
  have hvalid : d.badPrimeSpec.IsValid := (bad_data_valid_and_local_factor d hd).1
  intro p hp
  rw [isAdmissibleLocalType_iff]
  have hp_bad : p ∈ d.badPrimes := by rwa [d.badPrimeSpec_primes] at hp
  have hv : (d.badPrimeSpec.tau p).IsValid p := hvalid p hp
  refine ⟨hv, ?_, ?_⟩
  · intro hp2 hexcl
    have hodd : Odd p := hv.prime.odd_of_ne_two (by omega)
    rw [d.badPrimeSpec_tau hp_bad] at hexcl
    rcases hexcl with ⟨he, ha, hex,
      ⟨hf2, hf3, hf4, hb2, hb3, hb4⟩ |
      ⟨hf2, hf3, hf4, hb3, hb2, hb4⟩ |
      ⟨hf2, hf3, hf4, hb4, hb2, hb3⟩⟩
    · refine no_local_type_6_2 d hd hp_bad hodd he ha hex 0 hf2 hb2 fun k hk => ?_
      fin_cases k
      · exact absurd rfl hk
      · exact ⟨hf3, by simp; omega⟩
      · exact ⟨hf4, by simp; omega⟩
    · refine no_local_type_6_2 d hd hp_bad hodd he ha hex 1 hf3 hb3 fun k hk => ?_
      fin_cases k
      · exact ⟨hf2, by simp; omega⟩
      · exact absurd rfl hk
      · exact ⟨hf4, by simp; omega⟩
    · refine no_local_type_6_2 d hd hp_bad hodd he ha hex 2 hf4 hb4 fun k hk => ?_
      fin_cases k
      · exact ⟨hf2, by simp; omega⟩
      · exact ⟨hf3, by simp; omega⟩
      · exact absurd rfl hk
  · intro hp7 hbad3
    rcases hbad3 with ⟨he, ha, hex, hf2, hf3, hf4, hb2, hb3, hb4⟩
    have hb2_le : (d.badPrimeSpec.tau p).b2 ≤ 3 := by have := hv.b2_le; omega
    have hb3_le : (d.badPrimeSpec.tau p).b3 ≤ 3 := by have := hv.b3_le; omega
    have hb4_le : (d.badPrimeSpec.tau p).b4 ≤ 3 := by have := hv.b4_le; omega
    have hmin := (family3_nonlinear_cong ⟨pair, d, d.realizes_self hd⟩ hp hp7
      he ha hex hf2 hf3 hf4 ⟨by omega, hb2_le⟩ ⟨by omega, hb3_le⟩ ⟨by omega, hb4_le⟩).1
    omega

private lemma datum_truncProd_dvd {pair : Rank2Pair} (d : Rank2Datum pair)
    (z : ℤ) (hz : z ≠ 0) :
    (∏ p ∈ d.badPrimes, p ^ truncValNat p (d.M1.natAbs.factorization p) z) ∣ z.natAbs := by
  have hprod_ne : (∏ p ∈ d.badPrimes,
      p ^ truncValNat p (d.M1.natAbs.factorization p) z) ≠ 0 :=
    prod_prime_pow_ne_zero' (datum_badPrimes_prime d) _
  rw [← Nat.factorization_le_iff_dvd hprod_ne (Int.natAbs_ne_zero.mpr hz)]
  intro p
  rw [factorization_prod_prime_pow (datum_badPrimes_prime d)]
  split_ifs
  · rw [truncValNat_of_ne_zero hz]
    exact _root_.min_le_right _ _
  · exact Nat.zero_le _

private lemma datum_A0_eq_prod {pair : Rank2Pair} (d : Rank2Datum pair) :
    d.A0 = ∏ p ∈ d.badPrimes, p ^ truncValNat p (d.M1.natAbs.factorization p) d.v1 := by
  unfold Rank2Datum.A0 BadPrimeSpec.A0
  rw [d.badPrimeSpec_primes]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [d.badPrimeSpec_tau hp]; rfl

private lemma datum_B2_eq_prod {pair : Rank2Pair} (d : Rank2Datum pair) :
    d.B2 = ∏ p ∈ d.badPrimes, p ^ truncValNat p (d.M1.natAbs.factorization p) d.q2 := by
  unfold Rank2Datum.B2 BadPrimeSpec.B2
  rw [d.badPrimeSpec_primes]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [d.badPrimeSpec_tau hp]; rfl

private lemma datum_B3_eq_prod {pair : Rank2Pair} (d : Rank2Datum pair) :
    d.B3 = ∏ p ∈ d.badPrimes, p ^ truncValNat p (d.M1.natAbs.factorization p) d.q3 := by
  unfold Rank2Datum.B3 BadPrimeSpec.B3
  rw [d.badPrimeSpec_primes]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [d.badPrimeSpec_tau hp]; rfl

private lemma datum_B4_eq_prod {pair : Rank2Pair} (d : Rank2Datum pair) :
    d.B4 = ∏ p ∈ d.badPrimes, p ^ truncValNat p (d.M1.natAbs.factorization p) d.q4 := by
  unfold Rank2Datum.B4 BadPrimeSpec.B4
  rw [d.badPrimeSpec_primes]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [d.badPrimeSpec_tau hp]; rfl

private lemma datum_g0_sq_gExt_dvd_reduced {pair : Rank2Pair} (d : Rank2Datum pair)
    (hd : d.IsNondeg) (hq2 : d.q2 ≠ 0) (hq3 : d.q3 ≠ 0) (hq4 : d.q4 ≠ 0) :
    ∃ v1' q2' q3' q4' : ℤ,
      d.v1 = (d.A0 : ℤ) * v1' ∧
      d.q2 = (d.B2 : ℤ) * q2' ∧
      d.q3 = (d.B3 : ℤ) * q3' ∧
      d.q4 = (d.B4 : ℤ) * q4' ∧
      1 ≤ v1' ∧ q2' ≠ 0 ∧ q3' ≠ 0 ∧ q4' ≠ 0 ∧
      d.g0 ^ 2 * d.gExt ∣ v1'.natAbs * (q2' * q3' * q4').natAbs := by
  have hv1_ne : d.v1 ≠ 0 := by have := hd.1; omega
  have hA0_dvd : (d.A0 : ℤ) ∣ d.v1 := by
    rw [Int.natCast_dvd, datum_A0_eq_prod]
    exact datum_truncProd_dvd d d.v1 hv1_ne
  have hB2_dvd : (d.B2 : ℤ) ∣ d.q2 := by
    rw [Int.natCast_dvd, datum_B2_eq_prod]
    exact datum_truncProd_dvd d d.q2 hq2
  have hB3_dvd : (d.B3 : ℤ) ∣ d.q3 := by
    rw [Int.natCast_dvd, datum_B3_eq_prod]
    exact datum_truncProd_dvd d d.q3 hq3
  have hB4_dvd : (d.B4 : ℤ) ∣ d.q4 := by
    rw [Int.natCast_dvd, datum_B4_eq_prod]
    exact datum_truncProd_dvd d d.q4 hq4
  rcases hA0_dvd with ⟨v1', hv1'⟩
  rcases hB2_dvd with ⟨q2', hq2'⟩
  rcases hB3_dvd with ⟨q3', hq3'⟩
  rcases hB4_dvd with ⟨q4', hq4'⟩
  have hv1'_ge : 1 ≤ v1' := by
    have hA0_pos : (0 : ℤ) < (d.A0 : ℤ) := Int.natCast_pos.mpr d.badPrimeSpec.A0_pos
    have hv1_ge : 1 ≤ d.v1 := hd.1
    nlinarith
  have hq2'_ne : q2' ≠ 0 := fun h0 => hq2 (by simp [hq2', h0])
  have hq3'_ne : q3' ≠ 0 := fun h0 => hq3 (by simp [hq3', h0])
  have hq4'_ne : q4' ≠ 0 := fun h0 => hq4 (by simp [hq4', h0])
  refine ⟨v1', q2', q3', q4', hv1', hq2', hq3', hq4', hv1'_ge, hq2'_ne, hq3'_ne, hq4'_ne, ?_⟩
  have hcop_g0_Eext : Nat.Coprime d.g0 d.Eext := by
    rw [datum_Eext_eq_prod]
    exact datum_coprime_g0_prod_bad d hd _
  have hcop_g0_gExt : Nat.Coprime d.g0 d.gExt :=
    hcop_g0_Eext.coprime_dvd_right d.badPrimeSpec.gExt_dvd_Eext
  have hcop_g02_gExt : Nat.Coprime (d.g0 ^ 2) d.gExt := hcop_g0_gExt.pow_left 2
  refine hcop_g02_gExt.mul_dvd_of_dvd_of_dvd ?_ ?_
  · have hg02_dvd : d.g0 ^ 2 ∣ d.v1.natAbs * (d.q2 * d.q3 * d.q4).natAbs :=
      dvd_trans (dvd_mul_right _ _) (datum_g0_sq_Eext_cube_dvd d hd)
    have hprod_eq : d.v1.natAbs * (d.q2 * d.q3 * d.q4).natAbs =
        (d.A0 * d.B2 * d.B3 * d.B4) * (v1'.natAbs * (q2' * q3' * q4').natAbs) := by
      rw [hv1', hq2', hq3', hq4']
      simp only [Int.natAbs_mul, Int.natAbs_natCast]
      ring
    rw [hprod_eq] at hg02_dvd
    have hcA0 : Nat.Coprime d.g0 d.A0 := by
      rw [datum_A0_eq_prod]; exact datum_coprime_g0_prod_bad d hd _
    have hcB2 : Nat.Coprime d.g0 d.B2 := by
      rw [datum_B2_eq_prod]; exact datum_coprime_g0_prod_bad d hd _
    have hcB3 : Nat.Coprime d.g0 d.B3 := by
      rw [datum_B3_eq_prod]; exact datum_coprime_g0_prod_bad d hd _
    have hcB4 : Nat.Coprime d.g0 d.B4 := by
      rw [datum_B4_eq_prod]; exact datum_coprime_g0_prod_bad d hd _
    have hcAB : Nat.Coprime (d.g0 ^ 2) (d.A0 * d.B2 * d.B3 * d.B4) :=
      (((hcA0.mul_right hcB2).mul_right hcB3).mul_right hcB4).pow_left 2
    exact hcAB.dvd_of_dvd_mul_left hg02_dvd
  · have hgExt_ne : d.gExt ≠ 0 := d.badPrimeSpec.gExt_pos.ne'
    have hA0_ne : d.A0 ≠ 0 := d.badPrimeSpec.A0_pos.ne'
    have hB2_ne : d.B2 ≠ 0 := d.badPrimeSpec.B2_pos.ne'
    have hB3_ne : d.B3 ≠ 0 := d.badPrimeSpec.B3_pos.ne'
    have hB4_ne : d.B4 ≠ 0 := d.badPrimeSpec.B4_pos.ne'
    have hv1'_abs : v1'.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (by omega)
    have hq2'_abs : q2'.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hq2'_ne
    have hq3'_abs : q3'.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hq3'_ne
    have hq4'_abs : q4'.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hq4'_ne
    have hq'_abs : (q2' * q3' * q4').natAbs ≠ 0 := by
      rw [Int.natAbs_mul, Int.natAbs_mul]
      exact Nat.mul_ne_zero (Nat.mul_ne_zero hq2'_abs hq3'_abs) hq4'_abs
    have hRHS_ne : v1'.natAbs * (q2' * q3' * q4').natAbs ≠ 0 :=
      Nat.mul_ne_zero hv1'_abs hq'_abs
    rw [← Nat.factorization_le_iff_dvd hgExt_ne hRHS_ne]
    intro p
    rw [datum_gExt_factorization d p]
    split_ifs with hmem
    · have hp_bad : p ∈ d.badPrimes := (Finset.mem_filter.mp hmem).1
      have hlt_ex : (d.localTypeAt p).e < (d.localTypeAt p).extra :=
        (Finset.mem_filter.mp hmem).2
      have hp_pf : p ∈ d.M1.natAbs.primeFactors := (Finset.mem_filter.mp hp_bad).1
      have hp : p.Prime := (Nat.mem_primeFactors.mp hp_pf).1
      have he_pos : 1 ≤ d.M1.natAbs.factorization p := by
        have hsupp : p ∈ d.M1.natAbs.factorization.support := by simpa using hp_pf
        have hne := Finsupp.mem_support_iff.mp hsupp
        omega
      have he_def : (d.localTypeAt p).e = d.M1.natAbs.factorization p := rfl
      have hex_def : (d.localTypeAt p).extra =
          d.g.factorization p - d.M1.natAbs.factorization p := rfl
      have hA0_fac : d.A0.factorization p ≤ d.M1.natAbs.factorization p := by
        rw [datum_A0_eq_prod, factorization_prod_prime_pow (datum_badPrimes_prime d),
          if_pos hp_bad]
        exact truncValNat_le _ _ _
      have hB2_fac : d.B2.factorization p ≤ d.M1.natAbs.factorization p := by
        rw [datum_B2_eq_prod, factorization_prod_prime_pow (datum_badPrimes_prime d),
          if_pos hp_bad]
        exact truncValNat_le _ _ _
      have hB3_fac : d.B3.factorization p ≤ d.M1.natAbs.factorization p := by
        rw [datum_B3_eq_prod, factorization_prod_prime_pow (datum_badPrimes_prime d),
          if_pos hp_bad]
        exact truncValNat_le _ _ _
      have hB4_fac : d.B4.factorization p ≤ d.M1.natAbs.factorization p := by
        rw [datum_B4_eq_prod, factorization_prod_prime_pow (datum_badPrimes_prime d),
          if_pos hp_bad]
        exact truncValNat_le _ _ _
      have hv1_fac : d.v1.natAbs.factorization p =
          d.A0.factorization p + v1'.natAbs.factorization p := by
        have h := congrArg Int.natAbs hv1'
        rw [Int.natAbs_mul, Int.natAbs_natCast] at h
        rw [h, Nat.factorization_mul hA0_ne hv1'_abs, Finsupp.add_apply]
      have hq2_fac : d.q2.natAbs.factorization p =
          d.B2.factorization p + q2'.natAbs.factorization p := by
        have h := congrArg Int.natAbs hq2'
        rw [Int.natAbs_mul, Int.natAbs_natCast] at h
        rw [h, Nat.factorization_mul hB2_ne hq2'_abs, Finsupp.add_apply]
      have hq3_fac : d.q3.natAbs.factorization p =
          d.B3.factorization p + q3'.natAbs.factorization p := by
        have h := congrArg Int.natAbs hq3'
        rw [Int.natAbs_mul, Int.natAbs_natCast] at h
        rw [h, Nat.factorization_mul hB3_ne hq3'_abs, Finsupp.add_apply]
      have hq4_fac : d.q4.natAbs.factorization p =
          d.B4.factorization p + q4'.natAbs.factorization p := by
        have h := congrArg Int.natAbs hq4'
        rw [Int.natAbs_mul, Int.natAbs_natCast] at h
        rw [h, Nat.factorization_mul hB4_ne hq4'_abs, Finsupp.add_apply]
      rw [Int.natAbs_mul, Int.natAbs_mul,
        Nat.factorization_mul hv1'_abs
          (Nat.mul_ne_zero (Nat.mul_ne_zero hq2'_abs hq3'_abs) hq4'_abs),
        Nat.factorization_mul (Nat.mul_ne_zero hq2'_abs hq3'_abs) hq4'_abs,
        Nat.factorization_mul hq2'_abs hq3'_abs]
      simp only [Finsupp.add_apply]
      rcases datum_exists_min_nF d p with ⟨j, hj⟩
      have hgfac := datum_g_factorization d hd p
      have hbound := (datum_padic_gcd_bound d hd hp).1 j
        (by simpa only [padicValNat_eq_factorization_of_prime hp] using hj)
        (by
          simp only [padicValNat_eq_factorization_of_prime hp]
          omega)
      simp only [padicValNat_eq_factorization_of_prime hp] at hbound
      have hqj_le : (d.qF j).natAbs.factorization p ≤
          d.M1.natAbs.factorization p +
            (q2'.natAbs.factorization p + q3'.natAbs.factorization p +
              q4'.natAbs.factorization p) := by
        fin_cases j <;> simp <;> omega
      split_ifs at hbound <;> omega
    · exact Nat.zero_le _

private lemma realizes_primes_eq {pair : Rank2Pair} {d : Rank2Datum pair}
    {g0 : ℕ} {S : BadPrimeSpec} {v1 q2 q3 q4 : ℤ}
    (hreal : d.Realizes g0 S v1 q2 q3 q4) :
    S.primes = (q2 * q3 * q4 - v1 ^ 3).natAbs.primeFactors.filter (fun p : ℕ =>
      ¬ (p.Prime ∧ 2 < p ∧ q2 * q3 * q4 - v1 ^ 3 ≠ 0 ∧
        (q2 * q3 * q4 - v1 ^ 3).natAbs.factorization p = 1 ∧
        ¬ (p : ℤ) ∣ v1 ∧ ¬ (p : ℤ) ∣ q2 ∧ ¬ (p : ℤ) ∣ q3 ∧ ¬ (p : ℤ) ∣ q4)) := by
  have hM1 : d.M1 = q2 * q3 * q4 - v1 ^ 3 := hreal.M1_eq
  rcases hreal with ⟨_, _, hS, hv1, hq2, hq3, hq4⟩
  rw [← hS, d.badPrimeSpec_primes]
  unfold Rank2Datum.badPrimes
  ext p
  simp only [Finset.mem_filter, d.isGood1Prime_iff, hM1, hv1, hq2, hq3, hq4]

private lemma realizes_set_finite_and_ncard_le (v1 q2 q3 q4 : ℤ)
    (hv1 : 1 ≤ v1) (hq : q2 * q3 * q4 ≠ 0) (hM1 : q2 * q3 * q4 - v1 ^ 3 ≠ 0) :
    Set.Finite
      {x : ℕ × BadPrimeSpec |
        ∃ (pair : Rank2Pair) (d : Rank2Datum pair),
          d.Realizes x.1 x.2 v1 q2 q3 q4} ∧
    Set.ncard
      {x : ℕ × BadPrimeSpec |
        ∃ (pair : Rank2Pair) (d : Rank2Datum pair),
          d.Realizes x.1 x.2 v1 q2 q3 q4} ≤
      tau (v1.natAbs * (q2 * q3 * q4).natAbs) ^ 2 *
        tau ((q2 * q3 * q4 - v1 ^ 3).natAbs) ^ 3 := by
  let X : Set (ℕ × BadPrimeSpec) :=
    {x | ∃ (pair : Rank2Pair) (d : Rank2Datum pair),
      d.Realizes x.1 x.2 v1 q2 q3 q4}
  let N : ℕ := v1.natAbs * (q2 * q3 * q4).natAbs
  let M : ℕ := (q2 * q3 * q4 - v1 ^ 3).natAbs
  have hN_ne : N ≠ 0 :=
    _root_.mul_ne_zero (Int.natAbs_ne_zero.mpr (by omega)) (Int.natAbs_ne_zero.mpr hq)
  have hM_ne : M ≠ 0 := Int.natAbs_ne_zero.mpr hM1
  let Φ : ℕ × BadPrimeSpec → ℕ × ℕ × ℕ × ℕ × ℕ := fun x =>
    (x.1,
     x.2.Eext,
     ∏ p ∈ x.2.primes, p ^ (x.2.tau p).f2,
     ∏ p ∈ x.2.primes, p ^ (x.2.tau p).f3,
     ∏ p ∈ x.2.primes, p ^ (x.2.tau p).f4)
  let T : Finset (ℕ × ℕ × ℕ × ℕ × ℕ) :=
    N.divisors ×ˢ N.divisors ×ˢ M.divisors ×ˢ M.divisors ×ˢ M.divisors
  have hmaps : Set.MapsTo Φ X (T : Set (ℕ × ℕ × ℕ × ℕ × ℕ)) := by
    rintro ⟨g0, S⟩ ⟨pair, d, hreal⟩
    rcases hreal with ⟨hnd, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hdvd_full : d.g0 ^ 2 * d.Eext ^ 3 ∣ N := datum_g0_sq_Eext_cube_dvd d hnd
    have hg0_dvd : d.g0 ∣ N :=
      dvd_trans (dvd_trans (dvd_pow_self d.g0 (by decide : 2 ≠ 0)) (dvd_mul_right _ _))
        hdvd_full
    have hEext_dvd : d.badPrimeSpec.Eext ∣ N :=
      dvd_trans (dvd_trans (dvd_pow_self d.Eext (by decide : 3 ≠ 0)) (dvd_mul_left _ _))
        hdvd_full
    have hf_dvd : ∀ (f : LocalType → ℕ),
        (∀ p ∈ d.badPrimeSpec.primes, f (d.badPrimeSpec.tau p) ≤ (d.badPrimeSpec.tau p).e) →
        (∏ p ∈ d.badPrimeSpec.primes, p ^ f (d.badPrimeSpec.tau p)) ∣ M := by
      intro f hf
      have hne := prod_prime_pow_ne_zero'
        (fun p hp => d.badPrimeSpec.prime_of_mem_primes hp)
        (fun p => f (d.badPrimeSpec.tau p))
      rw [← Nat.factorization_le_iff_dvd hne hM_ne]
      intro p
      rw [factorization_prod_prime_pow
        (fun q hq => d.badPrimeSpec.prime_of_mem_primes hq)]
      split_ifs with hp
      · have hle := hf p hp
        have hp_bad : p ∈ d.badPrimes := by rwa [d.badPrimeSpec_primes] at hp
        rw [d.badPrimeSpec_tau hp_bad] at hle ⊢
        exact hle
      · exact Nat.zero_le _
    have hf2 : (∏ p ∈ d.badPrimeSpec.primes, p ^ (d.badPrimeSpec.tau p).f2) ∣ M :=
      hf_dvd LocalType.f2 (fun p hp => (d.badPrimeSpec.isCandidate_tau hp).f2_le)
    have hf3 : (∏ p ∈ d.badPrimeSpec.primes, p ^ (d.badPrimeSpec.tau p).f3) ∣ M :=
      hf_dvd LocalType.f3 (fun p hp => (d.badPrimeSpec.isCandidate_tau hp).f3_le)
    have hf4 : (∏ p ∈ d.badPrimeSpec.primes, p ^ (d.badPrimeSpec.tau p).f4) ∣ M :=
      hf_dvd LocalType.f4 (fun p hp => (d.badPrimeSpec.isCandidate_tau hp).f4_le)
    change Φ (d.g0, d.badPrimeSpec) ∈ T
    simp only [Φ, T, Finset.mem_product, Nat.mem_divisors]
    exact ⟨⟨hg0_dvd, hN_ne⟩, ⟨hEext_dvd, hN_ne⟩, ⟨hf2, hM_ne⟩, ⟨hf3, hM_ne⟩, ⟨hf4, hM_ne⟩⟩
  have hinj : Set.InjOn Φ X := by
    rintro ⟨g1, S1⟩ ⟨pair1, d1, hr1⟩ ⟨g2, S2⟩ ⟨pair2, d2, hr2⟩ hΦ
    simp only [Φ, Prod.mk.injEq] at hΦ
    rcases hΦ with ⟨hg, hE, hf2, hf3, hf4⟩
    have hP1 : S1.primes = S2.primes :=
      (realizes_primes_eq hr1).trans (realizes_primes_eq hr2).symm
    refine Prod.ext hg (BadPrimeSpec.ext_primes hP1 fun p hp1 => ?_)
    dsimp only at hp1
    have hp2 : p ∈ S2.primes := hP1 ▸ hp1
    have hex_eq : (S1.tau p).extra = (S2.tau p).extra := by
      have h1 := factorization_prod_prime_pow
        (fun q hq => S1.prime_of_mem_primes hq) (fun q => (S1.tau q).extra) p
      have h2 := factorization_prod_prime_pow
        (fun q hq => S2.prime_of_mem_primes hq) (fun q => (S2.tau q).extra) p
      change S1.Eext.factorization p = _ at h1
      change S2.Eext.factorization p = _ at h2
      rw [if_pos hp1] at h1
      rw [if_pos hp2] at h2
      rw [← h1, ← h2, hE]
    have hf2_eq : (S1.tau p).f2 = (S2.tau p).f2 := by
      have h1 := factorization_prod_prime_pow
        (fun q hq => S1.prime_of_mem_primes hq) (fun q => (S1.tau q).f2) p
      have h2 := factorization_prod_prime_pow
        (fun q hq => S2.prime_of_mem_primes hq) (fun q => (S2.tau q).f2) p
      rw [if_pos hp1] at h1
      rw [if_pos hp2] at h2
      rw [← h1, ← h2, hf2]
    have hf3_eq : (S1.tau p).f3 = (S2.tau p).f3 := by
      have h1 := factorization_prod_prime_pow
        (fun q hq => S1.prime_of_mem_primes hq) (fun q => (S1.tau q).f3) p
      have h2 := factorization_prod_prime_pow
        (fun q hq => S2.prime_of_mem_primes hq) (fun q => (S2.tau q).f3) p
      rw [if_pos hp1] at h1
      rw [if_pos hp2] at h2
      rw [← h1, ← h2, hf3]
    have hf4_eq : (S1.tau p).f4 = (S2.tau p).f4 := by
      have h1 := factorization_prod_prime_pow
        (fun q hq => S1.prime_of_mem_primes hq) (fun q => (S1.tau q).f4) p
      have h2 := factorization_prod_prime_pow
        (fun q hq => S2.prime_of_mem_primes hq) (fun q => (S2.tau q).f4) p
      rw [if_pos hp1] at h1
      rw [if_pos hp2] at h2
      rw [← h1, ← h2, hf4]
    have hM1_1 : d1.M1 = q2 * q3 * q4 - v1 ^ 3 := hr1.M1_eq
    have hM1_2 : d2.M1 = q2 * q3 * q4 - v1 ^ 3 := hr2.M1_eq
    rcases hr1 with ⟨_, _, hS1, hv1_1, hq2_1, hq3_1, hq4_1⟩
    rcases hr2 with ⟨_, _, hS2, hv1_2, hq2_2, hq3_2, hq4_2⟩
    dsimp only at hS1 hS2
    have hp1' : p ∈ d1.badPrimes := by rw [← hS1, d1.badPrimeSpec_primes] at hp1; exact hp1
    have hp2' : p ∈ d2.badPrimes := by rw [← hS2, d2.badPrimeSpec_primes] at hp2; exact hp2
    have htau1 : S1.tau p = d1.localTypeAt p := by rw [← hS1, d1.badPrimeSpec_tau hp1']
    have htau2 : S2.tau p = d2.localTypeAt p := by rw [← hS2, d2.badPrimeSpec_tau hp2']
    apply LocalType.ext
    · rw [htau1, htau2]; simp only [Rank2Datum.localTypeAt, hM1_1, hM1_2]
    · rw [htau1, htau2]; simp only [Rank2Datum.localTypeAt, hM1_1, hM1_2, hv1_1, hv1_2]
    · rw [htau1, htau2]; simp only [Rank2Datum.localTypeAt, hM1_1, hM1_2, hq2_1, hq2_2]
    · rw [htau1, htau2]; simp only [Rank2Datum.localTypeAt, hM1_1, hM1_2, hq3_1, hq3_2]
    · rw [htau1, htau2]; simp only [Rank2Datum.localTypeAt, hM1_1, hM1_2, hq4_1, hq4_2]
    · exact hf2_eq
    · exact hf3_eq
    · exact hf4_eq
    · exact hex_eq
  have himg_sub : Φ '' X ⊆ (T : Set (ℕ × ℕ × ℕ × ℕ × ℕ)) := hmaps.image_subset
  have hX_fin : X.Finite := (T.finite_toSet.subset himg_sub).of_finite_image hinj
  have hcard : X.ncard ≤ tau N ^ 2 * tau M ^ 3 := by
    calc X.ncard
        = (Φ '' X).ncard := hinj.ncard_image.symm
      _ ≤ (T : Set (ℕ × ℕ × ℕ × ℕ × ℕ)).ncard := Set.ncard_le_ncard himg_sub T.finite_toSet
      _ = T.card := Set.ncard_coe_finset T
      _ = tau N ^ 2 * tau M ^ 3 := by
          simp only [T, Finset.card_product, tau]
          ring
  exact ⟨hX_fin, hcard⟩

theorem datum_divisibilities_and_mult :
    (∀ (B : ℝ), 2 ≤ B →
      ∀ {pair : Rank2Pair} (d : Rank2Datum pair),
        B ^ 4 ≤ (pair.D : ℝ) → (pair.D : ℝ) < 2 * B ^ 4 → d.IsNondeg →
        IsAdmissibleSpec d.badPrimeSpec ∧
        (d.Mbad : ℝ) < 16 * B ^ 3 ∧
        d.D0 = d.g0 * d.Eext ∧
        (d.D0 : ℝ) < 2 * B ^ 2 ∧
        Nat.Coprime d.g0 d.Mbad ∧
        Nat.Coprime d.g0 d.Eext ∧
        Nat.Coprime d.g0 d.gExt ∧
        d.g0 ^ 2 * d.Eext ^ 3 ∣ d.v1.natAbs * (d.q2 * d.q3 * d.q4).natAbs ∧
        d.D0 ^ 2 ∣ d.v1.natAbs * (d.q2 * d.q3 * d.q4).natAbs ∧
        (∃ v1' q2' q3' q4' : ℤ,
          d.v1 = (d.A0 : ℤ) * v1' ∧
          d.q2 = (d.B2 : ℤ) * q2' ∧
          d.q3 = (d.B3 : ℤ) * q3' ∧
          d.q4 = (d.B4 : ℤ) * q4' ∧
          1 ≤ v1' ∧ q2' ≠ 0 ∧ q3' ≠ 0 ∧ q4' ≠ 0 ∧
          d.g0 ^ 2 * d.gExt ∣ v1'.natAbs * (q2' * q3' * q4').natAbs)) ∧
    (∀ (v1 q2 q3 q4 : ℤ),
      1 ≤ v1 → q2 * q3 * q4 ≠ 0 → q2 * q3 * q4 - v1 ^ 3 ≠ 0 →
      Set.Finite
        {x : ℕ × BadPrimeSpec |
          ∃ (pair : Rank2Pair) (d : Rank2Datum pair),
            d.Realizes x.1 x.2 v1 q2 q3 q4} ∧
      Set.ncard
        {x : ℕ × BadPrimeSpec |
          ∃ (pair : Rank2Pair) (d : Rank2Datum pair),
            d.Realizes x.1 x.2 v1 q2 q3 q4} ≤
        tau (v1.natAbs * (q2 * q3 * q4).natAbs) ^ 2 *
          tau ((q2 * q3 * q4 - v1 ^ 3).natAbs) ^ 3) ∧
    (∀ (η : ℝ), 0 < η →
      ∃ C : ℝ, 0 < C ∧
        ∀ (B : ℝ), 2 ≤ B →
          ∀ (v1 q2 q3 q4 : ℤ),
            1 ≤ v1 → q2 * q3 * q4 ≠ 0 → q2 * q3 * q4 - v1 ^ 3 ≠ 0 →
            ((v1.natAbs * (q2 * q3 * q4).natAbs : ℕ) : ℝ) < 256 * B ^ 4 →
            ((q2 * q3 * q4 - v1 ^ 3).natAbs : ℝ) < 32 * B ^ 3 →
            (Set.ncard
              {x : ℕ × BadPrimeSpec |
                ∃ (pair : Rank2Pair) (d : Rank2Datum pair),
                  d.Realizes x.1 x.2 v1 q2 q3 q4} : ℝ) ≤
              C * B ^ η) := by
  refine ⟨?_, ?_, ?_⟩
  · intro B hB pair d hD_lo hD_hi hd
    have hbounds := datum_M1_and_n2_bounds hB d hD_hi
    have hMbad_le : d.Mbad ≤ d.M1.natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hd.2.1) (datum_Mbad_dvd_M1 d hd)
    have hMbad_lt : (d.Mbad : ℝ) < 16 * B ^ 3 :=
      lt_of_le_of_lt (Nat.cast_le.mpr hMbad_le) hbounds.1
    have hD0_dvd_n2 : d.D0 ∣ d.n2.natAbs :=
      dvd_trans (datum_D0_dvd_g d hd) (Nat.gcd_dvd_left _ _)
    have hD0_le : d.D0 ≤ d.n2.natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr (datum_n_ne_zero d hd).1) hD0_dvd_n2
    have hD0_lt : (d.D0 : ℝ) < 2 * B ^ 2 :=
      lt_of_le_of_lt (Nat.cast_le.mpr hD0_le) hbounds.2
    have hcop_g0_M1 : Nat.Coprime d.g0 d.M1.natAbs :=
      (bad_data_valid_and_local_factor d hd).2.2.2.1
    have hcop_g0_Mbad : Nat.Coprime d.g0 d.Mbad :=
      hcop_g0_M1.coprime_dvd_right (datum_Mbad_dvd_M1 d hd)
    have hcop_g0_Eext : Nat.Coprime d.g0 d.Eext := by
      rw [datum_Eext_eq_prod]
      exact datum_coprime_g0_prod_bad d hd _
    have hcop_g0_gExt : Nat.Coprime d.g0 d.gExt :=
      hcop_g0_Eext.coprime_dvd_right d.badPrimeSpec.gExt_dvd_Eext
    have hdvd2 : d.g0 ^ 2 * d.Eext ^ 3 ∣ d.v1.natAbs * (d.q2 * d.q3 * d.q4).natAbs :=
      datum_g0_sq_Eext_cube_dvd d hd
    have hD0_sq_dvd : d.D0 ^ 2 ∣ d.v1.natAbs * (d.q2 * d.q3 * d.q4).natAbs := by
      refine dvd_trans ?_ hdvd2
      show (d.g0 * d.Eext) ^ 2 ∣ d.g0 ^ 2 * d.Eext ^ 3
      exact ⟨d.Eext, by ring⟩
    have hdyad := (datum_dyadic_norm_ineq d hB hd hD_lo hD_hi rfl).1.2.2.2.1
    have hq2_ne : d.q2 ≠ 0 := by
      have h0 := (hdyad 0).1
      change 2 ^ d.toBoxR2.mQ2' ≤ d.q2.natAbs at h0
      have hpos : 0 < 2 ^ d.toBoxR2.mQ2' := _root_.pow_pos (by decide) _
      exact Int.natAbs_ne_zero.mp (by omega)
    have hq3_ne : d.q3 ≠ 0 := by
      have h1 := (hdyad 1).1
      change 2 ^ d.toBoxR2.mQ3' ≤ d.q3.natAbs at h1
      have hpos : 0 < 2 ^ d.toBoxR2.mQ3' := _root_.pow_pos (by decide) _
      exact Int.natAbs_ne_zero.mp (by omega)
    have hq4_ne : d.q4 ≠ 0 := by
      have h2 := (hdyad 2).1
      change 2 ^ d.toBoxR2.mQ4' ≤ d.q4.natAbs at h2
      have hpos : 0 < 2 ^ d.toBoxR2.mQ4' := _root_.pow_pos (by decide) _
      exact Int.natAbs_ne_zero.mp (by omega)
    exact ⟨datum_isAdmissibleSpec d hd, hMbad_lt, rfl, hD0_lt,
      hcop_g0_Mbad, hcop_g0_Eext, hcop_g0_gExt, hdvd2, hD0_sq_dvd,
      datum_g0_sq_gExt_dvd_reduced d hd hq2_ne hq3_ne hq4_ne⟩
  · exact realizes_set_finite_and_ncard_le
  · intro η hη
    have hε : 0 < η / 17 := by linarith
    rcases tau_le_const_mul_rpow (η / 17) hε with ⟨C0, hC0_pos, hC0⟩
    let C : ℝ := C0 ^ 5 * (256 : ℝ) ^ (2 * (η / 17)) * (32 : ℝ) ^ (3 * (η / 17))
    refine ⟨C, by positivity, ?_⟩
    intro B hB v1 q2 q3 q4 hv1 hq hM1 hN_lt hM_lt
    have hB_pos : 0 < B := by linarith
    let N : ℕ := v1.natAbs * (q2 * q3 * q4).natAbs
    let M : ℕ := (q2 * q3 * q4 - v1 ^ 3).natAbs
    have hN_pos : 1 ≤ N :=
      Nat.one_le_iff_ne_zero.mpr
        (_root_.mul_ne_zero (Int.natAbs_ne_zero.mpr (by omega)) (Int.natAbs_ne_zero.mpr hq))
    have hM_pos : 1 ≤ M :=
      Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hM1)
    have hcard_nat := (realizes_set_finite_and_ncard_le v1 q2 q3 q4 hv1 hq hM1).2
    have hcard_r : (Set.ncard
        {x : ℕ × BadPrimeSpec |
          ∃ (pair : Rank2Pair) (d : Rank2Datum pair),
            d.Realizes x.1 x.2 v1 q2 q3 q4} : ℝ) ≤
        (tau N : ℝ) ^ 2 * (tau M : ℝ) ^ 3 := by
      have := Nat.cast_le (α := ℝ).mpr hcard_nat
      push_cast at this
      exact this
    have htauN : (tau N : ℝ) ≤ C0 * (256 : ℝ) ^ (η / 17) * B ^ (4 * (η / 17)) := by
      calc (tau N : ℝ)
          ≤ C0 * (N : ℝ) ^ (η / 17) := hC0 N hN_pos
        _ ≤ C0 * (256 * B ^ 4) ^ (η / 17) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (Nat.cast_nonneg N) hN_lt.le hε.le) hC0_pos.le
        _ = C0 * ((256 : ℝ) ^ (η / 17) * (B ^ (4 : ℕ)) ^ (η / 17)) := by
            rw [Real.mul_rpow (by norm_num) (by positivity)]
        _ = C0 * (256 : ℝ) ^ (η / 17) * B ^ (4 * (η / 17)) := by
            rw [← Real.rpow_natCast B 4, ← Real.rpow_mul hB_pos.le, mul_assoc]
            norm_num
    have htauM : (tau M : ℝ) ≤ C0 * (32 : ℝ) ^ (η / 17) * B ^ (3 * (η / 17)) := by
      calc (tau M : ℝ)
          ≤ C0 * (M : ℝ) ^ (η / 17) := hC0 M hM_pos
        _ ≤ C0 * (32 * B ^ 3) ^ (η / 17) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (Nat.cast_nonneg M) hM_lt.le hε.le) hC0_pos.le
        _ = C0 * ((32 : ℝ) ^ (η / 17) * (B ^ (3 : ℕ)) ^ (η / 17)) := by
            rw [Real.mul_rpow (by norm_num) (by positivity)]
        _ = C0 * (32 : ℝ) ^ (η / 17) * B ^ (3 * (η / 17)) := by
            rw [← Real.rpow_natCast B 3, ← Real.rpow_mul hB_pos.le, mul_assoc]
            norm_num
    have htauN2 : (tau N : ℝ) ^ 2 ≤
        (C0 * (256 : ℝ) ^ (η / 17) * B ^ (4 * (η / 17))) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) htauN 2
    have htauM3 : (tau M : ℝ) ^ 3 ≤
        (C0 * (32 : ℝ) ^ (η / 17) * B ^ (3 * (η / 17))) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) htauM 3
    have hprod_le : (tau N : ℝ) ^ 2 * (tau M : ℝ) ^ 3 ≤
        (C0 * (256 : ℝ) ^ (η / 17) * B ^ (4 * (η / 17))) ^ 2 *
          (C0 * (32 : ℝ) ^ (η / 17) * B ^ (3 * (η / 17))) ^ 3 :=
      mul_le_mul htauN2 htauM3 (by positivity) (by positivity)
    have h256 : ((256 : ℝ) ^ (η / 17)) ^ (2 : ℕ) = (256 : ℝ) ^ (2 * (η / 17)) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]; ring_nf
    have h32 : ((32 : ℝ) ^ (η / 17)) ^ (3 : ℕ) = (32 : ℝ) ^ (3 * (η / 17)) := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by norm_num)]; ring_nf
    have hB_exp : (B ^ (4 * (η / 17))) ^ (2 : ℕ) * (B ^ (3 * (η / 17))) ^ (3 : ℕ) =
        B ^ η := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hB_pos.le,
          ← Real.rpow_natCast _ 3, ← Real.rpow_mul hB_pos.le,
          ← Real.rpow_add hB_pos]
      congr 1
      ring
    have heq :
        (C0 * (256 : ℝ) ^ (η / 17) * B ^ (4 * (η / 17))) ^ 2 *
          (C0 * (32 : ℝ) ^ (η / 17) * B ^ (3 * (η / 17))) ^ 3 = C * B ^ η := by
      calc (C0 * (256 : ℝ) ^ (η / 17) * B ^ (4 * (η / 17))) ^ 2 *
            (C0 * (32 : ℝ) ^ (η / 17) * B ^ (3 * (η / 17))) ^ 3
          = C0 ^ 5 * ((256 : ℝ) ^ (η / 17)) ^ (2 : ℕ) * ((32 : ℝ) ^ (η / 17)) ^ (3 : ℕ) *
              ((B ^ (4 * (η / 17))) ^ (2 : ℕ) * (B ^ (3 * (η / 17))) ^ (3 : ℕ)) := by ring
        _ = C * B ^ η := by rw [h256, h32, hB_exp]
    linarith

end Cl3SecondMoment
end
