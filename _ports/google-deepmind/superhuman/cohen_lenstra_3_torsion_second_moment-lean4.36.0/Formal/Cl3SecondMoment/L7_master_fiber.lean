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
import Formal.Cl3SecondMoment.D_lattice_geom
import Formal.Cl3SecondMoment.D_rank2_pair
import Formal.Cl3SecondMoment.D_rank2_datum
import Formal.Cl3SecondMoment.D_local_type
import Formal.Cl3SecondMoment.D_bad_data
import Formal.Cl3SecondMoment.D_refined_lattice
import Formal.Cl3SecondMoment.D_box_saving
import Formal.Cl3SecondMoment.D_parallelepiped_Kn
import Formal.Cl3SecondMoment.D_regimes
import Formal.Cl3SecondMoment.L2_2
import Formal.Cl3SecondMoment.P5_9
import Formal.Cl3SecondMoment.L6_2
import Formal.Cl3SecondMoment.L6_4c
import Formal.Cl3SecondMoment.L6_norm_ineq
import Formal.Cl3SecondMoment.D_P12
import Formal.Cl3SecondMoment.D_cl_torsion
import Formal.Cl3SecondMoment.D_fourth_ideal
import Formal.Cl3SecondMoment.D_ideal_prim_conj
import Formal.Cl3SecondMoment.D_imag_quad
import Formal.Cl3SecondMoment.D_minkowski_red_ideal
import Formal.Cl3SecondMoment.D_neg_fund_disc

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

/-!
### Section 1: Norm and fundamental quadratic equations for a rank-2 datum
-/

private def imagQuadBasis (D : ℕ) [Fact (IsNegFundDisc D)] :
    Module.Basis (Fin 2) ℚ (ImagQuadField D) :=
  Module.Basis.ofEquivFun
    { toFun := fun z => ![z.re, z.im]
      invFun := fun v => ⟨v 0, v 1⟩
      left_inv := fun z => by ext <;> rfl
      right_inv := fun v => by
        ext i
        fin_cases i <;> rfl
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp
      map_smul' := fun c x => by
        ext i
        fin_cases i <;> simp }

private lemma imagQuadBasis_zero (D : ℕ) [Fact (IsNegFundDisc D)] :
    imagQuadBasis D 0 = (⟨1, 0⟩ : ImagQuadField D) := by
  apply (imagQuadBasis D).repr.injective
  ext i
  fin_cases i <;> simp [imagQuadBasis]

private lemma imagQuadBasis_one (D : ℕ) [Fact (IsNegFundDisc D)] :
    imagQuadBasis D 1 = (⟨0, 1⟩ : ImagQuadField D) := by
  apply (imagQuadBasis D).repr.injective
  ext i
  fin_cases i <;> simp [imagQuadBasis]

private lemma algebra_norm_imagQuad (D : ℕ) [Fact (IsNegFundDisc D)] (z : ImagQuadField D) :
    Algebra.norm ℚ z = ImagQuadField.quadNorm z := by
  rw [Algebra.norm_eq_matrix_det (imagQuadBasis D), Matrix.det_fin_two]
  have h00 : Algebra.leftMulMatrix (imagQuadBasis D) z 0 0 = z.re := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, imagQuadBasis_zero]
    simp [imagQuadBasis]
  have h10 : Algebra.leftMulMatrix (imagQuadBasis D) z 1 0 = z.im := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, imagQuadBasis_zero]
    simp [imagQuadBasis]
  have h01 : Algebra.leftMulMatrix (imagQuadBasis D) z 0 1 = -(D : ℚ) * z.im := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, imagQuadBasis_one]
    simp [imagQuadBasis]
  have h11 : Algebra.leftMulMatrix (imagQuadBasis D) z 1 1 = z.re := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, imagQuadBasis_one]
    simp [imagQuadBasis]
  rw [h00, h10, h01, h11, ImagQuadField.quadNorm]
  ring

private lemma idealNorm_mul {D : ℕ} [Fact (IsNegFundDisc D)]
    (a b : Ideal (NumberField.RingOfIntegers (ImagQuadField D))) :
    idealNorm (a * b) = idealNorm a * idealNorm b :=
  map_mul Ideal.absNorm a b

private lemma idealNorm_pow {D : ℕ} [Fact (IsNegFundDisc D)]
    (a : Ideal (NumberField.RingOfIntegers (ImagQuadField D))) (n : ℕ) :
    idealNorm (a ^ n) = idealNorm a ^ n :=
  map_pow Ideal.absNorm a n

private lemma idealNorm_conjIdeal {D : ℕ} [Fact (IsNegFundDisc D)]
    (a : Ideal (NumberField.RingOfIntegers (ImagQuadField D))) :
    idealNorm (conjIdeal a) = idealNorm a := by
  unfold idealNorm conjIdeal
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply]
  exact (Nat.card_congr
    (Ideal.quotientEquiv a (Ideal.map (conjAut D).toRingHom a) (conjAut D) rfl).toEquiv).symm

private lemma quadNorm_coe_eq_idealNorm_span {D : ℕ} [Fact (IsNegFundDisc D)]
    (x : NumberField.RingOfIntegers (ImagQuadField D)) :
    ImagQuadField.quadNorm (x : ImagQuadField D) = (idealNorm (Ideal.span {x}) : ℚ) := by
  have hnorm_eq : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : ImagQuadField D) := by
    have h : algebraMap ℤ ℚ (Algebra.norm ℤ x) =
        Algebra.norm ℚ
          (algebraMap (NumberField.RingOfIntegers (ImagQuadField D)) (ImagQuadField D) x) :=
      (Algebra.norm_localization ℤ (nonZeroDivisors ℤ) x).symm
    rw [eq_intCast] at h
    exact h
  have hquad : ImagQuadField.quadNorm (x : ImagQuadField D) = ((Algebra.norm ℤ x : ℤ) : ℚ) := by
    rw [hnorm_eq, algebra_norm_imagQuad]
  have hnonneg_q : (0 : ℚ) ≤ ImagQuadField.quadNorm (x : ImagQuadField D) := by
    unfold ImagQuadField.quadNorm
    positivity
  have hnonneg : (0 : ℤ) ≤ Algebra.norm ℤ x := by
    have : (0 : ℚ) ≤ ((Algebra.norm ℤ x : ℤ) : ℚ) := hquad ▸ hnonneg_q
    exact_mod_cast this
  unfold idealNorm
  rw [Ideal.absNorm_span_singleton, hquad]
  calc ((Algebra.norm ℤ x : ℤ) : ℚ)
      = (((Algebra.norm ℤ x).natAbs : ℤ) : ℚ) := by rw [Int.natAbs_of_nonneg hnonneg]
    _ = ((Algebra.norm ℤ x).natAbs : ℚ) := Int.cast_natCast _

private lemma imagQuad_natCast (D n : ℕ) :
    (n : ImagQuadField D) = ⟨(n : ℚ), 0⟩ := by
  induction n with
  | zero => ext <;> simp
  | succ n ih =>
    rw [Nat.cast_succ, Nat.cast_succ, ih]
    ext <;> simp <;> rfl

private lemma imagQuad_mul_conj {D : ℕ} (z : ImagQuadField D) :
    z * z.conj = ⟨z.quadNorm, 0⟩ := by
  ext
  · simp [ImagQuadField.conj, ImagQuadField.quadNorm]
    ring
  · simp [ImagQuadField.conj]
    ring

private lemma imagQuad_conj_mul {D : ℕ} (z w : ImagQuadField D) :
    (z * w).conj = z.conj * w.conj :=
  map_mul (ImagQuadField.conjRingEquiv D) z w

private lemma imagQuad_conj_pow {D : ℕ} (z : ImagQuadField D) (n : ℕ) :
    (z ^ n).conj = z.conj ^ n :=
  map_pow (ImagQuadField.conjRingEquiv D) z n

private lemma imagQuad_conj_natCast {D : ℕ} (n : ℕ) :
    (n : ImagQuadField D).conj = (n : ImagQuadField D) :=
  map_natCast (ImagQuadField.conjRingEquiv D) n

private lemma imagQuad_inv_eq {D : ℕ} (b : ImagQuadField D) :
    b⁻¹ = ⟨b.re / b.quadNorm, -b.im / b.quadNorm⟩ := by
  ext <;>
    (simp [Inv.inv, QuadraticAlgebra.norm, ImagQuadField.quadNorm, div_eq_inv_mul, sq]
     left
     congr 1
     ring)

private lemma imagQuad_mul_div_cancel {D : ℕ} [hD : Fact (IsNegFundDisc D)]
    (a b : ImagQuadField D) (hb : b ≠ 0) : b * (a / b) = a := by
  change b * (a * b⁻¹) = a
  have hDpos : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr hD.out.1
  have hne : b.quadNorm ≠ 0 := by
    intro h0
    apply hb
    unfold ImagQuadField.quadNorm at h0
    have hre : b.re = 0 := by nlinarith [sq_nonneg b.re, sq_nonneg b.im]
    have him2 : (D : ℚ) * b.im ^ 2 = 0 := by rw [hre] at h0; linarith
    have him : b.im = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp him2).resolve_left hDpos.ne')
    ext <;> simp [hre, him]
  have hinv : b * b⁻¹ = 1 := by
    rw [imagQuad_inv_eq]
    ext
    · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one]
      field_simp [hne]
      unfold ImagQuadField.quadNorm
      ring
    · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one]
      field_simp [hne]
      ring
  calc b * (a * b⁻¹) = a * (b * b⁻¹) := by ring
    _ = a * 1 := by rw [hinv]
    _ = a := mul_one a

private lemma quad_eq_of_syzygy {D : ℕ} [Fact (IsNegFundDisc D)]
    (β1 αj αk αl γj γk γl : ImagQuadField D)
    (yj yk yl : ℕ) (hyj : yj ≠ 0) (hyk : yk ≠ 0) (hyl : yl ≠ 0)
    (u1 v1 wj wk wl qj qk ql rj rk rl nj nk nl : ℤ)
    (hβ1 : β1 = ImagQuadField.mkHalf D (u1 : ℚ) (v1 : ℚ))
    (hαj : αj = ImagQuadField.mkHalf D (wj : ℚ) (qj : ℚ))
    (hαk : αk = ImagQuadField.mkHalf D (wk : ℚ) (qk : ℚ))
    (hαl : αl = ImagQuadField.mkHalf D (wl : ℚ) (ql : ℚ))
    (hγj : γj = ImagQuadField.mkHalf D (rj : ℚ) (nj : ℚ))
    (hγk : γk = ImagQuadField.mkHalf D (rk : ℚ) (nk : ℚ))
    (hγl : γl = ImagQuadField.mkHalf D (rl : ℚ) (nl : ℚ))
    (hγj_def : γj = β1 * αj.conj / (yj : ImagQuadField D))
    (hγk_def : γk = β1 * αk.conj / (yk : ImagQuadField D))
    (hγl_def : γl = β1 * αl.conj / (yl : ImagQuadField D))
    (hNβ1 : β1 * β1.conj = (yj : ImagQuadField D) * (yk : ImagQuadField D) * (yl : ImagQuadField D))
    (hNαj : αj * αj.conj = (yj : ImagQuadField D) ^ 3)
    (hsyz : αj * αk * αl = β1 ^ 3) :
    (qj : ℝ) * (nk : ℝ) * (nl : ℝ) - (v1 : ℝ) * (nj : ℝ) ^ 2 =
      (yj : ℝ) * ((qj * qk * ql - v1 ^ 3 : ℤ) : ℝ) := by
  have hyjK : (yj : ImagQuadField D) ≠ 0 := Nat.cast_ne_zero.mpr hyj
  have hykK : (yk : ImagQuadField D) ≠ 0 := Nat.cast_ne_zero.mpr hyk
  have hylK : (yl : ImagQuadField D) ≠ 0 := Nat.cast_ne_zero.mpr hyl
  have hαj_conj_ne : αj.conj ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hNαj
    exact pow_ne_zero 3 hyjK hNαj.symm
  have hγj_mul : (yj : ImagQuadField D) * γj = β1 * αj.conj := by
    rw [hγj_def]; exact imagQuad_mul_div_cancel _ _ hyjK
  have hγk_mul : (yk : ImagQuadField D) * γk = β1 * αk.conj := by
    rw [hγk_def]; exact imagQuad_mul_div_cancel _ _ hykK
  have hγl_mul : (yl : ImagQuadField D) * γl = β1 * αl.conj := by
    rw [hγl_def]; exact imagQuad_mul_div_cancel _ _ hylK
  have hαγ : αj * γj = (yj : ImagQuadField D) ^ 2 * β1 := by
    apply mul_left_cancel₀ hyjK
    calc (yj : ImagQuadField D) * (αj * γj)
        = αj * ((yj : ImagQuadField D) * γj) := by ring
      _ = αj * (β1 * αj.conj) := by rw [hγj_mul]
      _ = β1 * (αj * αj.conj) := by ring
      _ = β1 * (yj : ImagQuadField D) ^ 3 := by rw [hNαj]
      _ = (yj : ImagQuadField D) * ((yj : ImagQuadField D) ^ 2 * β1) := by ring
  have hcross : (yj : ImagQuadField D) * (β1 * (αk * αl).conj) =
      (yk : ImagQuadField D) * (yl : ImagQuadField D) * (β1.conj * γj.conj) := by
    apply mul_left_cancel₀ hαj_conj_ne
    have hsyz_conj : αj.conj * (αk * αl).conj = β1.conj ^ 3 := by
      rw [← imagQuad_conj_mul, ← mul_assoc, hsyz, imagQuad_conj_pow]
    have hαγ_conj : αj.conj * γj.conj = (yj : ImagQuadField D) ^ 2 * β1.conj := by
      rw [← imagQuad_conj_mul, hαγ, imagQuad_conj_mul, imagQuad_conj_pow, imagQuad_conj_natCast]
    calc αj.conj * ((yj : ImagQuadField D) * (β1 * (αk * αl).conj))
        = (yj : ImagQuadField D) * β1 * (αj.conj * (αk * αl).conj) := by ring
      _ = (yj : ImagQuadField D) * β1 * β1.conj ^ 3 := by rw [hsyz_conj]
      _ = (yj : ImagQuadField D) * (β1 * β1.conj) * β1.conj ^ 2 := by ring
      _ = (yj : ImagQuadField D) * ((yj : ImagQuadField D) * (yk : ImagQuadField D) *
            (yl : ImagQuadField D)) * β1.conj ^ 2 := by rw [hNβ1]
      _ = (yk : ImagQuadField D) * (yl : ImagQuadField D) * β1.conj *
            ((yj : ImagQuadField D) ^ 2 * β1.conj) := by ring
      _ = (yk : ImagQuadField D) * (yl : ImagQuadField D) * β1.conj *
            (αj.conj * γj.conj) := by rw [hαγ_conj]
      _ = αj.conj * ((yk : ImagQuadField D) * (yl : ImagQuadField D) *
            (β1.conj * γj.conj)) := by ring
  have e1 : (u1 : ℚ) ^ 2 + (D : ℚ) * (v1 : ℚ) ^ 2 =
      4 * (yj : ℚ) * (yk : ℚ) * (yl : ℚ) := by
    have hre := congrArg QuadraticAlgebra.re hNβ1
    simp only [hβ1, ImagQuadField.mkHalf, ImagQuadField.conj, imagQuad_natCast] at hre
    norm_num at hre
    linarith
  have e2 : 2 * (yj : ℚ) * (nj : ℚ) = (v1 : ℚ) * (wj : ℚ) - (u1 : ℚ) * (qj : ℚ) := by
    have him := congrArg QuadraticAlgebra.im hγj_mul
    simp only [hβ1, hαj, hγj, ImagQuadField.mkHalf, ImagQuadField.conj, imagQuad_natCast] at him
    norm_num at him
    linarith
  have e3 : 2 * (yk : ℚ) * (nk : ℚ) = (v1 : ℚ) * (wk : ℚ) - (u1 : ℚ) * (qk : ℚ) := by
    have him := congrArg QuadraticAlgebra.im hγk_mul
    simp only [hβ1, hαk, hγk, ImagQuadField.mkHalf, ImagQuadField.conj, imagQuad_natCast] at him
    norm_num at him
    linarith
  have e4 : 2 * (yl : ℚ) * (nl : ℚ) = (v1 : ℚ) * (wl : ℚ) - (u1 : ℚ) * (ql : ℚ) := by
    have him := congrArg QuadraticAlgebra.im hγl_mul
    simp only [hβ1, hαl, hγl, ImagQuadField.mkHalf, ImagQuadField.conj, imagQuad_natCast] at him
    norm_num at him
    linarith
  have e5 : (wj : ℚ) * (nj : ℚ) + (qj : ℚ) * (rj : ℚ) = 2 * (yj : ℚ) ^ 2 * (v1 : ℚ) := by
    have him := congrArg QuadraticAlgebra.im hαγ
    simp only [hβ1, hαj, hγj, ImagQuadField.mkHalf, imagQuad_natCast, sq] at him
    norm_num at him
    linarith
  have e6 : (yj : ℚ) * ((v1 : ℚ) * ((wk : ℚ) * (wl : ℚ) - (D : ℚ) * (qk : ℚ) * (ql : ℚ)) -
        (u1 : ℚ) * ((wk : ℚ) * (ql : ℚ) + (wl : ℚ) * (qk : ℚ))) =
      -2 * (yk : ℚ) * (yl : ℚ) * ((u1 : ℚ) * (nj : ℚ) + (v1 : ℚ) * (rj : ℚ)) := by
    have him := congrArg QuadraticAlgebra.im hcross
    simp only [hβ1, hαk, hαl, hγj, ImagQuadField.mkHalf, ImagQuadField.conj,
      imagQuad_natCast] at him
    norm_num at him
    linarith
  have hQ_scaled :
      4 * (yj : ℚ) * (yk : ℚ) * (yl : ℚ) * ((qj : ℚ) * (nk : ℚ) * (nl : ℚ) - (v1 : ℚ) * (nj : ℚ) ^ 2) =
      4 * (yj : ℚ) * (yk : ℚ) * (yl : ℚ) * ((yj : ℚ) * ((qj : ℚ) * (qk : ℚ) * (ql : ℚ) - (v1 : ℚ) ^ 3)) := by
    calc 4 * (yj : ℚ) * (yk : ℚ) * (yl : ℚ) * ((qj : ℚ) * (nk : ℚ) * (nl : ℚ) - (v1 : ℚ) * (nj : ℚ) ^ 2)
        = (yj : ℚ) * (qj : ℚ) * (2 * (yk : ℚ) * (nk : ℚ)) * (2 * (yl : ℚ) * (nl : ℚ)) -
            4 * (yj : ℚ) * (yk : ℚ) * (yl : ℚ) * (v1 : ℚ) * (nj : ℚ) ^ 2 := by ring
      _ = (yj : ℚ) * (qj : ℚ) * ((v1 : ℚ) * (wk : ℚ) - (u1 : ℚ) * (qk : ℚ)) *
            ((v1 : ℚ) * (wl : ℚ) - (u1 : ℚ) * (ql : ℚ)) -
            4 * (yj : ℚ) * (yk : ℚ) * (yl : ℚ) * (v1 : ℚ) * (nj : ℚ) ^ 2 := by rw [e3, e4]
      _ = (yj : ℚ) * (qj : ℚ) * (qk : ℚ) * (ql : ℚ) * ((u1 : ℚ) ^ 2 + (D : ℚ) * (v1 : ℚ) ^ 2) +
            (qj : ℚ) * (v1 : ℚ) * ((yj : ℚ) *
              ((v1 : ℚ) * ((wk : ℚ) * (wl : ℚ) - (D : ℚ) * (qk : ℚ) * (ql : ℚ)) -
               (u1 : ℚ) * ((wk : ℚ) * (ql : ℚ) + (wl : ℚ) * (qk : ℚ)))) -
            4 * (yj : ℚ) * (yk : ℚ) * (yl : ℚ) * (v1 : ℚ) * (nj : ℚ) ^ 2 := by ring
      _ = (yj : ℚ) * (qj : ℚ) * (qk : ℚ) * (ql : ℚ) * (4 * (yj : ℚ) * (yk : ℚ) * (yl : ℚ)) +
            (qj : ℚ) * (v1 : ℚ) * (-2 * (yk : ℚ) * (yl : ℚ) * ((u1 : ℚ) * (nj : ℚ) + (v1 : ℚ) * (rj : ℚ))) -
            4 * (yj : ℚ) * (yk : ℚ) * (yl : ℚ) * (v1 : ℚ) * (nj : ℚ) ^ 2 := by rw [e1, e6]
      _ = 4 * (yj : ℚ) ^ 2 * (yk : ℚ) * (yl : ℚ) * (qj : ℚ) * (qk : ℚ) * (ql : ℚ) -
            2 * (yk : ℚ) * (yl : ℚ) * (v1 : ℚ) *
              ((v1 : ℚ) * ((wj : ℚ) * (nj : ℚ) + (qj : ℚ) * (rj : ℚ)) -
               (nj : ℚ) * ((v1 : ℚ) * (wj : ℚ) - (u1 : ℚ) * (qj : ℚ))) -
            4 * (yj : ℚ) * (yk : ℚ) * (yl : ℚ) * (v1 : ℚ) * (nj : ℚ) ^ 2 := by ring
      _ = 4 * (yj : ℚ) ^ 2 * (yk : ℚ) * (yl : ℚ) * (qj : ℚ) * (qk : ℚ) * (ql : ℚ) -
            2 * (yk : ℚ) * (yl : ℚ) * (v1 : ℚ) *
              ((v1 : ℚ) * (2 * (yj : ℚ) ^ 2 * (v1 : ℚ)) -
               (nj : ℚ) * (2 * (yj : ℚ) * (nj : ℚ))) -
            4 * (yj : ℚ) * (yk : ℚ) * (yl : ℚ) * (v1 : ℚ) * (nj : ℚ) ^ 2 := by rw [e5, ← e2]
      _ = 4 * (yj : ℚ) * (yk : ℚ) * (yl : ℚ) *
            ((yj : ℚ) * ((qj : ℚ) * (qk : ℚ) * (ql : ℚ) - (v1 : ℚ) ^ 3)) := by ring
  have hfac_ne : (4 * (yj : ℚ) * (yk : ℚ) * (yl : ℚ)) ≠ 0 := by positivity
  have hQ : (qj : ℚ) * (nk : ℚ) * (nl : ℚ) - (v1 : ℚ) * (nj : ℚ) ^ 2 =
      (yj : ℚ) * ((qj : ℚ) * (qk : ℚ) * (ql : ℚ) - (v1 : ℚ) ^ 3) :=
    mul_left_cancel₀ hfac_ne hQ_scaled
  have hZ : qj * nk * nl - v1 * nj ^ 2 = (yj : ℤ) * (qj * qk * ql - v1 ^ 3) := by
    exact_mod_cast hQ
  exact_mod_cast hZ

private lemma datum_quad_eqs {p : Rank2Pair} (d : Rank2Datum p) :
    ((d.q2 : ℝ) * (d.n3 : ℝ) * (d.n4 : ℝ) - (d.v1 : ℝ) * (d.n2 : ℝ) ^ 2 =
      (d.y2 : ℝ) * ((d.q2 * d.q3 * d.q4 - d.v1 ^ 3 : ℤ) : ℝ)) ∧
    ((d.q3 : ℝ) * (d.n2 : ℝ) * (d.n4 : ℝ) - (d.v1 : ℝ) * (d.n3 : ℝ) ^ 2 =
      (d.y3 : ℝ) * ((d.q2 * d.q3 * d.q4 - d.v1 ^ 3 : ℤ) : ℝ)) ∧
    ((d.q4 : ℝ) * (d.n2 : ℝ) * (d.n3 : ℝ) - (d.v1 : ℝ) * (d.n4 : ℝ) ^ 2 =
      (d.y4 : ℝ) * ((d.q2 * d.q3 * d.q4 - d.v1 ^ 3 : ℤ) : ℝ)) := by
  let K := ImagQuadField p.D
  have hy1 : d.y1 ≠ 0 := by have := d.hy1_gt; omega
  have hy2 : d.y2 ≠ 0 := by have := d.hy2_gt; omega
  have hy3 : d.y3 ≠ 0 := by have := d.hy3_gt; omega
  have hy4 : d.y4 ≠ 0 := by have := d.hy4_gt; omega
  have hNβ1_nat : idealNorm (Ideal.span {d.beta1}) = d.y2 * d.y3 * d.y4 := by
    rw [d.hbeta1_span, idealNorm_mul, idealNorm_mul, ← d.hy2_def, ← d.hy3_def, ← d.hy4_def]
  have hNβ2_nat : idealNorm (Ideal.span {d.beta2}) = d.y1 * d.y3 * d.y4 := by
    rw [d.hbeta2_span, idealNorm_mul, idealNorm_mul, idealNorm_conjIdeal, idealNorm_conjIdeal,
      ← d.hy1_def, ← d.hy3_def, ← d.hy4_def]
  have hNβ3_nat : idealNorm (Ideal.span {d.beta3}) = d.y1 * d.y2 * d.y4 := by
    rw [d.hbeta3_span, idealNorm_mul, idealNorm_mul, idealNorm_conjIdeal, idealNorm_conjIdeal,
      ← d.hy1_def, ← d.hy2_def, ← d.hy4_def]
  have hNβ4_nat : idealNorm (Ideal.span {d.beta4}) = d.y1 * d.y2 * d.y3 := by
    rw [d.hbeta4_span, idealNorm_mul, idealNorm_mul, idealNorm_conjIdeal, idealNorm_conjIdeal,
      ← d.hy1_def, ← d.hy2_def, ← d.hy3_def]
  have hNα2_nat : idealNorm (Ideal.span {d.alpha2}) = d.y2 ^ 3 := by
    rw [d.halpha2_span, idealNorm_pow, ← d.hy2_def]
  have hNα3_nat : idealNorm (Ideal.span {d.alpha3}) = d.y3 ^ 3 := by
    rw [d.halpha3_span, idealNorm_pow, ← d.hy3_def]
  have hNα4_nat : idealNorm (Ideal.span {d.alpha4}) = d.y4 ^ 3 := by
    rw [d.halpha4_span, idealNorm_pow, ← d.hy4_def]
  have mul_conj_of_norm : ∀ (x : NumberField.RingOfIntegers K) (m : ℕ),
      idealNorm (Ideal.span {x}) = m → (x : K) * (x : K).conj = (m : K) := by
    intro x m hm
    rw [imagQuad_mul_conj, quadNorm_coe_eq_idealNorm_span, hm, imagQuad_natCast]
  have hNβ1 : (d.beta1 : K) * (d.beta1 : K).conj = (d.y2 : K) * (d.y3 : K) * (d.y4 : K) := by
    simpa [Nat.cast_mul] using mul_conj_of_norm d.beta1 _ hNβ1_nat
  have hNβ2 : (d.beta2 : K) * (d.beta2 : K).conj = (d.y1 : K) * (d.y3 : K) * (d.y4 : K) := by
    simpa [Nat.cast_mul] using mul_conj_of_norm d.beta2 _ hNβ2_nat
  have hNβ3 : (d.beta3 : K) * (d.beta3 : K).conj = (d.y1 : K) * (d.y2 : K) * (d.y4 : K) := by
    simpa [Nat.cast_mul] using mul_conj_of_norm d.beta3 _ hNβ3_nat
  have hNβ4 : (d.beta4 : K) * (d.beta4 : K).conj = (d.y1 : K) * (d.y2 : K) * (d.y3 : K) := by
    simpa [Nat.cast_mul] using mul_conj_of_norm d.beta4 _ hNβ4_nat
  have hNα2 : (d.alpha2 : K) * (d.alpha2 : K).conj = (d.y2 : K) ^ 3 := by
    simpa [Nat.cast_pow] using mul_conj_of_norm d.alpha2 _ hNα2_nat
  have hNα3 : (d.alpha3 : K) * (d.alpha3 : K).conj = (d.y3 : K) ^ 3 := by
    simpa [Nat.cast_pow] using mul_conj_of_norm d.alpha3 _ hNα3_nat
  have hNα4 : (d.alpha4 : K) * (d.alpha4 : K).conj = (d.y4 : K) ^ 3 := by
    simpa [Nat.cast_pow] using mul_conj_of_norm d.alpha4 _ hNα4_nat
  have hy1K : (d.y1 : K) ≠ 0 := Nat.cast_ne_zero.mpr hy1
  have hy2K : (d.y2 : K) ≠ 0 := Nat.cast_ne_zero.mpr hy2
  have hy3K : (d.y3 : K) ≠ 0 := Nat.cast_ne_zero.mpr hy3
  have hy4K : (d.y4 : K) ≠ 0 := Nat.cast_ne_zero.mpr hy4
  have hd1 : (d.y1 : K) * (d.y3 : K) * (d.y4 : K) ≠ 0 := mul_ne_zero (mul_ne_zero hy1K hy3K) hy4K
  have hd2 : (d.y1 : K) * (d.y2 : K) * (d.y4 : K) ≠ 0 := mul_ne_zero (mul_ne_zero hy1K hy2K) hy4K
  have hd3 : (d.y1 : K) * (d.y2 : K) * (d.y3 : K) ≠ 0 := mul_ne_zero (mul_ne_zero hy1K hy2K) hy3K
  have hα2m : ((d.y1 : K) * (d.y3 : K) * (d.y4 : K)) * (d.alpha2 : K) =
      (d.beta1 : K) * (d.beta3 : K) * (d.beta4 : K).conj := by
    rw [d.halpha2_def]; exact imagQuad_mul_div_cancel _ _ hd1
  have hα3m : ((d.y1 : K) * (d.y2 : K) * (d.y4 : K)) * (d.alpha3 : K) =
      (d.beta1 : K) * (d.beta2 : K).conj * (d.beta4 : K) := by
    rw [d.halpha3_def]; exact imagQuad_mul_div_cancel _ _ hd2
  have hα4m : ((d.y1 : K) * (d.y2 : K) * (d.y3 : K)) * (d.alpha4 : K) =
      (d.beta1 : K) * (d.beta2 : K) * (d.beta3 : K).conj := by
    rw [d.halpha4_def]; exact imagQuad_mul_div_cancel _ _ hd3
  have hsyz : (d.alpha2 : K) * (d.alpha3 : K) * (d.alpha4 : K) = (d.beta1 : K) ^ 3 := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hd1 hd2) hd3)
    calc (((d.y1 : K) * (d.y3 : K) * (d.y4 : K)) * ((d.y1 : K) * (d.y2 : K) * (d.y4 : K)) *
            ((d.y1 : K) * (d.y2 : K) * (d.y3 : K))) *
            ((d.alpha2 : K) * (d.alpha3 : K) * (d.alpha4 : K))
        = (((d.y1 : K) * (d.y3 : K) * (d.y4 : K)) * (d.alpha2 : K)) *
          (((d.y1 : K) * (d.y2 : K) * (d.y4 : K)) * (d.alpha3 : K)) *
          (((d.y1 : K) * (d.y2 : K) * (d.y3 : K)) * (d.alpha4 : K)) := by ring
      _ = ((d.beta1 : K) * (d.beta3 : K) * (d.beta4 : K).conj) *
          ((d.beta1 : K) * (d.beta2 : K).conj * (d.beta4 : K)) *
          ((d.beta1 : K) * (d.beta2 : K) * (d.beta3 : K).conj) := by rw [hα2m, hα3m, hα4m]
      _ = (d.beta1 : K) ^ 3 * ((d.beta2 : K) * (d.beta2 : K).conj) *
          ((d.beta3 : K) * (d.beta3 : K).conj) * ((d.beta4 : K) * (d.beta4 : K).conj) := by ring
      _ = (d.beta1 : K) ^ 3 * ((d.y1 : K) * (d.y3 : K) * (d.y4 : K)) *
          ((d.y1 : K) * (d.y2 : K) * (d.y4 : K)) * ((d.y1 : K) * (d.y2 : K) * (d.y3 : K)) := by
            rw [hNβ2, hNβ3, hNβ4]
      _ = (((d.y1 : K) * (d.y3 : K) * (d.y4 : K)) * ((d.y1 : K) * (d.y2 : K) * (d.y4 : K)) *
            ((d.y1 : K) * (d.y2 : K) * (d.y3 : K))) * (d.beta1 : K) ^ 3 := by ring
  refine ⟨?_, ?_, ?_⟩
  · exact quad_eq_of_syzygy (d.beta1 : K) (d.alpha2 : K) (d.alpha3 : K) (d.alpha4 : K)
      (d.gamma2 : K) (d.gamma3 : K) (d.gamma4 : K)
      d.y2 d.y3 d.y4 hy2 hy3 hy4 d.u1 d.v1 d.w2 d.w3 d.w4 d.q2 d.q3 d.q4
      d.r2 d.r3 d.r4 d.n2 d.n3 d.n4
      d.hbeta1_eq d.halpha2_eq d.halpha3_eq d.halpha4_eq d.hgamma2_eq d.hgamma3_eq d.hgamma4_eq
      d.hgamma2_def d.hgamma3_def d.hgamma4_def hNβ1 hNα2 hsyz
  · have h := quad_eq_of_syzygy (d.beta1 : K) (d.alpha3 : K) (d.alpha2 : K) (d.alpha4 : K)
      (d.gamma3 : K) (d.gamma2 : K) (d.gamma4 : K)
      d.y3 d.y2 d.y4 hy3 hy2 hy4 d.u1 d.v1 d.w3 d.w2 d.w4 d.q3 d.q2 d.q4
      d.r3 d.r2 d.r4 d.n3 d.n2 d.n4
      d.hbeta1_eq d.halpha3_eq d.halpha2_eq d.halpha4_eq d.hgamma3_eq d.hgamma2_eq d.hgamma4_eq
      d.hgamma3_def d.hgamma2_def d.hgamma4_def
      (by rw [hNβ1]; ring) hNα3 (by rw [← hsyz]; ring)
    have hq : d.q3 * d.q2 * d.q4 - d.v1 ^ 3 = d.q2 * d.q3 * d.q4 - d.v1 ^ 3 := by ring
    rwa [hq] at h
  · have h := quad_eq_of_syzygy (d.beta1 : K) (d.alpha4 : K) (d.alpha2 : K) (d.alpha3 : K)
      (d.gamma4 : K) (d.gamma2 : K) (d.gamma3 : K)
      d.y4 d.y2 d.y3 hy4 hy2 hy3 d.u1 d.v1 d.w4 d.w2 d.w3 d.q4 d.q2 d.q3
      d.r4 d.r2 d.r3 d.n4 d.n2 d.n3
      d.hbeta1_eq d.halpha4_eq d.halpha2_eq d.halpha3_eq d.hgamma4_eq d.hgamma2_eq d.hgamma3_eq
      d.hgamma4_def d.hgamma2_def d.hgamma3_def
      (by rw [hNβ1]; ring) hNα4 (by rw [← hsyz]; ring)
    have hq : d.q4 * d.q2 * d.q3 - d.v1 ^ 3 = d.q2 * d.q3 * d.q4 - d.v1 ^ 3 := by ring
    rwa [hq] at h

/-!
### Section 2: Divisibility and arithmetic product identities
-/

private lemma nat_finset_prod_dvd_of_coprime {s : Finset ℕ} {f : ℕ → ℕ} {m : ℕ}
    (hcop : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Nat.Coprime (f a) (f b))
    (hdvd : ∀ a ∈ s, f a ∣ m) :
    (∏ a ∈ s, f a) ∣ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ (hdvd a (Finset.mem_insert_self a s))
      (ih (fun x hx y hy hxy => hcop x (Finset.mem_insert_of_mem hx) y
            (Finset.mem_insert_of_mem hy) hxy)
          (fun x hx => hdvd x (Finset.mem_insert_of_mem hx)))
    exact Nat.Coprime.prod_right fun b hb =>
      hcop a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb) (fun h => ha (h ▸ hb))

private lemma datum_nF_ne_zero {p : Rank2Pair} (d : Rank2Datum p) (hnd : d.IsNondeg) (i : Fin 3) :
    d.nF i ≠ 0 := by
  have hprod := hnd.2.2
  rcases i with ⟨_ | _ | n, hi⟩
  · intro h; apply hprod; simp [show d.n2 = 0 from h]
  · intro h; apply hprod; simp [show d.n3 = 0 from h]
  · intro h; apply hprod; simp [show d.n4 = 0 from h]

private lemma datum_g_dvd_nF {p : Rank2Pair} (d : Rank2Datum p) (i : Fin 3) :
    d.g ∣ (d.nF i).natAbs := by
  unfold Rank2Datum.g
  rcases i with ⟨_ | _ | n, hi⟩
  · exact Nat.gcd_dvd_left _ _
  · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)

private lemma datum_FF_mul_uF {p : Rank2Pair} (d : Rank2Datum p) (hnd : d.IsNondeg) (i : Fin 3) :
    (d.FF i : ℤ) * d.uF i = d.nF i := by
  have hn_ne : d.nF i ≠ 0 := datum_nF_ne_zero d hnd i
  have hm_ne : (d.nF i).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn_ne
  have hg_dvd : d.g ∣ (d.nF i).natAbs := datum_g_dvd_nF d i
  have hg_ne : d.g ≠ 0 := ne_zero_of_dvd_ne_zero hm_ne hg_dvd
  have hg0_dvd_g : d.g0 ∣ d.g := by
    unfold Rank2Datum.g0
    calc ∏ q ∈ d.g.primeFactors.filter (fun q : ℕ => ¬ ((q : ℤ) ∣ d.M1)), q ^ d.g.factorization q
        ∣ ∏ q ∈ d.g.primeFactors, q ^ d.g.factorization q :=
          Finset.prod_dvd_prod_of_subset _ _ (fun q => q ^ d.g.factorization q)
            (Finset.filter_subset _ _)
      _ = d.g := Nat.prod_factorization_pow_eq_self hg_ne
  have hg0_dvd : d.g0 ∣ (d.nF i).natAbs := dvd_trans hg0_dvd_g hg_dvd
  have hB_dvd :
      (∏ q ∈ d.badPrimes, q ^ ((d.localTypeAt q).fF i + (d.localTypeAt q).extra)) ∣
        (d.nF i).natAbs := by
    apply nat_finset_prod_dvd_of_coprime
    · intro q₁ hq₁ q₂ hq₂ hne
      have hp1 : q₁.Prime := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq₁).1).1
      have hp2 : q₂.Prime := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq₂).1).1
      exact ((Nat.coprime_primes hp1 hp2).mpr hne).pow _ _
    · intro q _
      have hfF_eq : (d.localTypeAt q).fF i =
          min (d.M1.natAbs.factorization q) ((d.nF i).natAbs.factorization q) := by
        rcases i with ⟨_ | _ | n, hi⟩ <;>
          exact truncValNat_of_ne_zero hn_ne
      have hfac_le : d.g.factorization q ≤ (d.nF i).natAbs.factorization q :=
        (Nat.factorization_le_iff_dvd hg_ne hm_ne).mpr hg_dvd q
      have hexp_le : (d.localTypeAt q).fF i + (d.localTypeAt q).extra ≤
          (d.nF i).natAbs.factorization q := by
        rw [hfF_eq]
        dsimp only [Rank2Datum.localTypeAt]
        omega
      exact dvd_trans (Nat.pow_dvd_pow q hexp_le) (Nat.ordProj_dvd _ _)
  have hcop : Nat.Coprime d.g0
      (∏ q ∈ d.badPrimes, q ^ ((d.localTypeAt q).fF i + (d.localTypeAt q).extra)) := by
    unfold Rank2Datum.g0
    refine Nat.Coprime.prod_left fun q₁ hq₁ => Nat.Coprime.prod_right fun q₂ hq₂ => ?_
    have hp1 : q₁.Prime := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq₁).1).1
    have hndvd1 : ¬ ((q₁ : ℤ) ∣ d.M1) := (Finset.mem_filter.mp hq₁).2
    have hpf2 := Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq₂).1
    have hp2 : q₂.Prime := hpf2.1
    have hdvd2 : (q₂ : ℤ) ∣ d.M1 := Int.natCast_dvd.mpr hpf2.2.1
    have hne : q₁ ≠ q₂ := fun h => hndvd1 (h ▸ hdvd2)
    exact ((Nat.coprime_primes hp1 hp2).mpr hne).pow _ _
  have hFF_eq : d.FF i = d.g0 *
      ∏ q ∈ d.badPrimes, q ^ ((d.localTypeAt q).fF i + (d.localTypeAt q).extra) := by
    show d.badPrimeSpec.FF d.g0 i = _
    rw [d.badPrimeSpec.FF_eq, d.badPrimeSpec_primes]
    congr 1
    refine Finset.prod_congr rfl fun q hq => ?_
    rw [d.badPrimeSpec_tau hq]
  have hdvd_nat : d.FF i ∣ (d.nF i).natAbs := by
    rw [hFF_eq]
    exact hcop.mul_dvd_of_dvd_of_dvd hg0_dvd hB_dvd
  have hdvd_int : (d.FF i : ℤ) ∣ d.nF i := Int.natCast_dvd.mpr hdvd_nat
  exact Int.mul_ediv_cancel' hdvd_int

private lemma realizes_Mbad_mul_Mgood {pair : Rank2Pair} {d : Rank2Datum pair}
    {g0 : ℕ} {S : BadPrimeSpec} {v1 q2 q3 q4 : ℤ}
    (hd : d.Realizes g0 S v1 q2 q3 q4) :
    S.Mbad * S.Mgood (q2 * q3 * q4 - v1 ^ 3) = (q2 * q3 * q4 - v1 ^ 3).natAbs ∧
      0 < S.Mgood (q2 * q3 * q4 - v1 ^ 3) := by
  have hM1_eq : d.M1 = q2 * q3 * q4 - v1 ^ 3 := hd.M1_eq
  have hM1_ne : d.M1.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hd.1.2.1
  have hS : d.badPrimeSpec = S := hd.2.2.1
  have hdvd : S.Mbad ∣ d.M1.natAbs := by
    rw [← hS]
    unfold BadPrimeSpec.Mbad
    rw [d.badPrimeSpec_primes]
    have hprod_eq : (∏ p ∈ d.badPrimes, p ^ (d.badPrimeSpec.tau p).e) =
        ∏ p ∈ d.badPrimes, p ^ d.M1.natAbs.factorization p := by
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [d.badPrimeSpec_tau hp]
      rfl
    rw [hprod_eq]
    calc ∏ p ∈ d.badPrimes, p ^ d.M1.natAbs.factorization p
        ∣ ∏ p ∈ d.M1.natAbs.primeFactors, p ^ d.M1.natAbs.factorization p :=
          Finset.prod_dvd_prod_of_subset d.badPrimes d.M1.natAbs.primeFactors
            (fun p => p ^ d.M1.natAbs.factorization p) (Finset.filter_subset _ _)
      _ = d.M1.natAbs := Nat.prod_factorization_pow_eq_self hM1_ne
  rw [hM1_eq] at hdvd hM1_ne
  have hmul : S.Mbad * S.Mgood (q2 * q3 * q4 - v1 ^ 3) = (q2 * q3 * q4 - v1 ^ 3).natAbs :=
    Nat.mul_div_cancel' hdvd
  have hpos : 0 < S.Mgood (q2 * q3 * q4 - v1 ^ 3) := by
    by_contra h0
    have hzero : S.Mgood (q2 * q3 * q4 - v1 ^ 3) = 0 := by omega
    rw [hzero, mul_zero] at hmul
    exact hM1_ne hmul.symm
  exact ⟨hmul, hpos⟩

private lemma prime_dvd_finset_prod_primes {s : Finset ℕ} (hs : ∀ q ∈ s, q.Prime)
    {p : ℕ} (hp : p.Prime) : p ∣ ∏ q ∈ s, q ↔ p ∈ s := by
  constructor
  · intro hdvd
    rcases (Prime.dvd_finsetProd_iff hp.prime (fun q : ℕ => q)).mp hdvd with ⟨q, hq, hpq⟩
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp (hs q hq)).mp hpq
    exact heq ▸ hq
  · intro hp_mem
    exact Finset.dvd_prod_of_mem _ hp_mem

private lemma badPrimeSpec_Plin_eq_prod (S : BadPrimeSpec) :
    S.Plin = ∏ p ∈ S.primes, p ^ (if p ∣ S.Plin then (1 : ℕ) else 0) := by
  have hP1p : ∀ q ∈ S.primesP1, q.Prime := fun q hq =>
    S.prime_of_mem_primes (Finset.mem_filter.mp hq).1
  have hP2p : ∀ q ∈ S.primesP2, q.Prime := fun q hq =>
    S.prime_of_mem_primes (Finset.mem_filter.mp hq).1
  have hP2Dp : ∀ q ∈ S.primesP2D, q.Prime := fun q hq =>
    S.prime_of_mem_primes (Finset.mem_filter.mp hq).1
  have hPlin_union : S.Plin = ∏ p ∈ (S.primesP1 ∪ S.primesP2) ∪ S.primesP2D, p := by
    unfold BadPrimeSpec.Plin BadPrimeSpec.P1 BadPrimeSpec.P2 BadPrimeSpec.P2D
    rw [Finset.prod_union (Finset.disjoint_union_left.mpr
          ⟨S.disjoint_primesP1_primesP2D, S.disjoint_primesP2_primesP2D⟩),
        Finset.prod_union S.disjoint_primesP1_primesP2]
  have hset_eq : (S.primesP1 ∪ S.primesP2) ∪ S.primesP2D =
      S.primes.filter (fun p => p ∣ S.Plin) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((h | h) | h)
      · refine ⟨(Finset.mem_filter.mp h).1, ?_⟩
        exact dvd_trans (dvd_trans (Finset.dvd_prod_of_mem _ h) (dvd_mul_right _ _))
          (dvd_mul_right _ _)
      · refine ⟨(Finset.mem_filter.mp h).1, ?_⟩
        exact dvd_trans (dvd_trans (Finset.dvd_prod_of_mem _ h) (dvd_mul_left _ _))
          (dvd_mul_right _ _)
      · refine ⟨(Finset.mem_filter.mp h).1, ?_⟩
        exact dvd_trans (Finset.dvd_prod_of_mem _ h) (dvd_mul_left _ _)
    · rintro ⟨hp_mem, hdvd⟩
      have hp : p.Prime := S.prime_of_mem_primes hp_mem
      unfold BadPrimeSpec.Plin at hdvd
      rcases hp.dvd_mul.mp hdvd with h12 | h2d
      · rcases hp.dvd_mul.mp h12 with h1 | h2
        · exact Or.inl (Or.inl ((prime_dvd_finset_prod_primes hP1p hp).mp h1))
        · exact Or.inl (Or.inr ((prime_dvd_finset_prod_primes hP2p hp).mp h2))
      · exact Or.inr ((prime_dvd_finset_prod_primes hP2Dp hp).mp h2d)
  conv_lhs => rw [hPlin_union, hset_eq, Finset.prod_filter]
  refine Finset.prod_congr rfl fun p _ => ?_
  split_ifs <;> simp

private lemma badPrimeSpec_prod2_pos (S : BadPrimeSpec) :
    0 < ∏ p ∈ S.primes,
      (p : ℝ) ^ ((S.tau p).s2 - (S.tau p).a + (if p ∣ S.Plin then (1 : ℕ) else 0)) := by
  refine Finset.prod_pos fun p hp => ?_
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (S.prime_of_mem_primes hp).pos
  exact pow_pos hp_pos _

private lemma badPrimeSpec_prod3_pos (S : BadPrimeSpec) :
    0 < ∏ p ∈ S.primes,
      (p : ℝ) ^ ((S.tau p).s3 - ((S.tau p).a : ℤ) + (if p ∣ S.Plin then (1 : ℤ) else 0)) := by
  refine Finset.prod_pos fun p hp => ?_
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (S.prime_of_mem_primes hp).pos
  exact zpow_pos hp_pos _

private lemma badPrimeSpec_2D_factor_le (S : BadPrimeSpec) (g0 M : ℕ) (M1 : ℤ)
    (hg0 : 1 ≤ g0) (hM : 0 < M) (hM_le : M ≤ M1.natAbs)
    (hmul : S.Mbad * S.Mgood M1 = M1.natAbs) (hMgood : 0 < S.Mgood M1) :
    (1 : ℝ) / ((g0 : ℝ) * (S.Mgood M1 : ℝ)) *
      (∏ p ∈ S.primes,
        (p : ℝ) ^ (-(((S.tau p).fMid + (S.tau p).extra + (S.tau p).eMid +
          (if p ∣ S.Plin then (1 : ℕ) else 0) : ℕ) : ℤ))) ≤
    (1 / (M : ℝ)) *
      ((S.Mbad : ℝ) /
        ((g0 : ℝ) *
          ∏ p ∈ S.primes,
            (p : ℝ) ^ ((S.tau p).s2 - (S.tau p).a + (if p ∣ S.Plin then (1 : ℕ) else 0)))) := by
  have hprod_eq :
      (∏ p ∈ S.primes,
        (p : ℝ) ^ (-(((S.tau p).fMid + (S.tau p).extra + (S.tau p).eMid +
          (if p ∣ S.Plin then (1 : ℕ) else 0) : ℕ) : ℤ))) =
      (∏ p ∈ S.primes,
        (p : ℝ) ^ ((S.tau p).s2 - (S.tau p).a + (if p ∣ S.Plin then (1 : ℕ) else 0)))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [zpow_neg, zpow_natCast]
    congr 2
    unfold LocalType.s2
    omega
  rw [hprod_eq]
  have hP2_pos : 0 < ∏ p ∈ S.primes,
      (p : ℝ) ^ ((S.tau p).s2 - (S.tau p).a + (if p ∣ S.Plin then (1 : ℕ) else 0)) :=
    badPrimeSpec_prod2_pos S
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hg0_pos : (0 : ℝ) < (g0 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hMgood_pos : (0 : ℝ) < (S.Mgood M1 : ℝ) := Nat.cast_pos.mpr hMgood
  have hle_real : (M : ℝ) ≤ (S.Mbad : ℝ) * (S.Mgood M1 : ℝ) := by
    have : M ≤ S.Mbad * S.Mgood M1 := hmul.symm ▸ hM_le
    exact_mod_cast this
  have hinv_le : (1 : ℝ) / (S.Mgood M1 : ℝ) ≤ (S.Mbad : ℝ) / (M : ℝ) := by
    rw [div_le_div_iff₀ hMgood_pos hM_pos, one_mul]
    exact hle_real
  have hnonneg : 0 ≤ (1 : ℝ) / ((g0 : ℝ) * ∏ p ∈ S.primes,
      (p : ℝ) ^ ((S.tau p).s2 - (S.tau p).a + (if p ∣ S.Plin then (1 : ℕ) else 0))) := by
    positivity
  calc (1 : ℝ) / ((g0 : ℝ) * (S.Mgood M1 : ℝ)) *
        (∏ p ∈ S.primes,
          (p : ℝ) ^ ((S.tau p).s2 - (S.tau p).a + (if p ∣ S.Plin then (1 : ℕ) else 0)))⁻¹
      = ((1 : ℝ) / (S.Mgood M1 : ℝ)) *
          ((1 : ℝ) / ((g0 : ℝ) * ∏ p ∈ S.primes,
            (p : ℝ) ^ ((S.tau p).s2 - (S.tau p).a + (if p ∣ S.Plin then (1 : ℕ) else 0)))) := by
          ring
    _ ≤ ((S.Mbad : ℝ) / (M : ℝ)) *
          ((1 : ℝ) / ((g0 : ℝ) * ∏ p ∈ S.primes,
            (p : ℝ) ^ ((S.tau p).s2 - (S.tau p).a + (if p ∣ S.Plin then (1 : ℕ) else 0)))) :=
          mul_le_mul_of_nonneg_right hinv_le hnonneg
    _ = (1 / (M : ℝ)) *
          ((S.Mbad : ℝ) / ((g0 : ℝ) * ∏ p ∈ S.primes,
            (p : ℝ) ^ ((S.tau p).s2 - (S.tau p).a + (if p ∣ S.Plin then (1 : ℕ) else 0)))) := by
          ring

private lemma badPrimeSpec_3D_denom_eq (S : BadPrimeSpec) (g0 : ℕ) (M1 : ℤ) :
    (S.F2 g0 : ℝ) * (S.F3 g0 : ℝ) * (S.F4 g0 : ℝ) *
      ((S.Mmid M1 : ℝ) ^ 2 * (S.Plin : ℝ)) =
    (g0 : ℝ) ^ 3 * (S.Mgood M1 : ℝ) ^ 2 * (S.Mbad : ℝ) *
      ∏ p ∈ S.primes,
        (p : ℝ) ^ ((S.tau p).s3 - ((S.tau p).a : ℤ) + (if p ∣ S.Plin then (1 : ℤ) else 0)) := by
  have hF2 : (S.F2 g0 : ℝ) = (g0 : ℝ) * ∏ p ∈ S.primes, (p : ℝ) ^ ((S.tau p).f2 + (S.tau p).extra) := by
    unfold BadPrimeSpec.F2; push_cast; rfl
  have hF3 : (S.F3 g0 : ℝ) = (g0 : ℝ) * ∏ p ∈ S.primes, (p : ℝ) ^ ((S.tau p).f3 + (S.tau p).extra) := by
    unfold BadPrimeSpec.F3; push_cast; rfl
  have hF4 : (S.F4 g0 : ℝ) = (g0 : ℝ) * ∏ p ∈ S.primes, (p : ℝ) ^ ((S.tau p).f4 + (S.tau p).extra) := by
    unfold BadPrimeSpec.F4; push_cast; rfl
  have hMmid : (S.Mmid M1 : ℝ) ^ 2 =
      (S.Mgood M1 : ℝ) ^ 2 * ∏ p ∈ S.primes, (p : ℝ) ^ (2 * (S.tau p).eMid) := by
    unfold BadPrimeSpec.Mmid
    push_cast
    rw [mul_pow, ← Finset.prod_pow]
    congr 1
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← pow_mul, mul_comm]
  have hPlin : (S.Plin : ℝ) = ∏ p ∈ S.primes, (p : ℝ) ^ (if p ∣ S.Plin then (1 : ℕ) else 0) := by
    conv_lhs => rw [badPrimeSpec_Plin_eq_prod S]
    push_cast
    rfl
  have hMbad : (S.Mbad : ℝ) = ∏ p ∈ S.primes, (p : ℝ) ^ (S.tau p).e := by
    unfold BadPrimeSpec.Mbad; push_cast; rfl
  rw [hF2, hF3, hF4, hMmid, hPlin, hMbad]
  have hlhs :
      ((g0 : ℝ) * ∏ p ∈ S.primes, (p : ℝ) ^ ((S.tau p).f2 + (S.tau p).extra)) *
      ((g0 : ℝ) * ∏ p ∈ S.primes, (p : ℝ) ^ ((S.tau p).f3 + (S.tau p).extra)) *
      ((g0 : ℝ) * ∏ p ∈ S.primes, (p : ℝ) ^ ((S.tau p).f4 + (S.tau p).extra)) *
      (((S.Mgood M1 : ℝ) ^ 2 * ∏ p ∈ S.primes, (p : ℝ) ^ (2 * (S.tau p).eMid)) *
       ∏ p ∈ S.primes, (p : ℝ) ^ (if p ∣ S.Plin then (1 : ℕ) else 0)) =
      (g0 : ℝ) ^ 3 * (S.Mgood M1 : ℝ) ^ 2 *
        ((∏ p ∈ S.primes, (p : ℝ) ^ ((S.tau p).f2 + (S.tau p).extra)) *
         (∏ p ∈ S.primes, (p : ℝ) ^ ((S.tau p).f3 + (S.tau p).extra)) *
         (∏ p ∈ S.primes, (p : ℝ) ^ ((S.tau p).f4 + (S.tau p).extra)) *
         (∏ p ∈ S.primes, (p : ℝ) ^ (2 * (S.tau p).eMid)) *
         (∏ p ∈ S.primes, (p : ℝ) ^ (if p ∣ S.Plin then (1 : ℕ) else 0))) := by ring
  rw [hlhs, mul_assoc ((g0 : ℝ) ^ 3 * (S.Mgood M1 : ℝ) ^ 2)]
  congr 1
  simp only [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (S.prime_of_mem_primes hp).ne_zero
  simp only [← zpow_natCast, ← zpow_add₀ hp_ne]
  congr 1
  unfold LocalType.s3
  split_ifs <;> push_cast <;> ring

private lemma badPrimeSpec_3D_factor_le (S : BadPrimeSpec) (g0 M : ℕ) (M1 : ℤ)
    (hg0 : 1 ≤ g0) (hM : 0 < M) (hM_le : M ≤ M1.natAbs)
    (hmul : S.Mbad * S.Mgood M1 = M1.natAbs) (hMgood : 0 < S.Mgood M1) :
    (M : ℝ) / ((S.F2 g0 : ℝ) * (S.F3 g0 : ℝ) * (S.F4 g0 : ℝ) *
        ((S.Mmid M1 : ℝ) ^ 2 * (S.Plin : ℝ))) ≤
    (1 / (M : ℝ)) *
      ((S.Mbad : ℝ) /
        ((g0 : ℝ) ^ 3 *
          ∏ p ∈ S.primes,
            (p : ℝ) ^ ((S.tau p).s3 - ((S.tau p).a : ℤ) + (if p ∣ S.Plin then (1 : ℤ) else 0)))) := by
  rw [badPrimeSpec_3D_denom_eq]
  have hP3_pos := badPrimeSpec_prod3_pos S
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hg0_pos : (0 : ℝ) < (g0 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hMgood_pos : (0 : ℝ) < (S.Mgood M1 : ℝ) := Nat.cast_pos.mpr hMgood
  have hMbad_pos : (0 : ℝ) < (S.Mbad : ℝ) := Nat.cast_pos.mpr S.Mbad_pos
  have hle_real : (M : ℝ) ≤ (S.Mbad : ℝ) * (S.Mgood M1 : ℝ) := by
    have : M ≤ S.Mbad * S.Mgood M1 := hmul.symm ▸ hM_le
    exact_mod_cast this
  have hratio : (M : ℝ) / ((S.Mgood M1 : ℝ) ^ 2 * (S.Mbad : ℝ)) ≤ (S.Mbad : ℝ) / (M : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hM_pos]
    nlinarith
  have hnonneg : 0 ≤ (1 : ℝ) / ((g0 : ℝ) ^ 3 * ∏ p ∈ S.primes,
      (p : ℝ) ^ ((S.tau p).s3 - ((S.tau p).a : ℤ) + (if p ∣ S.Plin then (1 : ℤ) else 0))) := by
    positivity
  calc (M : ℝ) / ((g0 : ℝ) ^ 3 * (S.Mgood M1 : ℝ) ^ 2 * (S.Mbad : ℝ) *
          ∏ p ∈ S.primes,
            (p : ℝ) ^ ((S.tau p).s3 - ((S.tau p).a : ℤ) + (if p ∣ S.Plin then (1 : ℤ) else 0)))
      = ((M : ℝ) / ((S.Mgood M1 : ℝ) ^ 2 * (S.Mbad : ℝ))) *
          ((1 : ℝ) / ((g0 : ℝ) ^ 3 * ∏ p ∈ S.primes,
            (p : ℝ) ^ ((S.tau p).s3 - ((S.tau p).a : ℤ) + (if p ∣ S.Plin then (1 : ℤ) else 0)))) := by
          ring
    _ ≤ ((S.Mbad : ℝ) / (M : ℝ)) *
          ((1 : ℝ) / ((g0 : ℝ) ^ 3 * ∏ p ∈ S.primes,
            (p : ℝ) ^ ((S.tau p).s3 - ((S.tau p).a : ℤ) + (if p ∣ S.Plin then (1 : ℤ) else 0)))) :=
          mul_le_mul_of_nonneg_right hratio hnonneg
    _ = (1 / (M : ℝ)) *
          ((S.Mbad : ℝ) / ((g0 : ℝ) ^ 3 * ∏ p ∈ S.primes,
            (p : ℝ) ^ ((S.tau p).s3 - ((S.tau p).a : ℤ) + (if p ∣ S.Plin then (1 : ℤ) else 0)))) := by
          ring

/-!
### Section 3: Convex body, rescaling, volume, and finiteness helpers
-/

private def diagLinearEquiv3 (F2 F3 F4 : ℝ) (h2 : F2 ≠ 0) (h3 : F3 ≠ 0) (h4 : F4 ≠ 0) :
    (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
  (LinearEquiv.mk
    { toFun := fun x => ![F2 * x 0, F3 * x 1, F4 * x 2]
      map_add' := fun x y => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [mul_left_comm] }
    (fun y => ![F2⁻¹ * y 0, F3⁻¹ * y 1, F4⁻¹ * y 2])
    (fun x => by ext i; fin_cases i <;> simp [inv_mul_cancel_left₀ h2,
        inv_mul_cancel_left₀ h3, inv_mul_cancel_left₀ h4])
    (fun y => by ext i; fin_cases i <;> simp [mul_inv_cancel_left₀ h2,
        mul_inv_cancel_left₀ h3, mul_inv_cancel_left₀ h4])).toContinuousLinearEquiv

private lemma rescaledBodyKu_eq_image (F2 F3 F4 : ℝ) (h2 : F2 ≠ 0) (h3 : F3 ≠ 0) (h4 : F4 ≠ 0)
    (K : Set (Fin 3 → ℝ)) :
    rescaledBodyKu F2 F3 F4 K = (diagLinearEquiv3 F2 F3 F4 h2 h3 h4).symm '' K := by
  ext x
  constructor
  · intro hx
    refine ⟨![F2 * x 0, F3 * x 1, F4 * x 2], hx, ?_⟩
    exact (diagLinearEquiv3 F2 F3 F4 h2 h3 h4).symm_apply_apply x
  · rintro ⟨y, hy, rfl⟩
    show (diagLinearEquiv3 F2 F3 F4 h2 h3 h4)
      ((diagLinearEquiv3 F2 F3 F4 h2 h3 h4).symm y) ∈ K
    rwa [(diagLinearEquiv3 F2 F3 F4 h2 h3 h4).apply_symm_apply]

private lemma isSymmConvexBody_rescaledBodyKu {F2 F3 F4 : ℝ}
    (h2 : 0 < F2) (h3 : 0 < F3) (h4 : 0 < F4)
    {K : Set (Fin 3 → ℝ)} (hK : IsSymmConvexBody K) :
    IsSymmConvexBody (rescaledBodyKu F2 F3 F4 K) := by
  let e := diagLinearEquiv3 F2 F3 F4 h2.ne' h3.ne' h4.ne'
  have heq : rescaledBodyKu F2 F3 F4 K = e.symm '' K :=
    rescaledBodyKu_eq_image F2 F3 F4 h2.ne' h3.ne' h4.ne' K
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [heq]; exact hK.isCompact.image e.symm.continuous
  · rw [heq]; exact hK.convex.linear_image e.symm.toLinearMap
  · intro x hx
    rw [heq] at hx ⊢
    rcases hx with ⟨y, hy, rfl⟩
    exact ⟨-y, hK.symm y hy, map_neg e.symm y⟩
  · rw [heq]
    change (interior (e.symm.toHomeomorph '' K)).Nonempty
    rw [← e.symm.toHomeomorph.image_interior]
    exact hK.interior_nonempty.image _

private lemma regime1BoxKn_eq_pi (H2 H3 H4eff : ℝ) :
    regime1BoxKn H2 H3 H4eff =
      Set.pi Set.univ (fun i : Fin 3 =>
        Set.Icc (-(2 * ![H2, H3, H4eff] i)) (2 * ![H2, H3, H4eff] i)) := by
  ext x
  constructor
  · rintro ⟨h0, h1, h2⟩ i _
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · intro h
    exact ⟨h 0 trivial, h 1 trivial, h 2 trivial⟩

private lemma isSymmConvexBody_regime1BoxKn {H2 H3 H4eff : ℝ}
    (h2 : 0 < H2) (h3 : 0 < H3) (h4 : 0 < H4eff) :
    IsSymmConvexBody (regime1BoxKn H2 H3 H4eff) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [regime1BoxKn_eq_pi]; exact isCompact_univ_pi fun _ => isCompact_Icc
  · rw [regime1BoxKn_eq_pi]; exact convex_pi fun _ _ => convex_Icc _ _
  · intro x hx
    rcases hx with ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩
    change -x 0 ∈ Set.Icc (-(2 * H2)) (2 * H2) ∧
      -x 1 ∈ Set.Icc (-(2 * H3)) (2 * H3) ∧
      -x 2 ∈ Set.Icc (-(2 * H4eff)) (2 * H4eff)
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · let U : Set (Fin 3 → ℝ) :=
      Set.pi Set.univ (fun i : Fin 3 =>
        Set.Ioo (-(2 * ![H2, H3, H4eff] i)) (2 * ![H2, H3, H4eff] i))
    have hU_open : IsOpen U := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
    have hU_sub : U ⊆ regime1BoxKn H2 H3 H4eff := by
      rw [regime1BoxKn_eq_pi]
      exact Set.pi_mono fun _ _ => Set.Ioo_subset_Icc_self
    have h0U : (0 : Fin 3 → ℝ) ∈ U := by
      intro i _
      fin_cases i <;> simp <;> linarith
    exact ⟨0, interior_maximal hU_sub hU_open h0U⟩

private lemma volume_regime1BoxKn_toReal {H2 H3 H4eff : ℝ}
    (h2 : 0 < H2) (h3 : 0 < H3) (h4 : 0 < H4eff) :
    (MeasureTheory.volume (regime1BoxKn H2 H3 H4eff)).toReal = 64 * H2 * H3 * H4eff := by
  rw [regime1BoxKn_eq_pi, MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi]
  simp only [Real.volume_Icc, Fin.prod_univ_three, sub_neg_eq_add]
  have hv0 : ![H2, H3, H4eff] 0 = H2 := rfl
  have hv1 : ![H2, H3, H4eff] 1 = H3 := rfl
  have hv2 : ![H2, H3, H4eff] 2 = H4eff := rfl
  rw [hv0, hv1, hv2, ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.toReal_ofReal (by positivity)]
  ring

private lemma volume_rescaledBodyKu_toReal {F2 F3 F4 : ℝ}
    (h2 : 0 < F2) (h3 : 0 < F3) (h4 : 0 < F4) (K : Set (Fin 3 → ℝ)) :
    (MeasureTheory.volume (rescaledBodyKu F2 F3 F4 K)).toReal =
      (MeasureTheory.volume K).toReal / (F2 * F3 * F4) := by
  let e := diagLinearEquiv3 F2 F3 F4 h2.ne' h3.ne' h4.ne'
  rw [rescaledBodyKu_eq_image F2 F3 F4 h2.ne' h3.ne' h4.ne' K]
  change (MeasureTheory.volume (e.symm.toLinearMap '' K)).toReal = _
  rw [MeasureTheory.Measure.addHaar_image_linearMap]
  have hdet : LinearMap.det e.symm.toLinearMap = (F2 * F3 * F4)⁻¹ := by
    rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 3)), Matrix.det_fin_three]
    have h00 : LinearMap.toMatrix (Pi.basisFun ℝ (Fin 3)) (Pi.basisFun ℝ (Fin 3))
        e.symm.toLinearMap 0 0 = F2⁻¹ := by
      rw [LinearMap.toMatrix_apply]; simp [e, diagLinearEquiv3]
    have h01 : LinearMap.toMatrix (Pi.basisFun ℝ (Fin 3)) (Pi.basisFun ℝ (Fin 3))
        e.symm.toLinearMap 0 1 = 0 := by
      rw [LinearMap.toMatrix_apply]; simp [e, diagLinearEquiv3]
    have h02 : LinearMap.toMatrix (Pi.basisFun ℝ (Fin 3)) (Pi.basisFun ℝ (Fin 3))
        e.symm.toLinearMap 0 2 = 0 := by
      rw [LinearMap.toMatrix_apply]; simp [e, diagLinearEquiv3]
    have h10 : LinearMap.toMatrix (Pi.basisFun ℝ (Fin 3)) (Pi.basisFun ℝ (Fin 3))
        e.symm.toLinearMap 1 0 = 0 := by
      rw [LinearMap.toMatrix_apply]; simp [e, diagLinearEquiv3]
    have h11 : LinearMap.toMatrix (Pi.basisFun ℝ (Fin 3)) (Pi.basisFun ℝ (Fin 3))
        e.symm.toLinearMap 1 1 = F3⁻¹ := by
      rw [LinearMap.toMatrix_apply]; simp [e, diagLinearEquiv3]
    have h12 : LinearMap.toMatrix (Pi.basisFun ℝ (Fin 3)) (Pi.basisFun ℝ (Fin 3))
        e.symm.toLinearMap 1 2 = 0 := by
      rw [LinearMap.toMatrix_apply]; simp [e, diagLinearEquiv3]
    have h20 : LinearMap.toMatrix (Pi.basisFun ℝ (Fin 3)) (Pi.basisFun ℝ (Fin 3))
        e.symm.toLinearMap 2 0 = 0 := by
      rw [LinearMap.toMatrix_apply]; simp [e, diagLinearEquiv3]
    have h21 : LinearMap.toMatrix (Pi.basisFun ℝ (Fin 3)) (Pi.basisFun ℝ (Fin 3))
        e.symm.toLinearMap 2 1 = 0 := by
      rw [LinearMap.toMatrix_apply]; simp [e, diagLinearEquiv3]
    have h22 : LinearMap.toMatrix (Pi.basisFun ℝ (Fin 3)) (Pi.basisFun ℝ (Fin 3))
        e.symm.toLinearMap 2 2 = F4⁻¹ := by
      rw [LinearMap.toMatrix_apply]; simp [e, diagLinearEquiv3]
    rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
    field_simp [h2.ne', h3.ne', h4.ne']
    ring
  rw [hdet, abs_of_pos (by positivity), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), div_eq_inv_mul]

private lemma dualFirstMin_nonneg (Λ : Submodule ℤ (Fin 3 → ℝ)) {K : Set (Fin 3 → ℝ)}
    (hK : IsSymmConvexBody K) : 0 ≤ dualFirstMin Λ K := by
  have h0K : (0 : Fin 3 → ℝ) ∈ K := by
    rcases hK.interior_nonempty with ⟨x, hx⟩
    have hxK : x ∈ K := interior_subset hx
    have hnxK : -x ∈ K := hK.symm x hxK
    have hcomb := hK.convex hxK hnxK (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hzero : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-x) = 0 := by
      ext i; simp
    rwa [hzero] at hcomb
  unfold dualFirstMin
  apply Real.sInf_nonneg
  rintro _ ⟨y, _, rfl⟩
  unfold dualNorm
  have hcont : Continuous (fun x : Fin 3 → ℝ => |dotProduct y x|) := by
    refine continuous_abs.comp ?_
    change Continuous (fun x : Fin 3 → ℝ => ∑ i : Fin 3, y i * x i)
    exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
  have hbdd : BddAbove ((fun x : Fin 3 → ℝ => |dotProduct y x|) '' K) :=
    (hK.isCompact.image hcont).bddAbove
  exact le_csSup hbdd ⟨0, h0K, by simp⟩

private lemma finite_int_mem_compact {K : Set (Fin 3 → ℝ)} (hK : IsCompact K) :
    Set.Finite {u : Fin 3 → ℤ | (fun i => (u i : ℝ)) ∈ K} := by
  rcases hK.isBounded.subset_closedBall (0 : Fin 3 → ℝ) with ⟨R, hR⟩
  let N : ℤ := ⌈max R 0⌉
  have hsub : {u : Fin 3 → ℤ | (fun i => (u i : ℝ)) ∈ K} ⊆
      Set.pi Set.univ (fun _ : Fin 3 => (Finset.Icc (-N) N : Set ℤ)) := by
    intro u hu i _
    have hnorm : ‖(fun j : Fin 3 => (u j : ℝ))‖ ≤ max R 0 := by
      have h1 : ‖(fun j : Fin 3 => (u j : ℝ))‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR hu
      exact h1.trans (le_max_left _ _)
    have hi : |(u i : ℝ)| ≤ max R 0 := by
      simpa [Real.norm_eq_abs] using (pi_norm_le_iff_of_nonneg (le_max_right R 0)).mp hnorm i
    have hiN : |(u i : ℝ)| ≤ (N : ℝ) := hi.trans (Int.le_ceil _)
    rw [abs_le] at hiN
    simp only [Finset.mem_coe, Finset.mem_Icc]
    exact ⟨by exact_mod_cast hiN.1, by exact_mod_cast hiN.2⟩
  exact (Set.Finite.pi fun _ => (Finset.Icc (-N) N).finite_toSet).subset hsub

private lemma ncard_biUnion_finset_le {α β : Type*} [DecidableEq α]
    (s : Finset α) (f : α → Set β) :
    (⋃ a ∈ (s : Set α), f a).ncard ≤ ∑ a ∈ s, (f a).ncard := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert ha]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)

/-!
### Section 4: Core fiber-counting bound (unified for Regimes 1 and 2)
-/

private def L22Prop (C0 : ℝ) : Prop :=
  ∀ (Λ : Submodule ℤ (Fin 3 → ℝ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ],
    (∀ x ∈ Λ, ∃ u : Fin 3 → ℤ, x = fun i => (u i : ℝ)) →
    ∀ (K : Set (Fin 3 → ℝ)), IsSymmConvexBody K →
    ∀ (Q : ℕ), 1 ≤ Q → Squarefree Q →
      (∀ p : ℕ, Nat.Prime p → p ∣ Q → 7 ≤ p) →
      Nat.Coprime Q (Nat.floor (latticeCovolume Λ)) →
    ∀ (F : ℕ → MvPolynomial (Fin 3) ℤ),
      (∀ (p : ℕ) [Fact (Nat.Prime p)], p ∣ Q →
        (∃ d : ℕ, (d = 2 ∨ d = 4 ∨ d = 6) ∧ MvPolynomial.IsHomogeneous (F p) d) ∧
        MvPolynomial.map (Int.castRingHom (ZMod p)) (F p) ≠ 0 ∧
        ∀ L : MvPolynomial (Fin 3) (AlgebraicClosure (ZMod p)),
          L.totalDegree = 1 →
          ¬ L ∣ MvPolynomial.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))
            (MvPolynomial.map (Int.castRingHom (ZMod p)) (F p))) →
      (Set.ncard { u : Fin 3 → ℤ |
          (fun i => (u i : ℝ)) ∈ Λ ∧
          (fun i => (u i : ℝ)) ∈ K ∧
          IsPrimVec u ∧
          ∀ p : ℕ, Nat.Prime p → p ∣ Q → (p : ℤ) ∣ MvPolynomial.eval u (F p) } : ℝ) ≤
        C0 * ((Q : ℝ) ^ 2 + (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-1 / 4 : ℝ) *
          ((if succMinima Λ K 2 ≤ 1 ∧ 1 < succMinima Λ K 3 then
              (MeasureTheory.volume K).toReal / (latticeCovolume Λ * dualFirstMin Λ K)
            else 0) +
           (if succMinima Λ K 3 ≤ 1 then
              (MeasureTheory.volume K).toReal / latticeCovolume Λ
            else 0)))

private lemma core_fiber_bound
    (C0 : ℝ) (hC0_pos : 0 < C0) (hL22 : L22Prop C0)
    (P : ∀ {pair : Rank2Pair}, Rank2Datum pair → Prop)
    (g0 : ℕ) (hg0 : 1 ≤ g0) (S : BadPrimeSpec) (v1 q2 q3 q4 : ℤ)
    (Q : ℕ) (hQ : Q = 1 ∨ Q = S.Q3Star)
    (Kn : Set (Fin 3 → ℝ)) (hKn : IsSymmConvexBody Kn)
    (B2D B3D : ℝ) (hB2D : 0 ≤ B2D) (hB3D : 0 ≤ B3D)
    (hex : ∃ (pair : Rank2Pair) (d : Rank2Datum pair), P d ∧ d.Realizes g0 S v1 q2 q3 q4)
    (hmem : ∀ {pair : Rank2Pair} (d : Rank2Datum pair),
      P d → d.Realizes g0 S v1 q2 q3 q4 → (fun i : Fin 3 => (d.nF i : ℝ)) ∈ Kn)
    (hvol : (MeasureTheory.volume
        (rescaledBodyKu (S.F2 g0 : ℝ) (S.F3 g0 : ℝ) (S.F4 g0 : ℝ) Kn)).toReal /
        ((S.Mmid (q2 * q3 * q4 - v1 ^ 3) : ℝ) ^ 2 * (S.Plin : ℝ)) ≤ B3D)
    (hdual : ∀ (L : RefinedLattice S v1 q2 q3 q4) {pair : Rank2Pair} (d : Rank2Datum pair),
      P d → d.Realizes g0 S v1 q2 q3 q4 →
      intVecToReal d.uF ∈ (L.realLattice : Set (Fin 3 → ℝ)) ∩
        rescaledBodyKu (S.F2 g0 : ℝ) (S.F3 g0 : ℝ) (S.F4 g0 : ℝ) Kn →
      (MeasureTheory.volume
        (rescaledBodyKu (S.F2 g0 : ℝ) (S.F3 g0 : ℝ) (S.F4 g0 : ℝ) Kn)).toReal /
        (latticeCovolume L.realLattice *
          dualFirstMin L.realLattice
            (rescaledBodyKu (S.F2 g0 : ℝ) (S.F3 g0 : ℝ) (S.F4 g0 : ℝ) Kn)) ≤
      2 * ((MeasureTheory.volume
          (rescaledBodyKu (S.F2 g0 : ℝ) (S.F3 g0 : ℝ) (S.F4 g0 : ℝ) Kn)).toReal /
          latticeCovolume L.realLattice) + B2D) :
    let E := {n : ℤ × ℤ × ℤ | ∃ (pair : Rank2Pair) (d : Rank2Datum pair),
      P d ∧ d.Realizes g0 S v1 q2 q3 q4 ∧ d.nVec = n}
    Set.Finite E ∧
      (Set.ncard E : ℝ) ≤
        C0 * (rho3Count (S.Mgood (q2 * q3 * q4 - v1 ^ 3)) (q3 * q2 ^ 2) : ℝ) *
          (3 : ℝ) ^ smallOmega S.Mbad *
          ((Q : ℝ) ^ 2 +
            (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) * B2D +
            (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) * (3 * B3D)) := by
  classical
  dsimp only
  let M1 : ℤ := q2 * q3 * q4 - v1 ^ 3
  let Ku : Set (Fin 3 → ℝ) := rescaledBodyKu (S.F2 g0 : ℝ) (S.F3 g0 : ℝ) (S.F4 g0 : ℝ) Kn
  have hF2_pos : (0 : ℝ) < (S.F2 g0 : ℝ) := Nat.cast_pos.mpr (S.FF_pos hg0 0)
  have hF3_pos : (0 : ℝ) < (S.F3 g0 : ℝ) := Nat.cast_pos.mpr (S.FF_pos hg0 1)
  have hF4_pos : (0 : ℝ) < (S.F4 g0 : ℝ) := Nat.cast_pos.mpr (S.FF_pos hg0 2)
  have hKu : IsSymmConvexBody Ku := isSymmConvexBody_rescaledBodyKu hF2_pos hF3_pos hF4_pos hKn
  have hreal : ∃ (pair : Rank2Pair) (d : Rank2Datum pair), d.Realizes g0 S v1 q2 q3 q4 := by
    rcases hex with ⟨pair, d, _, hd⟩
    exact ⟨pair, d, hd⟩
  obtain ⟨⟨hpos_all, _, hsqf_all, _⟩, H, fam, hH_poly, hfam_card, hfam_lat, hfam_cov⟩ :=
    refined_congruence_lattices g0 S v1 q2 q3 q4 hreal
  have hQ_pos : 1 ≤ Q := by
    rcases hQ with rfl | rfl
    · exact le_rfl
    · exact S.Q3Star_pos
  have hQ_sqf : Squarefree Q := by
    rcases hQ with rfl | rfl
    · exact squarefree_one
    · exact hsqf_all.2.2.2.1
  have hQ_ge7 : ∀ p : ℕ, p.Prime → p ∣ Q → 7 ≤ p := by
    intro p hp hdvd
    rcases hQ with rfl | rfl
    · exact absurd hdvd hp.not_dvd_one
    · have hQ3p : ∀ q ∈ S.primesQ3Star, q.Prime := fun q hq =>
        S.prime_of_mem_primes (Finset.mem_filter.mp hq).1
      have hmemQ : p ∈ S.primesQ3Star := (prime_dvd_finset_prod_primes hQ3p hp).mp hdvd
      exact (Finset.mem_filter.mp hmemQ).2.1
  have hH_Q : ∀ (p : ℕ) [Fact (Nat.Prime p)], p ∣ Q →
      (∃ d : ℕ, (d = 2 ∨ d = 4 ∨ d = 6) ∧ MvPolynomial.IsHomogeneous (H p) d) ∧
      MvPolynomial.map (Int.castRingHom (ZMod p)) (H p) ≠ 0 ∧
      ∀ L : MvPolynomial (Fin 3) (AlgebraicClosure (ZMod p)),
        L.totalDegree = 1 →
        ¬ L ∣ MvPolynomial.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))
          (MvPolynomial.map (Int.castRingHom (ZMod p)) (H p)) := by
    intro p hp hdvd
    rcases hQ with rfl | rfl
    · exact absurd hdvd hp.out.not_dvd_one
    · exact hH_poly p hdvd
  let U : RefinedLattice S v1 q2 q3 q4 → Set (Fin 3 → ℤ) := fun L =>
    {u : Fin 3 → ℤ |
      (fun i => (u i : ℝ)) ∈ L.realLattice ∧
      (fun i => (u i : ℝ)) ∈ Ku ∧
      IsPrimVec u ∧
      ∀ p : ℕ, p.Prime → p ∣ Q → (p : ℤ) ∣ MvPolynomial.eval u (H p)}
  let fam_ne : Finset (RefinedLattice S v1 q2 q3 q4) :=
    fam.filter (fun L => ∃ (pair : Rank2Pair) (d : Rank2Datum pair),
      P d ∧ d.Realizes g0 S v1 q2 q3 q4 ∧ d.uF ∈ L.lattice)
  let scaleF : (Fin 3 → ℤ) → ℤ × ℤ × ℤ := fun u =>
    ((S.F2 g0 : ℤ) * u 0, (S.F3 g0 : ℤ) * u 1, (S.F4 g0 : ℤ) * u 2)
  have hu_mem_Ku : ∀ {pair : Rank2Pair} (d : Rank2Datum pair),
      P d → d.Realizes g0 S v1 q2 q3 q4 → (fun i : Fin 3 => (d.uF i : ℝ)) ∈ Ku := by
    intro pair d hPd hd
    have hmul0 : (S.F2 g0 : ℤ) * d.uF 0 = d.n2 := by
      have h := datum_FF_mul_uF d hd.1 0
      rwa [Rank2Datum.FF_zero, Rank2Datum.F2, hd.2.1, hd.2.2.1] at h
    have hmul1 : (S.F3 g0 : ℤ) * d.uF 1 = d.n3 := by
      have h := datum_FF_mul_uF d hd.1 1
      rwa [Rank2Datum.FF_one, Rank2Datum.F3, hd.2.1, hd.2.2.1] at h
    have hmul2 : (S.F4 g0 : ℤ) * d.uF 2 = d.n4 := by
      have h := datum_FF_mul_uF d hd.1 2
      rwa [Rank2Datum.FF_two, Rank2Datum.F4, hd.2.1, hd.2.2.1] at h
    have heq : ![(S.F2 g0 : ℝ) * (d.uF 0 : ℝ), (S.F3 g0 : ℝ) * (d.uF 1 : ℝ),
        (S.F4 g0 : ℝ) * (d.uF 2 : ℝ)] = (fun i : Fin 3 => (d.nF i : ℝ)) := by
      ext i
      rcases i with ⟨_ | _ | n, hi⟩
      · change (S.F2 g0 : ℝ) * (d.uF 0 : ℝ) = (d.n2 : ℝ)
        exact_mod_cast hmul0
      · change (S.F3 g0 : ℝ) * (d.uF 1 : ℝ) = (d.n3 : ℝ)
        exact_mod_cast hmul1
      · have hn : n = 0 := by omega
        subst hn
        change (S.F4 g0 : ℝ) * (d.uF 2 : ℝ) = (d.n4 : ℝ)
        exact_mod_cast hmul2
    change ![(S.F2 g0 : ℝ) * (d.uF 0 : ℝ), (S.F3 g0 : ℝ) * (d.uF 1 : ℝ),
        (S.F4 g0 : ℝ) * (d.uF 2 : ℝ)] ∈ Kn
    rw [heq]
    exact hmem d hPd hd
  have hE_sub :
      {n : ℤ × ℤ × ℤ | ∃ (pair : Rank2Pair) (d : Rank2Datum pair),
        P d ∧ d.Realizes g0 S v1 q2 q3 q4 ∧ d.nVec = n} ⊆
      scaleF '' (⋃ L ∈ (fam_ne : Set (RefinedLattice S v1 q2 q3 q4)), U L) := by
    rintro n ⟨pair, d, hPd, hd, rfl⟩
    obtain ⟨hprim, ⟨L, hLfam, huL⟩, hH_eval⟩ := hfam_cov pair d hd
    refine ⟨d.uF, ?_, ?_⟩
    · refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨hLfam, pair, d, hPd, hd, huL⟩) ?_
      refine ⟨Submodule.mem_map_of_mem huL, hu_mem_Ku d hPd hd, hprim, ?_⟩
      intro p hp hdvdQ
      rcases hQ with rfl | rfl
      · exact absurd hdvdQ hp.not_dvd_one
      · exact hH_eval p hp hdvdQ
    · have hmul0 : (S.F2 g0 : ℤ) * d.uF 0 = d.n2 := by
        have h := datum_FF_mul_uF d hd.1 0
        rwa [Rank2Datum.FF_zero, Rank2Datum.F2, hd.2.1, hd.2.2.1] at h
      have hmul1 : (S.F3 g0 : ℤ) * d.uF 1 = d.n3 := by
        have h := datum_FF_mul_uF d hd.1 1
        rwa [Rank2Datum.FF_one, Rank2Datum.F3, hd.2.1, hd.2.2.1] at h
      have hmul2 : (S.F4 g0 : ℤ) * d.uF 2 = d.n4 := by
        have h := datum_FF_mul_uF d hd.1 2
        rwa [Rank2Datum.FF_two, Rank2Datum.F4, hd.2.1, hd.2.2.1] at h
      exact Prod.ext hmul0 (Prod.ext hmul1 hmul2)
  have hU_fin : ∀ L : RefinedLattice S v1 q2 q3 q4, (U L).Finite := fun L =>
    (finite_int_mem_compact hKu.isCompact).subset fun u hu => hu.2.1
  have hunion_fin : (⋃ L ∈ (fam_ne : Set (RefinedLattice S v1 q2 q3 q4)), U L).Finite :=
    fam_ne.finite_toSet.biUnion fun L _ => hU_fin L
  have hE_fin : Set.Finite {n : ℤ × ℤ × ℤ | ∃ (pair : Rank2Pair) (d : Rank2Datum pair),
      P d ∧ d.Realizes g0 S v1 q2 q3 q4 ∧ d.nVec = n} :=
    (hunion_fin.image scaleF).subset hE_sub
  refine ⟨hE_fin, ?_⟩
  let B_lat : ℝ := C0 * ((Q : ℝ) ^ 2 +
    (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) * B2D +
    (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) * (3 * B3D))
  have hB_lat_nonneg : 0 ≤ B_lat := by
    dsimp only [B_lat]
    have hq_nonneg : 0 ≤ (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
    have h1 : 0 ≤ (Q : ℝ) ^ 2 := by positivity
    have h2 : 0 ≤ (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) * B2D :=
      mul_nonneg hq_nonneg hB2D
    have h3 : 0 ≤ (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) * (3 * B3D) :=
      mul_nonneg hq_nonneg (by linarith)
    exact mul_nonneg hC0_pos.le (by linarith)
  have hUL_bound : ∀ L ∈ fam_ne, ((U L).ncard : ℝ) ≤ B_lat := by
    intro L hLne
    obtain ⟨hLfam, pair, d, hPd, hd, huL⟩ := Finset.mem_filter.mp hLne
    obtain ⟨_, hdisc, hlat, hidx, hcov, hcopQ3, _⟩ := hfam_lat L hLfam
    let : DiscreteTopology L.realLattice := hdisc
    let : IsZLattice ℝ L.realLattice := hlat
    have hlat_int : ∀ x ∈ L.realLattice, ∃ u : Fin 3 → ℤ, x = fun i => (u i : ℝ) := by
      rintro x ⟨u, _, rfl⟩
      exact ⟨u, rfl⟩
    have hfloor : Nat.floor (latticeCovolume L.realLattice) = L.lattice.toAddSubgroup.index := by
      rw [hcov, hidx]
      have hcast : (S.Mmid M1 : ℝ) ^ 2 * (S.Plin : ℝ) = (((S.Mmid M1) ^ 2 * S.Plin : ℕ) : ℝ) := by
        push_cast; rfl
      rw [hcast, Nat.floor_natCast]
    have hQ_cop : Nat.Coprime Q (Nat.floor (latticeCovolume L.realLattice)) := by
      rw [hfloor]
      rcases hQ with rfl | rfl
      · exact Nat.coprime_one_left _
      · exact hcopQ3
    have hstep := hL22 L.realLattice hlat_int Ku hKu Q hQ_pos hQ_sqf hQ_ge7 hQ_cop H hH_Q
    have hcov_pos : 0 < latticeCovolume L.realLattice := by
      rw [hcov]
      have h1 : (0 : ℝ) < (S.Mmid M1 : ℝ) := Nat.cast_pos.mpr hpos_all.1
      have h2 : (0 : ℝ) < (S.Plin : ℝ) := Nat.cast_pos.mpr S.Plin_pos
      positivity
    have hdual_nonneg : 0 ≤ dualFirstMin L.realLattice Ku :=
      dualFirstMin_nonneg L.realLattice hKu
    have hterm2_nonneg :
        0 ≤ (MeasureTheory.volume Ku).toReal /
          (latticeCovolume L.realLattice * dualFirstMin L.realLattice Ku) :=
      div_nonneg ENNReal.toReal_nonneg (mul_nonneg hcov_pos.le hdual_nonneg)
    have hterm3_nonneg :
        0 ≤ (MeasureTheory.volume Ku).toReal / latticeCovolume L.realLattice :=
      div_nonneg ENNReal.toReal_nonneg hcov_pos.le
    have hite2 : (if succMinima L.realLattice Ku 2 ≤ 1 ∧ 1 < succMinima L.realLattice Ku 3 then
          (MeasureTheory.volume Ku).toReal /
            (latticeCovolume L.realLattice * dualFirstMin L.realLattice Ku)
        else 0) ≤
        (MeasureTheory.volume Ku).toReal /
          (latticeCovolume L.realLattice * dualFirstMin L.realLattice Ku) := by
      split_ifs <;> [exact le_rfl; exact hterm2_nonneg]
    have hite3 : (if succMinima L.realLattice Ku 3 ≤ 1 then
          (MeasureTheory.volume Ku).toReal / latticeCovolume L.realLattice
        else 0) ≤
        (MeasureTheory.volume Ku).toReal / latticeCovolume L.realLattice := by
      split_ifs <;> [exact le_rfl; exact hterm3_nonneg]
    have hd_inter : intVecToReal d.uF ∈ (L.realLattice : Set (Fin 3 → ℝ)) ∩ Ku :=
      ⟨Submodule.mem_map_of_mem huL, hu_mem_Ku d hPd hd⟩
    have hdual_le := hdual L d hPd hd hd_inter
    have hvol_le : (MeasureTheory.volume Ku).toReal / latticeCovolume L.realLattice ≤ B3D := by
      rw [hcov]; exact hvol
    have hsum_le :
        (if succMinima L.realLattice Ku 2 ≤ 1 ∧ 1 < succMinima L.realLattice Ku 3 then
          (MeasureTheory.volume Ku).toReal /
            (latticeCovolume L.realLattice * dualFirstMin L.realLattice Ku)
        else 0) +
        (if succMinima L.realLattice Ku 3 ≤ 1 then
          (MeasureTheory.volume Ku).toReal / latticeCovolume L.realLattice
        else 0) ≤ B2D + 3 * B3D := by
      linarith
    have hexp_eq : (-1 / 4 : ℝ) = -(1 / 4 : ℝ) := by ring
    have hq_nonneg : 0 ≤ (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
    calc ((U L).ncard : ℝ)
        ≤ C0 * ((Q : ℝ) ^ 2 + (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) *
            ((if succMinima L.realLattice Ku 2 ≤ 1 ∧ 1 < succMinima L.realLattice Ku 3 then
                (MeasureTheory.volume Ku).toReal /
                  (latticeCovolume L.realLattice * dualFirstMin L.realLattice Ku)
              else 0) +
             (if succMinima L.realLattice Ku 3 ≤ 1 then
                (MeasureTheory.volume Ku).toReal / latticeCovolume L.realLattice
              else 0))) := by simpa only [hexp_eq] using hstep
      _ ≤ C0 * ((Q : ℝ) ^ 2 + (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) *
            (B2D + 3 * B3D)) :=
          mul_le_mul_of_nonneg_left
            (add_le_add_right (mul_le_mul_of_nonneg_left hsum_le hq_nonneg) _) hC0_pos.le
      _ = B_lat := by dsimp only [B_lat]; ring
  have hncard_nat :
      Set.ncard {n : ℤ × ℤ × ℤ | ∃ (pair : Rank2Pair) (d : Rank2Datum pair),
          P d ∧ d.Realizes g0 S v1 q2 q3 q4 ∧ d.nVec = n} ≤
      ∑ L ∈ fam_ne, (U L).ncard := by
    calc Set.ncard _
        ≤ Set.ncard (scaleF '' (⋃ L ∈ (fam_ne : Set (RefinedLattice S v1 q2 q3 q4)), U L)) :=
          Set.ncard_le_ncard hE_sub (hunion_fin.image scaleF)
      _ ≤ Set.ncard (⋃ L ∈ (fam_ne : Set (RefinedLattice S v1 q2 q3 q4)), U L) :=
          Set.ncard_image_le hunion_fin
      _ ≤ ∑ L ∈ fam_ne, (U L).ncard := ncard_biUnion_finset_le fam_ne U
  have hcard_le : (fam_ne.card : ℝ) ≤
      (rho3Count (S.Mgood M1) (q3 * q2 ^ 2) : ℝ) * (3 : ℝ) ^ smallOmega S.Mbad := by
    have hnat : fam_ne.card ≤ rho3Count (S.Mgood M1) (q3 * q2 ^ 2) * 3 ^ smallOmega S.Mbad :=
      (Finset.card_filter_le _ _).trans hfam_card
    exact_mod_cast hnat
  calc (Set.ncard {n : ℤ × ℤ × ℤ | ∃ (pair : Rank2Pair) (d : Rank2Datum pair),
          P d ∧ d.Realizes g0 S v1 q2 q3 q4 ∧ d.nVec = n} : ℝ)
      ≤ ∑ L ∈ fam_ne, ((U L).ncard : ℝ) := by exact_mod_cast hncard_nat
    _ ≤ ∑ _L ∈ fam_ne, B_lat := Finset.sum_le_sum hUL_bound
    _ = (fam_ne.card : ℝ) * B_lat := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((rho3Count (S.Mgood M1) (q3 * q2 ^ 2) : ℝ) * (3 : ℝ) ^ smallOmega S.Mbad) * B_lat :=
        mul_le_mul_of_nonneg_right hcard_le hB_lat_nonneg
    _ = C0 * (rho3Count (S.Mgood M1) (q3 * q2 ^ 2) : ℝ) * (3 : ℝ) ^ smallOmega S.Mbad *
          ((Q : ℝ) ^ 2 +
            (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) * B2D +
            (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) * (3 * B3D)) := by
        dsimp only [B_lat]; ring

/-!
### Section 5: Positivity helpers, Regime 1 and Regime 2 lemmas, and `master_fiber_bound`
-/

private lemma boxR1_scales_pos (b : BoxR1) :
    0 < (b.Y1 : ℝ) ∧ 0 < (b.Y2 : ℝ) ∧ 0 < (b.Y3 : ℝ) ∧ 0 < (b.Y4 : ℝ) ∧
    0 < (b.V : ℝ) ∧ 0 < (b.Q2' : ℝ) ∧ 0 < (b.Q3' : ℝ) ∧ 0 < (b.Q4' : ℝ) ∧
    0 < (b.M : ℝ) ∧ 0 < (b.H2 : ℝ) ∧ 0 < (b.H3 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [BoxR1.Y1, BoxR1.Y2, BoxR1.Y3, BoxR1.Y4, BoxR1.V, BoxR1.Q2', BoxR1.Q3', BoxR1.Q4',
      BoxR1.M, BoxR1.H2, BoxR1.H3]

private lemma boxR1_H4eff_pos (b : BoxR1) : 0 < b.H4eff := by
  obtain ⟨_, hY2, hY3, _, hV, hQ2', hQ3', _, hM, hH2, hH3⟩ := boxR1_scales_pos b
  unfold BoxR1.H4eff
  exact lt_min (by positivity) (lt_min (by positivity) (by positivity))

private lemma median3_pos {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < median3 x y z :=
  lt_of_lt_of_le (lt_min hx hy) (le_max_left _ _)

private lemma boxR2_Dmid_pos (b : BoxR2) : 0 < b.Dmid := by
  obtain ⟨_, hY2, hY3, hY4, hV, _, _, _, hM, hH2, hH3⟩ := boxR1_scales_pos b.toBoxR1
  have hH4 : 0 < (b.H4 : ℝ) := by simp [BoxR2.H4]
  have hd2 : 0 < boxDelta (b.Y2 : ℝ) (b.V : ℝ) (b.M : ℝ) (b.H2 : ℝ) := by
    unfold boxDelta; positivity
  have hd3 : 0 < boxDelta (b.Y3 : ℝ) (b.V : ℝ) (b.M : ℝ) (b.H3 : ℝ) := by
    unfold boxDelta; positivity
  have hdmid : 0 < boxDeltaMid (b.Y2 : ℝ) (b.Y3 : ℝ) (b.Y4 : ℝ) (b.V : ℝ) (b.M : ℝ)
      (b.H2 : ℝ) (b.H3 : ℝ) (b.H4 : ℝ) := median3_pos hd2 hd3
  unfold BoxR2.Dmid boxDmid
  split_ifs
  · norm_num
  · exact inv_pos.mpr hdmid

private lemma boxR2_Wmid_pos (b : BoxR2) : 0 < b.Wmid := by
  obtain ⟨_, hY2, hY3, _, _, _, _, _, _, hH2, hH3⟩ := boxR1_scales_pos b.toBoxR1
  have hw2 : 0 < boxW (b.Y2 : ℝ) (b.H2 : ℝ) := by unfold boxW; positivity
  have hw3 : 0 < boxW (b.Y3 : ℝ) (b.H3 : ℝ) := by unfold boxW; positivity
  exact median3_pos hw2 hw3

private lemma int_abs_mem_Ico {x : ℤ} {a : ℕ} (hlo : a ≤ x.natAbs) (hhi : x.natAbs < 2 * a) :
    |(x : ℝ)| ∈ Set.Ico (a : ℝ) (2 * (a : ℝ)) := by
  have habs : |(x : ℝ)| = (x.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [habs]
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

private lemma int_mem_Ico {x : ℤ} {a : ℕ} (hlo : (a : ℤ) ≤ x) (hhi : x < 2 * (a : ℤ)) :
    (x : ℝ) ∈ Set.Ico (a : ℝ) (2 * (a : ℝ)) :=
  ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

private lemma nat_mem_Ico {x a : ℕ} (hlo : a ≤ x) (hhi : x < 2 * a) :
    (x : ℝ) ∈ Set.Ico (a : ℝ) (2 * (a : ℝ)) :=
  ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

private lemma master_fiber_bound_R1
    (C0 : ℝ) (hC0_pos : 0 < C0) (hL22 : L22Prop C0)
    (B : ℝ) (hB : 2 ≤ B) (b1 : BoxR1)
    (v1 q2 q3 q4 : ℤ)
    (hv1_lo : (b1.V : ℤ) ≤ v1) (hv1_hi : v1 < 2 * (b1.V : ℤ))
    (hq2_lo : b1.Q2' ≤ q2.natAbs) (hq2_hi : q2.natAbs < 2 * b1.Q2')
    (hq3_lo : b1.Q3' ≤ q3.natAbs) (hq3_hi : q3.natAbs < 2 * b1.Q3')
    (hq4_lo : b1.Q4' ≤ q4.natAbs) (hq4_hi : q4.natAbs < 2 * b1.Q4')
    (hM_lo : b1.M ≤ (q2 * q3 * q4 - v1 ^ 3).natAbs)
    (hM_hi : (q2 * q3 * q4 - v1 ^ 3).natAbs < 2 * b1.M)
    (g0 : ℕ) (hg0 : 1 ≤ g0) (S : BadPrimeSpec) (Q : ℕ) (hQ : Q = 1 ∨ Q = S.Q3Star) :
    Set.Finite
      {n : ℤ × ℤ × ℤ | ∃ (p : Rank2Pair) (d : Rank2Datum p),
        RealizesBoxR1 B b1 d ∧ d.Realizes g0 S v1 q2 q3 q4 ∧ d.nVec = n} ∧
      (Set.ncard
        {n : ℤ × ℤ × ℤ | ∃ (p : Rank2Pair) (d : Rank2Datum p),
          RealizesBoxR1 B b1 d ∧ d.Realizes g0 S v1 q2 q3 q4 ∧ d.nVec = n} : ℝ) ≤
        460800 * C0 * (rho3Count (S.Mgood (q2 * q3 * q4 - v1 ^ 3)) (q3 * q2 ^ 2) : ℝ) *
          (3 : ℝ) ^ (smallOmega S.Mbad) *
          ((Q : ℝ) ^ 2 +
            (7 : ℝ) ^ (smallOmega Q) * (Q : ℝ) ^ (-(1 / 4 : ℝ)) *
              (b1.A1_2D / ((b1.V : ℝ) * (b1.M : ℝ))) *
              ((S.Mbad : ℝ) /
                ((g0 : ℝ) *
                  (∏ p ∈ S.primes,
                    (p : ℝ) ^ ((S.tau p).s2 - (S.tau p).a +
                      (if p ∣ S.Plin then (1 : ℕ) else 0))))) +
            (7 : ℝ) ^ (smallOmega Q) * (Q : ℝ) ^ (-(1 / 4 : ℝ)) *
              (b1.A1_3D / ((b1.V : ℝ) * (b1.M : ℝ))) *
              ((S.Mbad : ℝ) /
                ((g0 : ℝ) ^ 3 *
                  (∏ p ∈ S.primes,
                    (p : ℝ) ^ ((S.tau p).s3 - ((S.tau p).a : ℤ) +
                      (if p ∣ S.Plin then (1 : ℤ) else 0)))))) := by
  let M1 : ℤ := q2 * q3 * q4 - v1 ^ 3
  let P2 : ℝ := ∏ p ∈ S.primes,
    (p : ℝ) ^ ((S.tau p).s2 - (S.tau p).a + (if p ∣ S.Plin then (1 : ℕ) else 0))
  let P3 : ℝ := ∏ p ∈ S.primes,
    (p : ℝ) ^ ((S.tau p).s3 - ((S.tau p).a : ℤ) + (if p ∣ S.Plin then (1 : ℤ) else 0))
  let T2D : ℝ := (b1.A1_2D / ((b1.V : ℝ) * (b1.M : ℝ))) * ((S.Mbad : ℝ) / ((g0 : ℝ) * P2))
  let T3D : ℝ := (b1.A1_3D / ((b1.V : ℝ) * (b1.M : ℝ))) * ((S.Mbad : ℝ) / ((g0 : ℝ) ^ 3 * P3))
  obtain ⟨hY1, hY2, hY3, hY4, hV, hQ2', hQ3', hQ4', hM, hH2, hH3⟩ := boxR1_scales_pos b1
  have hH4eff : 0 < b1.H4eff := boxR1_H4eff_pos b1
  have hP2_pos : 0 < P2 := badPrimeSpec_prod2_pos S
  have hP3_pos : 0 < P3 := badPrimeSpec_prod3_pos S
  have hA1_2D_nonneg : 0 ≤ b1.A1_2D := by unfold BoxR1.A1_2D; positivity
  have hA1_3D_nonneg : 0 ≤ b1.A1_3D := by unfold BoxR1.A1_3D; positivity
  have hT2D_nonneg : 0 ≤ T2D := by dsimp only [T2D]; positivity
  have hT3D_nonneg : 0 ≤ T3D := by dsimp only [T3D]; positivity
  by_cases hex : ∃ (p : Rank2Pair) (d : Rank2Datum p),
      RealizesBoxR1 B b1 d ∧ d.Realizes g0 S v1 q2 q3 q4
  · rcases hex with ⟨p0, d0, hrb0, hd0⟩
    obtain ⟨hMbad_mul, hMgood_pos⟩ := realizes_Mbad_mul_Mgood hd0
    have hM_nat : 0 < b1.M := by exact_mod_cast hM
    have hF2_pos : (0 : ℝ) < (S.F2 g0 : ℝ) := Nat.cast_pos.mpr (S.FF_pos hg0 0)
    have hF3_pos : (0 : ℝ) < (S.F3 g0 : ℝ) := Nat.cast_pos.mpr (S.FF_pos hg0 1)
    have hF4_pos : (0 : ℝ) < (S.F4 g0 : ℝ) := Nat.cast_pos.mpr (S.FF_pos hg0 2)
    let Kn := regime1BoxKn (b1.H2 : ℝ) (b1.H3 : ℝ) b1.H4eff
    have hKn : IsSymmConvexBody Kn := isSymmConvexBody_regime1BoxKn hH2 hH3 hH4eff
    have hmem : ∀ {p : Rank2Pair} (d : Rank2Datum p),
        RealizesBoxR1 B b1 d → d.Realizes g0 S v1 q2 q3 q4 →
        (fun i : Fin 3 => (d.nF i : ℝ)) ∈ Kn := by
      intro p d hrb _
      rcases hrb with ⟨hDlo, hDhi, hnd, hbox, hn32, hn43, _⟩
      have hdi := datum_dyadic_norm_ineq d hB hnd hDlo hDhi rfl
      have hn2 : |(d.n2 : ℝ)| < 2 * (b1.H2 : ℝ) := by
        have := (hdi.1.2.2.2.2.2 0).2
        have hH2eq : d.toBoxR2.H2 = b1.H2 := congrArg BoxR1.H2 hbox
        rw [BoxR2.HF_zero, hH2eq, Rank2Datum.nF_zero] at this
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        exact_mod_cast this
      have hn3 : |(d.n3 : ℝ)| < 2 * (b1.H3 : ℝ) := by
        have := (hdi.1.2.2.2.2.2 1).2
        have hH3eq : d.toBoxR2.H3 = b1.H3 := congrArg BoxR1.H3 hbox
        rw [BoxR2.HF_one, hH3eq, Rank2Datum.nF_one] at this
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        exact_mod_cast this
      have hn4 : |(d.n4 : ℝ)| < b1.H4eff := by
        have := (hdi.2.2.2 hn32 hn43).2.2.2
        have hHeff : d.toBoxR2.H4eff = b1.H4eff := congrArg BoxR1.H4eff hbox
        rw [hHeff] at this
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        exact this
      rw [abs_lt] at hn2 hn3 hn4
      change (d.n2 : ℝ) ∈ Set.Icc (-(2 * (b1.H2 : ℝ))) (2 * (b1.H2 : ℝ)) ∧
        (d.n3 : ℝ) ∈ Set.Icc (-(2 * (b1.H3 : ℝ))) (2 * (b1.H3 : ℝ)) ∧
        (d.n4 : ℝ) ∈ Set.Icc (-(2 * b1.H4eff)) (2 * b1.H4eff)
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hvol : (MeasureTheory.volume
        (rescaledBodyKu (S.F2 g0 : ℝ) (S.F3 g0 : ℝ) (S.F4 g0 : ℝ) Kn)).toReal /
        ((S.Mmid M1 : ℝ) ^ 2 * (S.Plin : ℝ)) ≤ 64 * T3D := by
      rw [volume_rescaledBodyKu_toReal hF2_pos hF3_pos hF4_pos,
        volume_regime1BoxKn_toReal hH2 hH3 hH4eff, div_div]
      have hHprod : (b1.H2 : ℝ) * (b1.H3 : ℝ) * b1.H4eff =
          ((b1.M : ℝ) / (b1.V : ℝ)) * b1.A1_3D := by
        unfold BoxR1.A1_3D
        field_simp [hV.ne', hM.ne']
      have h3D_le := badPrimeSpec_3D_factor_le S g0 b1.M M1 hg0 hM_nat hM_lo hMbad_mul hMgood_pos
      calc 64 * (b1.H2 : ℝ) * (b1.H3 : ℝ) * b1.H4eff /
            ((S.F2 g0 : ℝ) * (S.F3 g0 : ℝ) * (S.F4 g0 : ℝ) *
              ((S.Mmid M1 : ℝ) ^ 2 * (S.Plin : ℝ)))
          = (64 * (b1.A1_3D / (b1.V : ℝ))) *
              ((b1.M : ℝ) / ((S.F2 g0 : ℝ) * (S.F3 g0 : ℝ) * (S.F4 g0 : ℝ) *
                ((S.Mmid M1 : ℝ) ^ 2 * (S.Plin : ℝ)))) := by
              have : 64 * (b1.H2 : ℝ) * (b1.H3 : ℝ) * b1.H4eff =
                  64 * ((b1.M : ℝ) / (b1.V : ℝ)) * b1.A1_3D := by linarith [hHprod]
              rw [this]; ring
        _ ≤ (64 * (b1.A1_3D / (b1.V : ℝ))) *
              ((1 / (b1.M : ℝ)) * ((S.Mbad : ℝ) / ((g0 : ℝ) ^ 3 * P3))) :=
              mul_le_mul_of_nonneg_left h3D_le (by positivity)
        _ = 64 * T3D := by dsimp only [T3D]; ring
    have hdual : ∀ (L : RefinedLattice S v1 q2 q3 q4) {p : Rank2Pair} (d : Rank2Datum p),
        RealizesBoxR1 B b1 d → d.Realizes g0 S v1 q2 q3 q4 →
        intVecToReal d.uF ∈ (L.realLattice : Set (Fin 3 → ℝ)) ∩
          rescaledBodyKu (S.F2 g0 : ℝ) (S.F3 g0 : ℝ) (S.F4 g0 : ℝ) Kn →
        (MeasureTheory.volume
          (rescaledBodyKu (S.F2 g0 : ℝ) (S.F3 g0 : ℝ) (S.F4 g0 : ℝ) Kn)).toReal /
          (latticeCovolume L.realLattice *
            dualFirstMin L.realLattice
              (rescaledBodyKu (S.F2 g0 : ℝ) (S.F3 g0 : ℝ) (S.F4 g0 : ℝ) Kn)) ≤
        2 * ((MeasureTheory.volume
            (rescaledBodyKu (S.F2 g0 : ℝ) (S.F3 g0 : ℝ) (S.F4 g0 : ℝ) Kn)).toReal /
            latticeCovolume L.realLattice) + 64 * Real.sqrt 10 * T2D := by
      intro L p d hrb hd hinter
      rcases hrb with ⟨hDlo, hDhi, hnd, hbox, hn32, hn43, _⟩
      have hdi := datum_dyadic_norm_ineq d hB hnd hDlo hDhi rfl
      have hY1_eq : d.toBoxR2.Y1 = b1.Y1 := congrArg BoxR1.Y1 hbox
      have hY2_eq : d.toBoxR2.Y2 = b1.Y2 := congrArg BoxR1.Y2 hbox
      have hY3_eq : d.toBoxR2.Y3 = b1.Y3 := congrArg BoxR1.Y3 hbox
      have hY4_eq : d.toBoxR2.Y4 = b1.Y4 := congrArg BoxR1.Y4 hbox
      have hH2_eq : d.toBoxR2.H2 = b1.H2 := congrArg BoxR1.H2 hbox
      have hH3_eq : d.toBoxR2.H3 = b1.H3 := congrArg BoxR1.H3 hbox
      have hHeff_eq : d.toBoxR2.H4eff = b1.H4eff := congrArg BoxR1.H4eff hbox
      have hy1 : (d.y1 : ℝ) ∈ Set.Ico (b1.Y1 : ℝ) (2 * (b1.Y1 : ℝ)) := by
        have := hdi.1.1; rw [hY1_eq] at this; exact nat_mem_Ico this.1 this.2
      have hy2 : (d.y2 : ℝ) ∈ Set.Ico (b1.Y2 : ℝ) (2 * (b1.Y2 : ℝ)) := by
        have := hdi.1.2.1 0; rw [BoxR1.YF_zero, hY2_eq, Rank2Datum.yF_zero] at this
        exact nat_mem_Ico this.1 this.2
      have hy3 : (d.y3 : ℝ) ∈ Set.Ico (b1.Y3 : ℝ) (2 * (b1.Y3 : ℝ)) := by
        have := hdi.1.2.1 1; rw [BoxR1.YF_one, hY3_eq, Rank2Datum.yF_one] at this
        exact nat_mem_Ico this.1 this.2
      have hy4 : (d.y4 : ℝ) ∈ Set.Ico (b1.Y4 : ℝ) (2 * (b1.Y4 : ℝ)) := by
        have := hdi.1.2.1 2; rw [BoxR1.YF_two, hY4_eq, Rank2Datum.yF_two] at this
        exact nat_mem_Ico this.1 this.2
      have hn2 : |(d.n2 : ℝ)| ∈ Set.Ico (b1.H2 : ℝ) (2 * (b1.H2 : ℝ)) := by
        have := hdi.1.2.2.2.2.2 0; rw [BoxR2.HF_zero, hH2_eq, Rank2Datum.nF_zero] at this
        exact int_abs_mem_Ico this.1 this.2
      have hn3 : |(d.n3 : ℝ)| ∈ Set.Ico (b1.H3 : ℝ) (2 * (b1.H3 : ℝ)) := by
        have := hdi.1.2.2.2.2.2 1; rw [BoxR2.HF_one, hH3_eq, Rank2Datum.nF_one] at this
        exact int_abs_mem_Ico this.1 this.2
      have hn4 : |(d.n4 : ℝ)| ∈ Set.Ico (1 : ℝ) b1.H4eff := by
        have h1 := (hdi.2.2.2 hn32 hn43).2.2.1
        have h2 := (hdi.2.2.2 hn32 hn43).2.2.2
        rw [hHeff_eq] at h2
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        exact ⟨by exact_mod_cast h1, h2⟩
      have hB2_pos : 0 < B ^ 2 := by positivity
      have hY21 : (b1.Y2 : ℝ) ≤ (b1.Y1 : ℝ) := by
        have := hdi.2.1.1 0; rw [BoxR1.YF_zero, hY2_eq, hY1_eq] at this
        exact (div_le_div_iff_of_pos_right hB2_pos).mp this
      have hY31 : (b1.Y3 : ℝ) ≤ (b1.Y1 : ℝ) := by
        have := hdi.2.1.1 1; rw [BoxR1.YF_one, hY3_eq, hY1_eq] at this
        exact (div_le_div_iff_of_pos_right hB2_pos).mp this
      have hY41 : (b1.Y4 : ℝ) ≤ (b1.Y1 : ℝ) := by
        have := hdi.2.1.1 2; rw [BoxR1.YF_two, hY4_eq, hY1_eq] at this
        exact (div_le_div_iff_of_pos_right hB2_pos).mp this
      have hHeff_le : b1.H4eff ≤ 2 * (b1.H3 : ℝ) := min_le_left _ _
      have h64 := (refined_dual_min_bounds (b1.Y1 : ℝ) (b1.Y2 : ℝ) (b1.Y3 : ℝ) (b1.Y4 : ℝ)
        (b1.V : ℝ) (b1.Q2' : ℝ) (b1.Q3' : ℝ) (b1.Q4' : ℝ) (b1.M : ℝ) (b1.H2 : ℝ) (b1.H3 : ℝ)
        hY1 hY2 hY3 hY4 hV hQ2' hQ3' hQ4' hM hH2 hH3 g0 S v1 q2 q3 q4
        (int_mem_Ico hv1_lo hv1_hi) (int_abs_mem_Ico hq2_lo hq2_hi)
        (int_abs_mem_Ico hq3_lo hq3_hi) (int_abs_mem_Ico hq4_lo hq4_hi)
        (int_abs_mem_Ico hM_lo hM_hi) L d hd hy1 hy2 hy3 hy4).2
        b1.H4eff hH4eff hHeff_le hinter hn2 hn3 hn4 hY21 hY31 hY41
      have h2D_le := badPrimeSpec_2D_factor_le S g0 b1.M M1 hg0 hM_nat hM_lo hMbad_mul hMgood_pos
      have htail :
          64 * Real.sqrt 10 * (b1.H3 : ℝ) * Real.sqrt (b1.Y2 : ℝ) *
            ((1 : ℝ) / ((g0 : ℝ) * (S.Mgood M1 : ℝ)) *
              ∏ p ∈ S.primes,
                (p : ℝ) ^ (-(((S.tau p).fMid + (S.tau p).extra + (S.tau p).eMid +
                  (if p ∣ S.Plin then (1 : ℕ) else 0) : ℕ) : ℤ))) ≤
          64 * Real.sqrt 10 * T2D := by
        calc _ ≤ 64 * Real.sqrt 10 * (b1.H3 : ℝ) * Real.sqrt (b1.Y2 : ℝ) *
              ((1 / (b1.M : ℝ)) * ((S.Mbad : ℝ) / ((g0 : ℝ) * P2))) :=
              mul_le_mul_of_nonneg_left h2D_le (by positivity)
          _ = 64 * Real.sqrt 10 * T2D := by
              dsimp only [T2D]; unfold BoxR1.A1_2D; field_simp [hV.ne']
      linarith
    have hcore := core_fiber_bound C0 hC0_pos hL22 (RealizesBoxR1 B b1) g0 hg0 S v1 q2 q3 q4
      Q hQ Kn hKn (64 * Real.sqrt 10 * T2D) (64 * T3D) (by positivity) (by positivity)
      ⟨p0, d0, hrb0, hd0⟩ hmem hvol hdual
    refine ⟨hcore.1, ?_⟩
    have hsq10 : 64 * Real.sqrt 10 ≤ 460800 := by
      have hlt : Real.sqrt 10 ≤ 4 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      linarith
    have hq_nonneg : 0 ≤ (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
    have hpref_nonneg : 0 ≤ C0 * (rho3Count (S.Mgood M1) (q3 * q2 ^ 2) : ℝ) *
        (3 : ℝ) ^ smallOmega S.Mbad :=
      mul_nonneg (mul_nonneg hC0_pos.le (Nat.cast_nonneg _)) (by positivity)
    have h1 : (Q : ℝ) ^ 2 ≤ 460800 * (Q : ℝ) ^ 2 := by nlinarith [sq_nonneg (Q : ℝ)]
    have h2 : (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) * (64 * Real.sqrt 10 * T2D) ≤
        460800 * ((7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) * T2D) := by
      calc _ ≤ (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) * (460800 * T2D) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq10 hT2D_nonneg) hq_nonneg
        _ = _ := by ring
    have h3 : (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) * (3 * (64 * T3D)) ≤
        460800 * ((7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) * T3D) := by
      calc _ ≤ (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) * (460800 * T3D) :=
            mul_le_mul_of_nonneg_left (by linarith) hq_nonneg
        _ = _ := by ring
    have hinner :
        (Q : ℝ) ^ 2 +
          (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) * (64 * Real.sqrt 10 * T2D) +
          (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) * (3 * (64 * T3D)) ≤
        460800 * ((Q : ℝ) ^ 2 +
          (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) * T2D +
          (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) * T3D) := by linarith
    calc (Set.ncard _ : ℝ)
        ≤ C0 * (rho3Count (S.Mgood M1) (q3 * q2 ^ 2) : ℝ) * (3 : ℝ) ^ smallOmega S.Mbad *
            ((Q : ℝ) ^ 2 +
              (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) * (64 * Real.sqrt 10 * T2D) +
              (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) * (3 * (64 * T3D))) := hcore.2
      _ ≤ C0 * (rho3Count (S.Mgood M1) (q3 * q2 ^ 2) : ℝ) * (3 : ℝ) ^ smallOmega S.Mbad *
            (460800 * ((Q : ℝ) ^ 2 +
              (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) * T2D +
              (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) * T3D)) :=
            mul_le_mul_of_nonneg_left hinner hpref_nonneg
      _ = 460800 * C0 * (rho3Count (S.Mgood M1) (q3 * q2 ^ 2) : ℝ) *
            (3 : ℝ) ^ smallOmega S.Mbad *
            ((Q : ℝ) ^ 2 +
              (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) *
                (b1.A1_2D / ((b1.V : ℝ) * (b1.M : ℝ))) * ((S.Mbad : ℝ) / ((g0 : ℝ) * P2)) +
              (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) *
                (b1.A1_3D / ((b1.V : ℝ) * (b1.M : ℝ))) * ((S.Mbad : ℝ) / ((g0 : ℝ) ^ 3 * P3))) := by
            dsimp only [T2D, T3D]; ring
  · have hempty : {n : ℤ × ℤ × ℤ | ∃ (p : Rank2Pair) (d : Rank2Datum p),
        RealizesBoxR1 B b1 d ∧ d.Realizes g0 S v1 q2 q3 q4 ∧ d.nVec = n} = ∅ := by
      ext n
      refine ⟨fun ⟨p, d, hrb, hd, _⟩ => hex ⟨p, d, hrb, hd⟩, False.elim⟩
    rw [hempty]
    refine ⟨Set.finite_empty, ?_⟩
    rw [Set.ncard_empty, Nat.cast_zero]
    have hq : 0 ≤ (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
    have hbr_eq :
        (Q : ℝ) ^ 2 +
          (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) * T2D +
          (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) * T3D =
        (Q : ℝ) ^ 2 +
          (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) *
            (b1.A1_2D / ((b1.V : ℝ) * (b1.M : ℝ))) * ((S.Mbad : ℝ) / ((g0 : ℝ) * P2)) +
          (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) *
            (b1.A1_3D / ((b1.V : ℝ) * (b1.M : ℝ))) * ((S.Mbad : ℝ) / ((g0 : ℝ) ^ 3 * P3)) := by
      dsimp only [T2D, T3D]; ring
    have hbr : 0 ≤ (Q : ℝ) ^ 2 +
        (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) *
          (b1.A1_2D / ((b1.V : ℝ) * (b1.M : ℝ))) * ((S.Mbad : ℝ) / ((g0 : ℝ) * P2)) +
        (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) *
          (b1.A1_3D / ((b1.V : ℝ) * (b1.M : ℝ))) * ((S.Mbad : ℝ) / ((g0 : ℝ) ^ 3 * P3)) := by
      rw [← hbr_eq]
      exact add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hq hT2D_nonneg))
        (mul_nonneg hq hT3D_nonneg)
    exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (by positivity)) hbr

private lemma master_fiber_bound_R2
    (C0 : ℝ) (hC0_pos : 0 < C0) (hL22 : L22Prop C0)
    (B : ℝ) (hB : 2 ≤ B) (b2 : BoxR2)
    (v1 q2 q3 q4 : ℤ)
    (hv1_lo : (b2.V : ℤ) ≤ v1) (hv1_hi : v1 < 2 * (b2.V : ℤ))
    (hq2_lo : b2.Q2' ≤ q2.natAbs) (hq2_hi : q2.natAbs < 2 * b2.Q2')
    (hq3_lo : b2.Q3' ≤ q3.natAbs) (hq3_hi : q3.natAbs < 2 * b2.Q3')
    (hq4_lo : b2.Q4' ≤ q4.natAbs) (hq4_hi : q4.natAbs < 2 * b2.Q4')
    (hM_lo : b2.M ≤ (q2 * q3 * q4 - v1 ^ 3).natAbs)
    (hM_hi : (q2 * q3 * q4 - v1 ^ 3).natAbs < 2 * b2.M)
    (g0 : ℕ) (hg0 : 1 ≤ g0) (S : BadPrimeSpec) (Q : ℕ) (hQ : Q = 1 ∨ Q = S.Q3Star) :
    Set.Finite
      {n : ℤ × ℤ × ℤ | ∃ (p : Rank2Pair) (d : Rank2Datum p),
        RealizesBoxR2 B b2 d ∧ d.Realizes g0 S v1 q2 q3 q4 ∧ d.nVec = n} ∧
      (Set.ncard
        {n : ℤ × ℤ × ℤ | ∃ (p : Rank2Pair) (d : Rank2Datum p),
          RealizesBoxR2 B b2 d ∧ d.Realizes g0 S v1 q2 q3 q4 ∧ d.nVec = n} : ℝ) ≤
        460800 * C0 * (rho3Count (S.Mgood (q2 * q3 * q4 - v1 ^ 3)) (q3 * q2 ^ 2) : ℝ) *
          (3 : ℝ) ^ (smallOmega S.Mbad) *
          ((Q : ℝ) ^ 2 +
            (7 : ℝ) ^ (smallOmega Q) * (Q : ℝ) ^ (-(1 / 4 : ℝ)) *
              (b2.A2_2D / ((b2.V : ℝ) * (b2.M : ℝ))) *
              ((S.Mbad : ℝ) /
                ((g0 : ℝ) *
                  (∏ p ∈ S.primes,
                    (p : ℝ) ^ ((S.tau p).s2 - (S.tau p).a +
                      (if p ∣ S.Plin then (1 : ℕ) else 0))))) +
            (7 : ℝ) ^ (smallOmega Q) * (Q : ℝ) ^ (-(1 / 4 : ℝ)) *
              (b2.A2_3D / ((b2.V : ℝ) * (b2.M : ℝ))) *
              ((S.Mbad : ℝ) /
                ((g0 : ℝ) ^ 3 *
                  (∏ p ∈ S.primes,
                    (p : ℝ) ^ ((S.tau p).s3 - ((S.tau p).a : ℤ) +
                      (if p ∣ S.Plin then (1 : ℤ) else 0)))))) := by
  let M1 : ℤ := q2 * q3 * q4 - v1 ^ 3
  let P2 : ℝ := ∏ p ∈ S.primes,
    (p : ℝ) ^ ((S.tau p).s2 - (S.tau p).a + (if p ∣ S.Plin then (1 : ℕ) else 0))
  let P3 : ℝ := ∏ p ∈ S.primes,
    (p : ℝ) ^ ((S.tau p).s3 - ((S.tau p).a : ℤ) + (if p ∣ S.Plin then (1 : ℤ) else 0))
  let T2D : ℝ := (b2.A2_2D / ((b2.V : ℝ) * (b2.M : ℝ))) * ((S.Mbad : ℝ) / ((g0 : ℝ) * P2))
  let T3D : ℝ := (b2.A2_3D / ((b2.V : ℝ) * (b2.M : ℝ))) * ((S.Mbad : ℝ) / ((g0 : ℝ) ^ 3 * P3))
  obtain ⟨hY1, hY2, hY3, hY4, hV, hQ2', hQ3', hQ4', hM, hH2, hH3⟩ := boxR1_scales_pos b2.toBoxR1
  have hH4 : 0 < (b2.H4 : ℝ) := by simp [BoxR2.H4]
  have hDmid : 0 < b2.Dmid := boxR2_Dmid_pos b2
  have hWmid : 0 < b2.Wmid := boxR2_Wmid_pos b2
  have hP2_pos : 0 < P2 := badPrimeSpec_prod2_pos S
  have hP3_pos : 0 < P3 := badPrimeSpec_prod3_pos S
  have hA2_2D_nonneg : 0 ≤ b2.A2_2D := by unfold BoxR2.A2_2D; positivity
  have hA2_3D_nonneg : 0 ≤ b2.A2_3D := by unfold BoxR2.A2_3D; positivity
  have hT2D_nonneg : 0 ≤ T2D := by dsimp only [T2D]; positivity
  have hT3D_nonneg : 0 ≤ T3D := by dsimp only [T3D]; positivity
  by_cases hex : ∃ (p : Rank2Pair) (d : Rank2Datum p),
      RealizesBoxR2 B b2 d ∧ d.Realizes g0 S v1 q2 q3 q4
  · rcases hex with ⟨p0, d0, hrb0, hd0⟩
    obtain ⟨hMbad_mul, hMgood_pos⟩ := realizes_Mbad_mul_Mgood hd0
    have hM_nat : 0 < b2.M := by exact_mod_cast hM
    have hF2_pos : (0 : ℝ) < (S.F2 g0 : ℝ) := Nat.cast_pos.mpr (S.FF_pos hg0 0)
    have hF3_pos : (0 : ℝ) < (S.F3 g0 : ℝ) := Nat.cast_pos.mpr (S.FF_pos hg0 1)
    have hF4_pos : (0 : ℝ) < (S.F4 g0 : ℝ) := Nat.cast_pos.mpr (S.FF_pos hg0 2)
    have hδ23 : boxDelta (b2.Y2 : ℝ) (b2.V : ℝ) (b2.M : ℝ) (b2.H2 : ℝ) ≤
        boxDelta (b2.Y3 : ℝ) (b2.V : ℝ) (b2.M : ℝ) (b2.H3 : ℝ) := hrb0.2.2.2.2.1
    have hδ34 : boxDelta (b2.Y3 : ℝ) (b2.V : ℝ) (b2.M : ℝ) (b2.H3 : ℝ) ≤
        boxDelta (b2.Y4 : ℝ) (b2.V : ℝ) (b2.M : ℝ) (b2.H4 : ℝ) := hrb0.2.2.2.2.2.1
    have hδ3lt : boxDelta (b2.Y3 : ℝ) (b2.V : ℝ) (b2.M : ℝ) (b2.H3 : ℝ) < (1 : ℝ) / 1000 :=
      hrb0.2.2.2.2.2.2
    let Kn := shrunkParallelepipedKn (b2.Y2 : ℝ) (b2.Y3 : ℝ) (b2.Y4 : ℝ)
      (b2.V : ℝ) (b2.M : ℝ) (b2.H2 : ℝ) (b2.H3 : ℝ) (b2.H4 : ℝ) v1 q2 q3 q4
    obtain ⟨hKn, hKn_mem, hKn_vol, _⟩ := shrunk_parallelepiped_spec
      (b2.Y2 : ℝ) (b2.Y3 : ℝ) (b2.Y4 : ℝ) (b2.V : ℝ)
      (b2.Q2' : ℝ) (b2.Q3' : ℝ) (b2.Q4' : ℝ) (b2.M : ℝ)
      (b2.H2 : ℝ) (b2.H3 : ℝ) (b2.H4 : ℝ)
      hY2 hY3 hY4 hV hQ2' hQ3' hQ4' hM hH2 hH3 hH4 hδ23 hδ34 v1 q2 q3 q4
      (int_mem_Ico hv1_lo hv1_hi) (int_abs_mem_Ico hq2_lo hq2_hi)
      (int_abs_mem_Ico hq3_lo hq3_hi) (int_abs_mem_Ico hq4_lo hq4_hi)
      (int_abs_mem_Ico hM_lo hM_hi)
    have hmem : ∀ {p : Rank2Pair} (d : Rank2Datum p),
        RealizesBoxR2 B b2 d → d.Realizes g0 S v1 q2 q3 q4 →
        (fun i : Fin 3 => (d.nF i : ℝ)) ∈ Kn := by
      intro p d hrb hd
      rcases hrb with ⟨hDlo, hDhi, hnd, hbox, _, _, _⟩
      have hdi := datum_dyadic_norm_ineq d hB hnd hDlo hDhi hbox
      have hy2 : (d.y2 : ℝ) ∈ Set.Ico (b2.Y2 : ℝ) (2 * (b2.Y2 : ℝ)) :=
        nat_mem_Ico (hdi.1.2.1 0).1 (hdi.1.2.1 0).2
      have hy3 : (d.y3 : ℝ) ∈ Set.Ico (b2.Y3 : ℝ) (2 * (b2.Y3 : ℝ)) :=
        nat_mem_Ico (hdi.1.2.1 1).1 (hdi.1.2.1 1).2
      have hy4 : (d.y4 : ℝ) ∈ Set.Ico (b2.Y4 : ℝ) (2 * (b2.Y4 : ℝ)) :=
        nat_mem_Ico (hdi.1.2.1 2).1 (hdi.1.2.1 2).2
      have hn2 : |(d.nF 0 : ℝ)| ∈ Set.Ico (b2.H2 : ℝ) (2 * (b2.H2 : ℝ)) :=
        int_abs_mem_Ico (hdi.1.2.2.2.2.2 0).1 (hdi.1.2.2.2.2.2 0).2
      have hn3 : |(d.nF 1 : ℝ)| ∈ Set.Ico (b2.H3 : ℝ) (2 * (b2.H3 : ℝ)) :=
        int_abs_mem_Ico (hdi.1.2.2.2.2.2 1).1 (hdi.1.2.2.2.2.2 1).2
      have hn4 : |(d.nF 2 : ℝ)| ∈ Set.Ico (b2.H4 : ℝ) (2 * (b2.H4 : ℝ)) :=
        int_abs_mem_Ico (hdi.1.2.2.2.2.2 2).1 (hdi.1.2.2.2.2.2 2).2
      obtain ⟨hqe2, hqe3, hqe4⟩ := datum_quad_eqs d
      rcases hd with ⟨_, _, _, hv1e, hq2e, hq3e, hq4e⟩
      rw [hv1e, hq2e, hq3e, hq4e] at hqe2 hqe3 hqe4
      exact hKn_mem d.nF hn2 hn3 hn4
        ⟨(d.y2 : ℝ), hy2, hqe2⟩ ⟨(d.y3 : ℝ), hy3, hqe3⟩ ⟨(d.y4 : ℝ), hy4, hqe4⟩
    have hvol : (MeasureTheory.volume
        (rescaledBodyKu (S.F2 g0 : ℝ) (S.F3 g0 : ℝ) (S.F4 g0 : ℝ) Kn)).toReal /
        ((S.Mmid M1 : ℝ) ^ 2 * (S.Plin : ℝ)) ≤ 115200 * T3D := by
      rw [volume_rescaledBodyKu_toReal hF2_pos hF3_pos hF4_pos, div_div]
      have hvol_Kn : (MeasureTheory.volume Kn).toReal ≤
          115200 * ((b2.H2 : ℝ) * (b2.H3 : ℝ) * (b2.H4 : ℝ) / b2.Dmid ^ 2) := by
        have hm := ENNReal.toReal_mono ENNReal.ofReal_ne_top hKn_vol
        rwa [ENNReal.toReal_ofReal (by positivity)] at hm
      have hHprod : (b2.H2 : ℝ) * (b2.H3 : ℝ) * (b2.H4 : ℝ) / b2.Dmid ^ 2 =
          ((b2.M : ℝ) / (b2.V : ℝ)) * b2.A2_3D := by
        unfold BoxR2.A2_3D
        field_simp [hV.ne', hM.ne', hDmid.ne']
      have h3D_le := badPrimeSpec_3D_factor_le S g0 b2.M M1 hg0 hM_nat hM_lo hMbad_mul hMgood_pos
      have hden_nonneg : 0 ≤ (S.F2 g0 : ℝ) * (S.F3 g0 : ℝ) * (S.F4 g0 : ℝ) *
          ((S.Mmid M1 : ℝ) ^ 2 * (S.Plin : ℝ)) := by positivity
      calc (MeasureTheory.volume Kn).toReal /
            ((S.F2 g0 : ℝ) * (S.F3 g0 : ℝ) * (S.F4 g0 : ℝ) *
              ((S.Mmid M1 : ℝ) ^ 2 * (S.Plin : ℝ)))
          ≤ (115200 * ((b2.H2 : ℝ) * (b2.H3 : ℝ) * (b2.H4 : ℝ) / b2.Dmid ^ 2)) /
            ((S.F2 g0 : ℝ) * (S.F3 g0 : ℝ) * (S.F4 g0 : ℝ) *
              ((S.Mmid M1 : ℝ) ^ 2 * (S.Plin : ℝ))) :=
            div_le_div_of_nonneg_right hvol_Kn hden_nonneg
        _ = (115200 * (b2.A2_3D / (b2.V : ℝ))) *
              ((b2.M : ℝ) / ((S.F2 g0 : ℝ) * (S.F3 g0 : ℝ) * (S.F4 g0 : ℝ) *
                ((S.Mmid M1 : ℝ) ^ 2 * (S.Plin : ℝ)))) := by
            rw [hHprod]; ring
        _ ≤ (115200 * (b2.A2_3D / (b2.V : ℝ))) *
              ((1 / (b2.M : ℝ)) * ((S.Mbad : ℝ) / ((g0 : ℝ) ^ 3 * P3))) :=
            mul_le_mul_of_nonneg_left h3D_le (by positivity)
        _ = 115200 * T3D := by dsimp only [T3D]; ring
    have hdual : ∀ (L : RefinedLattice S v1 q2 q3 q4) {p : Rank2Pair} (d : Rank2Datum p),
        RealizesBoxR2 B b2 d → d.Realizes g0 S v1 q2 q3 q4 →
        intVecToReal d.uF ∈ (L.realLattice : Set (Fin 3 → ℝ)) ∩
          rescaledBodyKu (S.F2 g0 : ℝ) (S.F3 g0 : ℝ) (S.F4 g0 : ℝ) Kn →
        (MeasureTheory.volume
          (rescaledBodyKu (S.F2 g0 : ℝ) (S.F3 g0 : ℝ) (S.F4 g0 : ℝ) Kn)).toReal /
          (latticeCovolume L.realLattice *
            dualFirstMin L.realLattice
              (rescaledBodyKu (S.F2 g0 : ℝ) (S.F3 g0 : ℝ) (S.F4 g0 : ℝ) Kn)) ≤
        2 * ((MeasureTheory.volume
            (rescaledBodyKu (S.F2 g0 : ℝ) (S.F3 g0 : ℝ) (S.F4 g0 : ℝ) Kn)).toReal /
            latticeCovolume L.realLattice) + 460800 * T2D := by
      intro L p d hrb hd hinter
      rcases hrb with ⟨hDlo, hDhi, hnd, hbox, _, _, _⟩
      have hdi := datum_dyadic_norm_ineq d hB hnd hDlo hDhi hbox
      have hy1 : (d.y1 : ℝ) ∈ Set.Ico (b2.Y1 : ℝ) (2 * (b2.Y1 : ℝ)) :=
        nat_mem_Ico hdi.1.1.1 hdi.1.1.2
      have hy2 : (d.y2 : ℝ) ∈ Set.Ico (b2.Y2 : ℝ) (2 * (b2.Y2 : ℝ)) :=
        nat_mem_Ico (hdi.1.2.1 0).1 (hdi.1.2.1 0).2
      have hy3 : (d.y3 : ℝ) ∈ Set.Ico (b2.Y3 : ℝ) (2 * (b2.Y3 : ℝ)) :=
        nat_mem_Ico (hdi.1.2.1 1).1 (hdi.1.2.1 1).2
      have hy4 : (d.y4 : ℝ) ∈ Set.Ico (b2.Y4 : ℝ) (2 * (b2.Y4 : ℝ)) :=
        nat_mem_Ico (hdi.1.2.1 2).1 (hdi.1.2.1 2).2
      have hn2 : |(d.n2 : ℝ)| ∈ Set.Ico (b2.H2 : ℝ) (2 * (b2.H2 : ℝ)) :=
        int_abs_mem_Ico (hdi.1.2.2.2.2.2 0).1 (hdi.1.2.2.2.2.2 0).2
      have hn3 : |(d.n3 : ℝ)| ∈ Set.Ico (b2.H3 : ℝ) (2 * (b2.H3 : ℝ)) :=
        int_abs_mem_Ico (hdi.1.2.2.2.2.2 1).1 (hdi.1.2.2.2.2.2 1).2
      have hn4 : |(d.n4 : ℝ)| ∈ Set.Ico (b2.H4 : ℝ) (2 * (b2.H4 : ℝ)) :=
        int_abs_mem_Ico (hdi.1.2.2.2.2.2 2).1 (hdi.1.2.2.2.2.2 2).2
      have h64 := (refined_dual_min_bounds (b2.Y1 : ℝ) (b2.Y2 : ℝ) (b2.Y3 : ℝ) (b2.Y4 : ℝ)
        (b2.V : ℝ) (b2.Q2' : ℝ) (b2.Q3' : ℝ) (b2.Q4' : ℝ) (b2.M : ℝ) (b2.H2 : ℝ) (b2.H3 : ℝ)
        hY1 hY2 hY3 hY4 hV hQ2' hQ3' hQ4' hM hH2 hH3 g0 S v1 q2 q3 q4
        (int_mem_Ico hv1_lo hv1_hi) (int_abs_mem_Ico hq2_lo hq2_hi)
        (int_abs_mem_Ico hq3_lo hq3_hi) (int_abs_mem_Ico hq4_lo hq4_hi)
        (int_abs_mem_Ico hM_lo hM_hi) L d hd hy1 hy2 hy3 hy4).1
        (b2.H4 : ℝ) hH4 hinter hn2 hn3 hn4 hδ23 hδ34 hδ3lt
      have h2D_le := badPrimeSpec_2D_factor_le S g0 b2.M M1 hg0 hM_nat hM_lo hMbad_mul hMgood_pos
      have htail :
          460800 *
            ((Real.sqrt ((b2.Y2 : ℝ) * (b2.Y3 : ℝ) * (b2.Y4 : ℝ)) *
              boxWMid (b2.Y2 : ℝ) (b2.Y3 : ℝ) (b2.Y4 : ℝ) (b2.H2 : ℝ) (b2.H3 : ℝ) (b2.H4 : ℝ)) /
              (Real.sqrt (b2.Y1 : ℝ) *
                boxDmid (b2.Y2 : ℝ) (b2.Y3 : ℝ) (b2.Y4 : ℝ) (b2.V : ℝ) (b2.M : ℝ)
                  (b2.H2 : ℝ) (b2.H3 : ℝ) (b2.H4 : ℝ))) *
            ((1 : ℝ) / ((g0 : ℝ) * (S.Mgood M1 : ℝ)) *
              ∏ p ∈ S.primes,
                (p : ℝ) ^ (-(((S.tau p).fMid + (S.tau p).extra + (S.tau p).eMid +
                  (if p ∣ S.Plin then (1 : ℕ) else 0) : ℕ) : ℤ))) ≤
          460800 * T2D := by
        have hfac_nonneg : 0 ≤ 460800 *
            ((Real.sqrt ((b2.Y2 : ℝ) * (b2.Y3 : ℝ) * (b2.Y4 : ℝ)) * b2.Wmid) /
              (Real.sqrt (b2.Y1 : ℝ) * b2.Dmid)) := by positivity
        calc _ ≤ 460800 *
              ((Real.sqrt ((b2.Y2 : ℝ) * (b2.Y3 : ℝ) * (b2.Y4 : ℝ)) * b2.Wmid) /
                (Real.sqrt (b2.Y1 : ℝ) * b2.Dmid)) *
              ((1 / (b2.M : ℝ)) * ((S.Mbad : ℝ) / ((g0 : ℝ) * P2))) :=
              mul_le_mul_of_nonneg_left h2D_le hfac_nonneg
          _ = 460800 * T2D := by
              dsimp only [T2D]; unfold BoxR2.A2_2D; field_simp [hV.ne']
      linarith
    have hcore := core_fiber_bound C0 hC0_pos hL22 (RealizesBoxR2 B b2) g0 hg0 S v1 q2 q3 q4
      Q hQ Kn hKn (460800 * T2D) (115200 * T3D) (by positivity) (by positivity)
      ⟨p0, d0, hrb0, hd0⟩ hmem hvol hdual
    refine ⟨hcore.1, ?_⟩
    have hq_nonneg : 0 ≤ (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
    have hpref_nonneg : 0 ≤ C0 * (rho3Count (S.Mgood M1) (q3 * q2 ^ 2) : ℝ) *
        (3 : ℝ) ^ smallOmega S.Mbad :=
      mul_nonneg (mul_nonneg hC0_pos.le (Nat.cast_nonneg _)) (by positivity)
    have h1 : (Q : ℝ) ^ 2 ≤ 460800 * (Q : ℝ) ^ 2 := by nlinarith [sq_nonneg (Q : ℝ)]
    have h3 : (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) * (3 * (115200 * T3D)) ≤
        460800 * ((7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) * T3D) := by
      calc _ ≤ (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) * (460800 * T3D) :=
            mul_le_mul_of_nonneg_left (by linarith) hq_nonneg
        _ = _ := by ring
    have hinner :
        (Q : ℝ) ^ 2 +
          (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) * (460800 * T2D) +
          (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) * (3 * (115200 * T3D)) ≤
        460800 * ((Q : ℝ) ^ 2 +
          (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) * T2D +
          (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) * T3D) := by linarith
    calc (Set.ncard _ : ℝ)
        ≤ C0 * (rho3Count (S.Mgood M1) (q3 * q2 ^ 2) : ℝ) * (3 : ℝ) ^ smallOmega S.Mbad *
            ((Q : ℝ) ^ 2 +
              (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) * (460800 * T2D) +
              (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) * (3 * (115200 * T3D))) := hcore.2
      _ ≤ C0 * (rho3Count (S.Mgood M1) (q3 * q2 ^ 2) : ℝ) * (3 : ℝ) ^ smallOmega S.Mbad *
            (460800 * ((Q : ℝ) ^ 2 +
              (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) * T2D +
              (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) * T3D)) :=
            mul_le_mul_of_nonneg_left hinner hpref_nonneg
      _ = 460800 * C0 * (rho3Count (S.Mgood M1) (q3 * q2 ^ 2) : ℝ) *
            (3 : ℝ) ^ smallOmega S.Mbad *
            ((Q : ℝ) ^ 2 +
              (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) *
                (b2.A2_2D / ((b2.V : ℝ) * (b2.M : ℝ))) * ((S.Mbad : ℝ) / ((g0 : ℝ) * P2)) +
              (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) *
                (b2.A2_3D / ((b2.V : ℝ) * (b2.M : ℝ))) * ((S.Mbad : ℝ) / ((g0 : ℝ) ^ 3 * P3))) := by
            dsimp only [T2D, T3D]; ring
  · have hempty : {n : ℤ × ℤ × ℤ | ∃ (p : Rank2Pair) (d : Rank2Datum p),
        RealizesBoxR2 B b2 d ∧ d.Realizes g0 S v1 q2 q3 q4 ∧ d.nVec = n} = ∅ := by
      ext n
      refine ⟨fun ⟨p, d, hrb, hd, _⟩ => hex ⟨p, d, hrb, hd⟩, False.elim⟩
    rw [hempty]
    refine ⟨Set.finite_empty, ?_⟩
    rw [Set.ncard_empty, Nat.cast_zero]
    have hq : 0 ≤ (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
    have hbr_eq :
        (Q : ℝ) ^ 2 +
          (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) * T2D +
          (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) * T3D =
        (Q : ℝ) ^ 2 +
          (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) *
            (b2.A2_2D / ((b2.V : ℝ) * (b2.M : ℝ))) * ((S.Mbad : ℝ) / ((g0 : ℝ) * P2)) +
          (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) *
            (b2.A2_3D / ((b2.V : ℝ) * (b2.M : ℝ))) * ((S.Mbad : ℝ) / ((g0 : ℝ) ^ 3 * P3)) := by
      dsimp only [T2D, T3D]; ring
    have hbr : 0 ≤ (Q : ℝ) ^ 2 +
        (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) *
          (b2.A2_2D / ((b2.V : ℝ) * (b2.M : ℝ))) * ((S.Mbad : ℝ) / ((g0 : ℝ) * P2)) +
        (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) *
          (b2.A2_3D / ((b2.V : ℝ) * (b2.M : ℝ))) * ((S.Mbad : ℝ) / ((g0 : ℝ) ^ 3 * P3)) := by
      rw [← hbr_eq]
      exact add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hq hT2D_nonneg))
        (mul_nonneg hq hT3D_nonneg)
    exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (by positivity)) hbr

theorem master_fiber_bound :
    ∃ C : ℝ, 0 < C ∧
      (∀ (B : ℝ), 2 ≤ B →
        ∀ (b1 : BoxR1), NonemptyR1 B b1 →
        ∀ (v1 q2 q3 q4 : ℤ),
          (b1.V : ℤ) ≤ v1 → v1 < 2 * (b1.V : ℤ) →
          b1.Q2' ≤ q2.natAbs → q2.natAbs < 2 * b1.Q2' →
          b1.Q3' ≤ q3.natAbs → q3.natAbs < 2 * b1.Q3' →
          b1.Q4' ≤ q4.natAbs → q4.natAbs < 2 * b1.Q4' →
          b1.M ≤ (q2 * q3 * q4 - v1 ^ 3).natAbs →
          (q2 * q3 * q4 - v1 ^ 3).natAbs < 2 * b1.M →
        ∀ (g0 : ℕ), 1 ≤ g0 →
        ∀ (S : BadPrimeSpec),
        ∀ (Q : ℕ), (Q = 1 ∨ Q = S.Q3Star) →
          Set.Finite
            {n : ℤ × ℤ × ℤ | ∃ (p : Rank2Pair) (d : Rank2Datum p),
              RealizesBoxR1 B b1 d ∧ d.Realizes g0 S v1 q2 q3 q4 ∧ d.nVec = n} ∧
            (Set.ncard
              {n : ℤ × ℤ × ℤ | ∃ (p : Rank2Pair) (d : Rank2Datum p),
                RealizesBoxR1 B b1 d ∧ d.Realizes g0 S v1 q2 q3 q4 ∧ d.nVec = n} : ℝ) ≤
              C * (rho3Count (S.Mgood (q2 * q3 * q4 - v1 ^ 3)) (q3 * q2 ^ 2) : ℝ) *
                (3 : ℝ) ^ (smallOmega S.Mbad) *
                ((Q : ℝ) ^ 2 +
                  (7 : ℝ) ^ (smallOmega Q) * (Q : ℝ) ^ (-(1 / 4 : ℝ)) *
                    (b1.A1_2D / ((b1.V : ℝ) * (b1.M : ℝ))) *
                    ((S.Mbad : ℝ) /
                      ((g0 : ℝ) *
                        (∏ p ∈ S.primes,
                          (p : ℝ) ^ ((S.tau p).s2 - (S.tau p).a +
                            (if p ∣ S.Plin then (1 : ℕ) else 0))))) +
                  (7 : ℝ) ^ (smallOmega Q) * (Q : ℝ) ^ (-(1 / 4 : ℝ)) *
                    (b1.A1_3D / ((b1.V : ℝ) * (b1.M : ℝ))) *
                    ((S.Mbad : ℝ) /
                      ((g0 : ℝ) ^ 3 *
                        (∏ p ∈ S.primes,
                          (p : ℝ) ^ ((S.tau p).s3 - ((S.tau p).a : ℤ) +
                            (if p ∣ S.Plin then (1 : ℤ) else 0))))))) ∧
      (∀ (B : ℝ), 2 ≤ B →
        ∀ (b2 : BoxR2), NonemptyR2 B b2 →
        ∀ (v1 q2 q3 q4 : ℤ),
          (b2.V : ℤ) ≤ v1 → v1 < 2 * (b2.V : ℤ) →
          b2.Q2' ≤ q2.natAbs → q2.natAbs < 2 * b2.Q2' →
          b2.Q3' ≤ q3.natAbs → q3.natAbs < 2 * b2.Q3' →
          b2.Q4' ≤ q4.natAbs → q4.natAbs < 2 * b2.Q4' →
          b2.M ≤ (q2 * q3 * q4 - v1 ^ 3).natAbs →
          (q2 * q3 * q4 - v1 ^ 3).natAbs < 2 * b2.M →
        ∀ (g0 : ℕ), 1 ≤ g0 →
        ∀ (S : BadPrimeSpec),
        ∀ (Q : ℕ), (Q = 1 ∨ Q = S.Q3Star) →
          Set.Finite
            {n : ℤ × ℤ × ℤ | ∃ (p : Rank2Pair) (d : Rank2Datum p),
              RealizesBoxR2 B b2 d ∧ d.Realizes g0 S v1 q2 q3 q4 ∧ d.nVec = n} ∧
            (Set.ncard
              {n : ℤ × ℤ × ℤ | ∃ (p : Rank2Pair) (d : Rank2Datum p),
                RealizesBoxR2 B b2 d ∧ d.Realizes g0 S v1 q2 q3 q4 ∧ d.nVec = n} : ℝ) ≤
              C * (rho3Count (S.Mgood (q2 * q3 * q4 - v1 ^ 3)) (q3 * q2 ^ 2) : ℝ) *
                (3 : ℝ) ^ (smallOmega S.Mbad) *
                ((Q : ℝ) ^ 2 +
                  (7 : ℝ) ^ (smallOmega Q) * (Q : ℝ) ^ (-(1 / 4 : ℝ)) *
                    (b2.A2_2D / ((b2.V : ℝ) * (b2.M : ℝ))) *
                    ((S.Mbad : ℝ) /
                      ((g0 : ℝ) *
                        (∏ p ∈ S.primes,
                          (p : ℝ) ^ ((S.tau p).s2 - (S.tau p).a +
                            (if p ∣ S.Plin then (1 : ℕ) else 0))))) +
                  (7 : ℝ) ^ (smallOmega Q) * (Q : ℝ) ^ (-(1 / 4 : ℝ)) *
                    (b2.A2_3D / ((b2.V : ℝ) * (b2.M : ℝ))) *
                    ((S.Mbad : ℝ) /
                      ((g0 : ℝ) ^ 3 *
                        (∏ p ∈ S.primes,
                          (p : ℝ) ^ ((S.tau p).s3 - ((S.tau p).a : ℤ) +
                            (if p ∣ S.Plin then (1 : ℤ) else 0))))))) := by
  obtain ⟨C0, hC0_pos, hL22⟩ := card_prim_lattice_nl_3d
  refine ⟨460800 * C0, by positivity, ?_, ?_⟩
  · intro B hB b1 _ v1 q2 q3 q4 hv1_lo hv1_hi hq2_lo hq2_hi hq3_lo hq3_hi hq4_lo hq4_hi
      hM_lo hM_hi g0 hg0 S Q hQ
    exact master_fiber_bound_R1 C0 hC0_pos hL22 B hB b1 v1 q2 q3 q4
      hv1_lo hv1_hi hq2_lo hq2_hi hq3_lo hq3_hi hq4_lo hq4_hi hM_lo hM_hi g0 hg0 S Q hQ
  · intro B hB b2 _ v1 q2 q3 q4 hv1_lo hv1_hi hq2_lo hq2_hi hq3_lo hq3_hi hq4_lo hq4_hi
      hM_lo hM_hi g0 hg0 S Q hQ
    exact master_fiber_bound_R2 C0 hC0_pos hL22 B hB b2 v1 q2 q3 q4
      hv1_lo hv1_hi hq2_lo hq2_hi hq3_lo hq3_hi hq4_lo hq4_hi hM_lo hM_hi g0 hg0 S Q hQ

end Cl3SecondMoment
end
