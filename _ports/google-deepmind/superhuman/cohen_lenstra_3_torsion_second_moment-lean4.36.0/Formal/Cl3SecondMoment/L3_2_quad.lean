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
import Formal.Cl3SecondMoment.L3_2_ids
import Formal.Cl3SecondMoment.D_cl_torsion
import Formal.Cl3SecondMoment.D_ideal_prim_conj
import Formal.Cl3SecondMoment.D_minkowski_red_ideal

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma normIm_mul_normIm_sub_quadNorm_mul {D : ℕ} (x y z : ImagQuadField D) :
    ImagQuadField.normIm (x * y) * ImagQuadField.normIm (x * z) -
        ImagQuadField.quadNorm x * ImagQuadField.normIm y * ImagQuadField.normIm z =
      ImagQuadField.normIm x * ImagQuadField.normIm (x * y * z) := by
  simp [ImagQuadField.normIm, ImagQuadField.quadNorm]
  ring

private lemma mul_conj_eq_quadNorm {D : ℕ} (z : ImagQuadField D) :
    z * ImagQuadField.conj z = ⟨ImagQuadField.quadNorm z, 0⟩ := by
  ext <;> simp [ImagQuadField.conj, ImagQuadField.quadNorm] <;> ring

private lemma normIm_mk_zero_mul {D : ℕ} (c : ℚ) (z : ImagQuadField D) :
    ImagQuadField.normIm ((⟨c, 0⟩ : ImagQuadField D) * z) = c * ImagQuadField.normIm z := by
  simp [ImagQuadField.normIm]
  ring

private lemma normIm_conj {D : ℕ} (z : ImagQuadField D) :
    ImagQuadField.normIm (ImagQuadField.conj z) = -ImagQuadField.normIm z := by
  simp [ImagQuadField.normIm, ImagQuadField.conj]

private lemma quadNorm_conj {D : ℕ} (z : ImagQuadField D) :
    ImagQuadField.quadNorm (ImagQuadField.conj z) = ImagQuadField.quadNorm z := by
  simp [ImagQuadField.quadNorm, ImagQuadField.conj]

private lemma normIm_mkHalf {D : ℕ} (x y : ℚ) :
    ImagQuadField.normIm (ImagQuadField.mkHalf D x y) = y := by
  simp [ImagQuadField.normIm, ImagQuadField.mkHalf]
  ring

private lemma quadNorm_mkHalf {D : ℕ} (x y : ℚ) :
    ImagQuadField.quadNorm (ImagQuadField.mkHalf D x y) = (x ^ 2 + (D : ℚ) * y ^ 2) / 4 := by
  simp [ImagQuadField.quadNorm, ImagQuadField.mkHalf]
  ring

private lemma normIm_conj_mkHalf_mul_mkHalf {D : ℕ} (a b c d : ℚ) :
    ImagQuadField.normIm
        (ImagQuadField.conj (ImagQuadField.mkHalf D a b) * ImagQuadField.mkHalf D c d) =
      (a * d - b * c) / 2 := by
  simp [ImagQuadField.normIm, ImagQuadField.conj, ImagQuadField.mkHalf]
  ring

private lemma datum_index_props {p : Rank2Pair} (d : Rank2Datum p) (m : Fin 3) :
    0 < (d.yF m : ℤ) ∧
    (d.alphaF m : ImagQuadField p.D) = ImagQuadField.mkHalf p.D (d.wF m : ℚ) (d.qF m : ℚ) ∧
    d.wF m ^ 2 + (p.D : ℤ) * d.qF m ^ 2 = 4 * (d.yF m : ℤ) ^ 3 ∧
    2 * (d.yF m : ℤ) * d.nF m = d.v1 * d.wF m - d.u1 * d.qF m := by
  have hids := datum_syzygy_and_norms d
  fin_cases m
  · exact ⟨by change (0 : ℤ) < d.y2; have := d.hy2_gt; omega,
      d.halpha2_eq, hids.2.1.2.1.1, hids.2.2.1.2.1.1⟩
  · exact ⟨by change (0 : ℤ) < d.y3; have := d.hy3_gt; omega,
      d.halpha3_eq, hids.2.1.2.1.2.1, hids.2.2.1.2.1.2.1⟩
  · exact ⟨by change (0 : ℤ) < d.y4; have := d.hy4_gt; omega,
      d.halpha4_eq, hids.2.1.2.1.2.2, hids.2.2.1.2.1.2.2⟩

private lemma datum_perm_props {p : Rank2Pair} (d : Rank2Datum p) (j k l : Fin 3)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    (d.yF j : ℤ) * (d.yF k : ℤ) * (d.yF l : ℤ) = (d.y2 : ℤ) * (d.y3 : ℤ) * (d.y4 : ℤ) ∧
    d.qF j * d.qF k * d.qF l = d.q2 * d.q3 * d.q4 ∧
    d.alphaF j * d.alphaF k * d.alphaF l = d.alpha2 * d.alpha3 * d.alpha4 := by
  fin_cases j <;> fin_cases k <;> fin_cases l <;>
    first
    | exact absurd rfl hjk
    | exact absurd rfl hjl
    | exact absurd rfl hkl
    | exact ⟨by dsimp [Rank2Datum.yF] <;> ring, by dsimp [Rank2Datum.qF] <;> ring,
        by dsimp [Rank2Datum.alphaF] <;> ring⟩

theorem datum_norm_and_quad_eq {p : Rank2Pair} (d : Rank2Datum p) (j k l : Fin 3)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    d.nF j ^ 2 * (d.yF j : ℤ) + d.nF j * d.qF j * d.u1 +
        d.qF j ^ 2 * (d.yF k : ℤ) * (d.yF l : ℤ) =
      d.v1 ^ 2 * (d.yF j : ℤ) ^ 2 ∧
    d.qF j * d.nF k * d.nF l - d.v1 * d.nF j ^ 2 =
      (d.yF j : ℤ) * d.M1 := by
  have hids := datum_syzygy_and_norms d
  rcases datum_index_props d j with ⟨hyj_pos, haj_eq, hwj, hnj⟩
  rcases datum_index_props d k with ⟨hyk_pos, hak_eq, _, hnk⟩
  rcases datum_index_props d l with ⟨hyl_pos, hal_eq, _, hnl⟩
  rcases datum_perm_props d j k l hjk hjl hkl with ⟨hy_prod, hq_prod, halpha_prod⟩
  have hu1 :
      d.u1 ^ 2 + (p.D : ℤ) * d.v1 ^ 2 = 4 * (d.yF j : ℤ) * (d.yF k : ℤ) * (d.yF l : ℤ) := by
    linear_combination hids.2.1.1.1 - 4 * hy_prod
  constructor
  · have h4y_ne : 4 * (d.yF j : ℤ) ≠ 0 := by omega
    apply mul_left_cancel₀ h4y_ne
    linear_combination
      (2 * (d.yF j : ℤ) * d.nF j + d.u1 * d.qF j + d.v1 * d.wF j) * hnj +
        d.v1 ^ 2 * hwj - d.qF j ^ 2 * hu1
  · have hsyz_O : d.alphaF j * d.alphaF k * d.alphaF l = d.beta1 ^ 3 :=
      halpha_prod.trans hids.1
    have hsyz_K :
        (d.alphaF j : ImagQuadField p.D) * (d.alphaF k : ImagQuadField p.D) *
          (d.alphaF l : ImagQuadField p.D) = (d.beta1 : ImagQuadField p.D) ^ 3 := by
      simpa only [map_mul, map_pow] using
        congrArg (algebraMap (NumberField.RingOfIntegers (ImagQuadField p.D))
          (ImagQuadField p.D)) hsyz_O
    set β₁ : ImagQuadField p.D := (d.beta1 : ImagQuadField p.D)
    set αj : ImagQuadField p.D := (d.alphaF j : ImagQuadField p.D)
    set αk : ImagQuadField p.D := (d.alphaF k : ImagQuadField p.D)
    set αl : ImagQuadField p.D := (d.alphaF l : ImagQuadField p.D)
    set yj : ℚ := (d.yF j : ℚ)
    set yk : ℚ := (d.yF k : ℚ)
    set yl : ℚ := (d.yF l : ℚ)
    set qj : ℚ := (d.qF j : ℚ)
    set qk : ℚ := (d.qF k : ℚ)
    set ql : ℚ := (d.qF l : ℚ)
    set nj : ℚ := (d.nF j : ℚ)
    set nk : ℚ := (d.nF k : ℚ)
    set nl : ℚ := (d.nF l : ℚ)
    set v1 : ℚ := (d.v1 : ℚ)
    have hyj_q : (0 : ℚ) < yj := by
      have h : (0 : ℚ) < ((d.yF j : ℤ) : ℚ) := Int.cast_pos.mpr hyj_pos
      push_cast at h
      exact h
    have hyk_q : (0 : ℚ) < yk := by
      have h : (0 : ℚ) < ((d.yF k : ℤ) : ℚ) := Int.cast_pos.mpr hyk_pos
      push_cast at h
      exact h
    have hyl_q : (0 : ℚ) < yl := by
      have h : (0 : ℚ) < ((d.yF l : ℤ) : ℚ) := Int.cast_pos.mpr hyl_pos
      push_cast at h
      exact h
    have hu1_q : (d.u1 : ℚ) ^ 2 + (p.D : ℚ) * v1 ^ 2 = 4 * yj * yk * yl := by
      have h := congrArg (Int.cast : ℤ → ℚ) hu1
      push_cast at h
      exact h
    have hwj_q : (d.wF j : ℚ) ^ 2 + (p.D : ℚ) * qj ^ 2 = 4 * yj ^ 3 := by
      have h := congrArg (Int.cast : ℤ → ℚ) hwj
      push_cast at h
      exact h
    have hnj_q : 2 * yj * nj = v1 * (d.wF j : ℚ) - (d.u1 : ℚ) * qj := by
      have h := congrArg (Int.cast : ℤ → ℚ) hnj
      push_cast at h
      exact h
    have hnk_q : 2 * yk * nk = v1 * (d.wF k : ℚ) - (d.u1 : ℚ) * qk := by
      have h := congrArg (Int.cast : ℤ → ℚ) hnk
      push_cast at h
      exact h
    have hnl_q : 2 * yl * nl = v1 * (d.wF l : ℚ) - (d.u1 : ℚ) * ql := by
      have h := congrArg (Int.cast : ℤ → ℚ) hnl
      push_cast at h
      exact h
    have h_qn_b1 : ImagQuadField.quadNorm β₁ = yj * yk * yl := by
      rw [show β₁ = ImagQuadField.mkHalf p.D (d.u1 : ℚ) v1 from d.hbeta1_eq, quadNorm_mkHalf]
      linear_combination (1 / 4 : ℚ) * hu1_q
    have h_qn_aj : ImagQuadField.quadNorm αj = yj ^ 3 := by
      rw [show αj = ImagQuadField.mkHalf p.D (d.wF j : ℚ) qj from haj_eq, quadNorm_mkHalf]
      linear_combination (1 / 4 : ℚ) * hwj_q
    have h_im_b1 : ImagQuadField.normIm β₁ = v1 := by
      rw [show β₁ = ImagQuadField.mkHalf p.D (d.u1 : ℚ) v1 from d.hbeta1_eq, normIm_mkHalf]
    have h_im_aj : ImagQuadField.normIm αj = qj := by
      rw [show αj = ImagQuadField.mkHalf p.D (d.wF j : ℚ) qj from haj_eq, normIm_mkHalf]
    have h_im_ak : ImagQuadField.normIm αk = qk := by
      rw [show αk = ImagQuadField.mkHalf p.D (d.wF k : ℚ) qk from hak_eq, normIm_mkHalf]
    have h_im_al : ImagQuadField.normIm αl = ql := by
      rw [show αl = ImagQuadField.mkHalf p.D (d.wF l : ℚ) ql from hal_eq, normIm_mkHalf]
    have h_im_cb1_ak : ImagQuadField.normIm (ImagQuadField.conj β₁ * αk) = -(yk * nk) := by
      rw [show β₁ = ImagQuadField.mkHalf p.D (d.u1 : ℚ) v1 from d.hbeta1_eq,
        show αk = ImagQuadField.mkHalf p.D (d.wF k : ℚ) qk from hak_eq,
        normIm_conj_mkHalf_mul_mkHalf]
      linear_combination (1 / 2 : ℚ) * hnk_q
    have h_im_cb1_al : ImagQuadField.normIm (ImagQuadField.conj β₁ * αl) = -(yl * nl) := by
      rw [show β₁ = ImagQuadField.mkHalf p.D (d.u1 : ℚ) v1 from d.hbeta1_eq,
        show αl = ImagQuadField.mkHalf p.D (d.wF l : ℚ) ql from hal_eq,
        normIm_conj_mkHalf_mul_mkHalf]
      linear_combination (1 / 2 : ℚ) * hnl_q
    have h_im_caj_b1 : ImagQuadField.normIm (ImagQuadField.conj αj * β₁) = yj * nj := by
      rw [show αj = ImagQuadField.mkHalf p.D (d.wF j : ℚ) qj from haj_eq,
        show β₁ = ImagQuadField.mkHalf p.D (d.u1 : ℚ) v1 from d.hbeta1_eq,
        normIm_conj_mkHalf_mul_mkHalf]
      linear_combination -(1 / 2 : ℚ) * hnj_q
    have h_prod_rel :
        (⟨yj ^ 3, 0⟩ : ImagQuadField p.D) * (ImagQuadField.conj β₁ * αk * αl) =
          (⟨yj * yk * yl, 0⟩ : ImagQuadField p.D) * (ImagQuadField.conj αj * β₁ * β₁) := by
      calc
        (⟨yj ^ 3, 0⟩ : ImagQuadField p.D) * (ImagQuadField.conj β₁ * αk * αl)
          = (αj * ImagQuadField.conj αj) * (ImagQuadField.conj β₁ * αk * αl) := by
              rw [mul_conj_eq_quadNorm, h_qn_aj]
        _ = (αj * αk * αl) * ImagQuadField.conj β₁ * ImagQuadField.conj αj := by ring
        _ = β₁ ^ 3 * ImagQuadField.conj β₁ * ImagQuadField.conj αj := by rw [hsyz_K]
        _ = (β₁ * ImagQuadField.conj β₁) * (ImagQuadField.conj αj * β₁ * β₁) := by ring
        _ = (⟨yj * yk * yl, 0⟩ : ImagQuadField p.D) * (ImagQuadField.conj αj * β₁ * β₁) := by
              rw [mul_conj_eq_quadNorm, h_qn_b1]
    have h_im_rel0 :
        yj ^ 3 * ImagQuadField.normIm (ImagQuadField.conj β₁ * αk * αl) =
          (yj * yk * yl) * ImagQuadField.normIm (ImagQuadField.conj αj * β₁ * β₁) := by
      simpa only [normIm_mk_zero_mul] using congrArg ImagQuadField.normIm h_prod_rel
    have h_im_rel :
        yj ^ 2 * ImagQuadField.normIm (ImagQuadField.conj β₁ * αk * αl) =
          yk * yl * ImagQuadField.normIm (ImagQuadField.conj αj * β₁ * β₁) := by
      apply mul_left_cancel₀ hyj_q.ne'
      linear_combination h_im_rel0
    have h_id1 :
        yk * yl * nk * nl - yj * yk * yl * qk * ql =
          -v1 * ImagQuadField.normIm (ImagQuadField.conj β₁ * αk * αl) := by
      have h := normIm_mul_normIm_sub_quadNorm_mul (ImagQuadField.conj β₁) αk αl
      rw [h_im_cb1_ak, h_im_cb1_al, quadNorm_conj, h_qn_b1, h_im_ak, h_im_al,
        normIm_conj, h_im_b1] at h
      linear_combination h
    have h_id2 :
        yj ^ 2 * nj ^ 2 - yj ^ 3 * v1 ^ 2 =
          -qj * ImagQuadField.normIm (ImagQuadField.conj αj * β₁ * β₁) := by
      have h := normIm_mul_normIm_sub_quadNorm_mul (ImagQuadField.conj αj) β₁ β₁
      rw [h_im_caj_b1, quadNorm_conj, h_qn_aj, h_im_b1, normIm_conj, h_im_aj] at h
      linear_combination h
    have h_quad_q : qj * nk * nl - v1 * nj ^ 2 = yj * (qj * qk * ql - v1 ^ 3) := by
      have hne : yj ^ 2 * yk * yl ≠ 0 := by positivity
      apply mul_left_cancel₀ hne
      linear_combination
        qj * yj ^ 2 * h_id1 - qj * v1 * h_im_rel - v1 * yk * yl * h_id2
    rw [Rank2Datum.M1, ← hq_prod]
    apply Int.cast_injective (α := ℚ)
    push_cast
    exact h_quad_q

end Cl3SecondMoment
end
