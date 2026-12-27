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
import Formal.Cl3DhN2Lattice.D_eisenstein
import Formal.Cl3DhN2Lattice.D_reduced_form
import Formal.Cl3DhN2Lattice.D_disc
import Formal.Cl3DhN2Lattice.D_psi
import Formal.Cl3DhN2Lattice.D_quad_field
import Formal.Cl3DhN2Lattice.D_quad_order

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma uhp_ext {z₁ z₂ : UpperHalfPlane} (hre : z₁.re = z₂.re) (him : z₁.im = z₂.im) :
    z₁ = z₂ := by
  rcases z₁ with ⟨⟨x₁, y₁⟩, _⟩
  rcases z₂ with ⟨⟨x₂, y₂⟩, _⟩
  obtain rfl : x₁ = x₂ := hre
  obtain rfl : y₁ = y₂ := him
  rfl

private lemma sl2_smul_eq_div (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : UpperHalfPlane) :
    ((γ • z : UpperHalfPlane) : ℂ) =
      (((γ.1 0 0 : ℤ) : ℂ) * (z : ℂ) + ((γ.1 0 1 : ℤ) : ℂ)) /
        (((γ.1 1 0 : ℤ) : ℂ) * (z : ℂ) + ((γ.1 1 1 : ℤ) : ℂ)) := by
  rw [UpperHalfPlane.specialLinearGroup_apply]
  simp

private lemma sl2_smul_mul (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : UpperHalfPlane) :
    ((γ • z : UpperHalfPlane) : ℂ) *
        (((γ.1 1 0 : ℤ) : ℂ) * (z : ℂ) + ((γ.1 1 1 : ℤ) : ℂ)) =
      ((γ.1 0 0 : ℤ) : ℂ) * (z : ℂ) + ((γ.1 0 1 : ℤ) : ℂ) := by
  have hdet : γ.1 0 0 * γ.1 1 1 - γ.1 0 1 * γ.1 1 0 = 1 :=
    (Matrix.det_fin_two γ.1).symm.trans γ.prop
  have hne : ((γ.1 1 0 : ℤ) : ℂ) * (z : ℂ) + ((γ.1 1 1 : ℤ) : ℂ) ≠ 0 := by
    intro h0
    have him := congr_arg Complex.im h0
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      zero_mul, add_zero, Complex.zero_im] at him
    have hc : γ.1 1 0 = 0 := by
      rcases mul_eq_zero.mp him with hc | hz
      · exact_mod_cast hc
      · exact absurd hz (ne_of_gt z.im_pos)
    rw [hc, Int.cast_zero, zero_mul, zero_add] at h0
    have hd : γ.1 1 1 = 0 := by exact_mod_cast h0
    rw [hc, hd] at hdet
    omega
  rw [sl2_smul_eq_div, div_mul_cancel₀ _ hne]

private def matTInv : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![(1 : ℤ), -1; 0, 1], by simp [Matrix.det_fin_two]⟩

private def matS : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![(0 : ℤ), -1; 1, 0], by simp [Matrix.det_fin_two]⟩

private lemma exists_smul_mem_strictFundDom_of_fundDom {w : UpperHalfPlane} (hw : w ∈ fundDom) :
    ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℤ, g • w ∈ strictFundDom := by
  obtain ⟨habs, hnorm⟩ := hw
  by_cases hre : w.re = 1 / 2
  · refine ⟨matTInv, ?_⟩
    have hcoe : ((matTInv • w : UpperHalfPlane) : ℂ) = (w : ℂ) - 1 := by
      rw [sl2_smul_eq_div]
      simp [matTInv, sub_eq_add_neg]
    have hre' : (matTInv • w).re = -(1 / 2) := by
      have h := congr_arg Complex.re hcoe
      simp only [Complex.sub_re, Complex.one_re] at h
      change (matTInv • w).re = w.re - 1 at h
      linarith
    have him' : (matTInv • w).im = w.im := by
      have h := congr_arg Complex.im hcoe
      simp only [Complex.sub_im, Complex.one_im, sub_zero] at h
      exact h
    refine ⟨⟨?_, ?_⟩, fun _ => by linarith⟩
    · rw [hre']; norm_num
    · rw [hre', him']; nlinarith
  · by_cases hcirc : w.re ^ 2 + w.im ^ 2 = 1 ∧ 0 < w.re
    · refine ⟨matS, ?_⟩
      have hmul : ((matS • w : UpperHalfPlane) : ℂ) * (w : ℂ) = -1 := by
        simpa [matS] using sl2_smul_mul matS w
      have hw_ne : (w : ℂ) ≠ 0 := by
        intro h0
        have := congr_arg Complex.im h0
        simp only [Complex.zero_im] at this
        exact ne_of_gt w.im_pos this
      have hconj : (-starRingEnd ℂ (w : ℂ)) * (w : ℂ) = -1 := by
        apply Complex.ext
        · simp only [Complex.mul_re, Complex.neg_re, Complex.conj_re, Complex.neg_im,
            Complex.conj_im, Complex.one_re, neg_neg]
          change -w.re * w.re - w.im * w.im = -1
          nlinarith [hcirc.1]
        · simp only [Complex.mul_im, Complex.neg_re, Complex.conj_re, Complex.neg_im,
            Complex.conj_im, Complex.one_im, neg_neg]
          ring
      have hcoe : ((matS • w : UpperHalfPlane) : ℂ) = -starRingEnd ℂ (w : ℂ) :=
        mul_right_cancel₀ hw_ne (hmul.trans hconj.symm)
      have hre' : (matS • w).re = -w.re := by
        have h := congr_arg Complex.re hcoe
        simpa using h
      have him' : (matS • w).im = w.im := by
        have h := congr_arg Complex.im hcoe
        simpa using h
      refine ⟨⟨?_, ?_⟩, fun _ => by linarith [hcirc.2]⟩
      · rw [hre', abs_neg]; exact habs
      · rw [hre', him']; nlinarith [hcirc.1]
    · refine ⟨1, ?_⟩
      rw [one_smul]
      refine ⟨⟨habs, hnorm⟩, ?_⟩
      rintro (habs_eq | hnorm_eq)
      · rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp habs_eq with h | h
        · exact absurd h hre
        · linarith
      · exact le_of_not_gt fun hpos => hcirc ⟨hnorm_eq, hpos⟩

private lemma strictFundDom_mem_bounds {z : UpperHalfPlane} (hz : z ∈ strictFundDom) :
    -(1 / 2 : ℝ) ≤ z.re ∧ z.re < 1 / 2 ∧ 1 ≤ z.re ^ 2 + z.im ^ 2 ∧
      (z.re ^ 2 + z.im ^ 2 = 1 → z.re ≤ 0) := by
  obtain ⟨⟨habs, hnorm⟩, hstrict⟩ := hz
  rw [abs_le] at habs
  refine ⟨habs.1, ?_, hnorm, fun h => hstrict (Or.inr h)⟩
  rcases habs.2.lt_or_eq with hlt | heq
  · exact hlt
  · have hle : z.re ≤ 0 := hstrict (Or.inl (by rw [heq]; norm_num))
    linarith

private lemma strictFundDom_unique_of_im_le_of_c_nonneg
    (z₁ z₂ : UpperHalfPlane) (hz₁ : z₁ ∈ strictFundDom) (hz₂ : z₂ ∈ strictFundDom)
    (him : z₁.im ≤ z₂.im) (a b c d : ℤ) (hc : 0 ≤ c) (hdet : a * d - b * c = 1)
    (heq : (z₂ : ℂ) * ((c : ℂ) * (z₁ : ℂ) + (d : ℂ)) = (a : ℂ) * (z₁ : ℂ) + (b : ℂ)) :
    z₁ = z₂ := by
  obtain ⟨hx₁_lo, hx₁_hi, hnorm₁, hstrict₁⟩ := strictFundDom_mem_bounds hz₁
  obtain ⟨hx₂_lo, hx₂_hi, _, hstrict₂⟩ := strictFundDom_mem_bounds hz₂
  have hy₁ : 0 < z₁.im := z₁.im_pos
  have hy₂ : 0 < z₂.im := z₂.im_pos
  have hre : z₂.re * ((c : ℝ) * z₁.re + (d : ℝ)) - z₂.im * ((c : ℝ) * z₁.im) =
      (a : ℝ) * z₁.re + (b : ℝ) := by
    have h := congr_arg Complex.re heq
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
      Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero, add_zero] at h
    exact h
  have him_eq : z₂.re * ((c : ℝ) * z₁.im) + z₂.im * ((c : ℝ) * z₁.re + (d : ℝ)) =
      (a : ℝ) * z₁.im := by
    have h := congr_arg Complex.im heq
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
      Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero, add_zero] at h
    exact h
  have hdetR : (a : ℝ) * (d : ℝ) - (b : ℝ) * (c : ℝ) = 1 := by exact_mod_cast hdet
  have hnorm_im : z₂.im * (((c : ℝ) * z₁.re + (d : ℝ)) ^ 2 + ((c : ℝ) * z₁.im) ^ 2) = z₁.im := by
    linear_combination ((c : ℝ) * z₁.re + (d : ℝ)) * him_eq -
      ((c : ℝ) * z₁.im) * hre + z₁.im * hdetR
  have hden_le : ((c : ℝ) * z₁.re + (d : ℝ)) ^ 2 + ((c : ℝ) * z₁.im) ^ 2 ≤ 1 := by
    nlinarith
  have hc_lt_two : c < 2 := by
    by_contra h
    have hcR : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (show (2 : ℤ) ≤ c by omega)
    have hy₁_sq : (3 / 4 : ℝ) ≤ z₁.im ^ 2 := by nlinarith
    have hc_sq : (4 : ℝ) ≤ (c : ℝ) ^ 2 := by nlinarith
    nlinarith [sq_nonneg ((c : ℝ) * z₁.re + (d : ℝ))]
  have hc_cases : c = 0 ∨ c = 1 := by omega
  rcases hc_cases with rfl | rfl
  · simp only [mul_zero, sub_zero] at hdet
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [Int.cast_zero, zero_mul, zero_add, Int.cast_one, mul_one, one_mul] at hre him_eq
      have hb_lt : b < 1 := by
        have : (b : ℝ) < 1 := by linarith
        exact_mod_cast this
      have hb_gt : -1 < b := by
        have : (-1 : ℝ) < (b : ℝ) := by linarith
        exact_mod_cast this
      have hb0 : b = 0 := by omega
      subst hb0
      exact uhp_ext (by rw [Int.cast_zero] at hre; linarith) (by linarith)
    · simp only [Int.cast_zero, zero_mul, zero_add, Int.cast_neg, Int.cast_one] at hre him_eq
      have hb_lt : b < 1 := by
        have : (b : ℝ) < 1 := by linarith
        exact_mod_cast this
      have hb_gt : -1 < b := by
        have : (-1 : ℝ) < (b : ℝ) := by linarith
        exact_mod_cast this
      have hb0 : b = 0 := by omega
      subst hb0
      exact uhp_ext (by rw [Int.cast_zero] at hre; linarith) (by linarith)
  · simp only [Int.cast_one, one_mul] at hre him_eq hnorm_im hden_le
    have hd_cases : d = 0 ∨ d = 1 := by
      have hd_prod : (d : ℝ) * ((d : ℝ) + 2 * z₁.re) ≤ 0 := by nlinarith
      have hd_ge : 0 ≤ d := by
        by_contra h
        have hd_le : (d : ℝ) ≤ -1 := by exact_mod_cast (show d ≤ -1 by omega)
        nlinarith
      have hd_le : d ≤ 1 := by
        by_contra h
        have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show (2 : ℤ) ≤ d by omega)
        nlinarith
      omega
    rcases hd_cases with rfl | rfl
    · simp only [Int.cast_zero, add_zero] at him_eq hnorm_im hden_le
      have hnorm₁_eq : z₁.re ^ 2 + z₁.im ^ 2 = 1 := by linarith
      have hx₁_le0 : z₁.re ≤ 0 := hstrict₁ hnorm₁_eq
      have hy_eq : z₂.im = z₁.im := by
        rw [hnorm₁_eq, mul_one] at hnorm_im
        exact hnorm_im
      have hsum : z₁.re + z₂.re = (a : ℝ) := by
        have h0 : (z₁.re + z₂.re - (a : ℝ)) * z₁.im = 0 := by
          rw [hy_eq] at him_eq
          linarith
        rcases mul_eq_zero.mp h0 with h | h
        · linarith
        · linarith
      have ha_cases : a = -1 ∨ a = 0 := by
        have ha_ge : -1 ≤ a := by
          have : (-1 : ℝ) ≤ (a : ℝ) := by linarith
          exact_mod_cast this
        have ha_lt : a < 1 := by
          have : (a : ℝ) < 1 := by linarith
          exact_mod_cast this
        omega
      rcases ha_cases with rfl | rfl
      · exact uhp_ext (by simp at hsum; linarith) hy_eq.symm
      · simp only [Int.cast_zero] at hsum
        have hnorm₂_eq : z₂.re ^ 2 + z₂.im ^ 2 = 1 := by
          have hx : z₂.re = -z₁.re := by linarith
          rw [hx, hy_eq]
          nlinarith
        have hx₂_le0 : z₂.re ≤ 0 := hstrict₂ hnorm₂_eq
        exact uhp_ext (by linarith) hy_eq.symm
    · simp only [Int.cast_one] at him_eq hnorm_im hden_le
      have hx₁_eq : z₁.re = -(1 / 2) := by nlinarith
      have hden_eq : (z₁.re + 1) ^ 2 + z₁.im ^ 2 = 1 := by nlinarith
      have hy_eq : z₂.im = z₁.im := by
        rw [hden_eq, mul_one] at hnorm_im
        exact hnorm_im
      have ha_eqR : z₂.re + 1 / 2 = (a : ℝ) := by
        have h0 : (z₂.re + 1 / 2 - (a : ℝ)) * z₁.im = 0 := by
          rw [hy_eq, hx₁_eq] at him_eq
          linarith
        rcases mul_eq_zero.mp h0 with h | h
        · linarith
        · linarith
      have ha0 : a = 0 := by
        have ha_ge : 0 ≤ a := by
          have : (0 : ℝ) ≤ (a : ℝ) := by linarith
          exact_mod_cast this
        have ha_lt : a < 1 := by
          have : (a : ℝ) < 1 := by linarith
          exact_mod_cast this
        omega
      subst ha0
      exact uhp_ext (by simp at ha_eqR; linarith) hy_eq.symm

private lemma strictFundDom_unique_of_im_le
    (z₁ z₂ : UpperHalfPlane) (hz₁ : z₁ ∈ strictFundDom) (hz₂ : z₂ ∈ strictFundDom)
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (hγ : γ • z₁ = z₂) (him : z₁.im ≤ z₂.im) :
    z₁ = z₂ := by
  let a := γ.1 0 0
  let b := γ.1 0 1
  let c := γ.1 1 0
  let d := γ.1 1 1
  have hdet : a * d - b * c = 1 := (Matrix.det_fin_two γ.1).symm.trans γ.prop
  have heq : (z₂ : ℂ) * ((c : ℂ) * (z₁ : ℂ) + (d : ℂ)) = (a : ℂ) * (z₁ : ℂ) + (b : ℂ) := by
    rw [← hγ]
    exact sl2_smul_mul γ z₁
  by_cases hc : 0 ≤ c
  · exact strictFundDom_unique_of_im_le_of_c_nonneg z₁ z₂ hz₁ hz₂ him a b c d hc hdet heq
  · refine strictFundDom_unique_of_im_le_of_c_nonneg z₁ z₂ hz₁ hz₂ him (-a) (-b) (-c) (-d)
      (by omega) (by linear_combination hdet) ?_
    push_cast
    linear_combination -heq

theorem strictFundDom_exists_unique :
    (∀ z : UpperHalfPlane,
      ∃ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ, γ • z ∈ strictFundDom) ∧
    (∀ z₁ z₂ : UpperHalfPlane, z₁ ∈ strictFundDom → z₂ ∈ strictFundDom →
      ∀ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ, γ • z₁ = z₂ → z₁ = z₂) := by
  refine ⟨?_, ?_⟩
  · intro z
    obtain ⟨γ₀, hγ₀⟩ := ModularGroup.exists_smul_mem_fd z
    set w : UpperHalfPlane := γ₀ • z
    have hw : w ∈ fundDom := by
      refine ⟨hγ₀.2, ?_⟩
      have h1 := hγ₀.1
      rw [Complex.normSq_apply] at h1
      change 1 ≤ w.re * w.re + w.im * w.im at h1
      linarith [sq w.re, sq w.im]
    obtain ⟨g, hg⟩ := exists_smul_mem_strictFundDom_of_fundDom hw
    refine ⟨g * γ₀, ?_⟩
    rw [mul_smul]
    exact hg
  · intro z₁ z₂ hz₁ hz₂ γ hγ
    rcases le_total z₁.im z₂.im with him | him
    · exact strictFundDom_unique_of_im_le z₁ z₂ hz₁ hz₂ γ hγ him
    · refine (strictFundDom_unique_of_im_le z₂ z₁ hz₂ hz₁ γ⁻¹ ?_ him).symm
      rw [← hγ, inv_smul_smul]

end Cl3DhN2Lattice
end
