import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.circumcenter_coordinates`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.circumcenter_coordinates`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/circumcenter_coordinates/`
belong to this obligation.
-/

set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

open scoped EuclideanGeometry RealInnerProductSpace
open Affine Module

namespace Submission.Obl.circumcenter_coordinates

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)]

lemma eq_inner_smul_add (b : OrthonormalBasis (Fin 2) ℝ V) (v : V) :
    v = ⟪b 0, v⟫ • b 0 + ⟪b 1, v⟫ • b 1 := by
  have h := b.sum_repr' v
  rw [Fin.sum_univ_two] at h
  exact h.symm

lemma inner_b0_add (b : OrthonormalBasis (Fin 2) ℝ V) (a c : ℝ) :
    ⟪b 0, a • b 0 + c • b 1⟫ = a := by
  simp [inner_add_right, inner_smul_right, b.inner_eq_ite]

lemma inner_b1_add (b : OrthonormalBasis (Fin 2) ℝ V) (a c : ℝ) :
    ⟪b 1, a • b 0 + c • b 1⟫ = c := by
  simp [inner_add_right, inner_smul_right, b.inner_eq_ite]

lemma inner_add_b0 (b : OrthonormalBasis (Fin 2) ℝ V) (a c : ℝ) :
    ⟪a • b 0 + c • b 1, b 0⟫ = a := by
  simp [inner_add_left, inner_smul_left, b.inner_eq_ite]

lemma inner_add_b1 (b : OrthonormalBasis (Fin 2) ℝ V) (a c : ℝ) :
    ⟪a • b 0 + c • b 1, b 1⟫ = c := by
  simp [inner_add_left, inner_smul_left, b.inner_eq_ite]

lemma norm_sq_pair (b : OrthonormalBasis (Fin 2) ℝ V) (a c : ℝ) :
    ‖a • b 0 + c • b 1‖ ^ 2 = a ^ 2 + c ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul]
  simp [real_inner_smul_left, real_inner_smul_right, b.inner_eq_zero (by decide : (0:Fin 2) ≠ 1), sq_abs]

lemma norm_sq_smul (b : OrthonormalBasis (Fin 2) ℝ V) (a : ℝ) :
    ‖a • b 0‖ ^ 2 = a ^ 2 := by
  rw [norm_smul]
  simp [sq_abs]

lemma dist_sq_pair (b : OrthonormalBasis (Fin 2) ℝ V) (X Y A : P) (a c a' c' : ℝ)
    (hX : X -ᵥ A = a • b 0 + c • b 1) (hY : Y -ᵥ A = a' • b 0 + c' • b 1) :
    dist X Y ^ 2 = (a - a') ^ 2 + (c - c') ^ 2 := by
  rw [dist_eq_norm_vsub V X Y]
  have h : X -ᵥ Y = (a - a') • b 0 + (c - c') • b 1 := by
    rw [← vsub_sub_vsub_cancel_right (p₁ := X) (p₂ := Y) (p₃ := A), hX, hY]
    module
  rw [h, norm_sq_pair]

lemma div_mul_cancel_pair (L A B : ℝ) (hL : L ≠ 0) :
    L ^ 2 * A / (L ^ 2 * A - L ^ 2 * B) = A / (A - B) := by
  by_cases h : A - B = 0
  · have hAB : A = B := by linarith
    rw [hAB]
    simp
  · have hden : L ^ 2 * A - L ^ 2 * B ≠ 0 := by
      have he : L ^ 2 * A - L ^ 2 * B = L ^ 2 * (A - B) := by ring
      rw [he]
      exact mul_ne_zero (pow_ne_zero 2 hL) h
    field_simp

end Submission.Obl.circumcenter_coordinates

open Submission.Obl.circumcenter_coordinates

/-- The main theorem: coordinates of `O₂ - O₁` and `P - O₁` in the frame. -/
theorem Submission.circumcenter_coordinates : ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)] (A B C D E F X O₁ O₂ : P) (affineIndependent_ABC : AffineIndependent ℝ ![A, B, C]) (acuteAngled_ABC : (⟨_, affineIndependent_ABC⟩ : Affine.Triangle ℝ P).AcuteAngled) (AC_lt_AB : dist A C < dist A B) (D_mem_interior_ABC : D ∈ (⟨_, affineIndependent_ABC⟩ : Affine.Triangle ℝ P).interior) (angle_DAB_eq_angle_CAD : EuclideanGeometry.angle D A B = EuclideanGeometry.angle C A D) (wbtw_A_E_C : Wbtw ℝ A E C) (angle_ADE_eq_angle_BCD : EuclideanGeometry.angle A D E = EuclideanGeometry.angle B C D) (wbtw_A_F_B : Wbtw ℝ A F B) (angle_FDA_eq_angle_DBC : EuclideanGeometry.angle F D A = EuclideanGeometry.angle D B C) (X_mem_AC : X ∈ line[ℝ, A, C]) (CX_eq_BX : dist C X = dist B X) (affineIndependent_ADC : AffineIndependent ℝ ![A, D, C]) (O₁_eq_circumcenter_ADC : O₁ = (⟨_, affineIndependent_ADC⟩ : Affine.Triangle ℝ P).circumcenter) (affineIndependent_EXD : AffineIndependent ℝ ![E, X, D]) (O₂_eq_circumcenter_EXD : O₂ = (⟨_, affineIndependent_EXD⟩ : Affine.Triangle ℝ P).circumcenter) (b : OrthonormalBasis (Fin 2) ℝ V) (bb kk dd hh ee xx : ℝ), inner ℝ (b 0) (C -ᵥ A) = dist A C ∧ inner ℝ (b 1) (C -ᵥ A) = 0 ∧ inner ℝ (b 0) (B -ᵥ A) = dist A C * bb ∧ inner ℝ (b 1) (B -ᵥ A) = dist A C * kk ∧ inner ℝ (b 0) (D -ᵥ A) = dist A C * dd ∧ inner ℝ (b 1) (D -ᵥ A) = dist A C * hh ∧ inner ℝ (b 0) (E -ᵥ A) = dist A C * ee ∧ inner ℝ (b 1) (E -ᵥ A) = 0 ∧ inner ℝ (b 0) (X -ᵥ A) = dist A C * xx ∧ inner ℝ (b 1) (X -ᵥ A) = 0 → hh ≠ 0 → inner ℝ (b 0) (O₂ -ᵥ O₁) = dist A C * (((ee + xx) / 2) - (1 / 2)) ∧ inner ℝ (b 1) (O₂ -ᵥ O₁) = dist A C * (((((ee + xx) / 2 - dd) ^ 2 + hh ^ 2 - ((xx - ee) / 2) ^ 2) / (2 * hh)) - ((dd ^ 2 + hh ^ 2 - dd) / (2 * hh))) ∧ inner ℝ (b 0) ((AffineMap.lineMap B C (dist B D ^ 2 / (dist B D ^ 2 - dist C D ^ 2))) -ᵥ O₁) = dist A C * ((bb + (((bb - dd) ^ 2 + (kk - hh) ^ 2) / (((bb - dd) ^ 2 + (kk - hh) ^ 2) - ((dd - 1) ^ 2 + hh ^ 2))) * (1 - bb)) - (1 / 2)) ∧ inner ℝ (b 1) ((AffineMap.lineMap B C (dist B D ^ 2 / (dist B D ^ 2 - dist C D ^ 2))) -ᵥ O₁) = dist A C * ((kk + (((bb - dd) ^ 2 + (kk - hh) ^ 2) / (((bb - dd) ^ 2 + (kk - hh) ^ 2) - ((dd - 1) ^ 2 + hh ^ 2))) * (0 - kk)) - ((dd ^ 2 + hh ^ 2 - dd) / (2 * hh))) := by
  intro V P _ _ _ _ _ A B C D E F X O₁ O₂ hABC hAcute hAClt hDint hang hAEC hADE hAFB hFDA hXAC hCX hADC hO₁ hEXD hO₂ b bb kk dd hh ee xx hcoord hhne
  obtain ⟨hC0, hC1, hB0, hB1, hD0, hD1, hE0, hE1, hX0, hX1⟩ := hcoord
  set L : ℝ := dist A C with hLdef
  set t : ℝ := dist B D ^ 2 / (dist B D ^ 2 - dist C D ^ 2) with htdef
  have hACne : A ≠ C := by
    intro h
    have h1 : (0 : Fin 3) = 2 := hADC.injective (by simpa [h])
    exact absurd h1 (by decide)
  have hL : L ≠ 0 := by
    rw [hLdef]
    exact (dist_pos.mpr hACne).ne'
  have hEXne : E ≠ X := by
    intro h
    have h1 : (0 : Fin 3) = 1 := hEXD.injective (by simpa [h])
    exact absurd h1 (by decide)
  -- coordinate hypotheses phrased with L
  have hC0' : ⟪b 0, C -ᵥ A⟫ = L := by rw [hLdef]; exact hC0
  have hB0' : ⟪b 0, B -ᵥ A⟫ = L * bb := by rw [hLdef]; exact hB0
  have hB1' : ⟪b 1, B -ᵥ A⟫ = L * kk := by rw [hLdef]; exact hB1
  have hD0' : ⟪b 0, D -ᵥ A⟫ = L * dd := by rw [hLdef]; exact hD0
  have hD1' : ⟪b 1, D -ᵥ A⟫ = L * hh := by rw [hLdef]; exact hD1
  have hE0' : ⟪b 0, E -ᵥ A⟫ = L * ee := by rw [hLdef]; exact hE0
  have hX0' : ⟪b 0, X -ᵥ A⟫ = L * xx := by rw [hLdef]; exact hX0
  -- vector forms
  have hCvec : C -ᵥ A = L • b 0 := by
    rw [eq_inner_smul_add b (C -ᵥ A), hC0', hC1]
    simp
  have hBvec : B -ᵥ A = (L * bb) • b 0 + (L * kk) • b 1 := by
    rw [eq_inner_smul_add b (B -ᵥ A), hB0', hB1']
  have hDvec : D -ᵥ A = (L * dd) • b 0 + (L * hh) • b 1 := by
    rw [eq_inner_smul_add b (D -ᵥ A), hD0', hD1']
  have hEvec : E -ᵥ A = (L * ee) • b 0 := by
    rw [eq_inner_smul_add b (E -ᵥ A), hE0', hE1]
    simp
  have hXvec : X -ᵥ A = (L * xx) • b 0 := by
    rw [eq_inner_smul_add b (X -ᵥ A), hX0', hX1]
    simp
  -- distance facts for O₁
  have hdA1 : dist A O₁ = dist C O₁ := by
    have h1 : dist A O₁ = (⟨![A, D, C], hADC⟩ : Affine.Triangle ℝ P).circumradius := by
      rw [hO₁]
      simpa using Simplex.dist_circumcenter_eq_circumradius (s := (⟨![A, D, C], hADC⟩ : Affine.Triangle ℝ P)) 0
    have h2 : dist C O₁ = (⟨![A, D, C], hADC⟩ : Affine.Triangle ℝ P).circumradius := by
      rw [hO₁]
      simpa using Simplex.dist_circumcenter_eq_circumradius (s := (⟨![A, D, C], hADC⟩ : Affine.Triangle ℝ P)) 2
    rw [h1, h2]
  have hdA2 : dist A O₁ = dist D O₁ := by
    have h1 : dist A O₁ = (⟨![A, D, C], hADC⟩ : Affine.Triangle ℝ P).circumradius := by
      rw [hO₁]
      simpa using Simplex.dist_circumcenter_eq_circumradius (s := (⟨![A, D, C], hADC⟩ : Affine.Triangle ℝ P)) 0
    have h2 : dist D O₁ = (⟨![A, D, C], hADC⟩ : Affine.Triangle ℝ P).circumradius := by
      rw [hO₁]
      simpa using Simplex.dist_circumcenter_eq_circumradius (s := (⟨![A, D, C], hADC⟩ : Affine.Triangle ℝ P)) 1
    rw [h1, h2]
  have hnorm1 : ‖O₁ -ᵥ A‖ ^ 2 = ‖O₁ -ᵥ C‖ ^ 2 := by
    rw [← dist_eq_norm_vsub' V A O₁, ← dist_eq_norm_vsub' V C O₁, hdA1]
  have hCDsub : O₁ -ᵥ C = (O₁ -ᵥ A) - (C -ᵥ A) :=
    (vsub_sub_vsub_cancel_right (p₁ := O₁) (p₂ := C) (p₃ := A)).symm
  have hinner1 : 2 * ⟪O₁ -ᵥ A, C -ᵥ A⟫ = ‖C -ᵥ A‖ ^ 2 := by
    have h := norm_sub_sq_real (O₁ -ᵥ A) (C -ᵥ A)
    rw [← hCDsub] at h
    linarith [h, hnorm1]
  have hinnerC : ⟪O₁ -ᵥ A, C -ᵥ A⟫ = L * ⟪O₁ -ᵥ A, b 0⟫ := by
    rw [hCvec, real_inner_smul_right]
  have hCsq : ‖C -ᵥ A‖ ^ 2 = L ^ 2 := by
    rw [hCvec]
    exact norm_sq_smul b L
  have hO1_0 : ⟪b 0, O₁ -ᵥ A⟫ = L / 2 := by
    have h := hinner1
    rw [hinnerC, hCsq, real_inner_comm (b 0) (O₁ -ᵥ A)] at h
    have h2 : 2 * ⟪b 0, O₁ -ᵥ A⟫ = L := by
      have hmul : L * (2 * ⟪b 0, O₁ -ᵥ A⟫) = L * L := by linear_combination h
      exact mul_left_cancel₀ hL hmul
    rw [eq_div_iff two_ne_zero]
    linarith
  have hDvecSq : ‖D -ᵥ A‖ ^ 2 = (L * dd) ^ 2 + (L * hh) ^ 2 := by
    rw [hDvec, norm_sq_pair]
  have hnorm2 : ‖O₁ -ᵥ A‖ ^ 2 = ‖O₁ -ᵥ D‖ ^ 2 := by
    rw [← dist_eq_norm_vsub' V A O₁, ← dist_eq_norm_vsub' V D O₁, hdA2]
  have hDsub : O₁ -ᵥ D = (O₁ -ᵥ A) - (D -ᵥ A) :=
    (vsub_sub_vsub_cancel_right (p₁ := O₁) (p₂ := D) (p₃ := A)).symm
  have hinner2 : 2 * ⟪O₁ -ᵥ A, D -ᵥ A⟫ = ‖D -ᵥ A‖ ^ 2 := by
    have h := norm_sub_sq_real (O₁ -ᵥ A) (D -ᵥ A)
    rw [← hDsub] at h
    linarith [h, hnorm2]
  have hinnerD : ⟪O₁ -ᵥ A, D -ᵥ A⟫ = L * dd * ⟪O₁ -ᵥ A, b 0⟫ + L * hh * ⟪O₁ -ᵥ A, b 1⟫ := by
    rw [hDvec, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hO1_1 : ⟪b 1, O₁ -ᵥ A⟫ = L * (dd ^ 2 + hh ^ 2 - dd) / (2 * hh) := by
    have h := hinner2
    rw [hinnerD, hDvecSq] at h
    have h0 : ⟪O₁ -ᵥ A, b 0⟫ = L / 2 := by
      rw [real_inner_comm (b 0) (O₁ -ᵥ A)]
      exact hO1_0
    rw [h0] at h
    have h2 : 2 * hh * ⟪O₁ -ᵥ A, b 1⟫ = L * (dd ^ 2 + hh ^ 2 - dd) := by
      have hmul : L * (L * dd + 2 * hh * ⟪O₁ -ᵥ A, b 1⟫) = L * (L * (dd ^ 2 + hh ^ 2)) := by
        linear_combination h
      have hc : L * dd + 2 * hh * ⟪O₁ -ᵥ A, b 1⟫ = L * (dd ^ 2 + hh ^ 2) :=
        mul_left_cancel₀ hL hmul
      rw [mul_sub]
      linarith
    rw [real_inner_comm (O₁ -ᵥ A) (b 1), eq_div_iff (mul_ne_zero two_ne_zero hhne)]
    linarith
  -- distance facts for O₂
  have hdE1 : dist E O₂ = dist X O₂ := by
    have h1 : dist E O₂ = (⟨![E, X, D], hEXD⟩ : Affine.Triangle ℝ P).circumradius := by
      rw [hO₂]
      simpa using Simplex.dist_circumcenter_eq_circumradius (s := (⟨![E, X, D], hEXD⟩ : Affine.Triangle ℝ P)) 0
    have h2 : dist X O₂ = (⟨![E, X, D], hEXD⟩ : Affine.Triangle ℝ P).circumradius := by
      rw [hO₂]
      simpa using Simplex.dist_circumcenter_eq_circumradius (s := (⟨![E, X, D], hEXD⟩ : Affine.Triangle ℝ P)) 1
    rw [h1, h2]
  have hdE2 : dist E O₂ = dist D O₂ := by
    have h1 : dist E O₂ = (⟨![E, X, D], hEXD⟩ : Affine.Triangle ℝ P).circumradius := by
      rw [hO₂]
      simpa using Simplex.dist_circumcenter_eq_circumradius (s := (⟨![E, X, D], hEXD⟩ : Affine.Triangle ℝ P)) 0
    have h2 : dist D O₂ = (⟨![E, X, D], hEXD⟩ : Affine.Triangle ℝ P).circumradius := by
      rw [hO₂]
      simpa using Simplex.dist_circumcenter_eq_circumradius (s := (⟨![E, X, D], hEXD⟩ : Affine.Triangle ℝ P)) 2
    rw [h1, h2]
  have hxe : ee ≠ xx := by
    intro h
    apply hEXne
    have h1 : E -ᵥ A = X -ᵥ A := by rw [hEvec, hXvec, h]
    exact vsub_left_cancel h1
  have hxe' : xx - ee ≠ 0 := sub_ne_zero.mpr hxe.symm
  have hEx2 : ‖E -ᵥ A‖ ^ 2 = (L * ee) ^ 2 := by
    rw [hEvec]
    exact norm_sq_smul b (L * ee)
  have hXx2 : ‖X -ᵥ A‖ ^ 2 = (L * xx) ^ 2 := by
    rw [hXvec]
    exact norm_sq_smul b (L * xx)
  have hinnerX : ⟪O₂ -ᵥ A, X -ᵥ A⟫ = L * xx * ⟪O₂ -ᵥ A, b 0⟫ := by
    rw [hXvec, real_inner_smul_right]
  have hinnerE : ⟪O₂ -ᵥ A, E -ᵥ A⟫ = L * ee * ⟪O₂ -ᵥ A, b 0⟫ := by
    rw [hEvec, real_inner_smul_right]
  have hnormEX : ‖O₂ -ᵥ A - (E -ᵥ A)‖ ^ 2 = ‖O₂ -ᵥ A - (X -ᵥ A)‖ ^ 2 := by
    rw [vsub_sub_vsub_cancel_right (p₁ := O₂) (p₂ := E) (p₃ := A),
      vsub_sub_vsub_cancel_right (p₁ := O₂) (p₂ := X) (p₃ := A)]
    rw [← dist_eq_norm_vsub' V E O₂, ← dist_eq_norm_vsub' V X O₂]
    exact congrArg (fun r => r ^ 2) hdE1
  have hinner_ex : 2 * ⟪O₂ -ᵥ A, X -ᵥ A⟫ - 2 * ⟪O₂ -ᵥ A, E -ᵥ A⟫
      = ‖X -ᵥ A‖ ^ 2 - ‖E -ᵥ A‖ ^ 2 := by
    have h1 := norm_sub_sq_real (O₂ -ᵥ A) (E -ᵥ A)
    have h2 := norm_sub_sq_real (O₂ -ᵥ A) (X -ᵥ A)
    linarith [h1, h2, hnormEX]
  have hO2_0 : ⟪b 0, O₂ -ᵥ A⟫ = L * (ee + xx) / 2 := by
    have h := hinner_ex
    rw [hinnerX, hinnerE, hXx2, hEx2] at h
    have hc : 2 * ⟪O₂ -ᵥ A, b 0⟫ = L * (xx + ee) := by
      have hmul : L * (xx - ee) * (2 * ⟪O₂ -ᵥ A, b 0⟫)
          = L * (xx - ee) * (L * (xx + ee)) := by linear_combination h
      exact mul_left_cancel₀ (mul_ne_zero hL hxe') hmul
    rw [real_inner_comm (O₂ -ᵥ A) (b 0), eq_div_iff two_ne_zero]
    linarith
  have hnormDE : ‖O₂ -ᵥ A - (D -ᵥ A)‖ ^ 2 = ‖O₂ -ᵥ A - (E -ᵥ A)‖ ^ 2 := by
    rw [vsub_sub_vsub_cancel_right (p₁ := O₂) (p₂ := D) (p₃ := A),
      vsub_sub_vsub_cancel_right (p₁ := O₂) (p₂ := E) (p₃ := A)]
    rw [← dist_eq_norm_vsub' V D O₂, ← dist_eq_norm_vsub' V E O₂]
    exact congrArg (fun r => r ^ 2) hdE2.symm
  have hinner_de : 2 * ⟪O₂ -ᵥ A, D -ᵥ A⟫ - 2 * ⟪O₂ -ᵥ A, E -ᵥ A⟫
      = ‖D -ᵥ A‖ ^ 2 - ‖E -ᵥ A‖ ^ 2 := by
    have h1 := norm_sub_sq_real (O₂ -ᵥ A) (E -ᵥ A)
    have h2 := norm_sub_sq_real (O₂ -ᵥ A) (D -ᵥ A)
    linarith [h1, h2, hnormDE]
  have hinnerD2 : ⟪O₂ -ᵥ A, D -ᵥ A⟫ = L * dd * ⟪O₂ -ᵥ A, b 0⟫ + L * hh * ⟪O₂ -ᵥ A, b 1⟫ := by
    rw [hDvec, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hO2_1 : ⟪b 1, O₂ -ᵥ A⟫
      = L * ((dd ^ 2 + hh ^ 2 - ee ^ 2) - (dd - ee) * (xx + ee)) / (2 * hh) := by
    have h := hinner_de
    rw [hinnerD2, hinnerE, hDvecSq, hEx2] at h
    have h0 : ⟪O₂ -ᵥ A, b 0⟫ = L * (ee + xx) / 2 := by
      rw [real_inner_comm (b 0) (O₂ -ᵥ A)]
      exact hO2_0
    rw [h0] at h
    have h2 : 2 * hh * ⟪O₂ -ᵥ A, b 1⟫ = L * ((dd ^ 2 + hh ^ 2 - ee ^ 2) - (dd - ee) * (xx + ee)) := by
      have hmul : L * (2 * hh * ⟪O₂ -ᵥ A, b 1⟫)
          = L * (L * ((dd ^ 2 + hh ^ 2 - ee ^ 2) - (dd - ee) * (xx + ee))) := by
        linear_combination h
      exact mul_left_cancel₀ hL hmul
    rw [real_inner_comm (O₂ -ᵥ A) (b 1), eq_div_iff (mul_ne_zero two_ne_zero hhne)]
    linarith
  -- the tangent point P
  have hPvec : (AffineMap.lineMap B C t) -ᵥ A = (1 - t) • (B -ᵥ A) + t • (C -ᵥ A) := by
    rw [AffineMap.lineMap_apply, vadd_vsub_assoc]
    rw [← vsub_sub_vsub_cancel_right (p₁ := C) (p₂ := B) (p₃ := A), smul_sub]
    module
  have hPB0 : ⟪b 0, (AffineMap.lineMap B C t) -ᵥ A⟫ = L * ((1 - t) * bb + t) := by
    rw [hPvec, inner_add_right, real_inner_smul_right, real_inner_smul_right, hB0', hC0']
    ring
  have hPB1 : ⟪b 1, (AffineMap.lineMap B C t) -ᵥ A⟫ = L * ((1 - t) * kk) := by
    rw [hPvec, inner_add_right, real_inner_smul_right, real_inner_smul_right, hB1', hC1]
    ring
  have hBDsq : dist B D ^ 2 = L ^ 2 * ((bb - dd) ^ 2 + (kk - hh) ^ 2) := by
    rw [dist_sq_pair b B D A (L * bb) (L * kk) (L * dd) (L * hh) hBvec hDvec]
    ring
  have hCDsq : dist C D ^ 2 = L ^ 2 * ((dd - 1) ^ 2 + hh ^ 2) := by
    have hC' : C -ᵥ A = L • b 0 + (0 : ℝ) • b 1 := by rw [hCvec]; simp
    rw [dist_sq_pair b C D A L 0 (L * dd) (L * hh) hC' hDvec]
    ring
  have ht : t = ((bb - dd) ^ 2 + (kk - hh) ^ 2)
      / (((bb - dd) ^ 2 + (kk - hh) ^ 2) - ((dd - 1) ^ 2 + hh ^ 2)) := by
    rw [htdef, hBDsq, hCDsq]
    exact div_mul_cancel_pair L _ _ hL
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← vsub_sub_vsub_cancel_right (p₁ := O₂) (p₂ := O₁) (p₃ := A), inner_sub_right, hO2_0, hO1_0]
    ring
  · rw [← vsub_sub_vsub_cancel_right (p₁ := O₂) (p₂ := O₁) (p₃ := A), inner_sub_right, hO2_1, hO1_1]
    field_simp
    ring
  · rw [← vsub_sub_vsub_cancel_right (p₁ := AffineMap.lineMap B C t) (p₂ := O₁) (p₃ := A),
      inner_sub_right, hPB0, hO1_0, ht]
    ring
  · rw [← vsub_sub_vsub_cancel_right (p₁ := AffineMap.lineMap B C t) (p₂ := O₁) (p₃ := A),
      inner_sub_right, hPB1, hO1_1, ht]
    ring
