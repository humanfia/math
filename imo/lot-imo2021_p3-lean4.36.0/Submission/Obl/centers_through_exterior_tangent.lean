import Mathlib
import ChallengeDeps
import Submission.Obl.centers_ne
import Submission.Obl.exterior_point_param
import Submission.Obl.coordinate_frame
import Submission.Obl.circumcenter_coordinates
import Submission.Obl.determinant_identity
import Submission.Obl.algebra_vanishing
set_option linter.unusedVariables false

/-!
# `Submission.centers_through_exterior_tangent`

The glue: the proof of o006 from its six children.  See `PROOF.md` of the split.
-/

open Imo2021P3
open scoped EuclideanGeometry RealInnerProductSpace
open Affine Module

namespace Submission.Obl.centers_through_exterior_tangent

/-- Two vectors of a two-dimensional inner product space are equal if their scalar products
with both vectors of an orthonormal basis are equal. -/
lemma eq_of_inner_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (b : OrthonormalBasis (Fin 2) ℝ V) {u v : V}
    (h0 : inner ℝ (b 0) u = inner ℝ (b 0) v) (h1 : inner ℝ (b 1) u = inner ℝ (b 1) v) : u = v := by
  apply b.repr.injective
  ext i
  fin_cases i
  · simpa [OrthonormalBasis.repr_apply_apply] using h0
  · simpa [OrthonormalBasis.repr_apply_apply] using h1

/-- If the determinant of two vectors with respect to an orthonormal basis vanishes and the
first vector is non-zero, the second is a multiple of the first. -/
lemma eq_smul_of_det_eq_zero {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (b : OrthonormalBasis (Fin 2) ℝ V) {u v : V} (hu : u ≠ 0)
    (h : inner ℝ (b 0) u * inner ℝ (b 1) v - inner ℝ (b 1) u * inner ℝ (b 0) v = 0) :
    ∃ s : ℝ, v = s • u := by
  by_cases ha : inner ℝ (b 0) u = 0
  · have ha1 : inner ℝ (b 1) u ≠ 0 := by
      intro h1
      apply hu
      apply eq_of_inner_eq b <;> simp [ha, h1]
    have hc0 : inner ℝ (b 0) v = 0 := by
      rw [ha] at h
      have : inner ℝ (b 1) u * inner ℝ (b 0) v = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left ha1
    refine ⟨inner ℝ (b 1) v / inner ℝ (b 1) u, ?_⟩
    apply eq_of_inner_eq b
    · rw [inner_smul_right, hc0, ha, mul_zero]
    · rw [inner_smul_right]
      field_simp
  · refine ⟨inner ℝ (b 0) v / inner ℝ (b 0) u, ?_⟩
    apply eq_of_inner_eq b
    · rw [inner_smul_right]
      field_simp
    · have h1 : inner ℝ (b 0) u * inner ℝ (b 1) v = inner ℝ (b 1) u * inner ℝ (b 0) v := by
        linarith
      rw [inner_smul_right, div_mul_eq_mul_div, eq_div_iff ha]
      linarith [h1]

/-- In a two-dimensional inner product space, a vanishing determinant with respect to an
orthonormal basis means that the three points are collinear. -/
lemma mem_line_of_det_eq_zero {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)]
    (b : OrthonormalBasis (Fin 2) ℝ V) {X Y Z : P} (hXY : X ≠ Y)
    (h : inner ℝ (b 0) (Y -ᵥ X) * inner ℝ (b 1) (Z -ᵥ X)
        - inner ℝ (b 1) (Y -ᵥ X) * inner ℝ (b 0) (Z -ᵥ X) = 0) :
    Z ∈ line[ℝ, X, Y] := by
  have hu : Y -ᵥ X ≠ 0 := by
    intro h0
    have hYX : Y = X := by rwa [vsub_eq_zero_iff_eq] at h0
    exact hXY hYX.symm
  obtain ⟨s, hs⟩ := eq_smul_of_det_eq_zero b hu h
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  refine ⟨s, ?_⟩
  rw [AffineMap.lineMap_apply]
  rw [← hs]
  exact vsub_vadd Z X

end Submission.Obl.centers_through_exterior_tangent

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
variable [NormedAddTorsor V P] [Fact (finrank ℝ V = 2)]

theorem Submission.centers_through_exterior_tangent : ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)] (A B C D E F X O₁ O₂ : P) (affineIndependent_ABC : AffineIndependent ℝ ![A, B, C]) (acuteAngled_ABC : (⟨_, affineIndependent_ABC⟩ : Affine.Triangle ℝ P).AcuteAngled) (AC_lt_AB : dist A C < dist A B) (D_mem_interior_ABC : D ∈ (⟨_, affineIndependent_ABC⟩ : Affine.Triangle ℝ P).interior) (angle_DAB_eq_angle_CAD : EuclideanGeometry.angle D A B = EuclideanGeometry.angle C A D) (wbtw_A_E_C : Wbtw ℝ A E C) (angle_ADE_eq_angle_BCD : EuclideanGeometry.angle A D E = EuclideanGeometry.angle B C D) (wbtw_A_F_B : Wbtw ℝ A F B) (angle_FDA_eq_angle_DBC : EuclideanGeometry.angle F D A = EuclideanGeometry.angle D B C) (X_mem_AC : X ∈ line[ℝ, A, C]) (CX_eq_BX : dist C X = dist B X) (affineIndependent_ADC : AffineIndependent ℝ ![A, D, C]) (O₁_eq_circumcenter_ADC : O₁ = (⟨_, affineIndependent_ADC⟩ : Affine.Triangle ℝ P).circumcenter) (affineIndependent_EXD : AffineIndependent ℝ ![E, X, D]) (O₂_eq_circumcenter_EXD : O₂ = (⟨_, affineIndependent_EXD⟩ : Affine.Triangle ℝ P).circumcenter), O₁ ≠ O₂ ∧ ∀ p : P, p ∈ line[ℝ, B, C] → ¬ Wbtw ℝ B p C → dist p B * dist p C = (dist p D) ^ 2 → p ∈ line[ℝ, O₁, O₂] := by
  intro V P _ _ _ _ _ A B C D E F X O₁ O₂ affineIndependent_ABC acuteAngled_ABC AC_lt_AB
    D_mem_interior_ABC angle_DAB_eq_angle_CAD wbtw_A_E_C angle_ADE_eq_angle_BCD wbtw_A_F_B
    angle_FDA_eq_angle_DBC X_mem_AC CX_eq_BX affineIndependent_ADC O₁_eq_circumcenter_ADC
    affineIndependent_EXD O₂_eq_circumcenter_EXD
  constructor
  · exact Submission.centers_ne A B C D E F X O₁ O₂ affineIndependent_ABC acuteAngled_ABC
      AC_lt_AB D_mem_interior_ABC angle_DAB_eq_angle_CAD wbtw_A_E_C angle_ADE_eq_angle_BCD
      wbtw_A_F_B angle_FDA_eq_angle_DBC X_mem_AC CX_eq_BX affineIndependent_ADC
      O₁_eq_circumcenter_ADC affineIndependent_EXD O₂_eq_circumcenter_EXD
  · intro p hpBC hpout hpprod
    obtain ⟨hBD, hpP⟩ :=
      Submission.exterior_point_param A B C D E F X O₁ O₂ affineIndependent_ABC
        acuteAngled_ABC AC_lt_AB D_mem_interior_ABC angle_DAB_eq_angle_CAD wbtw_A_E_C
        angle_ADE_eq_angle_BCD wbtw_A_F_B angle_FDA_eq_angle_DBC X_mem_AC CX_eq_BX
        affineIndependent_ADC O₁_eq_circumcenter_ADC affineIndependent_EXD
        O₂_eq_circumcenter_EXD p hpBC hpout hpprod
    obtain ⟨b, bb, kk, dd, hh, ee, xx, hC0, hC1, hB0, hB1, hD0, hD1, hE0, hE1, hX0, hX1,
      hh0, hTd, hH1, hH2, hH4⟩ :=
      Submission.coordinate_frame A B C D E F X O₁ O₂ affineIndependent_ABC acuteAngled_ABC
        AC_lt_AB D_mem_interior_ABC angle_DAB_eq_angle_CAD wbtw_A_E_C angle_ADE_eq_angle_BCD
        wbtw_A_F_B angle_FDA_eq_angle_DBC X_mem_AC CX_eq_BX affineIndependent_ADC
        O₁_eq_circumcenter_ADC affineIndependent_EXD O₂_eq_circumcenter_EXD hBD
    obtain ⟨hO1, hO2, hP1, hP2⟩ :=
      Submission.circumcenter_coordinates A B C D E F X O₁ O₂ affineIndependent_ABC
        acuteAngled_ABC AC_lt_AB D_mem_interior_ABC angle_DAB_eq_angle_CAD wbtw_A_E_C
        angle_ADE_eq_angle_BCD wbtw_A_F_B angle_FDA_eq_angle_DBC X_mem_AC CX_eq_BX
        affineIndependent_ADC O₁_eq_circumcenter_ADC affineIndependent_EXD
        O₂_eq_circumcenter_EXD b bb kk dd hh ee xx
        ⟨hC0, hC1, hB0, hB1, hD0, hD1, hE0, hE1, hX0, hX1⟩ hh0
    have hGp : -hh^2*kk^2*xx - ee*hh^2*kk^2 - dd^2*kk^2*xx - dd^2*ee*kk^2 + 2*bb*ee*hh^2*xx + 2*bb*dd^2*ee*xx - bb^2*hh^2*xx - bb^2*ee*hh^2 - bb^2*dd^2*xx - bb^2*dd^2*ee - 2*ee*hh^2*xx - 2*dd^2*ee*xx + 2*ee*hh*kk*xx - ee*kk^2*xx + hh^2*kk^2 + 2*dd*kk^2*xx + 2*dd*ee*kk^2 + dd^2*kk^2 - 2*bb*dd*ee*xx - bb^2*ee*xx + bb^2*hh^2 + 2*bb^2*dd*xx + 2*bb^2*dd*ee + bb^2*dd^2 + hh^2*xx + ee*hh^2 + 2*dd*ee*xx + dd^2*xx + dd^2*ee - 2*hh*kk*xx - 2*ee*hh*kk - 2*dd*kk^2 + 2*bb*ee*xx - 2*bb*dd*xx - 2*bb*dd*ee - 2*bb^2*dd - ee*xx - hh^2 - dd^2 + 2*hh*kk + 2*bb*dd = 0 :=
      Submission.algebra_vanishing bb kk dd hh ee xx hh0 hTd hH1 hH2 hH4
    have hid : 4 * hh * (((bb - dd) ^ 2 + (kk - hh) ^ 2) - ((dd - 1) ^ 2 + hh ^ 2)) * ((((ee + xx) / 2) - (1 / 2)) * ((kk + (((bb - dd) ^ 2 + (kk - hh) ^ 2) / (((bb - dd) ^ 2 + (kk - hh) ^ 2) - ((dd - 1) ^ 2 + hh ^ 2))) * (0 - kk)) - ((dd ^ 2 + hh ^ 2 - dd) / (2 * hh))) - (((((ee + xx) / 2 - dd) ^ 2 + hh ^ 2 - ((xx - ee) / 2) ^ 2) / (2 * hh)) - ((dd ^ 2 + hh ^ 2 - dd) / (2 * hh))) * ((bb + (((bb - dd) ^ 2 + (kk - hh) ^ 2) / (((bb - dd) ^ 2 + (kk - hh) ^ 2) - ((dd - 1) ^ 2 + hh ^ 2))) * (1 - bb)) - (1 / 2))) = -hh^2*kk^2*xx - ee*hh^2*kk^2 - dd^2*kk^2*xx - dd^2*ee*kk^2 + 2*bb*ee*hh^2*xx + 2*bb*dd^2*ee*xx - bb^2*hh^2*xx - bb^2*ee*hh^2 - bb^2*dd^2*xx - bb^2*dd^2*ee - 2*ee*hh^2*xx - 2*dd^2*ee*xx + 2*ee*hh*kk*xx - ee*kk^2*xx + hh^2*kk^2 + 2*dd*kk^2*xx + 2*dd*ee*kk^2 + dd^2*kk^2 - 2*bb*dd*ee*xx - bb^2*ee*xx + bb^2*hh^2 + 2*bb^2*dd*xx + 2*bb^2*dd*ee + bb^2*dd^2 + hh^2*xx + ee*hh^2 + 2*dd*ee*xx + dd^2*xx + dd^2*ee - 2*hh*kk*xx - 2*ee*hh*kk - 2*dd*kk^2 + 2*bb*ee*xx - 2*bb*dd*xx - 2*bb*dd*ee - 2*bb^2*dd - ee*xx - hh^2 - dd^2 + 2*hh*kk + 2*bb*dd :=
      Submission.determinant_identity bb kk dd hh ee xx hh0 hTd
    have h4 : 4 * hh * (((bb - dd) ^ 2 + (kk - hh) ^ 2) - ((dd - 1) ^ 2 + hh ^ 2)) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (by norm_num) hh0) hTd
    have hdetScalar : ((((ee + xx) / 2) - (1 / 2)) * ((kk + (((bb - dd) ^ 2 + (kk - hh) ^ 2) / (((bb - dd) ^ 2 + (kk - hh) ^ 2) - ((dd - 1) ^ 2 + hh ^ 2))) * (0 - kk)) - ((dd ^ 2 + hh ^ 2 - dd) / (2 * hh))) - (((((ee + xx) / 2 - dd) ^ 2 + hh ^ 2 - ((xx - ee) / 2) ^ 2) / (2 * hh)) - ((dd ^ 2 + hh ^ 2 - dd) / (2 * hh))) * ((bb + (((bb - dd) ^ 2 + (kk - hh) ^ 2) / (((bb - dd) ^ 2 + (kk - hh) ^ 2) - ((dd - 1) ^ 2 + hh ^ 2))) * (1 - bb)) - (1 / 2))) = 0 := by
      have hzero : 4 * hh * (((bb - dd) ^ 2 + (kk - hh) ^ 2) - ((dd - 1) ^ 2 + hh ^ 2)) * ((((ee + xx) / 2) - (1 / 2)) * ((kk + (((bb - dd) ^ 2 + (kk - hh) ^ 2) / (((bb - dd) ^ 2 + (kk - hh) ^ 2) - ((dd - 1) ^ 2 + hh ^ 2))) * (0 - kk)) - ((dd ^ 2 + hh ^ 2 - dd) / (2 * hh))) - (((((ee + xx) / 2 - dd) ^ 2 + hh ^ 2 - ((xx - ee) / 2) ^ 2) / (2 * hh)) - ((dd ^ 2 + hh ^ 2 - dd) / (2 * hh))) * ((bb + (((bb - dd) ^ 2 + (kk - hh) ^ 2) / (((bb - dd) ^ 2 + (kk - hh) ^ 2) - ((dd - 1) ^ 2 + hh ^ 2))) * (1 - bb)) - (1 / 2))) = 0 := by
        rw [hid, hGp]
      exact (mul_eq_zero.mp hzero).resolve_left h4
    have hdet : inner ℝ (b 0) (O₂ -ᵥ O₁) * inner ℝ (b 1) (p -ᵥ O₁)
        - inner ℝ (b 1) (O₂ -ᵥ O₁) * inner ℝ (b 0) (p -ᵥ O₁) = 0 := by
      rw [hpP, hO1, hO2, hP1, hP2]
      have hL2 : (dist A C * (((ee + xx) / 2) - (1 / 2))) * (dist A C * ((kk + (((bb - dd) ^ 2 + (kk - hh) ^ 2) / (((bb - dd) ^ 2 + (kk - hh) ^ 2) - ((dd - 1) ^ 2 + hh ^ 2))) * (0 - kk)) - ((dd ^ 2 + hh ^ 2 - dd) / (2 * hh)))) - (dist A C * (((((ee + xx) / 2 - dd) ^ 2 + hh ^ 2 - ((xx - ee) / 2) ^ 2) / (2 * hh)) - ((dd ^ 2 + hh ^ 2 - dd) / (2 * hh)))) * (dist A C * ((bb + (((bb - dd) ^ 2 + (kk - hh) ^ 2) / (((bb - dd) ^ 2 + (kk - hh) ^ 2) - ((dd - 1) ^ 2 + hh ^ 2))) * (1 - bb)) - (1 / 2)))
          = (dist A C) ^ 2 * ((((ee + xx) / 2) - (1 / 2)) * ((kk + (((bb - dd) ^ 2 + (kk - hh) ^ 2) / (((bb - dd) ^ 2 + (kk - hh) ^ 2) - ((dd - 1) ^ 2 + hh ^ 2))) * (0 - kk)) - ((dd ^ 2 + hh ^ 2 - dd) / (2 * hh))) - (((((ee + xx) / 2 - dd) ^ 2 + hh ^ 2 - ((xx - ee) / 2) ^ 2) / (2 * hh)) - ((dd ^ 2 + hh ^ 2 - dd) / (2 * hh))) * ((bb + (((bb - dd) ^ 2 + (kk - hh) ^ 2) / (((bb - dd) ^ 2 + (kk - hh) ^ 2) - ((dd - 1) ^ 2 + hh ^ 2))) * (1 - bb)) - (1 / 2))) := by ring
      rw [hL2, hdetScalar, mul_zero]
    exact Submission.Obl.centers_through_exterior_tangent.mem_line_of_det_eq_zero b
      (Submission.centers_ne A B C D E F X O₁ O₂ affineIndependent_ABC acuteAngled_ABC AC_lt_AB
        D_mem_interior_ABC angle_DAB_eq_angle_CAD wbtw_A_E_C angle_ADE_eq_angle_BCD wbtw_A_F_B
        angle_FDA_eq_angle_DBC X_mem_AC CX_eq_BX affineIndependent_ADC O₁_eq_circumcenter_ADC
        affineIndependent_EXD O₂_eq_circumcenter_EXD) hdet
