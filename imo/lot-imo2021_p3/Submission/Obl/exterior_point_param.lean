import Mathlib
import ChallengeDeps
import Submission.Obl.tangent_point_exists_exterior
set_option linter.unusedVariables false

/-!
# `Submission.exterior_point_param`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.exterior_point_param`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/exterior_point_param/`
belong to this obligation.
-/

open scoped EuclideanGeometry RealInnerProductSpace
open Affine Module

namespace Submission.Obl.exterior_point_param

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- **Uniqueness half of Lemma 2.1.** Let `p` be a point of the line `BC`, outside the closed
segment `BC`, with `dist p B * dist p C = dist p D ^ 2`.  If `D` is closer to `C` than to `B`,
then `p` is the affine combination `B + t (C - B)` with `t = DB^2 / (DB^2 - DC^2)`. -/
lemma eq_lineMap_of_mem_line_of_not_wbtw_of_dist_mul
    (B C D p : P) (hDC : dist D C < dist D B)
    (hp : p ∈ line[ℝ, B, C]) (hnot : ¬ Wbtw ℝ B p C)
    (hprod : dist p B * dist p C = (dist p D) ^ 2) :
    p = AffineMap.lineMap B C (dist D B ^ 2 / (dist D B ^ 2 - dist D C ^ 2)) := by
  classical
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
  have hprod' : dist (AffineMap.lineMap B C t) B * dist (AffineMap.lineMap B C t) C
      = (dist (AffineMap.lineMap B C t) D) ^ 2 := by simpa [← ht] using hprod
  have hnot' : ¬ Wbtw ℝ B (AffineMap.lineMap B C t) C := by simpa [← ht] using hnot
  rw [wbtw_lineMap_iff] at hnot'
  have hIcc : ¬ t ∈ Set.Icc (0:ℝ) 1 := fun h => hnot' (Or.inr h)
  rw [Set.mem_Icc] at hIcc
  have htlt : t < 0 ∨ 1 < t := by
    rcases not_and_or.mp hIcc with h | h
    · exact Or.inl (not_le.mp h)
    · exact Or.inr (not_le.mp h)
  set u : V := C -ᵥ B with hu_def
  set v : V := D -ᵥ B with hv_def
  have hdB : dist (AffineMap.lineMap B C t) B = ‖t‖ * ‖u‖ := by
    rw [dist_lineMap_left, dist_comm B C, dist_eq_norm_vsub V C B, ← hu_def]
  have hdC : dist (AffineMap.lineMap B C t) C = ‖1 - t‖ * ‖u‖ := by
    rw [dist_lineMap_right, dist_comm B C, dist_eq_norm_vsub V C B, ← hu_def]
  have hpD : AffineMap.lineMap B C t -ᵥ D = t • u - v := by
    rw [AffineMap.lineMap_apply, ← hu_def, vadd_vsub_assoc]
    rw [show B -ᵥ D = -v from by rw [hv_def, neg_vsub_eq_vsub_rev]]
    rw [sub_eq_add_neg]
  have hdD : dist (AffineMap.lineMap B C t) D = ‖t • u - v‖ := by
    rw [dist_eq_norm_vsub V, hpD]
  rw [hdB, hdC, hdD] at hprod'
  have hsq : ‖t • u - v‖ ^ 2 = t ^ 2 * ‖u‖ ^ 2 - 2 * t * ⟪u, v⟫ + ‖v‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, real_inner_smul_left]
    rw [mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  rw [hsq] at hprod'
  have habs : ‖t‖ * ‖1 - t‖ = t * (t - 1) := by
    rcases htlt with h | h
    · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_neg h, abs_of_pos (by linarith : 0 < 1 - t)]
      ring
    · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < t),
        abs_of_neg (by linarith : 1 - t < 0)]
      ring
  have hL : (‖t‖ * ‖u‖) * (‖1 - t‖ * ‖u‖) = (t * (t - 1)) * ‖u‖ ^ 2 := by
    rw [← habs]; ring
  rw [hL] at hprod'
  have heq : t * (2 * ⟪u, v⟫ - ‖u‖ ^ 2) = ‖v‖ ^ 2 := by
    linear_combination hprod'
  have hDBnorm : dist D B = ‖v‖ := by rw [dist_eq_norm_vsub V D B, hv_def]
  have hDCnorm : dist D C = ‖v - u‖ := by
    rw [dist_eq_norm_vsub V D C]
    congr 1
    rw [hv_def, hu_def, vsub_sub_vsub_cancel_right]
  have hM_eq : dist D C ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, v⟫ + dist D B ^ 2 := by
    rw [hDCnorm, norm_sub_sq_real, hDBnorm, real_inner_comm u v]
    ring
  have hMN : 2 * ⟪u, v⟫ - ‖u‖ ^ 2 = dist D B ^ 2 - dist D C ^ 2 := by
    linarith [hM_eq]
  have hkey : t * (dist D B ^ 2 - dist D C ^ 2) = dist D B ^ 2 := by
    rw [← hMN, hDBnorm]
    exact heq
  have hden : 0 < dist D B ^ 2 - dist D C ^ 2 := by
    have h2 : dist D C ^ 2 < dist D B ^ 2 :=
      (sq_lt_sq₀ (dist_nonneg) (dist_nonneg)).mpr hDC
    linarith
  have htval : t = dist D B ^ 2 / (dist D B ^ 2 - dist D C ^ 2) := by
    rw [eq_div_iff hden.ne']
    exact hkey
  rw [← ht, htval, dist_comm D B, dist_comm D C]

end Submission.Obl.exterior_point_param

theorem Submission.exterior_point_param : ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)] (A B C D E F X O₁ O₂ : P) (affineIndependent_ABC : AffineIndependent ℝ ![A, B, C]) (acuteAngled_ABC : (⟨_, affineIndependent_ABC⟩ : Affine.Triangle ℝ P).AcuteAngled) (AC_lt_AB : dist A C < dist A B) (D_mem_interior_ABC : D ∈ (⟨_, affineIndependent_ABC⟩ : Affine.Triangle ℝ P).interior) (angle_DAB_eq_angle_CAD : EuclideanGeometry.angle D A B = EuclideanGeometry.angle C A D) (wbtw_A_E_C : Wbtw ℝ A E C) (angle_ADE_eq_angle_BCD : EuclideanGeometry.angle A D E = EuclideanGeometry.angle B C D) (wbtw_A_F_B : Wbtw ℝ A F B) (angle_FDA_eq_angle_DBC : EuclideanGeometry.angle F D A = EuclideanGeometry.angle D B C) (X_mem_AC : X ∈ line[ℝ, A, C]) (CX_eq_BX : dist C X = dist B X) (affineIndependent_ADC : AffineIndependent ℝ ![A, D, C]) (O₁_eq_circumcenter_ADC : O₁ = (⟨_, affineIndependent_ADC⟩ : Affine.Triangle ℝ P).circumcenter) (affineIndependent_EXD : AffineIndependent ℝ ![E, X, D]) (O₂_eq_circumcenter_EXD : O₂ = (⟨_, affineIndependent_EXD⟩ : Affine.Triangle ℝ P).circumcenter) (p : P), p ∈ line[ℝ, B, C] → ¬ Wbtw ℝ B p C → dist p B * dist p C = (dist p D) ^ 2 → dist C D < dist B D ∧ p = AffineMap.lineMap B C (dist B D ^ 2 / (dist B D ^ 2 - dist C D ^ 2)) := by
  intro V P _ _ _ _ _ A B C D E F X O₁ O₂ affineIndependent_ABC acuteAngled_ABC AC_lt_AB
    D_mem_interior_ABC angle_DAB_eq_angle_CAD wbtw_A_E_C angle_ADE_eq_angle_BCD wbtw_A_F_B
    angle_FDA_eq_angle_DBC X_mem_AC CX_eq_BX affineIndependent_ADC O₁_eq_circumcenter_ADC
    affineIndependent_EXD O₂_eq_circumcenter_EXD p hp hnot hprod
  have hlt' : dist D C < dist D B :=
    Submission.Obl.tangent_point_exists_exterior.dist_DC_lt_dist_DB_of_mem_interior
      A B C D affineIndependent_ABC D_mem_interior_ABC angle_DAB_eq_angle_CAD AC_lt_AB
  have hlt : dist C D < dist B D := by
    rw [dist_comm C D, dist_comm B D]
    exact hlt'
  have hpeq : p = AffineMap.lineMap B C (dist B D ^ 2 / (dist B D ^ 2 - dist C D ^ 2)) := by
    have h := Submission.Obl.exterior_point_param.eq_lineMap_of_mem_line_of_not_wbtw_of_dist_mul
      B C D p hlt' hp hnot hprod
    simpa only [dist_comm D B, dist_comm D C] using h
  exact ⟨hlt, hpeq⟩
