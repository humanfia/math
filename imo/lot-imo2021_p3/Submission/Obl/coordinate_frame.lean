import Mathlib
import ChallengeDeps
import Submission.Obl.frame_coordinates
import Submission.Obl.interior_signs
import Submission.Obl.angle_bisector_relation
import Submission.Obl.angle_equality_relation
import Submission.Obl.equidistance_relation
set_option linter.unusedVariables false

/-!
# `Submission.coordinate_frame`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.coordinate_frame`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/coordinate_frame/`
belong to this obligation.
-/

theorem Submission.coordinate_frame : ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)] (A B C D E F X O₁ O₂ : P) (affineIndependent_ABC : AffineIndependent ℝ ![A, B, C]) (acuteAngled_ABC : (⟨_, affineIndependent_ABC⟩ : Affine.Triangle ℝ P).AcuteAngled) (AC_lt_AB : dist A C < dist A B) (D_mem_interior_ABC : D ∈ (⟨_, affineIndependent_ABC⟩ : Affine.Triangle ℝ P).interior) (angle_DAB_eq_angle_CAD : EuclideanGeometry.angle D A B = EuclideanGeometry.angle C A D) (wbtw_A_E_C : Wbtw ℝ A E C) (angle_ADE_eq_angle_BCD : EuclideanGeometry.angle A D E = EuclideanGeometry.angle B C D) (wbtw_A_F_B : Wbtw ℝ A F B) (angle_FDA_eq_angle_DBC : EuclideanGeometry.angle F D A = EuclideanGeometry.angle D B C) (X_mem_AC : X ∈ line[ℝ, A, C]) (CX_eq_BX : dist C X = dist B X) (affineIndependent_ADC : AffineIndependent ℝ ![A, D, C]) (O₁_eq_circumcenter_ADC : O₁ = (⟨_, affineIndependent_ADC⟩ : Affine.Triangle ℝ P).circumcenter) (affineIndependent_EXD : AffineIndependent ℝ ![E, X, D]) (O₂_eq_circumcenter_EXD : O₂ = (⟨_, affineIndependent_EXD⟩ : Affine.Triangle ℝ P).circumcenter), dist C D < dist B D → ∃ (b : OrthonormalBasis (Fin 2) ℝ V) (bb kk dd hh ee xx : ℝ), inner ℝ (b 0) (C -ᵥ A) = dist A C ∧ inner ℝ (b 1) (C -ᵥ A) = 0 ∧ inner ℝ (b 0) (B -ᵥ A) = dist A C * bb ∧ inner ℝ (b 1) (B -ᵥ A) = dist A C * kk ∧ inner ℝ (b 0) (D -ᵥ A) = dist A C * dd ∧ inner ℝ (b 1) (D -ᵥ A) = dist A C * hh ∧ inner ℝ (b 0) (E -ᵥ A) = dist A C * ee ∧ inner ℝ (b 1) (E -ᵥ A) = 0 ∧ inner ℝ (b 0) (X -ᵥ A) = dist A C * xx ∧ inner ℝ (b 1) (X -ᵥ A) = 0 ∧ hh ≠ 0 ∧ (((bb - dd) ^ 2 + (kk - hh) ^ 2) - ((dd - 1) ^ 2 + hh ^ 2)) ≠ 0 ∧ (kk * (dd ^ 2 - hh ^ 2) - 2 * bb * dd * hh = 0) ∧ (hh * ee * ((bb - 1) * (dd - 1) + kk * hh) - ((bb - 1) * hh - kk * (dd - 1)) * (dd ^ 2 + hh ^ 2 - dd * ee) = 0) ∧ (2 * xx * (bb - 1) - (bb ^ 2 + kk ^ 2 - 1) = 0) := by
  intro V P _ _ _ _ _ A B C D E F X O₁ O₂ affineIndependent_ABC acuteAngled_ABC AC_lt_AB
    D_mem_interior_ABC angle_DAB_eq_angle_CAD wbtw_A_E_C angle_ADE_eq_angle_BCD wbtw_A_F_B
    angle_FDA_eq_angle_DBC X_mem_AC CX_eq_BX affineIndependent_ADC O₁_eq_circumcenter_ADC
    affineIndependent_EXD O₂_eq_circumcenter_EXD hCD
  -- 1. The orthonormal frame and the coordinates, with `hh > 0` and `BD^2 - CD^2 != 0`.
  obtain ⟨b, bb, kk, dd, hh, ee, xx, hC0, hC1, hB0, hB1, hD0, hD1, hE0, hE1, hX0, hX1,
    hhpos, hTd⟩ :=
    Submission.frame_coordinates A B C D E F X O₁ O₂ affineIndependent_ABC acuteAngled_ABC
      AC_lt_AB D_mem_interior_ABC angle_DAB_eq_angle_CAD wbtw_A_E_C angle_ADE_eq_angle_BCD
      wbtw_A_F_B angle_FDA_eq_angle_DBC X_mem_AC CX_eq_BX affineIndependent_ADC
      O₁_eq_circumcenter_ADC affineIndependent_EXD O₂_eq_circumcenter_EXD hCD
  -- 2. The signs that the angle computations need, from `D` interior and `E` on the segment.
  obtain ⟨hepos, hkpos, hC2pos⟩ :=
    Submission.interior_signs A B C D E F X O₁ O₂ affineIndependent_ABC acuteAngled_ABC
      AC_lt_AB D_mem_interior_ABC angle_DAB_eq_angle_CAD wbtw_A_E_C angle_ADE_eq_angle_BCD
      wbtw_A_F_B angle_FDA_eq_angle_DBC X_mem_AC CX_eq_BX affineIndependent_ADC
      O₁_eq_circumcenter_ADC affineIndependent_EXD O₂_eq_circumcenter_EXD b bb kk dd hh ee
      ⟨hC0, hC1, hB0, hB1, hD0, hD1, hE0, hE1⟩ hhpos
  -- 3. The three polynomial relations `H1`, `H2`, `H4`.
  refine ⟨b, bb, kk, dd, hh, ee, xx, hC0, hC1, hB0, hB1, hD0, hD1, hE0, hE1, hX0, hX1,
    ne_of_gt hhpos, hTd, ?_, ?_, ?_⟩
  · exact Submission.angle_bisector_relation A B C D E F X O₁ O₂ affineIndependent_ABC
      acuteAngled_ABC AC_lt_AB D_mem_interior_ABC angle_DAB_eq_angle_CAD wbtw_A_E_C
      angle_ADE_eq_angle_BCD wbtw_A_F_B angle_FDA_eq_angle_DBC X_mem_AC CX_eq_BX
      affineIndependent_ADC O₁_eq_circumcenter_ADC affineIndependent_EXD O₂_eq_circumcenter_EXD
      b bb kk dd hh ⟨hC0, hC1, hB0, hB1, hD0, hD1⟩
  · exact Submission.angle_equality_relation A B C D E F X O₁ O₂ affineIndependent_ABC
      acuteAngled_ABC AC_lt_AB D_mem_interior_ABC angle_DAB_eq_angle_CAD wbtw_A_E_C
      angle_ADE_eq_angle_BCD wbtw_A_F_B angle_FDA_eq_angle_DBC X_mem_AC CX_eq_BX
      affineIndependent_ADC O₁_eq_circumcenter_ADC affineIndependent_EXD O₂_eq_circumcenter_EXD
      b bb kk dd hh ee ⟨hC0, hC1, hB0, hB1, hD0, hD1, hE0, hE1⟩ hhpos hepos hkpos hC2pos
  · exact Submission.equidistance_relation A B C D E F X O₁ O₂ affineIndependent_ABC
      acuteAngled_ABC AC_lt_AB D_mem_interior_ABC angle_DAB_eq_angle_CAD wbtw_A_E_C
      angle_ADE_eq_angle_BCD wbtw_A_F_B angle_FDA_eq_angle_DBC X_mem_AC CX_eq_BX
      affineIndependent_ADC O₁_eq_circumcenter_ADC affineIndependent_EXD O₂_eq_circumcenter_EXD
      b bb kk xx ⟨hC0, hC1, hB0, hB1, hX0, hX1⟩
