import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.equidistance_relation`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.equidistance_relation`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/equidistance_relation/`
belong to this obligation.
-/

namespace Submission.Obl.equidistance_relation

/-- In a two-dimensional orthonormal frame, the squared norm is the sum of the
squares of the two coordinates. -/
lemma norm_sq_eq_sq_inner_add_sq_inner {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (b : OrthonormalBasis (Fin 2) ℝ V) (y : V) :
    ‖y‖ ^ 2 = (inner ℝ (b 0) y) ^ 2 + (inner ℝ (b 1) y) ^ 2 := by
  rw [← OrthonormalBasis.sum_sq_inner_right b y, Fin.sum_univ_two]

/-- The coordinate of a difference of torsion points is the difference of the
coordinates. -/
lemma inner_vsub_vsub {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (b : OrthonormalBasis (Fin 2) ℝ V)
    (i : Fin 2) (X Y A : P) :
    inner ℝ (b i) (X -ᵥ Y) = inner ℝ (b i) (X -ᵥ A) - inner ℝ (b i) (Y -ᵥ A) := by
  rw [← vsub_sub_vsub_cancel_right X Y A, inner_sub_right]

end Submission.Obl.equidistance_relation

open Submission.Obl.equidistance_relation

theorem Submission.equidistance_relation : ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)] (A B C D E F X O₁ O₂ : P) (affineIndependent_ABC : AffineIndependent ℝ ![A, B, C]) (acuteAngled_ABC : (⟨_, affineIndependent_ABC⟩ : Affine.Triangle ℝ P).AcuteAngled) (AC_lt_AB : dist A C < dist A B) (D_mem_interior_ABC : D ∈ (⟨_, affineIndependent_ABC⟩ : Affine.Triangle ℝ P).interior) (angle_DAB_eq_angle_CAD : EuclideanGeometry.angle D A B = EuclideanGeometry.angle C A D) (wbtw_A_E_C : Wbtw ℝ A E C) (angle_ADE_eq_angle_BCD : EuclideanGeometry.angle A D E = EuclideanGeometry.angle B C D) (wbtw_A_F_B : Wbtw ℝ A F B) (angle_FDA_eq_angle_DBC : EuclideanGeometry.angle F D A = EuclideanGeometry.angle D B C) (X_mem_AC : X ∈ line[ℝ, A, C]) (CX_eq_BX : dist C X = dist B X) (affineIndependent_ADC : AffineIndependent ℝ ![A, D, C]) (O₁_eq_circumcenter_ADC : O₁ = (⟨_, affineIndependent_ADC⟩ : Affine.Triangle ℝ P).circumcenter) (affineIndependent_EXD : AffineIndependent ℝ ![E, X, D]) (O₂_eq_circumcenter_EXD : O₂ = (⟨_, affineIndependent_EXD⟩ : Affine.Triangle ℝ P).circumcenter) (b : OrthonormalBasis (Fin 2) ℝ V) (bb kk xx : ℝ), inner ℝ (b 0) (C -ᵥ A) = dist A C ∧ inner ℝ (b 1) (C -ᵥ A) = 0 ∧ inner ℝ (b 0) (B -ᵥ A) = dist A C * bb ∧ inner ℝ (b 1) (B -ᵥ A) = dist A C * kk ∧ inner ℝ (b 0) (X -ᵥ A) = dist A C * xx ∧ inner ℝ (b 1) (X -ᵥ A) = 0 → (2 * xx * (bb - 1) - (bb ^ 2 + kk ^ 2 - 1) = 0) := by
  intro V P _ _ _ _ _ A B C D E F X O₁ O₂
    affineIndependent_ABC acuteAngled_ABC AC_lt_AB D_mem_interior_ABC
    angle_DAB_eq_angle_CAD wbtw_A_E_C angle_ADE_eq_angle_BCD wbtw_A_F_B
    angle_FDA_eq_angle_DBC X_mem_AC CX_eq_BX affineIndependent_ADC
    O₁_eq_circumcenter_ADC affineIndependent_EXD O₂_eq_circumcenter_EXD
    b bb kk xx hcoord
  obtain ⟨hC0, hC1, hB0, hB1, hX0, hX1⟩ := hcoord
  -- `A ≠ C` from affine independence, so `dist A C ≠ 0`.
  have hAC : A ≠ C := by
    intro h
    have hm : (![A, B, C] : Fin 3 → P) 0 = ![A, B, C] 2 := by
      simpa using h
    exact absurd (affineIndependent_ABC.injective hm) (by decide)
  have hL : dist A C ≠ 0 := by
    rwa [dist_ne_zero]
  -- `CX = BX` squared, in terms of the frame.
  have key : ‖X -ᵥ C‖ ^ 2 = ‖X -ᵥ B‖ ^ 2 := by
    rw [← dist_eq_norm_vsub' V C X, ← dist_eq_norm_vsub' V B X, CX_eq_BX]
  have hCX0 : inner ℝ (b 0) (X -ᵥ C) = dist A C * (xx - 1) := by
    rw [inner_vsub_vsub b 0 X C A, hX0, hC0]
    ring
  have hCX1 : inner ℝ (b 1) (X -ᵥ C) = 0 := by
    rw [inner_vsub_vsub b 1 X C A, hX1, hC1]
    ring
  have hBX0 : inner ℝ (b 0) (X -ᵥ B) = dist A C * (xx - bb) := by
    rw [inner_vsub_vsub b 0 X B A, hX0, hB0]
    ring
  have hBX1 : inner ℝ (b 1) (X -ᵥ B) = -(dist A C * kk) := by
    rw [inner_vsub_vsub b 1 X B A, hX1, hB1]
    ring
  have hcx : ‖X -ᵥ C‖ ^ 2 = (dist A C) ^ 2 * (xx - 1) ^ 2 := by
    rw [norm_sq_eq_sq_inner_add_sq_inner b (X -ᵥ C), hCX0, hCX1]
    ring
  have hbx : ‖X -ᵥ B‖ ^ 2 = (dist A C) ^ 2 * ((xx - bb) ^ 2 + kk ^ 2) := by
    rw [norm_sq_eq_sq_inner_add_sq_inner b (X -ᵥ B), hBX0, hBX1]
    ring
  have hmain : (dist A C) ^ 2 * (xx - 1) ^ 2
      = (dist A C) ^ 2 * ((xx - bb) ^ 2 + kk ^ 2) := by
    rw [← hcx, ← hbx]
    exact key
  have hsq : (xx - 1) ^ 2 = (xx - bb) ^ 2 + kk ^ 2 :=
    mul_left_cancel₀ (pow_ne_zero 2 hL) hmain
  have hident : 2 * xx * (bb - 1) - (bb ^ 2 + kk ^ 2 - 1)
      = (xx - 1) ^ 2 - ((xx - bb) ^ 2 + kk ^ 2) := by ring
  rw [hident, hsq]
  ring
