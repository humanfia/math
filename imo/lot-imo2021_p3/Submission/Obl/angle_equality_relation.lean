import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.angle_equality_relation`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.angle_equality_relation`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/angle_equality_relation/`
belong to this obligation.
-/

set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

open scoped EuclideanGeometry RealInnerProductSpace

namespace Submission.Obl.angle_equality_relation

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)]

/-- In an orthonormal basis of a two-dimensional space, the inner product is the
sum of the products of the coordinates. -/
lemma inner_eq_sum (b : OrthonormalBasis (Fin 2) ℝ V) (x y : V) :
    ⟪x, y⟫ = ⟪b 0, x⟫ * ⟪b 0, y⟫ + ⟪b 1, x⟫ * ⟪b 1, y⟫ := by
  rw [← OrthonormalBasis.sum_inner_mul_inner b x y, Fin.sum_univ_two]
  simp only [real_inner_comm x (b 0), real_inner_comm x (b 1)]

end Submission.Obl.angle_equality_relation

open Submission.Obl.angle_equality_relation

theorem Submission.angle_equality_relation : ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)] (A B C D E F X O₁ O₂ : P) (affineIndependent_ABC : AffineIndependent ℝ ![A, B, C]) (acuteAngled_ABC : (⟨_, affineIndependent_ABC⟩ : Affine.Triangle ℝ P).AcuteAngled) (AC_lt_AB : dist A C < dist A B) (D_mem_interior_ABC : D ∈ (⟨_, affineIndependent_ABC⟩ : Affine.Triangle ℝ P).interior) (angle_DAB_eq_angle_CAD : EuclideanGeometry.angle D A B = EuclideanGeometry.angle C A D) (wbtw_A_E_C : Wbtw ℝ A E C) (angle_ADE_eq_angle_BCD : EuclideanGeometry.angle A D E = EuclideanGeometry.angle B C D) (wbtw_A_F_B : Wbtw ℝ A F B) (angle_FDA_eq_angle_DBC : EuclideanGeometry.angle F D A = EuclideanGeometry.angle D B C) (X_mem_AC : X ∈ line[ℝ, A, C]) (CX_eq_BX : dist C X = dist B X) (affineIndependent_ADC : AffineIndependent ℝ ![A, D, C]) (O₁_eq_circumcenter_ADC : O₁ = (⟨_, affineIndependent_ADC⟩ : Affine.Triangle ℝ P).circumcenter) (affineIndependent_EXD : AffineIndependent ℝ ![E, X, D]) (O₂_eq_circumcenter_EXD : O₂ = (⟨_, affineIndependent_EXD⟩ : Affine.Triangle ℝ P).circumcenter) (b : OrthonormalBasis (Fin 2) ℝ V) (bb kk dd hh ee : ℝ), inner ℝ (b 0) (C -ᵥ A) = dist A C ∧ inner ℝ (b 1) (C -ᵥ A) = 0 ∧ inner ℝ (b 0) (B -ᵥ A) = dist A C * bb ∧ inner ℝ (b 1) (B -ᵥ A) = dist A C * kk ∧ inner ℝ (b 0) (D -ᵥ A) = dist A C * dd ∧ inner ℝ (b 1) (D -ᵥ A) = dist A C * hh ∧ inner ℝ (b 0) (E -ᵥ A) = dist A C * ee ∧ inner ℝ (b 1) (E -ᵥ A) = 0 → 0 < hh → 0 < ee → 0 < kk → 0 < ((bb - 1) * hh - kk * (dd - 1)) → (hh * ee * ((bb - 1) * (dd - 1) + kk * hh) - ((bb - 1) * hh - kk * (dd - 1)) * (dd ^ 2 + hh ^ 2 - dd * ee) = 0) := by
  intro V P _ _ _ _ _ A B C D E F X O₁ O₂ hABC hAcute hAClt hDint hDAB hAEC hADE hAFB hFDA hXAC hCX
    hADC hO₁ hEXD hO₂ b bb kk dd hh ee hcoord hh_pos ee_pos kk_pos hc2pos
  obtain ⟨hC0, hC1, hB0, hB1, hD0, hD1, hE0, hE1⟩ := hcoord
  set L : ℝ := dist A C with hLdef
  have hACne : A ≠ C := by
    intro h
    have h1 : (0 : Fin 3) = 2 := hADC.injective (by simpa [h])
    exact absurd h1 (by decide)
  have hL : L ≠ 0 := by
    rw [hLdef]
    exact (dist_pos.mpr hACne).ne'
  have hADne : A ≠ D := by
    intro h
    have h1 : (0 : Fin 3) = 1 := hADC.injective (by simpa [h])
    exact absurd h1 (by decide)
  have hEDne : E ≠ D := by
    intro h
    have h1 : (0 : Fin 3) = 2 := hEXD.injective (by simpa [h])
    exact absurd h1 (by decide)
  -- the coordinates of the given points in the frame
  have hC0' : ⟪b 0, C -ᵥ A⟫ = L := by rw [hLdef]; exact hC0
  have hB0' : ⟪b 0, B -ᵥ A⟫ = L * bb := by rw [hLdef]; exact hB0
  have hB1' : ⟪b 1, B -ᵥ A⟫ = L * kk := by rw [hLdef]; exact hB1
  have hD0' : ⟪b 0, D -ᵥ A⟫ = L * dd := by rw [hLdef]; exact hD0
  have hD1' : ⟪b 1, D -ᵥ A⟫ = L * hh := by rw [hLdef]; exact hD1
  have hE0' : ⟪b 0, E -ᵥ A⟫ = L * ee := by rw [hLdef]; exact hE0
  -- the coordinates of the differences appearing in the two angles
  have hAD0 : ⟪b 0, A -ᵥ D⟫ = -(L * dd) := by
    rw [← neg_vsub_eq_vsub_rev D A, inner_neg_right, hD0']
  have hAD1 : ⟪b 1, A -ᵥ D⟫ = -(L * hh) := by
    rw [← neg_vsub_eq_vsub_rev D A, inner_neg_right, hD1']
  have hED0 : ⟪b 0, E -ᵥ D⟫ = L * ee - L * dd := by
    rw [← vsub_sub_vsub_cancel_right E D A, inner_sub_right, hE0', hD0']
  have hED1 : ⟪b 1, E -ᵥ D⟫ = -(L * hh) := by
    rw [← vsub_sub_vsub_cancel_right E D A, inner_sub_right, hE1, hD1']
    ring
  have hBC0 : ⟪b 0, B -ᵥ C⟫ = L * bb - L := by
    rw [← vsub_sub_vsub_cancel_right B C A, inner_sub_right, hB0', hC0']
  have hBC1 : ⟪b 1, B -ᵥ C⟫ = L * kk := by
    rw [← vsub_sub_vsub_cancel_right B C A, inner_sub_right, hB1', hC1]
    ring
  have hDC0 : ⟪b 0, D -ᵥ C⟫ = L * dd - L := by
    rw [← vsub_sub_vsub_cancel_right D C A, inner_sub_right, hD0', hC0']
  have hDC1 : ⟪b 1, D -ᵥ C⟫ = L * hh := by
    rw [← vsub_sub_vsub_cancel_right D C A, inner_sub_right, hD1', hC1]
    ring
  -- the six inner products of the four vectors of the two angles
  have hAA : ⟪A -ᵥ D, A -ᵥ D⟫ = L ^ 2 * (dd ^ 2 + hh ^ 2) := by
    rw [inner_eq_sum b (A -ᵥ D) (A -ᵥ D), hAD0, hAD1]
    ring
  have hEE : ⟪E -ᵥ D, E -ᵥ D⟫ = L ^ 2 * ((ee - dd) ^ 2 + hh ^ 2) := by
    rw [inner_eq_sum b (E -ᵥ D) (E -ᵥ D), hED0, hED1]
    ring
  have hAE : ⟪A -ᵥ D, E -ᵥ D⟫ = L ^ 2 * (dd ^ 2 + hh ^ 2 - dd * ee) := by
    rw [inner_eq_sum b (A -ᵥ D) (E -ᵥ D), hAD0, hAD1, hED0, hED1]
    ring
  have hBB : ⟪B -ᵥ C, B -ᵥ C⟫ = L ^ 2 * ((bb - 1) ^ 2 + kk ^ 2) := by
    rw [inner_eq_sum b (B -ᵥ C) (B -ᵥ C), hBC0, hBC1]
    ring
  have hDD : ⟪D -ᵥ C, D -ᵥ C⟫ = L ^ 2 * ((dd - 1) ^ 2 + hh ^ 2) := by
    rw [inner_eq_sum b (D -ᵥ C) (D -ᵥ C), hDC0, hDC1]
    ring
  have hBD : ⟪B -ᵥ C, D -ᵥ C⟫ = L ^ 2 * ((bb - 1) * (dd - 1) + kk * hh) := by
    rw [inner_eq_sum b (B -ᵥ C) (D -ᵥ C), hBC0, hBC1, hDC0, hDC1]
    ring
  -- the two Gram determinants are squares
  have hG1 : ⟪A -ᵥ D, A -ᵥ D⟫ * ⟪E -ᵥ D, E -ᵥ D⟫
      - ⟪A -ᵥ D, E -ᵥ D⟫ * ⟪A -ᵥ D, E -ᵥ D⟫ = (L ^ 2 * (hh * ee)) ^ 2 := by
    rw [hAA, hEE, hAE]
    ring
  have hG2 : ⟪B -ᵥ C, B -ᵥ C⟫ * ⟪D -ᵥ C, D -ᵥ C⟫
      - ⟪B -ᵥ C, D -ᵥ C⟫ * ⟪B -ᵥ C, D -ᵥ C⟫
      = (L ^ 2 * ((bb - 1) * hh - kk * (dd - 1))) ^ 2 := by
    rw [hBB, hDD, hBD]
    ring
  have hsqrt1 : √(⟪A -ᵥ D, A -ᵥ D⟫ * ⟪E -ᵥ D, E -ᵥ D⟫
      - ⟪A -ᵥ D, E -ᵥ D⟫ * ⟪A -ᵥ D, E -ᵥ D⟫) = L ^ 2 * (hh * ee) := by
    rw [hG1, Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)]
  have hsqrt2 : √(⟪B -ᵥ C, B -ᵥ C⟫ * ⟪D -ᵥ C, D -ᵥ C⟫
      - ⟪B -ᵥ C, D -ᵥ C⟫ * ⟪B -ᵥ C, D -ᵥ C⟫)
      = L ^ 2 * ((bb - 1) * hh - kk * (dd - 1)) := by
    rw [hG2, Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)]
  -- unfold the equality of the two angles
  have hangle : InnerProductGeometry.angle (A -ᵥ D) (E -ᵥ D)
      = InnerProductGeometry.angle (B -ᵥ C) (D -ᵥ C) := by
    simpa only [EuclideanGeometry.angle] using hADE
  -- equality of cosines gives a relation between the two inner products
  have hcosrel : (dd ^ 2 + hh ^ 2 - dd * ee) * (‖B -ᵥ C‖ * ‖D -ᵥ C‖)
      = ((bb - 1) * (dd - 1) + kk * hh) * (‖A -ᵥ D‖ * ‖E -ᵥ D‖) := by
    have h1 := InnerProductGeometry.cos_angle_mul_norm_mul_norm (A -ᵥ D) (E -ᵥ D)
    have h2 := InnerProductGeometry.cos_angle_mul_norm_mul_norm (B -ᵥ C) (D -ᵥ C)
    rw [hAE] at h1
    rw [hBD] at h2
    have hc : Real.cos (InnerProductGeometry.angle (A -ᵥ D) (E -ᵥ D))
        = Real.cos (InnerProductGeometry.angle (B -ᵥ C) (D -ᵥ C)) := by rw [hangle]
    have h2' : Real.cos (InnerProductGeometry.angle (A -ᵥ D) (E -ᵥ D))
        * (‖B -ᵥ C‖ * ‖D -ᵥ C‖) = L ^ 2 * ((bb - 1) * (dd - 1) + kk * hh) := by
      rw [hc]
      exact h2
    have hmul : L ^ 2 * ((dd ^ 2 + hh ^ 2 - dd * ee) * (‖B -ᵥ C‖ * ‖D -ᵥ C‖))
        = L ^ 2 * (((bb - 1) * (dd - 1) + kk * hh) * (‖A -ᵥ D‖ * ‖E -ᵥ D‖)) := by
      calc L ^ 2 * ((dd ^ 2 + hh ^ 2 - dd * ee) * (‖B -ᵥ C‖ * ‖D -ᵥ C‖))
          = (L ^ 2 * (dd ^ 2 + hh ^ 2 - dd * ee)) * (‖B -ᵥ C‖ * ‖D -ᵥ C‖) := by ring
        _ = (Real.cos (InnerProductGeometry.angle (A -ᵥ D) (E -ᵥ D))
              * (‖A -ᵥ D‖ * ‖E -ᵥ D‖)) * (‖B -ᵥ C‖ * ‖D -ᵥ C‖) := by rw [← h1]
        _ = (Real.cos (InnerProductGeometry.angle (A -ᵥ D) (E -ᵥ D))
              * (‖B -ᵥ C‖ * ‖D -ᵥ C‖)) * (‖A -ᵥ D‖ * ‖E -ᵥ D‖) := by ring
        _ = (L ^ 2 * ((bb - 1) * (dd - 1) + kk * hh)) * (‖A -ᵥ D‖ * ‖E -ᵥ D‖) := by rw [h2']
        _ = L ^ 2 * (((bb - 1) * (dd - 1) + kk * hh) * (‖A -ᵥ D‖ * ‖E -ᵥ D‖)) := by ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hL) hmul
  -- equality of sines gives a relation between the same norm products
  have hsinrel : hh * ee * (‖B -ᵥ C‖ * ‖D -ᵥ C‖)
      = ((bb - 1) * hh - kk * (dd - 1)) * (‖A -ᵥ D‖ * ‖E -ᵥ D‖) := by
    have h1 := InnerProductGeometry.sin_angle_mul_norm_mul_norm (A -ᵥ D) (E -ᵥ D)
    have h2 := InnerProductGeometry.sin_angle_mul_norm_mul_norm (B -ᵥ C) (D -ᵥ C)
    rw [hsqrt1] at h1
    rw [hsqrt2] at h2
    have hs : Real.sin (InnerProductGeometry.angle (A -ᵥ D) (E -ᵥ D))
        = Real.sin (InnerProductGeometry.angle (B -ᵥ C) (D -ᵥ C)) := by rw [hangle]
    have h2' : Real.sin (InnerProductGeometry.angle (A -ᵥ D) (E -ᵥ D))
        * (‖B -ᵥ C‖ * ‖D -ᵥ C‖) = L ^ 2 * ((bb - 1) * hh - kk * (dd - 1)) := by
      rw [hs]
      exact h2
    have hmul : L ^ 2 * ((hh * ee) * (‖B -ᵥ C‖ * ‖D -ᵥ C‖))
        = L ^ 2 * (((bb - 1) * hh - kk * (dd - 1)) * (‖A -ᵥ D‖ * ‖E -ᵥ D‖)) := by
      calc L ^ 2 * ((hh * ee) * (‖B -ᵥ C‖ * ‖D -ᵥ C‖))
          = (L ^ 2 * (hh * ee)) * (‖B -ᵥ C‖ * ‖D -ᵥ C‖) := by ring
        _ = (Real.sin (InnerProductGeometry.angle (A -ᵥ D) (E -ᵥ D))
              * (‖A -ᵥ D‖ * ‖E -ᵥ D‖)) * (‖B -ᵥ C‖ * ‖D -ᵥ C‖) := by rw [← h1]
        _ = (Real.sin (InnerProductGeometry.angle (A -ᵥ D) (E -ᵥ D))
              * (‖B -ᵥ C‖ * ‖D -ᵥ C‖)) * (‖A -ᵥ D‖ * ‖E -ᵥ D‖) := by ring
        _ = (L ^ 2 * ((bb - 1) * hh - kk * (dd - 1))) * (‖A -ᵥ D‖ * ‖E -ᵥ D‖) := by rw [h2']
        _ = L ^ 2 * (((bb - 1) * hh - kk * (dd - 1)) * (‖A -ᵥ D‖ * ‖E -ᵥ D‖)) := by ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hL) hmul
  -- the norm product of the first angle is nonzero
  have hmu1 : ‖A -ᵥ D‖ * ‖E -ᵥ D‖ ≠ 0 := by
    apply mul_ne_zero
    · exact norm_ne_zero_iff.mpr (vsub_ne_zero.mpr hADne)
    · exact norm_ne_zero_iff.mpr (vsub_ne_zero.mpr hEDne)
  -- combine the two relations
  have key : ((bb - 1) * hh - kk * (dd - 1)) * (dd ^ 2 + hh ^ 2 - dd * ee)
      = hh * ee * ((bb - 1) * (dd - 1) + kk * hh) := by
    have hmul : (dd ^ 2 + hh ^ 2 - dd * ee) * ((bb - 1) * hh - kk * (dd - 1))
        * (‖A -ᵥ D‖ * ‖E -ᵥ D‖)
        = ((bb - 1) * (dd - 1) + kk * hh) * (hh * ee) * (‖A -ᵥ D‖ * ‖E -ᵥ D‖) := by
      calc (dd ^ 2 + hh ^ 2 - dd * ee) * ((bb - 1) * hh - kk * (dd - 1))
            * (‖A -ᵥ D‖ * ‖E -ᵥ D‖)
          = (dd ^ 2 + hh ^ 2 - dd * ee)
              * (((bb - 1) * hh - kk * (dd - 1)) * (‖A -ᵥ D‖ * ‖E -ᵥ D‖)) := by ring
        _ = (dd ^ 2 + hh ^ 2 - dd * ee) * (hh * ee * (‖B -ᵥ C‖ * ‖D -ᵥ C‖)) := by
              rw [hsinrel]
        _ = ((dd ^ 2 + hh ^ 2 - dd * ee) * (‖B -ᵥ C‖ * ‖D -ᵥ C‖)) * (hh * ee) := by ring
        _ = (((bb - 1) * (dd - 1) + kk * hh) * (‖A -ᵥ D‖ * ‖E -ᵥ D‖)) * (hh * ee) := by
              rw [hcosrel]
        _ = ((bb - 1) * (dd - 1) + kk * hh) * (hh * ee) * (‖A -ᵥ D‖ * ‖E -ᵥ D‖) := by ring
    have h := mul_right_cancel₀ hmu1 hmul
    calc ((bb - 1) * hh - kk * (dd - 1)) * (dd ^ 2 + hh ^ 2 - dd * ee)
        = (dd ^ 2 + hh ^ 2 - dd * ee) * ((bb - 1) * hh - kk * (dd - 1)) := by ring
      _ = ((bb - 1) * (dd - 1) + kk * hh) * (hh * ee) := h
      _ = hh * ee * ((bb - 1) * (dd - 1) + kk * hh) := by ring
  rw [key]
  ring
