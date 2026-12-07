import Mathlib
import ChallengeDeps
import Submission.Obl.ef_through_exterior_tangent
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

/-!
# `Submission.interior_signs`

In the frame of `frame_coordinates`, if `hh > 0` then the coordinates satisfy `ee > 0`,
`kk > 0` and `(bb - 1) * hh - kk * (dd - 1) > 0`: `E` lies on the open segment `AC`
(`E ≠ A` by the angle condition), `B` and `D` lie on the same side of the line `AC`
(`D` is interior), and `A` and `D` lie on the same side of the line `BC` (`D` is interior).

The proof uses the positive barycentric coordinates of the interior point `D` in the
triangle `ABC`.  Taking the inner product with `b 1` of the barycentric decomposition
`D - A = w₁ (B - A) + w₂ (C - A)` gives `kk > 0`.  For the third sign, the determinant
`(bb - 1) * hh - kk * (dd - 1)` is (up to a positive factor) the oriented area of the
triangle `BCD`, and taking the same determinant of the decomposition
`D - C = w₀ (A - C) + w₁ (B - C)` shows that it has the same sign as the oriented area
of `BCA`, which is positive because `A` and `D` are on the same side of `BC`.
-/

open scoped EuclideanGeometry RealInnerProductSpace
open Affine Module

namespace Submission.Obl.interior_signs

end Submission.Obl.interior_signs

theorem Submission.interior_signs : ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)] (A B C D E F X O₁ O₂ : P) (affineIndependent_ABC : AffineIndependent ℝ ![A, B, C]) (acuteAngled_ABC : (⟨_, affineIndependent_ABC⟩ : Affine.Triangle ℝ P).AcuteAngled) (AC_lt_AB : dist A C < dist A B) (D_mem_interior_ABC : D ∈ (⟨_, affineIndependent_ABC⟩ : Affine.Triangle ℝ P).interior) (angle_DAB_eq_angle_CAD : EuclideanGeometry.angle D A B = EuclideanGeometry.angle C A D) (wbtw_A_E_C : Wbtw ℝ A E C) (angle_ADE_eq_angle_BCD : EuclideanGeometry.angle A D E = EuclideanGeometry.angle B C D) (wbtw_A_F_B : Wbtw ℝ A F B) (angle_FDA_eq_angle_DBC : EuclideanGeometry.angle F D A = EuclideanGeometry.angle D B C) (X_mem_AC : X ∈ line[ℝ, A, C]) (CX_eq_BX : dist C X = dist B X) (affineIndependent_ADC : AffineIndependent ℝ ![A, D, C]) (O₁_eq_circumcenter_ADC : O₁ = (⟨_, affineIndependent_ADC⟩ : Affine.Triangle ℝ P).circumcenter) (affineIndependent_EXD : AffineIndependent ℝ ![E, X, D]) (O₂_eq_circumcenter_EXD : O₂ = (⟨_, affineIndependent_EXD⟩ : Affine.Triangle ℝ P).circumcenter) (b : OrthonormalBasis (Fin 2) ℝ V) (bb kk dd hh ee : ℝ), inner ℝ (b 0) (C -ᵥ A) = dist A C ∧ inner ℝ (b 1) (C -ᵥ A) = 0 ∧ inner ℝ (b 0) (B -ᵥ A) = dist A C * bb ∧ inner ℝ (b 1) (B -ᵥ A) = dist A C * kk ∧ inner ℝ (b 0) (D -ᵥ A) = dist A C * dd ∧ inner ℝ (b 1) (D -ᵥ A) = dist A C * hh ∧ inner ℝ (b 0) (E -ᵥ A) = dist A C * ee ∧ inner ℝ (b 1) (E -ᵥ A) = 0 → 0 < hh → 0 < ee ∧ 0 < kk ∧ 0 < ((bb - 1) * hh - kk * (dd - 1)) := by
  intro V P _ _ _ _ _ A B C D E F X O₁ O₂ hABC hAcute hAClt hDint hAng1 hAE hAng2 hAF hAng3
    hXmem hCX hADC hO1 hEXD hO2 b bb kk dd hh ee hcoord hhh
  obtain ⟨hC0, hC1, hB0, hB1, hD0, hD1, hE0, hE1⟩ := hcoord
  -- Non-degeneracy of the relevant triangles.
  have hinjABC : Function.Injective ![A, B, C] := hABC.injective
  have hAC : A ≠ C := by
    intro h
    have h02 : (0 : Fin 3) = 2 := hinjABC (by simp [h])
    exact absurd h02 (by decide)
  have hBC : B ≠ C := by
    intro h
    have h12 : (1 : Fin 3) = 2 := hinjABC (by simp [h])
    exact absurd h12 (by decide)
  have hAD : A ≠ D := by
    intro h
    have h01 : (0 : Fin 3) = 1 := hADC.injective (by simp [h])
    exact absurd h01 (by decide)
  have hL : 0 < dist A C := dist_pos.mpr hAC
  -- Positive barycentric coordinates of the interior point `D`.
  obtain ⟨w, hwsum, hwpos, hwaff, hDvA, hDvB, hDvC⟩ :=
    Submission.Obl.ef_through_exterior_tangent.interior_decomp hABC hDint
  -- ## `kk > 0`
  have hkk : 0 < kk := by
    have hw1 : 0 < w 1 := hwpos 1
    have h := congrArg (fun v : V => inner ℝ (b 1) v) hDvA
    rw [hD1, inner_add_right, real_inner_smul_right, real_inner_smul_right, hB1, hC1,
      mul_zero, add_zero] at h
    -- `h : dist A C * hh = w 1 * (dist A C * kk)`
    have h2 : w 1 * kk = hh := by
      have h3 : dist A C * (w 1 * kk) = dist A C * hh := by linarith
      exact mul_left_cancel₀ hL.ne' h3
    have hkk_eq : kk = hh / w 1 := by
      rw [eq_div_iff (ne_of_gt hw1)]
      linarith
    rw [hkk_eq]
    exact div_pos hhh hw1
  -- ## `ee > 0`
  -- `D ∉ line[ℝ, B, C]`, hence `B`, `C`, `D` are not collinear.
  have hDnotBC : D ∉ line[ℝ, B, C] := by
    have h := Submission.Obl.ef_through_exterior_tangent.weight_ne_zero_of_not_mem_line
      (A := A) (B := B) (C := C) (D := D) hABC hwsum hwaff
      (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) (ne_of_gt (hwpos 0))
    simpa using h
  have hnotcol : ¬ Collinear ℝ ({B, C, D} : Set P) := by
    intro hcol
    exact hDnotBC (Collinear.mem_affineSpan_of_mem_of_ne hcol (p₁ := B) (p₂ := C) (p₃ := D)
      (by simp) (by simp) (by simp) hBC)
  -- `E` lies on the segment `AC`; write `E = lineMap A C t` with `t ∈ [0, 1]`.
  obtain ⟨t, ht, hEt⟩ := hAE
  have hEvA : E -ᵥ A = t • (C -ᵥ A) := by
    rw [← hEt, AffineMap.lineMap_apply, vadd_vsub]
  have hEe : dist A C * ee = t * dist A C := by
    have h := congrArg (fun v : V => inner ℝ (b 0) v) hEvA
    rw [hE0, real_inner_smul_right, hC0] at h
    exact h
  -- `E ≠ A` because otherwise `∠ADE = 0` while `∠BCD > 0`.
  have htne : t ≠ 0 := by
    intro ht0
    have hEA : E = A := by
      rw [← hEt, ht0, AffineMap.lineMap_apply_zero]
    have hA0 : EuclideanGeometry.angle A D E = 0 := by
      rw [hEA]
      exact EuclideanGeometry.angle_self_of_ne hAD
    have hpos : 0 < EuclideanGeometry.angle B C D :=
      EuclideanGeometry.angle_pos_of_not_collinear hnotcol
    have hzero : EuclideanGeometry.angle B C D = 0 := hAng2 ▸ hA0
    rw [hzero] at hpos
    exact lt_irrefl 0 hpos
  have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm htne)
  have hee : 0 < ee := by
    have hpos : 0 < dist A C * ee := by
      rw [hEe]
      exact mul_pos htpos hL
    exact pos_of_mul_pos_right hpos hL.le
  -- ## `(bb - 1) * hh - kk * (dd - 1) > 0`
  -- Inner products of `B - C`, `D - C`, `A - C` with the basis vectors.
  have hBC0 : inner ℝ (b 0) (B -ᵥ C) = dist A C * (bb - 1) := by
    rw [← vsub_sub_vsub_cancel_right B C A, inner_sub_right, hB0, hC0]
    ring
  have hBC1 : inner ℝ (b 1) (B -ᵥ C) = dist A C * kk := by
    rw [← vsub_sub_vsub_cancel_right B C A, inner_sub_right, hB1, hC1]
    ring
  have hDC0 : inner ℝ (b 0) (D -ᵥ C) = dist A C * (dd - 1) := by
    rw [← vsub_sub_vsub_cancel_right D C A, inner_sub_right, hD0, hC0]
    ring
  have hDC1 : inner ℝ (b 1) (D -ᵥ C) = dist A C * hh := by
    rw [← vsub_sub_vsub_cancel_right D C A, inner_sub_right, hD1, hC1]
    ring
  have hAC0 : inner ℝ (b 0) (A -ᵥ C) = -(dist A C) := by
    rw [← neg_vsub_eq_vsub_rev C A, inner_neg_right, hC0]
  have hAC1 : inner ℝ (b 1) (A -ᵥ C) = 0 := by
    rw [← neg_vsub_eq_vsub_rev C A, inner_neg_right, hC1, neg_zero]
  -- The determinant of `BCD` equals the determinant of `BCA` times `w 0`.
  have hdetD : inner ℝ (b 0) (B -ᵥ C) * inner ℝ (b 1) (D -ᵥ C) -
      inner ℝ (b 1) (B -ᵥ C) * inner ℝ (b 0) (D -ᵥ C) =
      (dist A C) ^ 2 * ((bb - 1) * hh - kk * (dd - 1)) := by
    rw [hBC0, hBC1, hDC0, hDC1]
    ring
  have hdetA : inner ℝ (b 0) (B -ᵥ C) * inner ℝ (b 1) (A -ᵥ C) -
      inner ℝ (b 1) (B -ᵥ C) * inner ℝ (b 0) (A -ᵥ C) =
      (dist A C) ^ 2 * kk := by
    rw [hBC0, hBC1, hAC0, hAC1]
    ring
  have hkey : inner ℝ (b 0) (B -ᵥ C) * inner ℝ (b 1) (D -ᵥ C) -
      inner ℝ (b 1) (B -ᵥ C) * inner ℝ (b 0) (D -ᵥ C) =
      w 0 * (inner ℝ (b 0) (B -ᵥ C) * inner ℝ (b 1) (A -ᵥ C) -
        inner ℝ (b 1) (B -ᵥ C) * inner ℝ (b 0) (A -ᵥ C)) := by
    simp only [hDvC, inner_add_right, real_inner_smul_right]
    ring
  have hsign : 0 < (bb - 1) * hh - kk * (dd - 1) := by
    have hL2 : 0 < (dist A C) ^ 2 := pow_pos hL 2
    have hpos : 0 < (dist A C) ^ 2 * ((bb - 1) * hh - kk * (dd - 1)) := by
      rw [← hdetD, hkey, hdetA]
      exact mul_pos (hwpos 0) (mul_pos hL2 hkk)
    exact pos_of_mul_pos_right hpos hL2.le
  exact ⟨hee, hkk, hsign⟩
