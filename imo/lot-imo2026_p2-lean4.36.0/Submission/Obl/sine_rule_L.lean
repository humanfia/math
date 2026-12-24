import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.sine_rule_L`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.sine_rule_L`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/sine_rule_L/`
belong to this obligation.
-/

open EuclideanGeometry
open scoped EuclideanGeometry

namespace Submission.Obl.sine_rule_L

/-- If a point `P` lies inside the angle `∠ X Y Z` (in the sense of `InsideAngle`),
then the ray `Y P` splits the angle: `∠ X Y Z = ∠ X Y P + ∠ P Y Z`. -/
lemma angle_eq_add_of_insideAngle {X Y Z P : Plane} (hYZ : Z ≠ Y)
    (h : InsideAngle X Y Z P) :
    ∠ X Y Z = ∠ X Y P + ∠ P Y Z := by
  obtain ⟨s, t, hs, ht, hP⟩ := h
  have hb : (Z - Y : Plane) ≠ 0 := sub_ne_zero.mpr hYZ
  have hy : t • (Z - Y) ≠ 0 := smul_ne_zero ht.ne' hb
  -- The parallelogram angle-addition lemma, applied to the two edge vectors
  -- `s • (X - Y)` and `t • (Z - Y)` whose sum is `P - Y`.
  have key := InnerProductGeometry.angle_eq_angle_add_add_angle_add (s • (X - Y))
    (y := t • (Z - Y)) hy
  rw [← hP] at key
  rw [InnerProductGeometry.angle_smul_left_of_pos _ _ hs,
      InnerProductGeometry.angle_smul_right_of_pos _ _ ht,
      InnerProductGeometry.angle_smul_left_of_pos _ _ hs,
      InnerProductGeometry.angle_smul_left_of_pos _ _ ht] at key
  simpa only [EuclideanGeometry.angle, vsub_eq_sub, InnerProductGeometry.angle_comm] using key

end Submission.Obl.sine_rule_L

theorem Submission.sine_rule_L : ∀ (A B C K L M N : Plane), ¬ Collinear ℝ ({A, B, C} : Set Plane) → M = midpoint ℝ A B → N = midpoint ℝ A C → InsideTriangle B M C K → InsideTriangle B N C L → InsideAngle L B A K → InsideAngle A C K L → EuclideanGeometry.angle K B A = EuclideanGeometry.angle A C L → EuclideanGeometry.angle L B K = EuclideanGeometry.angle L N C → 2 * dist C L * Real.sin (EuclideanGeometry.angle A B L) = dist A C * Real.sin (EuclideanGeometry.angle K B L) := by
  intro A B C K L M N hABC hM hN hK hL hKa hLa h1 h2
  -- `A B C` is a nondegenerate triangle, so `A ≠ B` and `A ≠ C`.
  have hAB : A ≠ B := by
    rintro rfl
    exact hABC (by simpa using collinear_pair ℝ A C)
  have hAC : A ≠ C := by
    rintro rfl
    exact hABC (by simpa using collinear_pair ℝ B A)
  -- `N` is the midpoint of `AC`, so `N ≠ C`.
  have hCN : C ≠ N := by
    rw [hN]
    intro h
    exact hAC ((midpoint_eq_right_iff ℝ).mp h.symm)
  -- `K` lies inside `∠ L B A`, so `∠ A B L = ∠ K B A + ∠ K B L`.
  have hABL : ∠ A B L = ∠ K B A + ∠ K B L := by
    have h := Submission.Obl.sine_rule_L.angle_eq_add_of_insideAngle (X := L) (Y := B) (Z := A) (P := K) hAB hKa
    rw [EuclideanGeometry.angle_comm A B L, h, EuclideanGeometry.angle_comm L B K, add_comm]
  -- As `N` is the midpoint of `A C`, the ray `C N` is the ray `C A`,
  -- hence `∠ L C N = ∠ A C L`.
  have hLCN : ∠ L C N = ∠ A C L := by
    have hr : (0 : ℝ) < ⅟2 := by norm_num
    have hrv : (⅟2 : ℝ) • (A -ᵥ C) = N -ᵥ C := by
      rw [hN]
      exact (midpoint_vsub_right (R := ℝ) A C).symm
    have h := EuclideanGeometry.angle_smul_right_of_pos (p₁ := L) (p₂ := C) (p₃ := N) (p₄ := A) (r := ⅟2) hr hrv
    exact h.trans (EuclideanGeometry.angle_comm L C A)
  have hNCL : ∠ N C L = ∠ K B A :=
    (EuclideanGeometry.angle_comm N C L).trans (hLCN.trans h1.symm)
  have hLNC : ∠ L N C = ∠ K B L :=
    h2.symm.trans (EuclideanGeometry.angle_comm L B K)
  -- The angles of the triangle `L N C` sum to `π`.
  have hsum := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (p₁ := N) (p₂ := C) L hCN
  have hCLN : ∠ C L N = Real.pi - (∠ K B A + ∠ K B L) := by
    rw [hNCL, hLNC] at hsum
    linarith
  have hsinCLN : Real.sin (∠ C L N) = Real.sin (∠ A B L) := by
    rw [hCLN, hABL, Real.sin_pi_sub]
  -- The law of sines in the triangle `L N C`.
  have hsine := EuclideanGeometry.sin_angle_mul_dist_eq_sin_angle_mul_dist L N C
  rw [hsinCLN, hLNC] at hsine
  rw [mul_comm (Real.sin (∠ K B L)) (dist N C),
      mul_comm (Real.sin (∠ A B L)) (dist C L)] at hsine
  have hmain : dist C L * Real.sin (∠ A B L) = dist N C * Real.sin (∠ K B L) := hsine.symm
  -- `dist N C = dist A C / 2`, and multiply the sine-rule identity by `2`.
  have hNC : dist N C = dist A C / 2 := by
    rw [hN, dist_midpoint_right, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    ring
  rw [hNC] at hmain
  linarith
