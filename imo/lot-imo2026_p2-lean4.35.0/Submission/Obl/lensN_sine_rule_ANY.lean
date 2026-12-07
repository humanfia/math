import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.lensN_sine_rule_ANY`

Sine rule plus angle sum in a nondegenerate triangle `ANY`, where `N` is the midpoint of `AC`:
if `∠ ANY = z` and `∠ AYN = π − chi`, then `NY · sin chi = (AC/2) · sin (chi − z)`.
-/

open EuclideanGeometry

theorem Submission.lensN_sine_rule_ANY : ∀ (A C N Y : Plane) (z chi : ℝ), N = midpoint ℝ A C → ¬ Collinear ℝ ({A, N, Y} : Set Plane) → EuclideanGeometry.angle A N Y = z → EuclideanGeometry.angle A Y N = Real.pi - chi → dist N Y * Real.sin chi = dist A C / 2 * Real.sin (chi - z) := by
  intro A C N Y z chi hN hnc hz hchi
  -- `A ≠ N`, from non-collinearity
  have hAN : A ≠ N := ne₁₂_of_not_collinear hnc
  -- the angles of triangle `A N Y` sum to `π`
  have hsum : EuclideanGeometry.angle N A Y + EuclideanGeometry.angle A Y N + EuclideanGeometry.angle Y N A = Real.pi :=
    angle_add_angle_add_angle_eq_pi (p₁ := N) (p₂ := A) (p₃ := Y) hAN
  have hYNA : EuclideanGeometry.angle Y N A = z := by
    rw [angle_comm (p₁ := Y) (p₂ := N) (p₃ := A), hz]
  rw [hchi, hYNA] at hsum
  -- hence the angle at `A` is `chi - z`
  have hNAY : EuclideanGeometry.angle N A Y = chi - z := by linarith
  -- the sine rule in triangle `A N Y`
  have hsine :
      Real.sin (EuclideanGeometry.angle A Y N) * dist Y N =
        Real.sin (EuclideanGeometry.angle N A Y) * dist N A :=
    sin_angle_mul_dist_eq_sin_angle_mul_dist (p₁ := A) (p₂ := Y) (p₃ := N)
  rw [hchi, Real.sin_pi_sub, hNAY] at hsine
  -- `dist N A = AC / 2` as `N` is the midpoint of `AC`
  have hmid : dist N A = dist A C / 2 := by
    rw [hN, dist_midpoint_left]
    simp only [Real.norm_two]
    ring
  rw [dist_comm Y N, hmid] at hsine
  rw [mul_comm (Real.sin chi), mul_comm (Real.sin (chi - z))] at hsine
  exact hsine
