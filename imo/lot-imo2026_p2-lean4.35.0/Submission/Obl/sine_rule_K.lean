import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.sine_rule_K`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.sine_rule_K`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/sine_rule_K/`
belong to this obligation.
-/

open EuclideanGeometry
open scoped EuclideanGeometry
open Real

namespace Submission.Obl.sine_rule_K

/-- If `P` lies inside the angle `∠XYZ` (with `X ≠ Y`), then the angle at `Y`
splits as `∠XYZ = ∠XYP + ∠PYZ`. -/
lemma angle_eq_add_of_inside {X Y Z P : Plane}
    (hXY : X ≠ Y) (h : InsideAngle X Y Z P) :
    ∠ X Y Z = ∠ X Y P + ∠ P Y Z := by
  obtain ⟨s, t, hs, ht, hP⟩ := h
  have hu : s • (X - Y) ≠ 0 := by
    rw [smul_ne_zero_iff]
    exact ⟨hs.ne', sub_ne_zero.mpr hXY⟩
  -- vector form of "the ray to `P` lies between the rays to `X` and `Z`"
  have key := InnerProductGeometry.angle_eq_angle_add_add_angle_add
    (t • (Z - Y)) (y := s • (X - Y)) hu
  have k1 : InnerProductGeometry.angle (t • (Z - Y)) (s • (X - Y))
      = InnerProductGeometry.angle (X - Y) (Z - Y) := by
    rw [InnerProductGeometry.angle_smul_left_of_pos _ _ ht,
        InnerProductGeometry.angle_smul_right_of_pos _ _ hs,
        InnerProductGeometry.angle_comm]
  have k2 : InnerProductGeometry.angle (t • (Z - Y)) (s • (X - Y) + t • (Z - Y))
      = InnerProductGeometry.angle (s • (X - Y) + t • (Z - Y)) (Z - Y) := by
    rw [InnerProductGeometry.angle_smul_left_of_pos _ _ ht, InnerProductGeometry.angle_comm]
  have k3 : InnerProductGeometry.angle (s • (X - Y)) (s • (X - Y) + t • (Z - Y))
      = InnerProductGeometry.angle (X - Y) (s • (X - Y) + t • (Z - Y)) := by
    rw [InnerProductGeometry.angle_smul_left_of_pos _ _ hs]
  rw [add_comm (t • (Z - Y)) (s • (X - Y))] at key
  rw [k1, k2, k3] at key
  rw [add_comm] at key
  rw [EuclideanGeometry.angle, EuclideanGeometry.angle, EuclideanGeometry.angle]
  rw [show (X -ᵥ Y : Plane) = X - Y from rfl, show (Z -ᵥ Y : Plane) = Z - Y from rfl,
      show (P -ᵥ Y : Plane) = P - Y from rfl, hP]
  exact key

end Submission.Obl.sine_rule_K

theorem Submission.sine_rule_K : ∀ (A B C K L M N : Plane), ¬ Collinear ℝ ({A, B, C} : Set Plane) → M = midpoint ℝ A B → N = midpoint ℝ A C → InsideTriangle B M C K → InsideTriangle B N C L → InsideAngle L B A K → InsideAngle A C K L → EuclideanGeometry.angle K B A = EuclideanGeometry.angle A C L → EuclideanGeometry.angle L C K = EuclideanGeometry.angle B M K → 2 * dist B K * Real.sin (EuclideanGeometry.angle A C K) = dist A B * Real.sin (EuclideanGeometry.angle L C K) := by
  intro A B C K L M N hABC hM hN hK hL hKangle hLangle h1 h3
  -- `A` differs from the other two vertices
  have hAB : A ≠ B := by
    intro h
    apply hABC
    rw [h]
    simpa using collinear_pair ℝ B C
  have hAC : A ≠ C := by
    intro h
    apply hABC
    rw [h]
    simpa using collinear_pair ℝ B C
  -- Step 1: `L` inside `∠ACK` splits it
  have hACK : ∠ A C K = ∠ A C L + ∠ L C K :=
    Submission.Obl.sine_rule_K.angle_eq_add_of_inside hAC hLangle
  -- Step 2: the ray `BM` is the ray `BA`
  have hKBM : ∠ K B M = ∠ K B A := by
    have hMB : M - B = (2 : ℝ)⁻¹ • (A - B) := by
      have h2 : (⅟2 : ℝ) = (2 : ℝ)⁻¹ := invOf_eq_inv 2
      rw [hM, midpoint_eq_smul_add, h2]
      module
    rw [EuclideanGeometry.angle, EuclideanGeometry.angle]
    rw [show (K -ᵥ B : Plane) = K - B from rfl, show (M -ᵥ B : Plane) = M - B from rfl,
        show (A -ᵥ B : Plane) = A - B from rfl, hMB]
    exact InnerProductGeometry.angle_smul_right_of_pos _ _ (by norm_num : (0 : ℝ) < 2⁻¹)
  -- Step 3: `M ≠ B`, so triangle `BMK` has angle sum `π`
  have hMBne : M ≠ B := by
    rw [hM]
    exact fun h => hAB ((midpoint_eq_right_iff ℝ).mp h)
  have hsum : ∠ B M K + ∠ M K B + ∠ K B M = π :=
    angle_add_angle_add_angle_eq_pi (p₁ := B) (p₂ := M) (p₃ := K) hMBne
  -- Step 4: sine rule in triangle `MKB`
  have hsin := law_sin (p₁ := M) (p₂ := K) (p₃ := B)
  -- `sin ∠MKB = sin ∠ACK`, because `∠MKB = π - ∠ACK`
  have hsinMKB : Real.sin (∠ M K B) = Real.sin (∠ A C K) := by
    have hang : ∠ M K B = π - ∠ A C K := by linarith
    rw [hang, Real.sin_pi_sub]
  have hsinBMK : Real.sin (∠ B M K) = Real.sin (∠ L C K) := by
    rw [h3]
  have hdist : dist B M = dist A B / 2 := by
    rw [hM, dist_right_midpoint, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  rw [hsinMKB, hsinBMK, hdist, dist_comm K B] at hsin
  linear_combination 2 * hsin
