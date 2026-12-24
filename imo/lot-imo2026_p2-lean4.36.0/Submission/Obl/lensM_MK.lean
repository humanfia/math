import Mathlib
import ChallengeDeps
import Submission.Obl.iso_angle_conv
set_option linter.unusedVariables false

/-!
# `Submission.lensM_MK`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.lensM_MK`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/lensM_MK/`
belong to this obligation.
-/

open EuclideanGeometry
open scoped EuclideanGeometry
open Real

namespace Submission.Obl.lensM_MK

/-- If `P` is the midpoint of `A B`, the ray `BP` is the ray `BA`. -/
lemma angle_midpoint_left {X A B P : Plane} (hP : P = midpoint ℝ A B) :
    ∠ X B P = ∠ X B A := by
  have hPB : P - B = (2 : ℝ)⁻¹ • (A - B) := by
    have h2 : (⅟2 : ℝ) = (2 : ℝ)⁻¹ := invOf_eq_inv 2
    rw [hP, midpoint_eq_smul_add, h2]
    module
  rw [EuclideanGeometry.angle, EuclideanGeometry.angle]
  rw [show (X -ᵥ B : Plane) = X - B from rfl, show (P -ᵥ B : Plane) = P - B from rfl,
      show (A -ᵥ B : Plane) = A - B from rfl, hPB]
  exact InnerProductGeometry.angle_smul_right_of_pos _ _ (by norm_num : (0 : ℝ) < 2⁻¹)

/-- The distance from the midpoint of `A B` to `B` is `dist A B / 2`. -/
lemma dist_midpoint_right_half (A B : Plane) :
    dist (midpoint ℝ A B) B = dist A B / 2 := by
  rw [dist_midpoint_right, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  ring

end Submission.Obl.lensM_MK

theorem Submission.lensM_MK : ∀ (A B C K L O M N : Plane), ¬ Collinear ℝ ({A, B, C} : Set Plane) → M = midpoint ℝ A B → N = midpoint ℝ A C → InsideTriangle B M C K → InsideTriangle B N C L → InsideAngle L B A K → InsideAngle A C K L → EuclideanGeometry.angle K B A = EuclideanGeometry.angle A C L → IsCircumcentre A K L O → dist A B ≠ dist A C → 2 * dist C L * Real.sin (EuclideanGeometry.angle A B L) = dist A C * Real.sin (EuclideanGeometry.angle K B L) → 2 * dist B K * Real.sin (EuclideanGeometry.angle A C K) = dist A B * Real.sin (EuclideanGeometry.angle L C K) → dist M K * Real.sin (EuclideanGeometry.angle K B A + EuclideanGeometry.angle L C K) = dist A B / 2 * Real.sin (EuclideanGeometry.angle K B A) := by
  intro A B C K L O M N hABC hM hN hK hL hKa hLa h1 hO hne h2 h3
  -- `A ≠ B`, so the midpoint `M` of `AB` is distinct from `B`
  have hAB : A ≠ B := by
    intro h
    apply hABC
    rw [h]
    simpa using collinear_pair ℝ B C
  have hMBne : M ≠ B := by
    intro h
    have h' : midpoint ℝ A B = B := by rw [← hM]; exact h
    exact hAB ((midpoint_eq_right_iff ℝ).mp h')
  -- `o005`: `∠LCK = ∠BMK`
  have hu : ∠ L C K = ∠ B M K :=
    (Submission.iso_angle_conv A B C K L M N hABC hM hN hK hL hKa hLa h1 h2 h3).2
  -- Step 1: the ray `BM` is the ray `BA`, so `∠KBM = ∠KBA`
  have hKBM : ∠ K B M = ∠ K B A :=
    Submission.Obl.lensM_MK.angle_midpoint_left (X := K) (A := A) (B := B) (P := M) hM
  -- Step 2: angle sum in the triangle `BMK`
  have hsum : ∠ B M K + ∠ M K B + ∠ K B M = π :=
    angle_add_angle_add_angle_eq_pi (p₁ := B) (p₂ := M) (p₃ := K) hMBne
  -- Step 3: `∠BKM = π - (∠KBA + ∠LCK)`, so its sine is `sin(∠KBA + ∠LCK)`
  have hBKM : ∠ B K M = π - (∠ K B A + ∠ L C K) := by
    rw [EuclideanGeometry.angle_comm B K M]
    linarith
  have hsinBKM : Real.sin (∠ B K M) = Real.sin (∠ K B A + ∠ L C K) := by
    rw [hBKM, Real.sin_pi_sub]
  -- Step 4: `∠MBK = ∠KBA` and `dist M B = dist A B / 2`
  have hMBK : ∠ M B K = ∠ K B A :=
    (EuclideanGeometry.angle_comm M B K).trans hKBM
  have hBM : dist M B = dist A B / 2 := by
    rw [hM]
    exact Submission.Obl.lensM_MK.dist_midpoint_right_half A B
  -- Step 5: the sine rule in the triangle `BKM`
  have hs := EuclideanGeometry.sin_angle_mul_dist_eq_sin_angle_mul_dist B K M
  rw [hsinBKM, hMBK, hBM, dist_comm K M] at hs
  rw [mul_comm (dist M K), mul_comm (dist A B / 2)]
  exact hs
