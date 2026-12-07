import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.lensN_degenerate_Y`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.lensN_degenerate_Y`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/lensN_degenerate_Y/`
belong to this obligation.
-/

theorem Submission.lensN_degenerate_Y : ∀ (A B C K L O M N Y : Plane), ¬ Collinear ℝ ({A, B, C} : Set Plane) → M = midpoint ℝ A B → N = midpoint ℝ A C → InsideTriangle B M C K → InsideTriangle B N C L → InsideAngle L B A K → InsideAngle A C K L → EuclideanGeometry.angle K B A = EuclideanGeometry.angle A C L → IsCircumcentre A K L O → dist A B ≠ dist A C → 2 * dist C L * Real.sin (EuclideanGeometry.angle A B L) = dist A C * Real.sin (EuclideanGeometry.angle K B L) → 2 * dist B K * Real.sin (EuclideanGeometry.angle A C K) = dist A B * Real.sin (EuclideanGeometry.angle L C K) → dist O Y = dist O A → Y ≠ L → Collinear ℝ ({N, L, Y} : Set Plane) → dist L Y = dist L N + dist N Y → EuclideanGeometry.angle K B L = EuclideanGeometry.angle L N C → ¬ Collinear ℝ ({A, K, L} : Set Plane) → EuclideanGeometry.angle A Y L = Real.pi - EuclideanGeometry.angle A K L → Y = N → dist N Y * Real.sin (EuclideanGeometry.angle A K L) = dist A C / 2 * Real.sin (EuclideanGeometry.angle A K L - EuclideanGeometry.angle K B L) ∧ Real.sin (EuclideanGeometry.angle A K L) ≠ 0 := by
  intro A B C K L O M N Y _hABC hM hN _hK _hL _hKangle _hLangle _h1 _hO _hABne
    _hsr1 _hsr2 _hOY _hYL _hcol _hord h2 hKL hchi hYN
  subst Y
  constructor
  · -- `Y = N`, so `dist N Y = 0`; it remains to see that `sin (∠ A K L - ∠ K B L) = 0`,
    -- which follows from `∠ A K L = ∠ C N L = ∠ K B L`.
    have hmid : A -ᵥ N = -(C -ᵥ N) := by
      rw [hN, left_vsub_midpoint, right_vsub_midpoint, ← smul_neg, neg_vsub_eq_vsub_rev]
    -- `N` is the midpoint of `A C`, so the ray `N A` is opposite to the ray `N C`.
    have hangleANL : EuclideanGeometry.angle A N L = Real.pi - EuclideanGeometry.angle C N L := by
      have h := InnerProductGeometry.angle_neg_left (C -ᵥ N) (L -ᵥ N)
      rw [← hmid] at h
      simpa only [EuclideanGeometry.angle] using h
    have hAKLeq : EuclideanGeometry.angle A K L = EuclideanGeometry.angle C N L := by
      have hpi : Real.pi - EuclideanGeometry.angle A K L = Real.pi - EuclideanGeometry.angle C N L := by
        rw [← hchi]
        exact hangleANL
      linarith
    have hAKLz : EuclideanGeometry.angle A K L = EuclideanGeometry.angle K B L := by
      rw [hAKLeq, EuclideanGeometry.angle_comm C N L, ← h2]
    simp [hAKLz]
  · exact EuclideanGeometry.sin_ne_zero_of_not_collinear hKL
