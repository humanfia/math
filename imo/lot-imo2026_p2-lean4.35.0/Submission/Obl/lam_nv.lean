import Mathlib
import ChallengeDeps
import Submission.Obl.chi_nv
set_option linter.unusedVariables false

/-!
# `Submission.lam_nv`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.lam_nv`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/lam_nv/`
belong to this obligation.
-/

theorem Submission.lam_nv : ∀ (A B C K L O M N : Plane), ¬ Collinear ℝ ({A, B, C} : Set Plane) → M = midpoint ℝ A B → N = midpoint ℝ A C → InsideTriangle B M C K → InsideTriangle B N C L → InsideAngle L B A K → InsideAngle A C K L → EuclideanGeometry.angle K B A = EuclideanGeometry.angle A C L → IsCircumcentre A K L O → dist A B ≠ dist A C → 2 * dist C L * Real.sin (EuclideanGeometry.angle A B L) = dist A C * Real.sin (EuclideanGeometry.angle K B L) → 2 * dist B K * Real.sin (EuclideanGeometry.angle A C K) = dist A B * Real.sin (EuclideanGeometry.angle L C K) → (dist A K * Real.sin (EuclideanGeometry.angle K B A + EuclideanGeometry.angle B A K) = dist A B * Real.sin (EuclideanGeometry.angle K B A) ∧ dist A L * Real.sin (EuclideanGeometry.angle A C L + EuclideanGeometry.angle C A L) = dist A C * Real.sin (EuclideanGeometry.angle A C L) ∧ dist A C * Real.sin (EuclideanGeometry.angle A C B) = dist A B * Real.sin (EuclideanGeometry.angle A B C) ∧ EuclideanGeometry.angle K A L + EuclideanGeometry.angle B A K + EuclideanGeometry.angle C A L = EuclideanGeometry.angle B A C ∧ EuclideanGeometry.angle B A C + EuclideanGeometry.angle A B C + EuclideanGeometry.angle A C B = Real.pi ∧ dist A K * Real.sin (EuclideanGeometry.angle K A L) * Real.cos (EuclideanGeometry.angle A L K) = (dist A L - dist A K * Real.cos (EuclideanGeometry.angle K A L)) * Real.sin (EuclideanGeometry.angle A L K)) → (2 * Real.sin (EuclideanGeometry.angle B A C) * (Real.sin (EuclideanGeometry.angle A C B - EuclideanGeometry.angle K B A) * Real.sin (EuclideanGeometry.angle K B A - EuclideanGeometry.angle B A K) - Real.cos (EuclideanGeometry.angle A C B - EuclideanGeometry.angle K B A) * (2 * Real.sin (EuclideanGeometry.angle B A K) * Real.sin (EuclideanGeometry.angle K B A))) * (Real.sin (EuclideanGeometry.angle K B A) * Real.sin (EuclideanGeometry.angle K B A - EuclideanGeometry.angle B A K) + Real.cos (EuclideanGeometry.angle K B A) * (2 * Real.sin (EuclideanGeometry.angle B A K) * Real.sin (EuclideanGeometry.angle K B A))) = Real.sin (EuclideanGeometry.angle A C B) * (Real.sin (EuclideanGeometry.angle B A C + 2 * EuclideanGeometry.angle K B A) * Real.sin (EuclideanGeometry.angle K B A - EuclideanGeometry.angle B A K) + Real.cos (EuclideanGeometry.angle B A C + 2 * EuclideanGeometry.angle K B A) * (2 * Real.sin (EuclideanGeometry.angle B A K) * Real.sin (EuclideanGeometry.angle K B A))) * (2 * Real.sin (EuclideanGeometry.angle B A K) * Real.sin (EuclideanGeometry.angle K B A))) → (2 * Real.sin (EuclideanGeometry.angle B A C) * (Real.sin (EuclideanGeometry.angle A B C - EuclideanGeometry.angle A C L) * Real.sin (EuclideanGeometry.angle A C L - EuclideanGeometry.angle C A L) - Real.cos (EuclideanGeometry.angle A B C - EuclideanGeometry.angle A C L) * (2 * Real.sin (EuclideanGeometry.angle C A L) * Real.sin (EuclideanGeometry.angle A C L))) * (Real.sin (EuclideanGeometry.angle A C L) * Real.sin (EuclideanGeometry.angle A C L - EuclideanGeometry.angle C A L) + Real.cos (EuclideanGeometry.angle A C L) * (2 * Real.sin (EuclideanGeometry.angle C A L) * Real.sin (EuclideanGeometry.angle A C L))) = Real.sin (EuclideanGeometry.angle A B C) * (Real.sin (EuclideanGeometry.angle B A C + 2 * EuclideanGeometry.angle A C L) * Real.sin (EuclideanGeometry.angle A C L - EuclideanGeometry.angle C A L) + Real.cos (EuclideanGeometry.angle B A C + 2 * EuclideanGeometry.angle A C L) * (2 * Real.sin (EuclideanGeometry.angle C A L) * Real.sin (EuclideanGeometry.angle A C L))) * (2 * Real.sin (EuclideanGeometry.angle C A L) * Real.sin (EuclideanGeometry.angle A C L))) → Real.sin (EuclideanGeometry.angle B A C) ≠ 0 ∧ Real.sin (EuclideanGeometry.angle K B A) ≠ 0 ∧ Real.sin (EuclideanGeometry.angle A C B) ≠ 0 ∧ ((dist A K * Real.sin (EuclideanGeometry.angle K A L)) ^ 2 + (dist A L - dist A K * Real.cos (EuclideanGeometry.angle K A L)) ^ 2 ≠ 0) := by
  intro A B C K L O M N hABC hM hN hK hL hKa hLa h1 hO hne hE2 hE3 hD hRK hRL
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact EuclideanGeometry.sin_ne_zero_of_not_collinear (by
      have heq : ({B, A, C} : Set Plane) = {A, B, C} := by
        ext x
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      rwa [heq])
  · exact EuclideanGeometry.sin_ne_zero_of_not_collinear
      (Submission.Obl.chi_nv.not_collinear_KBA hABC hM hK)
  · exact EuclideanGeometry.sin_ne_zero_of_not_collinear (by
      have heq : ({A, C, B} : Set Plane) = {A, B, C} := by
        ext x
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      rwa [heq])
  · have hKL : K ≠ L := Submission.Obl.chi_nv.K_ne_L hABC hM hK hKa
    have hEq := Submission.Obl.chi_nv.sq_add_sq_eq_dist_sq A L K
    rw [EuclideanGeometry.angle_comm L A K, dist_comm L K] at hEq
    intro h0
    have hsq : dist K L ^ 2 = 0 := by rw [← hEq]; exact h0
    have hzero : dist K L = 0 := by nlinarith [hsq, dist_nonneg (x := K) (y := L)]
    exact hKL (dist_eq_zero.mp hzero)
