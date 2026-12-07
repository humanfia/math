import Mathlib
import ChallengeDeps
import Submission.Obl.chi_nv
import Submission.Obl.chi_core_lin
import Submission.Obl.chi_core_const
import Submission.Obl.chi_elim
import Submission.Obl.chi_bridge
set_option linter.unusedVariables false

/-!
# `Submission.tc_chi_core`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.tc_chi_core`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/tc_chi_core/`
belong to this obligation.
-/

open EuclideanGeometry

theorem Submission.tc_chi_core : ∀ (A B C K L O M N : Plane), ¬ Collinear ℝ ({A, B, C} : Set Plane) → M = midpoint ℝ A B → N = midpoint ℝ A C → InsideTriangle B M C K → InsideTriangle B N C L → InsideAngle L B A K → InsideAngle A C K L → EuclideanGeometry.angle K B A = EuclideanGeometry.angle A C L → IsCircumcentre A K L O → dist A B ≠ dist A C → 2 * dist C L * Real.sin (EuclideanGeometry.angle A B L) = dist A C * Real.sin (EuclideanGeometry.angle K B L) → 2 * dist B K * Real.sin (EuclideanGeometry.angle A C K) = dist A B * Real.sin (EuclideanGeometry.angle L C K) → (dist A K * Real.sin (EuclideanGeometry.angle K B A + EuclideanGeometry.angle B A K) = dist A B * Real.sin (EuclideanGeometry.angle K B A) ∧ dist A L * Real.sin (EuclideanGeometry.angle A C L + EuclideanGeometry.angle C A L) = dist A C * Real.sin (EuclideanGeometry.angle A C L) ∧ dist A C * Real.sin (EuclideanGeometry.angle A C B) = dist A B * Real.sin (EuclideanGeometry.angle A B C) ∧ EuclideanGeometry.angle K A L + EuclideanGeometry.angle B A K + EuclideanGeometry.angle C A L = EuclideanGeometry.angle B A C ∧ EuclideanGeometry.angle B A C + EuclideanGeometry.angle A B C + EuclideanGeometry.angle A C B = Real.pi ∧ dist A L * Real.sin (EuclideanGeometry.angle K A L) * Real.cos (EuclideanGeometry.angle A K L) = (dist A K - dist A L * Real.cos (EuclideanGeometry.angle K A L)) * Real.sin (EuclideanGeometry.angle A K L)) → (2 * Real.sin (EuclideanGeometry.angle B A C) * (Real.sin (EuclideanGeometry.angle A C B - EuclideanGeometry.angle K B A) * Real.sin (EuclideanGeometry.angle K B A - EuclideanGeometry.angle B A K) - Real.cos (EuclideanGeometry.angle A C B - EuclideanGeometry.angle K B A) * (2 * Real.sin (EuclideanGeometry.angle B A K) * Real.sin (EuclideanGeometry.angle K B A))) * (Real.sin (EuclideanGeometry.angle K B A) * Real.sin (EuclideanGeometry.angle K B A - EuclideanGeometry.angle B A K) + Real.cos (EuclideanGeometry.angle K B A) * (2 * Real.sin (EuclideanGeometry.angle B A K) * Real.sin (EuclideanGeometry.angle K B A))) = Real.sin (EuclideanGeometry.angle A C B) * (Real.sin (EuclideanGeometry.angle B A C + 2 * EuclideanGeometry.angle K B A) * Real.sin (EuclideanGeometry.angle K B A - EuclideanGeometry.angle B A K) + Real.cos (EuclideanGeometry.angle B A C + 2 * EuclideanGeometry.angle K B A) * (2 * Real.sin (EuclideanGeometry.angle B A K) * Real.sin (EuclideanGeometry.angle K B A))) * (2 * Real.sin (EuclideanGeometry.angle B A K) * Real.sin (EuclideanGeometry.angle K B A))) → (2 * Real.sin (EuclideanGeometry.angle B A C) * (Real.sin (EuclideanGeometry.angle A B C - EuclideanGeometry.angle A C L) * Real.sin (EuclideanGeometry.angle A C L - EuclideanGeometry.angle C A L) - Real.cos (EuclideanGeometry.angle A B C - EuclideanGeometry.angle A C L) * (2 * Real.sin (EuclideanGeometry.angle C A L) * Real.sin (EuclideanGeometry.angle A C L))) * (Real.sin (EuclideanGeometry.angle A C L) * Real.sin (EuclideanGeometry.angle A C L - EuclideanGeometry.angle C A L) + Real.cos (EuclideanGeometry.angle A C L) * (2 * Real.sin (EuclideanGeometry.angle C A L) * Real.sin (EuclideanGeometry.angle A C L))) = Real.sin (EuclideanGeometry.angle A B C) * (Real.sin (EuclideanGeometry.angle B A C + 2 * EuclideanGeometry.angle A C L) * Real.sin (EuclideanGeometry.angle A C L - EuclideanGeometry.angle C A L) + Real.cos (EuclideanGeometry.angle B A C + 2 * EuclideanGeometry.angle A C L) * (2 * Real.sin (EuclideanGeometry.angle C A L) * Real.sin (EuclideanGeometry.angle A C L))) * (2 * Real.sin (EuclideanGeometry.angle C A L) * Real.sin (EuclideanGeometry.angle A C L))) → Real.cos (EuclideanGeometry.angle A K L) * Real.sin (EuclideanGeometry.angle A C L) * Real.sin (EuclideanGeometry.angle A B C - EuclideanGeometry.angle A C L - EuclideanGeometry.angle C A L) = Real.sin (EuclideanGeometry.angle A K L) * Real.sin (EuclideanGeometry.angle C A L) * Real.cos (EuclideanGeometry.angle A B C) := by
  intro A B C K L O M N hABC hM hN hK hL hKa hLa h1 hO hne hE2 hE3 hD hRK hRL
  -- ## Non-degeneracy of the configuration (`chi_nv`)
  obtain ⟨hsinA, hsinx, hsinB, hKL⟩ :=
    Submission.chi_nv A B C K L O M N hABC hM hN hK hL hKa hLa h1 hO hne hE2 hE3 hD hRK hRL
  obtain ⟨hD1, hD2, hD3, hD4, hD5, hD6⟩ := hD
  -- ## The two coefficient identities of the elimination (`chi_core_lin`, `chi_core_const`)
  have hI1 :=
    Submission.chi_core_lin (EuclideanGeometry.angle K B A) (EuclideanGeometry.angle B A K)
      (EuclideanGeometry.angle C A L) (EuclideanGeometry.angle B A C)
      (EuclideanGeometry.angle A B C) (EuclideanGeometry.angle A C B) hD5
  have hI0 :=
    Submission.chi_core_const (EuclideanGeometry.angle K B A) (EuclideanGeometry.angle B A K)
      (EuclideanGeometry.angle C A L) (EuclideanGeometry.angle B A C)
      (EuclideanGeometry.angle A B C) (EuclideanGeometry.angle A C B) hD5
  -- ## The two residuals vanish
  have hRK0 := sub_eq_zero.mpr hRK
  have hRL0 := by
    have h := hRL
    rw [← h1] at h
    exact sub_eq_zero.mpr h
  -- ## Assembling them (`chi_elim`)
  have hF :=
    Submission.chi_elim (EuclideanGeometry.angle K B A) (EuclideanGeometry.angle B A K)
      (EuclideanGeometry.angle C A L) (EuclideanGeometry.angle B A C)
      (EuclideanGeometry.angle A B C) (EuclideanGeometry.angle A C B) hI1 hI0 hRK0 hRL0
  -- ## The distances occurring are nonzero
  have hAB : A ≠ B := ne₁₂_of_not_collinear hABC
  have hAC : A ≠ C := ne₁₃_of_not_collinear hABC
  have hb : dist A C ≠ 0 := dist_ne_zero.mpr hAC
  have hc : dist A B ≠ 0 := dist_ne_zero.mpr hAB
  -- ## The `L`-sine-rule of `D`, in terms of `angle K B A`
  have hD2' :
      dist A L * Real.sin (EuclideanGeometry.angle K B A + EuclideanGeometry.angle C A L) =
        dist A C * Real.sin (EuclideanGeometry.angle K B A) := by
    rw [h1]
    exact hD2
  -- ## Divide the assembled identity by the nonzero factor
  have hm : (2 * Real.sin (EuclideanGeometry.angle B A C) * Real.sin (EuclideanGeometry.angle K B A) ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hsinA) (pow_ne_zero 2 hsinx)
  have hF' := (mul_eq_zero.mp hF).resolve_left hm
  -- ## The bridge to the frozen conclusion (`chi_bridge`)
  have hgoal :=
    Submission.chi_bridge (dist A K) (dist A L) (dist A C) (dist A B)
      (EuclideanGeometry.angle K B A) (EuclideanGeometry.angle B A K)
      (EuclideanGeometry.angle C A L) (EuclideanGeometry.angle B A C)
      (EuclideanGeometry.angle A B C) (EuclideanGeometry.angle A C B)
      (EuclideanGeometry.angle K A L) (EuclideanGeometry.angle A K L)
      hD5 hD4 hD1 hD2' hD3 hD6 hb hc hsinx hsinB hKL hF'
  rw [← h1]
  exact hgoal
