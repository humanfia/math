import Mathlib
import ChallengeDeps
import Submission.Obl.iso_angle_conv
set_option linter.unusedVariables false

/-!
# `Submission.lensM_MX`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.lensM_MX`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/lensM_MX/`
belong to this obligation.
-/

open EuclideanGeometry
open scoped EuclideanGeometry
open Real

namespace Submission.Obl.lensM_MX

end Submission.Obl.lensM_MX

theorem Submission.lensM_MX : ∀ (A B C K L O M N X : Plane), ¬ Collinear ℝ ({A, B, C} : Set Plane) → M = midpoint ℝ A B → N = midpoint ℝ A C → InsideTriangle B M C K → InsideTriangle B N C L → InsideAngle L B A K → InsideAngle A C K L → EuclideanGeometry.angle K B A = EuclideanGeometry.angle A C L → IsCircumcentre A K L O → dist A B ≠ dist A C → 2 * dist C L * Real.sin (EuclideanGeometry.angle A B L) = dist A C * Real.sin (EuclideanGeometry.angle K B L) → 2 * dist B K * Real.sin (EuclideanGeometry.angle A C K) = dist A B * Real.sin (EuclideanGeometry.angle L C K) → dist O X = dist O A → X ≠ K → Collinear ℝ ({M, K, X} : Set Plane) → dist K X = dist K M + dist M X → dist O M < dist O A → EuclideanGeometry.angle A X K + EuclideanGeometry.angle A L K = Real.pi → dist M X * Real.sin (EuclideanGeometry.angle A L K) = dist A B / 2 * Real.sin (EuclideanGeometry.angle A L K - EuclideanGeometry.angle L C K) := by
  intro A B C K L O M N X hABC hM hN hK hL hKa hLa h1 hO hne E2 E3 hOX hXK hcol hdist hOM hAXK
  -- ## Nondegeneracy
  have hAB : A ≠ B := by
    intro h
    apply hABC
    rw [h]
    simpa using collinear_pair ℝ B C
  have hMA : A ≠ M := by
    intro h
    apply hAB
    have h' : midpoint ℝ A B = A := by rw [← hM]; exact h.symm
    exact (midpoint_eq_left_iff ℝ).mp h'
  have hMB : M ≠ B := by
    intro h
    apply hAB
    have h' : midpoint ℝ A B = B := by rw [← hM]; exact h
    exact (midpoint_eq_right_iff ℝ).mp h'
  -- `K ≠ M`: otherwise `dist O K = dist O M < dist O A`, contradicting `hO`.
  have hOK : dist O K = dist O A := hO.1.symm
  have hKM : K ≠ M := by
    rintro rfl
    rw [hOK] at hOM
    exact lt_irrefl _ hOM
  -- `M ≠ X`: otherwise `dist O M = dist O X = dist O A`, contradicting `hOM`.
  have hMX : M ≠ X := by
    intro h
    rw [← h] at hOX
    linarith
  -- ## The point `M` lies between `X` and `K`
  have hXMK : ∠ X M K = π := by
    have hd : dist X K = dist X M + dist K M := by
      rw [dist_comm X K, dist_comm X M, add_comm]
      exact hdist
    exact (dist_eq_add_dist_iff_angle_eq_pi (p₁ := X) (p₂ := M) (p₃ := K) hMX.symm hKM).mp hd
  -- ## The point `M` lies between `A` and `B`, so `M` is not `A`
  have hAM : dist A M = dist A B / 2 := by
    rw [hM, dist_left_midpoint, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hBM : dist B M = dist A B / 2 := by
    rw [hM, dist_right_midpoint, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hAMB : ∠ A M B = π := by
    have hd : dist A B = dist A M + dist B M := by
      rw [hAM, hBM]
      ring
    exact (dist_eq_add_dist_iff_angle_eq_pi (p₁ := A) (p₂ := M) (p₃ := B) hMA hMB.symm).mp hd
  -- ## The two angles at `M` and at `X`
  -- vertical angles: `∠AMX = ∠BMK`
  have hAMX : ∠ A M X = ∠ B M K :=
    angle_eq_angle_of_angle_eq_pi_of_angle_eq_pi (p₁ := A) (p₂ := X) (p₃ := B) (p₄ := K)
      (p₅ := M) hAMB hXMK
  -- `o005`: `∠LCK = ∠BMK`
  have hu : ∠ L C K = ∠ B M K :=
    (Submission.iso_angle_conv A B C K L M N hABC hM hN hK hL hKa hLa h1 E2 E3).2
  have hAMXu : ∠ A M X = ∠ L C K := hAMX.trans hu.symm
  -- the ray `XM` is the ray `XK`, hence `∠AXM = ∠AXK`
  have hAXM : ∠ A X M = ∠ A X K :=
    angle_eq_angle_of_angle_eq_pi (p₁ := A) (p₂ := X) (p₃ := M) (p₄ := K) hXMK
  have hMXA : ∠ M X A = π - ∠ A L K := by
    rw [EuclideanGeometry.angle_comm M X A]
    rw [hAXM]
    linarith [hAXK]
  -- ## The angle sum in the triangle `AMX`
  have hsum : ∠ A M X + ∠ M X A + ∠ X A M = π :=
    angle_add_angle_add_angle_eq_pi (p₁ := A) (p₂ := M) (p₃ := X) hMA.symm
  have hXAM : ∠ X A M = ∠ A L K - ∠ L C K := by
    linarith [hsum, hAMXu, hMXA]
  -- ## The sine rule in the triangle `AXM`
  have hsin := EuclideanGeometry.sin_angle_mul_dist_eq_sin_angle_mul_dist X A M
  have hsinMXA : Real.sin (∠ M X A) = Real.sin (∠ A L K) := by
    rw [hMXA, Real.sin_pi_sub]
  rw [hXAM, hAM, hsinMXA] at hsin
  rw [mul_comm (dist M X) (Real.sin (∠ A L K)),
    mul_comm (dist A B / 2) (Real.sin (∠ A L K - ∠ L C K))]
  exact hsin.symm
