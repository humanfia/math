import Mathlib
import ChallengeDeps
import Submission.Obl.sine_rule_L
import Submission.Obl.iso_angle_conv
import Submission.Obl.chi_cot_angle
set_option linter.unusedVariables false

/-!
# `Submission.lensN_sine_L`

Sine rule in the triangle `L N C`: `N` is the midpoint of `A C`, so the ray
`C N` is the ray `C A` and `∠ L C N = ∠ A C L`; by hypothesis
`∠ L N C = ∠ K B L`; and the angles of `L N C` sum to `π`, so
`∠ C L N = π - (∠ A C L + ∠ K B L)`.  The law of sines in `L N C`,
together with `C N = A C / 2`, therefore gives
`NL · sin(∠ A C L + ∠ K B L) = (A C / 2) · sin ∠ A C L`.
The sine is nonzero because `L` lies strictly inside the triangle `B N C`,
so `C, L, N` are not collinear and `∠ C L N ∈ (0, π)`.
-/

open EuclideanGeometry
open scoped EuclideanGeometry

theorem Submission.lensN_sine_L : ∀ (A B C K L O M N : Plane), ¬ Collinear ℝ ({A, B, C} : Set Plane) → M = midpoint ℝ A B → N = midpoint ℝ A C → InsideTriangle B M C K → InsideTriangle B N C L → InsideAngle L B A K → InsideAngle A C K L → EuclideanGeometry.angle K B A = EuclideanGeometry.angle A C L → IsCircumcentre A K L O → dist A B ≠ dist A C → 2 * dist C L * Real.sin (EuclideanGeometry.angle A B L) = dist A C * Real.sin (EuclideanGeometry.angle K B L) → 2 * dist B K * Real.sin (EuclideanGeometry.angle A C K) = dist A B * Real.sin (EuclideanGeometry.angle L C K) → EuclideanGeometry.angle K B L = EuclideanGeometry.angle L N C → dist N L * Real.sin (EuclideanGeometry.angle A C L + EuclideanGeometry.angle K B L) = dist A C / 2 * Real.sin (EuclideanGeometry.angle A C L) ∧ Real.sin (EuclideanGeometry.angle A C L + EuclideanGeometry.angle K B L) ≠ 0 := by
  intro A B C K L O M N hABC hM hN hK hL hKa hLa h1 hO hne E2 E3 h2
  -- `A B C` is a nondegenerate triangle, in particular `A ≠ C`.
  obtain ⟨hAB, hAC, hBC⟩ := Submission.Obl.iso_angle_conv.ne_of_not_collinear_abc hABC
  -- `N` is the midpoint of `AC`, so `N ≠ C`.
  have hCN : C ≠ N := by
    rw [hN]
    intro h
    exact hAC ((midpoint_eq_right_iff ℝ).mp h.symm)
  -- As `N` is the midpoint of `A C`, the ray `C N` is the ray `C A`,
  -- hence `∠ L C N = ∠ A C L`.
  have hLCN : ∠ L C N = ∠ A C L := by
    have hr : (0 : ℝ) < ⅟2 := by norm_num
    have hrv : (⅟2 : ℝ) • (A -ᵥ C) = N -ᵥ C := by
      rw [hN]
      exact (midpoint_vsub_right (R := ℝ) A C).symm
    have h := EuclideanGeometry.angle_smul_right_of_pos (p₁ := L) (p₂ := C) (p₃ := N) (p₄ := A) (r := ⅟2) hr hrv
    exact h.trans (EuclideanGeometry.angle_comm L C A)
  have hNCL : ∠ N C L = ∠ A C L :=
    (EuclideanGeometry.angle_comm N C L).trans hLCN
  -- Hypothesis `h2`.
  have hLNC : ∠ L N C = ∠ K B L := h2.symm
  -- The angles of the triangle `L N C` sum to `π`.
  have hsum : ∠ N C L + ∠ C L N + ∠ L N C = Real.pi :=
    EuclideanGeometry.angle_add_angle_add_angle_eq_pi (p₁ := N) (p₂ := C) L hCN
  have hCLN : ∠ C L N = Real.pi - (∠ A C L + ∠ K B L) := by
    rw [hNCL, hLNC] at hsum
    linarith
  have hsinCLN : Real.sin (∠ C L N) = Real.sin (∠ A C L + ∠ K B L) := by
    rw [hCLN, Real.sin_pi_sub]
  -- The law of sines in the triangle `L N C`, written at the vertices `C` and `N`.
  have hsine : Real.sin (∠ A C L) * dist C N = Real.sin (∠ A C L + ∠ K B L) * dist N L := by
    have hs := EuclideanGeometry.sin_angle_mul_dist_eq_sin_angle_mul_dist L C N
    have hNLC : ∠ N L C = ∠ C L N := EuclideanGeometry.angle_comm N L C
    rw [hLCN, hNLC, hsinCLN] at hs
    exact hs
  -- `dist C N = dist A C / 2`.
  have hNC : dist C N = dist A C / 2 := by
    rw [hN, dist_right_midpoint, Real.norm_ofNat]
    ring
  -- Non-vanishing: `B, N, C` is a nondegenerate triangle and `L` is strictly inside
  -- it, so `L, C, N` are not collinear and `sin ∠ C L N > 0`.
  have hBNC : ¬ Collinear ℝ ({B, N, C} : Set Plane) := by
    have h := Submission.Obl.iso_angle_conv.not_collinear_NCB (A := A) (B := B) (C := C) (N := N) hABC hN
    rw [show ({B, N, C} : Set Plane) = {N, C, B} by
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto]
    exact h
  obtain ⟨a, b, c, ha, hb, hc, hsumabc, hP⟩ := hL
  have hncolNCL : ¬ Collinear ℝ ({N, C, L} : Set Plane) :=
    Submission.Obl.chi_cot_angle.not_collinear_snd_trd hBNC ha hb hc hsumabc hP
  have hncolCLN : ¬ Collinear ℝ ({C, L, N} : Set Plane) := by
    have hswap := Submission.Obl.chi_cot_angle.not_collinear_swap12 hncolNCL
    exact Submission.Obl.chi_cot_angle.not_collinear_swap23 hswap
  have hsinpos : 0 < Real.sin (∠ C L N) :=
    EuclideanGeometry.sin_pos_of_not_collinear hncolCLN
  constructor
  · calc dist N L * Real.sin (∠ A C L + ∠ K B L)
        = Real.sin (∠ A C L + ∠ K B L) * dist N L := mul_comm _ _
      _ = Real.sin (∠ A C L) * dist C N := hsine.symm
      _ = Real.sin (∠ A C L) * (dist A C / 2) := by rw [hNC]
      _ = dist A C / 2 * Real.sin (∠ A C L) := mul_comm _ _
  · rw [← hsinCLN]
    exact hsinpos.ne'
