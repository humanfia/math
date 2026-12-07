import Mathlib
import ChallengeDeps
import Submission.Obl.iso_angle_conv
open EuclideanGeometry
open scoped EuclideanGeometry
open Real
set_option linter.unusedVariables false

/-!
# `Submission.dagger_ratio`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.dagger_ratio`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/dagger_ratio/`
belong to this obligation.
-/

theorem Submission.dagger_ratio : ∀ (A B C K L O M N : Plane), ¬ Collinear ℝ ({A, B, C} : Set Plane) → M = midpoint ℝ A B → N = midpoint ℝ A C → InsideTriangle B M C K → InsideTriangle B N C L → InsideAngle L B A K → InsideAngle A C K L → EuclideanGeometry.angle K B A = EuclideanGeometry.angle A C L → IsCircumcentre A K L O → dist A B ≠ dist A C → 2 * dist C L * Real.sin (EuclideanGeometry.angle A B L) = dist A C * Real.sin (EuclideanGeometry.angle K B L) → 2 * dist B K * Real.sin (EuclideanGeometry.angle A C K) = dist A B * Real.sin (EuclideanGeometry.angle L C K) → 2 * Real.sin (EuclideanGeometry.angle B A C) * Real.sin (EuclideanGeometry.angle A C B - EuclideanGeometry.angle K B A - EuclideanGeometry.angle L C K) * Real.sin (EuclideanGeometry.angle K B A + EuclideanGeometry.angle L C K) = Real.sin (EuclideanGeometry.angle A C B) * Real.sin (EuclideanGeometry.angle L C K) * Real.sin (EuclideanGeometry.angle B A C + 2 * EuclideanGeometry.angle K B A + EuclideanGeometry.angle L C K) ∧ 2 * Real.sin (EuclideanGeometry.angle B A C) * Real.sin (EuclideanGeometry.angle A B C - EuclideanGeometry.angle A C L - EuclideanGeometry.angle K B L) * Real.sin (EuclideanGeometry.angle A C L + EuclideanGeometry.angle K B L) = Real.sin (EuclideanGeometry.angle A B C) * Real.sin (EuclideanGeometry.angle K B L) * Real.sin (EuclideanGeometry.angle B A C + 2 * EuclideanGeometry.angle A C L + EuclideanGeometry.angle K B L) → (Real.cos (EuclideanGeometry.angle B A K) * Real.sin (EuclideanGeometry.angle K B A) * Real.sin (EuclideanGeometry.angle L C K) = Real.sin (EuclideanGeometry.angle B A K) * Real.cos (EuclideanGeometry.angle K B A) * Real.sin (EuclideanGeometry.angle L C K) + 2 * Real.sin (EuclideanGeometry.angle B A K) * Real.sin (EuclideanGeometry.angle K B A) * Real.cos (EuclideanGeometry.angle L C K)) ∧ (Real.cos (EuclideanGeometry.angle C A L) * Real.sin (EuclideanGeometry.angle A C L) * Real.sin (EuclideanGeometry.angle K B L) = Real.sin (EuclideanGeometry.angle C A L) * Real.cos (EuclideanGeometry.angle A C L) * Real.sin (EuclideanGeometry.angle K B L) + 2 * Real.sin (EuclideanGeometry.angle C A L) * Real.sin (EuclideanGeometry.angle A C L) * Real.cos (EuclideanGeometry.angle K B L)) → Real.cos (EuclideanGeometry.angle A L K) * Real.sin (EuclideanGeometry.angle K B A) * Real.sin (EuclideanGeometry.angle A C B - EuclideanGeometry.angle K B A - EuclideanGeometry.angle B A K) = Real.sin (EuclideanGeometry.angle A L K) * Real.sin (EuclideanGeometry.angle B A K) * Real.cos (EuclideanGeometry.angle A C B) → Real.cos (EuclideanGeometry.angle A K L) * Real.sin (EuclideanGeometry.angle A C L) * Real.sin (EuclideanGeometry.angle A B C - EuclideanGeometry.angle A C L - EuclideanGeometry.angle C A L) = Real.sin (EuclideanGeometry.angle A K L) * Real.sin (EuclideanGeometry.angle C A L) * Real.cos (EuclideanGeometry.angle A B C) → Real.sin (EuclideanGeometry.angle A L K)*Real.sin (EuclideanGeometry.angle A B C)*Real.sin (EuclideanGeometry.angle K B A+EuclideanGeometry.angle B A K) = Real.sin (EuclideanGeometry.angle A K L)*Real.sin (EuclideanGeometry.angle A C B)*Real.sin (EuclideanGeometry.angle A C L+EuclideanGeometry.angle C A L) := by
  intro A B C K L O M N hABC hM hN hKtri hLtri hKa hLa h1 hO hne hE2 hE3 hKQ hCot hLam hChi
  -- Normalise `∠KBA` to `∠ACL` in the target.
  rw [h1]
  -- ## Non-degeneracy of the configuration
  obtain ⟨hAB, hAC, _hBC⟩ := Submission.Obl.iso_angle_conv.ne_of_not_collinear_abc hABC
  obtain ⟨ka, kb, kc, _hka, _hkb, hkc, hksum, hKrepr⟩ :=
    Submission.Obl.iso_angle_conv.insideTriangle_of_inside_midpoint (M := M) (K := K) hM hKtri
  have hABK : ¬ Collinear ℝ ({A, B, K} : Set Plane) :=
    Submission.Obl.iso_angle_conv.not_collinear_of_affine_comb hABC hksum hkc.ne' hKrepr
  obtain ⟨_, hAKne, hBKne⟩ := Submission.Obl.iso_angle_conv.ne_of_not_collinear_abc hABK
  obtain ⟨la, lb, lc, _hla, hlb, _hlc, hlsume, hLrepr⟩ :=
    Submission.Obl.iso_angle_conv.insideTriangle_of_inside_midpoint_right (N := N) (L := L) hN hLtri
  have hACB : ¬ Collinear ℝ ({A, C, B} : Set Plane) :=
    Submission.Obl.iso_angle_conv.not_collinear_swap hABC
  have hLrepr' : L = la • A + lc • C + lb • B := by rw [hLrepr]; module
  have hlsume' : la + lc + lb = 1 := by linarith
  have hACL : ¬ Collinear ℝ ({A, C, L} : Set Plane) :=
    Submission.Obl.iso_angle_conv.not_collinear_of_affine_comb hACB hlsume' hlb.ne' hLrepr'
  obtain ⟨_, hALne, hCLne⟩ := Submission.Obl.iso_angle_conv.ne_of_not_collinear_abc hACL
  have hAB0 : dist A B ≠ 0 := dist_ne_zero.mpr hAB
  have hAK0 : dist A K ≠ 0 := dist_ne_zero.mpr hAKne
  have hAL0 : dist A L ≠ 0 := dist_ne_zero.mpr hALne
  -- ## The four sine rules
  -- Law of sines in `ABC`.
  have hSineABC : dist A C * Real.sin (∠ A C B) = dist A B * Real.sin (∠ A B C) := by
    have h := law_sin (p₁ := B) (p₂ := C) (p₃ := A)
    rw [show (∠ B C A) = ∠ A C B from angle_comm B C A, dist_comm C A] at h
    linarith [h]
  -- Law of sines in `ABK`, with the angle at `K` replaced by `x + a₁`.
  have hSineABK_raw : dist A K * Real.sin (∠ K B A + ∠ B A K) = dist A B * Real.sin (∠ K B A) := by
    have hS5 : dist B K * Real.sin (∠ K B A + ∠ B A K) = dist A B * Real.sin (∠ B A K) := by
      have hsumABK : ∠ A B K + ∠ B K A + ∠ K A B = π :=
        angle_add_angle_add_angle_eq_pi (p₁ := A) (p₂ := B) (p₃ := K) hAB.symm
      have hBKA : (∠ B K A) = π - ∠ K B A - ∠ B A K := by
        rw [show (∠ A B K) = ∠ K B A from angle_comm A B K,
            show (∠ K A B) = ∠ B A K from angle_comm K A B] at hsumABK
        linarith [hsumABK]
      have hsinBKA : Real.sin (∠ B K A) = Real.sin (∠ K B A + ∠ B A K) := by
        rw [hBKA, show π - ∠ K B A - ∠ B A K = π - (∠ K B A + ∠ B A K) by ring,
            Real.sin_pi_sub]
      have h := law_sin (p₁ := K) (p₂ := A) (p₃ := B)
      rw [show (∠ K A B) = ∠ B A K from angle_comm K A B, hsinBKA] at h
      linarith [h]
    have hi1 : dist B K * Real.sin (∠ K B A) = dist A K * Real.sin (∠ B A K) := by
      have h := law_sin (p₁ := A) (p₂ := B) (p₃ := K)
      rw [show (∠ A B K) = ∠ K B A from angle_comm A B K,
          show (∠ K A B) = ∠ B A K from angle_comm K A B, dist_comm K A] at h
      linarith [h]
    have hBK : dist B K ≠ 0 := dist_ne_zero.mpr hBKne
    have hmul : dist B K * (dist A K * Real.sin (∠ K B A + ∠ B A K) - dist A B * Real.sin (∠ K B A)) = 0 := by
      linear_combination dist A K * hS5 - dist A B * hi1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hBK)
  have hSineABK : dist A K * Real.sin (∠ A C L + ∠ B A K) = dist A B * Real.sin (∠ A C L) := by
    rw [← h1]
    exact hSineABK_raw
  -- Law of sines in `ACL`, with the angle at `L` replaced by `x + a₂`.
  have hSineACL : dist A L * Real.sin (∠ A C L + ∠ C A L) = dist A C * Real.sin (∠ A C L) := by
    have hS6 : dist C L * Real.sin (∠ A C L + ∠ C A L) = dist A C * Real.sin (∠ C A L) := by
      have hsumACL : ∠ A C L + ∠ C L A + ∠ L A C = π :=
        angle_add_angle_add_angle_eq_pi (p₁ := A) (p₂ := C) (p₃ := L) hAC.symm
      have hCLA : (∠ C L A) = π - ∠ A C L - ∠ C A L := by
        rw [show (∠ L A C) = ∠ C A L from angle_comm L A C] at hsumACL
        linarith [hsumACL]
      have hsinCLA : Real.sin (∠ C L A) = Real.sin (∠ A C L + ∠ C A L) := by
        rw [hCLA, show π - ∠ A C L - ∠ C A L = π - (∠ A C L + ∠ C A L) by ring,
            Real.sin_pi_sub]
      have h := law_sin (p₁ := L) (p₂ := A) (p₃ := C)
      rw [show (∠ L A C) = ∠ C A L from angle_comm L A C, hsinCLA] at h
      linarith [h]
    have hi2 : dist C L * Real.sin (∠ A C L) = dist A L * Real.sin (∠ C A L) := by
      have h := law_sin (p₁ := A) (p₂ := C) (p₃ := L)
      rw [show (∠ L A C) = ∠ C A L from angle_comm L A C, dist_comm L A] at h
      linarith [h]
    have hCL : dist C L ≠ 0 := dist_ne_zero.mpr hCLne
    have hmul : dist C L * (dist A L * Real.sin (∠ A C L + ∠ C A L) - dist A C * Real.sin (∠ A C L)) = 0 := by
      linear_combination dist A L * hS6 - dist A C * hi2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hCL)
  -- Law of sines in `AKL`.
  have hSineAKL : dist A L * Real.sin (∠ A L K) = dist A K * Real.sin (∠ A K L) := by
    have h := law_sin (p₁ := K) (p₂ := L) (p₃ := A)
    rw [show (∠ K L A) = ∠ A L K from angle_comm K L A, dist_comm L A] at h
    linarith [h]
  -- ## Turn the four sine rules into divisions
  have hSB : Real.sin (∠ A B C) = dist A C * Real.sin (∠ A C B) / dist A B := by
    rw [eq_div_iff hAB0, mul_comm (Real.sin (∠ A B C)) (dist A B)]
    exact hSineABC.symm
  have hS1 : Real.sin (∠ A C L + ∠ B A K) = dist A B * Real.sin (∠ A C L) / dist A K := by
    rw [eq_div_iff hAK0, mul_comm (Real.sin (∠ A C L + ∠ B A K)) (dist A K)]
    exact hSineABK
  have hS2 : Real.sin (∠ A C L + ∠ C A L) = dist A C * Real.sin (∠ A C L) / dist A L := by
    rw [eq_div_iff hAL0, mul_comm (Real.sin (∠ A C L + ∠ C A L)) (dist A L)]
    exact hSineACL
  have hSC : Real.sin (∠ A K L) = dist A L * Real.sin (∠ A L K) / dist A K := by
    rw [eq_div_iff hAK0, mul_comm (Real.sin (∠ A K L)) (dist A K)]
    exact hSineAKL.symm
  -- ## Assemble
  rw [hSB, hS1, hS2, hSC]
  field_simp [hAB0, hAK0, hAL0]
