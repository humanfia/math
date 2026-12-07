import Mathlib
import ChallengeDeps
import Submission.Obl.lensM_ne
set_option linter.unusedVariables false

/-!
# `Submission.lensN_sine_Y`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.lensN_sine_Y`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/lensN_sine_Y/`
belong to this obligation.

The proof follows §4 of the parent's `PROOF.md`:

* `sin ∠A K L ≠ 0` is `sin_ne_zero_of_not_collinear`.
* `dist L Y = dist L N + dist N Y` makes `N` lie on the segment `L Y`; with `Y ≠ N` this
  makes `N` strictly between `L` and `Y` (using `L ≠ N`, which comes from
  `InsideTriangle B N C L` and the non-collinearity of `A B C`).
* Vertical angles at `N` (`∠A N C = π` as `N` is a midpoint, and `∠Y N L = π`) give
  `∠A N Y = ∠C N L = ∠K B L`; the collinearity of `Y`, `N`, `L` gives `∠A Y N = ∠A Y L`.
* The angle sum in `A N Y` then gives `∠N A Y = ∠A K L - ∠K B L`, and the law of sines in
  `A N Y`, together with `dist A N = dist A C / 2`, gives the identity.
* If `Y = N` then `∠A N L = π - ∠L N C` and `hchi` force `∠A K L = ∠K B L`, so both sides
  vanish.
-/

open EuclideanGeometry
open scoped EuclideanGeometry

namespace Submission.Obl.lensN_sine_Y

/-- If `N` is the midpoint of `A C` and `L` lies strictly inside the triangle `B N C`, then
`L ≠ N`.  Indeed `L` is then a strictly positive affine combination of the non-collinear
points `A`, `B`, `C`, while `N` has `B`-coefficient `0`. -/
lemma ne_midpoint_of_insideTriangle {A B C N L : Plane}
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set Plane)) (hN : N = midpoint ℝ A C)
    (hL : InsideTriangle B N C L) : L ≠ N := by
  obtain ⟨a, b, c, ha, hb, hc, hsum, hLeq⟩ :=
    Submission.Obl.lensM_ne.insideTri_midpoint_repr' hN hL
  intro hLN
  have hmid : N = (⅟2 : ℝ) • A + (0 : ℝ) • B + (⅟2 : ℝ) • C := by
    rw [hN, midpoint_eq_smul_add]
    module
  have hkey : a • A + b • B + c • C = (⅟2 : ℝ) • A + (0 : ℝ) • B + (⅟2 : ℝ) • C := by
    rw [← hLeq]
    rw [hLN]
    exact hmid
  have hs2 : (⅟2 : ℝ) + 0 + (⅟2 : ℝ) = 1 := by
    rw [invOf_eq_inv]
    norm_num
  obtain ⟨hb0, -⟩ := Submission.Obl.lensM_ne.affine_coeff_eq hABC hsum hs2 hkey
  linarith

/-- `A ≠ C` from the non-collinearity of `{A, B, C}`. -/
lemma ne_of_not_collinear {A B C : Plane}
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set Plane)) : A ≠ C := by
  rintro rfl
  exact hABC (by simpa using collinear_pair ℝ B A)

end Submission.Obl.lensN_sine_Y

theorem Submission.lensN_sine_Y : ∀ (A B C K L O M N Y : Plane), ¬ Collinear ℝ ({A, B, C} : Set Plane) → M = midpoint ℝ A B → N = midpoint ℝ A C → InsideTriangle B M C K → InsideTriangle B N C L → InsideAngle L B A K → InsideAngle A C K L → EuclideanGeometry.angle K B A = EuclideanGeometry.angle A C L → IsCircumcentre A K L O → dist A B ≠ dist A C → 2 * dist C L * Real.sin (EuclideanGeometry.angle A B L) = dist A C * Real.sin (EuclideanGeometry.angle K B L) → 2 * dist B K * Real.sin (EuclideanGeometry.angle A C K) = dist A B * Real.sin (EuclideanGeometry.angle L C K) → dist O Y = dist O A → Y ≠ L → Collinear ℝ ({N, L, Y} : Set Plane) → dist L Y = dist L N + dist N Y → EuclideanGeometry.angle K B L = EuclideanGeometry.angle L N C → ¬ Collinear ℝ ({A, K, L} : Set Plane) → EuclideanGeometry.angle A Y L = Real.pi - EuclideanGeometry.angle A K L → dist N Y * Real.sin (EuclideanGeometry.angle A K L) = dist A C / 2 * Real.sin (EuclideanGeometry.angle A K L - EuclideanGeometry.angle K B L) ∧ Real.sin (EuclideanGeometry.angle A K L) ≠ 0 := by
  intro A B C K L O M N Y hABC hM hN hK hL hKa hLa h1 hO hne E2 E3 hOY hYne hYcol hYord h2 hKL hchi
  have hAC : A ≠ C := Submission.Obl.lensN_sine_Y.ne_of_not_collinear hABC
  refine ⟨?_, EuclideanGeometry.sin_ne_zero_of_not_collinear hKL⟩
  have hNL : N ≠ L := fun h =>
    Submission.Obl.lensN_sine_Y.ne_midpoint_of_insideTriangle hABC hN hL h.symm
  have hANC : ∠ A N C = Real.pi := by
    have h := EuclideanGeometry.angle_midpoint_eq_pi A C hAC
    rwa [← hN] at h
  by_cases hYN : Y = N
  · -- Degenerate case `Y = N`.
    subst Y
    have hANL : ∠ A N L = Real.pi - ∠ L N C := by
      have h1 : ∠ L N A + ∠ L N C = Real.pi :=
        EuclideanGeometry.angle_add_angle_eq_pi_of_angle_eq_pi (p₁ := L) (p₂ := A) (p₃ := N)
          (p₄ := C) hANC
      rw [EuclideanGeometry.angle_comm L N A] at h1
      linarith
    have hxz : ∠ A K L = ∠ K B L := by linarith [hANL, hchi, h2]
    rw [hxz]
    simp
  · -- Main case `Y ≠ N`.
    have hW : Wbtw ℝ L N Y :=
      (dist_add_dist_eq_iff (a := L) (b := N) (c := Y)).mp hYord.symm
    have hYNL : ∠ Y N L = Real.pi := by
      rw [EuclideanGeometry.angle_eq_pi_iff_sbtw]
      exact ⟨hW.symm, fun h => hYN h.symm, hNL⟩
    -- Vertical angles at `N`.
    have hANY : ∠ A N Y = ∠ K B L := by
      have hvert := EuclideanGeometry.angle_eq_angle_of_angle_eq_pi_of_angle_eq_pi
        (p₁ := A) (p₂ := Y) (p₃ := C) (p₄ := L) (p₅ := N) hANC hYNL
      calc ∠ A N Y = ∠ C N L := hvert
        _ = ∠ L N C := EuclideanGeometry.angle_comm C N L
        _ = ∠ K B L := h2.symm
    -- The ray `Y N` is the ray `Y L`.
    have hAYN : ∠ A Y N = Real.pi - ∠ A K L := by
      have h := EuclideanGeometry.angle_eq_angle_of_angle_eq_pi (p₁ := A) (p₂ := Y) (p₃ := N)
        (p₄ := L) hYNL
      rw [h, hchi]
    have hAN : dist A N = dist A C / 2 := by
      rw [hN, dist_left_midpoint, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    have hANe : A ≠ N := by
      intro h
      have h0 : dist A N = 0 := by rw [h, dist_self]
      rw [hAN] at h0
      have : dist A C = 0 := by linarith
      exact hAC (dist_eq_zero.mp this)
    -- The angles of the triangle `A N Y` sum to `π`.
    have hsum3 : ∠ N A Y + ∠ A Y N + ∠ Y N A = Real.pi :=
      EuclideanGeometry.angle_add_angle_add_angle_eq_pi (p₁ := N) (p₂ := A) (p₃ := Y) hANe
    have hYNA : ∠ Y N A = ∠ K B L := by
      rw [EuclideanGeometry.angle_comm Y N A]
      exact hANY
    have hNAY : ∠ N A Y = ∠ A K L - ∠ K B L := by
      linarith [hsum3, hAYN, hYNA]
    -- The law of sines in the triangle `A N Y`.
    have hsinrule := EuclideanGeometry.sin_angle_mul_dist_eq_sin_angle_mul_dist (p₁ := A) (p₂ := Y)
      (p₃ := N)
    have hsinAYN : Real.sin (∠ A Y N) = Real.sin (∠ A K L) := by
      rw [hAYN, Real.sin_pi_sub]
    calc dist N Y * Real.sin (∠ A K L)
        = Real.sin (∠ A Y N) * dist Y N := by rw [hsinAYN, dist_comm N Y, mul_comm]
      _ = Real.sin (∠ N A Y) * dist N A := hsinrule
      _ = Real.sin (∠ A K L - ∠ K B L) * (dist A C / 2) := by rw [hNAY, dist_comm N A, hAN]
      _ = dist A C / 2 * Real.sin (∠ A K L - ∠ K B L) := mul_comm _ _
