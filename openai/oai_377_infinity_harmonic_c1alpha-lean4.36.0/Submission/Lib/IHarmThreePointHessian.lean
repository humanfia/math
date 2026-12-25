import Submission.Lib.IHarmThreePoint

/-!
# The three-point test Hessian

Exact Hessian on the direction with parallel endpoint velocities.
Adapted from: here:root
-/

open Filter
open scoped Topology

set_option backward.isDefEq.respectTransparency false

namespace Submission.Lib.IHarmThreePointHessian
open Submission.Lib.IHarmThreePoint

variable {G E : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Hessian in the parallel endpoint direction. The maps C,S,H can be the
midpoint, endpoint separation and displacement from the midpoint. -/
lemma hessian_threePointTest {B : E → ℝ} (C S H : G →L[ℝ] E) (z v : G) (e : E)
    (r a : ℝ) (hB : ContDiffAt ℝ 2 B (C z)) (he : ‖e‖ = 1) (hr : 0 < r)
    (hSz : S z = r • e) (hSv : S v = (2 * a) • e) :
    fderiv ℝ (fderiv ℝ (threePointTest B C S H)) z v v =
      -3 * B (C z) * a ^ 2 / (8 * Real.sqrt r) +
        4 * a * (1 - 3 * Real.sqrt r / 16) * (fderiv ℝ B (C z) (C v)) +
        flatnessRadial r * fderiv ℝ (fderiv ℝ B) (C z) (C v) (C v) +
        2 * ‖H v‖ ^ 2 / r ^ 2 - 16 * a * inner ℝ (H z) (H v) / r ^ 3 +
        24 * a ^ 2 * ‖H z‖ ^ 2 / r ^ 4 := by
  have he0 : e ≠ 0 := by intro h; simp [h] at he
  have hbase : r • e ≠ 0 := smul_ne_zero hr.ne' he0
  have hbase0 : r • e + (0 : ℝ) • ((2 * a) • e) ≠ 0 := by simpa using hbase
  have hSz0 : S z ≠ 0 := by rwa [hSz]
  let A : ℝ → ℝ := fun t =>
    B (C z + t • C v) * flatnessRadial ‖r • e + t • ((2 * a) • e)‖
  let Q : ℝ → ℝ := fun t =>
    ‖H z + t • H v‖ ^ 2 / ‖r • e + t • ((2 * a) • e)‖ ^ 2
  have hB0 : ContDiffAt ℝ 2 B (C z + (0 : ℝ) • C v) := by simpa using hB
  have hBcurve : ContDiffAt ℝ 2 (fun t : ℝ => B (C z + t • C v)) 0 :=
    hB0.comp 0 (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
  have hnorm : ContDiffAt ℝ 2 (fun t : ℝ => ‖r • e + t • ((2 * a) • e)‖) 0 :=
    (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)).norm ℝ hbase0
  have hrad0 : ContDiffAt ℝ 2 flatnessRadial ‖r • e + (0 : ℝ) • ((2 * a) • e)‖ := by
    simpa only [zero_smul, add_zero, norm_smul, he, mul_one, Real.norm_eq_abs,
      abs_of_pos hr] using contDiffAt_flatnessRadial hr
  have hradcurve : ContDiffAt ℝ 2
      (fun t : ℝ => flatnessRadial ‖r • e + t • ((2 * a) • e)‖) 0 := by
    have hcomp : ContDiffAt ℝ 2
        (flatnessRadial ∘ fun t : ℝ => ‖r • e + t • ((2 * a) • e)‖) 0 :=
      hrad0.comp 0 hnorm
    exact hcomp
  have hA : ContDiffAt ℝ 2 A 0 := hBcurve.mul hradcurve
  have hHcurve : ContDiffAt ℝ 2 (fun t : ℝ => H z + t • H v) 0 :=
    contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have hQ : ContDiffAt ℝ 2 Q 0 := (hHcurve.norm_sq (𝕜 := ℝ)).div (hnorm.pow 2)
    (pow_ne_zero 2 (norm_ne_zero_iff.2 hbase0))
  have hsum := iteratedDeriv_add hA hQ
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at hsum
  have hline : (fun t : ℝ => threePointTest B C S H (z + t • v)) = A + Q := by
    funext t
    simp only [threePointTest, map_add, map_smul, hSz, hSv, A, Q, Pi.add_apply]
  rw [← Submission.Lib.IHarmCalculus.deriv2_affine_line z v
    (threePointTest_contDiffAt C S H z hB hSz0), hline, hsum]
  have hAsec := deriv2_flatness_weight_parallel (C z) (C v) e he r a hB hr
  have hQsec := deriv2_midpoint_penalty_parallel (H z) (H v) e he r (2 * a) hr
  change deriv (deriv A) 0 = _ at hAsec
  change deriv (deriv Q) 0 = _ at hQsec
  rw [hAsec, hQsec]
  ring

lemma exists_radius_radial_dominates (D K : ℝ) (hD : 0 < D) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ r : ℝ, 0 < r → r < ρ → K - D / Real.sqrt r < 0 := by
  let M : ℝ := |K| + 1
  have hM : 0 < M := by dsimp only [M]; linarith [abs_nonneg K]
  have hDM : 0 < D / M := div_pos hD hM
  refine ⟨(D / M) ^ 2, pow_pos hDM 2, ?_⟩
  intro r hr hρ
  have hs : Real.sqrt r < D / M := (Real.sqrt_lt' hDM).2 hρ
  have hmul := (lt_div_iff₀ hM).1 hs
  have hKM : K ≤ M := by dsimp only [M]; linarith [le_abs_self K]
  have hbound := mul_le_mul_of_nonneg_right hKM (Real.sqrt_nonneg r)
  have hdiv : K < D / Real.sqrt r :=
    (lt_div_iff₀ (Real.sqrt_pos.2 hr)).2 (by nlinarith)
  linarith

end Submission.Lib.IHarmThreePointHessian
