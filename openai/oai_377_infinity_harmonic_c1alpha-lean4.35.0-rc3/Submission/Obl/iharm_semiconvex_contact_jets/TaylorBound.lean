import Mathlib
import Submission.Lib.IHarmQuadratic

noncomputable section
open Set Filter Asymptotics
open Submission.Lib.IHarmQuadratic
open scoped Topology

namespace Submission.Obl.iharm_semiconvex_contact_jets

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The second-order Taylor remainder is uniformly small in all directions. -/
lemma contDiffAt_quadratic_remainder {f : V → ℝ} {z : V}
    (hf : ContDiffAt ℝ 2 f z) :
    (fun y => f y - bilinearTest (f z) (fderiv ℝ f z)
      (fderiv ℝ (fderiv ℝ f) z) z y) =o[𝓝 z] (fun y => ‖y - z‖ ^ 2) := by
  let D := fderiv ℝ f z
  let H := fderiv ℝ (fderiv ℝ f) z
  have hsym : H.flip = H := by
    ext v w
    exact (hf.isSymmSndFDerivAt (by norm_num) v w).symm
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hf.eventually (by norm_num))
  let s := Metric.ball z δ
  have hs : s ∈ 𝓝 z := Metric.ball_mem_nhds z hδ
  let R := fun y => f y - bilinearTest (f z) D H z y
  let R' := fun y => fderiv ℝ f y - D - H (y - z)
  have hR : ∀ y ∈ s, HasFDerivWithinAt R (R' y) s y := by
    intro y hy
    have hfy : ContDiffAt ℝ 2 f y := hball (show dist y z < δ from hy)
    have hp := bilinearTest_hasFDerivAt (f z) D H z y
    rw [hsym] at hp
    have hd := ((hfy.differentiableAt (by norm_num)).hasFDerivAt.sub hp).hasFDerivWithinAt (s := s)
    convert hd using 1
    ext v
    simp only [R', sub_apply, add_apply, smul_apply, smul_eq_mul]
    ring
  have hfd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hR' : R' =o[𝓝[s] z] fun y => ‖y - z‖ ^ 1 := by
    simpa only [R', D, H, pow_one] using
      (hasFDerivAt_iff_isLittleO.mp hfd.hasFDerivAt).norm_right.mono nhdsWithin_le_nhds
  have h := (convex_ball z δ).isLittleO_pow_succ
    (Metric.mem_ball_self hδ) hR hR'
  rw [nhdsWithin_eq_nhds.mpr hs] at h
  simpa [R, bilinearTest_apply_center] using h

/-- A slightly enlarged Taylor polynomial bounds a C² function near its center. -/
lemma eventually_le_quadratic_test {f : V → ℝ} {z : V}
    (hf : ContDiffAt ℝ 2 f z) {G : V →L[ℝ] V →L[ℝ] ℝ}
    (hG : ∀ h : V, ‖h‖ ^ 2 ≤ G h h) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 z, f y ≤ bilinearTest (f z) (fderiv ℝ f z)
      (fderiv ℝ (fderiv ℝ f) z + (2 * ε) • G) z y := by
  filter_upwards [isLittleO_iff.mp (contDiffAt_quadratic_remainder hf) hε] with y hy
  simp only [norm_pow, Real.norm_eq_abs, sq_abs] at hy
  have hu := (abs_le.mp hy).2
  have hdom := mul_le_mul_of_nonneg_left (hG (y - z)) hε.le
  simp only [bilinearTest, add_apply, smul_apply, smul_eq_mul] at hu ⊢
  linarith

end Submission.Obl.iharm_semiconvex_contact_jets
