import Submission.Lib.MonopoleVortices
namespace Submission.Obl.Weinstein__vortexDiskCompactness

open Submission.Lib.MonopoleVortices Complex Filter Set Metric
open scoped Topology ContDiff ComplexConjugate

theorem plane_components (v : ℂ) : v.re • (1 : ℂ) + v.im • I = v := by
  apply Complex.ext <;> simp [Complex.real_smul]

theorem clm_components {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℂ →L[ℝ] E) (v : ℂ) : L v = v.re • L 1 + v.im • L I := by
  conv_lhs => rw [← plane_components v]
  rw [map_add, map_smul, map_smul]

theorem curv_area (A : ℂ → ℂ →L[ℝ] ℝ) (p v w : ℂ) :
    curv A p v w = area v w * curv A p 1 I := by
  let H := fderiv ℝ A p
  change H v w - H w v = _ * (H 1 I - H I 1)
  rw [clm_components H v, clm_components H w]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [clm_components (H 1) w, clm_components (H I) w, clm_components (H 1) v, clm_components (H I) v]
  simp only [area, smul_eq_mul]; ring

noncomputable def covMap (A : ℂ → ℂ →L[ℝ] ℝ) (u : ℂ → ℂ) (p : ℂ) : ℂ →L[ℝ] ℂ :=
  fderiv ℝ u p + (A p).smulRight (I * u p)

theorem covMap_apply (A : ℂ → ℂ →L[ℝ] ℝ) (u : ℂ → ℂ) (p v : ℂ) :
    covMap A u p v = cov A u p v := by simp [covMap, cov, Complex.real_smul]; ring

theorem rotating_cr (D : ℂ →L[ℝ] ℂ) (v : ℂ) :
    D v + I * D (v * I) = conj v * (D 1 + I * D I) := by
  rw [clm_components D v, clm_components D (v*I)]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, Complex.real_smul] <;> ring

theorem area_quarter_turn (v : ℂ) : area v (v*I) = ‖v‖^2 := by
  rw [Complex.sq_norm]
  simp [area, Complex.normSq_apply, Complex.mul_im, Complex.mul_re]

/-- Unit radial and positive unit angular vectors in the rescaled coordinate plane. -/
noncomputable def ray := circleMap 0 1
noncomputable def turn (t : ℝ) : ℂ := ray t * I
noncomputable def polarPoint (r t : ℝ) : ℂ := r • ray t

theorem ray_deriv (t : ℝ) : HasDerivAt ray (turn t) t := hasDerivAt_circleMap ..
theorem ray_cont : Continuous ray := continuous_iff_continuousAt.2 fun t ↦ (ray_deriv t).continuousAt
theorem turn_cont : Continuous turn := ray_cont.mul continuous_const
theorem ray_norm (t : ℝ) : ‖ray t‖ = 1 := by simp [ray]
theorem polar_norm {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : ‖polarPoint r t‖ = r := by
  simp [polarPoint, ray_norm, abs_of_nonneg hr]
theorem polar_cont : Continuous polarPoint.uncurry := continuous_fst.smul (ray_cont.comp continuous_snd)
theorem polar_angular (r t : ℝ) : HasDerivAt (polarPoint r) (r • turn t) t :=
  (ray_deriv t).const_smul r
theorem polar_radial (r t : ℝ) : HasDerivAt (polarPoint · t) (ray t) r := by
  simpa [polarPoint] using (hasDerivAt_id r).smul_const (ray t)
theorem polar_periodic (r : ℝ) : Function.Periodic (polarPoint r) (2*Real.pi) :=
  fun t ↦ congrArg (r • ·) (periodic_circleMap 0 1 t)
theorem polar_mem {a b R : ℝ} (ha : 0 ≤ a) (hb : b < R) (r : ℝ) (hr : r ∈ Icc a b) (t : ℝ) :
    polarPoint r t ∈ ball 0 R := by rw [mem_ball_zero_iff, polar_norm (ha.trans hr.1)]; exact hr.2.trans_lt hb

end Submission.Obl.Weinstein__vortexDiskCompactness
