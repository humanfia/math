-- Adapted from o004 x0003, 7199164.
import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.CircleClock
import Submission.Obl.Piccirillo__planarRamificationCount.Linear

open Set Function Filter Complex
open scoped Topology ContDiff ComplexConjugate

namespace Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass

open Piccirillo__planarRamificationCount (jac times times_apply jac_comp jac_times)

private theorem derivative_nonpos_right {f : ℝ → ℝ} {d : ℝ} (h : HasDerivAt f d 0)
    (hle : ∀ᶠ r in 𝓝[>] 0, f r ≤ f 0) : d ≤ 0 := by
  have ht := h.tendsto_slope.mono_left (nhdsWithin_mono 0 (show Ioi (0:ℝ) ⊆ {0}ᶜ from
    fun _ hr => ne_of_gt hr))
  apply le_of_tendsto ht
  filter_upwards [hle,self_mem_nhdsWithin] with r hi hr
  rw [slope_def_field,sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hi) hr.le

private theorem outward_image {p : ℂ → ℂ} {z n : ℂ}
    (hp : DifferentiableAt ℝ p z) (hu : ‖p z‖ = 1)
    (inside : ∀ᶠ r in 𝓝[>] (0:ℝ), ‖p (z - r • n)‖ ≤ 1) :
    0 ≤ (fderiv ℝ p z n * conj (p z)).re := by
  let X (r : ℝ) := z - r • n
  have x0 : X 0 = z := by simp [X]
  have dx : HasDerivAt X (-n) 0 := by
    have d := ((hasDerivAt_id (0:ℝ)).smul_const n).const_sub z
    rw [one_smul] at d
    exact d
  have dp := (x0 ▸ hp.hasFDerivAt : HasFDerivAt p (fderiv ℝ p z) (X 0)).comp_hasDerivAt 0 dx
  have hle : ∀ᶠ r in 𝓝[>] (0:ℝ), ‖p (X r)‖^2 ≤ ‖p (X 0)‖^2 := by
    filter_upwards [inside] with r hr
    rw [x0,hu]
    exact pow_le_pow_left₀ (norm_nonneg _) hr 2
  have le := derivative_nonpos_right dp.norm_sq hle
  rw [Function.comp_apply,x0,map_neg,inner_neg_right,real_inner_eq_re_inner ℂ,RCLike.inner_apply] at le
  change 2 * -(fderiv ℝ p z n * conj (p z)).re ≤ 0 at le
  linarith

/-- An orientation-preserving local coordinate sends the induced tangent of a
smooth boundary to the positive unit-circle direction whenever the interior
lies on the disk side. -/
theorem angular_pos_of_outward {p : ℂ → ℂ} {γ : ℝ → ℂ} {t τ : ℝ} {n : ℂ}
    (hp : DifferentiableAt ℝ p (γ t)) (hj : 0 < jac (fderiv ℝ p (γ t)))
    (hn : n ≠ 0) (hτ : 0 < τ) (hg : HasDerivAt γ (τ • (n * I)) t)
    (hu : ∀ r, ‖p (γ r)‖ = 1) (hi : ∀ᶠ r in 𝓝[>] (0:ℝ), ‖p (γ t - r • n)‖ ≤ 1) :
    0 < angular (p (γ t)) (deriv (p ∘ γ) t) := by
  let A := fderiv ℝ p (γ t)
  let w := p (γ t)
  have dw := hp.hasFDerivAt.comp_hasDerivAt t hg
  have tangent := (unit_tangent dw hu).1
  have re₀ : (conj w * A (n*I)).re = 0 := by
    change (A (τ • (n*I)) * conj w).re = 0 at tangent
    have re_mul (y : ℂ) : ((τ:ℂ)*y).re = τ*y.re := by simp [Complex.mul_re]
    rw [map_smul, real_smul, mul_assoc, re_mul] at tangent
    rw [mul_comm]
    exact (mul_eq_zero.mp tangent).resolve_left hτ.ne'
  have radial : 0 ≤ (conj w * A n).re := by
    rw [mul_comm]
    exact outward_image hp (hu t) hi
  have hw : w ≠ 0 := by
    intro he
    have h := hu t
    change ‖w‖ = 1 at h
    simp [he] at h
  have det : 0 < jac ((times (conj w)).comp (A.comp (times n))) := by
    rw [jac_comp,jac_comp,jac_times,jac_times]
    have hcw : conj w ≠ 0 := by simpa using hw
    exact mul_pos (normSq_pos.mpr hcw)
      (mul_pos hj (normSq_pos.mpr hn))
  simp only [jac, ContinuousLinearMap.comp_apply, times_apply,mul_one,re₀,zero_mul,sub_zero] at det
  have ang : 0 < (conj w * A (n*I)).im := pos_of_mul_pos_right det radial
  have im_mul (y : ℂ) : ((τ:ℂ)*y).im = τ*y.im := by simp [Complex.mul_im]
  rw [dw.deriv,map_smul,angular,real_smul,mul_assoc,im_mul]
  exact mul_pos hτ (by rwa [mul_comm] at ang)

end Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass
