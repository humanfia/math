/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/AnalyticBasic.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/AnalyticBasic.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o103, branch x0379, commit 0d4e209c639bc053dd5d9470399f9563b10056cf.
Source: Submission/Obl/br3_critical_aspect_plane_certificate/Basic.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.AnalyticDefs

/-!
# Elementary facts for the analytic assembly of o103

Written by session x0379 (Mathlib only): rate sums under a clock setting,
facts on the sorted clocks, the vanishing mean of a derivative of a compactly
supported `C¹` test function, the Lipschitz bound of the plane map, and the
bound of a test integral by the mass of its support.
-/

namespace Submission.Obl.br3_selected_profile_affine_block_laws.AnalyticCertificate

open MeasureTheory Filter Topology

namespace ClockSetting

variable {m : ℝ} (σ : ClockSetting m)

theorem sum_certRate (A : Fin σ.n → ℝ) : ∑ j, σ.certRate A j = ∑ k, A k := by
  classical
  unfold ClockSetting.certRate
  rw [← Finset.sum_fiberwise Finset.univ σ.ι (fun j => σ.ω j * A (σ.ι j))]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : ∀ j ∈ Finset.univ.filter (fun j => σ.ι j = k), σ.ω j * A (σ.ι j) = σ.ω j * A k := by
    intro j hj
    rw [(Finset.mem_filter.mp hj).2]
  rw [Finset.sum_congr rfl h, ← Finset.sum_mul, σ.weight_sum k, one_mul]

theorem sum_clock_certRate (A : Fin σ.n → ℝ) :
    ∑ j, certClock m j * σ.certRate A j = ∑ k, σ.c k * A k := by
  have h : ∀ j, certClock m j * σ.certRate A j = σ.certRate (fun k => σ.c k * A k) j := by
    intro j
    unfold ClockSetting.certRate
    rw [← σ.clock j]
    ring
  simp_rw [h]
  exact σ.sum_certRate _

theorem clock_first : σ.c (σ.ι 0) = 0 := by
  rw [σ.clock 0]; simp [certClock]

theorem clock_last : σ.c (σ.ι 3) = 1 + m := by
  rw [σ.clock 3]; simp [certClock]

theorem first_eq : σ.ι 0 = ⟨0, by have := σ.two_le; omega⟩ := Fin.ext σ.first

theorem clock_pos {k : Fin σ.n} (hk : (k : ℕ) ≠ 0) : 0 < σ.c k := by
  rw [← σ.clock_first]
  apply σ.mono
  rw [Fin.lt_def, σ.first]
  omega

theorem clock_nonneg (k : Fin σ.n) : 0 ≤ σ.c k := by
  by_cases hk : (k : ℕ) = 0
  · have : k = σ.ι 0 := Fin.ext (by rw [hk, σ.first])
    rw [this, σ.clock_first]
  · exact (σ.clock_pos hk).le

theorem clock_le_last (k : Fin σ.n) : σ.c k ≤ 1 + m := by
  rw [← σ.clock_last]
  apply σ.mono.monotone
  rw [Fin.le_def, σ.last]
  have := k.isLt
  omega

theorem plane_apply_castSucc (q : ℝ × ℝ) (j : Fin σ.n) :
    σ.plane q j.castSucc = q.1 + σ.c j * q.2 := by
  simp [ClockSetting.plane]

theorem plane_apply_last (q : ℝ × ℝ) : σ.plane q (Fin.last σ.n) = q.2 := by
  simp [ClockSetting.plane]

theorem plane_mem_domain {q : ℝ × ℝ} (hq : q ∈ strip) : σ.plane q ∈ σ.domain := by
  refine ⟨fun j k _ => ?_, ?_⟩
  · rw [σ.plane_apply_castSucc, σ.plane_apply_castSucc, σ.plane_apply_last]
    nlinarith
  · rw [σ.plane_apply_last]; exact hq

/-- The plane map is Lipschitz. -/
theorem lipschitz_plane : LipschitzWith (1 + ∑ j, ‖σ.c j‖₊) σ.plane := by
  refine LipschitzWith.of_dist_le_mul fun q q' => ?_
  have hK : (0 : ℝ) ≤ ((1 + ∑ j, ‖σ.c j‖₊ : NNReal) : ℝ) := NNReal.coe_nonneg _
  have h1 : dist q.1 q'.1 ≤ dist q q' := by rw [Prod.dist_eq]; exact le_max_left _ _
  have h2 : dist q.2 q'.2 ≤ dist q q' := by rw [Prod.dist_eq]; exact le_max_right _ _
  have hd : 0 ≤ dist q q' := dist_nonneg
  rw [dist_pi_le_iff (mul_nonneg hK hd)]
  intro j
  have hsum : ∀ k, ‖σ.c k‖ ≤ ∑ j, ‖σ.c j‖ := fun k =>
    Finset.single_le_sum (f := fun j => ‖σ.c j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ k)
  have hS : (0 : ℝ) ≤ ∑ j, ‖σ.c j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  push_cast
  refine Fin.lastCases ?_ (fun k => ?_) j
  · rw [σ.plane_apply_last, σ.plane_apply_last]
    nlinarith
  · rw [σ.plane_apply_castSucc, σ.plane_apply_castSucc, Real.dist_eq]
    have e : q.1 + σ.c k * q.2 - (q'.1 + σ.c k * q'.2) =
        (q.1 - q'.1) + σ.c k * (q.2 - q'.2) := by ring
    rw [e]
    have ha : |q.1 - q'.1| ≤ dist q q' := by rw [← Real.dist_eq]; exact h1
    have hb : |q.2 - q'.2| ≤ dist q q' := by rw [← Real.dist_eq]; exact h2
    have hc : |σ.c k| ≤ ∑ j, ‖σ.c j‖ := by simpa [Real.norm_eq_abs] using hsum k
    calc |(q.1 - q'.1) + σ.c k * (q.2 - q'.2)|
        ≤ |q.1 - q'.1| + |σ.c k| * |q.2 - q'.2| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ dist q q' + (∑ j, ‖σ.c j‖) * dist q q' := by
          gcongr
      _ = (1 + ∑ j, ‖σ.c j‖) * dist q q' := by ring

end ClockSetting

/-- The integral of a directional derivative of a compactly supported `C¹`
function vanishes. -/
theorem integral_fderiv_eq_zero {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (v : ℝ × ℝ) : ∫ q, fderiv ℝ φ q v = 0 := by
  have hcont : Continuous fun q => fderiv ℝ φ q v :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hsupp : HasCompactSupport fun q => fderiv ℝ φ q v :=
    (hc.fderiv (𝕜 := ℝ)).mono' (by
      intro q hq
      exact subset_tsupport _ (by
        intro h0
        apply hq
        simp [h0]))
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : ℝ × ℝ => (1 : ℝ)) (g := φ) (v := v)
    (by simp) (by simpa using hcont.integrable_of_hasCompactSupport hsupp)
    (by simpa using hφ.continuous.integrable_of_hasCompactSupport hc)
    (fun _ _ => differentiableAt_const _)
    (fun x _ => (hφ.differentiable one_ne_zero).differentiableAt)
  simpa using h

/-- A test function bounded by one and supported in `Q` integrates to at most
the mass of `Q`. -/
theorem abs_integral_le_of_tsupport {μ : Measure (ℝ × ℝ)} {Q : Set (ℝ × ℝ)}
    (hQ : μ Q < ⊤) {φ : ℝ × ℝ → ℝ} (hφ : ∀ q, |φ q| ≤ 1)
    (hsupp : tsupport φ ⊆ Q) : |∫ q, φ q ∂μ| ≤ (μ Q).toReal := by
  have h0 : ∀ q ∉ Q, φ q = 0 := fun q hq =>
    image_eq_zero_of_notMem_tsupport (fun h => hq (hsupp h))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  have : IsFiniteMeasure (μ.restrict Q) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have h := norm_integral_le_of_norm_le_const (μ := μ.restrict Q) (f := φ) (C := 1)
    (Eventually.of_forall fun q => by simpa [Real.norm_eq_abs] using hφ q)
  rw [Real.norm_eq_abs, one_mul] at h
  refine h.trans (le_of_eq ?_)
  rw [Measure.real, Measure.restrict_apply_univ]

end Submission.Obl.br3_selected_profile_affine_block_laws.AnalyticCertificate
