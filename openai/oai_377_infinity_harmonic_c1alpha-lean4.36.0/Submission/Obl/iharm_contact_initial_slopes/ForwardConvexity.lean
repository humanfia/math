import Submission.Obl.iharm_contact_initial_slopes.EnvelopeAnalysis
import Submission.Obl.iharm_contact_initial_slopes.Convexity
import Submission.Obl.iharm_contact_initial_slopes.ParabolicTest

open Set Filter
open scoped Topology

namespace Submission.Obl.iharm_contact_initial_slopes

open Submission.Seed.IHarm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

noncomputable def zeroForward (f : E × ℝ → ℝ) (z : E × ℝ) (r : ℝ) : ℝ :=
  if r = 0 then f z else Penv r f z

theorem zeroForward_continuousOn {f : E × ℝ → ℝ} {a : ℝ}
    (hf : SubquadGrowth f (Ioi a)) (hc : ContinuousOn f {z : E × ℝ | a < z.2})
    (z : E × ℝ) (hz : a < z.2) : ContinuousOn (zeroForward f z) (Ici 0) := by
  intro r hr
  change 0 ≤ r at hr
  rcases hr.eq_or_lt with rfl | hr
  · apply continuousWithinAt_Ioi_iff_Ici.mp
    change Tendsto (zeroForward f z) (𝓝[>] 0) (𝓝 (zeroForward f z 0))
    simp only [zeroForward, eq_self, ite_true]
    apply (Penv_tendsto_zero hf hc z hz).congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    change 0 < r at hr
    simp [zeroForward, hr.ne']
  · have hP : ContinuousAt (fun s : ℝ => Penv s f z) r :=
      (Penv_continuousAt_pos hf hc isOpen_Ioi hr z (by change a < z.2 + r; linarith)).comp
        (f := fun s : ℝ => (s, z)) (by fun_prop)
    apply (hP.congr_of_eventuallyEq ?_).continuousWithinAt
    filter_upwards [Ioi_mem_nhds hr] with s hs
    change 0 < s at hs
    simp only [zeroForward, if_neg (ne_of_gt hs)]

set_option maxHeartbeats 800000 in
/-- Lemma 4.3 on a positive time halfspace: the forward envelope, continuously
extended at length zero, is convex in its length. -/
theorem zeroForward_convexOn {f : E × ℝ → ℝ} {a : ℝ}
    (hsub : IsDirSubsolution stDir {z : E × ℝ | a < z.2} f)
    (hc : ContinuousOn f {z : E × ℝ | a < z.2}) (hf : SubquadGrowth f (Ioi a))
    (z : E × ℝ) (hz : a < z.2) : ConvexOn ℝ (Ici 0) (zeroForward f z) := by
  apply convexOn_of_upper_tests (convex_Ici 0) (zeroForward_continuousOn hf hc z hz)
  intro r hr ψ hψ htouch hupper
  have hrpos : 0 < r := by simpa only [interior_Ici, mem_Ioi] using hr
  obtain ⟨y, hy⟩ := Penv_attained hf hc hrpos z (by change a < z.2 + r; linarith)
  have hψ' : ContDiffAt ℝ 2 ψ ((z.2 + r) - z.2) := by simpa using hψ
  have hdiff : (z.2 + r) - z.2 ≠ 0 := by simpa using hrpos.ne'
  have hφ := parabolicTest_contDiffAt (x := z.1) (t := z.2) (z := (y, z.2 + r)) hdiff hψ'
  have htouch' : parabolicTest ψ z.1 z.2 (y, z.2 + r) = f (y, z.2 + r) := by
    have hψval : ψ r = Penv r f z := by
      simpa only [zeroForward, if_neg hrpos.ne'] using htouch
    dsimp [parabolicTest]
    rw [add_sub_cancel_left]
    linarith
  have hlen : Tendsto (fun w : E × ℝ => w.2 - z.2)
      (𝓝 (y, z.2 + r)) (𝓝 r) := by
    simpa only [add_sub_cancel_left] using
      (show Continuous (fun w : E × ℝ => w.2 - z.2) by fun_prop).tendsto (y, z.2 + r)
  have hupper' : ∀ᶠ w in 𝓝 (y, z.2 + r), f w ≤ parabolicTest ψ z.1 z.2 w := by
    filter_upwards [hlen.eventually hupper, hlen.eventually (Ioi_mem_nhds hrpos)] with w hw hpos
    change 0 < w.2 - z.2 at hpos
    have hh := le_Penv hf hpos z (by change a < z.2 + (w.2 - z.2); linarith) w.1
    rw [show z.2 + (w.2 - z.2) = w.2 by ring] at hh
    simp only [zeroForward, if_neg hpos.ne'] at hw
    dsimp [parabolicTest]
    change f (w.1, w.2) - ‖w.1 - z.1‖ ^ 2 / (2 * (w.2 - z.2)) ≤
      Penv (w.2 - z.2) f z at hh
    rw [← Prod.eta w] at hh
    linarith
  have hineq := hsub (y, z.2 + r) (by dsimp; linarith) _ hφ htouch' hupper'
  have hd : stDir (fderiv ℝ (parabolicTest ψ z.1 z.2) (y, z.2 + r)) =
      (((z.2 + r) - z.2)⁻¹ • (y - z.1), 1) := by
    rw [stDir, parabolicTest_horizontal_deriv (ψ := ψ) (x := z.1) (t := z.2)
      (z := (y, z.2 + r)) hdiff hψ']
    exact congrArg (fun q : E => (q, (1 : ℝ)))
      ((InnerProductSpace.toDual ℝ E).symm_apply_apply _)
  rw [hd, parabolicTest_hessian (ψ := ψ) (x := z.1) (t := z.2)
    (z := (y, z.2 + r)) hdiff hψ'] at hineq
  simpa using hineq

theorem forwardSlopeMono : ForwardSlopeMono E := by
  intro f a hsub hc hf z hz r R hr hrR
  have hconv := zeroForward_convexOn hsub hc hf z hz
  have hR : 0 < R := hr.trans_le hrR
  rcases hrR.eq_or_lt with rfl | hrR
  · exact le_rfl
  have hchord := hconv.2 (show (0 : ℝ) ∈ Ici 0 by simp)
    (show R ∈ Ici 0 from hR.le) (show 0 ≤ 1 - r / R by rw [sub_nonneg, div_le_one hR]; linarith)
    (show 0 ≤ r / R by positivity) (by ring)
  have harg : (1 - r / R) • (0 : ℝ) + (r / R) • R = r := by
    simp [smul_eq_mul, hR.ne']
  rw [harg] at hchord
  simp [zeroForward, hr.ne', hR.ne', smul_eq_mul] at hchord
  rw [div_le_div_iff₀ hr hR]
  have hm := mul_le_mul_of_nonneg_right hchord hR.le
  field_simp at hm
  nlinarith

end Submission.Obl.iharm_contact_initial_slopes
