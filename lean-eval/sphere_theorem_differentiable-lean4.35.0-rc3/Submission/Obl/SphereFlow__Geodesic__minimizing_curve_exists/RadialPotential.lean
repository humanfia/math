import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.LocalInverse

open Set Filter
open scoped ContDiff Topology

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The forward derivative and inverse derivative multiply to the identity inside a smooth
inverse-function chart. -/
theorem derivative_comp_inverse
    (e : OpenPartialHomeomorph E E) (he : ContDiff ℝ ∞ e)
    (hi : ContDiffOn ℝ ∞ e.symm e.target) {z : E} (hz : z ∈ e.target) :
    (fderiv ℝ e (e.symm z)).comp (fderiv ℝ e.symm z) = ContinuousLinearMap.id ℝ E := by
  have hf := ((he.differentiable (by simp)) (e.symm z)).hasFDerivAt
  have hg := ((hi.contDiffAt (e.open_target.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have hc := hf.comp z hg
  have hid : (e ∘ e.symm) =ᶠ[𝓝 z] id := e.eventually_right_inverse hz
  exact (hc.congr_of_eventuallyEq hid.symm).unique (hasFDerivAt_id z)

/-- A quadratic radius pulled through a smooth inverse chart is smooth. -/
theorem quadratic_radius_contDiffOn (B : E →L[ℝ] E →L[ℝ] ℝ)
    (e : OpenPartialHomeomorph E E) (hi : ContDiffOn ℝ ∞ e.symm e.target) :
    ContDiffOn ℝ ∞ (fun z => B (e.symm z) (e.symm z)) e.target :=
  (B.contDiff.comp_contDiffOn hi).clm_apply hi

/-- Gauss' lemma identifies the derivative of the squared radial coordinate with twice
pairing against the terminal geodesic velocity. -/
theorem quadratic_radius_hasFDerivAt
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : ∀ u v, B u v = B v u)
    (g : E → E →L[ℝ] E →L[ℝ] ℝ) (V : E → E)
    (e : OpenPartialHomeomorph E E) (he : ContDiff ℝ ∞ e)
    (hi : ContDiffOn ℝ ∞ e.symm e.target)
    (hgauss : ∀ v ∈ e.source, ∀ w, g (e v) (V v) (fderiv ℝ e v w) = B v w)
    {z : E} (hz : z ∈ e.target) :
    HasFDerivAt (fun y => B (e.symm y) (e.symm y)) ((2 : ℝ) • g z (V (e.symm z))) z := by
  have hlog := ((hi.contDiffAt (e.open_target.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have hBcomp : HasFDerivAt (fun y => B (e.symm y))
      (B.comp (fderiv ℝ e.symm z)) z :=
    HasFDerivAt.comp (g := B) (f := e.symm) z B.hasFDerivAt hlog
  have hquad := hBcomp.clm_apply hlog
  apply hquad.congr_fderiv
  apply ContinuousLinearMap.ext
  intro w
  have hchain := congrArg (fun L : E →L[ℝ] E => L w) (derivative_comp_inverse e he hi hz)
  change fderiv ℝ e (e.symm z) (fderiv ℝ e.symm z w) = w at hchain
  have hg := hgauss (e.symm z) (e.map_target hz) (fderiv ℝ e.symm z w)
  rw [e.right_inv hz, hchain] at hg
  change B (e.symm z) (fderiv ℝ e.symm z w) + B (fderiv ℝ e.symm z w) (e.symm z) =
    2 * g z (V (e.symm z)) w
  rw [hB (fderiv ℝ e.symm z w) (e.symm z), ← hg]
  ring

end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
