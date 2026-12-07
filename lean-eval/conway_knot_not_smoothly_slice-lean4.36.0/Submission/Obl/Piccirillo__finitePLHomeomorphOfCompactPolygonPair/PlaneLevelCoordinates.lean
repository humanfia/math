import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.NormalLineDivision

open Set Function Filter Topology
open scoped ContDiff Topology

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On an ambient hyperplane where a smooth function vanishes, its
differential is a scalar multiple of the plane coordinate. -/
theorem differential_on_coordinate_plane {f : E → ℝ} {c v : E} (a : E →L[ℝ] ℝ)
    (ac : a c = 0) (av : a v = 1) (df : DifferentiableAt ℝ f c)
    (zero : ∀ᶠ y in 𝓝 c, a y = 0 → f y = 0) (w : E) :
    fderiv ℝ f c w = a w * fderiv ℝ f c v := by
  let q := ContinuousLinearMap.id ℝ E - a.smulRight v
  have val (y : E) : q y = y - a y • v := rfl
  have qc : q c = c := by simp [val,ac]
  have cancel (y : E) : a (q y) = 0 := by simp [val,av]
  have ev : f ∘ q =ᶠ[𝓝 c] (fun _ => 0) := by
    filter_upwards [q.continuous.continuousAt (x := c) (qc ▸ zero)] with y hy using hy (cancel y)
  have dl := (show DifferentiableAt ℝ f (q c) from by rwa [qc]).hasFDerivAt.comp c q.hasFDerivAt
  have dz := ((ev.hasFDerivAt_iff).mp dl).unique (hasFDerivAt_const (0:ℝ) c)
  have out := DFunLike.congr_fun dz w
  change fderiv ℝ f (q c) (q w) = 0 at out
  simpa only [qc,val,map_sub,map_smul,smul_eq_mul,sub_eq_zero] using out

/-- A regular defining function for a coordinate plane has one fixed
local choice of sign on each of the two sides. -/
theorem sign_of_coordinate_level {f : E → ℝ} {c v : E} (a : E →L[ℝ] ℝ)
    (ac : a c = 0) (av : a v = 1) (unit : ‖v‖ = 1) (sf : ContDiffAt ℝ ∞ f c)
    (reg : fderiv ℝ f c ≠ 0) (zero : ∀ᶠ y in 𝓝 c, a y = 0 → f y = 0) :
    fderiv ℝ f c v ≠ 0 ∧ ∀ᶠ y in 𝓝 c, f y ≤ 0 ↔ a y * fderiv ℝ f c v ≤ 0 := by
  have nz : fderiv ℝ f c v ≠ 0 := by
    intro hz
    apply reg
    ext w
    rw [differential_on_coordinate_plane a ac av (sf.differentiableAt (by simp)) zero w,hz,mul_zero]
    rfl
  let q (y : E) := y - a y • v
  have cq : Continuous q := continuous_id.sub (a.continuous.smul continuous_const)
  have qc : q c = c := by simp [q,ac]
  have qz (y) : a (q y) = 0 := by simp [q,av]
  refine ⟨nz,?_⟩
  filter_upwards [strict_derivative_normal_sign (sf.hasStrictFDerivAt_fderiv (by simp)) unit nz a ac,
    cq.continuousAt (x := c) (qc ▸ zero)] with y h hy
  have rel : f y ≤ f (q y) ↔ a y * fderiv ℝ f c v ≤ 0 := h.2
  rwa [hy (qz y)] at rel

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
