import Submission.Obl.hs304_ball_basis_compact_cohomology.ShellGeometry

set_option autoImplicit false

namespace Submission.Obl.hs304_ball_basis_compact_cohomology

noncomputable section

open Set Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The gauge of the outer unit ball, in coordinates centered at `c`. -/
def outerGauge (c : E) : E → ℝ := gauge (Metric.closedBall (-c) 1)

variable (c : E) (r : ℝ) (hr : 0 < r)
  (hc : Metric.closedBall c r ⊆ Metric.ball 0 1)

include hr hc in
theorem center_norm_lt_one : ‖c‖ < 1 := by
  have hh := hc (Metric.mem_closedBall_self hr.le)
  simpa only [Metric.mem_ball, dist_zero_right] using hh

include hr hc in
theorem translatedBall_nhds : Metric.closedBall (-c) (1 : ℝ) ∈ 𝓝 (0 : E) := by
  have hh : (0 : E) ∈ Metric.ball (-c) 1 := by
    simpa only [Metric.mem_ball, dist_zero_left, norm_neg] using center_norm_lt_one c r hr hc
  exact Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hh) Metric.ball_subset_closedBall

include hr hc in
theorem outerGauge_continuous : Continuous (outerGauge c) :=
  continuous_gauge (convex_closedBall _ _) (translatedBall_nhds c r hr hc)

include hr hc in
theorem outerGauge_pos (u : UnitSphere E) : 0 < outerGauge c u := by
  apply (gauge_pos (absorbent_nhds_zero (translatedBall_nhds c r hr hc))
    (NormedSpace.isVonNBounded_of_isBounded ℝ Metric.isBounded_closedBall)).mpr
  intro hu
  have hh := unitSphere_norm u
  rw [hu, norm_zero] at hh
  norm_num at hh

theorem outerGauge_smul (a : ℝ) (ha : 0 ≤ a) (y : E) :
    outerGauge c (a • y) = a * outerGauge c y := gauge_smul_of_nonneg ha _

include hr hc in
theorem outerGauge_inner (u : UnitSphere E) : r * outerGauge c u < 1 := by
  have hu : r • (u : E) + c ∈ Metric.closedBall c r := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right, norm_smul,
      Real.norm_eq_abs, abs_of_pos hr, unitSphere_norm, mul_one]
  have hh := hc hu
  have hb : r • (u : E) ∈ Metric.ball (-c) 1 := by
    simpa only [Metric.mem_ball, dist_zero_right, dist_eq_norm, sub_neg_eq_add, sub_zero] using hh
  have hi : r • (u : E) ∈ interior (Metric.closedBall (-c) 1) :=
    mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hb) Metric.ball_subset_closedBall)
  have hg := (gauge_lt_one_iff_mem_interior (convex_closedBall _ _)
    (translatedBall_nhds c r hr hc)).mpr hi
  simpa only [outerGauge, gauge_smul_of_nonneg hr.le, smul_eq_mul] using hg

include hr hc in
theorem outerGauge_le_one (y : E) : outerGauge c y ≤ 1 ↔ ‖y + c‖ ≤ 1 := by
  rw [outerGauge, gauge_le_one_iff_mem_closure (convex_closedBall _ _)
    (translatedBall_nhds c r hr hc), Metric.isClosed_closedBall.closure_eq]
  simp only [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add]

include hr hc in
theorem outerGauge_eq_one (y : E) : outerGauge c y = 1 ↔ ‖y + c‖ = 1 := by
  rw [outerGauge, gauge_eq_one_iff_mem_frontier (convex_closedBall _ _)
    (translatedBall_nhds c r hr hc), frontier_closedBall _ one_ne_zero]
  simp only [Metric.mem_sphere, dist_eq_norm, sub_neg_eq_add]

/-- The eccentric closed shell, in the original coordinates of the outer unit ball. -/
def eccentricShell (c : E) (r : ℝ) : Set E := {x | ‖x‖ ≤ 1 ∧ r ≤ ‖x - c‖}

def translatedShellHomeomorph : radialShell (outerGauge c) r ≃ₜ eccentricShell c r where
  toFun y := ⟨(y : E) + c, (outerGauge_le_one c r hr hc y).mp y.property.1, by
    simpa only [add_sub_cancel_right] using y.property.2⟩
  invFun x := ⟨(x : E) - c, (outerGauge_le_one c r hr hc _).mpr (by
    simpa only [sub_add_cancel] using x.property.1), x.property.2⟩
  left_inv y := by apply Subtype.ext; exact add_sub_cancel_right _ _
  right_inv x := by apply Subtype.ext; exact sub_add_cancel _ _
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def translatedBoundaryHomeomorph : radialBoundary (outerGauge c) ≃ₜ UnitSphere E where
  toFun y := ⟨(y : E) + c, by
    rw [Metric.mem_sphere, dist_zero_right]
    exact (outerGauge_eq_one c r hr hc y).mp y.property⟩
  invFun x := ⟨(x : E) - c, (outerGauge_eq_one c r hr hc _).mpr (by
    simpa only [sub_add_cancel] using unitSphere_norm x)⟩
  left_inv y := by apply Subtype.ext; exact add_sub_cancel_right _ _
  right_inv x := by apply Subtype.ext; exact sub_add_cancel _ _
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Unit directions based at the inner center parameterize the outer unit sphere. -/
def outerBoundaryHomeomorph [ProperSpace E] : UnitSphere E ≃ₜ UnitSphere E :=
  (radialBoundaryHomeomorph (outerGauge c) (outerGauge_pos c r hr hc) (outerGauge_smul c)
    (outerGauge_continuous c r hr hc)).trans (translatedBoundaryHomeomorph c r hr hc)

/-- An eccentric shell is a cylinder on the actual outer unit sphere. -/
def eccentricShellHomeomorph [ProperSpace E] : UnitSphere E × unitInterval ≃ₜ eccentricShell c r :=
  (((outerBoundaryHomeomorph c r hr hc).symm).prodCongr (Homeomorph.refl _)).trans
    ((radialShellHomeomorph (outerGauge c) r hr (outerGauge_pos c r hr hc)
      (outerGauge_inner c r hr hc) (outerGauge_smul c) (outerGauge_continuous c r hr hc)).trans
        (translatedShellHomeomorph c r hr hc))

theorem eccentricShellHomeomorph_one [ProperSpace E] (u : UnitSphere E) :
    (eccentricShellHomeomorph c r hr hc (u, 1) : E) = (u : E) := by
  change (radialShellHomeomorph (outerGauge c) r hr (outerGauge_pos c r hr hc)
      (outerGauge_inner c r hr hc) (outerGauge_smul c) (outerGauge_continuous c r hr hc)
        ((outerBoundaryHomeomorph c r hr hc).symm u, 1) : E) + c = (u : E)
  rw [radialShellHomeomorph_one]
  exact congrArg Subtype.val ((outerBoundaryHomeomorph c r hr hc).apply_symm_apply u)

end
end Submission.Obl.hs304_ball_basis_compact_cohomology
