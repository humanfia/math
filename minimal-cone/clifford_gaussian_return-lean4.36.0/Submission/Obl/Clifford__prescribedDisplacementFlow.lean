import Mathlib
import ChallengeDeps
import Submission.Lib.CliffordDisplacement
import Submission.Lib.CliffordGraph
import Submission.Lib.CliffordProfile
import Submission.Obl.Clifford__prescribedDisplacementFlow.Implicit

/-! # Prescribed mean curvature in a displacement chart

Transport the prescription from the unit section, then apply the implicit
level equation with a single choice of orientation on the closed cylinder.
-/

open Submission.Lib.CliffordProfile Submission.Lib.CliffordJacobi
open Submission.Lib.CliffordGraph Submission.Lib.CliffordDisplacement
open Submission.Lib.CliffordStationary (mass)
open Set

namespace Submission.Obl.Clifford__prescribedDisplacementFlow

variable {f g : Scalar} {t R M : ℝ} {p o : Point} {i : Idx} {U : Profile}

/-- The prescription on representatives determines the equation on the
entire nonzero level, also at the time-zero face. -/
theorem prescribed_level (hg : Shape g) (h : Prescribed f t g)
    (hs : 0 ≤ p.2) (hp : p ≠ 0) (hz : profile g p = 0) :
    equation 0 (profile g) p = t * f (coord p) * Real.sqrt (Q (profile g) p) ^ 3 / rad p := by
  obtain ⟨hd, S, hS, hm⟩ := represent hs hp hz
  have hv := profile_variation hg
  have hq : Q (profile g) p = Q (profile g) (chart g (coord p)) := by
    conv => lhs; rw [← hm]
    rw [Q, gx_closed hv S (rad_pos hp) (chart_nonneg hd) (chart_ne hd), hS, one_smul, S.iso]
    rfl
  have hr : residual g (coord p) =
      t * f (coord p) * Real.sqrt (Q (profile g) (chart g (coord p))) ^ 3 :=
    sub_eq_zero.mp (h _ hd)
  conv => lhs; rw [← hm]
  rw [eq_closed hv S (rad_pos hp) (chart_nonneg hd) (chart_ne hd),
    hS, residual_eq hg.smooth hd, hr, hq]
  ring

theorem cylinder_geometry (o : Point) (hR : 0 < R) :
    IsPreconnected (cylinder o R) ∧ UniqueDiffOn ℝ (cylinder o R) := by
  have he : cylinder o R = Metric.closedBall o.1 R ×ˢ Icc o.2 (o.2 + R) := by
    ext p
    rw [mem_prod, Metric.mem_closedBall, dist_eq_norm]
    rfl
  rw [he]
  have hc := convex_closedBall o.1 R
  have hi : o.1 ∈ interior (Metric.closedBall o.1 R) :=
    mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ hR)
  exact ⟨(hc.prod (convex_Icc (𝕜 := ℝ) o.2 (o.2 + R))).isPreconnected,
    (uniqueDiffOn_convex hc ⟨_, hi⟩).prod (uniqueDiffOn_Icc (lt_add_of_pos_right o.2 hR))⟩

theorem shift_ne_zero (hc : Control o R M i U) (hp : p ∈ cylinder o R) :
    shift i U p ≠ 0 := by
  intro he
  have h := (hc.annulus p hp).1
  rw [he, rad_eq (p := 0) le_rfl] at h
  norm_num [mass, dot_def] at h

end Submission.Obl.Clifford__prescribedDisplacementFlow

open Submission.Obl.Clifford__prescribedDisplacementFlow

theorem Submission.Clifford.prescribedDisplacementFlow : ∀ (f g : Submission.Lib.CliffordGraph.Scalar) (t R M : ℝ), Submission.Lib.CliffordGraph.SmoothOdd f → Submission.Lib.CliffordGraph.Shape g → t ∈ Set.Icc (0 : ℝ) 1 → Submission.Lib.CliffordGraph.Prescribed f t g → 0 < R → ∀ z ∈ Submission.Lib.CliffordGraph.domain g, ∀ (i : Fin 5) (U : Submission.Lib.CliffordProfile.Profile), Submission.Lib.CliffordDisplacement.Chart g z R M i U → ∃ c : ℝ, |c| ≤ 1 ∧ Submission.Lib.CliffordDisplacement.Flow f (Submission.Lib.CliffordGraph.chart g z) R c i U := by
  intro f g t R M _ hg ht hpres hR z _ i U hc
  obtain ⟨hconn, hdiff⟩ := cylinder_geometry (chart g z) hR
  have h : LevelChart (cylinder (chart g z) R) (profile g) U i :=
    ⟨hdiff, hc.control.smooth,
      fun _ hp => profile_smooth (shift_ne_zero hc.control hp) hg.smooth,
      hc.zero, hc.transverse⟩
  obtain ⟨σ, hσ, horient⟩ := h.orientation hconn
  refine ⟨t * σ, ?_, ?_⟩
  · rw [abs_mul, hσ, mul_one, abs_of_nonneg ht.1]
    exact ht.2
  · intro p hp
    have hs : 0 ≤ (shift i U p).2 := hc.control.time.trans hp.2.1
    exact h.operator_of_equation hp hσ (horient p hp)
      (prescribed_level hg hpres hs (shift_ne_zero hc.control hp) (hc.zero p hp))
