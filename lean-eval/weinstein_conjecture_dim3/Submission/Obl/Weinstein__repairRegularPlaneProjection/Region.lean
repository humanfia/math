import Submission.Obl.Weinstein__repairRegularPlaneProjection.Component
import Submission.Obl.Weinstein__repairRegularPlaneProjection.PasteDisk

namespace Submission.Obl.Weinstein__repairRegularPlaneProjection

open Set Function Metric
open scoped Manifold ContDiff Matrix.Norms.Elementwise

variable {X : Type*} [TopologicalSpace X] [ChartedSpace Plane X] [IsManifold J ∞ X] [T2Space X]

/-- Repair all defects in a connected open region with even defect count. -/
theorem repair_component (A : Field X 3)
    (hs : ContMDiff J.tangent 𝓘(ℝ, Space) ∞ (evalField A))
    (hn : ∀ x, A x ≠ 0) (hreg : RegularAtDefects A)
    {V : Set X} (hV : IsOpen V) (hc : IsPreconnected V) (hne : V.Nonempty)
    (hf : (V ∩ defects A).Finite) (he : Even (V ∩ defects A).ncard) :
    ∃ b : Field X 3, Continuous (evalField b) ∧ (∀ x ∈ V, Injective (b x)) ∧ ∀ x ∉ V, b x = A x := by
  obtain ⟨c, R, S, N, _, hRS, ht, hKV, hd, hN, hi, hEq⟩ := component_matrix A hs hn hreg hV hc hne hf he
  apply paste_disk_repair A hs.continuous c V hRS ht hKV _ N hN hi hEq
  intro x hx
  obtain ⟨z, hz, rfl⟩ := hd hx
  have ht' := ht (ball_subset_closedBall ((ball_subset_ball hRS.le) hz))
  have heq : c (c.symm z) = z := c.right_inv' ht'
  exact ⟨c.map_target' ht', heq.symm ▸ mem_ball_zero_iff.mp hz⟩

end Submission.Obl.Weinstein__repairRegularPlaneProjection
