module

public import Mathlib
import all Submission.Vendor.LeanPool.HopfProblem.HomologyTheory.FirstHurewicz2

public section

open scoped Manifold ContDiff

namespace Submission.Obl.constant_curvature_sphere

/-- The standard sphere of dimension at least two is simply connected. -/
theorem simplyConnectedSpace_sphere {n : ℕ} (hn : 2 ≤ n) :
    SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn
  have hnk : n = k + 2 := by omega
  clear hk
  subst n
  exact Mathoverflow1973.SphereHomology.unitSphere_simplyConnectedSpace k


end Submission.Obl.constant_curvature_sphere
