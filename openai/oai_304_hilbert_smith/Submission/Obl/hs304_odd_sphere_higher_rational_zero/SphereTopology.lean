module

public import Mathlib
public import LeanPool.HopfProblem.HomologyTheory.SphereHomology3
import all LeanPool.HopfProblem.HomologyTheory.FirstHurewicz2

/-!
# Topological inputs for the rational odd-sphere calculation

The simple-connectivity result is imported from
`LeanPool.HopfProblem.HomologyTheory.FirstHurewicz2`, where it is private.
The public statements below expose it for the literal Euclidean sphere used
in this tree. The homology result is the existing integral sphere calculation.
-/

public section

namespace Submission.Obl.hs304_odd_sphere_higher_rational_zero

open Mathoverflow1973

/-- Every Euclidean sphere of dimension at least two is simply connected. -/
theorem sphere_simplyConnectedSpace (n : ℕ) :
    SimplyConnectedSpace
      ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2 + 1))) 1) := by
  exact SphereHomology.unitSphere_simplyConnectedSpace n

/-- Positive-dimensional sphere homology vanishes outside degrees zero and
the dimension. -/
theorem sphere_homology_subsingleton (n k : ℕ) (hk : k ≠ 0) (hkn : k ≠ n + 1) :
    Subsingleton
      (SingularMayerVietoris.SingularHomology
        ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1) k) := by
  exact SphereHomology.unitSphere_homology_subsingleton n k hk hkn

end Submission.Obl.hs304_odd_sphere_higher_rational_zero
