module

public import Mathlib
public import LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
import all LeanPool.HopfProblem.HomologyTheory.SphereHomology3
import all LeanPool.HopfProblem.Foundations.EuclideanSphere

/-!
# Integral finite type and simple connectivity of Euclidean spheres

These are the geometric inputs to the finite-generation argument. The sphere
homology calculation and the punctured-sphere van Kampen argument are imported
from the pinned `LeanPool.HopfProblem` library.
-/

public section

namespace Submission.Obl.hs304_odd_sphere_higher_fg

open Mathoverflow1973

/-- The literal Euclidean sphere used in the frozen statement. -/
abbrev Sphere (n : ℕ) : Type :=
  ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)

/-- Euclidean spheres of dimension at least two are simply connected. -/
theorem sphere_simplyConnected (n : ℕ) : SimplyConnectedSpace (Sphere (n + 2)) := by
  exact EuclideanSphere.simplyConnectedSpace n

/-- Integral singular homology of a positive-dimensional sphere is finitely
 generated in every degree. -/
theorem sphere_homology_finite (n q : ℕ) :
    Module.Finite ℤ (SingularMayerVietoris.SingularHomology (Sphere (n + 1)) q) := by
  by_cases hq : q = 0
  · subst q
    exact Module.Finite.equiv (SphereHomology.unitSphereHomologyZeroEquiv n).symm
  by_cases hqn : q = n + 1
  · subst q
    exact Module.Finite.equiv (SphereHomology.unitSphereHomologyTopEquiv n).symm
  let := SphereHomology.unitSphere_homology_subsingleton n q hq hqn
  infer_instance

/-- Simple connectivity in exactly the dimensions used in o039. -/
theorem odd_sphere_simplyConnected (j : ℕ) :
    SimplyConnectedSpace (Sphere (2 * j + 3)) := by
  simpa only [Nat.add_assoc, Nat.reduceAdd] using sphere_simplyConnected (2 * j + 1)

/-- Integral finite type in exactly the dimensions used in o039. -/
theorem odd_sphere_homology_finite (j q : ℕ) :
    Module.Finite ℤ (SingularMayerVietoris.SingularHomology (Sphere (2 * j + 3)) q) := by
  simpa only [Nat.add_assoc, Nat.reduceAdd] using sphere_homology_finite (2 * j + 2) q

end Submission.Obl.hs304_odd_sphere_higher_fg
