module

public import Mathlib
import all LeanPool.HopfProblem.Recognition.Degree3
import all LeanPool.HopfProblem.Recognition.Smale7
import all LeanPool.HopfProblem.Foundations.EuclideanSphere

/-!
# Cubical representatives and Euclidean spheres

Public wrappers around the pinned `LeanPool.HopfProblem` results. These wrappers
use literal Euclidean sphere types so that non-module files can import them.
-/

public section

namespace Submission.Obl.hs304_sphere_telescope_lower_connectivity

open scoped unitInterval Topology

noncomputable section

/-- The literal Euclidean sphere used by the public wrappers. -/
abbrev CubicalSphere (n : ℕ) :=
  ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)

/-- Collapsing the boundary of the `n`-cube to the sphere basepoint. -/
def cubeSphereQuotient (n : ℕ) : C(Fin n → I, CubicalSphere n) :=
  Mathoverflow1973.Degree.SphereCube.quotient n

/-- The image of the boundary of the cube. -/
def cubeSpherePoint (n : ℕ) : CubicalSphere n :=
  Mathoverflow1973.Degree.SphereCube.point n

theorem cubeSphereQuotient_boundary (n : ℕ) (z : Fin n → I)
    (hz : z ∈ Cube.boundary (Fin n)) : cubeSphereQuotient n z = cubeSpherePoint n :=
  Mathoverflow1973.Degree.SphereCube.quotient_boundary n z hz

theorem cubeSphereQuotient_surjective {n : ℕ} (hn : 0 < n) :
    Function.Surjective (cubeSphereQuotient n) :=
  Mathoverflow1973.Degree.SphereCube.quotient_surjective hn

theorem cubeSphereQuotient_eq_iff (n : ℕ) (z w : Fin n → I) :
    cubeSphereQuotient n z = cubeSphereQuotient n w ↔
      z = w ∨ z ∈ Cube.boundary (Fin n) ∧ w ∈ Cube.boundary (Fin n) :=
  Mathoverflow1973.Degree.SphereCube.quotient_eq_iff n z w

theorem cubeSphereQuotient_isQuotientMap {n : ℕ} (hn : 0 < n) :
    Topology.IsQuotientMap (cubeSphereQuotient n) :=
  .of_surjective_continuous (cubeSphereQuotient_surjective hn)
    (cubeSphereQuotient n).continuous

theorem lowerSphereMap_nullhomotopic {m n : ℕ} (hmn : m < n)
    (f : C(CubicalSphere m, CubicalSphere n)) : f.Nullhomotopic :=
  Mathoverflow1973.NoExotic.sphere_sphere_nullhomotopic hmn f

theorem sphereSimplyConnectedSpace (n : ℕ) : SimplyConnectedSpace (CubicalSphere (n + 2)) :=
  Mathoverflow1973.EuclideanSphere.simplyConnectedSpace n

end

end Submission.Obl.hs304_sphere_telescope_lower_connectivity
