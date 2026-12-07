-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Simplex/TetrahedronSphere.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added.
import Submission.DG.Topology.Simplex.Coordinates
import Submission.DG.Topology.Simplex.Sphere

set_option maxSynthPendingDepth 3


noncomputable section

open Convexity.StdSimplex

namespace DifferentialGeometry.Simplex

variable {X : Type*} [TopologicalSpace X]

def tetrahedronSphereFaces (g : C(coordinateSet ℝ (Fin 4), X)) (x : X) :
    Fin 5 → C(coordinateSet ℝ (Fin 4), X) :=
  simplexSphereFaces g x

theorem tetrahedronSphereFaces_compatible (g : C(coordinateSet ℝ (Fin 4), X)) (x : X)
    (hg : ∀ p ∈ boundary (Fin 4), g p = x)
    (i : Fin 5) (j : Fin 4) (p : coordinateSet ℝ (Fin 3)) :
    tetrahedronSphereFaces g x i (coordinateMap j.succAbove p) =
      tetrahedronSphereFaces g x (i.succAbove j)
        (coordinateMap (j.predAbove i).succAbove p) :=
  simplexSphereFaces_compatible g x hg i j p

def tetrahedronSphereMap (g : C(coordinateSet ℝ (Fin 4), X)) (x : X)
    (hg : ∀ p ∈ boundary (Fin 4), g p = x) :
    C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, X) :=
  simplexSphereMap g x hg

theorem tetrahedronSphereMap_face (g : C(coordinateSet ℝ (Fin 4), X)) (x : X)
    (hg : ∀ p ∈ boundary (Fin 4), g p = x)
    (i : Fin 5) (p : coordinateSet ℝ (Fin 4)) :
    tetrahedronSphereMap g x hg
      (stdSimplexNormedBoundarySphereHomeomorph
        (EuclideanSpace.equiv (Fin 4) ℝ).symm
        ⟨coordinateMap i.succAbove p, ⟨i, map_succAbove_apply_pivot i p⟩⟩) =
      tetrahedronSphereFaces g x i p :=
  simplexSphereMap_face g x hg i p

end DifferentialGeometry.Simplex
