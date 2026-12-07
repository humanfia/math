import ChallengeDeps
import Submission.FaceRingKoszulNormalized

open LeanEval.Combinatorics.UpperBoundSimplicialSpheresProblem
open BigOperators

namespace Submission

theorem upper_bound_theorem_simplicial_spheres {d n k : ℕ} (X : FiniteSimplicialSphere d)
    (_hn : faceCount X 0 = n) (_hk : k < d) :
    faceCount X k ≤ cyclicPolytopeFaceCount n d k := by
  by_cases hvertices : n ≤ d + 1
  · exact Helpers.faceCount_le_cyclicPolytopeFaceCount_of_vertices_le_succ
      X _hn hvertices _hk
  by_cases hneighborly : 2 * (k + 1) ≤ d
  · exact Helpers.faceCount_le_cyclicPolytopeFaceCount_of_neighborly X _hn hneighborly
  exact Helpers.HVector.faceCount_le_cyclicPolytopeFaceCount_of_reisnerKoszul
    X _hn (by omega) _hk (by omega)

end Submission
