import Submission.Obl.hs304_relative_dress_fiber_model.SimplexGeometry
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Compactness.LocallyCompact

namespace Submission.Obl.hs304_relative_dress_fiber_model

scoped instance finiteSimplexT2Space (J : Type) [Finite J] : T2Space (Convexity.StdSimplex ℝ J) :=
  (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ J).t2Space

scoped instance finiteSimplexLocallyCompactSpace (J : Type) [Finite J] :
    LocallyCompactSpace (Convexity.StdSimplex ℝ J) :=
  (Convexity.StdSimplex.isClosedEmbedding_toFun_comp_weights ℝ J).locallyCompactSpace

end Submission.Obl.hs304_relative_dress_fiber_model
