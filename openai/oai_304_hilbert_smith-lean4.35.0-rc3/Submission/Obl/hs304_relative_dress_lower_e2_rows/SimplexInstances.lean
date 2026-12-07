/- Adapted from this LOT tree, obligation o094, session x0425,
commit cdba01f93eacaa382271890191555ff68638bc42, Submission/Obl/hs304_relative_dress_fiber_model/SimplexInstances.lean.
This helper was shared before gate acceptance and is checked as part of o152.
The original file and its provenance comments are retained below. -/

import Submission.Obl.hs304_relative_dress_lower_e2_rows.SimplexGeometry
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Compactness.LocallyCompact

namespace Submission.Obl.hs304_relative_dress_lower_e2_rows

scoped instance finiteSimplexT2Space (J : Type) [Finite J] : T2Space (Convexity.StdSimplex ℝ J) :=
  (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ J).t2Space

scoped instance finiteSimplexLocallyCompactSpace (J : Type) [Finite J] :
    LocallyCompactSpace (Convexity.StdSimplex ℝ J) :=
  (Convexity.StdSimplex.isClosedEmbedding_toFun_comp_weights ℝ J).locallyCompactSpace

end Submission.Obl.hs304_relative_dress_lower_e2_rows
