import ChallengeDeps
import Submission.Helpers
import Submission.Invariant
import Submission.Algebra
import Submission.Topology
import Submission.Unknot
import Submission.CompactInvariant
import Submission.UnknotCompact
import Submission.Trefoil
import Submission.TrefoilFundamentalGroup

open LeanEval.KnotTheory

namespace Submission

theorem exists_nonisotopic_knots : ∃ K₁ K₂ : Knot, ¬ K₁.Isotopic K₂ := by
  exact Trefoil.exists_nonisotopic_of_torus_count
    TrefoilFundamentalGroup.ambientRepCount_torusBasepoint

end Submission
