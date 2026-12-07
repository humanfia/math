import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification
import Submission.Helpers
-- The proof is AxiomMath/CFSG's `CFSG.classification_finite_simple_groups`
-- (https://github.com/AxiomMath/CFSG, commit 965a0775e82217494217503621b843e1b0e1e337,
-- file CFSG/Statement.lean; Apache License 2.0; see NOTICE). It is imported from the
-- `cfsg` package pinned by Lean-Eval's previous-stable configuration, not copied.
import CFSG.Statement

namespace Submission

theorem classification_finite_simple_groups (G : Type) [Group G] [Finite G] [IsSimpleGroup G] :
    ∃ i : TauCeti.CFSGIndex, Nonempty (G ≃* i.Group) := by
  exact CFSG.classification_finite_simple_groups G

end Submission
