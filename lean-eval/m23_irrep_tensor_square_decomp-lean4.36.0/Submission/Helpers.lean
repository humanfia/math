import Mathlib

namespace Submission.Helpers

open MulAction

@[reducible] noncomputable def fixedByFintype
    {G X : Type*} [Group G] [Finite X] [MulAction G X] (g : G) :
    Fintype (fixedBy X g) :=
  Fintype.ofFinite _

end Submission.Helpers
