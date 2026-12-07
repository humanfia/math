import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# Vanishing in the degree-one inflation--restriction sequence

This file records the formal induction step used for idèle-class `H¹`.
For a normal subgroup, vanishing of degree-one cohomology for the subgroup
representation and for the quotient acting on invariants implies vanishing
for the original representation.
-/

namespace Submission.Tower.Cohomology

open CategoryTheory Limits
open Rep

universe u

variable {k G : Type u} [CommRing k] [Group G]

/-- Vanishing of both outer terms of the degree-one inflation--restriction
sequence forces vanishing of its middle term. -/
theorem hOne_isZero_of_normal
    (A : Rep k G) (S : Subgroup G) [S.Normal]
    (hquotient :
      IsZero (groupCohomology (A.quotientToInvariants S) 1))
    (hsubgroup :
      IsZero (groupCohomology (Rep.res S.subtype A) 1)) :
    IsZero (groupCohomology A 1) :=
  (groupCohomology.H1InfRes_exact A S).isZero_of_both_isZero
    hquotient hsubgroup

end Submission.Tower.Cohomology
