import Submission.Tower.Cohomology.FiniteQuotientTorsionDescent
import Submission.Tower.Cohomology.RationalCoefficientSequence

/-!
# Finite descent for `ℚ/ℤ` three-torsion classes

This is the coefficient specialization used at the degree-two Wingberg
endpoint.
-/

namespace Submission.Tower.RationalFiniteQuotientDescent

open LocallyConstantCochains
open RationalCoefficientSequence
open FiniteQuotientTorsionDescent

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- Every element of `H²(G,ℚ/ℤ)` killed by three is inflated from an
explicit element killed by three on some finite quotient of `G`. -/
theorem ratModInt_three_torsion_finite_descent
    (x : ((complex G RatModInt).homology 2 : Type)) (hx : 3 • x = 0) :
    Nonempty (HomologyDescent G RatModInt 3 x) :=
  homology_torsion_finite_descent G RatModInt 3 x hx

end Submission.Tower.RationalFiniteQuotientDescent
