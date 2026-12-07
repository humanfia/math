import Mathlib

/-!
# The mapping-path model used in the two child statements

The frozen types spell this subtype out literally. This owned abbreviation
retains its product-subspace topology for the glue and asserts no theorem.
-/

namespace Submission.Obl.hs304_odd_sphere_higher_fg

/-- Pairs of a point and a path from its image to the specified basepoint. -/
abbrev Fiber {X B : Type*} [TopologicalSpace X] [TopologicalSpace B]
    (f : C(X, B)) (b : B) :=
  {p : X × C(↥unitInterval, B) // p.2 0 = f p.1 ∧ p.2 1 = b}

end Submission.Obl.hs304_odd_sphere_higher_fg
