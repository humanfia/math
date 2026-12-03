-- Adapted from: here:o004
import Submission.Lib.HS304DerivedSheaves.DerivedAcyclicComposition
import Submission.Lib.HS304DerivedSheaves.DerivedBaseChange

/-!
# Bounded-below derived direct images of actual module sheaves

Module-valued sheaves on small topological spaces form Grothendieck abelian
categories. Their direct images preserve injectives, so Mathlib's canonical
bounded-below right derived functors compose. The exact inverse image is
computed degreewise and is left adjoint to derived direct image. These are actual sheaf and
derived categories, with their triangulated functors and injective units.
No proper base change, Verdier duality or Witt realization is asserted here.
-/

/-! Reusable instances are scoped. Clients should use
`open scoped Submission.Lib.HS304DerivedSheaves`. -/
