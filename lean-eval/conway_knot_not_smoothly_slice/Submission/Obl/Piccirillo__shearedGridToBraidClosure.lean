import Mathlib
import ChallengeDeps
import Submission.Lib.KirbyBands
import Submission.Lib.KirbyMovieChecks
import Submission.Lib.ShearedBandGrid
import Submission.Obl.Piccirillo__shearedGridToBraidClosure.GridMovie
set_option linter.unusedVariables false

/-!
# From the sheared grid to its nine-strand braid

Opening the nine backwards rows makes room to spread the crossings of each
column into consecutive braid slabs. The two linear vertex motions in
`GridMovie` have common subdivisions at their join and end on the specified
rational closure.
-/

theorem Submission.Piccirillo.shearedGridToBraidClosure : Relation.ReflTransGen (fun u w => Submission.Lib.KirbyBands.IsotopyStep u w ∅ ∧ Submission.Lib.KirbyBands.Simple w) Submission.Lib.ShearedBandGrid.polygon (Submission.Lib.KirbyMovieChecks.RationalBraid.closure 9 [6, 5, 4, 3, -1, -2, -3, -4, -5, -6, 5, 4, 3, 2, 1, 8, 7, -6, -7, -8, 7, 6, -2, -3, -4, -5, -6, -7, -4, -5, -6, -7, -8, -1, -2, -3, -4, -5, -5, -6, -7, -8, 7, 6, 5, 4, 3, -2, -3, -4, 3, 2, -1, -2, -3, 2, 1, 2, 1, 7, 6, 5, 4, 7, 6, 5, 4, -3, -4, -5, -6, -7]) := by
  exact Submission.Obl.Piccirillo__shearedGridToBraidClosure.grid_to_closure
