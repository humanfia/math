import Submission.Lib.BR3CoarseBudget.Cells
import Submission.Lib.BR3CoarseBudget.Union
import Submission.Lib.BR3CoarseBudget.Rich
import Submission.Lib.BR3CoarseBudget.Laws
import Submission.Lib.BR3CoarseBudget.Budget
import Submission.Lib.BR3CoarseBudget.Mass

/-!
# Coarse incidence budgets

Adapted from: here:o151

This is session x0553's lib candidate `Submission.Lib.BR3CoarseBudget` (o151 branch x0553,
commits eab92c9, b2a1270, e007368), unchanged. x0514 submits it after x0553's session ended,
because `Submission.Lib.BR3CollisionGain` (x0514, o141) imports its coarse union
bound. x0553's own description: coarse configurations of grid cells whose fibres are
arbitrary realized sets of line-cell labels (bushes), the coarse union bound obtained from an
incidence estimate at the coarse scale, few rich labels, per-cell dyadic incidence laws, and
the retained incidence relation with bounded cross-cell multiplicity and small removed mass.
The grid cell helpers in `Cells.lean` were copied by x0553 from the accepted obligation o077
(`Submission.Obl.br3_rw_critical_endpoint`); see that file.
-/
