-- Adapted from: here:o005
import Submission.Lib.BR3WeightedRows.Core
import Submission.Lib.BR3WeightedRows.Tail

/-!
Finite weighted incidence selection with an atom-forced minimum row size.
Geometry is supplied by an explicit admissibility callback; the column-count
hypothesis need only hold for the larger selected rows. The finite dyadic
summation accepts any uniform per-row cardinality bound. Imports only Mathlib.
Original o164 weighted-selector provenance is retained in the component files.
-/
