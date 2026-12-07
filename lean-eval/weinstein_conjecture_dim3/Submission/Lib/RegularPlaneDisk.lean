import Submission.Lib.RegularPlaneDisk.FrameDisk

/-! # Continuous repair of smooth two-column matrices on a disk

Adapted from: here:o031

`FrameDisk.repair_matrix_disk` replaces a matrix by one of full column rank
while preserving its values on an outer annulus. The hypotheses are even
cardinality of the finite defect set and regularity of the total velocity at
a kernel vector above each defect.
-/
