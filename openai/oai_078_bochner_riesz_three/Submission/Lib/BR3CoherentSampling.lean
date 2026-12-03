import Submission.Lib.BR3CoherentSampling.FiniteThinning

/-!
# Coherent sampling of a finite nested incidence system

Adapted from: here:o191
Own proofs of session x0712, originally in the owned lower-edge collision
submodules. A single Bernoulli sample of the global partition tree controls
retained row populations, critical row energy, the actual union, and every
occupied prefix count. The geometry is completely abstract: leaves carry
nested finite labels and the source row and global prefix bounds.

The endpoint `FiniteThinning.exists_thinned_system` returns actual point and
pencil subsets. Its expectations and finite selection arguments import only
Mathlib and the already accepted finite sampling library.
-/
