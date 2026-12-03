import Submission.Lib.K4ScalarProfileAmplitude.Clustering

/-!
# Scalar clustering with an independent critical-profile amplitude

Adapted from: here:o266
Authors: x0944 and x0947.
Accepted scalar finite kernels from here:o016, light-code sets from
here:o228, and long-row product transport from here:o235 retain their
file-level provenance. The upper theorems take `Scalar.PlankInput` as
an explicit hypothesis and preserve the independent amplitude exactly.

`Bounds.mass_bound` separates the Frostman amplitude from coefficient,
prior, incidence and ordinary-time constants. `Clustering` gives uniform
mesh-range scalar bins, active bins and weighted light-bin cleanup.
-/
