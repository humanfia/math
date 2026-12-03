import Mathlib

/-!
# The Hilbert–Smith conjecture in every finite dimension (OpenAI math, family 304)

Theorem 1.1 of OpenAI, *The Hilbert–Smith conjecture in every finite dimension*
(September 23, 2026): for `n ≥ 1`, a locally compact second-countable Hausdorff group acting
faithfully and jointly continuously on a connected Hausdorff second-countable topological
`n`-manifold without boundary is a Lie group.

Here a topological `n`-manifold without boundary is a space with a `ChartedSpace` structure
modelled on `ℝⁿ = EuclideanSpace ℝ (Fin n)` (no smoothness of transition maps is required);
"jointly continuous" is `ContinuousSMul`, "faithful" is `FaithfulSMul`. "`G` is a Lie group"
means that the topological group `G` admits a smooth manifold structure, modelled on some
`ℝᵏ` and compatible with its given topology, for which it is a (`C^∞`) Lie group.
-/

open scoped Manifold ContDiff
