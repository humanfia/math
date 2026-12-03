-- Adapted from: here:o289 (LOT obligation o289 `k4_profile_adapted_potential_completion`:
-- BreadthTriples.lean and BroadKakeya.lean by session x1047, origin/x1047 6e5ed6a3;
-- CoherentNativeCellKernel.lean by session x1051, origin/x1051 f2ca3f94b). Exported by x1047
-- at x1051's request, for reuse on o291 (x1055); only namespaces and own imports changed.
import Submission.Lib.K4NativeBaseKakeya.BreadthTriples
import Submission.Lib.K4NativeBaseKakeya.BroadKakeya
import Submission.Lib.K4NativeBaseKakeya.CoherentNativeCellKernel

/-!
# Native base Kakeya for broad cells

Trilinear (n = 3) continuous Kakeya for the cells of a native base chart, in the form of the
accepted `Submission.Lib.K4ContinuousKakeya.Incidence.incidence_kakeya`.

* `BreadthTriples`: breadth of a planar velocity law (every strip of half-width `η` misses mass
  `c'`) gives `Fin 3`-product mass `≥ c'² ρ Γ` of velocity triples whose unit space-time
  directions `dirOf v = (1, v₁, v₂)/√(1 + |v|²)` have `|det| ≥ η²/(1 + Vmax²)^{3/2}`
  (`le_pi_det`, with `dirOf`, `norm_dirOf`, `det_dirOf`, `cross`, `strip`).
* `BroadKakeya.broad_cells_kakeya`: `incidence_kakeya` with directions `dirOf ∘ vel` and its
  determinant hypothesis supplied by breadth.
* `CoherentNativeCellKernel`: affine native positions, origins and velocities of a
  `K4ChartLifting.Frame`, the exact physical time cap `2 r q` of a native cell, tube containment,
  prior domination, and `native_broad_cells`: for disjoint broad cells of diameter `< r`,
  `∑ vol(cell) (β cb² inc(cell) / (2 r q)³)^{1/2} ≤ 8 C r³ θ(A)^{3/2}` with
  `β = η²/(1 + Vmax²)^{3/2}`; `cell_mass_power_estimate` turns it into a mass bound.
-/
