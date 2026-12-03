import Submission.Lib.BR3SpreadBush.Skeleton
import Submission.Lib.BR3SpreadBush.Balanced
import Submission.Lib.BR3SpreadBush.Zoom
import Submission.Lib.BR3SpreadBush.Select
import Submission.Lib.BR3SpreadBush.Class

/-!
# Spread-bush (route A) gain: finite machinery

Adapted from: here:o141 (own code of session x0514, first written on o141 branch x0514
under `Submission/Obl/br3_rw_ahlfors_two_scale_gain/`).

Everything lives in `namespace Submission.Lib.BR3SpreadBush`; the plane is
`Submission.Lib.BR3Incidence.Plane` and residuals are `Submission.Lib.BR3Incidence.residual`.

* `Skeleton`: `skeleton` -- abstract counting: per-cell zoom halves (`Z0`), a coarse
  union bound (`N0`) and a balanced count give `K0 * (Z0 / mc) * N0 ≤ Lcard`;
  `good_half` (half of the directions of a cell have count `≥ Z0 / mc`).
* `Balanced`: `pcell`, `lcell`, `Near`, `users`, `heightBin`, `hcount`;
  `balanced_count`: at mesh `Δ` with `Δ * Δ ≤ ρ`, lower Ahlfors bounds of the fibres
  give `(ρ^η Δ^s m / 18) * H0 * #(chosen line cells) ≤ #(all lines)` whenever every
  chosen line cell has `≥ H0` separated user heights in some point cell.
* `Zoom`: `ZCfg` (the frozen configuration predicate: box, separation, upper
  Frostman for points and fibres, fibre size, incidence), `zpt`, `zinv`, `zln`,
  `zfib`; `canonical_zoom_count`: an incidence lower bound
  `ca ρ'^(-b+α) m' ≤ #lines` at scale `Δ = √ρ` applied to the zoomed cell bounds
  `∑_{τ ∈ B} hcount Q τ` from below.
* `Select`: `select_spread_cells`, `selected_cells_nc`, `exists_thin_subset`,
  `dist_zpt_ge`, `dist_zinv_le`; `zoom_half_bound`: the zoom count for a point cell
  `Q` whose points each use `≥ n0` line cells of `B`, with only the original
  configuration's Ahlfors data as input.
* `Class`: `ival`, `ivWeight`, `collision`; `heavy_weight_le`,
  `chebyshev_light_part` (light-at-all-scales part of a weight from collision bounds),
  `heavy_dyadic_class` (a dyadic level class carrying a `1/(K+1)` share),
  `class_count_le`.
-/
