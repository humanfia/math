import Submission.Lib.BR3CoarseKaufman.Coarse
import Submission.Lib.BR3CoarseKaufman.Estimate
import Submission.Lib.BR3CoarseKaufman.Kaufman
import Submission.Lib.BR3CoarseKaufman.TwoScale

/-!
# Coarse and two-scale estimates for exactly regular incidence configurations

Own code of session x0575 (obligation o157), written for this tree.

* `Coarse`: the configuration predicate `Cfg` (the frozen `C` with `u x i = x i`), the exact
  coarse bound `card_image_mul_le_card_biUnion`, the coarse configuration `coarse_transfer`
  at scale `6 / M`, ball counts of occupied cells (`cells_ball_of_frostman`,
  `cells_ball_of_levels`).
* `Estimate`: `coarse_estimate`, `coarse_estimate_cells` (an `R`-type estimate applied at a
  coarse scale bounds the original union), `RBound`, `saturated_bound`.
* `Kaufman`: `tube_kaufman` (Kaufman bound inside one tube from two-endedness along the tube
  and slope nonconcentration), `slope_nc_of_levels`.
* `TwoScale`: `two_scale_kaufman` (coarse estimate times `tube_kaufman` in every tube).
-/
