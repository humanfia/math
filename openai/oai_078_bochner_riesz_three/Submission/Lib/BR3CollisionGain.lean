import Submission.Lib.BR3CollisionGain.Classes
import Submission.Lib.BR3CollisionGain.ZoomClass
import Submission.Lib.BR3CollisionGain.CoarseClass
import Submission.Lib.BR3CollisionGain.Gain
import Submission.Lib.BR3CollisionGain.Finite
import Submission.Lib.BR3CollisionGain.Conditioning
import Submission.Lib.BR3CollisionGain.HeavyRemoval
import Submission.Lib.BR3CollisionGain.ScaleGrid
import Submission.Lib.BR3CollisionGain.Labels
import Submission.Lib.BR3CollisionGain.CellCaps
import Submission.Lib.BR3CollisionGain.Endpoint
import Submission.Lib.BR3CollisionGain.Eventually
import Submission.Lib.BR3CollisionGain.Budgets
import Submission.Lib.BR3CollisionGain.Asymptotic

/-!
# Collision or gain: the spread branch of the saturated two-scale argument

Adapted from: here:o168

The finite collision statistics, the heavy-atom trimming and the
coarse-cell caps are x0618's and x0620's checked o168 code (o168 branch x0620, commit
c4314ea). They are moved into this namespace; each file names its origin.
The spread gain (`Classes`, `ZoomClass`, `CoarseClass`, `Gain`) and the endpoints
(`Endpoint`, `Eventually`, `Budgets`, `Asymptotic`) are own code of session x0514 (o141). They
build on the accepted `Submission.Lib.BR3SpreadBush` (x0514) and on
`Submission.Lib.BR3CoarseBudget.coarse_union_bound` (x0553).

Everything lives in `namespace Submission.Lib.BR3CollisionGain`, over the accepted
`Submission.Lib.BR3TwoSided` predicates (`Configuration`, `Lower`, `Upper`).

* `Gain`: `spread_gain` -- retained slope laws `s'`-nonconcentrated at all scales `[Δ, 1]` in
  many point cells of mesh `Δ = √ρ` give
  `ρ^η Δ^s m · ca Δ^(-t+α) · ca' (5Δ)^(-t'+α') · ⌊n0/9⌋ / 2592 ≤ #(⋃ T)`.
  `ZoomClass` (`zoom_class_bound`), `CoarseClass` (`coarse_class_bound`, `retCount`,
  `retLabels`) and `Classes` (dyadic pigeonholes) are its parts.
* `Finite`, `Conditioning`: `tagCount`, `tagMass`, `collision`, `conditionalCollision`
  (= the frozen `W h a P m T` with `p = slopeLabel h`, `q = spatialLabel a`), Jensen and
  refinement monotonicity, heavy-atom mass.
* `HeavyRemoval`: `trimHeavy`, `exists_trimHeavy_rows` (multiscale heavy-atom deletion
  with half rows on most points).
* `ScaleGrid`: `exists_level_exponent`, `geom_budget_le`, `weight_le_of_dyadic_caps`.
* `Labels`: `spatialLabel`, `slopeLabel`, grid nesting.
* `CellCaps`: `retained_cell_nc` (retained coarse-cell slope law is `s'`-nonconcentrated
  at all radii `[Δ, 1]`).
* `Endpoint`: `low_collision_gain` -- small `W(2^j Δ, Δ/2^j)` at all dyadic levels
  gives `#⋃T ≥ ρ^η Δ^s m · ca Δ^(-t+α) · ca' (5Δ)^(-t'+α') · ⌊n0/9⌋ / 2592`.
* `Asymptotic`: `collision_or_gain_dyadic` (the witness is a dyadic level `j`,
  `h = 2^j √ρ ≤ ρ^β`, `a = √ρ / 2^j`) and `collision_or_gain` -- from `Rate s d t`, `Rate s' d t'` (`s < s'`,
  `t < t'`, `s' - s < ζ`): there are `β ∈ (0,1/2]`, `η₀, D₀ > 0` such that EVERY two-sided
  configuration at `ρ < D₀`, `η ≤ η₀` with `#⋃T < ρ^(-(t + (t'-t)/4)) m` has
  `ρ^(b(s+ζ)) ≤ W(ρ^b, ρ^(1-b))` for some `b ∈ [β, 1/2]`.
* `Eventually`, `Budgets`: small-scale eventualities and the scalar budgets.
-/
