import Submission.Obl.br3_isotropic_uniform_rate_gap.TableUniv

/-!
# Observations of the last block

`childCell s c w` is the time and position cell of a column at mesh `s`.
`fineObs` records the child cell, the exact time, and the fine cell (mesh `ε`) of the
position in the frame `rS` of the child cell.  `coarseIdx` is the time cell at mesh
`ε^(1-l)`, and `lastLabel` is the label of the test of shape `(0, l)` and duration `1-l`,
as a function of the fine observation.
-/

namespace Submission.Obl.br3_isotropic_uniform_rate_gap

open Submission.Obl.br3_fixed_shape_cap_standardization
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP

/-- Time and position cell of a column at mesh `s`. -/
noncomputable def childCell (s c : ℝ) (w : ℂ) : ℤ × (ℤ × ℤ) :=
  (realGridIndex s c, gridIndex s w)

/-- The fine observation: child cell, exact time, fine cell of the position in the frame of
the child cell. -/
noncomputable def fineObs (ε s : ℝ) (rS : ℤ × (ℤ × ℤ) → ℂ) (c : ℝ) (w : ℂ) :
    (ℤ × (ℤ × ℤ)) × ℝ × (ℤ × ℤ) :=
  (childCell s c w, c, gridIndex ε (w * rS (childCell s c w)))

/-- The coarse time cell at mesh `ε ^ (1 - l)`. -/
noncomputable def coarseIdx (ε l c : ℝ) : ℤ := realGridIndex (ε ^ (1 - l)) c

/-- The label of the last-block test, a function of the fine observation: child cell,
coarse time, tangent position cell at mesh `ε^(1-l)`, and normal position cell at mesh `ε`
transported to the coarse time along the strip velocity. -/
noncomputable def lastLabel (ε l : ℝ) (rS zS : ℤ × (ℤ × ℤ) → ℂ)
    (o : (ℤ × (ℤ × ℤ)) × ℝ × (ℤ × ℤ)) : (ℤ × (ℤ × ℤ)) × ℤ × ℤ × ℤ :=
  (o.1, coarseIdx ε l o.2.1,
    realGridIndex (ε ^ (1 - l)) (ε * ((o.2.2.1 : ℝ) + 1 / 2)),
    realGridIndex ε (ε * ((o.2.2.2 : ℝ) + 1 / 2) -
      (o.2.1 - ε ^ (1 - l) * (coarseIdx ε l o.2.1 : ℝ)) * (zS o.1 * rS o.1).im))

end Submission.Obl.br3_isotropic_uniform_rate_gap
