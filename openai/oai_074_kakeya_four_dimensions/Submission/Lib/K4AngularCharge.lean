/- Adapted from: here:o107 (session x0359, branch x0359-libcharge, commit dbbe0acd). -/
import Submission.Lib.K4AngularCharge.AngularCharge
import Submission.Lib.K4AngularCharge.XAngularCharge
import Submission.Lib.K4AngularCharge.ChartCells
import Submission.Lib.K4AngularCharge.LevelMass
import Submission.Lib.K4AngularCharge.LargestAxis
import Submission.Lib.K4AngularCharge.Palette
import Submission.Lib.K4AngularCharge.Retest

/-!
# `K4AngularCharge`: listed labels with concentrated velocities are charged by the angular cap

`known_label_charge` (general, by disintegration along the observation; the lists need not be
measurable), its specialization to one world of the frozen interface X
(`x_known_label_charge`), velocity cells of charts (`gchart_cells`, `gchart_cells_deficient`),
level masses (`level_mass_le`, `level_mass_le_coarse`), label shares and conditional caps
(`share_pruning`, `label_conditional_cap`), the one-dimensional palette of narrow labels
(`narrow_label_palette`), and the output builder `gchart_retest`. Together they give paper Lemma
a01:largest-axis (fullness of the largest spatial axis) and the vacuity of X for `l > 0`,
`S > 1`. Written in this tree by x0359 (o107); built on `Submission.Lib.K4XInterface`.
-/
