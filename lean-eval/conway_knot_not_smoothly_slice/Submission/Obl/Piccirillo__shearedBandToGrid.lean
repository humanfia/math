import Mathlib
import ChallengeDeps
import Submission.Lib.ConwayTorusBand
import Submission.Lib.KirbyBands
import Submission.Lib.ShearedBandGrid
import Submission.Obl.Piccirillo__shearedBandToGrid.ShearedGridAssembly
import Submission.Obl.Piccirillo__shearedBandToGrid.MeshTransport
set_option linter.unusedVariables false

/-!
# `Submission.Piccirillo.shearedBandToGrid`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.Piccirillo__shearedBandToGrid`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/Piccirillo__shearedBandToGrid/`
belong to this obligation.
-/

theorem Submission.Piccirillo.shearedBandToGrid : Relation.ReflTransGen (fun u w => Submission.Lib.KirbyBands.IsotopyStep u w ∅ ∧ Submission.Lib.KirbyBands.Simple w) (Submission.Lib.ConwayTorusBand.knot 1) Submission.Lib.ShearedBandGrid.polygon := by
  exact Submission.Obl.Piccirillo__shearedBandToGrid.sheared_grid_of_transport
    Submission.Obl.Piccirillo__shearedBandToGrid.Mesh.transport
