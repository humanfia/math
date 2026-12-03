import Submission.Obl.br3_ren_wang.SoftProfiles.ControlledGain
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning

namespace Submission.Obl.br3_ren_wang.SoftProfiles

/-- The exact joint pruning input is now gate accepted. -/
theorem actual_joint_pruning_input : JointPruningInput :=
  Submission.br3_rw_sharp_joint_reverse_pruning

/-- Only the prepared strict dual-core gain remains an input to the global
controlled-point step. All pruning, homogeneous and epsilon inputs are accepted. -/
theorem controlled_gain (hCore : CorePreparedInput) {γ : ℝ}
    (hγ : 0 < γ) (hbase : SharpInputs.SoftWindow γ) : GlobalControlledGain γ :=
  global_controlled_gain actual_joint_pruning_input hCore hγ hbase

end Submission.Obl.br3_ren_wang.SoftProfiles
