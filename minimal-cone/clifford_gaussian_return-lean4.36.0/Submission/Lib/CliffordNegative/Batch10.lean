import Submission.Lib.CliffordNegative.Batch9

/-! # Upper and lower bounds through radial interval 88 of 96 -/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000
namespace Submission.Lib.CliffordNegative
attribute [local irreducible] Recorded Cap.valid group total

private theorem check80 : Cap.valid ⟨-235319774240368,-1068902126209,-847008515113,10949197837⟩ (group 80 2) := by
  decide +kernel

theorem bound82 : Recorded 82 ⟨-2247477865979223,-103616117357426,-92436113361322,-4533971025625⟩ :=
  advance bound80 check80

private theorem check82 : Cap.valid ⟨-226074422297848,-677027134466,-518292101420,5655657573⟩ (group 82 2) := by
  decide +kernel

theorem bound84 : Recorded 84 ⟨-2473552288277071,-104293144491892,-92954405462742,-4528315368052⟩ :=
  advance bound82 check82

private theorem check84 : Cap.valid ⟨-194949430522496,-361443865495,-263504198427,2715325060⟩ (group 84 2) := by
  decide +kernel

theorem bound86 : Recorded 86 ⟨-2668501718799567,-104654588357387,-93217909661169,-4525600042992⟩ :=
  advance bound84 check84

private theorem check86 : Cap.valid ⟨-138178132830255,-146161363993,-98664372823,1437582526⟩ (group 86 2) := by
  decide +kernel

theorem bound88 : Recorded 88 ⟨-2806679851629822,-104800749721380,-93316574033992,-4524162460466⟩ :=
  advance bound86 check86

end Submission.Lib.CliffordNegative
