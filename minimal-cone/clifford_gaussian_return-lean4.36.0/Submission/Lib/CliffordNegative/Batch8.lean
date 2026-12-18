import Submission.Lib.CliffordNegative.Batch7

/-! # Upper and lower bounds through radial interval 72 of 96 -/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000
namespace Submission.Lib.CliffordNegative
attribute [local irreducible] Recorded Cap.valid group total

private theorem check64 : Cap.valid ⟨-110448841767660,-4358263230843,-3853294367963,100250898470⟩ (group 64 2) := by
  decide +kernel

theorem bound66 : Recorded 66 ⟨-760958781178426,-82698626487781,-74581539486889,-4945975829095⟩ :=
  advance bound64 check64

private theorem check66 : Cap.valid ⟨-125493756726320,-4049133547364,-3555959744402,95104150254⟩ (group 66 2) := by
  decide +kernel

theorem bound68 : Recorded 68 ⟨-886452537904746,-86747760035145,-78137499231291,-4850871678841⟩ :=
  advance bound66 check66

private theorem check68 : Cap.valid ⟨-142082675959358,-3697309496058,-3221697178206,85066255067⟩ (group 68 2) := by
  decide +kernel

theorem bound70 : Recorded 70 ⟨-1028535213864104,-90445069531203,-81359196409497,-4765805423774⟩ :=
  advance bound68 check68

private theorem check70 : Cap.valid ⟨-160084621746287,-3306690711921,-2855031281627,71903348985⟩ (group 70 2) := by
  decide +kernel

theorem bound72 : Recorded 72 ⟨-1188619835610391,-93751760243124,-84214227691124,-4693902074789⟩ :=
  advance bound70 check70

end Submission.Lib.CliffordNegative
