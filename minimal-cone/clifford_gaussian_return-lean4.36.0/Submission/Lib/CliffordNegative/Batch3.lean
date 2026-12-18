import Submission.Lib.CliffordNegative.Batch2

/-! # Upper and lower bounds through radial interval 32 of 96 -/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000
namespace Submission.Lib.CliffordNegative
attribute [local irreducible] Recorded Cap.valid group total

private theorem check24 : Cap.valid ⟨-1787219529630,-1031094602951,-933158121025,-326909715364⟩ (group 24 2) := by
  decide +kernel

theorem bound26 : Recorded 26 ⟨-4410222693334,-3343325338439,-2624019371089,-980847938821⟩ :=
  advance bound24 check24

private theorem check26 : Cap.valid ⟨-2562544190558,-1324478997996,-1203305164888,-370629954587⟩ (group 26 2) := by
  decide +kernel

theorem bound28 : Recorded 28 ⟨-6972766883892,-4667804336435,-3827324535977,-1351477893408⟩ :=
  advance bound26 check26

private theorem check28 : Cap.valid ⟨-3575471218482,-1656182103899,-1509094503393,-406727711545⟩ (group 28 2) := by
  decide +kernel

theorem bound30 : Recorded 30 ⟨-10548238102374,-6323986440334,-5336419039370,-1758205604953⟩ :=
  advance bound28 check28

private theorem check30 : Cap.valid ⟨-4870259694502,-2020905313786,-1845503511026,-432647669178⟩ (group 30 2) := by
  decide +kernel

theorem bound32 : Recorded 32 ⟨-15418497796876,-8344891754120,-7181922550396,-2190853274131⟩ :=
  advance bound30 check30

end Submission.Lib.CliffordNegative
