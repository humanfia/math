import Submission.Lib.CliffordNegative.Cached

/-! # Upper and lower bounds through radial interval 8 of 96 -/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000
namespace Submission.Lib.CliffordNegative
attribute [local irreducible] Recorded Cap.valid group total

private theorem check0 : Cap.valid ⟨332008164218,-9226561414,331960462652,331916826670⟩ (group 0 2) := by
  decide +kernel

theorem bound2 : Recorded 2 ⟨332008164218,-9226561414,331960462652,331916826670⟩ :=
  advance init check0

private theorem check2 : Cap.valid ⟨8255502761,3134969742,7288249916,6477419139⟩ (group 2 2) := by
  decide +kernel

theorem bound4 : Recorded 4 ⟨340263666979,-6091591672,339248712568,338394245809⟩ :=
  advance bound2 check2

private theorem check4 : Cap.valid ⟨12591972732,4893893258,9118086152,6718549448⟩ (group 4 2) := by
  decide +kernel

theorem bound6 : Recorded 6 ⟨352855639711,-1197698414,348366798720,345112795257⟩ :=
  advance bound4 check4

private theorem check6 : Cap.valid ⟨12960358867,1508507568,5207992774,1527426469⟩ (group 6 2) := by
  decide +kernel

theorem bound8 : Recorded 8 ⟨365815998578,310809154,353574791494,346640221726⟩ :=
  advance bound6 check6

end Submission.Lib.CliffordNegative
