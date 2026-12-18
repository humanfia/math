import Submission.Lib.CliffordNegative.Batch8

/-! # Upper and lower bounds through radial interval 80 of 96 -/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000
namespace Submission.Lib.CliffordNegative
attribute [local irreducible] Recorded Cap.valid group total

private theorem check72 : Cap.valid ⟨-179109401107859,-2882821644470,-2462136296202,57324131865⟩ (group 72 2) := by
  decide +kernel

theorem bound74 : Recorded 74 ⟨-1367729236718250,-96634581887594,-86676363987326,-4636577942924⟩ :=
  advance bound72 check72

private theorem check74 : Cap.valid ⟨-198323739237826,-2433642939415,-2051488095993,42866505845⟩ (group 74 2) := by
  decide +kernel

theorem bound76 : Recorded 76 ⟨-1566052975956076,-99068224827009,-88727852083319,-4593711437079⟩ :=
  advance bound74 check74

private theorem check76 : Cap.valid ⟨-216166107112831,-1970391877656,-1634588667892,29792659582⟩ (group 76 2) := by
  decide +kernel

theorem bound78 : Recorded 78 ⟨-1782219083068907,-101038616704665,-90362440751211,-4563918777497⟩ :=
  advance bound76 check76

private theorem check78 : Cap.valid ⟨-229939008669948,-1508598526552,-1226664094998,18998554035⟩ (group 78 2) := by
  decide +kernel

theorem bound80 : Recorded 80 ⟨-2012158091738855,-102547215231217,-91589104846209,-4544920223462⟩ :=
  advance bound78 check78

end Submission.Lib.CliffordNegative
