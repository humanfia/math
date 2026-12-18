import Submission.Lib.CliffordNegative.Batch10

/-! # Upper and lower bounds through radial interval 96 of 96 -/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000
namespace Submission.Lib.CliffordNegative
attribute [local irreducible] Recorded Cap.valid group total

private theorem check88 : Cap.valid ⟨-66605963161724,-36458006122,-20925069686,1060257556⟩ (group 88 2) := by
  decide +kernel

theorem bound90 : Recorded 90 ⟨-2873285814791546,-104837207727502,-93337499103678,-4523102202910⟩ :=
  advance bound88 check88

private theorem check90 : Cap.valid ⟨-13933834060369,-4211161694,-649488766,1002601684⟩ (group 90 2) := by
  decide +kernel

theorem bound92 : Recorded 92 ⟨-2887219648851915,-104841418889196,-93338148592444,-4522099601226⟩ :=
  advance bound90 check90

private theorem check92 : Cap.valid ⟨-384654892029,-1028379862,990788154,1000007831⟩ (group 92 2) := by
  decide +kernel

theorem bound94 : Recorded 94 ⟨-2887604303743944,-104842447269058,-93337157804290,-4521099593395⟩ :=
  advance bound92 check92

private theorem check94 : Cap.valid ⟨995358333,-1000000048,1000000010,1000000004⟩ (group 94 2) := by
  decide +kernel

theorem bound96 : Recorded 96 ⟨-2887603308385611,-104843447269106,-93336157804280,-4520099593391⟩ :=
  advance bound94 check94

end Submission.Lib.CliffordNegative
