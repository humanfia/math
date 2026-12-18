import Submission.Lib.CliffordNegative.Batch5

/-! # Upper and lower bounds through radial interval 56 of 96 -/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000
namespace Submission.Lib.CliffordNegative
attribute [local irreducible] Recorded Cap.valid group total

private theorem check48 : Cap.valid ⟨-35625708628557,-5033596260810,-4590198137938,-145883205387⟩ (group 48 2) := by
  decide +kernel

theorem bound50 : Recorded 50 ⟨-183981905646138,-43249813314695,-39117336641885,-5220742266006⟩ :=
  advance bound48 check48

private theorem check50 : Cap.valid ⟨-41658767064774,-5139220894891,-4675518035143,-89184295252⟩ (group 50 2) := by
  decide +kernel

theorem bound52 : Recorded 52 ⟨-225640672710912,-48389034209586,-43792854677028,-5309926561258⟩ :=
  advance bound50 check50

private theorem check52 : Cap.valid ⟨-48423548818907,-5187995677393,-4707214002623,-39044245451⟩ (group 52 2) := by
  decide +kernel

theorem bound54 : Recorded 54 ⟨-274064221529819,-53577029886979,-48500068679651,-5348970806709⟩ :=
  advance bound52 check52

private theorem check54 : Cap.valid ⟨-56012494317036,-5180781552066,-4686304795664,3211817721⟩ (group 54 2) := by
  decide +kernel

theorem bound56 : Recorded 56 ⟨-330076715846855,-58757811439045,-53186373475315,-5345758988988⟩ :=
  advance bound54 check54

end Submission.Lib.CliffordNegative
