import Submission.Lib.CliffordNegative.Batch3

/-! # Upper and lower bounds through radial interval 40 of 96 -/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000
namespace Submission.Lib.CliffordNegative
attribute [local irreducible] Recorded Cap.valid group total

private theorem check32 : Cap.valid ⟨-6491405595473,-2410656866827,-2204965376385,-446324169297⟩ (group 32 2) := by
  decide +kernel

theorem bound34 : Recorded 34 ⟨-21909903392349,-10755548620947,-9386887926781,-2637177443428⟩ :=
  advance bound32 check32

private theorem check34 : Cap.valid ⟨-8480649726004,-2814783870794,-2577408326738,-446346979455⟩ (group 34 2) := by
  decide +kernel

theorem bound36 : Recorded 36 ⟨-30390553118353,-13570332491741,-11964296253519,-3083524422883⟩ :=
  advance bound34 check34

private theorem check36 : Cap.valid ⟨-10878508130660,-3221377278956,-2951573350468,-432395489238⟩ (group 36 2) := by
  decide +kernel

theorem bound38 : Recorded 38 ⟨-41269061249013,-16791709770697,-14915869603987,-3515919912121⟩ :=
  advance bound36 check36

private theorem check38 : Cap.valid ⟨-13722088460607,-3617675645110,-3315402372298,-405155970258⟩ (group 38 2) := by
  decide +kernel

theorem bound40 : Recorded 40 ⟨-54991149709620,-20409385415807,-18231271976285,-3921075882379⟩ :=
  advance bound38 check38

end Submission.Lib.CliffordNegative
