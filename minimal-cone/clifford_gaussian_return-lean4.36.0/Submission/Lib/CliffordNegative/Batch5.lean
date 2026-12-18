import Submission.Lib.CliffordNegative.Batch4

/-! # Upper and lower bounds through radial interval 48 of 96 -/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000
namespace Submission.Lib.CliffordNegative
attribute [local irreducible] Recorded Cap.valid group total

private theorem check40 : Cap.valid ⟨-17044988639170,-3990961578638,-3656895184842,-366254438301⟩ (group 40 2) := by
  decide +kernel

theorem bound42 : Recorded 42 ⟨-72036138348790,-24400346994445,-21888167161127,-4287330320680⟩ :=
  advance bound40 check40

private theorem check42 : Cap.valid ⟨-20879538635339,-4329669014102,-3965151997324,-318141186132⟩ (group 42 2) := by
  decide +kernel

theorem bound44 : Recorded 44 ⟨-92915676984129,-28730016008547,-25853319158451,-4605471506812⟩ :=
  advance bound42 check42

private theorem check44 : Cap.valid ⟨-25257681347309,-4623866954078,-4230836050628,-263785294356⟩ (group 44 2) := by
  decide +kernel

theorem bound46 : Recorded 46 ⟨-118173358331438,-33353882962625,-30084155209079,-4869256801168⟩ :=
  advance bound44 check44

private theorem check46 : Cap.valid ⟨-30182838686143,-4862334091260,-4442983294868,-205602259451⟩ (group 46 2) := by
  decide +kernel

theorem bound48 : Recorded 48 ⟨-148356197017581,-38216217053885,-34527138503947,-5074859060619⟩ :=
  advance bound46 check46

end Submission.Lib.CliffordNegative
