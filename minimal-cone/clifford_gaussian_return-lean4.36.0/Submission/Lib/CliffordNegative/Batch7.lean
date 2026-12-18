import Submission.Lib.CliffordNegative.Batch6

/-! # Upper and lower bounds through radial interval 64 of 96 -/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000
namespace Submission.Lib.CliffordNegative
attribute [local irreducible] Recorded Cap.valid group total

private theorem check56 : Cap.valid ⟨-64532719426450,-5118922449080,-4614296474896,41212344418⟩ (group 56 2) := by
  decide +kernel

theorem bound58 : Recorded 58 ⟨-394609435273305,-63876733888125,-57800669950211,-5304546644570⟩ :=
  advance bound56 check56

private theorem check58 : Cap.valid ⟨-74105159455884,-5004013232959,-4492979187599,70296458264⟩ (group 58 2) := by
  decide +kernel

theorem bound60 : Recorded 60 ⟨-468714594729189,-68880747121084,-62293649137810,-5234250186306⟩ :=
  advance bound58 check58

private theorem check60 : Cap.valid ⟨-84860997960648,-4837746732130,-4324292766266,89223725348⟩ (group 60 2) := by
  decide +kernel

theorem bound62 : Recorded 62 ⟨-553575592689837,-73718493853214,-66617941904076,-5145026460958⟩ :=
  advance bound60 check60

private theorem check62 : Cap.valid ⟨-96934346720929,-4621869403724,-4110303214850,98799733393⟩ (group 62 2) := by
  decide +kernel

theorem bound64 : Recorded 64 ⟨-650509939410766,-78340363256938,-70728245118926,-5046226727565⟩ :=
  advance bound62 check62

end Submission.Lib.CliffordNegative
