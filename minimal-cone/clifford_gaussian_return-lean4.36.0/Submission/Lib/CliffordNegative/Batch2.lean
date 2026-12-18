import Submission.Lib.CliffordNegative.Batch1

/-! # Upper and lower bounds through radial interval 24 of 96 -/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000
namespace Submission.Lib.CliffordNegative
attribute [local irreducible] Recorded Cap.valid group total

private theorem check16 : Cap.valid ⟨-281833905169,-262963784676,-230150412806,-131765567208⟩ (group 16 2) := by
  decide +kernel

theorem bound18 : Recorded 18 ⟨-143786086846,-568532823335,-129699718895,30732985314⟩ :=
  advance bound16 check16

private theorem check18 : Cap.valid ⟨-486318984946,-396972660270,-351888612004,-178290757539⟩ (group 18 2) := by
  decide +kernel

theorem bound20 : Recorded 20 ⟨-630105071792,-965505483605,-481588330899,-147557772225⟩ :=
  advance bound18 check18

private theorem check20 : Cap.valid ⟨-785290186998,-567936718149,-508004260727,-227973952811⟩ (group 20 2) := by
  decide +kernel

theorem bound22 : Recorded 22 ⟨-1415395258790,-1533442201754,-989592591626,-375531725036⟩ :=
  advance bound20 check20

private theorem check22 : Cap.valid ⟨-1207607904914,-778788533734,-701268658438,-278406498421⟩ (group 22 2) := by
  decide +kernel

theorem bound24 : Recorded 24 ⟨-2623003163704,-2312230735488,-1690861250064,-653938223457⟩ :=
  advance bound22 check22

end Submission.Lib.CliffordNegative
