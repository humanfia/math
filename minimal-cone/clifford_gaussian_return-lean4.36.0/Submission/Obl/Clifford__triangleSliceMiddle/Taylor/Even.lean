import Submission.Obl.Clifford__triangleSliceInner.Taylor.Verify
import Submission.Obl.Clifford__triangleSliceMiddle.Taylor.Halves
import Submission.Obl.Clifford__triangleSliceMiddle.Taylor.Tiles
import Submission.Obl.Clifford__triangleSliceMiddle.Fields

/-! The two kernel decisions per radial interval together verify
the covering inequalities and all three signs on every box. -/

open Submission.Obl.Clifford__triangleSliceInner.Taylor
open Submission.Obl.Clifford__triangleSliceMiddle.Road
namespace Submission.Obl.Clifford__triangleSliceMiddle.Taylor

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

private theorem front20 : front verify f20 middle[0] w20 = true := by decide +kernel
private theorem back20 : back verify f20 middle[0] w20 = true := by decide +kernel

theorem check20 : pass verify f20 middle[0] w20 = true :=
  pass_of_halves front20 back20

private theorem front22 : front verify f22 middle[2] w22 = true := by decide +kernel
private theorem back22 : back verify f22 middle[2] w22 = true := by decide +kernel

theorem check22 : pass verify f22 middle[2] w22 = true :=
  pass_of_halves front22 back22

private theorem front24 : front verify f24 middle[4] w24 = true := by decide +kernel
private theorem back24 : back verify f24 middle[4] w24 = true := by decide +kernel

theorem check24 : pass verify f24 middle[4] w24 = true :=
  pass_of_halves front24 back24

private theorem front26 : front verify f26 middle[6] w26 = true := by decide +kernel
private theorem back26 : back verify f26 middle[6] w26 = true := by decide +kernel

theorem check26 : pass verify f26 middle[6] w26 = true :=
  pass_of_halves front26 back26

private theorem front28 : front verify f28 middle[8] w28 = true := by decide +kernel
private theorem back28 : back verify f28 middle[8] w28 = true := by decide +kernel

theorem check28 : pass verify f28 middle[8] w28 = true :=
  pass_of_halves front28 back28

private theorem front30 : front verify f30 middle[10] w30 = true := by decide +kernel
private theorem back30 : back verify f30 middle[10] w30 = true := by decide +kernel

theorem check30 : pass verify f30 middle[10] w30 = true :=
  pass_of_halves front30 back30

private theorem front32 : front verify f32 middle[12] w32 = true := by decide +kernel
private theorem back32 : back verify f32 middle[12] w32 = true := by decide +kernel

theorem check32 : pass verify f32 middle[12] w32 = true :=
  pass_of_halves front32 back32

private theorem front34 : front verify f34 middle[14] w34 = true := by decide +kernel
private theorem back34 : back verify f34 middle[14] w34 = true := by decide +kernel

theorem check34 : pass verify f34 middle[14] w34 = true :=
  pass_of_halves front34 back34

end Submission.Obl.Clifford__triangleSliceMiddle.Taylor
