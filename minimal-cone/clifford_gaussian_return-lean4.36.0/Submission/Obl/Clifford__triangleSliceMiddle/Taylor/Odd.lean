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

private theorem front21 : front verify f21 middle[1] w21 = true := by decide +kernel
private theorem back21 : back verify f21 middle[1] w21 = true := by decide +kernel

theorem check21 : pass verify f21 middle[1] w21 = true :=
  pass_of_halves front21 back21

private theorem front23 : front verify f23 middle[3] w23 = true := by decide +kernel
private theorem back23 : back verify f23 middle[3] w23 = true := by decide +kernel

theorem check23 : pass verify f23 middle[3] w23 = true :=
  pass_of_halves front23 back23

private theorem front25 : front verify f25 middle[5] w25 = true := by decide +kernel
private theorem back25 : back verify f25 middle[5] w25 = true := by decide +kernel

theorem check25 : pass verify f25 middle[5] w25 = true :=
  pass_of_halves front25 back25

private theorem front27 : front verify f27 middle[7] w27 = true := by decide +kernel
private theorem back27 : back verify f27 middle[7] w27 = true := by decide +kernel

theorem check27 : pass verify f27 middle[7] w27 = true :=
  pass_of_halves front27 back27

private theorem front29 : front verify f29 middle[9] w29 = true := by decide +kernel
private theorem back29 : back verify f29 middle[9] w29 = true := by decide +kernel

theorem check29 : pass verify f29 middle[9] w29 = true :=
  pass_of_halves front29 back29

private theorem front31 : front verify f31 middle[11] w31 = true := by decide +kernel
private theorem back31 : back verify f31 middle[11] w31 = true := by decide +kernel

theorem check31 : pass verify f31 middle[11] w31 = true :=
  pass_of_halves front31 back31

private theorem front33 : front verify f33 middle[13] w33 = true := by decide +kernel
private theorem back33 : back verify f33 middle[13] w33 = true := by decide +kernel

theorem check33 : pass verify f33 middle[13] w33 = true :=
  pass_of_halves front33 back33

private theorem front35 : front verify f35 middle[15] w35 = true := by decide +kernel
private theorem back35 : back verify f35 middle[15] w35 = true := by decide +kernel

theorem check35 : pass verify f35 middle[15] w35 = true :=
  pass_of_halves front35 back35

end Submission.Obl.Clifford__triangleSliceMiddle.Taylor
