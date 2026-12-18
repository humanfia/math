import Submission.Obl.Clifford__triangleSliceInner.Taylor.Verify
import Submission.Obl.Clifford__triangleSliceOuter.Taylor.Tiles
import Submission.Obl.Clifford__triangleSliceInner.Targets
import Submission.Obl.Clifford__triangleSliceOuter.Fields

/-! # Outer slice verification

Each check verifies coverage of the whole transformed interval and all
angular subintervals as well as positivity. Run sequentially to limit the
number of intermediate polynomial models held in memory at once.
-/

open Submission.Obl.Clifford__triangleSliceOuter.Road
open Submission.Obl.Clifford__triangleSliceInner.Road
open Submission.Obl.Clifford__triangleSliceInner.Taylor
namespace Submission.Obl.Clifford__triangleSliceOuter.Taylor

set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 2048

theorem tile36 : pass verify f36 outer[0] w36 := by decide +kernel
theorem tile37 : pass verify f37 outer[1] w37 := by decide +kernel
theorem tile38 : pass verify f38 outer[2] w38 := by decide +kernel
theorem tile39 : pass verify f39 outer[3] w39 := by decide +kernel
theorem tile40 : pass verify f40 outer[4] w40 := by decide +kernel
theorem tile41 : pass verify f41 outer[5] w41 := by decide +kernel
theorem tile42 : pass verify f42 outer[6] w42 := by decide +kernel
theorem tile43 : pass verify f43 outer[7] w43 := by decide +kernel
theorem tile44 : pass verify f44 outer[8] w44 := by decide +kernel
theorem tile45 : pass verify f45 outer[9] w45 := by decide +kernel
theorem tile46 : pass verify f46 outer[10] w46 := by decide +kernel
theorem tile47 : pass verify f47 outer[11] w47 := by decide +kernel
theorem tile48 : pass verify f48 outer[12] w48 := by decide +kernel
theorem tile49 : pass verify f49 outer[13] w49 := by decide +kernel


theorem all_inside : Inside outerFrames outer := by
  unfold Inside outerFrames outer
  refine .cons (interior_of_pass valid w36 tile36) ?_
  refine .cons (interior_of_pass valid w37 tile37) ?_
  refine .cons (interior_of_pass valid w38 tile38) ?_
  refine .cons (interior_of_pass valid w39 tile39) ?_
  refine .cons (interior_of_pass valid w40 tile40) ?_
  refine .cons (interior_of_pass valid w41 tile41) ?_
  refine .cons (interior_of_pass valid w42 tile42) ?_
  refine .cons (interior_of_pass valid w43 tile43) ?_
  refine .cons (interior_of_pass valid w44 tile44) ?_
  refine .cons (interior_of_pass valid w45 tile45) ?_
  refine .cons (interior_of_pass valid w46 tile46) ?_
  refine .cons (interior_of_pass valid w47 tile47) ?_
  refine .cons (interior_of_pass valid w48 tile48) ?_
  refine .cons (interior_of_pass valid w49 tile49) ?_
  exact .nil

end Submission.Obl.Clifford__triangleSliceOuter.Taylor
