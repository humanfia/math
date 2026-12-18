import Mathlib
import ChallengeDeps
import Submission.Lib.CliffordAngular
import Submission.Lib.CliffordEnergy
import Submission.Lib.CliffordSlice
import Submission.Lib.CliffordTriangle
import Submission.Lib.CliffordWindow
import Submission.Obl.Clifford__triangleSliceMiddle.Taylor.Even
import Submission.Obl.Clifford__triangleSliceMiddle.Taylor.Odd

/-!
# A radial multiplier on the middle interval

The comparison and gluing lemmas come from the inner interval.
The multiplier has sixteen rational cubic pieces. The scalar inequality
on each piece and the matching conditions are checked in Route. The
angular comparison uses the polynomial fields from Fields. At fixed
radius, the boundary and interior tests imply the desired slice estimate
by integration of a flux involving the running moment.
-/

namespace Submission.Obl.Clifford__triangleSliceMiddle
open Road Taylor
open Submission.Obl.Clifford__triangleSliceInner.Road Submission.Obl.Clifford__triangleSliceInner.Taylor

theorem interior_checks : Inside middleFrames middle :=
  List.Forall₂.cons (interior_of_pass valid w20 check20) <|
  List.Forall₂.cons (interior_of_pass valid w21 check21) <|
  List.Forall₂.cons (interior_of_pass valid w22 check22) <|
  List.Forall₂.cons (interior_of_pass valid w23 check23) <|
  List.Forall₂.cons (interior_of_pass valid w24 check24) <|
  List.Forall₂.cons (interior_of_pass valid w25 check25) <|
  List.Forall₂.cons (interior_of_pass valid w26 check26) <|
  List.Forall₂.cons (interior_of_pass valid w27 check27) <|
  List.Forall₂.cons (interior_of_pass valid w28 check28) <|
  List.Forall₂.cons (interior_of_pass valid w29 check29) <|
  List.Forall₂.cons (interior_of_pass valid w30 check30) <|
  List.Forall₂.cons (interior_of_pass valid w31 check31) <|
  List.Forall₂.cons (interior_of_pass valid w32 check32) <|
  List.Forall₂.cons (interior_of_pass valid w33 check33) <|
  List.Forall₂.cons (interior_of_pass valid w34 check34) <|
  List.Forall₂.cons (interior_of_pass valid w35 check35) <|
  List.Forall₂.nil

end Submission.Obl.Clifford__triangleSliceMiddle

open Submission.Obl.Clifford__triangleSliceMiddle
open Submission.Obl.Clifford__triangleSliceInner.Road (sufficient targets_of_inside)

theorem Submission.Clifford.triangleSliceMiddle : ∀ A : Submission.Lib.CliffordAngular.Angular.Function2, Submission.Lib.CliffordTriangle.Triangle.Data A → Submission.Lib.CliffordWindow.Window A → Submission.Lib.CliffordSlice.Certificate A (79/200) (39/50) := by
  intro A ha hw
  exact sufficient Road.middle_checked (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (targets_of_inside ha hw Road.middle_edges interior_checks)
