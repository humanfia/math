import Submission.Obl.Clifford__triangleSliceInner.Taylor.Verify
import Submission.Obl.Clifford__triangleSliceInner.Targets

/-! # Interior inequalities for the twenty radial pieces

The checks are independent. Running them sequentially caps the memory
used by the kernel for the bivariate Taylor models. -/

namespace Submission.Obl.Clifford__triangleSliceInner
open Road Taylor

set_option Elab.async false
set_option maxHeartbeats 2000000

theorem check00 : Taylor.pass verify f00 (Road.inner[0]'(by decide)) w00 := by
  decide +kernel

theorem check01 : Taylor.pass verify f01 (Road.inner[1]'(by decide)) w01 := by
  decide +kernel

theorem check02 : Taylor.pass verify f02 (Road.inner[2]'(by decide)) w02 := by
  decide +kernel

theorem check03 : Taylor.pass verify f03 (Road.inner[3]'(by decide)) w03 := by
  decide +kernel

theorem check04 : Taylor.pass verify f04 (Road.inner[4]'(by decide)) w04 := by
  decide +kernel

theorem check05 : Taylor.pass verify f05 (Road.inner[5]'(by decide)) w05 := by
  decide +kernel

theorem check06 : Taylor.pass verify f06 (Road.inner[6]'(by decide)) w06 := by
  decide +kernel

theorem check07 : Taylor.pass verify f07 (Road.inner[7]'(by decide)) w07 := by
  decide +kernel

theorem check08 : Taylor.pass verify f08 (Road.inner[8]'(by decide)) w08 := by
  decide +kernel

theorem check09 : Taylor.pass verify f09 (Road.inner[9]'(by decide)) w09 := by
  decide +kernel

theorem check10 : Taylor.pass verify f10 (Road.inner[10]'(by decide)) w10 := by
  decide +kernel

theorem check11 : Taylor.pass verify f11 (Road.inner[11]'(by decide)) w11 := by
  decide +kernel

theorem check12 : Taylor.pass verify f12 (Road.inner[12]'(by decide)) w12 := by
  decide +kernel

theorem check13 : Taylor.pass verify f13 (Road.inner[13]'(by decide)) w13 := by
  decide +kernel

theorem check14 : Taylor.pass verify f14 (Road.inner[14]'(by decide)) w14 := by
  decide +kernel

theorem check15 : Taylor.pass verify f15 (Road.inner[15]'(by decide)) w15 := by
  decide +kernel

theorem check16 : Taylor.pass verify f16 (Road.inner[16]'(by decide)) w16 := by
  decide +kernel

theorem check17 : Taylor.pass verify f17 (Road.inner[17]'(by decide)) w17 := by
  decide +kernel

theorem check18 : Taylor.pass verify f18 (Road.inner[18]'(by decide)) w18 := by
  decide +kernel

theorem check19 : Taylor.pass verify f19 (Road.inner[19]'(by decide)) w19 := by
  decide +kernel

theorem all_inside : Inside innerFrames Road.inner :=
  List.Forall₂.cons (interior_of_pass valid w00 check00) <|
  List.Forall₂.cons (interior_of_pass valid w01 check01) <|
  List.Forall₂.cons (interior_of_pass valid w02 check02) <|
  List.Forall₂.cons (interior_of_pass valid w03 check03) <|
  List.Forall₂.cons (interior_of_pass valid w04 check04) <|
  List.Forall₂.cons (interior_of_pass valid w05 check05) <|
  List.Forall₂.cons (interior_of_pass valid w06 check06) <|
  List.Forall₂.cons (interior_of_pass valid w07 check07) <|
  List.Forall₂.cons (interior_of_pass valid w08 check08) <|
  List.Forall₂.cons (interior_of_pass valid w09 check09) <|
  List.Forall₂.cons (interior_of_pass valid w10 check10) <|
  List.Forall₂.cons (interior_of_pass valid w11 check11) <|
  List.Forall₂.cons (interior_of_pass valid w12 check12) <|
  List.Forall₂.cons (interior_of_pass valid w13 check13) <|
  List.Forall₂.cons (interior_of_pass valid w14 check14) <|
  List.Forall₂.cons (interior_of_pass valid w15 check15) <|
  List.Forall₂.cons (interior_of_pass valid w16 check16) <|
  List.Forall₂.cons (interior_of_pass valid w17 check17) <|
  List.Forall₂.cons (interior_of_pass valid w18 check18) <|
  List.Forall₂.cons (interior_of_pass valid w19 check19) <|
  List.Forall₂.nil

end Submission.Obl.Clifford__triangleSliceInner
