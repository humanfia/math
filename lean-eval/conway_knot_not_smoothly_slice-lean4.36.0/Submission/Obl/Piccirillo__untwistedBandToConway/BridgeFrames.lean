import Submission.Obl.Piccirillo__untwistedBandToConway.Endpoints
import Submission.Obl.Piccirillo__untwistedBandToConway.TriangleCertificate

namespace Submission.Obl.Piccirillo__untwistedBandToConway.Bridge

open Submission.Obl.Piccirillo__spliceFramesOfTorusBand (Vertex Vec)

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

/-- Extra vertices used by the empty-triangle edits. -/
private def extra : List Vertex := [
  point4 (-8321883190) (-5098387426) (-16775210699) 10000000000,
  point4 (-570809766) 2433020056 (-5021417047) 5000000000,
  point4 (-10641138594) (-21360803092) 29311419949 20000000000,
  point4 (-6208583928) (-7791341887) (-12406216757) 10000000000,
  point4 7100313474 34266503433 (-5889110) 10000000000,
  point4 1414598146 (-5269058926) 5319685145 5000000000,
  point4 6490907224 8113019473 (-9300090061) 10000000000,
  point4 (-433157322) 413449972 7081548955 5000000000,
  point4 5878204904 (-13796591159) 4890223151 10000000000,
  point4 (-10972040370) (-9245582442) (-13230087405) 10000000000,
  point4 11778527654 13059138168 18472128141 20000000000,
  point4 2143787326 (-31453343888) 11127518631 15000000000,
  point4 (-5743678502) (-10590221534) 8248831533 30000000000,
  point4 2800093814 (-11662889777) 203202299 5000000000,
  point4 (-1227435614) 3395660023 (-26143566351) 9000000000,
  point4 (-5111475518) 29484553309 29176530717 45000000000,
  point4 (-425244688854238) (-581734665459703) 633789392881461 2359296000000000,
  point4 (-8677234834) 49429667882 54921957891 90000000000,
  point4 5317224476370374 7658951306914838 8720109892312719 23592960000000000,
  point4 25954046522 37201362794 36159736497 90000000000,
  point4 5328898927 6677574559 (-15974739483) 11250000000,
  point4 5477878126 47579936986 237294363 18000000000,
  point4 (-96320032066) (-134987185252) 1420416699 90000000000,
  point4 (-10497950878) 10713871694 (-5563055403) 30000000000,
  point4 (-15249555406) 110633945408 (-42457076571) 90000000000]

def vertex (k : ℕ) : Vertex := extra.getD k ⟨⟨0,0,0⟩,0⟩

/-- Integer normals shared by the triangle certificates, in order of use frequency. -/
private def normals0 : List Vec := [
  Vec.mk (-1) 0 0, Vec.mk 0 0 1, Vec.mk 0 1 0, Vec.mk 0 (-1) 0, Vec.mk 0 0 (-1), Vec.mk 1 0 0, Vec.mk (-1) 0 1, Vec.mk (-1) 1 0, Vec.mk 0 (-1) (-1), Vec.mk 1 1 (-1), Vec.mk 0 (-1) 1, Vec.mk 0 1 1, Vec.mk 0 1 (-1), Vec.mk 1 (-1) 0, Vec.mk 3 (-1) 0, Vec.mk (-1) (-1) 1, Vec.mk (-2) 1 1, Vec.mk (-2) 0 (-1), Vec.mk 2 0 1, Vec.mk 1 0 1, Vec.mk 1 0 (-1), Vec.mk (-1) (-1) 0, Vec.mk 2 (-1) 1, Vec.mk 2 (-1) (-1), Vec.mk (-3) 1 0, Vec.mk 7 (-5) (-2), Vec.mk (-15) (-1) (-11), Vec.mk (-2) 1 0, Vec.mk (-3) 1 1, Vec.mk 63 (-5) (-32), Vec.mk (-2) 1 2, Vec.mk (-7) 1 0, Vec.mk 255 55 98, Vec.mk 6 (-5) (-7), Vec.mk (-15) 10 2, Vec.mk (-1) (-7) (-1), Vec.mk 15 1 10, Vec.mk (-3) 1 (-1), Vec.mk 14 (-15) 0, Vec.mk 56 (-63) (-2)]
private def normals1 : List Vec := [
  Vec.mk (-63) 40 19, Vec.mk 255 (-60) (-149), Vec.mk 7 1 1, Vec.mk (-15) (-2) (-8), Vec.mk 63 25 (-52), Vec.mk 7 5 (-15), Vec.mk 7 (-3) (-1), Vec.mk (-1) 0 (-1), Vec.mk (-7) (-1) (-5), Vec.mk (-7) 2 6, Vec.mk 255 (-56) (-131), Vec.mk 4095 (-276) (-887), Vec.mk (-6) 5 7, Vec.mk (-4095) (-1496) 3432, Vec.mk (-1) 1 (-1), Vec.mk 255 (-167) (-70), Vec.mk (-7) (-5) 15, Vec.mk (-2) 1 (-1), Vec.mk 2645 (-4095) 873, Vec.mk 5 (-7) 1, Vec.mk 15 2 8, Vec.mk 1 (-1) 1, Vec.mk 15 (-3) (-7), Vec.mk 15 (-10) (-4), Vec.mk (-63) 5 32, Vec.mk 8 (-10) (-63), Vec.mk (-33) 11 63, Vec.mk 63 (-7) (-33), Vec.mk 63 (-7) (-31), Vec.mk (-63) 7 31, Vec.mk (-1) 3 (-1), Vec.mk 4 (-6) 15, Vec.mk 7 (-5) (-1), Vec.mk 134 (-44) (-255), Vec.mk 1 (-1) (-1), Vec.mk 0 (-1) 7, Vec.mk (-1) 15 (-1), Vec.mk (-239) 47 255, Vec.mk (-7) 1 1, Vec.mk (-7) 1 2]
private def normals2 : List Vec := [
  Vec.mk 7 0 1]

private def normal (k : ℕ) : Vec :=
  let table := match k / 40 with
    | 0 => normals0
    | 1 => normals1
    | _ => normals2
  table.getD (k % 40) ⟨0,0,0⟩

private def triangle (edit : LabelEdit) (h : ℕ) (walls : List ℕ) : Certificate :=
  ⟨edit, normal h, walls.map normal⟩

/- Each label list is a checkpoint in cyclic order. -/
def labels0 : Labels := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
def frame0 := drawing vertex labels0
def labels8 : Labels := [0, 14, 1, 17, 2, 12, 3, 4, 5, 11, 6, 15, 13, 8, 9, 16, 10]
def frame8 := drawing vertex labels8
def labels16 : Labels := [0, 14, 17, 12, 3, 4, 18, 11, 20, 15, 13, 9, 16, 19, 10]
def frame16 := drawing vertex labels16
def labels24 : Labels := [23, 0, 14, 17, 12, 3, 21, 11, 20, 15, 13, 22, 19]
def frame24 := drawing vertex labels24
def labels27 : Labels := [23, 14, 17, 12, 24, 21, 11, 20, 15, 13, 22, 19]
def frame27 := drawing vertex labels27

/- Each edit lists its increasing height and one supporting plane per complementary edge. -/
def edits0 : List Certificate := [
  triangle (.insert 6 11) 4 [0, 0, 0, 31, 11, 7, 32, 33, 16, 16],
  triangle (.insert 3 12) 4 [7, 34, 7, 5, 5, 5, 2, 5, 35, 7, 7],
  triangle (.insert 10 13) 5 [0, 0, 0, 0, 4, 36, 15, 17, 2, 9, 12, 12],
  triangle (.insert 1 14) 2 [1, 1, 6, 6, 1, 3, 1, 1, 1, 3, 3, 6, 6],
  triangle (.insert 10 15) 3 [0, 0, 0, 0, 0, 37, 18, 3, 8, 3, 3, 3, 38, 39],
  triangle (.insert 15 16) 1 [4, 7, 40, 6, 13, 12, 41, 3, 23, 2, 6, 10, 3, 3, 9],
  triangle (.erase 11) 3 [0, 0, 0, 0, 0, 4, 42, 15, 43, 2, 5, 44, 0, 45, 9],
  triangle (.insert 3 17) 1 [4, 4, 14, 46, 24, 5, 5, 5, 2, 18, 3, 8, 25, 14, 25]]
def edits8 : List Certificate := [
  triangle (.erase 2) 1 [0, 1, 0, 0, 24, 5, 3, 5, 2, 19, 3, 3, 0, 10, 13],
  triangle (.erase 3) 8 [4, 12, 4, 4, 5, 5, 5, 2, 18, 3, 8, 4, 20, 20],
  triangle (.insert 6 18) 3 [0, 0, 0, 0, 4, 3, 8, 47, 48, 3, 21, 0, 49, 50],
  triangle (.erase 7) 3 [0, 0, 0, 0, 4, 4, 51, 2, 26, 5, 20, 0, 16, 9],
  triangle (.erase 11) 2 [4, 2, 2, 2, 2, 2, 6, 52, 2, 53, 2, 2, 2],
  triangle (.insert 13 19) 1 [4, 7, 6, 0, 4, 54, 55, 8, 2, 56, 3, 0, 9],
  triangle (.insert 9 20) 0 [0, 3, 3, 0, 57, 19, 3, 58, 21, 3, 0, 3, 19, 59],
  triangle (.erase 8) 4 [0, 0, 0, 0, 27, 11, 28, 27, 60, 8, 0, 11, 11, 28]]
def edits16 : List Certificate := [
  triangle (.insert 6 21) 0 [0, 0, 0, 0, 4, 0, 8, 17, 21, 3, 0, 61, 1, 62],
  triangle (.insert 12 22) 0 [4, 2, 1, 2, 2, 2, 2, 1, 11, 2, 1, 2, 1, 1, 2],
  triangle (.erase 13) 2 [4, 2, 1, 63, 12, 2, 2, 1, 5, 2, 5, 3, 1, 1, 9],
  triangle (.erase 5) 1 [4, 14, 1, 10, 1, 1, 22, 22, 1, 3, 1, 1, 1, 64],
  triangle (.erase 6) 0 [0, 0, 0, 0, 4, 65, 17, 26, 8, 0, 66, 67, 68],
  triangle (.erase 13) 9 [4, 7, 6, 13, 29, 69, 23, 70, 15, 3, 6, 15],
  triangle (.erase 11) 1 [4, 7, 71, 72, 4, 73, 74, 2, 75, 3, 7],
  triangle (.insert 0 23) 0 [4, 76, 6, 13, 29, 77, 13, 2, 10, 3, 10]]
def edits24 : List Certificate := [
  triangle (.insert 6 24) 1 [78, 4, 14, 1, 10, 1, 14, 22, 1, 3, 1, 6],
  triangle (.erase 5) 7 [79, 4, 5, 1, 2, 5, 5, 5, 5, 3, 30, 30],
  triangle (.erase 1) 4 [2, 1, 80, 2, 1, 5, 2, 1, 3, 1, 1]]

end Submission.Obl.Piccirillo__untwistedBandToConway.Bridge
