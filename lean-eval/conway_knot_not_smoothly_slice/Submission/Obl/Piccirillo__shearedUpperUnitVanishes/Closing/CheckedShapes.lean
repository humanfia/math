-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/CheckedShapes.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Geometry00
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Geometry01
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Geometry02
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Geometry03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Geometry04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Geometry05
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Geometry06
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Geometry07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Geometry08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Geometry09
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Geometry10
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Geometry11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Geometry12
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Geometry13
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Geometry14
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Geometry15
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Geometry16
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Geometry17
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Geometry18
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Geometry19
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Geometry20
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Geometry21
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Geometry22
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Geometry23
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Geometry24
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Geometry25
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Geometry26
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Geometry27
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Geometry28
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Geometry29
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Geometry30

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

def checkedShapes : List Matchings :=
  shapes00 ++ shapes01 ++ shapes02 ++ shapes03 ++ shapes04 ++ shapes05 ++
  shapes06 ++ shapes07 ++ shapes08 ++ shapes09 ++ shapes10 ++ shapes11 ++
  shapes12 ++ shapes13 ++ shapes14 ++ shapes15 ++ shapes16 ++ shapes17 ++
  shapes18 ++ shapes19 ++ shapes20 ++ shapes21 ++ shapes22 ++ shapes23 ++
  shapes24 ++ shapes25 ++ shapes26 ++ shapes27 ++ shapes28 ++ shapes29 ++
  shapes30

theorem checkedShapes_valid (m : Matchings) (h : m ∈ checkedShapes) : m.check 12 = true := by
  apply (List.all_eq_true (p := fun m : Matchings => m.check 12) (l := checkedShapes)).mp _ m h
  simp only [checkedShapes, List.all_append,
    shapes00_checked, shapes01_checked, shapes02_checked, shapes03_checked, shapes04_checked,
    shapes05_checked, shapes06_checked, shapes07_checked, shapes08_checked, shapes09_checked,
    shapes10_checked, shapes11_checked, shapes12_checked, shapes13_checked, shapes14_checked,
    shapes15_checked, shapes16_checked, shapes17_checked, shapes18_checked, shapes19_checked,
    shapes20_checked, shapes21_checked, shapes22_checked, shapes23_checked, shapes24_checked,
    shapes25_checked, shapes26_checked, shapes27_checked, shapes28_checked, shapes29_checked,
    shapes30_checked, Bool.and_self]

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
