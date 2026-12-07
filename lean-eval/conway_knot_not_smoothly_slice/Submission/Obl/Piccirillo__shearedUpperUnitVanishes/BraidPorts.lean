-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/BraidPorts.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Braid
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Ports

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes

open Submission.Lib BraidLee LeeSaddles

/-- Six bits per strand store the distance to its next crossing, starting at
the current level. The wire reader checks each distance and endpoint. -/
private def distances : Array ℕ := #[
  567348051333515, 281477158551882, 1031883206921, 11040058815815880, 10754132105236615, 10468189339123782,
  10182246506168325, 9896303672688836, 9610360839475331, 9324418190803010, 9038475358371841, 8752532524896256,
  8466589691412483, 8180646857932866, 7894704026288129, 7608761192812544, 7322818359328793, 7036875525882968,
  6768593597920279, 6482857996608470, 6196918401127317, 5910975619023700, 5660285877105427, 5374756434223826,
  5088817912484497, 4802875112817232, 4516932279628303, 4230989464494542, 3945047771861389, 3659175805337932,
  3430476295975179, 3145084292047050, 2859147917791369, 2573205151678536, 2287262318723079, 2001319485243782,
  1715376652079429, 1429433836421380, 1143492110233795, 857893947875458, 571956499877953, 286013853564928,
  71020081631, 844426139951518, 567348118966621, 281478299926812, 70951907547, 4785075745726618,
  4529987957297241, 4244393016164376, 3958450182685847, 3672507349496918, 3386564533838869, 3100622824428500,
  2814751931646867, 2568597675193170, 2282654859272977, 1996713149862608, 1711117134987919, 1425174301803086,
  1139231486931469, 853289743966668]

private def hops (p : Node braid) : ℕ :=
  ((distances.getD p.1.val 0) >>> (6 * p.2.val)) % 64

/-- Arcs are numbered by their incoming crossing and by the left or right
position there. -/
abbrev BraidArc := Crossing braid × Bool

private def readArc (p : Node braid) : BraidArc :=
  let j : Crossing braid := ⟨(p.1.val + hops p) % 62,Nat.mod_lt _ (by decide)⟩
  (j, p.2.val == braid.word[j].natAbs)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- The complete 62-crossing incidence diagram on 124 arcs. -/
def braidWires : WireReader braid BraidArc where
  arc := readArc
  distance := hops
  repr a := WireReader.upper a.1 a.2
  section_arc := by decide +kernel
  at_zero := by decide +kernel
  step := by
    change ∀ p : Node braid, hops p ≠ 0 →
      ¬ (p.2.val + 1 = braid.word[p.1].natAbs ∨ p.2.val = braid.word[p.1].natAbs) ∧
        hops (nextNode p) < hops p
    decide +kernel
  off := by
    change ∀ p : Node braid,
      ¬ (p.2.val + 1 = braid.word[p.1].natAbs ∨ p.2.val = braid.word[p.1].natAbs) →
        readArc (nextNode p) = readArc p
    decide +kernel

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes
