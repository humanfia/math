-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageTables.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskTable
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left01
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left02
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left05
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left06
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left09
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left10
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left12
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left13
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left14
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left15
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left16
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left17
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left18
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left19
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left20
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left21
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left22
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left23
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left24
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left25
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left26
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left27
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left28
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left29
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left30
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left31
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right01
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right02
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right05
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right06
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right09
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right10
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right12
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right13
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right14
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right15
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right16
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right17
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right18
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right19
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right20
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right21
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right22
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right23
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right24
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right25
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right26
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right27
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right28
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right29
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right30
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right31

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def reducedAt (r : Bool) (i : Fin 32) : Table :=
  match r,i.val with
  | _,0 => emptyDisk
  | false,1 => left01Reduced
  | false,2 => left02Reduced
  | false,3 => left03Reduced
  | false,4 => left04Reduced
  | false,5 => left05Reduced
  | false,6 => left06Reduced
  | false,7 => left07Reduced
  | false,8 => left08Reduced
  | false,9 => left09Reduced
  | false,10 => left10Reduced
  | false,11 => left11Reduced
  | false,12 => left12Reduced
  | false,13 => left13Reduced
  | false,14 => left14Reduced
  | false,15 => left15Reduced
  | false,16 => left16Reduced
  | false,17 => left17Reduced
  | false,18 => left18Reduced
  | false,19 => left19Reduced
  | false,20 => left20Reduced
  | false,21 => left21Reduced
  | false,22 => left22Reduced
  | false,23 => left23Reduced
  | false,24 => left24Reduced
  | false,25 => left25Reduced
  | false,26 => left26Reduced
  | false,27 => left27Reduced
  | false,28 => left28Reduced
  | false,29 => left29Reduced
  | false,30 => left30Reduced
  | false,_ => left31Reduced
  | true,1 => right01Reduced
  | true,2 => right02Reduced
  | true,3 => right03Reduced
  | true,4 => right04Reduced
  | true,5 => right05Reduced
  | true,6 => right06Reduced
  | true,7 => right07Reduced
  | true,8 => right08Reduced
  | true,9 => right09Reduced
  | true,10 => right10Reduced
  | true,11 => right11Reduced
  | true,12 => right12Reduced
  | true,13 => right13Reduced
  | true,14 => right14Reduced
  | true,15 => right15Reduced
  | true,16 => right16Reduced
  | true,17 => right17Reduced
  | true,18 => right18Reduced
  | true,19 => right19Reduced
  | true,20 => right20Reduced
  | true,21 => right21Reduced
  | true,22 => right22Reduced
  | true,23 => right23Reduced
  | true,24 => right24Reduced
  | true,25 => right25Reduced
  | true,26 => right26Reduced
  | true,27 => right27Reduced
  | true,28 => right28Reduced
  | true,29 => right29Reduced
  | true,30 => right30Reduced
  | true,_ => right31Reduced

def expandedAt (r : Bool) (i : Fin 31) : Table :=
  match r,i.val with
  | false,0 => left01Expanded
  | false,1 => left02Expanded
  | false,2 => left03Expanded
  | false,3 => left04Expanded
  | false,4 => left05Expanded
  | false,5 => left06Expanded
  | false,6 => left07Expanded
  | false,7 => left08Expanded
  | false,8 => left09Expanded
  | false,9 => left10Expanded
  | false,10 => left11Expanded
  | false,11 => left12Expanded
  | false,12 => left13Expanded
  | false,13 => left14Expanded
  | false,14 => left15Expanded
  | false,15 => left16Expanded
  | false,16 => left17Expanded
  | false,17 => left18Expanded
  | false,18 => left19Expanded
  | false,19 => left20Expanded
  | false,20 => left21Expanded
  | false,21 => left22Expanded
  | false,22 => left23Expanded
  | false,23 => left24Expanded
  | false,24 => left25Expanded
  | false,25 => left26Expanded
  | false,26 => left27Expanded
  | false,27 => left28Expanded
  | false,28 => left29Expanded
  | false,29 => left30Expanded
  | false,_ => left31Expanded
  | true,0 => right01Expanded
  | true,1 => right02Expanded
  | true,2 => right03Expanded
  | true,3 => right04Expanded
  | true,4 => right05Expanded
  | true,5 => right06Expanded
  | true,6 => right07Expanded
  | true,7 => right08Expanded
  | true,8 => right09Expanded
  | true,9 => right10Expanded
  | true,10 => right11Expanded
  | true,11 => right12Expanded
  | true,12 => right13Expanded
  | true,13 => right14Expanded
  | true,14 => right15Expanded
  | true,15 => right16Expanded
  | true,16 => right17Expanded
  | true,17 => right18Expanded
  | true,18 => right19Expanded
  | true,19 => right20Expanded
  | true,20 => right21Expanded
  | true,21 => right22Expanded
  | true,22 => right23Expanded
  | true,23 => right24Expanded
  | true,24 => right25Expanded
  | true,25 => right26Expanded
  | true,26 => right27Expanded
  | true,27 => right28Expanded
  | true,28 => right29Expanded
  | true,29 => right30Expanded
  | true,_ => right31Expanded

def crossingAt (r : Bool) (i : Fin 31) : Crossing :=
  match r,i.val with
  | false,0 => left01Crossing
  | false,1 => left02Crossing
  | false,2 => left03Crossing
  | false,3 => left04Crossing
  | false,4 => left05Crossing
  | false,5 => left06Crossing
  | false,6 => left07Crossing
  | false,7 => left08Crossing
  | false,8 => left09Crossing
  | false,9 => left10Crossing
  | false,10 => left11Crossing
  | false,11 => left12Crossing
  | false,12 => left13Crossing
  | false,13 => left14Crossing
  | false,14 => left15Crossing
  | false,15 => left16Crossing
  | false,16 => left17Crossing
  | false,17 => left18Crossing
  | false,18 => left19Crossing
  | false,19 => left20Crossing
  | false,20 => left21Crossing
  | false,21 => left22Crossing
  | false,22 => left23Crossing
  | false,23 => left24Crossing
  | false,24 => left25Crossing
  | false,25 => left26Crossing
  | false,26 => left27Crossing
  | false,27 => left28Crossing
  | false,28 => left29Crossing
  | false,29 => left30Crossing
  | false,_ => left31Crossing
  | true,0 => right01Crossing
  | true,1 => right02Crossing
  | true,2 => right03Crossing
  | true,3 => right04Crossing
  | true,4 => right05Crossing
  | true,5 => right06Crossing
  | true,6 => right07Crossing
  | true,7 => right08Crossing
  | true,8 => right09Crossing
  | true,9 => right10Crossing
  | true,10 => right11Crossing
  | true,11 => right12Crossing
  | true,12 => right13Crossing
  | true,13 => right14Crossing
  | true,14 => right15Crossing
  | true,15 => right16Crossing
  | true,16 => right17Crossing
  | true,17 => right18Crossing
  | true,18 => right19Crossing
  | true,19 => right20Crossing
  | true,20 => right21Crossing
  | true,21 => right22Crossing
  | true,22 => right23Crossing
  | true,23 => right24Crossing
  | true,24 => right25Crossing
  | true,25 => right26Crossing
  | true,26 => right27Crossing
  | true,27 => right28Crossing
  | true,28 => right29Crossing
  | true,29 => right30Crossing
  | true,_ => right31Crossing

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
