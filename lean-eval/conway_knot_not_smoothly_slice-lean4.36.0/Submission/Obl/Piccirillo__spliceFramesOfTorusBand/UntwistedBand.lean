import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.IntegerMovie
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.BandCoordinates

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.UntwistedBand

set_option maxRecDepth 65536
set_option maxHeartbeats 0

def vertices : List Vertex := [
  ⟨⟨57260,131555,-37422⟩,124999⟩,
  ⟨⟨3754696,8835554,-2640075⟩,8393499⟩,
  ⟨⟨2895946,6959679,-1889775⟩,6705999⟩,
  ⟨⟨3222392,16714233,0⟩,16786999⟩,
  ⟨⟨1504892,16307233,2513100⟩,13411999⟩,
  ⟨⟨60,107725,25842⟩,74999⟩,
  ⟨⟨18166,5045834,1403775⟩,3375999⟩,
  ⟨⟨42916,5953959,678075⟩,3563499⟩,
  ⟨⟨159332,12214543,0⟩,6751999⟩,
  ⟨⟨208832,11705543,-1338900⟩,7126999⟩,
  ⟨⟨141166,4922834,-1291275⟩,3375999⟩,
  ⟨⟨165916,4715209,-790575⟩,3563499⟩,
  ⟨⟨405332,7664293,0⟩,6751999⟩,
  ⟨⟨454832,8824293,888900⟩,7126999⟩,
  ⟨⟨1660,31775,4122⟩,24999⟩,
  ⟨⟨225184,1890191,544275⟩,1410249⟩,
  ⟨⟨253184,1782941,245625⟩,1222749⟩,
  ⟨⟨3008420,18050660,1336479⟩,12033749⟩,
  ⟨⟨1300361,3931264,0⟩,2820499⟩,
  ⟨⟨914611,3069264,-709800⟩,2445499⟩,
  ⟨⟨1125920,3760660,-887229⟩,3006249⟩,
  ⟨⟨629684,1485691,-656775⟩,1410249⟩,
  ⟨⟨657684,786941,-133125⟩,1222749⟩,
  ⟨⟨1663868,1378507,0⟩,2820499⟩,
  ⟨⟨5746545,5716910,2804271⟩,8604999⟩,
  ⟨⟨2088861,1451264,1159800⟩,2445499⟩,
  ⟨⟨5580,3580,3117⟩,6249⟩,
  ⟨⟨339893,196732,188025⟩,357749⟩,
  ⟨⟨637893,220732,64125⟩,482749⟩,
  ⟨⟨116629,30496,0⟩,79499⟩,
  ⟨⟨9150,2390,-27⟩,6249⟩,
  ⟨⟨8291519,3324356,-1908300⟩,7091999⟩,
  ⟨⟨3678072,2297178,-1803375⟩,3983499⟩,
  ⟨⟨1465755,1398490,-545469⟩,2164999⟩,
  ⟨⟨2325161,1979964,-455475⟩,3545999⟩,
  ⟨⟨4890322,3835803,0⟩,7966999⟩,
  ⟨⟨1290274,2075601,986100⟩,2363999⟩,
  ⟨⟨490735,883530,450993⟩,932499⟩,
  ⟨⟨2119072,3856178,2065875⟩,3983499⟩,
  ⟨⟨2769697,4000678,192975⟩,3545999⟩,
  ⟨⟨204549,299076,0⟩,256999⟩,
  ⟨⟨8028305,29385890,-9029091⟩,22721249⟩,
  ⟨⟨2311822,8429053,-4008300⟩,7091999⟩,
  ⟨⟨1275911,4699339,-2328375⟩,3983499⟩,
  ⟨⟨19370,71065,-32772⟩,62499⟩,
  ⟨⟨0,1615,-423⟩,1249⟩,
  ⟨⟨-1460,3020,-831⟩,3749⟩,
  ⟨⟨-141,114,-3⟩,249⟩,
  ⟨⟨-297,208,0⟩,499⟩,
  ⟨⟨-3045,0,624⟩,2499⟩,
  ⟨⟨-705,-1090,639⟩,1249⟩,
  ⟨⟨-228,-517,288⟩,499⟩,
  ⟨⟨-104,-271,147⟩,249⟩,
  ⟨⟨0,-2135,423⟩,1249⟩,
  ⟨⟨272,-223,3⟩,249⟩,
  ⟨⟨584,-411,0⟩,499⟩,
  ⟨⟨6410,-545,-609⟩,3749⟩,
  ⟨⟨4455,0,-624⟩,2499⟩,
  ⟨⟨1795,3910,-2109⟩,3749⟩,
  ⟨⟨228,527,-288⟩,499⟩,
  ⟨⟨104,271,-147⟩,249⟩,
  ⟨⟨19870,70815,-33072⟩,62499⟩,
  ⟨⟨1304661,4670589,-2329425⟩,3983499⟩,
  ⟨⟨2362322,8376803,-4012500⟩,7091999⟩,
  ⟨⟨8163305,29115890,-9206841⟩,22721249⟩,
  ⟨⟨6457769,9156356,0⟩,7966999⟩,
  ⟨⟨940649,1316726,63975⟩,1181999⟩,
  ⟨⟨70212,122538,66675⟩,128499⟩,
  ⟨⟨6523305,11198390,5674659⟩,12122499⟩,
  ⟨⟨3921322,6178053,2962500⟩,7091999⟩,
  ⟨⟨4947822,3776553,0⟩,7966999⟩,
  ⟨⟨2350411,1952964,-454425⟩,3545999⟩,
  ⟨⟨16267055,15095890,-5843409⟩,23814999⟩,
  ⟨⟨3735572,2239678,-1804425⟩,3983499⟩,
  ⟨⟨2796923,1074452,-637500⟩,2363999⟩,
  ⟨⟨11818769,2920356,0⟩,7966999⟩,
  ⟨⟨37085,9160,6⟩,24999⟩,
  ⟨⟨645593,212532,64425⟩,482749⟩,
  ⟨⟨346093,190532,187725⟩,357749⟩,
  ⟨⟨11335,6960,6204⟩,12499⟩,
  ⟨⟨2135211,1405664,1161600⟩,2445499⟩,
  ⟨⟨5807295,5595410,2729121⟩,8604999⟩,
  ⟨⟨1689668,1351957,0⟩,2820499⟩,
  ⟨⟨669084,774791,-132675⟩,1222749⟩,
  ⟨⟨642584,1472791,-657225⟩,1410249⟩,
  ⟨⟨1190420,3631660,-975879⟩,3006249⟩,
  ⟨⟨959461,3023664,-711600⟩,2445499⟩,
  ⟨⟨1352711,3879664,0⟩,2820499⟩,
  ⟨⟨3080420,17906660,1416129⟩,12033749⟩,
  ⟨⟨264584,1772291,245175⟩,1222749⟩,
  ⟨⟨238084,1877291,544725⟩,1410249⟩,
  ⟨⟨1860,31525,4062⟩,24999⟩,
  ⟨⟨512832,8765543,887100⟩,7126999⟩,
  ⟨⟨460332,7610043,0⟩,6751999⟩,
  ⟨⟨194916,4686959,-791025⟩,3563499⟩,
  ⟨⟨168666,4895334,-1290825⟩,3375999⟩,
  ⟨⟨266832,11648293,-1337100⟩,7126999⟩,
  ⟨⟨214332,12158793,0⟩,6751999⟩,
  ⟨⟨71916,5924209,678525⟩,3563499⟩,
  ⟨⟨45666,5018334,1403325⟩,3375999⟩,
  ⟨⟨660,106975,25662⟩,74999⟩,
  ⟨⟨1577892,16240983,2529300⟩,13411999⟩,
  ⟨⟨3322392,16607483,0⟩,16786999⟩,
  ⟨⟨2932446,6916429,-1885725⟩,6705999⟩,
  ⟨⟨3804696,8785554,-2644125⟩,8393499⟩,
  ⟨⟨58260,130805,-37122⟩,124999⟩,
  ⟨⟨1510,3230,-912⟩,3124⟩,
  ⟨⟨4115,0,-342⟩,2499⟩,
  ⟨⟨4480,-885,-162⟩,3124⟩,
  ⟨⟨312,-123,-6⟩,249⟩,
  ⟨⟨146,-74,0⟩,124⟩,
  ⟨⟨0,-4035,438⟩,2499⟩,
  ⟨⟨-47,-143,36⟩,124⟩,
  ⟨⟨-104,-271,78⟩,249⟩,
  ⟨⟨-330,-590,174⟩,624⟩,
  ⟨⟨-3385,0,342⟩,2499⟩,
  ⟨⟨-221,94,6⟩,249⟩,
  ⟨⟨-103,52,0⟩,124⟩,
  ⟨⟨-1930,2160,-258⟩,3124⟩,
  ⟨⟨0,3465,-438⟩,2499⟩,
  ⟨⟨47,138,-36⟩,124⟩,
  ⟨⟨104,271,-78⟩,249⟩]

theorem readout : Submission.Lib.ConwayTorusBand.knot 0 = vertices.map Vertex.point := by
  apply BandCoordinates.knot_eq_of_agreement
  unfold BandCoordinates.coordinateAgreement
  decide +kernel

def shortened : List Vertex := [
  ⟨⟨57260,131555,-37422⟩,124999⟩,
  ⟨⟨1504892,16307233,2513100⟩,13411999⟩,
  ⟨⟨141166,4922834,-1291275⟩,3375999⟩,
  ⟨⟨405332,7664293,0⟩,6751999⟩,
  ⟨⟨914611,3069264,-709800⟩,2445499⟩,
  ⟨⟨629684,1485691,-656775⟩,1410249⟩,
  ⟨⟨1663868,1378507,0⟩,2820499⟩,
  ⟨⟨5746545,5716910,2804271⟩,8604999⟩,
  ⟨⟨637893,220732,64125⟩,482749⟩,
  ⟨⟨1465755,1398490,-545469⟩,2164999⟩,
  ⟨⟨2119072,3856178,2065875⟩,3983499⟩,
  ⟨⟨8028305,29385890,-9029091⟩,22721249⟩,
  ⟨⟨-705,-1090,639⟩,1249⟩,
  ⟨⟨4455,0,-624⟩,2499⟩,
  ⟨⟨6457769,9156356,0⟩,7966999⟩,
  ⟨⟨70212,122538,66675⟩,128499⟩,
  ⟨⟨4947822,3776553,0⟩,7966999⟩,
  ⟨⟨2796923,1074452,-637500⟩,2363999⟩,
  ⟨⟨346093,190532,187725⟩,357749⟩,
  ⟨⟨1689668,1351957,0⟩,2820499⟩,
  ⟨⟨642584,1472791,-657225⟩,1410249⟩,
  ⟨⟨1190420,3631660,-975879⟩,3006249⟩,
  ⟨⟨460332,7610043,0⟩,6751999⟩,
  ⟨⟨168666,4895334,-1290825⟩,3375999⟩,
  ⟨⟨1577892,16240983,2529300⟩,13411999⟩,
  ⟨⟨4115,0,-342⟩,2499⟩,
  ⟨⟨-3385,0,342⟩,2499⟩,
  ⟨⟨0,3465,-438⟩,2499⟩]

private def moves0 : List Change := [
  .rotate 120, .erase, .rotate 120, .erase, .rotate 118, .erase,
  .rotate 118, .erase, .rotate 117, .erase, .rotate 115, .erase,
  .rotate 115, .erase, .rotate 114, .erase, .rotate 113, .erase,
  .rotate 112, .erase, .rotate 111, .erase, .rotate 110, .erase,
  .rotate 108, .erase, .rotate 108, .erase, .rotate 107, .erase,
  .rotate 106, .erase]

private def part0 := run vertices moves0

private theorem piece0 : Section (vertices.map Vertex.point) (part0.map Vertex.point) :=
  checked_section (es := moves0) (by decide +kernel)

private def moves1 : List Change := [
  .rotate 105, .erase, .rotate 103, .erase, .rotate 102, .erase,
  .rotate 102, .erase, .rotate 101, .erase, .rotate 99, .erase,
  .rotate 98, .erase, .rotate 98, .erase, .rotate 97, .erase,
  .rotate 96, .erase, .rotate 95, .erase, .rotate 94, .erase,
  .rotate 93, .erase, .rotate 90, .erase, .rotate 90, .erase,
  .rotate 90, .erase]

private def part1 := run part0 moves1

private theorem piece1 : Section (part0.map Vertex.point) (part1.map Vertex.point) :=
  checked_section (es := moves1) (by decide +kernel)

private def moves2 : List Change := [
  .rotate 89, .erase, .rotate 87, .erase, .rotate 87, .erase,
  .rotate 86, .erase, .rotate 84, .erase, .rotate 84, .erase,
  .rotate 83, .erase, .rotate 81, .erase, .rotate 81, .erase,
  .rotate 79, .erase, .rotate 78, .erase, .rotate 78, .erase,
  .rotate 77, .erase, .rotate 76, .erase, .rotate 75, .erase,
  .rotate 74, .erase]

private def part2 := run part1 moves2

private theorem piece2 : Section (part1.map Vertex.point) (part2.map Vertex.point) :=
  checked_section (es := moves2) (by decide +kernel)

private def moves3 : List Change := [
  .rotate 73, .erase, .rotate 71, .erase, .rotate 71, .erase,
  .rotate 70, .erase, .rotate 69, .erase, .rotate 68, .erase,
  .rotate 67, .erase, .rotate 65, .erase, .rotate 65, .erase,
  .rotate 64, .erase, .rotate 63, .erase, .rotate 62, .erase,
  .rotate 61, .erase, .rotate 60, .erase, .rotate 59, .erase,
  .rotate 57, .erase]

private def part3 := run part2 moves3

private theorem piece3 : Section (part2.map Vertex.point) (part3.map Vertex.point) :=
  checked_section (es := moves3) (by decide +kernel)

private def moves4 : List Change := [
  .rotate 57, .erase, .rotate 55, .erase, .rotate 55, .erase,
  .rotate 54, .erase, .rotate 53, .erase, .rotate 51, .erase,
  .rotate 51, .erase, .rotate 50, .erase, .rotate 49, .erase,
  .rotate 47, .erase, .rotate 47, .erase, .rotate 46, .erase,
  .rotate 43, .erase, .rotate 43, .erase, .rotate 42, .erase,
  .rotate 42, .erase]

private def part4 := run part3 moves4

private theorem piece4 : Section (part3.map Vertex.point) (part4.map Vertex.point) :=
  checked_section (es := moves4) (by decide +kernel)

private def moves5 : List Change := [
  .rotate 41, .erase, .rotate 40, .erase, .rotate 39, .erase,
  .rotate 38, .erase, .rotate 36, .erase, .rotate 35, .erase,
  .rotate 35, .erase, .rotate 34, .erase, .rotate 33, .erase,
  .rotate 32, .erase, .rotate 30, .erase, .rotate 30, .erase,
  .rotate 29, .erase, .rotate 23, .erase, .rotate 5]

private def part5 := run part4 moves5

private theorem piece5 : Section (part4.map Vertex.point) (part5.map Vertex.point) :=
  checked_section (es := moves5) (by decide +kernel)

theorem shortening : Section (Submission.Lib.ConwayTorusBand.knot 0) (shortened.map Vertex.point) := by
  rw [readout, ← show part5 = shortened from by decide +kernel]
  exact piece0 |>.comp piece1 |>.comp piece2 |>.comp piece3 |>.comp piece4 |>.comp piece5

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.UntwistedBand
