import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.MotionSections
import Submission.Lib.KirbyMovieChecks.PolygonChecks
import Submission.Obl.Piccirillo__untwistedBandToConway.BandFrames
import Submission.Obl.Piccirillo__untwistedBandToConway.BraidFrames
import Submission.Obl.Piccirillo__untwistedBandToConway.BridgeFrames

namespace Submission.Obl.Piccirillo__untwistedBandToConway

open Submission.Lib.KirbyBands Submission.Lib.KirbyMovieChecks
open Submission.Obl.Piccirillo__spliceFramesOfTorusBand (Section section_rotate prepare_motion)
open Submission.Obl.Piccirillo__spliceFramesOfTorusBand.AffineKnotMovie (Row)

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

/- In each pair the first row rescales and shears the target coordinate, and the
second adds the contribution from the other coordinate. The diagonal factors
are positive, so all the rows give uncolored isotopies. -/
private def bandRows : List Row := [
    ⟨0, 1, 770059/1000000, 188267/125000, -734561/500000⟩,
    ⟨0, 2, 1, 4772843/1000000, 0⟩,
    ⟨1, 0, 3442938645567/770059000000, -518268/770059, -6766215819/1540118000⟩,
    ⟨1, 2, 1, 461056932011/385029500000, 0⟩,
    ⟨2, 0, 25361935963630671459/1147646215189000000, -4246887115019/1147646215189, 254258420185214933/1147646215189000000⟩,
    ⟨2, 1, 1, 1792756460202/1147646215189, 0⟩,
    ⟨0, 1, 84946914609968498954/76085807890892014377, 11496890420347896674/8453978654543557153, -21553403596629533560872823/38042903945446007188500000⟩,
    ⟨0, 2, 1, 263903682196150169812/76085807890892014377, 0⟩,
    ⟨1, 0, 228146359972650387564/42473457304984249477, -49471181862150954276/42473457304984249477, -121611983948425074363008587/42473457304984249477000000⟩,
    ⟨1, 2, 1, 102102238539134681927/42473457304984249477, 0⟩,
    ⟨2, 0, 723632546426251293961/57036589993162596891, -112002247286351659889/38024393328775064594, 35830046593075202920429129/57036589993162596891000000⟩,
    ⟨2, 1, 1, 64751202844635464122/57036589993162596891, 0⟩]

theorem band_simple : Simple Band.frame0 := simple_of_test (by decide +kernel)

theorem band_positioned : Section Band.frame0 Bridge.frame0 :=
  prepare_motion (section_rotate Band.frame0 4) band_simple
    bandRows (by decide +kernel) true (by decide +kernel) (simple_of_test (by decide +kernel))

private def braidRows : List Row := [
    ⟨0, 1, 1/500000, -67139/500000, 2270041/125000⟩,
    ⟨0, 2, 1, 1782697/500000, 0⟩,
    ⟨2, 0, 4267798537891/1000000, -2394013/2, 1086901642701/50000⟩,
    ⟨2, 1, 1, -80365951069/500000, 0⟩,
    ⟨1, 0, 2867170896686295133/4267798537891000000, 6499384145255/8535597075782, -19117376808772487/9526336022078125⟩,
    ⟨1, 2, 1, 6372966128542/4267798537891, 0⟩]

theorem braid_positioned : Section Braid.frame0 Bridge.frame27 :=
  prepare_motion (section_rotate Braid.frame0 2) (simple_of_test (by decide +kernel))
    braidRows (by decide +kernel) true (by decide +kernel) (simple_of_test (by decide +kernel))

end Submission.Obl.Piccirillo__untwistedBandToConway
