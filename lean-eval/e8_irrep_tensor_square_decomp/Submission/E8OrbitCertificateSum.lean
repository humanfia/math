import Submission.E8OrbitCertificateSumRow00
import Submission.E8OrbitCertificateSumRow01
import Submission.E8OrbitCertificateSumRow02
import Submission.E8OrbitCertificateSumRow03
import Submission.E8OrbitCertificateSumRow04
import Submission.E8OrbitCertificateSumRow05
import Submission.E8OrbitCertificateSumRow06
import Submission.E8OrbitCertificateSumRow07
import Submission.E8OrbitCertificateSumRow08
import Submission.E8OrbitCertificateSumRow09
import Submission.E8OrbitCertificateSumRow10
import Submission.E8OrbitCertificateSumRow11
import Submission.E8OrbitCertificateSumRow12
import Submission.E8OrbitCertificateSumRow13
import Submission.E8OrbitCertificateSumSplit00
import Submission.E8OrbitCertificateSumSplit01
import Submission.E8OrbitCertificateSumSplit02
import Submission.E8OrbitCertificateSumSplit03
import Submission.E8OrbitCertificateSumSplit04
import Submission.E8OrbitCertificateSumSplit05
import Submission.E8OrbitCertificateSumSplit06
import Submission.E8OrbitCertificateSumSplit07
import Submission.E8OrbitCertificateSumSplit08
import Submission.E8OrbitCertificateSumSplit09
import Submission.E8OrbitCertificateSumSplit10
import Submission.E8OrbitCertificateSumSplit11
import Submission.E8OrbitCertificateSumSplit12
import Submission.E8OrbitCertificateSumArithmetic

namespace Submission.E8OrbitCertificate

open Submission.E8OrbitCertificateSumBase

theorem orbit_sum : E8OrbitData.orbitSum = 779247 := by
  apply orbit_sum_eq_packed.trans
  exact E8OrbitCertificateSumArithmetic.total
    E8OrbitCertificateSumRow00.packed_sum
    E8OrbitCertificateSumRow01.packed_sum
    E8OrbitCertificateSumRow02.packed_sum
    E8OrbitCertificateSumRow03.packed_sum
    E8OrbitCertificateSumRow04.packed_sum
    E8OrbitCertificateSumRow05.packed_sum
    E8OrbitCertificateSumRow06.packed_sum
    E8OrbitCertificateSumRow07.packed_sum
    E8OrbitCertificateSumRow08.packed_sum
    E8OrbitCertificateSumRow09.packed_sum
    E8OrbitCertificateSumRow10.packed_sum
    E8OrbitCertificateSumRow11.packed_sum
    E8OrbitCertificateSumRow12.packed_sum
    E8OrbitCertificateSumRow13.packed_sum
    E8OrbitCertificateSumSplit00.split
    E8OrbitCertificateSumSplit01.split
    E8OrbitCertificateSumSplit02.split
    E8OrbitCertificateSumSplit03.split
    E8OrbitCertificateSumSplit04.split
    E8OrbitCertificateSumSplit05.split
    E8OrbitCertificateSumSplit06.split
    E8OrbitCertificateSumSplit07.split
    E8OrbitCertificateSumSplit08.split
    E8OrbitCertificateSumSplit09.split
    E8OrbitCertificateSumSplit10.split
    E8OrbitCertificateSumSplit11.split
    E8OrbitCertificateSumSplit12.split

end Submission.E8OrbitCertificate
