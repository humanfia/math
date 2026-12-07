import Submission.QuarticCertificateM2

namespace Submission.QuarticCases

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem arithmeticCandidates_m1_good :
    (arithmeticCandidatesFor (-1)).all candidateGood = true := by
  decide

end Submission.QuarticCases
