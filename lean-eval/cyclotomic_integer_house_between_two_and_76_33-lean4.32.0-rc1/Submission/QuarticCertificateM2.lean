import Submission.QuarticCertificateM3

namespace Submission.QuarticCases

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem arithmeticCandidates_m2_good :
    (arithmeticCandidatesFor (-2)).all candidateGood = true := by
  decide

end Submission.QuarticCases
