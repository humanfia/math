import Submission.QuarticCertificateOne

namespace Submission.QuarticCases

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem arithmeticCandidates_2_good :
    (arithmeticCandidatesFor (2)).all candidateGood = true := by
  decide

end Submission.QuarticCases
