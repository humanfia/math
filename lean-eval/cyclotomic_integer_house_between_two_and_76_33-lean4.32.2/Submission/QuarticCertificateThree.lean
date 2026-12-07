import Submission.QuarticCertificateTwo

namespace Submission.QuarticCases

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem arithmeticCandidates_3_good :
    (arithmeticCandidatesFor (3)).all candidateGood = true := by
  decide

end Submission.QuarticCases
