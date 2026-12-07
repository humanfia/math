import Submission.QuarticCertificateThree

namespace Submission.QuarticCases

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem arithmeticCandidates_4_good :
    (arithmeticCandidatesFor (4)).all candidateGood = true := by
  decide

end Submission.QuarticCases
