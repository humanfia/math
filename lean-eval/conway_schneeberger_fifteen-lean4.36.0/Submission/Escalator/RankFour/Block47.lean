import Submission.Escalator.RankFour.Basic

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

namespace Submission.Escalator

def rankFourExtensionCodesBlock47 : List ℕ :=
  [23937, 23946, 23955]

def rankFourNormalizationCertificatesBlock47 : List RankFourNormalizationCertificate :=
  [ ⟨5, !![-1, 0, 0, 1; 0, -1, -1, 2; 0, -1, 1, 3; 0, 0, -1, 0]⟩,
    ⟨120, !![-1, 0, 0, 0; 0, -1, 0, 3; 0, 0, 0, -1; 0, 0, -1, 0]⟩,
    ⟨5, !![-1, 0, 0, -1; 0, -1, -1, 2; 0, -1, 1, 3; 0, 0, -1, 0]⟩ ]

theorem rankFourExtensionCodesBlock47_spec :
    rankFourExtensionCodesBlock47 = rankFourExtensionCodeBlock 47 := by
  decide

theorem rankFourNormalizationCertificatesBlock47_valid :
    List.Forall₂ (fun extension certificate => certificate.IsValid extension)
      rankFourExtensionCodesBlock47 rankFourNormalizationCertificatesBlock47 := by
  decide

end Submission.Escalator
