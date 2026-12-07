import Submission.Escalator.RankFour.Basic

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

namespace Submission.Escalator

def rankFourExtensionCodesBlock56 : List ℕ :=
  [28077]

def rankFourNormalizationCertificatesBlock56 : List RankFourNormalizationCertificate :=
  [ ⟨30, !![-1, 0, 0, 0; 0, -1, -1, -3; 0, -1, 1, -2; 0, 1, 0, 2]⟩ ]

theorem rankFourExtensionCodesBlock56_spec :
    rankFourExtensionCodesBlock56 = rankFourExtensionCodeBlock 56 := by
  decide

theorem rankFourNormalizationCertificatesBlock56_valid :
    List.Forall₂ (fun extension certificate => certificate.IsValid extension)
      rankFourExtensionCodesBlock56 rankFourNormalizationCertificatesBlock56 := by
  decide

end Submission.Escalator
