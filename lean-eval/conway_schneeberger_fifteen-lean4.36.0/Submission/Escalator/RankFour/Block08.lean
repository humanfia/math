import Submission.Escalator.RankFour.Basic

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

namespace Submission.Escalator

def rankFourExtensionCodesBlock08 : List ℕ :=
  [4047, 4056, 4065]

def rankFourNormalizationCertificatesBlock08 : List RankFourNormalizationCertificate :=
  [ ⟨5, !![-1, 0, 0, 1; 0, -1, -1, 1; 0, -1, 1, -2; 0, 0, -1, 2]⟩,
    ⟨120, !![-1, 0, 0, 0; 0, -1, 0, 0; 0, 0, 0, -1; 0, 0, -1, 2]⟩,
    ⟨5, !![-1, 0, 0, -1; 0, -1, -1, 1; 0, -1, 1, -2; 0, 0, -1, 2]⟩ ]

theorem rankFourExtensionCodesBlock08_spec :
    rankFourExtensionCodesBlock08 = rankFourExtensionCodeBlock 8 := by
  decide

theorem rankFourNormalizationCertificatesBlock08_valid :
    List.Forall₂ (fun extension certificate => certificate.IsValid extension)
      rankFourExtensionCodesBlock08 rankFourNormalizationCertificatesBlock08 := by
  decide

end Submission.Escalator
