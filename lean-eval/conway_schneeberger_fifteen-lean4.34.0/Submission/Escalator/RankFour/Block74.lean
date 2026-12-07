import Submission.Escalator.RankFour.Basic

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

namespace Submission.Escalator

def rankFourExtensionCodesBlock74 : List ℕ :=
  [37257, 37401, 37410, 37412, 37419]

def rankFourNormalizationCertificatesBlock74 : List RankFourNormalizationCertificate :=
  [ ⟨30, !![-1, 0, 0, 0; 0, -1, -1, 0; 0, -1, 1, 3; 0, 1, 0, -2]⟩,
    ⟨1, !![-1, 0, 0, 1; 0, -1, 0, 1; 0, 0, -1, -2; 0, 0, 1, 1]⟩,
    ⟨136, !![1, 0, 0, 0; 0, 1, 0, -1; 0, 0, 1, 1; 0, 0, 0, 1]⟩,
    ⟨75, !![-1, 0, 0, 0; 0, 0, -1, -2; 0, -1, 0, 1; 0, 0, -1, -1]⟩,
    ⟨1, !![-1, 0, 0, -1; 0, -1, 0, 1; 0, 0, -1, -2; 0, 0, 1, 1]⟩ ]

theorem rankFourExtensionCodesBlock74_spec :
    rankFourExtensionCodesBlock74 = rankFourExtensionCodeBlock 74 := by
  decide

theorem rankFourNormalizationCertificatesBlock74_valid :
    List.Forall₂ (fun extension certificate => certificate.IsValid extension)
      rankFourExtensionCodesBlock74 rankFourNormalizationCertificatesBlock74 := by
  decide

end Submission.Escalator
