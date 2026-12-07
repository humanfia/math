import Submission.Escalator.RankFour.Basic

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

namespace Submission.Escalator

def rankFourExtensionCodesBlock61 : List ℕ :=
  [30516, 30525, 30527, 30534]

def rankFourNormalizationCertificatesBlock61 : List RankFourNormalizationCertificate :=
  [ ⟨91, !![-1, 0, 0, 1; 0, -1, 0, -2; 0, 0, 0, 1; 0, 0, -1, -1]⟩,
    ⟨2, !![1, 0, 0, 0; 0, 1, 0, 2; 0, 0, -1, -1; 0, 0, 0, 1]⟩,
    ⟨5, !![-1, 0, 0, 0; 0, 0, -2, -1; 0, 0, -1, -1; 0, -1, 0, -2]⟩,
    ⟨91, !![-1, 0, 0, -1; 0, -1, 0, -2; 0, 0, 0, 1; 0, 0, -1, -1]⟩ ]

theorem rankFourExtensionCodesBlock61_spec :
    rankFourExtensionCodesBlock61 = rankFourExtensionCodeBlock 61 := by
  decide

theorem rankFourNormalizationCertificatesBlock61_valid :
    List.Forall₂ (fun extension certificate => certificate.IsValid extension)
      rankFourExtensionCodesBlock61 rankFourNormalizationCertificatesBlock61 := by
  decide

end Submission.Escalator
