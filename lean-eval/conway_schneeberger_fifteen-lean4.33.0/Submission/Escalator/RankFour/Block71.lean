import Submission.Escalator.RankFour.Basic

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

namespace Submission.Escalator

def rankFourExtensionCodesBlock71 : List ℕ :=
  [35565, 35574, 35576, 35583]

def rankFourNormalizationCertificatesBlock71 : List RankFourNormalizationCertificate :=
  [ ⟨41, !![1, 0, 0, -1; 0, 1, 0, 2; 0, 0, 0, -1; 0, 0, -1, -1]⟩,
    ⟨161, !![-1, 0, 0, 0; 0, -1, 0, -1; 0, 0, -1, -1; 0, 0, 0, -1]⟩,
    ⟨35, !![-1, 0, 0, 0; 0, -1, 0, -2; 0, -1, 0, -1; 0, 0, -1, -1]⟩,
    ⟨41, !![1, 0, 0, 1; 0, 1, 0, 2; 0, 0, 0, -1; 0, 0, -1, -1]⟩ ]

theorem rankFourExtensionCodesBlock71_spec :
    rankFourExtensionCodesBlock71 = rankFourExtensionCodeBlock 71 := by
  decide

theorem rankFourNormalizationCertificatesBlock71_valid :
    List.Forall₂ (fun extension certificate => certificate.IsValid extension)
      rankFourExtensionCodesBlock71 rankFourNormalizationCertificatesBlock71 := by
  decide

end Submission.Escalator
