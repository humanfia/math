import Submission.Escalator.RankFour.Basic

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

namespace Submission.Escalator

def rankFourExtensionCodesBlock19 : List ℕ :=
  [9555, 9564, 9566, 9573]

def rankFourNormalizationCertificatesBlock19 : List RankFourNormalizationCertificate :=
  [ ⟨41, !![1, 0, 0, -1; 0, 1, 0, 2; 0, 0, 0, -1; 0, 0, 1, -1]⟩,
    ⟨161, !![-1, 0, 0, 0; 0, -1, 0, -2; 0, 0, -1, 1; 0, 0, 0, 1]⟩,
    ⟨35, !![-1, 0, 0, 0; 0, -1, 0, -2; 0, -1, 0, -1; 0, 0, -1, 1]⟩,
    ⟨41, !![1, 0, 0, 1; 0, 1, 0, 2; 0, 0, 0, -1; 0, 0, 1, -1]⟩ ]

theorem rankFourExtensionCodesBlock19_spec :
    rankFourExtensionCodesBlock19 = rankFourExtensionCodeBlock 19 := by
  decide

theorem rankFourNormalizationCertificatesBlock19_valid :
    List.Forall₂ (fun extension certificate => certificate.IsValid extension)
      rankFourExtensionCodesBlock19 rankFourNormalizationCertificatesBlock19 := by
  decide

end Submission.Escalator
