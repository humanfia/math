import Submission.Escalator.RankFour.Basic

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

namespace Submission.Escalator

def rankFourExtensionCodesBlock07 : List ℕ :=
  [3741, 3750, 3759, 3894, 3903, 3905, 3912]

def rankFourNormalizationCertificatesBlock07 : List RankFourNormalizationCertificate :=
  [ ⟨5, !![-1, 0, 0, 1; 0, -1, -1, 2; 0, -1, 1, -1; 0, 0, -1, 2]⟩,
    ⟨120, !![-1, 0, 0, 0; 0, -1, 0, 1; 0, 0, 0, -1; 0, 0, -1, 2]⟩,
    ⟨5, !![-1, 0, 0, -1; 0, -1, -1, 2; 0, -1, 1, -1; 0, 0, -1, 2]⟩,
    ⟨50, !![-1, 0, 0, 1; 0, 0, -1, 1; 0, -1, 0, 0; 0, 0, -1, 2]⟩,
    ⟨175, !![-1, 0, 0, 0; 0, -1, 0, 0; 0, 0, -1, 1; 0, 0, 1, -2]⟩,
    ⟨5, !![-1, 0, 0, 0; 0, 0, -2, 3; 0, 0, -1, 1; 0, -1, 0, 0]⟩,
    ⟨50, !![-1, 0, 0, -1; 0, 0, -1, 1; 0, -1, 0, 0; 0, 0, -1, 2]⟩ ]

theorem rankFourExtensionCodesBlock07_spec :
    rankFourExtensionCodesBlock07 = rankFourExtensionCodeBlock 7 := by
  decide

theorem rankFourNormalizationCertificatesBlock07_valid :
    List.Forall₂ (fun extension certificate => certificate.IsValid extension)
      rankFourExtensionCodesBlock07 rankFourNormalizationCertificatesBlock07 := by
  decide

end Submission.Escalator
