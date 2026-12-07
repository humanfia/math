import Submission.Escalator.RankFour.Basic

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

namespace Submission.Escalator

def rankFourExtensionCodesBlock76 : List ℕ :=
  [38013, 38022, 38024, 38031, 38175]

def rankFourNormalizationCertificatesBlock76 : List RankFourNormalizationCertificate :=
  [ ⟨1, !![-1, 0, 0, 1; 0, -1, 0, -1; 0, 0, -1, -2; 0, 0, 1, 1]⟩,
    ⟨136, !![1, 0, 0, 0; 0, 1, 0, 1; 0, 0, 1, 1; 0, 0, 0, 1]⟩,
    ⟨75, !![-1, 0, 0, 0; 0, 0, -1, -2; 0, -1, 0, -1; 0, 0, -1, -1]⟩,
    ⟨1, !![-1, 0, 0, -1; 0, -1, 0, -1; 0, 0, -1, -2; 0, 0, 1, 1]⟩,
    ⟨30, !![-1, 0, 0, 0; 0, -1, -1, -3; 0, -1, 1, 0; 0, 1, 0, 1]⟩ ]

theorem rankFourExtensionCodesBlock76_spec :
    rankFourExtensionCodesBlock76 = rankFourExtensionCodeBlock 76 := by
  decide

theorem rankFourNormalizationCertificatesBlock76_valid :
    List.Forall₂ (fun extension certificate => certificate.IsValid extension)
      rankFourExtensionCodesBlock76 rankFourNormalizationCertificatesBlock76 := by
  decide

end Submission.Escalator
