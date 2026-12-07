import Submission.Escalator.RankFour.Basic

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

namespace Submission.Escalator

def rankFourExtensionCodesBlock13 : List ℕ :=
  [6504, 6506, 6513, 6515, 6522, 6639, 6648, 6650, 6657, 6659, 6666, 6668, 6675, 6801, 6810, 6812, 6819, 6963]

def rankFourNormalizationCertificatesBlock13 : List RankFourNormalizationCertificate :=
  [ ⟨112, !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, -2; 0, 0, 0, 1]⟩,
    ⟨191, !![-1, 0, 0, 0; 0, -1, 0, 0; 0, 0, 0, 1; 0, 0, -1, 1]⟩,
    ⟨22, !![1, 0, 0, 1; 0, 1, 0, 0; 0, 0, 1, -2; 0, 0, 0, 1]⟩,
    ⟨31, !![-1, 0, 0, -1; 0, -1, 0, 0; 0, 0, -1, 2; 0, 0, 1, -1]⟩,
    ⟨85, !![-1, 0, 0, -2; 0, -1, 0, 0; 0, 0, -1, 1; 0, 0, -1, 2]⟩,
    ⟨30, !![-1, 0, 0, 2; 0, -1, -1, 1; 0, -1, 1, -2; 0, 1, 0, 0]⟩,
    ⟨200, !![1, 0, 0, -1; 0, 1, 0, 0; 0, 0, 1, -2; 0, 0, 0, 1]⟩,
    ⟨155, !![-1, 0, 0, 1; 0, -1, 0, -1; 0, 0, 0, 1; 0, 0, -1, 1]⟩,
    ⟨67, !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, -2; 0, 0, 0, 1]⟩,
    ⟨106, !![1, 0, 0, 0; 0, 1, 0, 1; 0, 0, 0, -1; 0, 0, 1, -1]⟩,
    ⟨200, !![1, 0, 0, 1; 0, 1, 0, 0; 0, 0, 1, -2; 0, 0, 0, 1]⟩,
    ⟨155, !![-1, 0, 0, -1; 0, -1, 0, -1; 0, 0, 0, 1; 0, 0, -1, 1]⟩,
    ⟨30, !![-1, 0, 0, -2; 0, -1, -1, 1; 0, -1, 1, -2; 0, 1, 0, 0]⟩,
    ⟨1, !![-1, 0, 0, 1; 0, -1, 0, -1; 0, 0, -1, 1; 0, 0, 1, -2]⟩,
    ⟨136, !![1, 0, 0, 0; 0, 1, 0, 1; 0, 0, 1, -2; 0, 0, 0, 1]⟩,
    ⟨75, !![-1, 0, 0, 0; 0, 0, -1, 2; 0, -1, 0, -1; 0, 0, -1, 1]⟩,
    ⟨1, !![-1, 0, 0, -1; 0, -1, 0, -1; 0, 0, -1, 1; 0, 0, 1, -2]⟩,
    ⟨30, !![-1, 0, 0, 0; 0, -1, -1, 0; 0, -1, 1, -3; 0, 1, 0, 1]⟩ ]

theorem rankFourExtensionCodesBlock13_spec :
    rankFourExtensionCodesBlock13 = rankFourExtensionCodeBlock 13 := by
  decide

theorem rankFourNormalizationCertificatesBlock13_valid :
    List.Forall₂ (fun extension certificate => certificate.IsValid extension)
      rankFourExtensionCodesBlock13 rankFourNormalizationCertificatesBlock13 := by
  decide

end Submission.Escalator
