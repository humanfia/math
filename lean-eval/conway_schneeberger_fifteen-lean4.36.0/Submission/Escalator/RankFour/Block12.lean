import Submission.Escalator.RankFour.Basic

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

namespace Submission.Escalator

def rankFourExtensionCodesBlock12 : List ℕ :=
  [6045, 6189, 6198, 6200, 6207, 6333, 6342, 6344, 6351, 6353, 6360, 6362, 6369, 6486, 6495, 6497]

def rankFourNormalizationCertificatesBlock12 : List RankFourNormalizationCertificate :=
  [ ⟨30, !![-1, 0, 0, 0; 0, -1, -1, 3; 0, -1, 1, 0; 0, 1, 0, -2]⟩,
    ⟨1, !![-1, 0, 0, 1; 0, -1, 0, 1; 0, 0, -1, 1; 0, 0, 1, -2]⟩,
    ⟨136, !![1, 0, 0, 0; 0, 1, 0, -1; 0, 0, 1, -2; 0, 0, 0, 1]⟩,
    ⟨75, !![-1, 0, 0, 0; 0, 0, -1, 2; 0, -1, 0, 1; 0, 0, -1, 1]⟩,
    ⟨1, !![-1, 0, 0, -1; 0, -1, 0, 1; 0, 0, -1, 1; 0, 0, 1, -2]⟩,
    ⟨30, !![-1, 0, 0, 2; 0, -1, -1, 2; 0, -1, 1, -1; 0, 1, 0, -1]⟩,
    ⟨200, !![1, 0, 0, -1; 0, 1, 0, -1; 0, 0, 1, -2; 0, 0, 0, 1]⟩,
    ⟨155, !![-1, 0, 0, 1; 0, -1, 0, 0; 0, 0, 0, 1; 0, 0, -1, 1]⟩,
    ⟨67, !![1, 0, 0, 0; 0, 1, 0, -1; 0, 0, 1, -2; 0, 0, 0, 1]⟩,
    ⟨106, !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, -1; 0, 0, 1, -1]⟩,
    ⟨200, !![1, 0, 0, 1; 0, 1, 0, -1; 0, 0, 1, -2; 0, 0, 0, 1]⟩,
    ⟨155, !![-1, 0, 0, -1; 0, -1, 0, 0; 0, 0, 0, 1; 0, 0, -1, 1]⟩,
    ⟨30, !![-1, 0, 0, -2; 0, -1, -1, 2; 0, -1, 1, -1; 0, 1, 0, -1]⟩,
    ⟨85, !![-1, 0, 0, 2; 0, -1, 0, 0; 0, 0, -1, 1; 0, 0, -1, 2]⟩,
    ⟨22, !![1, 0, 0, -1; 0, 1, 0, 0; 0, 0, 1, -2; 0, 0, 0, 1]⟩,
    ⟨31, !![-1, 0, 0, 1; 0, -1, 0, 0; 0, 0, -1, 2; 0, 0, 1, -1]⟩ ]

theorem rankFourExtensionCodesBlock12_spec :
    rankFourExtensionCodesBlock12 = rankFourExtensionCodeBlock 12 := by
  decide

theorem rankFourNormalizationCertificatesBlock12_valid :
    List.Forall₂ (fun extension certificate => certificate.IsValid extension)
      rankFourExtensionCodesBlock12 rankFourNormalizationCertificatesBlock12 := by
  decide

end Submission.Escalator
