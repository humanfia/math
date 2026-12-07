import Submission.Escalator.RankFour.Basic

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

namespace Submission.Escalator

def rankFourExtensionCodesBlock42 : List ℕ :=
  [21336, 21345, 21354, 21480, 21487, 21489, 21491, 21496, 21498]

def rankFourNormalizationCertificatesBlock42 : List RankFourNormalizationCertificate :=
  [ ⟨20, !![-1, 0, 0, 1; 0, -1, 0, 2; 0, -1, 0, 3; 0, 0, -1, 0]⟩,
    ⟨150, !![1, 0, 0, 0; 0, 1, 0, -2; 0, 0, 0, -1; 0, 0, 1, 0]⟩,
    ⟨20, !![-1, 0, 0, -1; 0, -1, 0, 2; 0, -1, 0, 3; 0, 0, -1, 0]⟩,
    ⟨203, !![-1, 0, 0, 2; 0, -1, 0, 2; 0, 0, 0, -1; 0, 0, -1, 0]⟩,
    ⟨50, !![-1, 0, 0, 1; 0, 0, 0, -1; 0, -1, 0, 2; 0, 0, -1, 0]⟩,
    ⟨102, !![1, 0, 0, -1; 0, 1, 0, -2; 0, 0, 1, 0; 0, 0, 0, 1]⟩,
    ⟨110, !![-1, 0, 0, 1; 0, 0, 0, -1; 0, -1, 0, 2; 0, 0, -1, 0]⟩,
    ⟨145, !![-1, 0, 0, 0; 0, -1, 0, 2; 0, 0, 0, -1; 0, 0, -1, 0]⟩,
    ⟨201, !![1, 0, 0, 0; 0, 1, 0, -2; 0, 0, 1, 0; 0, 0, 0, 1]⟩ ]

theorem rankFourExtensionCodesBlock42_spec :
    rankFourExtensionCodesBlock42 = rankFourExtensionCodeBlock 42 := by
  decide

theorem rankFourNormalizationCertificatesBlock42_valid :
    List.Forall₂ (fun extension certificate => certificate.IsValid extension)
      rankFourExtensionCodesBlock42 rankFourNormalizationCertificatesBlock42 := by
  decide

end Submission.Escalator
