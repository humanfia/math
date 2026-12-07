import Submission.Escalator.RankFour.Basic

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

namespace Submission.Escalator

def rankFourExtensionCodesBlock35 : List ℕ :=
  [17502, 17511, 17513, 17518, 17520, 17522, 17529, 17531, 17538, 17673]

def rankFourNormalizationCertificatesBlock35 : List RankFourNormalizationCertificate :=
  [ ⟨85, !![-1, 0, 0, 2; 0, -1, 0, -2; 0, 0, -1, 0; 0, 0, -1, 1]⟩,
    ⟨22, !![1, 0, 0, -1; 0, 1, 0, 2; 0, 0, 1, -1; 0, 0, 0, 1]⟩,
    ⟨5, !![-1, 0, 0, 1; 0, 0, -2, 1; 0, 0, -1, 0; 0, -1, 0, -2]⟩,
    ⟨25, !![-1, 0, 0, 0; 0, 0, -1, 0; 0, -1, 0, -2; 0, 0, -1, 1]⟩,
    ⟨112, !![1, 0, 0, 0; 0, 1, 0, 2; 0, 0, 1, -1; 0, 0, 0, 1]⟩,
    ⟨145, !![-1, 0, 0, 0; 0, -1, 0, -2; 0, 0, -1, 1; 0, 0, -1, 0]⟩,
    ⟨22, !![1, 0, 0, 1; 0, 1, 0, 2; 0, 0, 1, -1; 0, 0, 0, 1]⟩,
    ⟨5, !![-1, 0, 0, -1; 0, 0, -2, 1; 0, 0, -1, 0; 0, -1, 0, -2]⟩,
    ⟨85, !![-1, 0, 0, -2; 0, -1, 0, -2; 0, 0, -1, 0; 0, 0, -1, 1]⟩,
    ⟨30, !![-1, 0, 0, 0; 0, -1, -1, -2; 0, -1, 1, -3; 0, 1, 0, 2]⟩ ]

theorem rankFourExtensionCodesBlock35_spec :
    rankFourExtensionCodesBlock35 = rankFourExtensionCodeBlock 35 := by
  decide

theorem rankFourNormalizationCertificatesBlock35_valid :
    List.Forall₂ (fun extension certificate => certificate.IsValid extension)
      rankFourExtensionCodesBlock35 rankFourNormalizationCertificatesBlock35 := by
  decide

end Submission.Escalator
