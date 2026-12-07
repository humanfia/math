import Submission.Escalator.RankFour.Basic

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

namespace Submission.Escalator

def rankFourExtensionCodesBlock40 : List ℕ :=
  [20103, 20110, 20112, 20114, 20119, 20121, 20123, 20128, 20130, 20132, 20139, 20265, 20274, 20283]

def rankFourNormalizationCertificatesBlock40 : List RankFourNormalizationCertificate :=
  [ ⟨175, !![-1, 0, 0, 2; 0, -1, 0, -2; 0, 0, -1, 1; 0, 0, 1, 0]⟩,
    ⟨25, !![-1, 0, 0, 1; 0, 0, -1, 1; 0, -1, 0, -2; 0, 0, -1, 0]⟩,
    ⟨82, !![1, 0, 0, -1; 0, 1, 0, 2; 0, 0, -1, 0; 0, 0, 0, 1]⟩,
    ⟨75, !![-1, 0, 0, 1; 0, 0, -1, 1; 0, -1, 0, -2; 0, 0, -1, 0]⟩,
    ⟨115, !![-1, 0, 0, 0; 0, -1, 0, -2; 0, 0, -1, 1; 0, 0, 1, 0]⟩,
    ⟨177, !![1, 0, 0, 0; 0, 1, 0, 2; 0, 0, -1, 0; 0, 0, 0, 1]⟩,
    ⟨31, !![-1, 0, 0, 0; 0, -1, 0, -2; 0, 0, -1, 1; 0, 0, 1, 0]⟩,
    ⟨25, !![-1, 0, 0, -1; 0, 0, -1, 1; 0, -1, 0, -2; 0, 0, -1, 0]⟩,
    ⟨82, !![1, 0, 0, 1; 0, 1, 0, 2; 0, 0, -1, 0; 0, 0, 0, 1]⟩,
    ⟨75, !![-1, 0, 0, -1; 0, 0, -1, 1; 0, -1, 0, -2; 0, 0, -1, 0]⟩,
    ⟨175, !![-1, 0, 0, -2; 0, -1, 0, -2; 0, 0, -1, 1; 0, 0, 1, 0]⟩,
    ⟨5, !![-1, 0, 0, 1; 0, -1, -1, -2; 0, -1, 1, -3; 0, 0, -1, 0]⟩,
    ⟨120, !![-1, 0, 0, 0; 0, -1, 0, -3; 0, 0, 0, 1; 0, 0, -1, 0]⟩,
    ⟨5, !![-1, 0, 0, -1; 0, -1, -1, -2; 0, -1, 1, -3; 0, 0, -1, 0]⟩ ]

theorem rankFourExtensionCodesBlock40_spec :
    rankFourExtensionCodesBlock40 = rankFourExtensionCodeBlock 40 := by
  decide

theorem rankFourNormalizationCertificatesBlock40_valid :
    List.Forall₂ (fun extension certificate => certificate.IsValid extension)
      rankFourExtensionCodesBlock40 rankFourNormalizationCertificatesBlock40 := by
  decide

end Submission.Escalator
