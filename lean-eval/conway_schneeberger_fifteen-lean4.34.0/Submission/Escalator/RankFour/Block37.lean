import Submission.Escalator.RankFour.Basic

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

namespace Submission.Escalator

def rankFourExtensionCodesBlock37 : List ℕ :=
  [18735, 18744, 18753, 18879, 18886, 18888, 18890, 18895, 18897, 18899, 18904, 18906, 18908, 18915]

def rankFourNormalizationCertificatesBlock37 : List RankFourNormalizationCertificate :=
  [ ⟨5, !![-1, 0, 0, 1; 0, -1, -1, 3; 0, -1, 1, 2; 0, 0, -1, 0]⟩,
    ⟨120, !![-1, 0, 0, 0; 0, -1, 0, 2; 0, 0, 0, 1; 0, 0, -1, 0]⟩,
    ⟨5, !![-1, 0, 0, -1; 0, -1, -1, 3; 0, -1, 1, 2; 0, 0, -1, 0]⟩,
    ⟨175, !![-1, 0, 0, 2; 0, -1, 0, 2; 0, 0, -1, 1; 0, 0, 1, 0]⟩,
    ⟨25, !![-1, 0, 0, 1; 0, 0, -1, 1; 0, -1, 0, 2; 0, 0, -1, 0]⟩,
    ⟨82, !![1, 0, 0, -1; 0, 1, 0, -2; 0, 0, -1, 0; 0, 0, 0, 1]⟩,
    ⟨75, !![-1, 0, 0, 1; 0, 0, -1, 1; 0, -1, 0, 2; 0, 0, -1, 0]⟩,
    ⟨115, !![-1, 0, 0, 0; 0, -1, 0, 2; 0, 0, -1, 1; 0, 0, 1, 0]⟩,
    ⟨177, !![1, 0, 0, 0; 0, 1, 0, -2; 0, 0, -1, 0; 0, 0, 0, 1]⟩,
    ⟨31, !![-1, 0, 0, 0; 0, -1, 0, 2; 0, 0, -1, 1; 0, 0, 1, 0]⟩,
    ⟨25, !![-1, 0, 0, -1; 0, 0, -1, 1; 0, -1, 0, 2; 0, 0, -1, 0]⟩,
    ⟨82, !![1, 0, 0, 1; 0, 1, 0, -2; 0, 0, -1, 0; 0, 0, 0, 1]⟩,
    ⟨75, !![-1, 0, 0, -1; 0, 0, -1, 1; 0, -1, 0, 2; 0, 0, -1, 0]⟩,
    ⟨175, !![-1, 0, 0, -2; 0, -1, 0, 2; 0, 0, -1, 1; 0, 0, 1, 0]⟩ ]

theorem rankFourExtensionCodesBlock37_spec :
    rankFourExtensionCodesBlock37 = rankFourExtensionCodeBlock 37 := by
  decide

theorem rankFourNormalizationCertificatesBlock37_valid :
    List.Forall₂ (fun extension certificate => certificate.IsValid extension)
      rankFourExtensionCodesBlock37 rankFourNormalizationCertificatesBlock37 := by
  decide

end Submission.Escalator
