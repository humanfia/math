import Submission.Escalator.RankFour.Basic

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

namespace Submission.Escalator

def rankFourExtensionCodesBlock58 : List ℕ :=
  [29292, 29301, 29303, 29310, 29436, 29443, 29445, 29447, 29449, 29452, 29454, 29456, 29461, 29463, 29465, 29472]

def rankFourNormalizationCertificatesBlock58 : List RankFourNormalizationCertificate :=
  [ ⟨91, !![-1, 0, 0, 1; 0, -1, 0, 2; 0, 0, 0, 1; 0, 0, -1, -1]⟩,
    ⟨2, !![1, 0, 0, 0; 0, 1, 0, -2; 0, 0, -1, -1; 0, 0, 0, 1]⟩,
    ⟨5, !![-1, 0, 0, 0; 0, 0, -2, -1; 0, 0, -1, -1; 0, -1, 0, 2]⟩,
    ⟨91, !![-1, 0, 0, -1; 0, -1, 0, 2; 0, 0, 0, 1; 0, 0, -1, -1]⟩,
    ⟨161, !![-1, 0, 0, 2; 0, -1, 0, 1; 0, 0, -1, -1; 0, 0, 0, 1]⟩,
    ⟨105, !![1, 0, 0, -1; 0, 1, 0, -1; 0, 0, 0, -1; 0, 0, 1, 1]⟩,
    ⟨18, !![1, 0, 0, -1; 0, 1, 0, -2; 0, 0, -1, -1; 0, 0, 0, 1]⟩,
    ⟨176, !![-1, 0, 0, 1; 0, -1, 0, 1; 0, 0, 0, 1; 0, 0, -1, -1]⟩,
    ⟨0, !![-1, 0, 0, 0; 0, -1, 0, 3; 0, 0, -1, -2; 0, 0, -1, -1]⟩,
    ⟨195, !![1, 0, 0, 0; 0, 1, 0, -2; 0, 0, 1, 1; 0, 0, 0, 1]⟩,
    ⟨108, !![1, 0, 0, 0; 0, 1, 0, -2; 0, 0, -1, -1; 0, 0, 0, 1]⟩,
    ⟨77, !![-1, 0, 0, 0; 0, -1, 0, 1; 0, 0, -1, -1; 0, 0, 0, 1]⟩,
    ⟨105, !![1, 0, 0, 1; 0, 1, 0, -1; 0, 0, 0, -1; 0, 0, 1, 1]⟩,
    ⟨18, !![1, 0, 0, 1; 0, 1, 0, -2; 0, 0, -1, -1; 0, 0, 0, 1]⟩,
    ⟨176, !![-1, 0, 0, -1; 0, -1, 0, 1; 0, 0, 0, 1; 0, 0, -1, -1]⟩,
    ⟨161, !![-1, 0, 0, -2; 0, -1, 0, 1; 0, 0, -1, -1; 0, 0, 0, 1]⟩ ]

theorem rankFourExtensionCodesBlock58_spec :
    rankFourExtensionCodesBlock58 = rankFourExtensionCodeBlock 58 := by
  decide

theorem rankFourNormalizationCertificatesBlock58_valid :
    List.Forall₂ (fun extension certificate => certificate.IsValid extension)
      rankFourExtensionCodesBlock58 rankFourNormalizationCertificatesBlock58 := by
  decide

end Submission.Escalator
