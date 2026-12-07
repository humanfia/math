import Submission.Escalator.RankFour.Basic

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

namespace Submission.Escalator

def rankFourExtensionCodesBlock63 : List ℕ :=
  [31893, 31902, 31911]

def rankFourNormalizationCertificatesBlock63 : List RankFourNormalizationCertificate :=
  [ ⟨75, !![-1, 0, 0, 1; 0, 0, 0, -1; 0, -1, 0, 2; 0, 0, -1, -1]⟩,
    ⟨203, !![-1, 0, 0, 0; 0, -1, 0, 2; 0, 0, 0, -1; 0, 0, -1, -1]⟩,
    ⟨75, !![-1, 0, 0, -1; 0, 0, 0, -1; 0, -1, 0, 2; 0, 0, -1, -1]⟩ ]

theorem rankFourExtensionCodesBlock63_spec :
    rankFourExtensionCodesBlock63 = rankFourExtensionCodeBlock 63 := by
  decide

theorem rankFourNormalizationCertificatesBlock63_valid :
    List.Forall₂ (fun extension certificate => certificate.IsValid extension)
      rankFourExtensionCodesBlock63 rankFourNormalizationCertificatesBlock63 := by
  decide

end Submission.Escalator
