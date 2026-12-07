import Submission.Escalator.RankFour.Basic

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

namespace Submission.Escalator

def rankFourExtensionCodesBlock66 : List ℕ :=
  [33117, 33126, 33135]

def rankFourNormalizationCertificatesBlock66 : List RankFourNormalizationCertificate :=
  [ ⟨75, !![-1, 0, 0, 1; 0, 0, 0, -1; 0, -1, 0, -2; 0, 0, -1, -1]⟩,
    ⟨203, !![-1, 0, 0, 0; 0, -1, 0, -2; 0, 0, 0, -1; 0, 0, -1, -1]⟩,
    ⟨75, !![-1, 0, 0, -1; 0, 0, 0, -1; 0, -1, 0, -2; 0, 0, -1, -1]⟩ ]

theorem rankFourExtensionCodesBlock66_spec :
    rankFourExtensionCodesBlock66 = rankFourExtensionCodeBlock 66 := by
  decide

theorem rankFourNormalizationCertificatesBlock66_valid :
    List.Forall₂ (fun extension certificate => certificate.IsValid extension)
      rankFourExtensionCodesBlock66 rankFourNormalizationCertificatesBlock66 := by
  decide

end Submission.Escalator
