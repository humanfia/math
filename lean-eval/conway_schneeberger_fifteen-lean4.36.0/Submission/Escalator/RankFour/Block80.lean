import Submission.Escalator.RankFour.Basic

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

namespace Submission.Escalator

def rankFourExtensionCodesBlock80 : List ℕ :=
  [40155, 40164, 40173, 40308, 40317, 40319, 40326, 40461, 40470, 40479]

def rankFourNormalizationCertificatesBlock80 : List RankFourNormalizationCertificate :=
  [ ⟨5, !![-1, 0, 0, 1; 0, -1, -1, -1; 0, -1, 1, 2; 0, 0, -1, -2]⟩,
    ⟨120, !![-1, 0, 0, 0; 0, -1, 0, 0; 0, 0, 0, 1; 0, 0, -1, -2]⟩,
    ⟨5, !![-1, 0, 0, -1; 0, -1, -1, -1; 0, -1, 1, 2; 0, 0, -1, -2]⟩,
    ⟨50, !![-1, 0, 0, 1; 0, 0, -1, -1; 0, -1, 0, 0; 0, 0, -1, -2]⟩,
    ⟨175, !![-1, 0, 0, 0; 0, -1, 0, 0; 0, 0, -1, -1; 0, 0, 1, 2]⟩,
    ⟨5, !![-1, 0, 0, 0; 0, 0, -2, -3; 0, 0, -1, -1; 0, -1, 0, 0]⟩,
    ⟨50, !![-1, 0, 0, -1; 0, 0, -1, -1; 0, -1, 0, 0; 0, 0, -1, -2]⟩,
    ⟨5, !![-1, 0, 0, 1; 0, -1, -1, -2; 0, -1, 1, 1; 0, 0, -1, -2]⟩,
    ⟨120, !![-1, 0, 0, 0; 0, -1, 0, -1; 0, 0, 0, 1; 0, 0, -1, -2]⟩,
    ⟨5, !![-1, 0, 0, -1; 0, -1, -1, -2; 0, -1, 1, 1; 0, 0, -1, -2]⟩ ]

theorem rankFourExtensionCodesBlock80_spec :
    rankFourExtensionCodesBlock80 = rankFourExtensionCodeBlock 80 := by
  decide

theorem rankFourNormalizationCertificatesBlock80_valid :
    List.Forall₂ (fun extension certificate => certificate.IsValid extension)
      rankFourExtensionCodesBlock80 rankFourNormalizationCertificatesBlock80 := by
  decide

end Submission.Escalator
