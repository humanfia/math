import Submission.QJRecurrenceFinal41

namespace Submission.Helpers

theorem qCertificate41_auxiliary_product :
    tsMul 1765 (deltaUnitSeries 1765) (jRegularSeries 1765) =
      e4CubeSeries 1765 := by
  exact qCertificate41_auxiliary_product_of_positive_recurrence_complex
    positiveJRegularFormalInt_recurrence

end Submission.Helpers
