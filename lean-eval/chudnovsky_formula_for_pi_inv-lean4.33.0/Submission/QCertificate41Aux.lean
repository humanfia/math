import Submission.QCertificate41AuxProduct

namespace Submission.Helpers

theorem qCertificate41_auxiliary :
    tsScale 1765 1728 (deltaUnitSeries 1765) =
        deltaNumeratorShiftSeries 1765 ∧
      tsMul 1765 (deltaUnitSeries 1765) (jRegularSeries 1765) =
        e4CubeSeries 1765 :=
  ⟨qCertificate41_auxiliary_delta, qCertificate41_auxiliary_product⟩

end Submission.Helpers
