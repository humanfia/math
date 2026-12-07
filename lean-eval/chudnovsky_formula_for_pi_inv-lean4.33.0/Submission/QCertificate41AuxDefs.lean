import Submission.QCertificate41

namespace Submission.Helpers

def e4CubeSeries (n : Nat) : TruncatedSeries :=
  tsMul n (tsMul n (e4Series n) (e4Series n)) (e4Series n)

def deltaNumeratorShiftSeries (n : Nat) : TruncatedSeries :=
  let e4 := e4Series (n + 1)
  let e6 := e6Series (n + 1)
  let numerator := tsAdd (n + 1)
    (tsMul (n + 1) (tsMul (n + 1) e4 e4) e4)
    (tsScale (n + 1) (-1) (tsMul (n + 1) e6 e6))
  Array.ofFn fun i : Fin n => tsGet numerator (i.1 + 1)

end Submission.Helpers
