import Submission.QCertificate41AuxDelta

namespace Submission.Helpers

set_option maxRecDepth 10000000
set_option exponentiation.threshold 5000

/-- The nonconstant coefficients of `E₄`, with a leading zero. -/
def jRecurrenceAFormula : List Nat :=
  (List.range 1765).map fun n =>
    if n = 0 then 0 else 240 * ArithmeticFunction.sigma 3 n

/-- The coefficients of `1 - E₆`, with a leading zero. -/
def jRecurrenceBFormula : List Nat :=
  (List.range 1765).map fun n =>
    if n = 0 then 0 else 504 * ArithmeticFunction.sigma 5 n

/-- Coefficients of the Euler derivative of the submitted `j`-series. -/
def jRecurrenceDFormula : List Nat :=
  List.zipWith (fun n c => n * c) (List.range 1765) powerDigits1

/-- Materialized safe values keep the kernel certificates compact. -/
def jRecurrenceA : List Nat := eval% jRecurrenceAFormula
def jRecurrenceB : List Nat := eval% jRecurrenceBFormula
def jRecurrenceD : List Nat := eval% jRecurrenceDFormula

def jRecurrenceRadix : Nat := 10 ^ 250

end Submission.Helpers
