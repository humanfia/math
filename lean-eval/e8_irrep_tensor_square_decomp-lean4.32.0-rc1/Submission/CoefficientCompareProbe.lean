import Submission.TensorCoefficientBase

open Submission.TensorCoefficientCertificate
open Submission.TensorRecurrenceData

def main : IO Unit := do
  let r := recurrenceCoefficientRow 0
  IO.println s!"recurrence: {r}"
  let indices : List (Fin 40) :=
    [9, 14, 17, 21, 25, 28, 29, 30, 35, 37]
  for j in indices do
    let c := coefficient 0 j
    IO.println s!"component {j.val}: {c} / {r[j.val]!}"
