import Submission.TensorRecurrenceData

open Submission.TensorRecurrenceData

def showCoefficientRow (row : Array Int) : String :=
  "#[" ++ String.intercalate ", " (row.toList.map toString) ++ "]"

def main : IO Unit := do
  for row in recurrenceCoefficientMatrix do
    IO.println (showCoefficientRow row)
