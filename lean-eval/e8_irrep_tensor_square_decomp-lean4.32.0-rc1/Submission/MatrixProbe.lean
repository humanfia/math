import Submission.TensorRecurrenceData

open Submission.TensorRecurrenceData

def showRow (row : Array Int) : String :=
  "#[" ++ String.intercalate ", " (row.toList.map toString) ++ "]"

def main : IO Unit := do
  let matrix := simpleCharacterMatrix
  for row in matrix do
    IO.println (showRow row)
