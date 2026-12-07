import Submission.E8OrbitData

namespace Submission.OrbitDump

open Submission.E8OrbitData Submission.E8WeylReduce

def packedSyntax (p : PackedLabel) : String :=
  "⟨" ++ String.intercalate ", "
    [toString p.c0, toString p.c1, toString p.c2, toString p.c3,
      toString p.c4, toString p.c5, toString p.c6, toString p.c7] ++ "⟩"

def parentSyntax : Option (Nat × Fin 8) → String
  | none => "none"
  | some (parent, i) =>
      "some (" ++ toString parent ++ ", " ++ toString i.val ++ ")"

def nodeSyntax (node : OrbitNode) : String :=
  "⟨" ++ packedSyntax node.label ++ ", " ++ toString node.seed.val ++
    ", " ++ parentSyntax node.parent ++ "⟩"

def dump : IO Unit := do
  IO.println "def orbitNodesLiteral : Array OrbitNode := #["
  for i in [:orbitNodes.size] do
    let suffix := if i + 1 = orbitNodes.size then "" else ","
    IO.println ("  " ++ nodeSyntax orbitNodes[i]! ++ suffix)
  IO.println "]"

end Submission.OrbitDump

def main : IO Unit :=
  Submission.OrbitDump.dump
