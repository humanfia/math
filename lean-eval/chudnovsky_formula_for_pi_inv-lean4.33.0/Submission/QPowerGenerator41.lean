import Submission.QPowerData41_01
import Lean.Elab.Command

namespace Submission.Helpers

open Lean Elab Command Meta

private def mulTruncated (n : Nat) (xs ys : List Nat) : List Nat := Id.run do
  let xa := xs.toArray
  let ya := ys.toArray
  let mut out := Array.replicate n 0
  for i in [:min n xa.size] do
    let xi := xa[i]!
    for j in [:min (n - i) ya.size] do
      out := out.set! (i + j) (out[i + j]! + xi * ya[j]!)
  return out.toList

private def listNatType : Expr :=
  mkApp (mkConst ``List [.zero]) (mkConst ``Nat)

private def addPowerDigitsDecl (n : Nat) (xs : List Nat) : CommandElabM Unit := do
  let value ← liftTermElabM <| mkListLit (mkConst ``Nat) (xs.map mkNatLit)
  let name := (← getCurrNamespace).str s!"powerDigits{n}"
  liftCoreM <| addAndCompile <| .defnDecl {
    name
    levelParams := []
    type := listNatType
    value
    hints := .regular 0
    safety := .safe
  }

syntax (name := generatePowerDigitsCmd)
  "#generate_power_digits_through " num : command

elab_rules : command
  | `(#generate_power_digits_through $maxPow:num) => do
      let maxPow := maxPow.getNat
      let base ← unsafe liftTermElabM <|
        evalExpr (List Nat) listNatType (mkConst ``Submission.Helpers.powerDigits1)
      let mut current := base
      for n in [2:maxPow + 1] do
        current := mulTruncated 1765 current base
        addPowerDigitsDecl n current

end Submission.Helpers
