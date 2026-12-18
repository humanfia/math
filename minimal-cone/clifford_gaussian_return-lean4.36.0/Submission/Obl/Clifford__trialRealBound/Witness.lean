-- Adapted from o046 x0136:371041e, Clifford__stripDescent/Witness.lean
import Submission.Obl.Clifford__trialGrowth.Basis
import Submission.Obl.Clifford__trialRealBound.Masks

/-! # Compressed witnesses for packed integers

This is an untrusted decompressor for the certificate data. A witness
is compared to the mathematical expression it represents by a separate
integer equality. Each block stores 64 consecutive signed coefficients
in a radix chosen to fit that block.
-/
set_option autoImplicit false
open Submission.Obl.Clifford__trialGrowth
namespace Submission.Obl.Clifford__trialRealBound.Witness
open Pack

abbrev Block := ℕ × ℕ
abbrev Record := ℤ × List Block

def spread (b d : ℕ) (rev : Bool) : ℕ → ℕ → ℕ
  | 0,z => z
  | j+1,z =>
    let n := bit j
    let mask := Masks.repeatBits (b*n) (bit (d*n)-1) (6-j) (64/n)
    let w := if rev then (z >>> (n*d)) ||| (z <<< (n*b))
        else z ||| (z <<< (n*(b-d)))
    spread b d rev j (w &&& mask)

def chunk (b : ℕ) (rev : Bool) (w : Block) : ℤ :=
  (spread b w.1 rev 6 w.2 : ℤ) - ↑(rep b 64 <<< (w.1-1))

def cat (b : ℕ) (rev : Bool) : List Block → ℤ
  | [] => 0
  | r::rs => chunk b rev r + Series.slide (b*64) (cat b rev rs)

def trim (n : ℕ) : ℤ → ℤ
  | .ofNat i => .ofNat (i >>> n)
  | .negSucc i => .negSucc (i >>> n)

def row (b m : ℕ) (a : Record) : ℤ :=
  let x := cat b false a.2
  let y := cat b true a.2.reverse
  let k := 64*a.2.length
  let Z := Series.slide (b*k) (a.1 + Series.slide b x) + y
  Series.slide (b*(m-k)) (trim (b*(k-m)) Z)

end Submission.Obl.Clifford__trialRealBound.Witness
