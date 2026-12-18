import Submission.Obl.Clifford__trialGrowth.Repair.Levels.L116
import Submission.Lib.CliffordBernsteinFit.Arithmetic

/-! # A control net for the projection of degree 116

Expand in radial Bernstein degree 185−2m before multiplying by s^(2m).
The i-th coefficient then has angular degree at most i. This permits an
exact conversion with no discarded modes.
-/
open Submission.Lib.CliffordJetWindow (accumulate)
open Submission.Lib.CliffordBernsteinFit (packed digit Net dp dm denom)
open Submission.Obl.Clifford__trialGrowth.Repair.High.Level116
set_option autoImplicit false
namespace Submission.Obl.Clifford__trialRealJets.Full

def D : ℕ := 185
def R : ℕ := 2^55

def rows : List (List ℤ) := [
  row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,
  row10,row11,row12,row13,row14,row15,row16,row17,row18,row19,
  row20,row21,row22,row23,row24,row25,row26,row27,row28,row29,
  row30,row31,row32,row33,row34,row35,row36,row37,row38,row39,
  row40,row41,row42,row43,row44,row45,row46,row47,row48,row49,
  row50,row51,row52,row53]

def mult (i : ℕ) : ℤ := if i = 0 then 1 else 2

def series (n : ℕ) : ℕ → List ℤ → ℤ
  | _, [] => 0
  | k, z::zs => mult k * z * packed n k + series n (k+1) zs

def weight (n : ℕ) : ℕ → List ℤ → ℤ
  | _, [] => 0
  | k, z::zs => |mult k*z| * (2^n*4^k) + weight n (k+1) zs

def code (m : ℕ) := series (D-2*m) 0 (rows[m]?.getD [])

def coeff (i m : ℕ) :=
  if 2*m ≤ i then mult m * digit (code m) (i-2*m) else 0

def line (i : ℕ) := accumulate Int.add 0 (fun m => coeff i m * packed i (2*m)) 54

def room (i : ℕ) := accumulate Bool.and true (fun m =>
  decide (|coeff i m| * (2^i * 4^(2*m)) ≤ 2^510)) 54

def base : Net := fun i j => digit (line i) j

def plus : ℕ → Net
  | 0 => base
  | n+1 => dp (D-n) (plus n)

def diff (k : ℕ) : ℕ → Net
  | 0 => plus k
  | l+1 => dm (D-(k+l)) (diff k l)

def scale : ℕ → ℕ
  | 0 => 3
  | 1 => 5
  | 2 => 80
  | 3 => 1400
  | 4 => 63000
  | 5 => 2400000
  | n+6 => 2400000 * 370^(n+1)

def testAt (i j : ℕ) := accumulate Bool.and true (fun d =>
  decide (D-d < i) || accumulate Bool.and true (fun k =>
    decide ((diff k (d-k) i j).natAbs ≤ scale d * R * denom (D-d) i j)) (d+1)) 6

def test (i : ℕ) := room i && accumulate Bool.and true (testAt i) (i+1)

def chunk (start count : ℕ) :=
  accumulate Bool.and true (fun i => test (start+i)) count

end Submission.Obl.Clifford__trialRealJets.Full
