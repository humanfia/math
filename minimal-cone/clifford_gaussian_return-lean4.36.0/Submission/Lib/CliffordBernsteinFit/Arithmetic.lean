import Submission.Lib.CliffordJetWindow.Arithmetic

/-! # Integer tests for the simplex approximation

A shifted Chebyshev polynomial of degree k is expanded in the unnormalised
Bernstein basis of degree n. Evaluation at one large integer stores the
entire row. Both basis conversions use the same radix.
-/

open Submission.Lib.CliffordJetWindow (accumulate)
open Submission.Lib.CliffordJetTable (B)
set_option autoImplicit false
namespace Submission.Lib.CliffordBernsteinFit

def N : ℕ := 160
def R : ℕ := 2 ^ 544
def S : ℕ := 2 ^ 44

def digit (w : ℤ) (i : ℕ) : ℤ :=
  let r : ℤ := ↑(R ^ i)
  ((2*w + r)/(2*r) + ↑(R/2)) % (R:ℤ) - ↑(R/2)

def step (x : ℤ × ℤ) : ℤ × ℤ :=
  (x.2, 2 * ((R:ℤ)-1) * x.2 - ↑((R+1)^2 : ℕ) * x.1)

def basic (k : ℕ) : ℤ × ℤ :=
  Nat.rec (motive := fun _ => ℤ × ℤ) (1, (R:ℤ)-1) (fun _ v => step v) k

def packed (n k : ℕ) := (basic k).1 * (↑((R+1)^(n-k)) : ℤ)
def radial (m : Fin 16) : ℤ :=
  accumulate Int.add 0 (fun k => B m (Fin.ofNat 36 k) * packed N k) 36
def row (i : ℕ) : ℤ :=
  accumulate Int.add 0 (fun m => if 2*m ≤ i then
    digit (radial (Fin.ofNat 16 m)) i * packed i (2*m) else 0) 16
def loss (i : ℕ) : ℕ :=
  accumulate Nat.add 0 (fun m => if 2*m ≤ i then 0 else
    (digit (radial (Fin.ofNat 16 m)) i).natAbs) 16

def factorial (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 1 (fun i k => (i+1)*k) n
def bin (n i : ℕ) : ℕ := factorial n / (factorial i * factorial (n-i))
def denom (n i j : ℕ) : ℕ := S * bin n i * bin i j

abbrev Net := ℕ → ℕ → ℤ
def c : Net := fun i j => digit (row i) j
def dp (n : ℕ) (a : Net) : Net := fun i j =>
  (↑(j+1) : ℤ) * a (i+1) (j+1) - ↑(n-i) * a i j
def dm (n : ℕ) (a : Net) : Net := fun i j =>
  (↑(i+1-j) : ℤ) * a (i+1) j - ↑(n-i) * a i j

def dc := dp N c
def d₂ := dp (N-1) dc
def mixed := dm (N-1) dc

def low (i j : ℕ) : Bool :=
  decide ((c i j).natAbs ≤ 3 * denom N i j)
def first (i j : ℕ) : Bool :=
  decide ((dc i j).natAbs ≤ 5 * denom (N-1) i j ∧
    (dm N c i j).natAbs ≤ 5 * denom (N-1) i j)
def second (i j : ℕ) : Bool :=
  decide ((d₂ i j).natAbs ≤ 80 * denom (N-2) i j ∧
    (mixed i j).natAbs ≤ 80 * denom (N-2) i j ∧
    (dm (N-1) (dm N c) i j).natAbs ≤ 80 * denom (N-2) i j)

def check (i : ℕ) : Bool :=
  decide (10^10 * loss i ≤ 13 * S * bin N i) &&
  accumulate Bool.and true (fun j =>
    low i j && (decide (N ≤ i) || first i j) && (decide (N-1 ≤ i) || second i j)) (i+1)

def chunk (t count : ℕ) : Bool := accumulate Bool.and true (fun j => check (t+j)) count

end Submission.Lib.CliffordBernsteinFit
