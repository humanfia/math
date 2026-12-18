-- Grid input checks adapted from o046 x0120 2aeb69cd, WeightBound/Polar.lean.
import Submission.Obl.Clifford__trialGrowth.Repair.Short
import Submission.Obl.Clifford__trialGrowth.Derivatives
import Submission.Obl.Clifford__trialWeight.WeightBound.Tables

/-! # Computing the area with first-jet uncertainty
The Laurent coefficients of the short table have denominator 2^44.
The error field of a cell is in those same units, so that three
integer adjustments suffice to cover every function satisfying Fits.
We leave the target coefficients at their original scale of 2^80.
-/
set_option autoImplicit false
namespace Submission.Obl.Clifford__trialWeight.Direct
open Submission.Obl.Clifford__trialGrowth
open Tensor Series Pack Compute

def grid : Grid := ⟨40,20,222,90,44,0⟩

def unit : Rows := [[(bit 44:ℤ)]]
def rad : Rows := [[(bit 43:ℤ),(bit 42:ℤ)]]
def ang : Rows := [[(bit 43:ℤ)],[(bit 42:ℤ)]]

def inputs (L T : Rows) :=
  (fits grid (bit 90) unit && inspect grid (bit 90) unit 0 0) &&
  (fits grid (bit 90) rad && inspect grid (bit 90) rad 0 0) &&
  (fits grid (bit 90) ang && inspect grid (bit 90) ang 0 0) &&
  (fits grid (bit 90) L && inspect grid (bit 90) L 0 0) &&
  inspect grid (bit 90) L 1 0 && inspect grid (bit 90) L 0 1 &&
  (fits grid (bit 90) T && inspect grid (bit 90) T 0 0)

def inflate {r : Grid} (b : Code r) (k : ℕ) : Code r :=
  ⟨{ b.cell with err := b.cell.err + k }⟩

/-- Keep x(1-x) together in one of the two angular factors, to control
the propagation of the angular derivative's uncertainty. -/
def formula {R : Type} [Add R] [Sub R] [Mul R] [SMul ℤ R] (o s x g d e : R) : R :=
  let w := (2:ℤ) • o + (9:ℤ) • s - (6:ℤ) • (s*s)
  let u := (o-s)*((2:ℤ) • o + (3:ℤ) • s)
  let v := s*(g*g)
  let h := o+v
  let r := (w*w)*h
  let a := g + (4:ℤ) • (x*e)
  let b := (o-x)*g + (4:ℤ) • ((x*(o-x))*e)
  let l := h*(g + (2:ℤ) • (s*d))
  r*(o-x*(v*v)) + (s*r)*b*a + ((s*x)*(u*u))*(l*l)

def accurate (L T : Rows) :=
  let v := formula (load grid unit 0 0) (load grid rad 0 0) (load grid ang 0 0)
    (inflate (load grid L 0 0) 3519)
    (inflate (load grid L 1 0) 5277656)
    (inflate (load grid L 0 1) 1055532)
  ((2^36:ℤ) • v - (4:ℤ) • load grid T 0 0).test 5000000 1

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

theorem admissible : inputs Repair.Short.rows Bezier.areaRows := by decide +kernel

theorem actual : accurate Repair.Short.rows Bezier.areaRows := by decide +kernel

end Submission.Obl.Clifford__trialWeight.Direct
