import Submission.Obl.Clifford__trialGrowth.Repair.Trial
import Submission.Lib.CliffordFixed

/-! ## Identify the radial and angular basis used to define the fixed polynomial -/
open Submission.Lib
set_option autoImplicit false
set_option exponentiation.threshold 1024
noncomputable section
namespace Submission.Obl.Clifford__trialGrowth.Repair.High

theorem fixed_radial (l : List ℤ) (x : ℝ) :
    CliffordFixed.radial l x = Series.scalar 0 l x := by
  have hh (i : ℕ) (a : List ℝ) : CliffordFixed.rest i a x = Series.rest i a x := by
    induction a generalizing i with
    | nil => rfl
    | cons _ _ ih => rw [CliffordFixed.rest,Series.rest,ih]
  rw [CliffordFixed.radial]
  rw [hh]
  rfl

theorem fixed_angular (j : ℕ) (p : Pt) :
    CliffordFixed.homogeneous j p = homogeneous j p := by
  induction j using Nat.twoStepInduction with
  | zero | one => rfl
  | more j h k => rw [CliffordFixed.homogeneous,homogeneous,h,k]

theorem fixed_formula (j : ℕ) (Q : List (List ℤ)) (p : Pt) :
    build j Q p = CliffordFixed.assemble j Q p / 2^392 := by
  induction Q generalizing j with
  | nil => rw [build,CliffordFixed.assemble,zero_div]
  | cons q Q ih =>
    rw [build,CliffordFixed.assemble,ih,add_div,fixed_radial,fixed_angular,amplitude]

end Submission.Obl.Clifford__trialGrowth.Repair.High
