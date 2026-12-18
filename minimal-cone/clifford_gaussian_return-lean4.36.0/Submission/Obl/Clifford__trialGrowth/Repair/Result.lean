import Submission.Lib.CliffordLaurent
import Submission.Obl.Clifford__trialGrowth.Repair.Fixed
import Submission.Obl.Clifford__trialGrowth.Repair.Transfer
import Submission.Obl.Clifford__trialGrowth.Repair.Block6
import Submission.Obl.Clifford__trialGrowth.Repair.Block7

/-! ## Certified compatible polynomial and comparison with the rounded table -/
open Set Submission.Lib.CliffordAngular.Angular
open scoped ContDiff
open Submission.Lib.CliffordLaurent.Candidate (polynomial)
set_option autoImplicit false
set_option exponentiation.threshold 1024
noncomputable section
namespace Submission.Obl.Clifford__trialGrowth.Repair.High

open Submission.Lib.CliffordFixed (quotients quotients0 quotients1 quotients2 quotients3
  quotients4 quotients5 quotients6 quotients7)

theorem grouped : Rounded.input = originals0 ++ (originals1 ++ (originals2 ++ (originals3 ++
    (originals4 ++ (originals5 ++ (originals6 ++ originals7)))))) := rfl

set_option maxRecDepth 65536 in
theorem checked : checkAll 0 Rounded.input quotients := by
  rw [grouped]
  unfold quotients
  exact combine checks0 (combine (j := 15) checks1 (combine (j := 30) checks2
    (combine (j := 45) checks3 (combine (j := 60) checks4 (combine (j := 75) checks5
    (combine (j := 90) checks6 checks7))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 24000000 in
theorem bounded : moments Rounded.input := by
  unfold moments
  decide +kernel

def G := trial quotients

def corrected := pull G

def base := table 248 Rounded.input

theorem G_eq : G = Submission.Lib.CliffordFixed.U := by
  funext p
  change build 0 quotients p / 2^328 = Submission.Lib.CliffordFixed.assemble 0 quotients p / 2^720
  rw [fixed_formula]
  ring

theorem corrected_eq : corrected = Submission.Lib.CliffordFixed.F := by
  unfold corrected
  rw [G_eq]
  rfl

theorem degree_G : Deg 300 G := degree checked

theorem smooth : ContDiff ℝ ∞ corrected := trial_smooth checked

theorem change_bound (i j : ℕ) (s x : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) :
    |part i j (corrected-base) (s,x)| ≤ (180000:ℝ)^(i+j) * (4/10^70) := by
  simpa only [growth,Nat.cast_ofNat,tolerance,corrected,G,base] using
    (error_bound checked (length_le checked) i j).bound (s,x) ⟨hs,hx⟩

theorem residual_change {s x : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) :
    |polynomial s x (jet corrected (s,x)) -
      polynomial s x (jet base (s,x))| ≤ 8/10^48 :=
  transfer checked bounded hs hx

theorem uniform {s x : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1)
    (h : |polynomial s x (jet base (s,x))| ≤ 19/10^47) :
    |polynomial s x (jet corrected (s,x))| ≤ 2/10^46 :=
  (residual_bound checked bounded hs hx h).trans (by norm_num)

end Submission.Obl.Clifford__trialGrowth.Repair.High
