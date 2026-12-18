import Submission.Lib.CliffordJetWindow.Arithmetic

/-! # Taylor models for the physical amplitude of the window

In the variable y = 8r/(1+7r), the multiplier converting √y to √r
is √(8−7y). We center the radial derivative at −1 and the angular
derivative divided by z at −1/4 before bounding the angular series.
-/

open Submission.Lib.CliffordJetWindow
open Submission.Lib.CliffordPacked (K)
set_option autoImplicit false
namespace Submission.Lib.CliffordMiddleWindow

def gainM (s : M) : M := ((unit.times 8).sub (s.times 7)).sqrt 4

def ampM (s : M) (i : ℕ) : M := (gainM s).mul (centerRow s i).v

def radM (s : M) (i : ℕ) : M :=
  let a := centerRow s i
  let b := (unit.sub (s.mul (ratio 7 8))).mul a.d
  let c := ((gainM s).mul s).mul (b.sub ((ratio 7 16).mul a.v))
  c.add (if i = 0 then unit else nilM)

def angM (s : M) (i : ℕ) : M :=
  (ampM s i).add (if i = 1 then ratio 1 16 else nilM)

def high (s : M) := total (fun i => (ampM s i).top)
def radial (s : M) := total (fun i => (radM s i).top)
def angular (s : M) := total (fun i => (angM s i).top * (4*i^2))

def test (s : M) : Bool :=
  decide (high s * 10 ≤ 59*K ∧ radial s * 100 ≤ 50*K ∧ angular s * 100 ≤ 30*K)

set_option maxHeartbeats 5000000
set_option maxRecDepth 40000

theorem step1 : test (segment 8 1) := by decide +kernel
theorem step2 : test (segment 8 2) := by decide +kernel
theorem step3 : test (segment 8 3) := by decide +kernel
theorem step4 : test (segment 8 4) := by decide +kernel
theorem step5 : test (segment 8 5) := by decide +kernel
theorem step6 : test (segment 8 6) := by decide +kernel
theorem step7 : test (segment 8 7) := by decide +kernel

end Submission.Lib.CliffordMiddleWindow
