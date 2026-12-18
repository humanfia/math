import Submission.Lib.CliffordJetWindow.Arithmetic

/-! # Radial bounds for the height gradient

We use the fixed-point Chebyshev row models from the window certificate.
The constant angular mode contributes its signed lower endpoint. All the
other modes cost their absolute values, with factor 4i² for 2x ∂ₓ.
-/

open Submission.Lib.CliffordPacked
open Submission.Lib.CliffordJetWindow
set_option autoImplicit false
namespace Submission.Lib.CliffordTrialSlope.Slope

def lo (f : ℕ → M) : ℤ :=
  (f 0).head - (C:ℤ) - (f 0).tail -
    (total fun i => if i = 0 then 0 else (f i).top : ℕ)

def angular (t : M) : ℕ := total fun i => (trialRow t i).v.top * (4*i^2)
def val (t : M) : ℤ := lo fun i => (trialRow t i).v
def decreasing (t : M) : ℤ := lo fun i => (trialRow t i).d.neg
def radial (t : M) : ℤ := lo fun i =>
  (trialRow t i).v.add ((t.mul (trialRow t i).d).times 2)

def test (t : M) : Bool :=
  decide (235*(K:ℤ) ≤ (3*val t-2*angular t)*100 ∧
    220*(K:ℤ) ≤ (4*val t-6*angular t)*100 ∧
    -(16*(K:ℤ)) ≤ radial t*100 ∧ (K:ℤ) ≤ decreasing t*100)

end Submission.Lib.CliffordTrialSlope.Slope
