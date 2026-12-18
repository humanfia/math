import Submission.Obl.Clifford__triangleGaussianKernel.Reduction
import Submission.Obl.Clifford__triangleSliceInner
import Submission.Lib.CliffordSlicePositive

/-! # Reduction with the inner slice certificate

The two remaining bounds can be taken just at the given solution. The
linear observations delivered by the slice theorem are independent of A.
-/

open scoped ContDiff
open Submission.Lib.CliffordAngular.Angular (Function2)
open Submission.Lib.CliffordTriangle.Triangle (Data)
open Submission.Lib.CliffordWindow
open Submission.Lib.CliffordSupport.Quadratic (Triangle scalar)
open Submission.Lib.CliffordStripTrials (domain)
open Submission.Lib.CliffordSlice (Certificate)
open Submission.Lib.CliffordStripModel.Scalar (iff_equation)

set_option autoImplicit false
namespace Submission.Obl.Clifford__triangleGaussianKernel

theorem of_slices {A : Function2} (ha : Data A) (he : Triangle 0 A) (hw : Window A)
    (hm : Certificate A (79/200) (39/50)) (ho : Certificate A (39/50) 1) :
    ∀ V : Function2, (ContDiff ℝ ∞ V ∧ ∀ r q : ℝ, V (r,-q) = V (r,q)) →
      (∀ p ∈ domain, deriv (fun s : ℝ => scalar 0 (A + s • V) p) 0 = 0) →
      ∀ p ∈ domain, V p = 0 := by
  have hi := Submission.Clifford.triangleSliceInner A ha hw
  obtain ⟨obs,hobs⟩ := Submission.Lib.CliffordSlicePositive.constrained
    (a := 79/200) (b := 39/50) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨trial,ht,hn⟩ := Submission.Clifford.triangleNegativePlane A ha
    ((iff_equation 0 ha.smooth).mp he) (negative_slope hw)
  exact of_regular ha he (regular_of_signs (trial := trial) (obs := obs) ha ⟨ht,hn⟩
    fun F hf hz => (hobs A ha hi hm ho F hf.1 hf.2 hz).2)

end Submission.Obl.Clifford__triangleGaussianKernel
